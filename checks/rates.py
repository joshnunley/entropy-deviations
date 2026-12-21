"""Verify primal and dual certificates, then enumerate tiny lattices."""
import itertools
from fractions import Fraction as Q
from price import Proof, price


def require(ok):
    if not ok:
        raise ValueError("invalid certificate")


def check(V, fd, form, proof, forced=False):
    """Independently close actual terms, test a lower witness and an upper proof."""
    require(type(V) is int and V > 0 and type(forced) is bool)
    def support(mask):
        require(type(mask) is int and mask >= 0 and (mask | V) == V)
        return frozenset(1 << k for k in range(V.bit_length()) if mask >> k & 1)

    rules = [(support(a), support(b)) for a, b in fd]
    def full(mask):
        s = support(mask)
        for _ in range(V.bit_count()+1):
            nxt = s.union(*(b for a, b in rules if a <= s))
            if nxt == s:
                return sum(s)
            s = nxt
        raise ArithmeticError("closure failed")

    weights = {}
    for mask, a in form:
        require(type(a) in (int, Q))
        i = full(mask)
        if i != full(0):
            weights[i] = weights.get(i, Q(0))-a
    chosen = set(proof.selected)
    require(type(proof.price) is Q and len(chosen) == len(proof.selected))
    require(all(type(i) is int for i in chosen))
    fixed = Q(0)
    if forced:
        require(full(0) != V and V in chosen)
        chosen.remove(V)
        fixed = weights.pop(V, Q(0))
    require(chosen <= set(weights))
    require(all(not support(i) <= support(j) or j in chosen
                for i in chosen for j in weights))
    primal = fixed+sum(weights[i] for i in chosen)
    seen = set()
    for i, j, a in proof.transfers:
        require(type(i) is int and type(j) is int and i in weights and j in weights)
        require(type(a) is Q and a > 0 and support(i) < support(j))
        require((i, j) not in seen)
        seen.add((i, j))
        weights[i] -= a
        weights[j] += a
    dual = fixed+sum(max(w, 0) for w in weights.values())
    require(primal == proof.price == dual)
    return proof.price


def closed_small(V, fd):
    """Visit submasks of the actual column set, including zero."""
    if type(V) is not int or V <= 0:
        raise ValueError("schema")
    i = V
    while True:
        if all(i & a != a or i & b == b for a,b in fd):
            yield i
        if i == 0:
            break
        i = (i-1) & V


def enumerate_small(V, fd, form, force):
    """Directly enumerate ALL closed sets and their upward families."""
    L = list(closed_small(V,fd))
    def closure(i):
        return min(j for j in L if j & i == i)
    bottom = closure(0)
    if force and V == bottom:
        raise ValueError("forced top unavailable")
    nodes = [i for i in L if i != bottom]
    for bits in range(1 << len(nodes)):
        U = {i for k, i in enumerate(nodes) if bits >> k & 1}
        if (not force or V in U) and all(i & j != i or j in U for i in U for j in L):
            yield -sum((a for i, a in form if closure(i) in U), Q(0))


ZY = [(12, 3), (5, 3), (9, 3), (6, 1), (10, 1), (1, -1),
      (3, -1), (14, -1), (4, -2), (8, -2), (13, -4)]


def tests():
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    # Complete grids on two columns. On three use sparse and dense rational tests.
    count = 0
    for V, schemas, forms in [
        (3, [[], [(1,2)], [(0,1)], [(0,3)], [(2,1),(1,2)]],
         [list(enumerate(x)) for x in itertools.product(range(-2,3), repeat=4)]),
        (7, [[], [(0,1)], [(1,2),(2,4)], [(3,4)], [(3,5),(4,1)]],
         [[(i, Q(((i+2)*(j+3)+i*i+j*j) % 13-6, 1+(i+j)%5)) for i in range(8)]
          + [(1, Q(j-16, 11))] for j in range(61)])
    ]:
        for fd, form, force in itertools.product(schemas, forms, [False, True]):
            if force and fd == [(0,3)]:
                continue
            proof = price(V, fd, form, force_top=force)
            assert check(V, fd, form, proof, force) == max(enumerate_small(V,fd,form,force))
            count += 1
    print("PASS complete upward-family enumeration compared with cuts and dual proofs", count)
    p = price(15, [], ZY)
    assert check(15, [], ZY, p) == 6
    # A direct hand certificate, independent of which augmenting paths were found.
    hand = Proof(Q(6), (3,13,14), ((1,5,Q(1)), (4,12,Q(2)), (8,9,Q(2))))
    assert check(15, [], ZY, hand) == 6
    seven = [(3,7)]
    forced = price(3, [], seven, force_top=True)
    assert forced == Proof(Q(-7), (3,), ())
    assert check(3,[],seven,forced,True) == max(enumerate_small(3,[],seven,True)) == -7
    assert check(3,[],seven,price(3,[],seven)) == max(enumerate_small(3,[],seven,False)) == 0
    print("PASS sole top coefficient 7, empty transfer list, forced -7 and ordinary 0")
    sparse = 0
    for x,y in [(1,4),(2,8),(1<<4,1<<255)]:
        V = x | y
        assert list(closed_small(V,[])) == [V,y,x,0]
        assert list(closed_small(V,[(0,x)])) == [V,x]
        assert list(closed_small(V,[(x,y)])) == [V,y,0]
        for fd in ([],[(x,y)],[(0,x)],[(0,y)],[(x,y),(y,x)]):
            for terms in ([(V,7)],[(0,-11),(x,-2),(y,4),(V,7)],
                          [(x,3),(y,-1),(V,Q(-2,3))],[(x,-3),(V,2),(x,1)]):
                for force in (False,True):
                    proof = price(V,fd,terms,force_top=force)
                    assert check(V,fd,terms,proof,force)==max(enumerate_small(V,fd,terms,force))
                    sparse += 1
    print("PASS sparse submask lattices 5, 10 and bits 4 and 255,",sparse,"comparisons")
    assert price(3, [(1,2)], [(1,1),(2,1),(3,-1)]).price == 0
    print("PASS Zhang-Yeung cost 6, negative forced-top price and deterministic example")
    V = (1 << 256)-1
    fd = [(1 << i, 1 << (i+1)) for i in reversed(range(240))]
    terms = [(1,-2),(1 << 4,3),(V,-7),(1 << 249, Q(-7,3))]
    # close(1) strictly contains close(16). Select close(1), bit 249 and V.
    assert check(V,fd,terms,price(V,fd,terms)) == 2 + 7 + Q(7,3)
    print("PASS 256 columns, 240 dependencies, sparse listed sets")
    damaged = [
        hand._replace(price=Q(5)), hand._replace(selected=(3,13)),
        hand._replace(selected=(1,3,13,14)), hand._replace(selected=(3,13,14,14)),
        hand._replace(selected=(3,13,14,16)), hand._replace(selected=(True,3,13,14)),
        hand._replace(transfers=()), hand._replace(transfers=hand.transfers*2),
    ]
    for bad in ((1,5,Q(-1)),(5,1,Q(1)),(1,12,Q(1)),(1,1,Q(1)),(1,5,1.0),(1,5,Q(8))):
        damaged.append(hand._replace(transfers=(bad,)+hand.transfers[1:]))
    def reject(fun):
        try:
            fun()
        except ValueError:
            return
        raise AssertionError("bad input accepted")
    for wrong in [forced._replace(price=Q(0)), forced._replace(price=Q(7)),
                  forced._replace(selected=()), forced._replace(price=Q(-8))]:
        reject(lambda:check(3,[],seven,wrong,True))
    reject(lambda:check(3,[],seven,forced,False))
    print("PASS rejected five damaged signed or wrong-mode certificates")
    for bad in damaged:
        reject(lambda:check(15,[],ZY,bad))
    invalid = [(0,[],[],False),(3,[],[(8,1)],False),(7,[(-1,1)],[],False),
               (7,[(3,8)],[],False),(1,[(0,1)],[],True),(3,[],[(1,0.1)],False),
               (True,[],[],False),(3,[],[(True,-1)],False),(3,[],[(2,True)],False)]
    for V, fd, terms, force in invalid:
        reject(lambda:price(V,fd,terms,force_top=force))
        reject(lambda:check(V,fd,terms,hand,force))
    print("PASS rejected",len(damaged),"altered certificates and",len(invalid),
          "invalid inputs on both paths")


if __name__ == "__main__":
    tests()
