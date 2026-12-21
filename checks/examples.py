"""Small independent rational tests. No floating point or fitted exponents."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from rates import ZY


def project(row, mask):
    return tuple(x for i,x in enumerate(row) if 1 << i & mask)


def obey(R, fd):
    for a,b in fd:
        seen = {}
        for row in R:
            key, val = project(row,a), project(row,b)
            if seen.setdefault(key,val) != val:
                return False
    return True


def table(n, counts):
    R = [tuple([0]*n)]
    for C,M in counts.items():
        for _ in range(M):
            R.append(tuple(0 if 1 << i & C else len(R) for i in range(n)))
    assert len(R) == len(set(R))
    return R


def degrees(R, a, b):
    groups = defaultdict(set)
    for row in R:
        groups[project(row,a)].add(project(row,b))
    return {k:len(v) for k,v in groups.items()}


def root_interval(q, k, bits=60):
    scale = 1 << bits
    limit = q * scale**k
    lo, hi = 0, scale
    while hi**k <= limit:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= limit:
            lo = mid
        else:
            hi = mid
    assert lo**k <= limit < (lo+1)**k
    return Q(lo,scale),Q(lo+1,scale)


def zy():
    omitted = [5,6,9,10,12]
    R = table(4, dict.fromkeys(omitted, 9))
    for mask in range(16):
        n = sum(project(x,mask)==project(R[0],mask) for x in R)
        assert n == 1+9*sum(mask&C == mask for C in omitted)
        assert (n == 1) == any(mask&b == b for b in (3,13,14))
    # Increasing submodular example that violates the Zhang-Yeung form.
    v = {i:([0,2,3,4,4][i.bit_count()] if i != 3 else 4) for i in range(16)}
    for i,j in product(range(16), repeat=2):
        assert v[i] <= v[i|j] and v[i]+v[j] >= v[i&j]+v[i|j]
    assert sum(a*v[i] for i,a in ZY)==-1
    print("PASS submodular example, 256 ordered pairs and Zhang-Yeung value -1")
    # Binary version, integer masses, rigorous interval for each irrational root.
    def row(C):
        return tuple(int(not (C & (1 << i))) for i in range(4))
    weights = {row(C):10**12 for C in omitted}
    weights[row(15)] = 1
    P = {x:Q(w,sum(weights.values())) for x,w in weights.items()}
    def marginal(x,A):
        return sum(p for y,p in P.items() if project(x,A)==project(y,A))
    for k in (6,5):
        low = high = Q(0)
        for x,p in P.items():
            value = prod(marginal(x,A)**a for A,a in ZY)
            l,u = root_interval(value,k)
            low += p*l
            high += p*u
        assert high-low <= Q(1,1<<60)
        lo = low * 10000 // 1
        hi = -((-high * 10000)//1)
        assert (high < 1 if k==6 else low > 1)
        print("PASS binary Zhang-Yeung exponent 1/"+str(k),
              "moment in ["+str(lo)+","+str(hi)+"]/10000")


def all_binary():
    rows = list(product((0,1), repeat=3))
    seen = 0
    for k in range(1,len(rows)+1):
        for R in combinations(rows,k):
            masses = {A:Counter(project(x,A) for x in R) for A in range(8)}
            def f(x,A):
                return masses[A][project(x,A)]
            # Exact reciprocal conditional likelihood ratio for X and Y given Z.
            assert sum(Q(f(x,5)*f(x,6),f(x,4)*f(x,7)*k) for x in R) <= 1
            # Projected degree is a count of values, not full rows.
            d = degrees(R,1,2)
            assert all(d[project(x,1)] <= f(x,1) for x in R)
            # Signed comparison. Collapse all completions with the same key.
            assert sum(Q(d[project(x,1)]**2,f(x,1)) for x in R) == sum(v*v for v in d.values())
            seen += 1
    assert seen==255
    print("PASS all 255 binary three-column supports, conditional moment and signed counts")


def chain():
    m, q, delta = 4,5,Q(1,7)
    paths = list(product(range(m),repeat=q+1))
    def jump(a,b):
        return delta/m+(1-delta)*(a==b)
    P = {x:prod(jump(a,b) for a,b in zip(x,x[1:]))/m for x in paths}
    assert sum(P.values())==1
    for i in range(q+1):
        assert all(sum(p for x,p in P.items() if x[i]==j)==Q(1,m) for j in range(m))
    bad = sum(p for x,p in P.items() if all(m*jump(a,b)<=delta for a,b in zip(x,x[1:])))
    assert bad == (delta*Q(m-1,m))**q
    print("PASS chain",len(P),"words, simultaneous violation probability",bad)


def joint():
    # O={0}, column 1 determines 2. Count origin fibers in ascending bit order.
    fd = [(0,1),(2,4)]
    d = {1:0,5:1,7:2,9:1,13:3,15:4}
    R = table(4,{i:2**(4-v) for i,v in d.items() if i != 15})
    assert obey(R,fd)
    for A in range(16):
        C = min(i for i in d if A&i==A)
        count = sum(project(x,A)==project(R[0],A) for x in R)
        assert count == 1+sum(2**(4-v) for i,v in d.items() if A&i==A and i!=15)
        assert 2**(4-d[C]) <= count <= len(d)*2**(4-d[C])
    assert not obey(table(4,{3:1}),fd)
    # Product with two independent uniform bits, event = all first factors at zero.
    E = [(0,x,x,y) for x in range(2) for y in range(2)]
    S = [tuple(zip(e,row)) for e,row in product(E,R)]
    assert obey(S,fd) and len(set(S))==len(E)*len(R)
    for A in range(16):
        first = len({project(x,A) for x in E})
        second = sum(project(x,A)==project(R[0],A) for x in R)
        for e in E:
            z = tuple(zip(e,R[0]))
            assert sum(project(x,A)==project(z,A) for x in S)*first == len(E)*second
    print("PASS all 16 projection counts on",len(S),"product rows, invalid contact rejected")


def tagged():
    # Joint type with four equiprobable words. Contact is closure of first or third key.
    fd = [(1,2)]
    rows = [(x,x,y) for x,y in product(range(2),repeat=2)]
    copies = [rows, [(x,x,z+2) for x,_,z in rows], [(x+2,x+2,z) for x,_,z in rows]]
    contacts = [7,3,4]
    def tagged_copy(i,C):
        return {tuple((None if 1<<j & C else i,z) for j,z in enumerate(x))
                for x in copies[i]}
    groups = [tagged_copy(i,C) for i,C in enumerate(contacts)]
    R = set.union(*groups)
    assert obey(R,fd)
    assert not obey(groups[0] | tagged_copy(1,1),fd)
    for A,B in product(range(8),repeat=2):
        D = degrees(R,A,B)
        d = [degrees(T,A,B) for T in groups]
        for x in groups[0]:
            a = project(x,A)
            assert [a in t for t in d]==[A&C == A for C in contacts]
            assert max(t.get(a,0) for t in d) <= D[a] <= sum(t.get(a,0) for t in d)
        for p in [1,2,3]:
            val = sum(v**p for v in D.values())
            best = max(sum(v**p for v in t.values()) for t in d)
            assert best <= val <= len(d)**(1+p)*best
        # Verify p=1/2 via rational interval arithmetic.
        low = sum(root_interval(Q(v),2)[0] for v in D.values())
        high = sum(root_interval(Q(v),2)[1] for v in D.values())
        best = max(sum(root_interval(Q(v),2)[0] for v in t.values()) for t in d)
        assert low >= best and high**2 <= len(d)**3 * best**2
    print("PASS tagged union, 64 query pairs including order 1/2 and broken sharing test")


def sharp_boxes():
    for d,N,q,h in [(2,8,2,7),(3,6,3,1),(4,4,1,2)]:
        k = (N-h)*(N//q)**(d-1)
        R = [(a,)+x for a in range(h+k) for x in product(range(N if a<h else q),repeat=d)]
        for i in range(d+1):
            assert len({x[:i]+x[i+1:] for x in R})==N**d
        D = Counter(x[0] for x in R)
        lhs = Q(sum(D[x[0]]<=q**d for x in R),len(R))
        rhs = (Q(N**(d+1),len(R))-1)/(Q(N,q)-1)
        assert 0 < lhs == rhs < 1
    print("PASS sharp finite projection bounds in dimensions 2, 3 and 4")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    zy()
    all_binary()
    chain()
    joint()
    tagged()
    sharp_boxes()
