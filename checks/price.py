"""Sparse exact closure optimization. No entropy-validity oracle.

Columns are the set bits of V. Each (A, B) means A determines B.
Each (A, a) contributes a * H(A) to the tested form. Coefficients may
be ints or Fractions. See rates.py for the independent certificate check.
"""
from collections import deque
from fractions import Fraction as Q
from typing import NamedTuple


class Proof(NamedTuple):
    price: Q
    selected: tuple
    transfers: tuple


def price(V, dependencies, terms, *, force_top=False):
    if type(V) is not int or V <= 0 or type(force_top) is not bool:
        raise ValueError("schema or mode")
    rules = tuple(dependencies)

    def valid(x):
        return type(x) is int and x >= 0 and x & ~V == 0

    for a, b in rules:
        if not (valid(a) and valid(b)):
            raise ValueError("dependency")

    def close(x):
        if not valid(x):
            raise ValueError("mask")
        while True:
            before = x
            for a, b in rules:
                if a & ~x == 0:
                    x |= b
            if before == x:
                return x

    low = close(0)
    if force_top and low == V:
        raise ValueError("top equals bottom")
    weight = {}
    for x, a in terms:
        if type(a) not in (int, Q):
            raise ValueError("use exact coefficients")
        x = close(x)
        if x != low:
            weight[x] = weight.get(x, Q(0)) - a
    fixed = weight.pop(V, Q(0)) if force_top else Q(0)
    W = sum((w for w in weight.values() if w > 0), Q(0))
    source, sink = -1, -2
    residual = {i: {} for i in [source, sink, *sorted(weight)]}

    def edge(i, j, cap):
        residual[i][j], residual[j][i] = cap, Q(0)

    for i in sorted(weight):
        if weight[i] > 0:
            edge(source, i, weight[i])
        elif weight[i] < 0:
            edge(i, sink, -weight[i])
    arcs = []
    for i in sorted(weight):
        for j in sorted(weight):
            if i != j and i & ~j == 0:
                edge(i, j, W+1)
                arcs.append((i, j))

    flow = Q(0)
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            i = queue.popleft()
            for j, cap in residual[i].items():
                if cap > 0 and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            break
        j, path = sink, []
        while j != source:
            i = parent[j]
            path.append((i, j))
            j = i
        delta = min(residual[i][j] for i, j in path)
        for i, j in path:
            residual[i][j] -= delta
            residual[j][i] += delta
        flow += delta

    chosen = {i for i in parent if i >= 0}
    if force_top:
        chosen.add(V)
    transfers = tuple((i, j, residual[j][i]) for i, j in arcs if residual[j][i])
    return Proof(fixed+W-flow, tuple(sorted(chosen)), transfers)

