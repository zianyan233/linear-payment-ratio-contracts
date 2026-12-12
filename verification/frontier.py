"""Certified radical enclosures and actual, strictly positive additive markets."""
from fractions import Fraction as Q
from math import isqrt
import json


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def bracket(N, b, j):
    # N is the number of ordinary workers. Enclose the larger quadratic root.
    D = (N + 1)**2 + 4*N*(j+b)
    scale = 10**36
    a = isqrt((D.numerator * scale**2) // D.denominator)
    lo = j + (N+1 + Q(a, scale)) / 2
    hi = lo + Q(1, 2*scale)
    eq = lambda t: (t-j)*(t-j-1) - N*(t+b)
    require(lo > j+N+1 and eq(lo) <= 0 < eq(hi))
    # At the root, eliminate r^2 from (1+x)/(1+b/r).
    reduced = lambda t: 1 + (t-Q(j*(j+1),N))/(t+b)
    require(reduced(lo) < reduced(hi))
    return reduced(lo), reduced(hi), lo, hi


def market(N, b, j, r):
    # Unlike the symbolic lower bound, these are honest rational projects:
    # all costs are positive and no zero-payment convention is used.
    eps = Q(1, 10**27 * N)
    heavy = b/(b+r)
    x = (r-2*j-1)/N
    masses = x/(1+x), 1/(N*(1+x))
    costs = masses[0]*heavy, masses[1]*eps
    require(0 < eps < heavy/b <= heavy <= 1 and 0 < min(costs))
    require(masses[0]+N*masses[1] == 1)
    p, q = (c/v for c, v in zip(costs, masses))
    free, capped = Q(0), Q(0)
    # Exchangeable ordinary workers: all subsets, modulo their permutations.
    for team in range(2):
        for k in range(N+1):
            value = team*masses[0]+k*masses[1]
            threshold = max(p if team else 0, q if k else 0)
            least = team*p + k*q
            fair = team*max(p, threshold/b) + k*max(q, threshold/b)
            free = max(free, (1-least)*value)
            capped = max(capped, (1-fair)*value)
    require(free >= 1-heavy-N*eps > 0 and capped > 0)
    return free/capped


def finite_tests():
    table, cases, teams, peaks = [], 0, 0, 0
    for N in list(range(1, 32)) + [64, 99, 256, 999]:
        n = N+1
        for b in sorted(set(map(Q, [n, N, Q(3*N,4), Q(7*N,8), Q(17*n,16), 3*n]))):
            if b < 1 or b*b < (N-1)*((N+1)//2):
                continue
            row = [bracket(N,b,k) for k in range(N)]
            lo, j = max((item[0],k) for k,item in enumerate(row))
            hi = max(item[1] for item in row)
            require(1 < lo <= hi < 2 and hi-lo < Q(1,10**32))
            if N == 1:
                require((lo-1)**2*(b+1) <= 1 < (hi-1)**2*(b+1))
            actual = market(N,b,j,row[j][-1])
            require(hi - Q(1,10**24) < actual <= hi)
            cases += 1
            teams += 2*n
            peaks += N
            if b == n and n in [2,3,4,6,10,20,100,1000]:
                require(all(q == j or row[q][1] < lo for q in range(N)))
                table.append(dict(n=n, selected=j, certified_ratio=decimal(lo,hi,12)))
    return dict(positive_projects=cases, threshold_pairs=teams, crossings=peaks, endpoint=table)


def decimal(a, b, places):
    k = 10**places
    q = (a*k).__floor__()
    require(q <= a*k <= b*k < q+1)
    return str(q//k)+"."+str(q%k).zfill(places)


def critical(b):
    poly = lambda t: t**4-t**3-b*t-b-b*b
    a,c = Q(1), b+2
    require(poly(a) < 0 < poly(c))
    for _ in range(180):
        m = (a+c)/2
        if poly(m) <= 0:
            a = m
        else:
            c = m
    require(1 < a <= c and poly(a) <= 0 < poly(c))
    # The first factor decreases above 1, the second increases.
    f = lambda t: 1+2*t-t*t+b
    g = lambda t: 1-b/t**2
    k = lambda t: b/(t*t+b)
    require(0 < f(c) and 0 < g(a) and k(a) < Q(1,2))
    return dict(rho=str(b), root=decimal(a,c,24), share=decimal(k(c),k(a),24),
                price=decimal(f(c)*g(a),f(a)*g(c),24))


if __name__ == "__main__":
    curves = [critical(b) for b in (Q(1,4),Q(1,2),Q(3,4),Q(1),Q(2),Q(4))]
    print(json.dumps(dict(finite=finite_tests(), curve=curves,
                          convention="Each decimal denotes [shown, shown + 1 ulp)."),
                     sort_keys=True, indent=2))

