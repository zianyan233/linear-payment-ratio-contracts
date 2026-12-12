"""Independent small model: enumerate rewards, equilibria and every working set."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random
import json


def require(ok):
    if not ok:
        raise ArithmeticError("contract check failed")


def submodular(v):
    # All pairs, including nonnested ones and the empty set.
    return all(v[a] <= v[a|b] and v[a]+v[b] >= v[a|b]+v[a&b]
               for a in range(len(v)) for b in range(len(v)))


def dominated(y, N, b):
    # Direct algebraic test y <= max_j P_j; no floating point or isolator.
    # After using r^2=(2j+1+N)r+Nb-j(j+1):
    # y <= P_j iff (2-y)r >= b(y-1)+j(j+1)/N.
    if y <= 1:
        return True
    if y >= 2:
        return False
    for j in range(N):
        d = (b*(y-1) + Q(j*(j+1), N))/(2-y)
        # The larger root is on the increasing side of this quadratic.
        if 2*d <= 2*j+1+N or (d-j)*(d-j-1) <= N*(d+b):
            return True
    return False


stats = Counter()


def check(v, costs, beta, direct=False):
    n = len(costs)
    N = n-1
    stats["projects"] += 1
    if v[0] != 0:
        stats["positive_idle"] += 1
    free = Q(0)
    fair = dict.fromkeys(beta,Q(0))
    for s,value in enumerate(v):
        stats["teams"] += 1
        active = [i for i in range(n) if s >> i & 1]
        margin = {i: value - v[s ^ (1 << i)] for i in active}
        if any(margin[i] < costs[i] for i in active):
            stats["infeasible"] += 1
            continue
        minimum = {i: costs[i]/margin[i] for i in active}
        free = max(free, value*(1-sum(minimum.values())))
        top = max(minimum.values(),default=Q(0))
        for b in beta:
            p = [max(minimum[i], top/b) if i in minimum else Q(0) for i in range(n)]
            money = (1-sum(p))*value
            fair[b] = max(fair[b],money)
            stats["canonical_offers"] += 1
            if not direct:
                continue
            require(all(p[i] <= b*p[j] for i,j in product(active, repeat=2)))
            # Evaluate utility from effort/shirking against each possible
            # profile. Count ties as working, as in the paper.
            eq = []
            for t in range(1 << n):
                stats["physical_profiles"] += 1
                for i in range(n):
                    work = p[i]*v[t | (1 << i)] - costs[i]
                    rest = p[i]*v[t & ~(1 << i)]
                    if (work >= rest) != bool(t >> i & 1):
                        break
                else:
                    eq.append(t)
            require(eq == [s])
    previous = Q(0)
    for b in sorted(beta):
        vfair = fair[b]
        require(previous <= vfair <= free and (vfair > 0 or free == 0))
        previous = vfair
        if not vfair:
            stats["zero_baselines"] += 1
            continue
        ratio = free/vfair
        if b*b >= N-1:
            require(ratio <= 2)
            stats["two_cap"] += 1
        if b*b >= (N-1)*((N+1)//2):
            require(dominated(ratio,N,b))
            stats["sharp_cap"] += 1
        if b*b > N-1:
            require(dominated(ratio,N,b-Q(N-1)/b))
            stats["shifted_cap"] += 1
        if ratio > 1:
            stats["strict_losses"] += 1


def small():
    for n,den in [(2,3),(3,2)]:
        beta = tuple(map(Q,(1,Q(3,2),n,2*n)))
        amounts = [Q(1,50),Q(1,8),Q(1,2),Q(2,3)]
        for v in product(range(den+1),repeat=2**n):
            if submodular(v):
                stats[f"reward_tables_{n}"] += 1
                f = [Q(u,den) for u in v]
                for c in product(amounts,repeat=n):
                    check(f,c,beta,direct=True)


def coverage():
    rng = Random(112358)
    for n in range(4,9):
        for _ in range(20):
            atoms = [(rng.randrange(1,2**n),rng.randrange(1,30)) for _ in range(2*n)]
            base = rng.randrange(10)
            v = [base+sum(w for a,w in atoms if a & s) for s in range(1 << n)]
            require(submodular(v))
            total = v[-1]
            costs = [Q(rng.choice([1,3,20,100,1000,5000]),1000*total) for _ in range(n)]
            beta = {Q(1),Q(n,2),Q(3*(n-1),4),Q(n-1),Q(n),Q(7*n,2)}
            check([Q(t,total) for t in v],costs,beta)


if __name__ == "__main__":
    small()
    coverage()
    require(stats["strict_losses"] > 0 and stats["positive_idle"] > 0)
    print(json.dumps(stats,sort_keys=True,indent=2))

