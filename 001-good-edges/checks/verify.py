"""Exact finite checks accompanying the note. Python 3.10+, no dependencies.
Run with python verify.py. No random or floating-point tests. This checks
examples and local lemmas, not the universal statement of either theorem.
"""
from itertools import combinations, product
from collections import Counter

def require(ok, *details):
    if not ok:
        raise AssertionError(details)

def cyclic(n, k):
    m = n // 2
    require(n == 2*m and m >= 2**(k-1))
    return [(i, m+(i+(1<<j)-1)%m) for j in range(k) for i in range(m)]

def propagate(n, edges):
    # Each physical wire segment is identified by its start (event, vertex).
    # Prefix dictionaries give input -> number of switches encountered.
    current = [(-1, i) for i in range(n)]
    history = {(-1, i): {i: 0} for i in range(n)}
    for j, (i, h) in enumerate(edges):
        P, Q = history[current[i]], history[current[h]]
        require(i != h and P.keys().isdisjoint(Q), "two routes", i, h)
        merged = {s: d+1 for s, d in (P | Q).items()}
        for v in i, h:
            current[v] = (j, v)
            history[current[v]] = merged
    return [history[w] for w in current], history

def matching(adj):
    # Augmenting paths for exact bipartite maximum matching.
    owner = {}
    def visit(i, seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or visit(owner[j], seen):
                owner[j] = i
                return True
        return False
    for i in range(len(adj)):
        visit(i, set())
    return [(i,j) for j,i in owner.items()]

def audit(n, edges):
    """Scale every probability by W, a large power of two."""
    k = n.bit_length()-1
    M, r = 1 << k, n-(1 << k)
    end, hist = propagate(n, edges)
    rev, rhist = propagate(n, edges[::-1])
    require(sum(len(row) for row in end) == sum(len(row) for row in rev))
    W = 1 << max(k, max(max(row.values()) for row in end))
    unit = W // M
    A = B = S = L = 0
    long = [[] for _ in range(n)]
    depths = Counter()
    for j, entries in enumerate(end):
        require(sum(W >> d for d in entries.values()) == W)
        for i,d in entries.items():
            require(rev[i][j] == d)
            depths[d] += 1
            p = W >> d
            if d > k:
                long[i].append(j)
                A += unit-p
                L += (d-k)*p
            elif d < k:
                B += p-unit
                S += (k-d)*p
    e = 2*len(edges)-k*n
    require(L-S == e*W and 2*B <= S and L <= A)
    require(A-B == (sum(depths.values())-n*M)*unit)
    require(B <= n*r*unit-e*W)
    t = (k+1)//2
    u = k+1-t
    pairs = set(matching(long))
    require(e*M <= len(pairs)*r)
    require(len(pairs)*W <= ((1<<t)+(1<<u))*A+(1<<t)*S)
    # Reconstruct each wire by matching its endpoints in the two scans.
    follow = [(-1, i) for i in range(n)]
    covered = set()
    short_mass = row_charge = col_charge = 0
    for h in range(len(edges)-1, -2, -1):
        for v in (range(n) if h == -1 else edges[h]):
            pre, post = hist[h,v], rhist[follow[v]]
            if h >= 0:
                follow[v] = (len(edges)-1-h,v)
            a,b = len(pre),len(post)
            require(M*unit-B <= a*b*unit <= (M+r*min(a,b))*unit+B)
            require(sum(W >> d for d in pre.values()) == W)
            require(sum(W >> d for d in post.values()) == W)
            group = {(i,j) for i,j in pairs if pre.get(i)==t and j in post}
            if not group:
                continue
            require(covered.isdisjoint(group))
            covered.update(group)
            alpha = sum(W >> d for d in pre.values() if d >= t)
            beta = sum(W >> d for d in post.values() if d >= u)
            short_mass += (W-alpha)*(W-beta)
            for i,j in group:
                require(post[j] >= u)
                row_charge += beta
                col_charge += alpha
                require(beta <= (1<<t)*sum(unit-(W>>d) for d in rev[i].values() if d>k))
                require(alpha <= (1<<u)*sum(unit-(W>>d) for d in end[j].values() if d>k))
    require(covered == pairs and short_mass <= W*S)
    require(len(pairs)*W*W <= W*(row_charge+col_charge)+(1<<t)*short_mass)
    return dict(sorted(depths.items())),len(pairs)

def cases18():
    # All locally possible sorted switch quadruples. No graphical assumptions
    # beyond the two wire inequalities and the disjoint-row inequality.
    def wire(a,b):
        return 12 <= a*b <= 20+2*min(a,b)
    def joint(a,b,z):
        # On disjoint input sets of sizes a,b, lower-bound the total
        # positive excess over 1 in the scaled matrix.
        return sum(max(0,16-x*z,x*z-16-2*x) for x in (a,b)) <= 4
    def level(a,b):
        require(a != 3 and b != 3)
        if a <= 2:
            return a-1
        if b <= 2:
            return 5-b
        return 2
    S = []
    for a,b,c,d in product(range(1,19),repeat=4):
        if a>b or c>d or max(a+b,c+d)>18:
            continue
        if not (wire(a,c+d) and wire(b,c+d) and wire(a+b,c) and wire(a+b,d)):
            continue
        if not (joint(a,b,c+d) and joint(c,d,a+b)):
            continue
        require((a==1)==(b==1) and (c==1)==(d==1))
        S.append((a,b,c,d))
    # Once singletons pair only with singletons all larger sizes are even.
    S = [s for s in S if all(x==1 or x%2==0 for x in s)]
    changes = Counter()
    for a,b,c,d in S:
        delta = level(a+b,c)+level(a+b,d)-level(a,c+d)-level(b,c+d)
        require(delta>=2, a,b,c,d)
        changes[delta] += 1
    require(len(S)>0)
    print("n=18 local switch check, level increments and counts:",dict(changes))

def enumerate_small(n):
    # Every possible next edge that keeps the two incoming sets disjoint.
    # Includes every strict edge order on the fixed labelled vertex set.
    count = Counter()
    def rec(edges, sets):
        audit(n, edges)
        count[len(edges)] += 1
        for x,y in combinations(range(n),2):
            if sets[x] & sets[y]:
                continue
            z = sets.copy()
            z[x] = z[y] = sets[x] | sets[y]
            rec(edges+[(x,y)], z)
    rec([], [1<<i for i in range(n)])
    print("n=%d, audited %d good ordered graphs, maximum %d edges" %
          (n, sum(count.values()), max(count)))

def independent18():
    # A second check using simple paths in the original tied labels.
    adj = [[] for _ in range(18)]
    for i in range(9):
        for j,h in enumerate([0,1,3,7]):
            v = 9+(i+h)%9
            adj[i].append((j,v))
            adj[v].append((j,i))
    for source in range(18):
        seen = set()
        def dfs(v,last,path):
            require(v not in seen, source, path)
            seen.add(v)
            for label,w in adj[v]:
                if label >= last and w not in path:
                    dfs(w,label,path+[w])
        dfs(source,-1,[source])
        require(len(seen)==16)
    print("n=18 DFS with ties: 16 endpoints per start including the start")

if __name__ == "__main__":
    for n in range(2,6):
        enumerate_small(n)
    # Non-vacuous positive excess example. This ordered graph was found
    # by a small matching search. The value f(10)=16 is due to Klein.
    E10=[(0,5),(1,6),(2,7),(3,8),(4,9),(9,3),(5,2),(8,6),
         (1,0),(5,4),(9,7),(5,8),(4,6),(9,0),(7,1),(2,3)]
    print("n=10, m=16, depth histogram and matching size:",audit(10,E10))
    independent18()
    cases18()
    for k in range(4,10):
        for r in (2,4,6):
            n = (1<<k)+r
            E = cyclic(n,k)
            require(len(E)==k*n//2)
            require(audit(n,E)==({k:n*(1<<k)},0))
    print("18 cyclic constructions audited for k=4..9, r=2,4,6.")
    print("All finite checks passed.")
