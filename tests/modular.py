"""Finite models of the residue and band arguments, with small scales."""
from itertools import combinations_with_replacement
from math import comb
print('n,v,background,tuples,comparisons,band_cases')
for n in [2,3,4]:
    p = n+1
    v = n**6 + (1-n**6)%p
    u = [v**(n**i) for i in range(n+1)]
    D = u[-1]
    m = ((D**2-1)//p)**2
    B = sorted({0,1,v-1,v,D**2} | {w+1 for w in u} | {j*w*w + y for w in u for j in (1,2) for y in (0,1,v)})
    B = [x for x in B if sum(x%(w*w)>w for w in u)<=1]
    assert all(any(x%(w*w)>w for x in B) for w in u)
    count = 0
    for tup in combinations_with_replacement(B,n):
        assert any(all(x%(w*w)<=w for x in tup) for w in u)
        assert all(abs(sum(tup)-r*m)>=2*v for r in range(1,n+1))
        count += 1
    assert count==comb(len(B)+n-1,n)
    bands = 0
    for mask in range(1<<n):
        choices = [0]+[j+1 for j in range(n) if mask>>j&1]
        for d in range(1,n+1):
            from itertools import product
            lhs = sum(1<<(n*n-sum(tup)) for tup in product(choices,repeat=d))
            rhs = (sum(1<<(n-x) for x in choices)**d) << (n*n-n*d)
            assert lhs==rhs
            bands += 1
    print(n,v,len(B),count,n*count,bands,sep=',')
