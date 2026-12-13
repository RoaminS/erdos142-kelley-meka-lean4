# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
"""Exact finite Croot–Sisask tests on cyclic groups and independent log estimates."""
from random import Random
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from decimal import Decimal as D, localcontext

def run():
    r=Random(882413)
    nontriv=0;badtotal=0;proper=0
    for j in range(256):
        m=2*r.randint(4,13)+1
        g=range(m)
        k=1+j%4
        X=set(r.sample(g,r.randint(2,min(m,6))))
        P={0,1,m-1} if j%2 else set(r.sample(g,r.randint(2,7)))
        n=1+j%3
        S=set(r.sample(g,r.randint(2,m-1)))
        Df={(x-y)%m for x in P for y in P}
        layers=[{0}]
        for _ in range(k):
            layers.append({(x+y)%m for x in layers[-1] for y in Df})
        Y={(x+v)%m for x in X for v in layers[-1]}
        Z={(x-y)%m for x in X for y in P}
        u=[sum((x-y)%m in S for x in X) for y in g]
        eps=Q(1+j%8,10)
        unit=n*len(X)
        data=[]
        up=[0]*m;down=[0]*m
        for word in product(X,repeat=n):
            h=[sum((x-y)%m in S for x in word) for y in g]
            b=set()
            for y in Y:
                d=h[y]*len(X)-u[y]*n
                if d>eps*unit:up[y]+=1
                if -d>eps*unit:down[y]+=1
                if abs(d)>eps*unit:b.add(y)
                # Centered signs in the exponential moment argument
                for sign in (-1,1):
                    if sign*d>eps*unit:
                        V=[sign*eps*Q(len(X)*int((x-y)%m in S)-u[y],4*len(X)) for x in word]
                        assert sum(v-2*v*v for v in V)>=n*eps**2/8
            data.append((word,b,h))
        tax=sum(len(z[1]) for z in data)
        badtotal+=tax
        assert tax==sum(up)+sum(down)
        for t in (up,down):
            for y in Y:
                assert D(t[y])*(D(n)*D(eps.numerator)**2/(8*D(eps.denominator)**2)).exp()<=len(data)
        # Markov and diagonal fibres, using the actually observed average
        cap=Q(2*tax,len(data))
        W=[z for z in data if len(z[1])<=cap]
        proper+=len(W)<len(data)
        assert 2*len(W)>=len(data)
        fibers=defaultdict(dict)
        for w,b,h in W:
            for t in P:fibers[tuple((x-t)%m for x in w)][t]=(w,b,h)
        z,T=max(fibers.items(),key=lambda x:len(x[1]))
        assert 2*len(Z)**n*len(T)>=len(X)**n*len(P)
        nontriv+=len(T)>1
        tx={0}
        for step in range(1,k+1):
            nxt=set()
            for v in tx:
                for a,c in product(T,repeat=2):
                    v2=(v+c-a)%m
                    nxt.add(v2)
                    assert all((x+v2)%m in Y for x in X)
                    G=[T[a][2][(x+v)%m] for x in X]
                    assert G==[T[c][2][(x+v2)%m] for x in X]
                    e0=sum(abs(u[(x+v)%m]*n-h*len(X)) for x,h in zip(X,G))
                    e1=sum(abs(u[(x+v2)%m]*n-h*len(X)) for x,h in zip(X,G))
                    assert max(e0,e1)<=unit*(len(X)*eps+cap)
            tx=nxt
        assert all(sum(abs(u[x]-u[(x+v)%m]) for x in X)<=2*k*len(X)*(len(X)*eps+cap) for v in tx)
    assert nontriv and badtotal and proper
    print('256 sample words/Markov/common-fibre/telescoping tests, non-singleton =',nontriv,'strict good-word filters =',proper)
    with localcontext() as ctx:
        ctx.prec=80
        for i in range(320):
            U=1+D(i)/20 if i<160 else 1+D(r.randrange(10**12))/20
            n=(10**15*U**4).to_integral_value(rounding='ROUND_CEILING')
            k=(10*U).to_integral_value(rounding='ROUND_CEILING')
            assert n/(8*10**6*k*k)>1000*U**2+(8000*k).ln()
            assert n/(8*10**6*k*k)>1000*U**2+8000*k
            assert n*(1000*U**2+1)+1<=10**19*U**6
            assert n*(1000*U**2+D(2).ln())+D(2).ln()<=10**19*U**6
            assert Q(6,5)*(Q(99,100)-Q(4,1000))>Q(118,100)
    print('320 density and sample budget checks')

def stress_mass():
    """Stress the extraction threshold, with m chosen from the lower percentile."""
    rng = Random(23567)
    count = 0
    for _ in range(256):
        M = 2*rng.randrange(3, 20)+1
        A = rng.sample(range(M), rng.randrange(M//2+1, M))
        X = rng.sample(range(M), rng.randrange(3, M))
        c = [sum((x+v) % M in A for x in A) for v in range(M)]
        scores = sorted(c[(x-y) % M] for x in X for y in X)
        m = Q(scores[(len(scores)-1)//100]*5, 6)
        f = [v >= Q(6,5)*m for v in c]
        u = [sum(f[(x-y) % M] for x in X) for y in range(M)]
        assert sum(u[y] for y in X) > Q(99,100)*len(scores)
        for v in range(M):
            mass = sum(u[(y-v) % M] for y in X)
            raw = sum(c[(x-y+v) % M] for x in X for y in X)
            assert mass == sum(f[(x-y+v) % M] for x in X for y in X)
            assert raw >= Q(6,5)*m*mass
            if sum(abs(u[(y-v) % M]-u[y]) for y in X) <= Q(4,1000)*len(scores):
                assert raw > Q(118,100)*m*len(scores)
                count += v != 0
    print('csMassShift: 256 groups, shifted thresholds for', count, 'nonzero shifts')


if __name__ == '__main__':
    run()
    stress_mass()
