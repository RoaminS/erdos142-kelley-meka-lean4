# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
"""Relative Chang via bad-frequency recursion, and finite cyclic smoothing."""
from math import pi, exp
from cmath import exp as cexp
from random import Random
from fractions import Fraction
from itertools import product
r=Random(331421)
def run():
    steps=0
    for i in range(320):
        m=[19,21,25,27,33,35,39,45,63,69,75][i%11]
        G=range(m)
        root=[cexp(2j*pi*t/m) for t in G]
        def F(v):return [sum(w*root[(a*x)%m] for x,w in enumerate(v)) for a in G]
        def ft(S):return F([int(x in S)/len(S) for x in G])
        def push(v,S):
            return [sum(v[(x-y)%m] for y in S) for x in G]
        def ball(L,w):return {x for x in G if all(min(a*x%m,-a*x%m)<=m*w for a in L)}
        P=set(r.sample(G,r.randint((m+1)//2,m)))
        T=set(r.sample(sorted(P),r.randint(1,max(1,len(P)//8))))
        Q={0}
        for j in r.sample(G,r.randrange(1,m//3)):
            Q.update([j,-j%m])
        if i%2==0:Q=set(G)
        D=r.randint(2,7)
        R=set(P)
        for _ in range(D):R={(x+y)%m for x in R for y in Q}
        mu=[int(x in R) for x in G]
        for _ in range(D):mu=push(mu,Q)
        assert all(mu[x]==len(Q)**D for x in P)
        assert sum(mu)==len(R)*len(Q)**D
        assert len(R)<=2*len(P)
        nu=[v/sum(mu) for v in mu]
        fq,ftt=ft(Q),ft(T)
        assert all(abs(n-w*z**D)<1e-8 for n,w,z in zip(F(nu),ft(R),fq))
        omega=[z.conjugate()/abs(z) if abs(z)>1e-9 else 0 for z in ftt]
        L=[]
        p=[1.0]*m
        eta=r.randrange(1,8)/100
        zeta=r.randrange(1,12)/100
        def dist(a,x):return abs(1-root[a*x%m])
        SQ={a for a in G if abs(fq[a])>=.5-1e-10}
        # Also test the translation and small-angle estimates with nonregular Q.
        for x in G:
            missing=sum((y+x)%m not in Q for y in Q)
            lost=sum((y-x)%m not in Q for y in Q)
            assert missing==lost
            assert all(abs(fq[a])*dist(a,x)*len(Q)<=lost+missing+1e-8 for a in G)
            assert all(dist(a,x)*len(Q)<=4*lost+1e-8 for a in SQ)
            assert all(dist(a,x)*m<=16*min(a*x%m,-a*x%m)+1e-8 for a in G)
        ST={a for a in G if abs(ftt[a])>=.5-1e-10}
        for j in range(D+1):
            X={x for x in G if all(dist(a,x)<=eta+1e-10 for a in L) and all(dist(a,x)<=zeta+1e-10 for a in SQ)}
            bad={a for a in G if any(dist(a,x)>zeta+j*eta+1e-9 for x in X)}
            corr=F([v*w for v,w in zip(nu,p)])
            assert abs(corr[0]-1)<=(2**j-1)/2**D+1e-8
            assert all(abs(corr[a])<=2**(j-D)+1e-8 for a in bad)
            assert sum(p[x] for x in T)>=len(T)*exp(j/32)-1e-8
            if j:
                assert all((b+sgn*a)%m in oldbad for b in bad for sgn in [-1,0,1])
                assert all(abs(corr[b]-(prev[b]+(omega[a]*prev[(b+a)%m]+omega[a].conjugate()*prev[(b-a)%m])/16))<1e-7 for b in G)
            if not bad&ST or j==D:break
            oldbad=bad;prev=corr
            a=min(bad&ST)
            L.append(a)
            for x in G:p[x]*=1+(omega[a]*root[a*x%m]).real/8
            steps+=1
        assert len(set(L))==len(L)
        # Exact smoothed mass vs Fourier expression
        A=set(r.sample(G,r.randint(1,m)))
        X=set(r.sample(G,r.randint(1,m)))
        k=1+i%6
        def diff(S):return [sum((x+t)%m in S for x in S) for t in G]
        def conv(u,v):return [sum(u[y]*v[(j-y)%m] for y in G) for j in G]
        v=conv(diff(A),diff(X))
        for _ in range(k):v=conv(v,diff(T))
        norm=len(X)**2*len(T)**(2*k)
        mass=[len(A)**2/m*abs(z)**2*abs(w)**2 for z,w in zip(ft(A),ft(X))]
        assert sum(mass)<=len(A)+1e-8
        assert all(abs(v[j]/norm-sum(mass[b]*abs(ftt[b])**(2*k)*root[b*j%m].real for b in G))<1e-7 for j in G)
        B=ball(ST,Fraction(1,8))
        err=max([dist(b,x) for b in ST for x in B]+[0])
        assert abs(sum(v[z] for z in B)-v[0]*len(B))<=norm*len(B)*(len(A)*(err+2*4**-k)+1e-8)
        assert sum(v[z] for z in B)<=norm*len(A)*max(sum((y+z)%m in A for z in B) for y in G)
    for j in range(320):
        L=Fraction(j,17)
        k=-(-10*(1+L)//1)
        D=-(-10**22*(1+L)**6//1)
        assert Fraction(D,32)>10**19*(1+L)**6+4
        assert 200*4**(-k)<.98*exp(-float(L))
        epsilon=Fraction(1,10**6*(j+1))
        beta=980000*epsilon
        eta=epsilon/D
        h=epsilon/(100*(j+1))
        radius=Fraction(j+1,320)
        w=h*radius/(100*D)
        assert 16*w<=eta<=4*epsilon
        assert 4*epsilon+D*eta<=beta/100
    assert steps>200
    print('320 exact domination and smoothing tests, 320 spectral tests, relative insertions',steps)
if __name__=='__main__':run()
