# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
from random import Random
from fractions import Fraction as Q
from math import comb
r=Random(471)
for i in range(320):
 N=3+i%55; M=2*N+1
 A=set()
 for x in r.sample(range(1,N+1),N):
  if all(2*x-y not in A and 2*y-x not in A for y in A):A.add(x)
 assert all(x==z for x in A for z in A if ((x+z)*(N+1))%M in A)
 S=set(r.sample(range(M),i%6));d=len(S);c=i%(M+1)
 w=Q(r.randrange(1,60),100)
 def G(x):return max([min(x*a%M,-x*a%M) for a in S]+[0])
 B={x for x in range(M) if G(x)<=w*M}
 assert len(B)>=M*(w/2)**d
 assert sum(G(x)<=2*w*M for x in range(M))<=5**d*len(B)
 assert {x%M for x in range(1,M+1) if G(x+M-c)<=w*M}=={(x+c)%M for x in B}
 assert all(G(x-y)<=G(x)+G(y) for x in B for y in B)
 p=200+i
 assert comb(2*p,p)*Q(4,5)**p>=Q(101,100)**(2*p)*(2+100*Q(6,5)**(2*p))
print('320 embeddings, volume, doubling, phase and window tests, 320 junction tests')

