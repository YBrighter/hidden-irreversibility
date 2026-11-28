#!/usr/bin/env python3
"""Independent exact finite checks and labeled numerical diagnostics, no author scripts."""
from fractions import Fraction as F
from itertools import product
import sympy as S
import numpy as np
import json, sys, platform
from pathlib import Path
out={}
# Independent sparse row-arrow evaluator for all short selected moments, exact rationals.
lam=F(1,20); eta=F(3,5)
counts=[]
for k in range(3,9):
 d=k-1
 def step(x):
  a,j=x
  if a=='u':return None
  return ('u',j+1) if j<d-1 else ('v',0)
 def moment(gaps):
  x=('v',0); c=eta
  for g in gaps:
   if x==('u',0): # Pi contribution (not encountered in short preterminal steps)
    x=('v',0); c*=eta; continue
   for _ in range(g):
    x=step(x)
    if x is None:return F(0)
   x=('v' if x[0]=='u' else 'u',x[1]);c*=eta*lam**g
  return c if x==('u',0) else F(0)
 num=0
 for npts in range(1,k+1):
  for gaps in product((1,2,3),repeat=npts-1):
   want=eta**k*lam**d if npts==k and all(g==1 for g in gaps) else F(0)
   assert moment(gaps)==want,(k,gaps,moment(gaps),want);num+=1
 # exact matrix representation in mode coordinates, independent of sparse moment enumeration
 N=2*d;e=S.eye(N)[:,0];pi=e*e.T;D=S.zeros(N);B=S.zeros(N);R=S.zeros(N)
 for j in range(d):D[j,d+j]=D[d+j,j]=1
 for j in range(d-1):B[d+j,j+1]=1
 B[2*d-1,d]=1;R[0,0]=R[d,d]=1
 for j in range(1,d):R[j,2*d-j]=R[2*d-j,j]=1
 assert B**3==S.zeros(N) and R*R==S.eye(N) and R*B*R==B.T and R*D==D*R
 P=pi+S.Rational(lam.numerator,lam.denominator)*B; Ds=S.Rational(eta.numerator,eta.denominator)*D
 cols=S.Matrix.hstack(*[(P*Ds)**i*e for i in range(d+1)])
 K=cols.T*R*cols; J=cols.T*R*Ds*cols
 assert K==S.diag(1,*([0]*(d-1)),(S.Rational(3,100))**(2*d))
 gamma=S.Rational(3,5)**k*S.Rational(1,20)**d
 assert J[1:d,1:d]==S.Matrix(d-1,d-1,lambda i,j: gamma if i+j==d-2 else 0)
 A=S.Matrix.vstack(*[e.T*(Ds*P)**i for i in range(d+1)]);Z=S.Matrix.hstack(*[(Ds*P)**i*e for i in range(d+1)])
 assert P.rank()==(A*Z).rank()==k
 counts.append({'k':k,'selected_moments_exact':num,'rank':k,'p_min':k-2,'m_min':2*k-2,'pencil_exact':True})
out['family']=counts
# Actual physical rational 4-state k=3, positive, actual permutation. Walsh basis independent construction.
O=S.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
B=S.zeros(4); B[2,1]=B[3,2]=1; P= S.ones(4,4)/4+S.Rational(1,20)*O*B*O.T
R0=S.eye(4);R0.row_swap(2,3); pi=S.ones(1,4)/4; E=S.Matrix([[S.Rational(4,5),S.Rational(1,5)]]*2+[[S.Rational(1,5),S.Rational(4,5)]]*2)
assert P* S.ones(4,1)==S.ones(4,1) and pi*P==pi and min(P)>0 and R0*P.T*R0==P and P!=P.T and R0*E==E
# exact word probabilities and predictor checks for actual physical model
D=[S.diag(*E[:,i]) for i in range(2)]; one=S.ones(4,1)
def word(P,pi,D,w,gaps=None):
 v=pi*D[w[0]]
 for g,a in zip(gaps if gaps is not None else [1]*(len(w)-1),w[1:]):v=v*(P**g)*D[a]
 return (v*S.ones(P.rows,1))[0]
max_dev=F(0);max_hist=9;word_count=0
# recursive probability rows (transition then emit) not recomputing all matrix products
rows={():pi}
for l in range(1,max_hist+1):
 nr={}
 for prefix,row in rows.items():
  mass=(row*one)[0]; base=row*P if prefix else row
  for a in (0,1):
   new=base*D[a];w=prefix+(a,); p=(new*one)[0]; assert p>0; nr[w]=new;word_count+=1
   val=abs(F(p/mass)-F(1,2));max_dev=max(max_dev,val)
   if l<=2:assert p==S.Rational(1,2**l)
   if l==3:assert p==S.Rational(1,8)*(1+S.Rational(3,5)**3*S.Rational(1,20)**2*(-1)**sum(w))
 for w,row in nr.items():assert (row*one)[0]==(nr[w[::-1]]*one)[0]
 rows=nr
out['physical_k3']={'exact_words_checked':word_count,'max_history':max_hist,'max_predictor_abs_from_half':str(max_dev),'actual_parity_swap':[2,3],'min_transition':str(min(P)),'ordinary_DB':False,'generalized_DB':True}
# independent rational nonuniform stationary positive chain, signed circulation, even sensor. Check zero-step CT proof.
pi=S.Matrix([[S.Rational(1,4),S.Rational(1,4),S.Rational(1,2)]])
flux=pi.T*pi+S.Rational(1,64)*S.Matrix([[0,1,-1],[-1,0,1],[1,-1,0]])
P=S.diag(*[1/v for v in pi])*flux; R=S.Matrix([[0,1,0],[1,0,0],[0,0,1]])
E=S.Matrix([[S.Rational(1,5),S.Rational(4,5)]]*2+[[S.Rational(3,5),S.Rational(2,5)]])
star=lambda P,pi:S.diag(*[1/v for v in pi])*P.T*S.diag(*pi)
assert pi*P==pi and min(P)>0 and R*star(P,pi)*R==P and P!=star(P,pi)
alpha=S.Rational(1,4);L=(P-alpha*S.ones(3,1)*pi)/(1-alpha); pi2=pi.row_join(pi)/2
K=S.diag(L,star(L,pi)); P2=(1-alpha)*K+alpha*S.ones(6,1)*pi2
E2=E.col_join(E);R2=S.zeros(6);R2[:3,3:]=S.eye(3);R2[3:,:3]=S.eye(3)
assert min(P2)>0 and pi2*P2==pi2 and R2*star(P2,pi2)*R2==P2 and R2*E2==E2
D=[S.diag(*E[:,i]) for i in range(2)];D2=[S.diag(*E2[:,i]) for i in range(2)]
num=zero=0
# selected gaps 0/1/2, stochastic independent readings even on zero Poisson count
for l in range(1,5):
 for w in product(range(2),repeat=l):
  for gaps in product((0,1,2),repeat=l-1):
   v=word(P,pi,D,w,gaps); assert v==word(P2,pi2,D2,w,gaps)==word(P,pi,D,w[::-1],gaps[::-1]);num+=1;zero+=0 in gaps
out['dilation']={'exact_selected_gap_cylinders':num,'including_zero_gap':zero,'nonuniform_pi':list(map(str,pi)),'min_doubled_transition':str(min(P2)),'positive_offdiag_generator':True,'CTMC_method':'Q=P-I, Q2=P2-I; exact coefficients checked through selected gaps 0,1,2, not proof of all gaps'}
# numerical abstract conditional-law diagnostic (NOT actual Markov path sample).
rng=np.random.default_rng(20261128); checks=0; margin=float('inf')
for trial in range(600):
 n=int(rng.integers(2,12));r=int(rng.integers(1,9)); p=int(rng.integers(0,n//2+1));a=int(rng.integers(2,10))
 perm=np.arange(n);h=rng.uniform(-1,1,n)
 for j in range(p):perm[2*j]=2*j+1;perm[2*j+1]=2*j;h[2*j+1]=h[2*j]
 R=np.eye(n)[perm];D=np.diag(h);F0=rng.dirichlet(np.ones(a),n);G0=rng.dirichlet(np.ones(a),n);g=rng.uniform(-1,1,(a,r));Fv=F0@g/np.sqrt(n);Gv=G0@g/np.sqrt(n);M=(Fv+Gv)/2;H=(Fv-Gv)/2
 C=M.T@R@M-H.T@R@H;J=M.T@R@D@M-H.T@R@D@H;tv=np.abs(F0-G0).sum(axis=1)/2;tv2=np.mean(tv**2)
 c=np.linalg.eigvalsh(C)[::-1];j=np.linalg.eigvalsh(J)[::-1];p0=min(p,r);x=max(0,np.maximum(j[p0:],0).sum()+np.maximum(-j[:r-p0],0).sum()-c[:r-p0].sum())/(2*r)
 assert x<=tv2+1e-12; margin=min(margin,tv2-x)
 s=np.linalg.svd(J,compute_uv=False)[-1]; old=max(0,r-p)/r*max(0,s*s/r-np.linalg.norm(C,2));assert old<=2*tv2+1e-12
 fc=F0/np.sqrt(n);gc=G0/np.sqrt(n);ca=(gc.T@R@fc+fc.T@R@gc)/2;N=np.maximum(-np.linalg.eigvalsh(ca)[p:],0).sum();assert 2*N<=tv2+1e-12;checks+=3
out['abstract_numeric_diagnostics']={'trials':600,'inequality_checks':checks,'min_TV2_minus_increment_x':margin,'scope':'random conditional mixtures, uniform hidden weights, not necessarily Markov realizable; floating checks only'}
out['runtime']={'python':sys.version,'sympy':S.__version__,'numpy':np.__version__,'platform':platform.platform()}
print(json.dumps(out,indent=2)); Path(__file__).with_name('check_results.json').write_text(json.dumps(out,indent=2)+'\n')
