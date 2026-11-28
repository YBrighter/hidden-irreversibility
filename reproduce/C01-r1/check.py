#!/usr/bin/env python3
"""Independent C01 exact symbolic certificates and numerical diagnostic tests. No predecessor code used."""
import itertools as it, json, math, pathlib
import sympy as S
import numpy as np
from scipy.special import rel_entr
from scipy.linalg import null_space
Q=S.Rational
results={}
family=[]
for d in range(2,10):
 n=2*d; k=d+1; l=Q(1,4*n); eta=Q(3,4)
 # u_j at j, v_j at d+j. Coordinates are normalized in L2(pi).
 D=S.zeros(n); B=S.zeros(n); R=S.zeros(n); R[0,0]=R[d,d]=1
 for j in range(d): D[j,d+j]=D[d+j,j]=1
 for j in range(d-1): B[d+j,j+1]=1
 B[2*d-1,d]=1
 for j in range(1,d): R[j,2*d-j]=R[2*d-j,j]=1
 e=S.eye(n)[:,0]; J=e*e.T; P=J+l*B
 assert B**3==S.zeros(n) and R**2==S.eye(n) and R*D==D*R and R*P*R==P.T
 # Full signed Hankel rank at cut between observations.
 L=[]; F=[]; x=e.T;y=e
 for j in range(d+1): L.append(x);F.append(y);x=x*D*P;y=D*P*y
 H=S.Matrix.vstack(*L)*S.Matrix.hstack(*F); assert H.rank()==d+1 and P.rank()==d+1
 # Strict outward time probes; all columns full under tested signed midpoint pencil.
 F=[]; x=e
 for j in range(d+1): F.append(x);x=P*(eta*D)*x
 F=S.Matrix.hstack(*F)
 K=F.T*R*F; G=F.T*R*(eta*D)*F
 expect=S.zeros(d+1);expect[0,0]=1;expect[d,d]=(eta*l)**(2*d)
 assert K==expect
 gam=eta**(d+1)*l**d; target=S.zeros(d-1)
 for j in range(d-1):target[j,d-2-j]=gam
 assert G[1:d,1:d]==target
 for s in [-1,1]:
  C=(K+s*G)/2
  # For j=1..d-1 matrix (K+sG) is exactly signed anti-diagonal.
  assert C[1:d,1:d]==s*target/2
 # Direct moment evaluation at arbitrary selected integer gaps, not using F reflection factor.
 # Evaluate 1..d gaps in {1,2,3} exhaustively for smaller d, bounded deterministic subset for larger.
 gs={g:P**g for g in range(1,4)}; checked=0
 for length in range(1,d+2):
  gaps=it.product(range(1,4),repeat=length-1) if d<=5 else it.chain([tuple([1]*(length-1))], (tuple(2 if j==i else 1 for j in range(length-1)) for i in range(length-1)))
  for g in gaps:
   a=e.T*D
   for t in g:a=a*gs[t]*D
   val=(a*e)[0]
   assert val==(l**d if length==k and all(t==1 for t in g) else 0),(d,g,val)
   checked+=1
 # Physical implementation: orthogonal basis in each deterministic label subspace,
 # then spectral conjugation fixing label constants and moving R to actual swaps.
 ones=np.ones(d)/np.sqrt(d); W=np.column_stack((ones,null_space(ones[None,:])))
 U0=np.vstack((W,W))/np.sqrt(2); V0=np.vstack((W,-W))/np.sqrt(2); V=np.column_stack((U0,V0)); RR=V@np.array(R,float)@V.T
 Dphys=np.diag([1]*d+[-1]*d); perm=np.eye(n); UU=np.zeros((n,n)); ps=[]
 for s,offset in [(1,0),(-1,d)]:
  Rblock=RR[offset:offset+d,offset:offset+d]; centered=W[:,1:]; vals,z=np.linalg.eigh(centered.T@Rblock@centered); p=int(sum(vals<0));ps.append(p)
  T=np.eye(d)
  for i in range(p):T[2*i:2*i+2,2*i:2*i+2]=[[0,1],[1,0]]
  vals2,z2=np.linalg.eigh(centered.T@T@centered); assert np.max(abs(vals-vals2))<1e-12
  Lb=np.outer(ones,ones)+centered@z2@z.T@centered.T
  UU[offset:offset+d,offset:offset+d]=Lb;perm[offset:offset+d,offset:offset+d]=T
  assert np.max(abs(Lb@Rblock@Lb.T-T))<1e-12
 Vp=UU@V; PP=Vp@np.array(P,float)@Vp.T
 assert min(PP.flat)>0 and np.max(abs(PP.sum(1)-1))<1e-12 and np.max(abs(PP.sum(0)-1))<1e-12
 assert sum(ps)==d-1 and np.max(abs(perm@PP@perm-PP.T))<1e-12
 assert np.max(abs(Vp@np.array(D,float)@Vp.T-Dphys))<1e-12
 # Independent direct physical future/past recursion for K,G.
 fs=[np.ones(n)];rs=[np.ones(n)]; sensor=float(eta)*np.diag(Dphys)
 for j in range(d):fs.append(PP@(sensor*fs[-1]));rs.append(PP.T@(sensor*rs[-1]))
 fs=np.column_stack(fs);rs=np.column_stack(rs); kn=rs.T@fs/n;gn=rs.T@(sensor[:,None]*fs)/n
 assert np.max(abs(kn-np.array(K,float)))<1e-12 and np.max(abs(gn-np.array(G,float)))<1e-12
 sig=float(np.sum(PP*np.log(PP/PP.T))/n);assert sig>0
 # Parity doubling same-law construction, exact mode proof independent; physical numerical verification.
 alpha=n*min(PP.flat)/2; reset=np.ones((n,n))/n; L0=(PP-alpha*reset)/(1-alpha); big=(1-alpha)*np.block([[L0,np.zeros_like(L0)],[np.zeros_like(L0),L0.T]])+alpha*np.ones((2*n,2*n))/(2*n)
 swap=np.block([[np.zeros((n,n)),np.eye(n)],[np.eye(n),np.zeros((n,n))]])
 assert min(big.flat)>0 and np.max(abs(swap@big@swap-big.T))<1e-12
 def moment(p, f, gaps):
  z=f.copy()
  for g in gaps:z=(z@np.linalg.matrix_power(p,g))*f
  return z.mean()
 for ell in range(1,k+2):
  for gg in [tuple([1]*(ell-1)),tuple([2]*(ell-1))]:assert abs(moment(PP,sensor,gg)-moment(big,np.tile(sensor,2),gg))<1e-12
 family.append({'k':k,'n':n,'linear_rank':d+1,'parity_pairs':sum(ps),'label_pairs':ps,'exact_gap_checks':checked,'gamma':str(gam),'reflection_H_rank':K.rank(),'signed_midpoint_submatrix_rank':target.rank(),'ordinary_sigma_numeric':sig,'min_P_numeric':float(min(PP.flat))})
 print('family k',k,'exact rank',d+1,'parity pairs',sum(ps),'gap checks',checked,flush=True)
results['family']=family
# Independent B03 comparator verification via exact mode matrix. Every selected subset of short contiguous window.
comp=[]
for n in range(3,8):
 j=n-2; ell=2*j+2; mu=Q(1,2); c=Q(1,8); b=Q(3,5); a=1-b*b; z=Q(1,11)
 dp=mu*S.eye(n);dq=mu*S.eye(n)
 for i in range(n-1):dp[i,i+1]=dp[i+1,i]=c;dq[i,i+1]=dq[i+1,i]=Q(5,32) if i==j-1 else c
 hp=S.diag(1,*([z]*(n-1))); hp[j,j+1]=z*b;hp[j+1,j]=-z*b
 hq=S.diag(1,*([z]*(n-1)));hq[j,j]=z*a
 e=S.eye(n)[:,0]; r=e.T
 def all_mom(D,H):
  powers={g:H**g for g in range(1,ell)}
  def calc(g):
   row=r*D
   for t in g:row=row*powers[t]*D
   return (row*e)[0]
  return calc
 mp=all_mom(dp,hp);mq=all_mom(dq,hq);ms=all_mom(dq[:n-1,:n-1],hq[:n-1,:n-1]) if False else None
 # smaller dimension needs its own root.
 es=S.eye(n-1)[:,0]; ds=dq[:n-1,:n-1];hs=hq[:n-1,:n-1]; ps={g:hs**g for g in range(1,ell)}
 def sm(g):
  x=es.T*ds
  for t in g:x=x*ps[t]*ds
  return (x*es)[0]
 count=0
 for last in range(ell-1):
  for subset in it.chain.from_iterable(it.combinations(range(1,last),m) for m in range(last)) if last>0 else [()]:
   seq=(0,)+subset+((last,) if last else ());g=tuple(np.diff(seq));assert mp(g)==mq(g)==sm(g)==mp(g[::-1]);count+=1
 g=tuple([1]*(j-1)+[1,2]+[1]*(j-1));gap=mp(g)-mp(g[::-1]);assert gap==-2*c**(2*j+1)*(1+b*b)*b*z**(2*j+1),(n,g,gap)
 comp.append({'n':n,'ell':ell,'short_moments':count,'witness':str(gap)})
 print('B03 check n',n,'short selected moments',count,flush=True)
results['B03_comparator']=comp
# Floating-point diagnostics for spectral residual bound in abstract conditional half-path distributions.
rng=np.random.default_rng(612); tested=0; min_slack=1e6
for n in range(2,13):
 for p in range(n//2+1):
  R=np.eye(n); idx=np.arange(n)
  for i in range(p):idx[2*i:2*i+2]=[2*i+1,2*i]
  R=R[idx]; pi=np.ones(n)/n
  for m in [2,3,5,9]:
   for _ in range(15):
    F=rng.dirichlet(np.ones(m),n);G=rng.dirichlet(np.ones(m),n);C=F.T@R@G/n; C=(C+C.T)/2
    neg=np.maximum(0,-np.linalg.eigvalsh(C)); N=float(sum(neg[p:])); assert N<=.5+1e-10
    J=float((rel_entr(F,G).sum()+rel_entr(G,F).sum())/(2*n))
    t=math.sqrt(2*N);bound=2*t*math.atanh(t) if t<1 else float('inf');assert J>=bound-1e-11
    min_slack=min(min_slack,J-bound);tested+=1
results['spectral_bound_numeric']={'cases':tested,'min_slack':min_slack,'scope':'abstract conditional distributions, not Markov trajectories; float checks only'}
print('spectral cases',tested,flush=True)
pathlib.Path(__file__).with_name('check_results.json').write_text(json.dumps(results,indent=2)+'\n')
