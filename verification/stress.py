"""Independent finite stress tests of the two-buyer lower-bound proof.
No imports of the author's implementation. Small cases do NOT prove the theorem.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement, permutations
from random import Random
from collections import Counter
from json import dumps
if not __debug__:
    raise SystemExit("Run without -O.")
rng = Random(254712026)
results = Counter()

def bad(k,s,K): return (k+2*s) % K in (0,K-1)
def safe(k):
    K = 2*len(k)+2
    return next(s for s in range(len(k)+1) if not any(bad(a,s,K) for a in k))
def snap(a,s,K): return max(0,(a+2*s)//K*K-2*s)
def code(k): return tuple(snap(a,safe(k),2*len(k)+2) for a in k)
def D(z): return 4-Q(5,2)/min(max(z,Q(5,8)),Q(5,6))
def A(t): return Q(5,2)/(4-t)
def b(k,L): return tuple(D(Q(a,L)) for a in code(k))
def shifts():
    for d in range(1,6):
        K=2*(d+1)
        for a in range(2*K+1):
            assert sum(bad(a,s,K) for s in range(d+1))==1
            for s in range(d+1):
                t=snap(a,s,K); assert 0<=a-t<K
                if not bad(a,s,K):
                    assert all(snap(c,s,K)==t for c in range(max(0,a-1),a+2))
        for k in product(range(K),repeat=d):
            s=safe(k)
            assert s<=d and all(not bad(a,s,K) for a in k)
            results['shift_vectors']+=1

def match_test():
    # For each least-safe shift and mandatory positive coordinate, compare
    # the exact matching formulation to brute force over the entire box.
    for d in range(1,6):
        K=2*(d+1);L=2*K
        for _ in range(16):
            a=[rng.randrange(L+1) for _ in range(d)]
            opts=[{c:rng.randrange(-3,4) for c in range(max(0,t-1),min(t+1,L)+1)} for t in a]
            byshift={}
            for k in product(*opts):
                s=safe(k)
                assert code(k)==tuple(snap(v,s,K) for v in a)
                total=sum(opt[y] for opt,y in zip(opts,k))
                for w in range(d):
                    if k[w]>0:
                        byshift[s,w]=max(total,byshift.get((s,w),total))
            for s,w in product(range(d+1),range(d)):
                allowed=[{k:v for k,v in opt.items() if not bad(k,s,K) and (k or i!=w)} for i,opt in enumerate(opts)]
                best=None
                if all(allowed):
                    base=[max(g.values()) for g in allowed]
                    # Each smaller shift must be assigned to a different coordinate.
                    for perm in permutations(range(d),s):
                        gross=sum(base)
                        for q,i in enumerate(perm):
                            gains=[v for k,v in allowed[i].items() if bad(k,q,K)]
                            if not gains: break
                            gross+=max(gains)-base[i]
                        else:
                            if best is None or gross>best:best=gross
                assert best==byshift.get((s,w)),(a,opts,s,w,best,byshift.get((s,w)))
                results["matching_cases"]+=1

def bags(d,L,c,check_prices):
    N=d*L; M=3*N+1; B=M*N
    masks=list(range(1<<(2*N)))
    selected=[tuple(i for i in range(2*N) if t>>i&1) for t in masks]
    counts=[tuple(sum(t>>j&1 for j in range(i*L,(i+1)*L)) for i in range(d)) for t in masks]
    noise=[Q(rng.randrange(1,16),64) for i in range(2*N)]
    # Values in units of 1/64. Clause coefficients are scaled separately by |S|.
    vals=[];bases=[];supports=[]
    for t,picks in enumerate(selected):
        k=counts[t]; l=sum(k); out=c[k]
        base=(B if l else 0)+M*sum(ki*(2*L+1-ki) for ki in k)+sum(out[(j-N)//L] for j in picks if j>=N)
        scale=max(l,1); co=[0]*(2*N)
        for j in picks:
            share=(Q(B,l)+M*(2*L+1-k[j//L])) if j<N else out[(j-N)//L]
            z=scale*64*(share+noise[j]);assert z.denominator==1; co[j]=int(z)
        raw=64*(base+sum(noise[j] for j in picks))
        assert Q(raw).denominator==1 and sum(co)==scale*raw
        bases.append(base);vals.append(int(raw));supports.append((scale,co))
    assert vals[0]==0
    for t in masks:
        scale,co=supports[t]
        for u in masks:
            assert sum(co[i] for i in selected[u])<=scale*vals[u]
            if t&u==t:assert vals[t]<=vals[u]
            results['clause_pairs']+=1
        for j in range(N):
            if not (t>>j&1):assert bases[t|1<<j]>bases[t]+2
    # Adjusted costs p-noise, including ties at every cardinal slope and bonus.
    for p in check_prices:
        centers=[]
        for i in range(d):
            r=sorted(p[i*L:(i+1)*L])
            g=[M*h*(2*L+1-h)-sum(r[:h]) for h in range(L+1)]
            centers.append([j for j,gj in enumerate(g) if gj==max(g)])
        u=[bases[t]-sum(p[j] for j in selected[t]) for t in masks]
        top=max(u)
        for t,x in enumerate(u):
            if x!=top:continue
            # Every optimum and every tied choice of a, not just one witness.
            assert all(abs(ki-ai)<=1 for ki,cl in zip(counts[t],centers) for ai in cl)
            results['demand_optimizers']+=1
        results['demand_queries']+=1

def supports_and_demand():
    d,L=1,3;N=3;M=3*N+1
    ic=list(combinations_with_replacement([0,19,20,21,39,40,41,59,60,61,89,90,91,999],3))
    oc=list(combinations_with_replacement([0,1,3,4],3))
    # All binary count functions, including those not representable by any 79-Lipschitz F.
    for pattern in product((0,3),repeat=L):
        c={(h,):((3,)+pattern)[h:h+1] for h in range(L+1)}
        bags(d,L,c,(i+o for i in ic for o in oc))
    d,L=2,2
    for _ in range(8):
        c={k:tuple(rng.choice([0,3]) for i in range(d)) for k in product(range(L+1),repeat=d)}
        c[0,0]=(3,3)
        p=[tuple(rng.choice([0,1,2,3,26,52,104,105,999]) for j in range(2*d*L)) for _ in range(256)]
        bags(d,L,c,p)

def sale_checks():
    # Integrate the first buyer exactly: thresholds have denominator L*5,
    # so each open U-cell of width 1/5 has constant demand for each rotation.
    # Conditional on the opposite block, integrate W using its exact CDF.
    L=6;d=2
    def group_law(z):
        law=Counter()
        for r,f in product(range(L),range(5)):
            u=Q(2*f+1,10)
            survived=tuple(Q((j+r)%L+u,L)<t for j,t in enumerate(z))
            law[survived]+=Q(1,L*5)
        assert sum(law.values())==1
        assert [sum(p for s,p in law.items() if s[j]) for j in range(L)]==z
        return list(law.items())
    for _ in range(15):
        z=[[Q(rng.randrange(1,L*5),L*5) for j in range(L)] for i in range(d)]
        opposite=[group_law([Q(rng.randrange(1,L*5),L*5) for j in range(L)]) for i in range(d)]
        # Explicitly include the empty-input override.
        cross=Counter()
        for (s,ps),(t,pt) in product(*opposite):
            k=(sum(s),sum(t));u,v=b(k,L)
            h=(1-v,u) if any(k) else (1,1)
            cross[h]+=ps*pt
        for i in range(2):
            own=group_law(z[i]);H=sum(h[i]*p for h,p in cross.items())
            for j in range(L):
                q=0
                for s,ps in own:
                    for h,ph in cross.items():
                        # unsold by buyer 1 means inactive contributes zero,
                        # own read contributes 1, opposite read contributes h_i
                        q+=ps*ph*(1 if not s[j] else (1+h[i])*Q(1,5))
                assert 1-q==z[i][j]*(4-H)/5
                results['sales_identities']+=1
    # Positive root with theorem-scale constants; counts are exact because
    # common thresholds in each group are integer multiples of 1/L.
    L=6*10**6
    KY=(3*L//4,4*L//5); KX=code(KY)
    zX,zY=([Q(k,L) for k in ks] for ks in (KX,KY))
    x,y=([D(z) for z in zz] for zz in (zX,zY))
    bx=b(KX,L)
    def F(v):return tuple(y[i]+(v[1-i]-bx[1-i])/4 for i in range(2))
    assert all(0<=vv<=1 for c in product((0,1),repeat=2) for vv in F(c))
    HX,HY=b(KY,L),F(bx)
    for z,h in zip(zX+zY,HX+HY):
        assert A(h)==z and 1-z*(4-h)/5==Q(1,2)
    resid=max(abs(a-b) for a,b in zip(x,F(x)))
    assert 0<resid<=Q(3388,10**6)<Q(1,88)
    results['theorem_scale_residual']=str(resid)

if __name__=='__main__':
    shifts();match_test();supports_and_demand();sale_checks()
    print(dumps(dict(results),sort_keys=True))
