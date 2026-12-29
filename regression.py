"""Small independent exact checks, not a proof. Run with python3 -B."""
from fractions import Fraction as Q
from itertools import combinations, product

def dist(x,y):
    return abs(x-y)

def near(x,F):
    return min(dist(x,z) for z in F)

def initialize(S,c):
    def radius(y):
        if not c[y]: return Q(0)
        d = sorted(dist(x,y) for x in S)
        r = min(Q(c[y]+sum(d[:j]),j) for j in range(1,len(d)+1))
        assert sum(max(0,r-a) for a in d)==c[y]
        return r
    radii = {y:radius(y) for y in c}
    F=set()
    for y in sorted(c,key=lambda z:(radii[z],z)):
        if not F or near(y,F)>2*radii[y]: F.add(y)
    assert all(near(y,F)<=2*radii[y] for y in c)
    return F

def opt(X,c):
    return min(sum(c[y] for y in F)+sum(near(x,F) for x in X)
               for k in range(1,len(c)+1) for F in combinations(c,k))

def step(x,F,c):
    b,z=min((c[y]+dist(x,y),y) for y in c)
    G=F.copy()
    if not F or b<near(x,F):
        G.add(z)
    else: b=near(x,F)
    yieldcost=sum(c[y] for y in G-F)+near(x,G)
    assert yieldcost<=b
    A=[c[y] for y in c if 0<b and 4*dist(x,y)<=b]
    if not A: return [(Q(1),G,yieldcost,0)]
    a=min(A)
    assert 4*a>=3*b
    z=min((dist(x,y),y) for y in c if c[y]<=2*a)[1]
    p=Q(1)
    while 2*p*a>b: p/=2
    assert b<=4*p*a and p*c[z]<=b
    return [(p,G|{z},yieldcost+(0 if z in G else c[z]),a),
            (1-p,G,yieldcost,0)]

def online(X,F,c):
    if not X: return Q(0)
    return sum(p*(fee+online(X[1:],G,c)) for p,G,fee,_ in step(X[0],F,c))

def trial(U,c,sets):
    # pair potentials log(3) on equal neighbours; site factors i+2 for bit one
    def weight(b):
        w=3**sum(i==j for i,j in zip(b,b[1:]))
        for i,t in enumerate(b):
            if t: w*=i+2
        return w
    def decode(bits):
        X=tuple(row[b] for row,b in zip(U,bits))
        return tuple(dict.fromkeys(X)) if sets else X
    W={b:weight(b) for b in product((0,1),repeat=len(U))}
    Z=sum(W.values())
    offline=sum(Q(w,Z)*opt(decode(x),c) for x,w in W.items())
    cost=Q(0)
    for a,x in product(W,repeat=2):
        S,X=decode(a),decode(x)
        F=initialize(S,c)
        assert sum(c[y] for y in F)<=2*opt(S,c)
        cost+=Q(W[a]*W[x],Z*Z)*(sum(c[y] for y in F)+online(X,F,c))
    assert offline<=cost<=(32*3+132)*offline
    print('pairs',len(W)**2,'set' if sets else 'indexed','Eopt',offline,'Ealg',cost)
    # One orbit with one doubly represented coordinate and two singletons.
    A=tuple(1-i%2 for i in range(len(U)))
    def mass(x): return W[x]*W[tuple(1-i for i in x)]
    def s(x): return 1+x[0]+x[1]
    L=max(Q(mass(x),mass(x[:i]+(1-x[i],)+x[i+1:])) for x in W for i in (0,1))
    v=sum(Q(4*mass(x),1+s(x)) for x in W)/sum(map(mass,W))
    assert v<=2+L
    print('reciprocal',v,'flip ratio',L)

trial([(0,1),(1,5),(5,8),(1,8)],{0:17,1:50,5:7,8:22},True)
trial([(0,1),(1,5),(5,8),(1,8)],{0:17,1:50,5:7,8:22},False)
trial([(0,1),(1,5),(5,8)],{0:0,1:9,5:13,8:1},False)
F=set()
prices=[]
for _ in range(3):
    p,F,_,a=step(0,F,{0:4096,4:600,64:256})[0]
    prices.append(a)
assert prices==[256,600,4096]
print('three successive high successes:',prices)
print('exact regression PASS')
