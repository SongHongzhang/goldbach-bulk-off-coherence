from decimal import Decimal as D, getcontext
getcontext().prec=460
q=D(1)/16
def row(i,m):
    z=q**i
    return [((1+z*2**(2*j+1))/(1+z*2**(2*j))).ln()/D(2).ln() for j in range(2*m)]
for m in range(1,12):
    n=2*m
    A=[row(i,m)+[D(int(i==0))] for i in range(m+1)]
    for r in range(1,m):
        A.append([D(2)**(2*r*j) for j in range(n)]+[D(0)])
    for i in range(n):
        h=max(range(i,n),key=lambda j:abs(A[j][i]))
        A[i],A[h]=A[h],A[i]
        A[i]=[x/A[i][i] for x in A[i]]
        for j in range(n):
            if i!=j:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    c=[a[-1] for a in A]
    f=lambda i:sum(x*y for x,y in zip(c,row(i,m)))
    low=max(abs(f(i)-int(i==0)) for i in range(m+1))
    tail=[(-1)**m*f(i) for i in range(m+1,26)]
    print(m,'%.5f'%sum(map(abs,c)),format(low,'.3E'),format(max(tail),'.3E'),min(tail)>0)
