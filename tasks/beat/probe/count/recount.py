"""The count of S-1542 again (the beat at the head of a call rounded correctly, `head + k * one`), next to two other heads:
the double of a host that computes n * tempo / 60 / rate, and CLAP's whole number of 2^-31 (to the nearest)."""
import math
from fractions import Fraction as F
rates=(44100,48000,96000); bpms=[40,60,72,80,85,90,97,100,104,110,113,120,123,125,128,133,140,144,150,160,174,180,200,240]; cuts=(64,128,512,1000)
for grid,name in ((4,'16ths'),(16,'64ths'),(3,'triplets')):
    late=[0,0,0]; n=0
    for r in rates:
        for b in bpms:
            one=b/(60.0*r)
            for m in range(1,int(b*grid*32/60)+1):
                p=F(m*60*r,b*grid); s=math.ceil(p)
                for c in cuts:
                    h=s//c*c; k=s-h; n+=1
                    x=h*b/60/r
                    for i,head in enumerate((float(F(h*b,60*r)),x,round(x*2**31)/2**31)): late[i]+=math.floor((head+k*one)*grid)<m
    print(name,n,'late with a head rounded correctly / computed by a host / of CLAP:',late)
