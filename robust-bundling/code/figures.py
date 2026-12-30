"""Reproduce the paper's figures and numerical values, starting from the primitives.

From the project root, run python code/figures.py. Figures are vector PDFs.
The calculation works with population quantiles, without simulation.
"""
from pathlib import Path
from math import exp, log1p, e
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.integrate import quad
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
import plot_style as ps
from plot_style import (BLUE, OCHRE, GREY, BLUE_TEXT, OCHRE_TEXT,
                        BLUE_LIGHT, MUTED, RULE)

OUT = Path(__file__).resolve().parent.parent / "figures"
ps.use()

def save(fig, name):
    ps.save(fig, OUT / (name + ".pdf"))
    plt.close(fig)

def constants():
    t = brentq(lambda q: -log1p(-q) - q - q*q, .4, .95, xtol=1e-14)
    x = brentq(lambda y: exp(y) + y*exp(-y)-1-2*y, .4, 1.4, xtol=1e-14)
    cm = e*(1-(1+x)*exp(-x))/(exp(x)-1)
    return {"Regular":(t,t*(1-t)), "MHR":(1-exp(-x),cm), "Uniform":(.5,.5)}

def declining_buyers():
    q=.48
    s=10
    fig,(a,b)=plt.subplots(1,2,figsize=(8.8,3.03),layout="constrained")
    t=np.linspace(0,q,150)
    a.fill_between(t,0,4*t,color=BLUE_LIGHT)
    a.plot([0,1],[0,4],lw=2,color=BLUE)
    a.plot([0,q],[2*q,2*q],lw=1.7,color=OCHRE)
    a.plot([q,q],[0,4*q],lw=1.1,color=RULE,ls=":")
    a.annotate("Mean value 0.96",(.39,.96),(.53,.51),color=OCHRE_TEXT,fontsize=9.5,
               arrowprops=dict(arrowstyle="-",color=OCHRE,lw=.85))
    a.text(.035,3.48,"Lowest 48% of values",color=BLUE_TEXT,fontsize=10,va="center")
    a.annotate("",(.31,.50),(.18,3.28),arrowprops=dict(arrowstyle="->",color=BLUE,lw=1))
    a.set(title="One general-interest channel",xlabel="Share of households, from lowest value up",
          ylabel="Value",xlim=(0,1),ylim=(0,4.18),xticks=[0,.25,.48,.75,1],yticks=range(5))
    a.xaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    p=np.linspace(0,2*s,501)
    b.plot(p,p*(1-p/(2*s)),color=BLUE,lw=2,zorder=4,label="Guaranteed revenue")
    p1,p2=2*s*q,2*s*(1+q)
    b.plot([0,p1,p1,p2,p2,32],[0,p1,p1*(1-q),p2*(1-q),0,0],
           color=GREY,lw=1.65,ls="--",label="One joint distribution",zorder=2)
    b.scatter([p1,p2],[p1,p2*(1-q)],color=GREY,s=15,zorder=5)
    b.scatter([p1,p2],[p1*(1-q),0],facecolors="white",edgecolors=GREY,s=16,zorder=3,clip_on=False)
    b.scatter([s],[s/2],s=30,color=OCHRE,zorder=6)
    b.annotate(f"Price {s}, revenue {s/2:.2f}",(s,s/2),(15,5.7),color=OCHRE_TEXT,fontsize=9.5,
               arrowprops=dict(arrowstyle="-",lw=.75,color=OCHRE))
    b.set(title="Ten general-interest channels",xlabel="Bundle price",ylabel="Revenue per household",
          xlim=(0,32),ylim=(0,17),xticks=range(0,31,5),yticks=range(0,17,4))
    b.legend(loc="upper left",fontsize=9.25,borderaxespad=.15)
    save(fig,"channels")

def guarantee(r,c):
    R=np.r_[0,np.cumsum(np.sort(r)[::-1])]
    return np.maximum(R[1:],R[:-1]+c*(R[-1]-R[:-1]))/R[-1]

def concentration():
    fig,axs=plt.subplots(1,2,figsize=(8.8,3.15),layout="constrained")
    cs=constants()
    k=np.arange(1,11)
    for a,r,title in zip(axs,[np.ones(10),np.r_[4,np.repeat(2/3,9)]],
                         ["All ten channels earn the same revenue","One channel earns 40% of revenue"]):
        for label,c,col,marker,linestyle in [("MHR",cs["MHR"][1],BLUE,"o","-"),
                ("Regular",cs["Regular"][1],OCHRE,"s","--"),("Unrestricted",0,GREY,"^","-.")]:
            g=guarantee(r,c)
            a.plot(k,g,lw=1.75,ls=linestyle,color=col,marker=marker,markersize=4.25,label=label)
            print(title,label,(100*g).round(3))
        a.set(xlim=(.8,10.3),ylim=(0,1.055),xlabel="Number of bundles $K$",
              title=title,xticks=k,yticks=np.arange(0,1.01,.2),ylabel="Share of separate revenue")
        a.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
        a.legend(loc="lower right",fontsize=9.5,borderaxespad=.35)
    save(fig,"guarantees")

def specialist(u,z):
    # Quantile in the four-channel example, z = 0 or 9/20.
    a=.9/(.375-.25*z)
    b=a*(1-2*z)/(2*(.75-z))
    if u<=z: return a*u
    if u<=.75:return (.9-b*(.75-u)**2)/(1-u)
    return 3.6+14.4*(u-.75)

def pooling(t,z):
    if t<=0 or t>=1: return 0.
    integ=quad(lambda u:specialist(u,z),0,t,points=[z,.75],epsabs=1e-12)[0]
    return 4*t*(1-t)+(1-t)*integ/t

def specialization():
    fig,(a,b)=plt.subplots(1,2,figsize=(8.8,3.12),layout="constrained")
    u=np.linspace(0,1,1001)
    b.axhline(2.4,ls="--",lw=1.4,color=GREY)
    b.text(.434,2.3948,"Golf channel sold alone",color=MUTED,fontsize=9.5,va="top")
    for z,col,txt,name,ls in [(0,BLUE,BLUE_TEXT,"Market A","-"),(.45,OCHRE,OCHRE_TEXT,"Market B","-.")]:
        y=np.array([specialist(x,z) for x in u])
        a.plot(1-u,(1-u)*y,label=name,color=col,lw=1.95,ls=ls)
        assert np.argmax((1-u)*y)==750
        assert abs(specialist(.75,z)-3.6)<1e-10
        assert np.min(np.diff(y,2))>-1e-10
        assert np.max(np.diff((1-u)*y,2))<1e-10
        ts=np.linspace(.38,.67,501)
        g=np.array([pooling(t,z) for t in ts])
        b.plot(ts,g+1,lw=2,ls=ls,color=col)
        sol=minimize_scalar(lambda t:-pooling(t,z),bounds=(.001,.999),method="bounded",
                            options={"xatol":1e-13})
        t,y0=sol.x,1-sol.fun
        print(name,"best t, price of mixed bundle, total revenue",t,(y0-1)/(1-t),y0)
        b.scatter([t],[y0],color=col,s=20,zorder=5)
        b.text(t,y0+(.005 if z else -.015),f"{y0:.3f}",ha="center",color=txt,fontsize=9.5)
    a.scatter([.25],[.90],color=GREY,s=24,zorder=5)
    a.text(.295,.94,"Price 3.60, revenue 0.90",color=MUTED,fontsize=9.35)
    a.set(xlabel="Share buying the golf channel",title="Golf channel sold alone",ylabel="Revenue per household",
          xlim=(0,1),xticks=np.arange(0,1.01,.25),ylim=(0,1.035))
    a.xaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    a.legend(loc="lower center",fontsize=9.5)
    b.set(title="One general-interest channel sold alone",xlabel="Share allowed to decline the bundle $t$",
          ylabel="Total guaranteed revenue",xlim=(.38,.67),ylim=(2.28,2.45),
          xticks=np.arange(.4,.66,.05),yticks=[2.28,2.32,2.36,2.4,2.44])
    b.xaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    save(fig,"specialist")

if __name__=="__main__":
    for name,(t,c) in constants().items():
        print(name, "t, sale, multiplier, guaranteed share",t,1-t,c/(1-t),c)
    declining_buyers()
    concentration()
    specialization()
