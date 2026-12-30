"""Rebuild the three vector figures using the author's common figure palette."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
import numpy as np
from plot_style import (BLUE, OCHRE, GREY, BLUE_TEXT, OCHRE_TEXT, BLUE_LIGHT,
                        YELLOW_LIGHT, RULE, MUTED, ink_rc, sans_rc)
from figure_fonts import prepare_sans
from economies import curve
OUT=Path(__file__).resolve().parent.parent/"figures"
OUT.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.size": 11, "axes.labelsize": 11, "axes.titlesize": 11.5,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.linewidth": .65, "xtick.labelsize": 10, "ytick.labelsize": 10,
    "legend.frameon": False, "savefig.bbox": "tight", "pdf.fonttype": 42,
    **ink_rc(), **sans_rc()})
plt.rcParams["font.sans-serif"]=prepare_sans()

def save(fig,name):
    fig.savefig(OUT/(name+".pdf"),pad_inches=.035,metadata={"CreationDate":None})
    plt.close(fig)

def displacement():
    fig,axs=plt.subplots(1,2,figsize=(8.8,2.18),layout="constrained")
    for i,ax in enumerate(axs):
        ax.set(xlim=(-1.65,3.62),ylim=(-.45,2.53))
        ax.axis("off")
        ax.set_title(["(a) Three hires, one payment","(b) Two hires, two payments"][i],pad=3)
        for a,b,s in ([(2,2,0),(1,1,1),(0,0,0)] if not i else [(1,2,1),(0,1,1)]):
            co=[BLUE,OCHRE][i]
            ax.plot([0,2],[a,b],color=co,lw=1.8,linestyle=['-','--'][i])
            ax.text(1,(a+b)/2,str(s),va='center',ha='center',color=[BLUE_TEXT,OCHRE_TEXT][i],
                    bbox=dict(boxstyle="round,pad=.12",fc="white",ec="none"))
        for x,names,mark in [(0,["Other B","Graduate","Other A"],"o"),(2,["Large B","Small firm","Large A"],"s")]:
            for y,label in enumerate(names):
                out=i and ((x==0 and y==2) or (x==2 and y==0))
                col=GREY if out else [BLUE,OCHRE][i]
                ax.scatter([x],[y],s=64,marker=mark,facecolors="white" if out else col,
                           linewidth=1.25,edgecolors=col,zorder=5)
                ax.text(x+(.2 if x else -.2),y,label,va='center',ha='left' if x else 'right',fontsize=11.3)
                if out:
                    ax.text(1,y,"Unemployed" if x==0 else "Vacant",ha="center",va="center",fontsize=10,color=MUTED)
    save(fig,"displacement")

def employment():
    A=curve()
    fig,axs=plt.subplots(1,2,figsize=(8.8,3.07),layout="constrained")
    for idx,ax in enumerate(axs):
        y=1+idx*2
        ax.set(title=["(a) Hires in the two premium cells","(b) Total employment"][idx],
               xlim=(0,1.02),ylim=[(1.89,4.09),(4.98,7.09)][idx],xlabel=r"Subsidy scale $t$",
               xticks=[0,.25,.5,.75,1],xticklabels=['0','0.25','0.50','0.75','1'],
               yticks=np.arange(2+idx*3,4.01+idx*3,.5))
        ax.axhline(2+4*idx,color=RULE,ls=":",lw=1.1)
        for j,(col,title,sty) in enumerate([(BLUE,"Unit logit","-"),(OCHRE,"Mixture","--")]):
            ax.plot(A[:,0],A[:,y+j],color=col,lw=2,ls=sty,label=title)
            ax.plot(1,A[-1,y+j],marker=['o','s'][j],ms=4,color=col)
        ax.legend(loc="upper left",fontsize=10,borderaxespad=.1,handlelength=2.2)
    save(fig,"employment")

def cost():
    fig,axs=plt.subplots(1,2,figsize=(8.8,3.88),layout="constrained")
    for k,ax in enumerate(axs):
        ax.set_aspect("equal")
        ax.set(title=["(a) Joint eligibility","(b) Payment capped at one"][k],
               xlabel="Share of eligible workers",xlim=(0,1),ylim=(0,1),
               xticks=[0,.25,.5,.75,1],yticks=[0,.25,.5,.75,1])
        if not k: ax.set_ylabel("Share of eligible positions")
        for axis in [ax.xaxis,ax.yaxis]:axis.set_major_formatter(PercentFormatter(xmax=1,decimals=0))
        x=np.array([0,1]); line=x if not k else 1-x
        ax.fill_between(x,0,line,color=[YELLOW_LIGHT,BLUE_LIGHT][k])
        ax.fill_between(x,line,1,color=[BLUE_LIGHT,YELLOW_LIGHT][k])
        ax.plot(x,line,color=GREY,lw=1.05)
        for a,b,name,col in ([(.29,.82,'Cover all eligible\nworkers',BLUE_TEXT),(.70,.20,'Cover all eligible\npositions',OCHRE_TEXT)] if not k else
                [(.30,.22,'Pay both\nbonuses',BLUE_TEXT),(.72,.79,'Cover all\nhires',OCHRE_TEXT)]):
            ax.text(a,b,name,fontsize=10.9,ha='center',va='center',color=col)
    save(fig,"coverage")

if __name__=="__main__":
    displacement()
    employment()
    cost()
