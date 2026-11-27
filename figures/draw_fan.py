"""Projected facet normals and the coherent paths of a tetrahedron."""
from pathlib import Path
from math import atan2, cos, sin, pi

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
out = root / "paper" / "figures"
out.mkdir(exist_ok=True)
fig, (fan, cycle) = plt.subplots(1,2,figsize=(6.25,2.55),layout="constrained")
normals = [(2,1),(1,2),(-1,0),(0,-1)]
faces = [0,3,1,2]
paths = ["0123","023","03","013"]
angles = [atan2(y,x) % (2*pi) for x,y in normals]
for k,(angle,face,path) in enumerate(zip(angles,faces,paths)):
    u,v = cos(angle),sin(angle)
    fan.annotate("", xy=(u,v), xytext=(0,0),
                 arrowprops=dict(arrowstyle="-|>", color="#93502f", lw=1.35))
    fan.text(1.10*u,1.10*v,rf"$F_{face}$",ha="center",va="center",fontsize=9)
    theta = (angle + (angles[(k+1)%4] if k<3 else angles[0]+2*pi))/2
    rad = .74
    fan.text(rad*cos(theta),rad*sin(theta),path,ha="center",va="center",fontsize=9)
fan.set(xlim=(-1.3,1.3),ylim=(-1.29,1.28),title="Section objectives")
xy = [(0,1),(-1,0),(0,-1),(1,0)]
for k,((x,y),path) in enumerate(zip(xy,paths)):
    a,b=xy[(k+1)%4]
    cycle.plot([x,a],[y,b],color="#355a71",lw=1.6,zorder=0)
    cycle.text(x,y,path,ha="center",va="center",fontsize=10,
               bbox=dict(boxstyle="round,pad=.24",facecolor="white",
                         edgecolor="#355a71",linewidth=.9))
    cycle.text(.62*(x+a),.65*(y+b),rf"$F_{faces[(k+1)%4]}$",
               ha="center", va="center", fontsize=9)
cycle.set(xlim=(-1.32,1.32),ylim=(-1.29,1.28),title="Facet flips")
for ax in (fan,cycle):
    ax.set_aspect("equal")
    ax.axis("off")
fig.savefig(out / "fan.pdf",facecolor="white")
plt.close(fig)
