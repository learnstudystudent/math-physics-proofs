"""Vector drawings of the five representatives and the critical profile."""
from pathlib import Path
from math import cos,sin,pi,exp,sqrt
import cubic_graphs
from prove_cubic import INPUT
root=Path(__file__).resolve().parent
ink='#1d344b'
accent='#6d40a1'
teal='#006e67'
grey='#8394a2'


def edge(x,y,X,Y,c=ink,w=1.2,dashed=False):
    dash=' stroke-dasharray="3.2,2.8"' if dashed else ''
    return f'<line x1="{x}" y1="{y}" x2="{X}" y2="{Y}" stroke="{c}" stroke-width="{w}"{dash}/>'


def label(x,y,t,c=ink,size=10,anchor="middle"):
    return f'<text x="{x}" y="{y}" font-family="Libertinus Serif" font-weight="bold" font-size="{size}" text-anchor="{anchor}" fill="{c}">{t}</text>'


def dot(x,y,r,c):
    return f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}"/>'


def save(name,w,h,body):
    a=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">']
    (root/(name+'.svg')).write_bytes(('\n'.join(a+body+['</svg>'])+'\n').encode('utf8'))


def graphs():
    v5=[None]*8
    for i,k in enumerate([0,2,6,5,1,4,7,3]):
        theta=2*pi*i/8-3*pi/8
        v5[k]=(72+55*cos(theta),50+42*sin(theta))
    pos=[
        [(10,50),(58,50),(34,14),(34,86),(110,14),(110,86),(86,50),(134,50)],
        [(41,46),(14,87),(14,13),(72,46),(72,87),(130,13),(103,46),(130,87)],
        [(10,12),(42,50),(10,88),(77,12),(77,50),(77,88),(132,26),(132,74)],
        [(19,11),(125,11),(42,29),(19,89),(102,29),(125,89),(42,71),(102,71)],
        v5]
    for G in cubic_graphs.bases():
        k=G.key
        v=pos[k-1]
        word=INPUT[k-1][2]
        mark=[e for e,n in zip(G.free,word) if n!='0']
        body=[]
        for flag in [False,True]:
            for i,j in G.E:
                if ((i,j) in mark)!=flag:continue
                x,y=v[i];X,Y=v[j]
                body.append(edge(x,y,X,Y,accent if flag else grey,2.8 if flag else 1.5,flag))
        for i,(x,y) in enumerate(v):
            body.append(dot(x,y,7.6,"white"))
            body.append(dot(x,y,6.6,ink))
            body.append(label(x,y+3.3,str(i),'white',10.7))
        save('G'+str(k),144,100,body)
        one=[(2,4),(2,5),(2,5),(6,7),(5,6)][k-1]
        b=[]
        for i,j in G.E:
            x,y=v[i];X,Y=v[j]
            hot=(i,j)==one
            b.append(edge(x,y,X,Y,accent if hot else grey,3.0 if hot else 1.5,hot))
        for i,(x,y) in enumerate(v):
            b.append(dot(x,y,7.6,"white"))
            b.append(dot(x,y,6.6,accent if i in one else ink))
            b.append(label(x,y+3.3,str(i),'white',10.7))
        save('T'+str(k),144,100,b)
    c=[]
    for col in range(2):
        for j in range(3):
            x=37+188*col
            y=22+32*j
            Y=22+32*((j+col)%3)
            c.append(edge(x,y,x+100,Y,ink if col==0 else accent,1.8))
        for j in range(3):
            x=37+188*col
            y=22+32*j
            for X,ch in [(x,'v'),(x+100,'w')]:
                c.append(dot(X,y,8,ink))
                c.append(label(X,y+3.7,str(j), 'white',11))
                c.append(label(X,9,ch,ink,11) if j==0 else '')
    save('lift',362,98,c)


def prism():
    # These edge sets use the same vertex labels as catalogue (10,15).
    body=[]
    for r0,hot in enumerate([[(6,7),(8,9)],[(8,9)]]):
        loc={}
        for rad,cycle in [(68,[0,2,6,7,3]),(35,[1,4,8,9,5])]:
            for i,k in enumerate(cycle):
                t=2*pi*i/5-pi/2
                loc[k]=(83+180*r0+rad*cos(t),80+rad*sin(t))
        for a,b in [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,6),(3,5),(3,7),
                    (4,8),(5,9),(6,7),(6,8),(7,9),(8,9)]:
            flag=(a,b) in hot
            body.append(edge(*loc[a],*loc[b],accent if flag else grey,3.9 if flag else 1.8,flag))
        for v,(x,y) in loc.items():
            body.extend([dot(x,y,9,'white'),dot(x,y,8,ink),label(x,y+3.8,str(v),'white',11.8)])
        body.append(label(83+180*r0,164,"u = 1/10" if r0==0 else "u = 3/5",accent,13))
    save("prism",346,170,body)


def switch():
    from switch_graph import E,A,B,C
    vertices=[(26,35),(154,14),(79,43),(229,43),(202,76),(192,133),
              (116,133),(55,104),(106,76),(253,104),(282,35),(154,50)]
    body=[]
    for a,b in E:
        x,y=vertices[a]
        u,v=vertices[b]
        color=accent if (a,b)==A else teal if (a,b)==B else grey
        body.append(edge(x,y,u,v,color,3.4 if (a,b) in (A,B) else 1.6))
    for j,(x,y) in enumerate(vertices):
        body.append(dot(x,y,10,"white"))
        body.append(dot(x,y,9,ink))
        body.append(label(x,y+3.6,str(j),"white",11))
    body+=[label(154,126,"A",accent,14),label(114,38,"B",teal,14)]
    save("switch",308,146,body)


def phases():
    # Horizontal lengths encode the reduced coupling u, not physical T.
    b=[]
    x0=64
    w=366
    for h in range(6):
        x=x0+h*w/5
        b.extend([edge(x,11,x,126,'#ccd8df',.65),label(x,141,str(h/5),ink,11)])
    for row,(name,points,classes) in enumerate([
        ("(10, 1)",[.766466316808795],["F","G"]),
        ("(10, 15)",[.462085046744255],["F","G"]),
        ("(10, 17)",[.464101936878355],["F","G"]),
        ("(12, *)",[.131936729045895,.896825473891835],["B","A","B"])]):
        y=22+29*row
        b.append(label(53,y+4,name,ink,12,'end'))
        for left,right,t in zip([0]+points,points+[1],classes):
            x=x0+left*w
            b.append(f'<rect x="{x}" y="{y-9}" width="{(right-left)*w}" height="18" fill="{teal if t in ("G","B") else accent}"/>')
            b.append(label(x0+(left+right)*w/2,y+3.9,t,'white',12))
        for p in points:
            b.append(dot(x0+p*w,y,5.3,'white'))
            b.append(dot(x0+p*w,y,3.1,ink))
    b.append(label(447,141,'u',ink,12))
    save("phases",457,146,b)


def profile():
    def g(x):
        t=a=1.
        for k in range(1,60):
            a*=2*x*x/(2*k+1)
            t+=a
        return sqrt((1+t)/2)-x
    body=[]
    X=lambda s:33+173*s
    Y=lambda y:147-85*y
    for h in [0,0.4,0.8,1.2,1.6]:
        body+=[edge(X(0),Y(h),X(2.02),Y(h),'#dce4e6',.65),
               label(26,Y(h)+3,f'{h:.1f}',ink,10,'end')]
    for s in [0,.4,.8,1.2,1.6,2.]:
        body.append(label(X(s),163,f'{s:.1f}',ink,10))
    body.extend([edge(33,9,33,147),edge(33,147,389,147)])
    x=1.2220436546697255
    low=g(x)
    for h,col,tx in [(low,teal,'0.18467'),(.4,'#854427','0.40')]:
        body.extend([edge(X(0),Y(h),X(2.02),Y(h),col,1.1,True),label(387,Y(h)+3,tx,col,10,'start')])
    points=' '.join(f'{X(k/100):.3f},{Y(g(k/100)):.3f}' for k in range(201))
    body+=[f'<polyline points="{points}" fill="none" stroke="{ink}" stroke-width="2.2"/>',
           edge(X(x),Y(low),X(x),Y(0),teal,1,True),dot(X(x),Y(low),3.6,teal),
           label(205,102,'g(s)',ink,13),label(408,163,'s',ink,12)]
    save("profile",434,169,body)


if __name__=="__main__":
    graphs()
    prism()
    switch()
    phases()
    profile()
