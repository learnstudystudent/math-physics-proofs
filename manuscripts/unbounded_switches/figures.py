"""Vector illustrations used by optimal-covers.tex. Python 3.10+, ReportLab."""
from pathlib import Path
import sys, math
here=Path(__file__).resolve().parent
deps=here.parent.parent/'math'/'.typeset'
if deps.exists(): sys.path.insert(0,str(deps))
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ink='#20364A'; sea='#00786F'; pur='#744496'; och='#AC581C'
mut='#526779'; faint='#D6E1E5'; ice='#F2F7F8'; mint='#E9F5F1'
def start(stem,w,h):
    global c
    c=Canvas(str(here/(stem+'.pdf')),pagesize=(w,h),invariant=1)
    c.setTitle(stem); c.setAuthor('Anonymous')
    c.setLineJoin(1); c.setLineCap(1)
def fill(col): c.setFillColor(HexColor(col))
def stroke(col,lw=1.25):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
def point(p,col=ink,r=2.45):
    fill(col);c.circle(*p,r,stroke=0,fill=1)
def path(points,col=ink,lw=1.2):
    stroke(col,lw)
    p=c.beginPath()
    p.moveTo(*points[0])
    for q in points[1:]: p.lineTo(*q)
    c.drawPath(p,stroke=1,fill=0)
def rect(x,y,w,h,bg,fg=None,rad=3):
    fill(bg)
    if fg: stroke(fg,1)
    c.roundRect(x,y,w,h,rad,fill=1,stroke=bool(fg))
def label(x,y,t,col=ink,size=10,align='center',font='Helvetica'):
    fill(col);c.setFont(font,size)
    getattr(c,{'center':'drawCentredString','left':'drawString','right':'drawRightString'}[align])(x,y,t)
def subtitle(x,y,t):label(x,y,t,sea,9.3,'left','Helvetica-Bold')
def flag(p,dx,dy):
    x,y=p
    path([p,(x+dx,y+dy)],pur,.9)
    rect(x+dx-2.7,y+dy-2.5,5.4,5,pur,rad=.8)
def diagrams():
    start('cover-structure',450,205)
    rect(1,2,162,201,ice)
    rect(168,105,281,98,ice)
    rect(168,2,281,98,ice)
    subtitle(10,188,'(a)   Tree and four rings')
    subtitle(178,188,'(b)   One ring cut at its dock')
    subtitle(178,85,'(c)   A cell with two paths of length 3')
    # Schematic planar dual region
    x,y=82,159
    stroke(sea,1.1);fill(mint);c.ellipse(x-36,y-17,x+36,y+17,fill=1,stroke=1)
    label(x,y-3,'reservoir',sea,10.3)
    path([(82,142),(82,116)])
    point((82,142),sea);point((82,116));label(90,132,'r',ink,10,'left','Times-Italic')
    label(91,115,'z',ink,10,'left','Times-Italic')
    for j in range(2):
        xx=45+74*j; path([(82,116),(xx,89)])
        point((xx,89))
        for k in range(2):
            xd=xx+(-18 if k==0 else 18)
            path([(xx,89),(xd,63)])
            stroke(sea,1.6);c.circle(xd,49,14,stroke=1,fill=0)
            point((xd,63))
            label(xd,45.5,'ABCD'[2*j+k],sea,10,'center','Helvetica-Bold')
    label(82,14,'One bridge joins the root to r.',mut,8.2)
    y=158
    path([(189,122),(189,y),(424,y),(424,122),(189,122)])
    path([(383,122),(420,122)],sea,2.4)
    point((189,140),ink,3.1)
    label(201,137,'dock',ink,8.5,'left')
    for x,t in [(235,'B (3)'),(297,'B (5)'),(359,'B (4)')]:
        rect(x-19,y-9,38,18,'#FFFFFF',sea,3)
        label(x,y-3.3,t,sea,9.4)
    for x in (224,246,268,351,373,395):
        point((x,122),ink,2)
        flag((x,122),0,-9)
    rect(289,117,38,10,ice,rad=0)
    label(308,121,'...',mut,12)
    label(319,134,'n capped sites',mut,8.4)
    # Two port kernel
    left,right=(200,44),(313,44)
    path([(181,44),left,(238,62),(275,62),right,(331,44)])
    path([left,(238,26),(275,26),right])
    for p in (left,right,(238,62),(275,62),(238,26),(275,26)): point(p)
    for x in (238,275):flag((x,62),0,11);flag((x,26),0,-11)
    label(201,30,'port',mut,8.2)
    label(312,30,'port',mut,8.2)
    path([(343,14),(343,70)],faint,.8)
    # K4, left edge midpoint subdivided
    v=(368,43); a=(377,69); b=(377,17); w=(432,43); center=(395,43)
    path([(352,43),v],pur,1.3)
    path([v,a,w,b,v],pur,1.2)
    for p in (a,b,w):path([center,p],pur,1.2)
    for p in (a,b,v,w,center):point(p,pur,2.35)
    label(410,12,'cap',pur,8.7)
    c.save()
def scores():
    start('word-example',448,148)
    x0,x1=19,433
    ox=lambda t:x0+(x1-x0)*t
    oy=lambda v:72+52*v
    knots=[.25,.5,.75]
    for j,(left,right) in enumerate(zip([0]+knots,knots+[1])):
        lo,hi=ox(left),ox(right)
        rect(lo,3,hi-lo,18,[mint,'#F1ECF6',mint,'#FAEFE7'][j],rad=0)
        label((lo+hi)/2,8.6,'ABAC'[j],[sea,pur,sea,och][j],9.5,'center','Helvetica-Bold')
    for i,x in enumerate(knots):
        c.setDash(2,2);path([(ox(x),22),(ox(x),128)],mut,.8);c.setDash()
        label(ox(x),135,'window '+str(i+1),mut,8.2)
    path([(x0,72),(x1,72)],mut,.8)
    path([(x1-4,74),(x1,72),(x1-4,70)],mut,.8)
    label(x0-6,69,'0',mut,8)
    label(x1+8,69,'X',mut,9,'center','Times-Italic')
    a,b,d=knots
    for fun,col in ((lambda t:9*(t-a)*(t-b)*(t-d),sea),(lambda t:2.5*(t-a)*(t-b),pur),(lambda t:1.20*(d-t),och)):
        path([(ox(j/400),oy(fun(j/400))) for j in range(401)],col,1.65)
    for i,x in enumerate(knots):point((ox(x),72),ink,2.25)
    for x,y,s,color in [(28,32,'A',sea),(27,94,'B',pur),(27,125,'C',och)]:
        label(x,y,s,color,8.7,'center','Helvetica-Bold')
    c.save()
if __name__=='__main__':
    diagrams();scores()
