"""Draw an original vector figure from the integer sample and the analytic law.
ReportLab is needed for graphics only. No floating-point value decides a sign.
"""
from pathlib import Path
import math,csv,sys
p=Path(__file__).resolve().parent
loc=p.parent.parent/'math'/'.typeset'
if loc.exists():sys.path.insert(0,str(loc))
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
data=list(csv.DictReader((p/'last-2000.csv').open(encoding='utf-8')))
if len(data)!=2000:raise ValueError('run last_failure.py --limit 2000 --csv last-2000.csv')
ink='#20364A';sea='#00786F';purple='#754298';orange='#A44E11';mut='#526779'
faint='#CFDEE2';light='#EDF5F6';aqua='#B8DAD5'
def fill(col):c.setFillColor(HexColor(col))
def stroke(col,lw):c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
def text(x,y,s,col=ink,size=8.1,align='center',face='Helvetica'):
    fill(col);c.setFont(face,size)
    getattr(c,{'left':'drawString','right':'drawRightString','center':'drawCentredString'}[align])(x,y,s)
def path(points,col=ink,lw=1,shade=None):
    stroke(col,lw);u=c.beginPath();u.moveTo(*points[0])
    for x,y in points[1:]:u.lineTo(x,y)
    if shade:fill(shade);u.close()
    c.drawPath(u,fill=int(bool(shade)),stroke=1)
def dot(x,y,col,r):fill(col);c.circle(x,y,r,stroke=0,fill=1)
def block(x,y,w,h,col):fill(col);c.rect(x,y,w,h,stroke=0,fill=1)
rho=13.235058743391714
v2=2.9771744889628245
v=-.3494039849762095
eta=-3.1151661267571685
c=Canvas(str(p/'threshold-fluctuations.pdf'),pagesize=(450,194),invariant=1)
c.setTitle('Centered thresholds and the two-negative condition');c.setAuthor('Anonymous')
text(6,181,'(a)   Centered threshold',sea,9.8,'left','Helvetica-Bold')
text(238,181,'(b)   Last failing row',sea,9.8,'left','Helvetica-Bold')
left,right=30,213
xmap=lambda x:left+(x+1.2)/2*(right-left)
ymap=lambda y:47+105*y
for y in [0,.5,1]:
    path([(left,ymap(y)),(right,ymap(y))],faint,.5)
    text(left-5,ymap(y)-2.3,'%g'%y,mut,7.8,'right')
for x in [-1,-.5,0,.5]:
    text(xmap(x),35,'%g'%x,mut)
counts=[0]*25
for t in data:
    x=float(t['approx_displacement']);i=int((x+1.2)/.08)
    if i not in range(len(counts)):raise ValueError(x)
    counts[i]+=1
for i,f in enumerate(counts):
    block(xmap(-1.2+i*.08)+.3,47,(right-left)/25-.6,f*105/(len(data)*.08),aqua)
def density(x):
    upper=min(.5,math.sqrt(max(0,(v+1-x)/v2)))
    lower=min(.5,math.sqrt(max(0,(v-x)/v2)))
    return 2*(upper-lower)
path([(xmap(-1.2+i/500),ymap(density(-1.2+i/500))) for i in range(1001)],purple,1.5)
path([(left,166),(left,47),(right,47)],ink,.75)
text(120,21,'T(c) - A c² - B c',ink,8.5)
block(43,5,12,6,aqua);text(60,5,'2,000 shifts',mut,8,'left')
path([(132,8),(143,8)],purple,1.5);text(148,5,'limiting law',mut,8,'left')
left,right=255,442
xm=lambda x:left+(x+.5)*(right-left)
ym=lambda y:47+113*y
for y in [0,.5,1]:
    path([(left,ym(y)),(right,ym(y))],faint,.5)
    text(left-5,ym(y)-2.3,'%g'%y,mut,7.8,'right')
for x in [-.5,-.25,0,.25,.5]:
    text(xm(x),35,'%g'%x,mut)
for sign in [-1,1]:
    path([(xm(sign*.5),ym(0)),(xm(sign*.5),ym(1)),(xm(sign*(.5-1/(2*v2))),ym(1))],
         '#DDB093',.55,'#F8E9D9')
for label in [False,True]:
    for row in data:
        if (' ' in row['negative_deficits_last_failure'])!=label:continue
        cc=int(row['shift']);w=(rho*cc+eta+.5)%1-.5
        theta=(v-float(row['approx_displacement'])-v2*w*w)%1
        dot(xm(w),ym(theta),orange if label else '#7B9C9C',.79 if label else .47)
path([(left,160),(left,47),(right,47)],ink,.75)
text(349,21,'Centered phase',ink,8.5)
dot(275,8,'#7B9C9C',1.5);text(281,5,'one negative',mut,8,'left')
dot(360,8,orange,1.5);text(366,5,'two negatives',mut,8,'left')
c.save()
