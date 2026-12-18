"""Rebuild the three anonymous notes. Requires Typst, ReportLab and pypdf."""
from pathlib import Path
import io, os, sys
root=Path(__file__).resolve().parent
if (root.parent/".typeset").is_dir():
    sys.path.insert(0,str(root.parent/".typeset"))
import typst
from pypdf import PdfReader, PdfWriter
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm

OUT=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root
OUT.mkdir(parents=True,exist_ok=True)
fontpath=Path(os.environ.get("REPORT_CJK_FONT","C:/Windows/Fonts/msyh.ttc"))
pdfmetrics.registerFont(TTFont("Heading",str(fontpath)))
def render(source,sub,section,tag,color):
    file=root/(source+".typ")
    if not file.exists(): raise FileNotFoundError(file)
    data,warnings=typst.compile_with_warnings(str(file),sys_inputs={"tag":tag},timestamp=1797350400)
    if warnings:
        for w in warnings[:7]:print(w.diagnostic)
        raise ValueError("Typst compilation produced warnings")
    src=PdfReader(io.BytesIO(data))
    pdf=PdfWriter()
    title=src.metadata.title
    pdf.add_metadata({"/Title":title,"/Subject":sub,"/Author":"Anonymous","/Creator":"Typst + ReportLab"})
    lines=[]
    for k,p in enumerate(src.pages):
        W,H=map(float,(p.mediabox.width,p.mediabox.height))
        overlay=io.BytesIO()
        c=Canvas(overlay,pagesize=(W,H),invariant=1)
        x=21*mm
        c.setFillColor(HexColor(color));c.setFont("Heading",9.1)
        c.drawString(x,H-14.8*mm,section)
        c.setFillColor(HexColor("#4a6076"))
        c.setFont("Heading",8.8)
        c.drawRightString(W-x,H-14.8*mm,sub)
        c.setLineWidth(.49);c.setStrokeColor(HexColor("#bfcdd4"))
        for y in (H-17.4*mm,16.1*mm): c.line(x,y,W-x,y)
        c.setFillColor(HexColor(color));c.rect(x,H-17.7*mm,18*mm,.65*mm,stroke=0,fill=1)
        c.setFillColor(HexColor("#4a6076"))
        c.setFont("Heading",8.3);c.drawString(x,10.8*mm,"匿名研究稿    /    本机形式化核验    /    公开研究稿")
        c.setFont("Helvetica-Bold",9.5);c.drawRightString(W-x,10.8*mm,f"{k+1:02}    /    {len(src.pages):02}")
        c.save();overlay.seek(0)
        p=pdf.add_page(p)
        p.merge_page(PdfReader(overlay).pages[0])
        lines.append(len(p.extract_text()))
    dest=OUT/(source+".pdf")
    pdf.write(str(dest))
    print(source,len(src.pages),lines,dest.stat().st_size)
    try: import fitz
    except ImportError: return
    with fitz.open(dest) as doc:
        for i,p in enumerate(doc):
            content=[b for b in p.get_text("blocks") if b[1]>54 and b[3]<p.rect.height-42]
            if not content: print("EMPTY PAGE",i+1);continue
            mx=max(b[2] for b in content)
            y=max(b[3] for b in content)
            print(i+1,'maxX %.1f maxY %.1f'%(mx,y),content[0][4][:18].replace('\n',' '),'...',content[-1][4][-18:].replace('\n',' '))
        print('links',sum(len(p.get_links()) for p in doc))

if __name__=="__main__":
    for n,t,s,g,col in [
        ("Ising_exact_zh","铁磁伊辛模型与李–杨零点","统计物理    /    有限图","B","#60448e"),
        ("Franel_audited_zh","普通二项式与 Franel 多项式","组合数学    /    逐行判定","C","#006e67"),
        ("Rising_rows_audited_zh","上升二项式与首次失败行","组合数学    /    分类补篇","D","#006e67")]:
        if len(sys.argv)>2 and sys.argv[2]!=g: continue
        try: render(n,t,s,g,col)
        except typst.TypstError as e:
            print(e.diagnostic)
            raise
