"""Typeset the editable mathematical source and add the review folios."""
from io import BytesIO
from pathlib import Path
import subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

base = Path(__file__).resolve().parent
import tempfile
work = tempfile.TemporaryDirectory()
tmp = Path(work.name)
out = base
subprocess.run(['tectonic','--keep-logs','--outdir',str(tmp),'paper.tex'],cwd=base,check=True)
if 'Overfull' in (tmp/'paper.log').read_text():
    raise ValueError('Typesetting overflow')
pdfmetrics.registerFont(TTFont("Header","/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))
pdfmetrics.registerFont(TTFont("Text","/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
src=PdfReader(tmp/'paper.pdf')
writer=PdfWriter()
topics=['MAIN THEOREM','BINARY CARRIES','MODULAR CONSTRUCTION','COMMON CORE','ALGEBRAIC INDEPENDENCE','CUBIC CASE','QUADRATIC CASE','CONTEXT AND VERIFICATION']
assert len(src.pages)==len(topics)
for i,(page,label) in enumerate(zip(src.pages,topics),1):
    w,h=map(float,(page.mediabox.width,page.mediabox.height))
    buf=BytesIO()
    c=Canvas(buf,pagesize=(w,h))
    c.setFillColorRGB(.04,.38,.32)
    c.setFont("Header",7.6)
    c.drawString(68,h-39,"NUMBER THEORY    /    "+label)
    c.setFillColorRGB(.07,.2,.3)
    c.setFont("Text",8)
    c.drawRightString(w-68,h-39,"Erdős 247     /     Research draft v1")
    c.setStrokeColorRGB(.61,.74,.74)
    c.setLineWidth(.55)
    c.line(68,h-48,w-68,h-48)
    c.line(68,53,w-68,53)
    c.drawString(68,36,"David Díaz Merino     /     Square subseries with free digit blocks")
    c.setFont("Header",8)
    c.drawRightString(w-68,36,"%02d    /    %02d"%(i,len(topics)))
    c.save()
    page.merge_page(PdfReader(buf).pages[0])
    writer.add_page(page)
    writer.add_outline_item(label.capitalize(),i-1)
writer.add_metadata({'/Title':'Square subseries with free digit blocks and algebraically independent values',
                     '/Author':'David Díaz Merino','/Subject':'Research draft with written and Lean proofs'})
writer.write(out/'square-packets.pdf')
