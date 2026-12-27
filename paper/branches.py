"""Draw the local fourth-root covering used in the continuation argument."""
from math import cos, sin, pi
from pathlib import Path
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

here = Path(__file__).resolve().parent
fonts = Path(reportlab.__file__).parent / "fonts"
pdfmetrics.registerFont(TTFont("Regular", str(fonts / "Vera.ttf")))
pdfmetrics.registerFont(TTFont("Strong", str(fonts / "VeraBd.ttf")))
ink, teal, red, muted, line = map(HexColor, ("#142D40", "#006D67", "#B45525", "#536B79", "#B1C0C6"))
p = Canvas(str(here / "branches.pdf"), pagesize=(438, 122), invariant=True, initialFontName="Regular")
p.setTitle("A parameter loop and its lifts by the fourth power")
p.setAuthor("Alexander J. D. Russell")
p.setLineCap(1)

def label(x, y, s, color=ink, size=8.3, weight="Regular", center=False):
    p.setFillColor(color)
    p.setFont(weight, size)
    (p.drawCentredString if center else p.drawString)(x, y, s)

def stroke(x1, y1, x2, y2, color=line, width=0.6):
    p.setLineWidth(width)
    p.setStrokeColor(color)
    p.line(x1, y1, x2, y2)

def head(x, y, a, color=teal, length=4.3):
    path = p.beginPath()
    path.moveTo(x, y)
    for da in (0.43, -0.43):
        path.lineTo(x - length*cos(a+da), y - length*sin(a+da))
    path.close()
    p.setFillColor(color)
    p.drawPath(path, fill=1, stroke=0)

def arrow_arc(x, y, r, start, length, shade):
    p.setLineWidth(1.55)
    p.setStrokeColor(shade)
    p.arc(x-r, y-r, x+r, y+r, start, length)
    t = (start + length) * pi / 180
    head(x+r*cos(t), y+r*sin(t), t + pi/2, shade, 6)

def dot(x, y, color, radius=3.1):
    p.setFillColor(color)
    p.circle(x, y, radius, fill=1, stroke=0)

def axes(x, y):
    stroke(x-51, y, x+51, y)
    stroke(x, y-41, x, y+41)
    p.setLineWidth(0.7)
    p.setStrokeColor(line)
    p.circle(x, y, 30, fill=0, stroke=1)

a, b, y = 75, 309, 59
axes(a,y)
axes(b,y)
label(a, 111, "Parameter plane", weight="Strong", center=True, size=9)
label(b, 111, "Local inverse coordinate", weight="Strong", center=True, size=9)
arrow_arc(a,y,30,0,349,teal)
dot(a+30,y,teal)
label(a+36, y+5, "positive", teal, size=8.2)
label(a, 3.5, "One circuit about zero", muted, center=True)
arrow_arc(b,y,30,0,80,teal)
dot(b+30,y,teal)
dot(b-30,y,red)
dot(b,y+30,ink)
dot(b,y-30,ink)
label(b+36,y+6,"b > a",teal,weight="Strong")
label(b-62,y+6,"a > b",red,weight="Strong")
label(b+9,y+33,"nonreal",ink)
label(b+9,y-36,"nonreal",ink)
label(b, 3.5, "One quarter turn on each lift", muted, center=True)
stroke(219,y,154,y,muted,0.9)
head(154,y,pi,muted,5.5)
label(186.5, y+7, "fourth power", muted, size=8, center=True)
p.showPage()
p.save()
