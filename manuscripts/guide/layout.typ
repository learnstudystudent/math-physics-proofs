#let ink = rgb("#18283c")
#let dark = rgb("#102946")
#let teal = rgb("#006e67")
#let plum = rgb("#60448e")
#let gray = rgb("#466075")
#let rule = rgb("#c2d0d5")
#let sans = ("Noto Sans SC", "Microsoft YaHei", "Libertinus Serif")
#let serif = ("Libertinus Serif", "SimSun", "Noto Serif SC")
#let accent = if sys.inputs.at("tag", default: "A") == "B" {plum} else {teal}
#let tint = if accent == plum {rgb("#f3f0f9")} else {rgb("#edf6f5")}
#let label(b, size: 10pt, color: accent, weight: "medium") = text(b, font:sans, size:size,fill:color,weight:weight)
#let paper(body) = {
  set page(paper:"a4",margin:(left:21mm,right:21mm,top:23mm,bottom:21.5mm))
  set text(lang:"zh",font:serif,size:12.65pt,fill:ink)
  set par(justify:true,leading:0.96em,spacing:1.16em)
  show math.equation: set text(font:"New Computer Modern Math",size:12.4pt,fill:dark)
  show math.equation.where(block:true): set block(above:1.02em,below:1.02em)
  show strong: it => text(it.body,font:sans,weight:"bold",fill:dark)
  show link: it => text(it, fill:accent)
  show raw: set text(font:"Consolas",size:9.4pt,fill:dark)
  set table(stroke:(x,y)=>(bottom:0.52pt+rule),inset:(x:5pt,y:5.3pt),
    fill:(x,y)=>if y==0 {tint} else {none})
  body
}
#let top(id,title) = [
  #label(id,size:10.3pt,weight:"bold")#v(4.3pt)
  #label(title,size:18.1pt,color:dark,weight:"bold")
  #v(3.2pt)
]
#let title(t,sub) = [
  #label(t,size:19.5pt,weight:"bold",color:dark)
  #v(4.5pt)
  #label(sub,size:11pt)
  #v(4pt)
]
#let step(id,title) = [
  #v(0.33em)
  #label(id,size:11.8pt,weight:"bold")#h(5pt)#label(title,size:12.5pt,color:dark,weight:"bold")
  #v(0.05em)
]
#let boxnote(body) = block(width:100%,fill:tint,inset:(x:11pt,y:9pt),
  stroke:(left:2pt+accent),radius:1pt,breakable:false)[#body]
#let th(body)=label(body,size:9.6pt,weight:"bold",color:dark)
#let small(body)=text(body, size:10.3pt,fill:gray)
#let eqno(number,body)=grid(columns:(1fr,22pt),align:(center+horizon,right+horizon),
  body,text(size:9pt,fill:gray)[(#number)])
#let ref(n,body)=grid(columns:(21pt,1fr),label(n,size:9.8pt,weight:"bold"),text(body,size:10.1pt))
#let close = [#h(1fr)$square.stroked$]

#let cap(body)=block(above:7pt,below:10pt)[#small(body)]
#let compact(body) = {
  set text(size:10.6pt)
  set par(leading:0.68em,spacing:0.9em)
  body
}
#let tagh(x) = label(x,size:10.4pt,weight:"bold")
