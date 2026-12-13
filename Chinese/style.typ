#let ink = rgb("#142d42")
#let sea = rgb("#006862")
#let mint = rgb("#eef7f5")
#let gray = rgb("#4a6273")
#let hair = rgb("#c9d8dc")
#let pale = rgb("#f0f4f6")
#let warm = rgb("#ac522b")
#let sans = ("DejaVu Sans", "Noto Sans CJK SC")
#let serif = ("Libertinus Serif", "Noto Serif CJK SC")
#let mono = ("DejaVu Sans Mono", "Noto Sans Mono CJK SC")
#let sansfont(body, size: 10pt, wt: "regular", fill: ink) = text(font: sans,size: size, weight: wt,fill:fill,body)
#let numlabel(i) = if i < 10 {"0"+str(i)} else {str(i)}
#let folio = context {
  set text(font:sans,size:8.6pt,fill:gray)
  line(length:100%,stroke:0.4pt+hair)
  v(2pt)
  [四维量子测量的熵不确定性 #h(1fr) #text(fill:sea,weight:"bold")[#counter(page).display("1") ]#text(fill:gray)[\/ #counter(page).final().at(0)]]
}
#let mast = context {
  set text(font:sans,size:8.6pt,fill:gray)
  [量子信息 · 研究笔记 #h(1fr) #text(fill:sea)[2026 年 12 月 12 日　／　供研读与复核]]
  v(3pt)
  line(length:100%,stroke:0.45pt+hair)
}
#let style(body) = {
  set document(title:"为什么恰好是七比特？四维量子测量的熵不确定性",author:"研究工作稿")
  set page(paper:"a4",margin:(top:21mm,bottom:22mm,left:22mm,right:22mm),
    header:mast,footer:folio,header-ascent:32%,footer-descent:28%)
  set text(font:serif,lang:"zh",region:"CN",size:11.45pt,fill:ink)
  set par(justify:true,leading:.78em,spacing:.88em)
  show math.equation.where(block:true): set block(above:.83em,below:.83em)
  show math.equation: set text(font:"New Computer Modern Math",size:1.04em)
  show raw: set text(font:mono,size:.86em,fill:sea)
  show link: it => text(fill:sea,it)
  show heading.where(level:1): it => {
    block(above:0pt,below:13pt)[#sansfont(it.body,size:18pt,wt:"bold")]
  }
  show heading.where(level:2): it => {
    block(above:13pt,below:6pt)[#sansfont(it.body,size:12.3pt,wt:"bold",fill:sea)]
  }
  set table(stroke:(x,y) => (bottom:.45pt+hair),inset:(x:6pt,y:5pt),
    fill:(x,y)=> if y==0 {pale} else {none},align:(x,y)=>left+horizon)
  show table.cell.where(y:0): set text(font:sans,fill:ink,weight:"bold")
  show table: set text(size:10pt)
  show table: set par(leading:.47em,justify:false)
  set list(indent:0pt,body-indent:.65em,spacing:5pt)
  body
}
#let chapter(series,title) = {
  block(above:0pt,below:6pt)[#sansfont(series,wt:"bold",size:9.5pt,fill:sea)]
  heading(level:1, title)
}
#let theorem(name, body) = block(
  width:100%,breakable:false,inset:(left:12pt,right:11pt,top:10pt,bottom:10pt),
  stroke:(left:2pt+sea),fill:mint,above:10pt,below:11pt
)[#sansfont(name,size:10.5pt,wt:"bold",fill:sea)#h(.65em)#body]
#let caption(body) = block(width:100%,above:5pt,below:7pt)[
  #set par(leading:.48em,justify:false)
  #sansfont(body,fill:gray,size:9.25pt)
]
#let lean(body) = {
  v(1fr)
  line(length:100%,stroke:0.4pt+hair)
  v(1pt)
  block(width:100%,breakable:false)[
    #set text(size:9.2pt,font:sans,fill:gray)
    #set par(leading:.42em,justify:false)
    #text(fill:sea,weight:"bold")[复核] #h(.6em)#body
  ]
}
#let small(body) = {
  set text(size:9.6pt)
  set par(leading:.52em)
  body
}
#let mtag(body) = box(fill:mint,inset:(x:4pt,y:2pt),radius:2pt)[#sansfont(body,size:8.5pt,fill:sea,wt:"bold")]
#let graph(k, nodes: false) = box(width:94pt,height:76pt)[
  #let ps = ((47pt,8pt),(11pt,65pt),(83pt,65pt),(47pt,46pt))
  #let lines = ((0,1),(0,2),(0,3),(1,2),(2,3),(3,1))
  #for (i,ab) in lines.enumerate() {
    let p = ps.at(ab.at(0))
    let q = ps.at(ab.at(1))
    let pen = if i < k {1.8pt+sea} else {(paint:rgb("#9eb1bb"),thickness:.75pt,dash:"dashed")}
    place(top+left, line(start:p,end:q,stroke:pen))
  }
  #for (i,p) in ps.enumerate() {
    place(top+left,dx:p.at(0)-2.7pt,dy:p.at(1)-2.7pt,circle(radius:2.7pt,fill:if i==0 and k>0 {warm} else {ink}))
  }
  #if nodes {
    for (name,x,y) in (("A",54pt,0pt),("B",0pt,61pt),("C",88pt,61pt),("D",53pt,39pt)) {
      place(top+left,dx:x,dy:y,sansfont(name,size:9pt))
    }
  }
]
