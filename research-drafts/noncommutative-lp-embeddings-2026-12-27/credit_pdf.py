from pathlib import Path
import fitz
import hashlib
Path("credited").mkdir(exist_ok=True)
for f in sorted(Path("original").glob("*.pdf")):
    doc=fitz.open(f)
    page=doc[0]
    hits=page.search_for("Astra 6.3 research collaboration")
    assert len(hits)==1
    r=hits[0]
    # New author line in whitespace immediately above the existing collaboration credit.
    text="Jason Gray and Nick Etz"
    size=10.5
    width=fitz.get_text_length(text,fontname="tiro",fontsize=size)
    baseline=r.y0-3
    x=(page.rect.width-width)/2
    page.insert_text((x,baseline),text,fontname="tiro",fontsize=size,color=(0,0,0),overlay=True)
    meta=doc.metadata
    meta["author"]=text
    doc.set_metadata(meta)
    path=Path("credited")/f.name
    doc.save(path,garbage=0,deflate=True)
    d2=fitz.open(path)
    old=fitz.open(f)
    assert len(d2)==len(old) and d2.metadata["author"]==text
    assert text in d2[0].get_text()
    assert d2[0].get_text().replace(text+"\n","")==old[0].get_text()
    for i in range(1,len(doc)):
        assert d2[i].get_text()==old[i].get_text()
        assert d2[i].get_pixmap().samples==old[i].get_pixmap().samples
    # Verify every first-page pixel outside a very narrow author line is unchanged.
    p,q=old[0].get_pixmap(),d2[0].get_pixmap()
    assert (p.width,p.height,p.n)==(q.width,q.height,q.n)
    lo=int(baseline-14);hi=int(baseline+4)
    stride=p.width*p.n
    assert p.samples[:lo*stride]==q.samples[:lo*stride]
    assert p.samples[hi*stride:]==q.samples[hi*stride:]
    # The line must have been placed in previously empty whitespace.
    area=fitz.Rect(x-2,baseline-13,x+width+2,baseline+2)
    assert not any(w[4].strip() for w in old[0].get_text("words") if fitz.Rect(w[:4]).intersects(area))
    print(f.name,len(d2),"pages",d2.metadata["author"],"all unchanged outside author line",hashlib.sha256(path.read_bytes()).hexdigest())
