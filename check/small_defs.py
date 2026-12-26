def alt(b):
    o=[];lo,hi=0,b-1
    while lo<=hi:
        o.append(lo)
        if lo<hi:o.append(hi)
        lo+=1;hi-=1
    return [(min(u,v),max(u,v)) for u,v in zip(o,o[1:])]
def ralt(b): return [(b-1-v,b-1-u) for u,v in alt(b)]
