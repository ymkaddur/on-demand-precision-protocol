/* Exact partial sum fibers, conditional codecs and causal stream reader. */
function transformResearch(){
"use strict";
const assert=(p,m)=>{if(!p)throw Error(m)};
let seed=0x9e107d3a; const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
const sum=a=>a.reduce((s,v)=>s+v,0),dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function interval(q,L,U,total,high){
 const base=sum(L),cap=U.map((v,i)=>v-L[i]);let r=total-base;
 if(r<0||r>sum(cap))return null;
 let z=dot(q,L);
 const ord=q.map((v,i)=>i).sort((a,b)=>high?q[b]-q[a]:q[a]-q[b]);
 for(const i of ord){let k=Math.min(r,cap[i]);z+=k*q[i];r-=k}
 assert(r===0,"fill");return z;
}
function boxSupport(q,L,U,total){
 if(total===undefined)return [sum(q.map((v,i)=>Math.min(v*L[i],v*U[i]))),sum(q.map((v,i)=>Math.max(v*L[i],v*U[i])))];
 const lo=interval(q,L,U,total,false),hi=interval(q,L,U,total,true);return lo===null?null:[lo,hi];
}
// observed pair sums star center 0, missing leaves; arbitrary integer boxes; exact extrema.
// Evaluate endpoints and integral neighbors of all slope changes, never enumerate a's range.
function starSupport(q,L,U,s,T){
 let l=L[0],h=U[0],c=0,d=q[0],fixed=0,k=0;const f=[];
 for(let j=1;j<q.length;j++)if(s[j]!==null&&s[j]!==undefined){
  const v=s[j];l=Math.max(l,v-U[j]);h=Math.min(h,v-L[j]);c+=q[j]*v;d-=q[j];fixed+=v;k++;
 }else f.push(j);
 const fq=f.map(j=>q[j]),fl=f.map(j=>L[j]),fu=f.map(j=>U[j]),bl=sum(fl),bu=sum(fu);
 if(l>h)return null;
 if(T===undefined){const b=boxSupport(fq,fl,fu);return [c+Math.min(d*l,d*h)+b[0],c+Math.max(d*l,d*h)+b[1]]}
 // missing total R(a)=T-fixed+(k-1)a
 const r0=T-fixed,m=k-1;
 if(m===0){if(r0<bl||r0>bu)return null}
 else {const v=(bl-r0)/m,w=(bu-r0)/m;l=Math.max(l,Math.ceil(Math.min(v,w)));h=Math.min(h,Math.floor(Math.max(v,w)))}
 if(l>h)return null;
 let lo=Infinity,hi=-Infinity,candidates=0;
 for(const high of [false,true]){
  const X=new Set([l,h]);let cap=bl;
  if(m!==0){
   const ord=fq.map((v,i)=>i).sort((a,b)=>high?fq[b]-fq[a]:fq[a]-fq[b]);
   for(const i of ord){cap+=fu[i]-fl[i];const t=(cap-r0)/m;for(const z of [Math.floor(t),Math.ceil(t)])if(z>=l&&z<=h)X.add(z)}
  }
  for(const a of X){
   const z=interval(fq,fl,fu,r0+m*a,high);
   assert(z!==null,"candidate feasibility");const value=c+d*a+z;candidates++;
   if(high)hi=Math.max(hi,value);else lo=Math.min(lo,value);
  }
 }
 return [lo,hi];
}
function vectors(L,U,fn,x=[],i=0){if(i===L.length){fn(x.slice());return}for(let v=L[i];v<=U[i];v++){x.push(v);vectors(L,U,fn,x,i+1);x.pop()}}
let starTests=0,empty=0,worlds=0,strictVsMarginal=0;
for(let trial=0;trial<140;trial++){
 const n=2+rnd(5),L=Array.from({length:n},()=>rnd(5)-3),U=L.map(x=>x+rnd(5)),q=L.map(()=>rnd(13)-6);
 const x=L.map((v,i)=>v+rnd(U[i]-v+1)),all=[];vectors(L,U,a=>all.push(a));worlds+=all.length;
 for(let mask=0;mask<2**n;mask++){
  const s=x.map((v,j)=>j&&(mask>>j&1)?v+x[0]:null),T=mask&1?sum(x):undefined;
  const obs=trial%5===0?s.map((v,i)=>i&&v!==null&&rnd(4)===0?v+1:v):s;
  const t=trial%7===0&&T!==undefined?T+1:T;
  const vals=all.filter(a=>(t===undefined||sum(a)===t)&&a.every((v,j)=>obs[j]===null||a[0]+v===obs[j])).map(a=>dot(a,q));
  const ref=vals.length?[Math.min(...vals),Math.max(...vals)]:null,got=starSupport(q,L,U,obs,t);
  assert(eq(got,ref),"star exact "+JSON.stringify({q,L,U,obs,t,got,ref}));starTests++;if(!ref)empty++;
  if(ref){const b=boxSupport(q,L,U,t);assert(b&&b[0]<=ref[0]&&ref[1]<=b[1],"outer bound");strictVsMarginal+=+(b[0]<ref[0]||ref[1]<b[1])}
 }
}
// Laminar observations: turn all observed nested sets into disjoint residual cells.
function laminarSupport(q,L,U,nodes){
 const n=q.length,top=(1<<n)-1,ns=new Map(nodes.map(([m,t])=>[m,t]));
 const masks=[...ns.keys()];
 assert(masks.every(m=>m>0&&(m&top)===m),"node domain");
 for(const a of masks)for(const b of masks)assert(!(a&b)||(a&b)===a||(a&b)===b,"nonlaminar");
 let lo=0,hi=0,covered=0;
 for(const a of masks){
  const subs=masks.filter(b=>a!==b&&(a&b)===b),children=subs.filter(b=>!subs.some(c=>b!==c&&(b&c)===b));
  let cell=a,rem=ns.get(a);for(const b of children){cell^=b;rem-=ns.get(b)}
  const idx=Array.from({length:n},(_,i)=>i).filter(i=>cell>>i&1),v=boxSupport(idx.map(i=>q[i]),idx.map(i=>L[i]),idx.map(i=>U[i]),rem);
  if(!v)return null;lo+=v[0];hi+=v[1];covered|=cell;
 }
 const idx=Array.from({length:n},(_,i)=>i).filter(i=>!(covered>>i&1)),v=boxSupport(idx.map(i=>q[i]),idx.map(i=>L[i]),idx.map(i=>U[i]));
 return [lo+v[0],hi+v[1]];
}
let laminarTests=0,laminarInconsistent=0;
const nodes=[15,3,12,1,2,4,8];
for(let trial=0;trial<24;trial++){
 const L=Array.from({length:4},()=>rnd(4)-3),U=L.map(x=>x+rnd(4)),x=L.map((v,i)=>v+rnd(U[i]-v+1)),q=L.map(()=>rnd(17)-8),all=[];
 vectors(L,U,a=>all.push(a));
 const sm=(a,m)=>sum(a.filter((_,i)=>m>>i&1));
 for(let mask=0;mask<128;mask++){
  const obs=nodes.filter((_,i)=>mask>>i&1).map(m=>[m,sm(x,m)+(trial%6===0&&m===3?1:0)]);
  const vals=all.filter(a=>obs.every(([m,s])=>sm(a,m)===s)).map(a=>dot(a,q));
  const ref=vals.length?[Math.min(...vals),Math.max(...vals)]:null,got=laminarSupport(q,L,U,obs);
  assert(eq(ref,got),"laminar exact");laminarTests++;if(!ref)laminarInconsistent++;
 }
}
let nonLaminarRejected=false;try{laminarSupport([1,2,3,4],[-1,-1,-1,-1],[1,1,1,1],[[3,0],[5,0]])}catch(e){nonLaminarRejected=true}assert(nonLaminarRejected,"nonlaminar");
// Exact signed int4 star and conditional sum-tree coders.
const L=-8,U=7,B=4096;
const width=n=>n<=1?0:Math.ceil(Math.log2(n));
function arange(T){return [Math.max(2*L,T-2*U),Math.min(2*U,T-2*L)]}
function oneRange(S){return [Math.max(L,S-U),Math.min(U,S-L)]}
function encStar([a,b,c,d]){return [a+b+c+d,a+b,a+c,a+d]}
function decStar([T,A,B,C]){if((A+B+C-T)%2!==0)return null;const a=(A+B+C-T)/2,x=[a,A-a,B-a,C-a];return x.every(v=>v>=L&&v<=U)?x:null}
function encTree([a,b,c,d]){return [a+b+c+d,a+b,a,c]}
function decTree([T,A,a,c]){return [a,A-a,c,T-A-c]}
let quartet=0,directChecks=0,parityImage=0,parityOutOfBox=0;const distinct=new Set(),counts=new Map();
vectors([L,L,L,L],[U,U,U,U],x=>{
 const z=encStar(x),w=encTree(x);assert(eq(decStar(z),x)&&eq(decTree(w),x),"roundtrip");
 distinct.add(z.join(","));counts.set(z[0],(counts.get(z[0])||0)+1);quartet++;
 const q=[rnd(256)-128,rnd(256)-128,rnd(256)-128,rnd(256)-128],a2=w[2];
 assert(dot(q,x)===q[3]*w[0]+(q[1]-q[3])*w[1]+(q[0]-q[1])*a2+(q[2]-q[3])*w[3],"direct tree");
 const [T,A,B,C]=z;assert(2*dot(q,x)===2*q[3]*T+2*(q[1]-q[3])*A+2*(q[2]-q[3])*B+(q[0]-q[1]-q[2]+q[3])*(A+B+C-T),"direct star");directChecks+=2;
});
for(let T=4*L;T<=4*U;T++)for(let A=2*L;A<=2*U;A++)for(let B=2*L;B<=2*U;B++)for(let C=2*L;C<=2*U;C++)if((A+B+C-T)%2===0){parityImage++;if(!decStar([T,A,B,C]))parityOutOfBox++}
assert(distinct.size===65536&&parityImage-parityOutOfBox===65536,"integer lattice vs box");
// Independent direct enumeration on 4-symbol conditional ordinal.
function countTable(n){const F=Array.from({length:n+1},()=>new Map());F[0].set(0,1);for(let k=1;k<=n;k++)for(const [s,v] of F[k-1])for(let x=L;x<=U;x++)F[k].set(s+x,(F[k].get(s+x)||0)+v);return F}
const F=countTable(4);
function rank(x,T){let r=0,s=T;for(let i=0;i<4;i++){for(let a=L;a<x[i];a++)r+=F[3-i].get(s-a)||0;s-=x[i]}assert(s===0,"sum");return r}
function unrank(r,T){let s=T;const a=[];assert(r>=0&&r<F[4].get(T),"rank");for(let i=0;i<4;i++){for(let v=L;v<=U;v++){const c=F[3-i].get(s-v)||0;if(r<c){a.push(v);s-=v;break}r-=c}}assert(s===0&&a.length===4,"unrank");return a}
let ordinalChecks=0;const hist=new Map(),lengths=[0,0,0];
vectors([L,L,L,L],[U,U,U,U],x=>{const [T,A,a,c]=encTree(x),r=rank(x,T);assert(eq(x,unrank(r,T)),"ordinal");const [a0,a1]=arange(T),[l,h]=oneRange(A),[l2,h2]=oneRange(T-A);const b0=6+width(F[4].get(T)),b1=6+width(a1-a0+1)+width(h-l+1)+width(h2-l2+1);lengths[0]+=16;lengths[1]+=b0;lengths[2]+=b1;const k=[b0,b1].join(",");hist.set(k,(hist.get(k)||0)+1);ordinalChecks++});
class Writer{constructor(){this.a=[];this.n=0}put(v,w){assert(Number.isInteger(v)&&v>=0&&v<2**w,"field");for(let i=0;i<w;i++,this.n++){if(this.n%8===0)this.a.push(0);this.a[this.n>>3]|=((v>>i)&1)<<(this.n&7)}}done(){return {bytes:Uint8Array.from(this.a),bits:this.n}}}
class Stream{constructor(x){this.x=x;this.pos=0;this.pages=new Set()}get(w){assert(this.pos+w<=this.x.bits,"stream overrun");let v=0;for(let i=0;i<w;i++,this.pos++){this.pages.add(Math.floor(this.pos/(B*8)));v|=((this.x.bytes[this.pos>>3]>>(this.pos&7))&1)<<i}return v}}
function packGroups(groups,mode){const a=Array.from({length:4},()=>new Writer());for(const x of groups){const [T,A,v,c]=encTree(x),[lo,hi]=arange(T),[al,ah]=oneRange(A),[cl,ch]=oneRange(T-A);if(mode==="tree"){a[0].put(T-4*L,6);a[1].put(A-lo,width(hi-lo+1));a[2].put(v-al,width(ah-al+1));a[3].put(c-cl,width(ch-cl+1))}
 else if(mode==="ordinal"){a[0].put(T-4*L,6);a[1].put(rank(x,T),width(F[4].get(T)))}
 else if(mode==="root_raw"){a[0].put(T-4*L,6);a[1].put((x[0]-L)|((x[1]-L)<<4)|((x[2]-L)<<8)|((x[3]-L)<<12),16)}
 else if(mode==="raw_cols"){for(let j=0;j<4;j++)a[j].put(x[j]-L,4)}
 else if(mode==="raw_rows"){a[0].put((x[0]-L)|((x[1]-L)<<4)|((x[2]-L)<<8)|((x[3]-L)<<12),16)}
 else throw Error(mode);
 }return a.map(w=>w.done())}
function evalGroups(streams,mode,q,m,G,force=false){
 const rd=streams.map(x=>new Stream(x)),N=m*G,obs=Array.from({length:N},()=>[null,null,null,null]),seen=new Set();let decisions=0,steps=[],bounds=null,decoded=0;
 const choose=(L,U)=>{let i=0;for(let j=1;j<m;j++)if(L[j]>L[i])i=j;return {winner:i,ok:U.every((v,j)=>j===i||v<L[i]||(v===L[i]&&j>i))}};
 function rowBounds(){
  const lo=Array(m).fill(0),hi=Array(m).fill(0);
  for(let i=0;i<N;i++){const Q=q[i%G],o=obs[i],row=Math.floor(i/G);let l,h;
   if(mode==="tree"){
    if(o[0]===null){[l,h]=boxSupport(Q,[L,L,L,L],[U,U,U,U])}
    else if(o[1]===null){[l,h]=boxSupport(Q,[L,L,L,L],[U,U,U,U],o[0])}
    else{
     const [T,A,a,c]=o,[al,ah]=oneRange(A),[cl,ch]=oneRange(T-A),base=Q[3]*T+(Q[1]-Q[3])*A;
     const p=Q[0]-Q[1],r=Q[2]-Q[3],x=[a??al,a??ah],y=[c??cl,c??ch];
     l=base+Math.min(p*x[0],p*x[1])+Math.min(r*y[0],r*y[1]);h=base+Math.max(p*x[0],p*x[1])+Math.max(r*y[0],r*y[1]);
    }
   }else if(mode==="ordinal"||mode==="root_raw"){
    if(o[1]!==null){l=h=dot(o[1],Q)}
    else [l,h]=boxSupport(Q,[L,L,L,L],[U,U,U,U],o[0]??undefined);
   }else{
    l=h=0;for(let j=0;j<4;j++){const v=o[j];l+=v===null?Math.min(Q[j]*L,Q[j]*U):Q[j]*v;h+=v===null?Math.max(Q[j]*L,Q[j]*U):Q[j]*v}
   }
   lo[row]+=l;hi[row]+=h;
  }
  return [lo,hi]
 }
 function read(j){
  assert(!seen.has(j),"duplicate read");seen.add(j);steps.push(j);
  for(let i=0;i<N;i++){
   const o=obs[i];
   if(mode==="tree"){if(j===0)o[0]=rd[j].get(6)+4*L;else if(j===1){const [l,h]=arange(o[0]);o[1]=l+rd[j].get(width(h-l+1));assert(o[1]<=h,"split code")}else{const [l,h]=oneRange(j===2?o[1]:o[0]-o[1]);o[j]=l+rd[j].get(width(h-l+1));assert(o[j]<=h,"leaf code")}}
   else if(mode==="ordinal"||mode==="root_raw"){if(j===0)o[0]=rd[j].get(6)+4*L;else{if(mode==="ordinal")o[1]=unrank(rd[j].get(width(F[4].get(o[0]))),o[0]);else {const r=rd[j].get(16);o[1]=Array.from({length:4},(_,k)=>(r>>(4*k)&15)+L);assert(sum(o[1])===o[0],"root consistency")}}}
   else if(mode==="raw_cols")o[j]=rd[j].get(4)+L;
   else{const r=rd[j].get(16);for(let k=0;k<4;k++)o[k]=(r>>(4*k)&15)+L}
  }
 }
 const max=mode==="tree"||mode==="raw_cols"?4:mode==="raw_rows"?1:2;
 while(true){bounds=rowBounds();decisions++;const w=choose(...bounds);if((w.ok&&!force)||seen.size===max){
   if(force){assert(bounds[0].every((v,i)=>v===bounds[1][i]),"force exact");for(let i=0;i<N;i++){if(mode==="tree")obs[i]=decTree(obs[i]);else if(mode==="ordinal"||mode==="root_raw")obs[i]=obs[i][1]}decoded=N}
   return {winner:w.winner,bounds,pages:1+sum(rd.map(r=>r.pages.size)),reads:rd.map(r=>r.pages.size),steps,decisionPasses:decisions,decoded,code:force?obs:null};
  }
  let j;
  if(mode==="raw_cols"){const order=[0,1,2,3].sort((a,b)=>sum(q.map(x=>Math.abs(x[b])))-sum(q.map(x=>Math.abs(x[a]))));j=order.find(x=>!seen.has(x))}
  else if(mode==="tree"&&seen.size>=2){const order=[2,3].sort((a,b)=>sum(q.map(x=>Math.abs(x[2*(b-2)]-x[2*(b-2)+1])))-sum(q.map(x=>Math.abs(x[2*(a-2)]-x[2*(a-2)+1]))));j=order.find(x=>!seen.has(x))}
  else j=seen.size;
  read(j);
 }
}
const M=16,G=512,N=M*G,caseResults=[];
for(const name of ["separated","pair_consumer","mixed","near_tie","one_coordinate","sparse"]){
 let groups=Array.from({length:N},(_,i)=>Array.from({length:4},()=>name==="separated"?(i<G?5+rnd(3):-8+rnd(5)):name==="sparse"?(rnd(8)?0:rnd(3)-1):rnd(16)-8));
 const q=Array.from({length:G},()=>name==="separated"?Array.from({length:4},()=>1+rnd(10)):name==="pair_consumer"?[1,1,127,127]:name==="one_coordinate"?[0,0,0,1+rnd(127)]:Array.from({length:4},()=>rnd(256)-128));
 if(name==="near_tie"){for(let i=G;i<N;i++)groups[i]=groups[i%G].slice();groups[N-1][3]=Math.min(7,groups[N-1][3]+1);q[G-1][3]=127}
 const exact=Array(M).fill(0);for(let i=0;i<N;i++)exact[Math.floor(i/G)]+=dot(groups[i],q[i%G]);let winner=0;for(let i=1;i<M;i++)if(exact[i]>exact[winner])winner=i;
 const modes={};
 for(const mode of ["tree","ordinal","root_raw","raw_cols","raw_rows"]){
  const streams=packGroups(groups,mode),r=evalGroups(streams,mode,q,M,G),f=evalGroups(streams,mode,q,M,G,true);
  assert(r.winner===winner&&eq(f.bounds,[exact,exact])&&eq(f.code,groups),"action/reconstruction "+name+" "+mode);
  assert(r.bounds[0].every((v,i)=>v<=exact[i]&&exact[i]<=r.bounds[1][i]),"bounds");
  const bits=streams.map(s=>s.bits),stored=1+sum(streams.map(s=>Math.ceil(s.bytes.length/B)));
  modes[mode]={decisionPages:r.pages,fullPages:f.pages,storedPages:stored,logicalBits:sum(bits),streamBits:bits,readSteps:r.steps,decisionPasses:r.decisionPasses};
 }
 caseResults.push({name,winner,modes});
}
return {scope:"synthetic exact integers only; page geometry 4096B per independently padded stream plus 1 modeled manifest, whole-stream causal policy; not physical I/O nor native IQ",starTests,empty,worlds,strictVsMarginal,laminarTests,laminarInconsistent,nonLaminarRejected,quartet,directChecks,parityImage,parityOutOfBox,ordinalChecks,fullCodeBitsUniform:{raw:lengths[0]/quartet,rootOrdinal:lengths[1]/quartet,conditionalTree:lengths[2]/quartet},maxSumFiber:Math.max(...F[4].values()),region:{rows:M,quartetsPerRow:G,groups:N,cases:caseResults}};
}
console.log(JSON.stringify(transformResearch(),null,2));
