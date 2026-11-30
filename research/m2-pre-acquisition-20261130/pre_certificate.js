/* Pre-acquisition certificates and exact aggregate residual repair. */
function preCertificate(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},P=256,N=512,K=96,G=4,T=12,M=K*G,MAX=15*N/G;
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function make(kind){let b=new Uint8Array(K*P);for(let i=0;i<K*N;i++){let x=kind==="stable"?9+rnd(7):kind==="near"?((i&4)?15-((b[(i-4)>>1]>>(4*((i-4)&1)))&15):rnd(16)):rnd(16);let j=i>>1,s=4*(i&1);b[j]=(b[j]&~(15<<s))|(x<<s)}return b}
function get(b,i){return(b[i>>1]>>(4*(i&1)))&15}
function sums(b){let a=Array(M).fill(0);for(let i=0;i<K*N;i++)a[Math.floor(i/N)*G+i%G]+=get(b,i);return a}
function packed(a,w){let b=new Uint8Array(Math.ceil(a.length*w/8));for(let i=0;i<a.length;i++){A(a[i]>=0&&a[i]<2**w,"packing");for(let j=0;j<w;j++)if(a[i]>>j&1){let k=i*w+j;b[k>>3]|=1<<(k&7)}}return b}
function field(b,w,i){let v=0;for(let j=0;j<w;j++){let k=i*w+j;v|=((b[k>>3]>>(k&7))&1)<<j}return v}
function pagesFor(i,w){let a=Math.floor(i*w/(8*P)),b=Math.floor((i*w+w-1)/(8*P));return a===b?[a]:[a,b]}
const coef=(q,s,k)=>q===0?(s===0?2:s===1?1:-1):((q*7+s*11+k*5)%9)-4;
function reference(b,q,off){let v=[0,0,0];for(let i=0;i<K*N;i++){let x=get(b,i)-8,k=Math.floor(i/N)*G+i%G;for(let s=0;s<3;s++)v[s]+=coef(q,s,k)*(off?((i%7)-3):1)*x}return [0,1,2].sort((a,b)=>v[b]-v[a]||a-b)[0]}
function run(kind,mode){
 seed=0x91ac7315;let b=make(kind),a=sums(b),q=kind==="stable"?0:1,reads=0,buildPages=0,writerTouches=0,manifestReads=0,certOps=0,rawTerms=0,refines=0,early=0,offCalls=0,epoch=0,stale=0,trace=[],Q,R,E;
 function compile(){buildPages+=K;rawTerms+=K*N;a=sums(b);Q=packed(a.map(x=>Math.floor(x/64)),5);R=packed(a.map(x=>x%64),6);E=packed(a,11)}
 if(mode!=="raw")compile();
 for(let t=0;t<T;t++){
  if(t===6){ // one source generation change, known mutation but no old/new value receipt to consumer
   let i=rnd(K*N),j=i>>1,sh=4*(i&1),x=(get(b,i)+1)%16;b[j]=(b[j]&~(15<<sh))|(x<<sh);writerTouches++;epoch++;
   if(mode!=="raw"){stale++;compile()} // no stale header accepted
  }
  let r0=reads,off=t===9,got;
  if(mode==="raw"||off){reads+=K;rawTerms+=K*N;got=reference(b,q,off);offCalls+=+off}
  else{
   manifestReads++;reads++; // shared generation/contract metadata page
   let known=new Set(),lo=Array(M).fill(0),hi=Array(M).fill(MAX),w=mode==="prefix"?6:11,body=mode==="prefix"?R:E;
   if(mode==="prefix"){reads+=Math.ceil(Q.length/P);for(let k=0;k<M;k++){lo[k]=field(Q,5,k)*64;hi[k]=Math.min(MAX,lo[k]+63)}}
   function update(){for(let k=0;k<M;k++)if(pagesFor(k,w).every(p=>known.has(p))){let z=field(body,w,k);if(mode==="prefix")z+=field(Q,5,k)*64;lo[k]=hi[k]=z}}
   function decide(){
    let mid=Array.from({length:3},(_,s)=>lo.reduce((v,x,k)=>v+coef(q,s,k)*(x+hi[k]-16*(N/G)),0)),order=[0,1,2].sort((a,b)=>mid[b]-mid[a]||a-b),winner=order[0];
    for(let other of order.slice(1)){let l=0;for(let k=0;k<M;k++){let c=coef(q,winner,k)-coef(q,other,k),x=lo[k]-8*N/G,y=hi[k]-8*N/G;l+=Math.min(c*x,c*y);certOps++}if(l<Number(winner>other))return null}
    return winner
   }
   got=decide();early+=+(got!==null);
   while(got===null){let best=-1,score=-1;
    for(let p=0;p<Math.ceil(body.length/P);p++)if(!known.has(p)){let z=0;for(let k=0;k<M;k++)if(pagesFor(k,w).includes(p)&&lo[k]!==hi[k])z+=hi[k]-lo[k];if(z>score){score=z;best=p}}
    A(best>=0,"exact termination");known.add(best);reads++;refines++;update();got=decide()
   }
  }
  A(got===reference(b,q,off),"protected decision");trace.push({t,q,got,reads:reads-r0,epoch,off});q=kind==="stable"?0:(q+1+got)%5
 }
 return {kind,mode,reads,buildPages,totalReadWithBuild:reads+buildPages,writerTouches,manifestReads,certOps,rawTerms,refines,early,offCalls,stale,rawB:K*P,prefixB:mode==="prefix"?Q.length:0,suffixB:mode==="prefix"?R.length:0,exactB:mode==="exact"?E.length:0,metadataB:mode==="raw"?0:P,trace}
}
let repairChecks=0,packedRoundtrips=0;
for(let kind of ["stable","near","mixed"]){
 seed=0x91ac7315;let b=make(kind),a=sums(b),Q=packed(a.map(x=>Math.floor(x/64)),5),R=packed(a.map(x=>x%64),6),E=packed(a,11);
 let reconstructed=Array.from({length:M},(_,k)=>64*field(Q,5,k)+field(R,6,k));
 for(let k=0;k<M;k++){A(reconstructed[k]===a[k]&&field(E,11,k)===a[k],"exact residual");packedRoundtrips++}
 for(let q=0;q<5;q++)for(let s=0;s<3;s++){
  let v=reconstructed.reduce((s0,x,k)=>s0+coef(q,s,k)*(x-8*N/G),0),w=0;
  for(let i=0;i<K*N;i++)w+=coef(q,s,Math.floor(i/N)*G+i%G)*(get(b,i)-8);
  A(v===w,"exact repaired action");repairChecks++
 }
}
let cases=[];for(let kind of ["stable","near","mixed"])for(let mode of ["prefix","exact","raw"])cases.push(run(kind,mode));
for(let kind of ["stable","near","mixed"]){let z=cases.filter(x=>x.kind===kind);A(z.every(x=>JSON.stringify(x.trace.map(t=>[t.q,t.got]))===JSON.stringify(z[0].trace.map(t=>[t.q,t.got]))),"same query")}
const coalesced={pageB:4096,rawPages:Math.ceil(K*P/4096),compiledPayloadB:528,manifestB:P,compiledPages:Math.ceil((528+P)/4096),rawCold:12*6,compiledCold:11+6,build:2*6,compiledTotal:29,shortOneQueryRaw:6,shortOneQueryCompiled:7,scope:'Coalesced 4KiB page model: one aligned extent holds manifest and all exact aggregates or prefix+suffix; both read identical one page/menu, six/offmenu, two full builds. Cold per query; no actual hardware.'};return {repairChecks,packedRoundtrips,coalesced,scope:"Synthetic actual packed int4 micro-pages (256 bytes, NOT physical 4KiB), 96 tiles, 4 group sums each. Exact top1 with deterministic tie, adaptive query, one off-menu raw fallback, generation change requires rebuilding. 5-bit quotient + 6-bit residual exact correction versus 11-bit exact derived raw aggregate with progressive reads, and raw sweep; equal cold-page model, common metadata page charged. No authentication or physical measurement. Raw can implement same prefix, old/new update may improve both.",cases}
}
console.log(JSON.stringify(preCertificate(),null,2));
