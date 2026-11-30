/* Hierarchical capacity with unused leaves and joint prefix-policy synthesis. */
function policyResearch(){
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pop=x=>{let s=0;for(;x;x&=x-1)s++;return s};
const ix=U=>Array.from({length:32},(_,i)=>i).filter(i=>U>>>i&1);
let seed=0x5ca78dc1;const rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
function hierarchy(n,D,depths,signatures){
 assert(n<=2**D&&depths.every((d,i)=>d>=0&&d<=D&&(!i||d>depths[i-1])),"depths");
 const lev=depths.map((_,i)=>{const a=new Map();for(let x=0;x<n;x++){const k=signatures.slice(0,i+1).map(s=>s[x]).join(":");if(!a.has(k))a.set(k,{worlds:[],children:[],need:0});a.get(k).worlds.push(x)}return [...a.values()]});
 for(let i=lev.length-1;i>=0;i--)for(const c of lev[i]){
  if(i===lev.length-1)c.need=Math.ceil(c.worlds.length/2**(D-depths[i]));
  else {c.children=lev[i+1].filter(d=>c.worlds.includes(d.worlds[0]));c.need=Math.ceil(c.children.reduce((s,d)=>s+d.need,0)/2**(depths[i+1]-depths[i]))}
 }
 const need=lev[0].reduce((s,c)=>s+c.need,0),feasible=need<=2**depths[0],code=Array(n).fill(-1);
 function allocate(c,i,slots){
  assert(slots.length===c.need,"class slots");
  if(i===lev.length-1){
   const f=2**(D-depths[i]);let k=0;
   for(const p of slots)for(let j=0;j<f&&k<c.worlds.length;j++)code[c.worlds[k++]]=p*f+j;
   assert(k===c.worlds.length,"leaf assignment");
  }else{
   const f=2**(depths[i+1]-depths[i]),avail=slots.flatMap(p=>Array.from({length:f},(_,j)=>p*f+j));let o=0;
   for(const d of c.children){allocate(d,i+1,avail.slice(o,o+d.need));o+=d.need}
   assert(o<=avail.length,"child allocation");
  }
 }
 if(feasible){let p=0;for(const c of lev[0]){allocate(c,0,Array.from({length:c.need},(_,i)=>p+i));p+=c.need}assert(validCode(code,D,depths,signatures),"constructed code")}
 return {need,feasible,code,levels:lev.map(v=>v.map(c=>({worlds:c.worlds,need:c.need})))};
}
function validCode(code,D,depths,sigs){
 if(new Set(code).size!==code.length||code.some(x=>x<0||x>=2**D))return false;
 for(let a=0;a<code.length;a++)for(let b=a+1;b<code.length;b++)for(let i=0;i<depths.length;i++)
  if((code[a]>>(D-depths[i]))===(code[b]>>(D-depths[i]))&&sigs[i][a]!==sigs[i][b])return false;
 return true;
}
function injections(n,M,fn,code=[],used=0){
 if(code.length===n)return !!fn(code.slice());
 for(let j=0;j<M;j++)if(!(used>>j&1)){code.push(j);if(injections(n,M,fn,code,used|(1<<j)))return true;code.pop()}return false;
}
function partitions(n){const a=[];function go(s,k){if(s.length===n){a.push(s.slice());return}for(let j=0;j<=k;j++){s.push(j);go(s,Math.max(k,j+1));s.pop()}}go([],0);return a}
// restricted-growth strings must allow labels 0..current maximum+1; function above k = next new label.
let hierarchyCases=0,feasibleCases=0,completeCases=0,nonNestedCases=0;
for(let n=1;n<=4;n++){
 const P=partitions(n);
 for(const a of P)for(const b of P)for(const D of [2,3])for(const ds of [[1,2],...(D===3?[[1,3],[2,3]]:[])]){
  if(n>2**D)continue;
  const r=hierarchy(n,D,ds,[a,b]),brute=injections(n,2**D,c=>validCode(c,D,ds,[a,b]));
  assert(r.feasible===brute,"hierarchy vs injections");hierarchyCases++;feasibleCases+=+brute;
  if(n===2**D){
   const div=ds.every((d,i)=>{const cnt=new Map();for(let x=0;x<n;x++){const k=[a,b].slice(0,i+1).map(s=>s[x]).join(":");cnt.set(k,(cnt.get(k)||0)+1)}return [...cnt.values()].every(s=>s%(2**(D-d))===0)});
   assert(div===brute,"complete divisibility");completeCases++;
  }
  if(a.some((x,i)=>a.some((y,j)=>x!==y&&b[i]===b[j])))nonNestedCases++;
 }
}
const extra=hierarchy(5,3,[1,2],[[0,0,0,1,1],[0,1,2,3,3]]);
assert(!extra.feasible&&extra.need===3&&!injections(5,8,c=>validCode(c,3,[1,2],[[0,0,0,1,1],[0,1,2,3,3]])),"fragmentation");
for(let t=0;t<40;t++){const n=5,D=3,ds=[1,2,3],sigs=ds.map(()=>Array.from({length:n},()=>rng(3)));const a=hierarchy(n,D,ds,sigs),b=injections(n,8,c=>validCode(c,D,ds,sigs));assert(a.feasible===b,"three level");hierarchyCases++;feasibleCases+=+b}
// Joint code synthesis. Unnormalized cost, joint mass by world and known query.
function make(n,D,sigs,weights,rc,sc){const m=sigs.length,all=(1<<n)-1,queries=(1<<m)-1;
 const mass=(U,j)=>ix(U).reduce((s,x)=>s+weights[x][j],0);
 const resolved=(U,j)=>{const a=ix(U);return a.length===0||a.every(x=>sigs[j][x]===sigs[j][a[0]])};
 return {n,D,m,all,queries,mass,resolved,rc,sc};
}
function jointDP(P,early=false){
 const memo=new Map(),choose=new Map(),{D,m,mass,resolved,rc,sc}=P;
 function V(U,h,p,A){
  if(!U||!A)return 0;
  if(pop(U)>2**(D-h))return Infinity;
  const k=[U,h,p,A].join(",");if(memo.has(k))return memo.get(k);
  let required=0;for(let j=0;j<m;j++)if(A>>j&1&&!resolved(U,j))required|=1<<j;
  let best=Infinity,bestChoice=null;
  for(let B=A;;B=(B-1)&A){
   if((B&required)===required&&(!early||B===required)&&(h<D||!B)){
    let cost=0;for(let j=0;j<m;j++)if(A>>j&1)cost+=mass(U,j)*((B>>j&1)?rc(U,h,p,j):sc(U,h,p,j));
    if(!B){if(cost<best){best=cost;bestChoice={B,L:0}}}
    else for(let L=U;;L=(L-1)&U){
     const R=U^L;if(pop(L)<=2**(D-h-1)&&pop(R)<=2**(D-h-1)){
      const v=cost+V(L,h+1,2*p,B)+V(R,h+1,2*p+1,B);
      if(v<best){best=v;bestChoice={B,L}}
     }if(!L)break;
    }
   }if(!B)break;
  }
  memo.set(k,best);choose.set(k,bestChoice);return best;
 }
 const cost=V(P.all,0,0,P.queries),code=Array(P.n).fill(-1);
 function build(U,h,p,A){
  if(!U)return;
  if(!A){ix(U).forEach((x,i)=>code[x]=p*2**(D-h)+i);return}
  const choice=choose.get([U,h,p,A].join(","));assert(choice,"policy choice");
  if(!choice.B){ix(U).forEach((x,i)=>code[x]=p*2**(D-h)+i);return}
  build(choice.L,h+1,2*p,choice.B);build(U^choice.L,h+1,2*p+1,choice.B);
 }
 build(P.all,0,0,P.queries);
 assert(new Set(code).size===P.n&&code.every(x=>x>=0&&x<2**D),"policy code");
 return {cost,code,states:memo.size};
}
function fixed(P,code,early){
 const {D,m,mass,resolved,rc,sc}=P;
 function J(U,h,p,j){
  if(!U)return 0;
  const st=resolved(U,j)?mass(U,j)*sc(U,h,p,j):Infinity;
  if(h===D||early&&st<Infinity)return st;
  let L=0;for(const x of ix(U))if(!(code[x]>>(D-h-1)&1))L|=1<<x;
  const cont=mass(U,j)*rc(U,h,p,j)+J(L,h+1,2*p,j)+J(U^L,h+1,2*p+1,j);
  return Math.min(st,cont);
 }
 let v=0;for(let j=0;j<m;j++)v+=J(P.all,0,0,j);return v;
}
let policyCases=0,strict=0,monotoneCases=0,assignments=0;
for(let t=0;t<90;t++){
 const n=3+rng(2),D=t%3===0?3:2,m=2+rng(2),s=Array.from({length:m},()=>Array.from({length:n},()=>rng(3))),w=Array.from({length:n},()=>Array.from({length:m},()=>1+rng(4))),R=Array.from({length:2**(D+1)},()=>Array.from({length:m},()=>rng(4))),S=Array.from({length:2**(D+1)},()=>Array.from({length:m},()=>rng(12)));
 const monotone=t%4===0,rc=(U,h,p,j)=>R[2**h+p][j],sc=(U,h,p,j)=>monotone?2*h+j:S[2**h+p][j];
 const P=make(n,D,s,w,rc,sc),dp=jointDP(P),ep=jointDP(P,true);let a=Infinity,b=Infinity;
 injections(n,2**D,code=>{a=Math.min(a,fixed(P,code,false));b=Math.min(b,fixed(P,code,true));assignments++;return false});
 assert(dp.cost===a&&ep.cost===b&&fixed(P,dp.code,false)===a&&fixed(P,ep.code,true)===b,"policy oracle");
 policyCases++;strict+=+(a<b);if(monotone){assert(a===b,"monotone");monotoneCases++}
}
const P=make(4,2,[[0,0,1,1],[0,1,0,1],[0,1,1,0]],Array.from({length:4},()=>[1,1,1]),()=>1,(U,h)=>h===1?10:0);
const optimum=jointDP(P),first=jointDP(P,true);assert(optimum.cost===24&&first.cost===60,"three demand example");
// Depth-only optional stopping closure: once a demand is known, later revelation cannot make it unknown.
let closureChecks=0;
for(let t=0;t<150;t++){
 const D=2+rng(7),r=Array.from({length:D},()=>rng(9)),s=Array.from({length:D+1},()=>rng(30)),v=s.slice();
 for(let h=D-1;h>=0;h--)v[h]=Math.min(s[h],r[h]+v[h+1]);
 for(let h=0;h<=D;h++){let c=0,b=Infinity;for(let k=h;k<=D;k++){b=Math.min(b,c+s[k]);if(k<D)c+=r[k]}assert(v[h]===b,"closure");closureChecks++}
}
return {scope:"finite exact deterministic prefix codes; known query; joint world/query mass; node/path dependent nonnegative read/stop costs; unused leaves allowed, no physical cache modeled",hierarchyCases,feasibleCases,completeCases,nonNestedCases,fragmentation:extra,policyCases,strict,monotoneCases,assignments,threeDemand:{optimalCost:optimum.cost,earliestCost:first.cost,mass:12,meanOptimal:optimum.cost/12,meanEarliest:first.cost/12,optimalCode:optimum.code,earliestCode:first.code},closureChecks};
}
console.log(JSON.stringify(policyResearch(),null,2));
