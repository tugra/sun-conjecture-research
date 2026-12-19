// Restrict contributing high orders, never ordinary/noncontributing orders.
function pairs(q,even,mode){
 const types=[[1,0,0],[2,0,2],[3,0,2],[4,0,3],[1,1,2],[2,1,3],[1,2,4]];
 const ends=types.flatMap(([v,a,c])=>(a?[0,1,2,3,4].filter(r=>r!==q&&r!==even):[-1]).map(r=>({v,a,c,r,T:a+1,sat:+(v===2&&a===1||v===1&&a===2)})));
 const mincnt=e=>Math.max(2,e.T)+Math.max(2,e.v*e.T);
 const out=new Map();
 for(const x of ends)for(const y of ends){
  const c=x.c+y.c,sat=x.sat+y.sat;if(c>4||sat>1||mincnt(x)+mincnt(y)>10)continue;
  const m=2**(Math.min(x.v,y.v)+1),r=x.v===y.v?0:m/2;
  const opts=[0,1,2].map(t=>{
   if(t===q)return [[0,0,0]];
   if(t===even)return [[0,y.v-x.v,0]];
   const labels=[...new Set([x,y].filter(e=>e.a&&e.r!==t).map(e=>e.r))];
   const orders=[[0,-1,0],[2,-1,0],[3,-1,0],[4,-1,0],[99,-1,0],...labels.flatMap(r=>[[0,r,1],[2,r,1],[0,r,2]])];
   const set=new Map();
   for(const [v,r,a] of orders){
    if(a&&r<3&&r>=t)continue;
    const hit=e=>+(e.v>=v&&(a===0||(e.r===r&&e.a>=a)));
    const hx=hit(x),hy=hit(y),h=hy-hx,b=hy*(y.r===t?y.a:0)-hx*(x.r===t?x.a:0);
    const normal=[0,b+h,0];set.set(normal.join(),normal);
    if(!h||q===even&&!a)continue;
    if(mode===1&&(a||v!==2))continue;
    if(mode===2&&!a)continue;
    if(mode===3&&a)continue;
    const upper=q<t&&!a?2**(v-1)-1:-1;
    if(upper!==-1&&upper<2)continue;
    const high=[h,b,upper];set.set(high.join(),high);
   }return [...set.values()];
  });
  for(const a of opts[0])for(const b of opts[1])for(const d of opts[2]){
   const v=[a,b,d],key=[c,sat,m,r,...v.flat()].join();
   if(!out.has(key))out.set(key,{c,sat,m,r,v,x,y});
  }
 }return [...out.values()].sort((a,b)=>a.c-b.c);
}

function row(t,p,s){
 const {m,r}=p[t];let lo=0,hi=0;
 for(let q=0;q<3;q++)if(q!==t){const [a,b,u]=p[q].v[t],sg=s[t]*s[q],k=a*sg;lo+=sg*b;hi+=sg*b;if(k>0){lo+=2;hi+=u<0?Infinity:u;}if(k<0){lo-=u<0?Infinity:u;hi-=2;}}
 const lower=Math.max(1,lo);return lower+((r-lower%m+m)%m)<=hi;
}

function run(mode){
 const results=[];
 for(const even of [-1,0]){
  const P=[0,1,2].map(q=>pairs(q,even,mode)),masks=new Map();let tests=0;
  for(const x of P[0])for(const y of P[1]){if(x.c+y.c>6)break;for(const z of P[2]){
   if(x.c+y.c+z.c>6)break;if(x.sat+y.sat+z.sat>1)continue;
   const p=[x,y,z];let mask=0;
   for(let q=0;q<3;q++)for(let t=0;t<3;t++)if(p[q].v[t][0])mask|=1<<(q*3+t);
   for(const s of [[1,1,-1],[1,-1,1],[1,-1,-1]]){
    tests++;if(!row(0,p,s)||!row(1,p,s)||!row(2,p,s))continue;
    masks.set(mask,(masks.get(mask)||0)+1);
   }
  }}
  const raw=[...masks].sort((a,b)=>a[0]-b[0]);
  const remaining=raw.filter(([mask])=>new Set(Array.from({length:9},(_,i)=>i).filter(i=>mask&(1<<i)).map(i=>i%3)).size>=2);
  results.push({even,sizes:P.map(p=>p.length),tests,raw,remaining});
 }
 return results;
}

function main(){
 const results=[0,1,2,3].map(mode=>({mode,results:run(mode)}));
 const bits=m=>m.toString(2).replace(/0/g,"").length;
 const assert=(v,msg)=>{if(!v)throw Error(msg);};
 for(const {mode,results:r} of results){
  for(let j=0;j<2;j++){
   const baseline=new Set(results[0].results[j].raw.map(x=>x[0]));
   assert(r[j].raw.every(x=>baseline.has(x[0])),"restricted masks outside baseline");
  }
  if(mode===1)assert(r[0].remaining.map(x=>x[0]).join()==="136,192,200","order4 masks");
  if(mode===2){
   assert(r[0].remaining.every(([m])=>bits(m)>=3),"odd-core all-odd two-edge survivor");
   assert(r[1].remaining.map(x=>x[0]).join()==="6","odd-core support2 masks");
  }
  if(mode===3)assert(!r[1].remaining.length,"dyadic-only support2 survivor");
 }
 assert(3n*5n*17n*257n===2n**16n-1n,"base2 factorization");
 for(const p of [3,5,17,257])for(let d=2;d*d<=p;d++)assert(p%d!==0,"base2 factor primality");
 return results.map(({mode,results:r})=>({mode,results:r.map(({even,sizes,tests,raw,remaining})=>({even,sizes,tests,rawCount:raw.reduce((s,x)=>s+x[1],0),rawMasks:raw.map(x=>x[0]),remainingCount:remaining.reduce((s,x)=>s+x[1],0),remainingMasks:remaining.map(x=>x[0])}))}));
}
console.log(JSON.stringify(main(),null,2));
