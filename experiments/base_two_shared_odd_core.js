// Order-preserving classification of the all-odd-factor high branch on S containing 2.
function pairs(q){
 const types=[[1,0,0],[2,0,2],[3,0,2],[4,0,3],[1,1,2],[2,1,3],[1,2,4]];
 const ends=types.flatMap(([v,a,c])=>(a?[1,2,3,4].filter(r=>r!==q):[-1]).map(r=>({v,a,c,r,T:a+1,sat:+(v===2&&a===1||v===1&&a===2)})));
 const out=new Map(),cnt=e=>Math.max(2,e.T)+Math.max(2,e.v*e.T);
 for(const x of ends)for(const y of ends){
 const c=x.c+y.c,sat=x.sat+y.sat;if(c>4||sat>1||cnt(x)+cnt(y)>10)continue;
 const m=2**(Math.min(x.v,y.v)+1),r=x.v===y.v?0:m/2;
 const opts=[0,1,2].map(t=>{
 if(t===q)return [[0,0,0,0,-1,0]];
 if(t===0)return [[0,y.v-x.v,0,0,-1,0]];
 const labels=[...new Set([x,y].filter(e=>e.a&&e.r!==t).map(e=>e.r))];
 const orders=[[0,-1,0],[2,-1,0],[3,-1,0],[4,-1,0],[99,-1,0],...labels.flatMap(r=>[[0,r,1],[2,r,1],[0,r,2]])],res=new Map();
 for(const [v,r,a] of orders){
 if(a&&r<3&&r>=t)continue;
 const hit=e=>+(e.v>=v&&(a===0||(e.r===r&&e.a>=a)));
 const h=hit(y)-hit(x),b=hit(y)*(y.r===t?y.a:0)-hit(x)*(x.r===t?x.a:0);
 if(q===0){if(h&&a)res.set([h,b,-1,v,r,a].join(),[h,b,-1,v,r,a]);}
 else res.set([0,b+h,0,v,r,a].join(),[0,b+h,0,v,r,a]);
 }return [...res.values()];
 });
 for(const a of opts[0])for(const b of opts[1])for(const d of opts[2]){
 const v=[a,b,d],key=[c,sat,m,r,x.v,x.a,x.r,y.v,y.a,y.r,...v.flat()].join();
 out.set(key,{c,sat,m,r,v,x,y});
 }
 }return [...out.values()].sort((a,b)=>a.c-b.c);
}

function row(t,p,s){
 const {m,r}=p[t];let lo=0,hi=0;
 for(let q=0;q<3;q++)if(q!==t){const [a,b,u]=p[q].v[t],sg=s[t]*s[q],k=a*sg;lo+=sg*b;hi+=sg*b;if(k>0){lo+=2;hi+=u<0?Infinity:u;}if(k<0){lo-=u<0?Infinity:u;hi-=2;}}
 const lower=Math.max(1,lo);return lower+((r-lower%m+m)%m)<=hi;
}

function run(){
 const P=[0,1,2].map(pairs);let tests=0,n=0;const groups=new Map();
 const check=(ok,msg)=>{if(!ok)throw Error(msg);};
 for(const x of P[0])for(const y of P[1]){if(x.c+y.c>6)break;for(const z of P[2]){
 if(x.c+y.c+z.c>6)break;if(x.sat+y.sat+z.sat>1)continue;
 const p=[x,y,z];
 for(const s of [[1,1,-1],[1,-1,1],[1,-1,-1]]){
 tests++;if(!row(0,p,s)||!row(1,p,s)||!row(2,p,s))continue;
 n++;const D0=s[0]*(s[1]*y.v[0][1]+s[2]*z.v[0][1]);
 check(s.join()==="1,-1,-1","signs");
 check(x.x.a===1&&x.x.r>=3&&x.y.a===0,"common external core");
 for(const t of [1,2])check(x.v[t][0]===-1&&x.v[t][1]===0&&x.v[t][4]===x.x.r&&x.v[t][5]===1,"high order core");
 check([1,2].includes(x.x.v)&&[1,2,3].includes(x.y.v),"base2 dyadic types");
 for(const a of [y,z]){
   check(a.x.a===0&&a.y.a===0&&a.y.v===1&&[1,3].includes(a.x.v),"odd donor shape");
 }
 const key=[x.x.v,x.y.v,D0,+(y.x.v===3)+ +(z.x.v===3)].join();
 groups.set(key,(groups.get(key)||0)+1);
 }
 }}
 check(n===650,"survivor count");check(groups.size===4,"four grouped shapes");
 return {sizes:P.map(p=>p.length),tests,n,groups:[...groups].sort()};
}
console.log(JSON.stringify(run(),null,2));
