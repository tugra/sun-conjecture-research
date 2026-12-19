// Exact combinatorial and elimination-identity controls; not actual collision search.
function run(){
  const feasible=[];
  let tests=0;
  for(let N=8;N<=10;N++)for(let A=6;A<=8;A++)for(let B=2;B<=4;B++){
    tests++;
    const U=N-A-B;
    if(U<0||U<8-A||U<4-B)continue;
    if(A+2*(8-A)>N||B+2*(4-B)>N-4)continue;
    feasible.push({N,A,B,U});
  }
  const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
  assert(JSON.stringify(feasible)===JSON.stringify([{N:10,A:6,B:2,U:2}]),"unique count pattern");
  // Canonical labels: A0..A5 pure at a; B0..B1 pure at b;
  // X0..X1 unanchored; each mixed component uses one of each.
  let arrangements=0;
  for(const beta of [[0,1],[1,0]])for(const x of [[0,1],[1,0]])
    for(let a0=0;a0<6;a0++)for(let a1=0;a1<6;a1++)if(a0!==a1)
      for(const y of [[0,1],[1,0]]){
        const mixedA=beta.map((b,i)=>({B:b,X:x[i]}));
        const mixedB=[a0,a1].map((a,i)=>({A:a,X:y[i]}));
        for(const u of [0,1]){
          assert(mixedA.filter(c=>c.X===u).length===1,"shared X at a");
          assert(mixedB.filter(c=>c.X===u).length===1,"shared X at b");
        }
        arrangements++;
      }
  // Verify elimination identity with integer fixtures, independent of prime realization.
  let identities=0;
  for(const A of [3n,5n,7n])for(const B of [11n,13n,17n])for(const X of [19n,23n,29n])
    for(let j=1n;j<=3n;j++)for(let k=1n;k<=3n;k++)for(let m=1n;m<=4n;m++)for(let n=1n;n<=4n;n++){
      const F=A**j*X**n,G=B**k*X**m;
      assert(G**n*A**(j*m)===F**m*B**(k*n),"cross cancellation");
      identities++;
    }
  return {tests,feasible,arrangements,identities};
}
console.log(JSON.stringify(run(),null,2));
