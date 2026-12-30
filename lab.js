// Exact fractions, and the three factorizations told step by step. No screen code here.
const Lab=(()=>{
const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a};
const F=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}const k=g(n,d)||1n;return{n:n/k,d:d/k}};
const add=(a,b)=>F(a.n*b.d+b.n*a.d,a.d*b.d),mul=(a,b)=>F(a.n*b.n,a.d*b.d),neg=a=>F(-a.n,a.d),sub=(a,b)=>add(a,neg(b)),div=(a,b)=>F(a.n*b.d,a.d*b.n),eq=(a,b)=>a.n===b.n&&a.d===b.d,num=a=>Number(a.n)/Number(a.d);
const ZERO=F(0),ONE=F(1);
// reads 3, -2, 1.5, 3/4 ; null when it is not a number
const parse=s=>{s=String(s).trim().replace(/[−–]/g,'-').replace(',','.');const m=/^([+-]?)(\d{1,9})(?:\.(\d{1,12}))?(?:\/(\d{1,9}))?$/.exec(s);if(!m||m[4]!==undefined&&/^0+$/.test(m[4]))return null;const p=m[3]||'';const v=F(BigInt(m[2]+p),10n**BigInt(p.length)*BigInt(m[4]||1));return m[1]==='-'?neg(v):v};
const str=a=>a.d===1n?`${a.n}`:`${a.n}/${a.d}`;
const eye=n=>[...Array(n)].map((_,i)=>[...Array(n)].map((_,j)=>i===j?ONE:ZERO)),copy=M=>M.map(r=>[...r]);
const prod=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>add(s,mul(x,B[k][j])),ZERO)));
const same=(A,B)=>A.every((r,i)=>r.every((x,j)=>eq(x,B[i][j])));
const sym=A=>A.every((r,i)=>r.every((x,j)=>eq(x,A[j][i])));
const p=a=>a.n<0n||a.d!==1n?`(${str(a)})`:str(a);
// one elimination for Doolittle ('D') and Crout ('C'); exchanges rows when a pivot is zero
function lu(A0,kind,b){
 const n=A0.length,A=copy(A0),L=[...Array(n)].map(()=>Array(n).fill(null)),perm=[...Array(n).keys()],steps=[],crout=kind==='C',Ln=crout?'L′':'L',Un=crout?'U′':'U';let swaps=0;
 const push=(title,text,o={})=>steps.push({title,text,A:copy(A),L:copy(L),...o});
 push('We start with A',crout?'For each column: copy, divide, eliminate.':'For each column: find the multipliers, then make zeros under the pivot.');
 for(let k=0;k<n;k++){
  if(A[k][k].n===0n){let r=k+1;while(r<n&&A[r][k].n===0n)r++;
   if(r===n)return{steps,fail:`Column ${k+1} has no possible pivot. The matrix is not invertible.`};
   push(`The pivot of column ${k+1} is zero`,`We cannot divide by 0. There is a non-zero number in row ${r+1}: we exchange rows ${k+1} and ${r+1}.`,{piv:[k,k],hot:[k,r]});
   [A[k],A[r]]=[A[r],A[k]];[L[k],L[r]]=[L[r],L[k]];[perm[k],perm[r]]=[perm[r],perm[k]];swaps++;
   push(`Rows ${k+1} and ${r+1} are exchanged`,`The same exchange is done in ${Ln}, and later in b.`,{piv:[k,k],hot:[k,r]})}
  const pv=A[k][k];
  if(crout){for(let i=k;i<n;i++)L[i][k]=A[i][k];
   push(`Column ${k+1}: copy`,`We copy the column into L′, from the diagonal to the bottom.`,{piv:[k,k],col:k});
   A[k]=A[k].map(x=>div(x,pv));push(`Column ${k+1}: divide`,`Row ${k+1} ← row ${k+1} ÷ ${p(pv)}. The pivot becomes 1.`,{piv:[k,k],hot:[k]})}
  if(k<n-1){const say=[];for(let i=k+1;i<n;i++){const m=crout?L[i][k]:div(A[i][k],pv);if(!crout)L[i][k]=m;if(m.n!==0n)say.push(`L${i+1} ← L${i+1} − ${p(m)} L${k+1}`)}
   const mult=crout?'':`Multipliers: ${[...Array(n-k-1)].map((_,q)=>`m${k+q+2}${k+1} = ${str(L[k+1+q][k])}`).join(', ')}. `;
   for(let i=k+1;i<n;i++){const m=L[i][k];A[i]=A[i].map((x,j)=>sub(x,mul(m,A[k][j])))}
   push(`Column ${k+1}: eliminate`,mult+(say.length?say.join(', ')+'.':'The zeros are already there: nothing to do.'),{piv:[k,k],hot:[...Array(n-k-1)].map((_,q)=>k+1+q)})}
 }
 const Lf=L.map((r,i)=>r.map((x,j)=>x??(i===j?ONE:ZERO))),U=copy(A),PA=perm.map(i=>A0[i]);
 const det=(crout?Lf:U).reduce((d,r,i)=>mul(d,r[i]),swaps%2?neg(ONE):ONE);
 const res={steps,L:Lf,U,perm,swaps,det,ok:same(prod(Lf,U),PA),Ln,Un};
 if(b){const pb=perm.map(i=>b[i]),y=[];for(let i=0;i<n;i++){let s=pb[i];for(let j=0;j<i;j++)s=sub(s,mul(Lf[i][j],y[j]));y.push(div(s,Lf[i][i]))}
  const x=Array(n);for(let i=n-1;i>=0;i--){let s=y[i];for(let j=i+1;j<n;j++)s=sub(s,mul(U[i][j],x[j]));x[i]=div(s,U[i][i])}Object.assign(res,{y,x,pb})}
 return res}
// Cholesky with ordinary numbers, because of the square roots
function cholesky(A0,b){
 if(!sym(A0))return{steps:[],fail:'This matrix is not symmetric, so Cholesky is impossible. Use Doolittle or Crout.'};
 const n=A0.length,A=A0.map(r=>r.map(num)),L=[...Array(n)].map((_,i)=>[...Array(n)].map((_,j)=>j>i?0:null)),steps=[],f=x=>+(Math.round(x*1e4)/1e4),q=x=>x<0?`(${f(x)})`:`${f(x)}`;
 const push=(title,text,o={})=>steps.push({title,text,A:A0,L:L.map(r=>[...r]),...o});
 push('A is symmetric','We find R column by column. If a number under a square root is not positive, we stop.');
 const D=lu(A0,'D');const bad=D.fail||D.swaps?-1:D.U.findIndex((r,i)=>r[i].n<=0n);
 for(let k=0;k<n;k++){let s=A[k][k];const t=[];for(let j=0;j<k;j++){s-=L[k][j]**2;t.push(` − ${q(L[k][j])}²`)}
  if(!(s>1e-10)){push(`Column ${k+1}: we must stop`,`${f(A[k][k])}${t.join('')} = ${f(s)}. This number is not positive.`,{piv:[k,k]});return{steps,fail:'The matrix is symmetric, but not positive definite. Cholesky is impossible.'}}
  L[k][k]=Math.sqrt(s);const w=[];
  for(let i=k+1;i<n;i++){let u=A[i][k];const z=[];for(let j=0;j<k;j++){u-=L[i][j]*L[k][j];z.push(` − ${q(L[i][j])}·${q(L[k][j])}`)}L[i][k]=u/L[k][k];if(Math.abs(L[i][k])<1e-12)L[i][k]=0;w.push(`r${i+1}${k+1} = (${f(A[i][k])}${z.join('')}) ÷ ${f(L[k][k])} = ${f(L[i][k])}`)}
  push(`Column ${k+1}`,[`r${k+1}${k+1} = √(${f(A[k][k])}${t.join('')}) = ${f(L[k][k])}`,...w].join('. ')+'.',{piv:[k,k],col:k})}
 const U=L.map((_,i)=>L.map(r=>r[i])),res={steps,L,U,perm:[...Array(n).keys()],swaps:0,det:D.det,ok:A.every((r,i)=>r.every((a,j)=>Math.abs(a-L[i].reduce((s,v,k)=>s+v*L[j][k],0))<1e-8)),Ln:'R',Un:'Rᵀ'};
 if(b){const e=lu(A0,'D',b);res.x=e.x;const y=[];for(let i=0;i<n;i++)y.push((num(b[i])-y.reduce((s,v,j)=>s+v*L[i][j],0))/L[i][i]);res.y=y.map(v=>Math.abs(v)<1e-12?0:v);res.pb=b}
 return res}
return{F,parse,str,eq,num,eye,prod,same,sym,lu,cholesky,ZERO,ONE}})();
if(typeof module!=='undefined')module.exports=Lab;
