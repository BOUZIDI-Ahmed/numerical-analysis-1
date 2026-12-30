// The equation lab and the number lab: only calculation, no screen code here.
const Calc=(()=>{
/* ---------- read a formula like 3x^2 - sin(x) ---------- */
const FN={sin:[Math.sin,Math.cos],cos:[Math.cos,x=>-Math.sin(x)],tan:[Math.tan,x=>1/Math.cos(x)**2],asin:[Math.asin,x=>1/Math.sqrt(1-x*x)],acos:[Math.acos,x=>-1/Math.sqrt(1-x*x)],atan:[Math.atan,x=>1/(1+x*x)],sinh:[Math.sinh,Math.cosh],cosh:[Math.cosh,Math.sinh],tanh:[Math.tanh,x=>1-Math.tanh(x)**2],exp:[Math.exp,Math.exp],ln:[Math.log,x=>1/x],log:[Math.log10,x=>1/(x*Math.LN10)],sqrt:[Math.sqrt,x=>.5/Math.sqrt(x)],cbrt:[Math.cbrt,x=>1/(3*Math.cbrt(x)**2)],abs:[Math.abs,Math.sign]};
const ALIAS={arcsin:'asin',arccos:'acos',arctan:'atan',log10:'log',racine:'sqrt',sen:'sin',tg:'tan'};
function parse(src){
 let s=String(src).toLowerCase().replace(/[−–]/g,'-').replace(/[×·]/g,'*').replace(/÷/g,'/').replace(/π/g,'pi').replace(/√/g,'sqrt').replace(/²/g,'^2').replace(/³/g,'^3').replace(/(\d),(\d)/g,'$1.$2').replace(/\*\*/g,'^').replace(/\s+/g,' ').trim();
 const T=[];let i=0;
 while(i<s.length){const r=s.slice(i);let m;if(r[0]===' '){i++;continue}
  if(m=/^(\d+\.?\d*|\.\d+)/.exec(r))T.push({n:+m[0]});
  else if(m=/^[a-z]+(10)?/.exec(r)){let w=m[0];w=ALIAS[w]||w;if(FN[w]&&w!=='x')T.push({f:w});else{ // letters stuck together, like xsin or xe
    const k=Object.keys({...FN,...ALIAS}).sort((a,b)=>b.length-a.length).find(k=>w.startsWith(k));let c=k||(w.startsWith('pi')?'pi':w[0]);if(k)T.push({f:ALIAS[k]||k});else if(c==='x')T.push({x:1});else if(c==='pi')T.push({n:Math.PI});else if(c==='e')T.push({n:Math.E});else throw`The app does not know “${m[0]}”. Use the letter x.`;i+=c.length;continue}}
  else if(m=/^[-+*/^()]/.exec(r))T.push({o:r[0]});else if(m=/^[|\[\]=]/.exec(r))throw r[0]==='='?'Write only f(x), without “= 0”.':r[0]==='|'?'Write abs(x) and not |x|.':'Use only the brackets ( ).';else throw`The app cannot read “${r[0]}”.`;
  i+=m[0].length}
 let p=0;const pk=()=>T[p],is=o=>T[p]?.o===o;
 const sum=()=>{let a=prod();while(is('+')||is('-')){const o=T[p++].o,b=prod();a={o,a,b}}return a};
 const prod=()=>{let a=unary();for(;;){if(is('*')||is('/')){const o=T[p++].o,b=unary();a={o,a,b}}else if(pk()&&!pk().o||is('('))a={o:'*',a,b:pow()};else return a}};
 const unary=()=>{if(is('-')){p++;return{o:'neg',a:unary()}}if(is('+')){p++;return unary()}return pow()};
 const pow=()=>{const a=atom();if(is('^')){p++;return{o:'^',a,b:unary()}}return a};
 const atom=()=>{const t=T[p++];if(!t)throw'The formula is not finished.';if(t.n!==undefined||t.x)return t;if(t.f){let e=null;if(is('^')){p++;e=atom()}if(!is('('))throw`Write brackets after ${t.f}, like ${t.f}(x).`;const a={o:'fn',f:t.f,a:atom()};return e?{o:'^',a,b:e}:a}if(t.o==='('){const a=sum();if(!is(')'))throw'A bracket “)” is missing.';p++;return a}throw t.o===')'?'There is one bracket “)” too many.':'Two signs are side by side, or a number is missing.'};
 if(!T.length)throw'Write a formula first.';const tree=sum();if(p<T.length)throw'There is one bracket “)” too many.';
 // value and derivative together
 const cst=t=>t.x?false:t.n!==undefined?true:cst(t.a)&&(!t.b||cst(t.b));
 const ev=(t,x)=>{if(t.n!==undefined)return[t.n,0];if(t.x)return[x,1];const[a,da]=ev(t.a,x);if(t.o==='neg')return[-a,-da];if(t.o==='fn')return[FN[t.f][0](a),da===0?0:FN[t.f][1](a)*da];const[b,db]=ev(t.b,x);
  switch(t.o){case'+':return[a+b,da+db];case'-':return[a-b,da-db];case'*':return[a*b,da*b+a*db];case'/':return[a/b,(da*b-a*db)/(b*b)];case'^':if(cst(t.b)){if(a<0&&t.b.o==='/'&&t.b.b.n%2===1&&t.b.a.n!==undefined){const v=(t.b.a.n%2?-1:1)*(-a)**b;return[v,b*v/a*da]}return[a**b,b===0?0:b*a**(b-1)*da]}return[a**b,a**b*(db*Math.log(a)+(a===0?0:b*da/a))]}};
 const f=x=>ev(tree,x)[0];f.d=x=>ev(tree,x)[1];return f}
/* ---------- the five methods ---------- */
const ok=v=>Number.isFinite(v),nf=v=>{if(!ok(v))return'not defined';if(v===0)return'0';const a=Math.abs(v);if(a<1e-4||a>=1e7){const[m,e]=v.toExponential(2).split('e');return`${m.replace('-','−')}·10^${(+e+'').replace('-','−')}`}return(+v.toFixed(6)+'').replace('-','−')};
const MAX=100;
function solve(m,{f,g,a,b,x0,x1,tol}){
 const R=[],bad=(msg,extra)=>({rows:R,fail:msg,...extra}),end=(x,msg)=>({rows:R,x,msg});
 if(m==='bis'||m==='fp'){
  const A=a,B=b;if(!(a<b))return bad('The number a must be smaller than b.');let fa=f(a),fb=f(b);if(!ok(fa)||!ok(fb))return bad(`f(${nf(ok(fa)?b:a)}) is not defined. Choose another interval.`);
  if(fa===0)return end(a,`f(a) = 0: the end a = ${nf(a)} is a root.`);if(fb===0)return end(b,`f(b) = 0: the end b = ${nf(b)} is a root.`);
  if(fa*fb>0)return bad(`f(a) = ${nf(fa)} and f(b) = ${nf(fb)} have the same sign. The method cannot start. Choose another interval.`);
  const start=Math.min(Math.abs(fa),Math.abs(fb));let c0=null;
  for(let n=0;n<MAX;n++){const c=m==='bis'?(a+b)/2:(a*fb-b*fa)/(fb-fa),fc=f(c);if(!ok(fc))return bad(`f(${nf(c)}) is not defined. f is not continuous here, so the method does not work.`);
   const left=fa*fc<0;R.push({n,a,b,c,fc,fa,fb,left,err:m==='bis'?(b-a)/2:c0===null?null:Math.abs(c-c0)});
   if(fc===0)return end(c,`f(c${n}) = 0: we have the exact root.`);
   const e=R[n].err;if(e!==null&&e<=tol){if(m==='bis'&&Math.abs(fc)>1000*start&&Math.abs(fc)>10)return bad(`The values of f become very large near ${nf(c)}. This is a jump, not a root: f is not continuous.`);
    return end(c,m==='bis'?`The error is at most ${nf(e)}. We stop at c${n}.`:`The last step is ${nf(e)}. We stop at c${n}.`)}
   if(left){b=c;fb=fc}else{a=c;fa=fc}c0=c}
  return bad(`After ${MAX} steps, the step is still too large. This method is very slow for this function.`)}
 let x=x0,p=m==='sec'?x1:null;
 if(m==='sec'){let u=x0,v=x1,fu=f(u),fv=f(v);if(u===v)return bad('The two starting points must be different.');if(!ok(fu)||!ok(fv))return bad(`f(${nf(ok(fu)?v:u)}) is not defined. Choose another start.`);R.push({n:0,x:u,fx:fu,err:null},{n:1,x:v,fx:fv,err:Math.abs(v-u)});if(fv===0)return end(v,'f(x1) = 0: x1 is a root.');
  for(let n=2;n<MAX;n++){if(fu===fv)return bad(`f has the same value at the last two points. The line is horizontal: we cannot find x${n}.`);const w=v-fv*(v-u)/(fv-fu),fw=f(w);R.push({n,x:w,fx:fw,err:Math.abs(w-v)});if(!ok(fw))return bad(`x${n} = ${nf(w)}, but f is not defined there. The line went outside. Start closer to the root.`);if(Math.abs(w)>1e12)return bad('The values become too large. Start closer to the root.');
   if(fw===0||Math.abs(w-v)<=tol)return end(w,`The last step is ${nf(Math.abs(w-v))}. We stop at x${n}.`);u=v;fu=fv;v=w;fv=fw}return bad(`After ${MAX} steps we do not have the root.`)}
 for(let n=0;n<MAX;n++){const fx=m==='fix'?g(x):f(x),d=m==='fix'?null:f.d(x),e=n?Math.abs(x-R[n-1].x):null;R.push({n,x,fx,d,err:e});
  if(!ok(fx))return bad(`${m==='fix'?'g':'f'}(${nf(x)}) is not defined, so we cannot continue.`);if(Math.abs(x)>1e12)return bad('The values run away. '+(m==='fix'?'This g is not good here: look at its slope near the root.':'Choose a better start.'));
  if(e!==null&&e<=tol)return end(x,`The last step is ${nf(e)}. We stop at x${n}.`);if(m==='newton'&&fx===0)return end(x,`f(x${n}) = 0: we have the root.`);
  if(m==='newton'){if(!ok(d)||Math.abs(d)<1e-13)return bad(`f′(${nf(x)}) = ${nf(d)}. The tangent is horizontal: there is no next point.`);const y=x-fx/d;if(n>4&&Math.abs(y-R[n-1].x)<1e-9)return bad(`The values repeat: ${nf(x)}, ${nf(y)}, ${nf(x)}… This is a cycle. Choose another start.`);x=y}
  else{if(n>4&&Math.abs(fx-R[n-1].x)<1e-9&&Math.abs(fx-x)>tol)return bad('The values repeat for ever, and they do not go to a root.');x=fx}}
 return bad(`After ${MAX} steps, the last step is still larger than the error you accept.`)}
/* ---------- numbers: exact conversion ---------- */
const DG='0123456789ABCDEF';
function read(s,b){s=String(s).trim().toUpperCase().replace(',','.').replace(/[−–]/g,'-');const neg=s[0]==='-';if(neg)s=s.slice(1);const B=BigInt(b);
 const whole=t=>{if(!t)return null;let v=0n;for(const c of t){const d=DG.indexOf(c);if(d<0||d>=b)throw`“${c}” is not a digit in base ${b}. The digits are 0 to ${DG[b-1]}.`;v=v*B+BigInt(d)}return v};
 if(!s)throw'Write a number first.';if(s.length>24)throw'This number is too long for the lab.';let n,d=1n;if(s.includes('/')){const[p,q,z]=s.split('/');n=whole(p);d=whole(q);if(n===null||d===null||z!==undefined)throw'Write a fraction like 1/10.';if(d===0n)throw'We cannot divide by 0.'}else{const[p,q='',z]=s.split('.');if(z!==undefined)throw'There are two points in this number.';if(!p&&!q)throw'Write a number first.';n=whole((p||'0')+q);d=B**BigInt(q.length)}return{neg,n,d}}
function convert(s,from,to){const{neg,n,d}=read(s,from),B=BigInt(to);let w=n/d,r=n%d;const I=[],F=[],seen=new Map;let k=w;const gd=v=>DG[Number(v)];
 do{I.push({v:k,q:k/B,r:gd(k%B)});k/=B}while(k>0n);let at=-1;const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a};const fr=(a,b)=>{const z=g(a,b)||1n;return b/z===1n?`${a/z}`:`${a/z}/${b/z}`};
 while(r>0n&&F.length<48){const key=r;if(seen.has(key)){at=seen.get(key);break}seen.set(key,F.length);const m=r*B;F.push({v:fr(r,d),m:fr(m,d),dg:gd(m/d)});r=m%d}
 const cut=r>0n&&at<0,ip=I.map(x=>x.r).reverse().join(''),fd=F.map(x=>x.dg).join('');return{neg,I,F,at,cut,ip,pre:at>=0?fd.slice(0,at):fd,block:at>=0?fd.slice(at):'',exact:fr(n,d)}}
return{parse,solve,nf,convert,read}})();
if(typeof module!=='undefined')module.exports=Calc;
