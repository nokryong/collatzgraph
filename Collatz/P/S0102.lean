import Collatz.S.S0102
import Collatz.P.S0018
import Mathlib.Combinatorics.Pigeonhole

/-! Partial S0102 results for the CL7 orbit of 71.
Finite density through 6965160. Two-sided stalls at slope 5/16 have
exponentially small uniform mass. Failure forces simultaneous aligned
returns on over 1.81% of centres at arbitrarily large prefix lengths.
They force clusters of uniform mass at most 2^(-(2k-1)2^k).
Two binary frequency bounds at 5/8 suffice for the target. The squared
odd surplus divided by k has liminf at least 4 and limsup at least 9/2.
Dyadic tails, maximal crossing bounds and phase averages. -/

namespace Collatz.P.S0102Aux

open Collatz Function Finset
open _root_ renaming Nat → N
open Collatz.S (S0102)
open Nat (log ModEq)
open _root_.Nat renaming pow_log_le_self → plg,mod_lt → modL,lt_two_pow_self → lt2,
 xor_lt_two_pow → xlt,pow_le_pow_left → powL,mod_eq_of_lt → mEL,
 mod_two_eq_zero_or_one → m2e,shiftRight_add → shrA,le_log_iff_pow_le → lgL,
 mod_mod → modM
open Function renaming iterate_succ_apply' → itS',
 iterate_succ_apply → itS,
 iterate_add_apply → itA
open _root_.Nat renaming shiftRight_eq_div_pow → shrD,
 xor_mod_two_pow → xorM,
 lt_pow_succ_log_self → lgP,
 dvd_iff_mod_eq_zero → dvdM,
 pow_dvd_pow → powD,
 mul_le_mul_left → mulL,
 mul_le_mul_right → mulR,
 two_pow_pos → pos2,le_of_mul_le_mul_left → canM,
 mod_eq_zero_of_dvd → dv0,eq_of_testBit_eq → bExt,
 exists_eq_succ_of_ne_zero → nec,mod_mod_of_dvd → mDv,
 div_div_eq_div_mul → divs,zero_le → n0L
open Collatz.D.CarryLessFamily Collatz.P.S0018Aux
open Collatz.P.S0018Aux renaming step3Steps → len3,xor_comm → xc7,xor_self → xs7,
 xor_right_comm → xr7,xor_zero → xz7,
 xor_assoc → xa7,zero_xor → zx7,two_mul_xor → tx7,mod_two_xor → mx7

open _root_ renaming pow_succ' → ps',pow_succ → ps,pow_add → pa,
 pow_mul → pm,mul_assoc → mAs,add_assoc → aAs,
 add_comm → aCo,mul_comm → mCo,mul_one → m1
open _root_ renaming ite_eq_left → ifL,ite_eq_right → ifR,congrArg → cgA,
 add_zero → az0,zero_add → za0,le_rfl → lre
open Finset renaming mem_filter → mf,mem_range → mr,card_range → cr,
 card_le_card → clc,sum_le_sum → sls,range → rg,
 sum_add_distrib → sad,mem_Icc → mIc,mem_image → mIm,
 mem_product → mPr,card_union_le → cul,card_insert_of_notMem → cin
open _root_.Nat renaming sub_add_cancel → sac,lt_succ_self → lss,le_add_right → lar,
 add_sub_of_le → asl,div_lt_iff_lt_mul → dlm,add_sub_cancel → asc,
 sub_le → subL,le_of_dvd → ldv,div_eq_of_lt → del,
 one_lt_two_pow → otp,testBit_shiftRight → bsr

-- Keep repeated proof terms short under the submission size limit.
local macro "byO":term => `((by omega))
local macro "byD":term => `((by decide))
local macro "byP":term => `((by positivity))
local macro "byK":term => `((by decide +kernel))
local macro "om":tactic => `(tactic|omega)

local macro "so" "[" a:Lean.Parser.Tactic.simpArg,* "]" l:(Lean.Parser.Tactic.location)?:tactic =>
 `(tactic|simp only [$(⟨a.elemsAndSeps⟩),*] $[$l:location]?)
local macro "go" t:term:tactic => `(tactic|exact $t)
open Lean.Parser.Term in
local macro "pL" n:ident bs:bracketedBinder* ":" t:term ":=" p:term:command =>
 `(private lemma $n $bs* : $t := $p)

local macro "Hv" d:Lean.Parser.Term.letDecl:tactic => `(tactic|have $d:letDecl)
local macro "ob" p:Lean.Parser.Tactic.rcasesPatMed ":=" t:term:tactic => `(tactic|obtain $p:rcasesPatMed:=$t)
local macro "ch" t:term l:(Lean.Parser.Tactic.location)?:tactic => `(tactic|change $t $[$l:location]?)
local macro "ap" t:term:tactic => `(tactic|apply $t)
local macro "rf" t:term:tactic => `(tactic|refine $t)
local macro "ct" :tactic => `(tactic|constructor)
local macro "un" ns:(colGt ident)+ l:(Lean.Parser.Tactic.location)?:tactic => `(tactic|unfold $ns* $[$l:location]?)
local macro "bc" h:ident ":" t:term:tactic => `(tactic|by_cases $h:ident : $t)
local macro "iN" ns:(colGt term:max)+:tactic => `(tactic|intro $ns*)
local macro "ds" l:(Lean.Parser.Tactic.location)?:tactic => `(tactic|dsimp only $[$l:location]?)
local macro "ds" "[" a:Lean.Parser.Tactic.simpArg,* "]" l:(Lean.Parser.Tactic.location)?:tactic =>
 `(tactic|dsimp only [$(⟨a.elemsAndSeps⟩),*] $[$l:location]?)
local macro "nl" "[" ts:term,* "]":tactic => `(tactic|nlinarith only [$ts,*])
local macro "dsr" "[" a:Lean.Parser.Tactic.simpArg,* "]" l:(Lean.Parser.Tactic.location)?:tactic =>
 `(tactic|dsimp [$(⟨a.elemsAndSeps⟩),*] $[$l:location]?)
local macro "cx" h:ident:tactic => `(tactic|by_contra! $h:ident)

local notation "OC7"=>oddCount CL7
local notation "O"=>OC7 71

local notation "P7"=>clMul 7

pL p2L {m n:N}(h:m≤n):2^m≤2^n:=
 N.pow_le_pow_right byD h

pL dyad {E n:N}(h:2^E≤n):
  ∃e≥E,2^e≤n∧n<2^(e+1):=by
 Hv hn:=((pos2 _).trans_le h).ne'
 go ⟨_,(lgL byD hn).mpr h,plg _ hn,lgP byD n⟩

def pack (x:Bool×N):N:=(if x.1 then 1 else 0)^^^(2*x.2)

pL pkEq (b:Bool)(a:N):
  pack (b,a)=(if b then 1 else 0)+2*a:=by
 cases b
 · simp[pack]
 · go one_xor_two_mul a

pL pack_inj:Injective pack:=by
 rintro ⟨b,a⟩ ⟨c,d⟩ h
 rw[pkEq,pkEq] at h
 cases b<;>cases c<;>so[Bool.false_eq_true,↓reduceIte,za0] at h <;>
  first | go Prod.ext rfl byO | om

def jump (q u:N):N:=u^^^(u>>>q)^^^(u>>>(q+q))

def linear (u:N):N:=jump 1 u

local notation "Λ"=>linear

def wordStep (u:N):N:=
 if u%4=2 then (2*Λ u)^^^2 else Λ u

pL linD (u:N):
  Λ u=u^^^(u/2)^^^(u/4):=by
 simp[linear,jump,shrD]

pL xShr (a b s:N):
  (a^^^b)>>>s=(a>>>s)^^^(b>>>s):=by
 ap bExt
 iN j
 so[N.testBit_xor,bsr]

pL linX (a b:N):
  Λ (a^^^b)=Λ a^^^Λ b:=by
 so[linear,jump,xShr]
 ac_rfl

pL lin8 (a:N):
  Λ (8*a)=2*P7 a:=by
 rw[linear,jump,clMul_seven,tx7,tx7]
 so[shrD,N.reducePow,N.reduceAdd]
 rw[(byO:8*a/2=2*(2*a)),(byO:8*a/4=2*a)]
 rw[show 8*a=2*(4*a) by ring]
 ap bExt
 iN j
 so[N.testBit_xor]
 cases (2*(4*a)).testBit j<;>cases (2*(2*a)).testBit j <;>
  cases (2*a).testBit j<;>decide

pL pack_add (b:Bool)(r a:N)(hr:r<4):
  pack (b,r+4*a)=pack (b,r)^^^(8*a):=by
 rw[←xor_eq_add_of_lt_four hr a]
 so[pack,tx7,xa7]
 rw[show 2*(4*a)=8*a by ring]

pL lin_pack (b:Bool)(r a:N)(hr:r<4):
  Λ (pack (b,r+4*a))=Λ (pack (b,r))^^^(2*P7 a):=by
 rw[pack_add b r a hr,linX,lin8]

pL packP (b:Bool)(r a:N):
  pack (b,P7 a^^^r)=pack (b,r)^^^(2*P7 a):=by
 so[pack,tx7]
 rw[xc7 (2*P7 a) (2*r),←xa7]

pL xor2Lo (b a r:N):
  (2*(b^^^(2*a)))^^^r=(2*b^^^r)^^^(4*a):=by
 rw[tx7,xr7,show 2*(2*a)=4*a by ring]

pL packM4 (b:Bool)(r a:N):
  pack (b,r+4*a)%4=pack (b,r)%4:=by
 rw[pkEq,pkEq]
 om

/-- Packed dynamics with one exceptional residue. -/
theorem pack_step (x:Bool×N):pack (step2 x)=wordStep (pack x):=by
 rcases x with ⟨b,a⟩
 obtain ⟨r,u,hr,rfl⟩:∃r u:N,r<4∧a=r+4*u:=
  ⟨a%4,a/4,modL _ byD,byO⟩
 Hv h2:(r+4*u)%2=r%2:=byO
 Hv h4:(r+4*u)%4=r:=byO
 Hv hd:(r+4*u)/4=u:=byO
 Hv hd':(r+4*u)/2=r/2+2*u:=byO
 Hv hu0:4*u%2=0:=byO
 Hv hu4:4*u%4=0:=byO
 Hv hud:4*u/4=u:=byO
 un wordStep
 rw[packM4,lin_pack _ _ _ hr]
 interval_cases r<;>cases b <;>
  so[step2,h2,h4,hd,hd',hu0,hu4,hud,N.reduceMod,N.reduceDiv,N.reduceEqDiff,
   ↓reduceIte,za0]
 · conv_lhs=>rw[←xz7 (P7 u),packP]
   rfl
 · conv_lhs=>rw[←xz7 (P7 u),packP]
   rfl
 · rw[packP,clMul_two_mul_right]
   ch 4^^^(2*(2*P7 u)) =
    (2*(3^^^(2*P7 u)))^^^2
   rw[xor2Lo,show 2*(2*P7 u)=4*P7 u by ring]
   rfl
 · rw[packP]
   rfl
 · rw[packP]
   rfl
 · rw[packP]
   rfl
 · rw[←one_xor_two_mul,clMul_xor_right,clMul_one_right,
     xr7,xc7 (7^^^2),packP,clMul_two_mul_right]
   ch 10^^^(2*(2*P7 u)) =
    (2*(4^^^(2*P7 u)))^^^2
   rw[xor2Lo,show 2*(2*P7 u)=4*P7 u by ring]
   rfl
 · rw[packP]
   rfl

pL jump2 (q u:N):
  jump q (jump q u)=jump (q+q) u:=by
 ap bExt
 iN j
 so[jump,N.testBit_xor,bsr]
 so[add_left_comm,aCo]
 Hv cancel (a b c d e:Bool):
   ((a ^^ b ^^ c) ^^ (b ^^ c ^^ d) ^^ (c ^^ d ^^ e))=(a ^^ c ^^ e):=by
  cases a<;>cases b<;>cases c<;>cases d<;>cases e<;>decide
 go cancel (u.testBit j) (u.testBit (q+j)) (u.testBit (q+(q+j)))
  (u.testBit (q+(q+(q+j)))) (u.testBit (q+(q+(q+(q+j)))))

theorem linear_pow (e u:N):Λ^[2^e] u=jump (2^e) u:=by
 induction e generalizing u with
 |zero=>rfl
 |succ e ih=>
   rw[show 2^(e+1)=2^e+2^e by rw[ps];om,
    itA,ih,ih,jump2]

theorem linear_period {e u:N}(h:u<2^(2^e)):Λ^[2^e] u=u:=by
 rw[linear_pow,jump,shrD,shrD,
  del h,del (h.trans_le
   (p2L (lar _ _))),xz7,xz7]

theorem linear_period_iff (e u:N):
  Λ^[2^e] u=u↔u<2^(2^e):=by
 ct
 · iN h
   let q:=(2:N)^e
   rw[linear_pow,jump,shrD,shrD,
    xa7] at h
   conv_rhs at h=>rw[←xz7 u]
   ch u^^^(u/2^q^^^u/2^(q+q))=u^^^0 at h
   Hv hdiv:=xor_eq_zero_iff.mp (xor_cancel_left h)
   cx hu
   ch 2^q≤u at hu
   Hv hpos:0<u/2^q:=N.div_pos hu byP
   Hv hql:1<(2:N)^q:=otp (by dsr[q];positivity)
   Hv hlt:u/2^(q+q)<u/2^q:=by
    rw[pa,←divs]
    go N.div_lt_self hpos hql
   om
 · go linear_period

def wordAt (i:N):N:=pack (step2^[i] (false,1))

local notation "W"=>wordAt

pL wSuc (i:N):W (i+1)=wordStep (W i):=by
 rw[wordAt,itS',pack_step]
 rfl

pL W_inj:Injective W:=
 pack_inj.comp step2_iter_injective

/-! Insert a bit before the linear update. -/

theorem fast_as_linear {u:N}(h:u%4=2):
  wordStep u=Λ (2*(u+1)):=by
 let v:=u+1
 Hv hu:u=2*(u/2):=byO
 Hv huv:v=1^^^u:=by
  calc
   v=1+2*(u/2):=by dsr[v];om
   _=1^^^(2*(u/2)):=(one_xor_two_mul _).symm
   _=1^^^u:=by rw[←hu]
 Hv hv₁:v=1^^^(2*(v/2)):=by
  rw[one_xor_two_mul]
  dsr[v]
  om
 Hv hv₂:v/2=1^^^(2*(v/4)):=by
  rw[one_xor_two_mul]
  dsr[v]
  om
 Hv hp:v^^^(v/2)=2*(v/2)^^^2*(v/4):=by
  calc
   _=(1^^^2*(v/2))^^^(1^^^2*(v/4)):=
    congrArg₂ N.xor hv₁ hv₂
   _=_:=by rw[xor_four,xs7,zx7]
 Hv hh:Λ (2*v)=2*Λ v:=by
  rw[linD,(byO:2*v/2=v),(byO:2*v/4=v/2),
   xa7,hp,linD v,tx7,tx7,
   xa7]
 rw[wordStep,ifL h]
 ch _=Λ (2*v)
 rw[hh,huv,linX,tx7,xc7 (2*Λ 1)]
 rfl

pL follow (i k u:N)(h₀:W i=u)
  (h:∀j<k,(Λ^[j] u)%4≠2):
  W (i+k)=Λ^[k] u:=by
 induction k with
 |zero=>go h₀
 |succ k ih=>
   Hv heq:=ih (fun j hj=>h j (hj.trans (lss k)))
   rw[N.add_succ,wSuc,heq,wordStep,
    ifR (h k (lss k)),itS']

theorem wordAt_fast_return {i r:N}(hi:W i%4=2)(hr:0<r)
  (h:∀j:N,0<j→j<r →
   (Λ^[j] (2*(W i+1)))%4≠2):
  W (i+r)=Λ^[r] (2*(W i+1)):=by
 ob ⟨t,rfl⟩:=nec hr.ne'
 let u:=2*(W i+1)
 Hv hs:W (i+1)=Λ u:=by rw[wSuc];go fast_as_linear hi
 Hv h':∀j<t,(Λ^[j] (Λ u))%4≠2:=by
  iN j hj
  rw[←itS]
  go h (j+1) byO byO
 rw[(byO:i+(t+1)=(i+1)+t)]
 go (follow (i+1) t (Λ u) hs h').trans
  (itS Λ t u).symm

private def trailWord:N→N
 | 0=>0
 | n+1=>6+8*trailWord n

pL xor8 (a b:N):8*(a^^^b)=8*a^^^8*b:=by
 rw[show 8*(a^^^b)=2*(4*(a^^^b)) by ring,four_mul_xor,tx7]
 congr 1<;>ring

pL xorLo8 (r a:N)(hr:r<4):
  (2*r)^^^(8*a)=2*r+8*a:=by
 rw[show 8*a=2*(4*a) by ring,←tx7,xor_eq_add_of_lt_four hr]
 ring

pL lin8_two (a:N)(ha:a%4=2):
  Λ (8*a)=4^^^(8*Λ a):=by
 Hv h₁:8*a/2=8*(a/2):=byO
 Hv h₂:8*a/4=4+8*(a/4):=byO
 rw[linD,linD a,h₁,h₂,←xorLo8 2 (a/4) byD,
  xor8,xor8]
 rw[xc7 4 (8*(a/4)),←xa7,
  xc7 4]

pL lin_trail (n:N):
  Λ (trailWord (n+1))=4*8^n:=by
 induction n with
 |zero=>decide
 |succ n ih=>
   rw[trailWord,←xorLo8 3 (trailWord (n+1)) byD,linX,
    show Λ 6=4 by decide,
    lin8_two _ (by rw[trailWord];om),
    ←xa7,xs7,zx7,ih,ps]
   ring

pL lin4 (a:N):Λ (4*a)=P7 a:=by
 rw[linD,clMul_seven,(byO:4*a/2=2*a),(byO:4*a/4=a),
  xr7 (4*a),xc7 (4*a)]
 go xr7 _ _ _

pL pSh (t a:N):P7 (2^t*a)=2^t*P7 a:=by
 induction t with
 |zero=>simp
 |succ t ih=>rw[ps',mAs,clMul_two_mul_right,ih,mAs]

pL linFac (t r a:N):
  Λ^[t] (2^(2*t+r)*a)=2^r*(P7)^[t] a:=by
 induction t generalizing a with
 |zero=>simp
 |succ t ih=>
   rw[itS,itS,
    (byO:2*(t+1)+r=(2*t+r)+2),pa]
   rw[show 2^(2*t+r)*2^2*a=4*(2^(2*t+r)*a) by ring,
    lin4,pSh,ih]

pL itMulOdd (t:N):((P7)^[t] 1)%2=1:=by
 induction t with
 |zero=>decide
 |succ t ih=>
   let a:=(P7)^[t] 1
   rw[itS',clMul_seven,mx7,mx7]
   ch (if (if a%2=(2*a)%2 then 0 else 1)=(4*a)%2 then 0 else 1)=1
   Hv ha:a%2=1:=ih
   simp[ha,(byO:(2*a)%2=0),(byO:(4*a)%2=0)]

/-- Other seeds allow arbitrarily long first returns. -/
theorem long_first_return_family (n:N):
  ∃u:N,u%4=2 ∧
   (∀j,0<j→j<3*n+3→(Λ^[j] (2*(u+1)))%4≠2) ∧
   (Λ^[3*n+3] (2*(u+1)))%4=2:=by
 let u:=2+4*trailWord (2*n+1)
 Hv hu:u%4=2:=by dsr[u];om
 Hv ht:2*(u+1)=trailWord (2*n+2):=by
  dsr[u]
  conv_rhs=>rw[(byO:2*n+2=(2*n+1)+1),trailWord]
  ring
 Hv hw:Λ (2*(u+1))=2^(6*n+5):=by
  rw[ht,lin_trail,show (4:N)=2^2 by decide,show (8:N)=2^3 by decide,
   ←pm,←pa]
  congr 1;om
 rf ⟨u,hu,?_,?_⟩
 · iN j hj hl
   ob ⟨t,rfl⟩:=nec hj.ne'
   Hv hl':2*t+3≤6*n+5:=byO
   let r:=(6*n+5)-2*t
   Hv he:6*n+5=2*t+r:=by dsr[r];om
   Hv hr:2≤r:=by dsr[r];om
   rw[itS,hw,he,←m1 (2^(2*t+r)),linFac]
   rw[(byO:r=(r-2)+2),pa,
    show (2:N)^2=4 by decide,mCo (2^(r-2)) 4,mAs]
   om
 · rw[(byO:3*n+3=(3*n+2)+1),itS,hw,
     (byO:6*n+5=2*(3*n+2)+1),←m1 (2^(2*(3*n+2)+1)),linFac]
   Hv hb:=itMulOdd (3*n+2)
   ch (2*((P7)^[3*n+2] 1))%4=2
   om

pL lin_seg (i k:N)
  (h:∀j<k,W (i+j)%4≠2):
  W (i+k)=Λ^[k] (W i):=by
 induction k with
 |zero=>rfl
 |succ k ih=>
   rw[N.add_succ,wSuc,wordStep,
    ifR (h k (lss k)),itS']
   go cgA Λ (ih (fun j hj=>h j (hj.trans (lss k))))

theorem fast_within_period {i e:N}(h:W i<2^(2^e)):
  ∃j<2^e,W (i+j)%4=2:=by
 cx hslow
 Hv hp:=lin_seg i (2^e) hslow
 rw[linear_period h] at hp
 Hv hi:=W_inj hp
 Hv he:0<(2:N)^e:=byP
 om

def fastCount:N→N
 | 0=>0
 | i+1=>fastCount i+if W i%4=2 then 1 else 0

local notation "F"=>fastCount

theorem fastCount_mono:Monotone fastCount:=by
 ap monotone_nat_of_le_succ
 iN i
 rw[fastCount]
 go lar _ _

open Collatz.P.S0102Aux renaming fastCount_mono → F_mono

pL linSh (u s:N):
  Λ u>>>s=Λ (u>>>s):=by
 ap bExt
 iN j
 so[linear,jump,bsr,N.testBit_xor,
  aAs,aCo]

pL sh2Suc (a s:N):
  (2*a)>>>(s+1)=a>>>s:=by
 ap bExt
 iN j
 so[bsr]
 rw[(byO:(s+1)+j=(s+j)+1),testBit_two_mul_succ]

def topFour (i:N):N:=W i>>>(F i-2)

pL top_step {i:N}(hi:3≤F i):
  topFour (i+1)=Λ (topFour i):=by
 un topFour
 rw[wSuc,wordStep,fastCount]
 split<;>rename_i h
 · Hv hs:F i+1-2=(F i-2)+1:=byO
   Hv hz:(2:N)>>>((F i-2)+1)=0:=by
    rw[shrD]
    go del (lt_of_lt_of_le (byD:(2:N)<2^2)
     (p2L byO))
   rw[hs,xShr,sh2Suc,hz,xz7,linSh]
 · rw[az0,linSh]

/-- The top four bits of 71 follow a four-cycle. -/
theorem topFour_class {i:N}(hi:6≤ i):
  topFour i=12∨topFour i=9∨topFour i=15∨topFour i=11:=by
 ob ⟨j,rfl⟩:=N.exists_eq_add_of_le hi
 induction j with
 |zero=>decide +kernel
 |succ j ih=>
   Hv hc:3≤F (6+j):=(byK:3≤F 6).trans
    (F_mono byO)
   rw[N.add_succ,top_step hc]
   rcases ih byO with h | h | h | h<;>(rw[h];decide)

pL trailTop (n:N):
  (2+4*trailWord (n+1))>>>(3*n+1)=13:=by
 induction n with
 |zero=>decide
 |succ n ih=>
   let v:=2+4*trailWord (n+1)
   let k:=3*n
   Hv h₁:(2+4*trailWord (n+1+1))/8=v+1:=by
    rw[trailWord]
    dsr[v]
    om
   Hv h₂:(v+1)/2=v/2:=by dsr[v];om
   rw[shrD] at ih ⊢
   ch v/2^(k+1)=13 at ih
   rw[show 3*(n+1)+1=3+(k+1) by dsr[k];om,pa,
    ←divs,show (2:N)^3=8 by decide,h₁,
    ps',←divs,h₂,
    divs,←ps']
   go ih

pL topUniq {u a b:N}
  (ha:8≤u>>>a∧u>>>a<16)
  (hb:8≤u>>>b∧u>>>b<16):a=b:=by
 wlog h:a≤b generalizing a b
 · go (this hb ha byO).symm
 cx hn
 rw[shrD] at ha hb
 Hv hlo:8*2^b≤u:=(N.le_div_iff_mul_le byP).mp hb.1
 Hv hhi:u<16*2^a:=(dlm byP).mp ha.2
 Hv hp:2*2^a≤(2:N)^b:=by
  rw[mCo,←ps]
  go p2L byO
 om

/-- After six steps 71 avoids the trail family. -/
theorem excludes_trail_inputs {i:N}(hi:6≤ i)(n:N):
  W i≠2+4*trailWord (n+1):=by
 iN h
 Hv ht:=trailTop n
 rw[←h] at ht
 Hv hc:=topFour_class hi
 Hv h₀:8≤W i>>>(F i-2)∧W i>>>(F i-2)<16:=by
  ch 8≤topFour i∧topFour i<16
  om
 Hv h₁:8≤W i>>>(3*n+1)∧W i>>>(3*n+1)<16:=by
  rw[ht]
  decide
 Hv he:=topUniq h₀ h₁
 Hv he':topFour i=13:=by rw[topFour,he,ht]
 om

pL lin_lt {u e:N}(h:u<2^e):Λ u<2^e:=by
 Hv hr (k:N):u>>>k<2^e:=by
  rw[shrD]
  go (N.div_le_self _ _).trans_lt h
 go xlt (xlt h (hr 1)) (hr (1+1))

theorem word_width (i:N):W i<2^(F i+2):=by
 induction i with
 |zero=>decide
 |succ i ih=>
   rw[wSuc,wordStep,fastCount]
   Hv hl:=lin_lt ih
   split<;>rename_i h
   · Hv hshift:2*Λ (W i)<2^(F i+1+2):=by
       rw[(byO:F i+1+2=F i+2+1),ps]
       om
     go xlt hshift
      (lt_of_lt_of_le (byD:(2:N)<2^2)
       (p2L byO))
   · simpa [h] using hl

theorem next_fast (i:N):∃j<2*(F i+1),W (i+j)%4=2:=by
 let e:=log 2 (F i+1)+1
 Hv hlow:F i+1<2^e:=
  lgP byD _
 Hv hhigh:2^e≤2*(F i+1):=by
  dsr[e]
  rw[ps]
  Hv h:=plg 2 (byO:F i+1≠0)
  om
 ob ⟨j,hj,hfast⟩:=fast_within_period
  ((word_width i).trans_le (p2L (by om :
   F i+2≤2^e)))
 go ⟨j,hj.trans_le hhigh,hfast⟩

/-! The phase counts below use the public Lean derivation at
https://github.com/collatzgraph/collatzgraph/issues/202#issuecomment-7511301536. -/

pL cntSuc (f:N→N)(n:N)(k:N):
  oddCount f n (k+1)=n%2+oddCount f (f n) k:=by
 induction k with
 |zero=>simp[oddCount]
 |succ k ih=>
   so[oddCount,itS] at ih ⊢
   om

private def symCount:N→N×N→N
 | 0,_=>0
 | k+1,p=>p.1%2+symCount k (symStep p)

pL affCnt (k:N)(p:N×N)(u:N)
  (hv:symValid k p=true):
  OC7 (p.1^^^clMul p.2 u) k=symCount k p:=by
 induction k generalizing p with
 |zero=>rfl
 |succ k ih=>
   rcases p with ⟨a,b⟩
   so[symValid,Bool.and_eq_true,beq_iff_eq] at hv
   Hv hpar:(a^^^clMul b u)%2=a%2:=by
    rw[mx7,clMul_even_mod_two b u hv.1]
    rcases m2e a with h | h<;>simp[h]
   rw[cntSuc]
   rw[hpar,CL7_affine a b u hv.1,ih _ hv.2]
   rfl

pL clsCnt (c m r k b:N)(hr:r<4)
  (hv:symValid k (c^^^clMul m (expand4 r),256*m)=true):
  OC7 (c^^^clMul m (expand4 (r+4*b))) k =
   symCount k (c^^^clMul m (expand4 r),256*m):=by
 rw[←xor_eq_add_of_lt_four hr,expand4_xor,expand4_four_mul,clMul_xor_right,
   clMul_256_mul_right,←xa7]
 go affCnt k _ _ hv

def stateOffset:State→N
 | .s0=>0
 | _=>1

/-- Four odds per block plus a telescoping correction. -/
theorem block_count (x:State×N):
  OC7 (lift x) (len3 x)+stateOffset x.1 =
   4+stateOffset (step3 x).1:=by
 rcases x with ⟨s,a⟩
 rw[(byO:a=a%4+4*(a/4))]
 generalize a/4=b
 generalize hr:a%4=r
 Hv hr':r<4:=byO
 Hv h2:(r+4*b)%2=r%2:=byO
 Hv h4:(r+4*b)%4=r:=byO
 interval_cases r<;>cases s <;>
  so[len3,step3,lift,h2,h4,stateOffset,
   N.reduceMod,N.reduceEqDiff,ite_true,ite_false] <;>
  rw[clsCnt _ _ _ _ b byD byK]<;>decide +kernel

def blockState (i:N):State×N:=step3^[i] (.s0,1)

open Collatz.P.S0102Aux renaming blockState → B7

def shortCount:N→N
 | 0=>0
 | i+1=>shortCount i+if len3 (B7 i)=4 then 1 else 0

def blockTime:N→N
 | 0=>3
 | i+1=>blockTime i+len3 (B7 i)

local notation "T7"=>blockTime

pL stLen (x:State×N):len3 x=4∨len3 x=8:=by
 rcases x with ⟨s,a⟩
 cases s with
 | s0=>
   bc ha:a%2=1
   · go Or.inl (by simp[len3,ha])
   · go Or.inr (by simp[len3,ha])
 | s1=>go Or.inr rfl
 | s2=>go Or.inr rfl

theorem time_identity (i:N):T7 i+4*shortCount i=3+8*i:=by
 induction i with
 |zero=>rfl
 |succ i ih=>
   so[blockTime,shortCount]
   rcases stLen (B7 i) with h | h<;>(simp[h];om)

theorem reaches_block (i:N):CL7^[T7 i] 71=lift (B7 i):=by
 induction i with
 |zero=>
   ch CL7^[3] 71=10^^^clMul 175 (expand4 1)
   rw[clMul_expand4_1]
   decide
 |succ i ih=>
   rw[blockTime,aCo,itA,ih,lift_step3]
   ch lift (step3 (step3^[i] (.s0,1)))=lift (step3^[i+1] (.s0,1))
   rw[itS']

pL cntAdd (n t k:N):
  OC7 n (t+k)=OC7 n t+OC7 (CL7^[t] n) k:=by
 induction k with
 |zero=>simp[oddCount]
 |succ k ih=>
   rw[N.add_succ,oddCount,ih,oddCount,aCo t k,itA]
   om

theorem odd_identity (i:N):
  O (T7 i)=2+4*i+stateOffset (B7 i).1:=by
 induction i with
 |zero=>decide
 |succ i ih=>
   rw[blockTime,cntAdd,reaches_block,ih]
   Hv h:=block_count (B7 i)
   Hv hs:B7 (i+1)=step3 (B7 i):=itS' ..
   rw[hs]
   om

pL fProj (x:State×N):
  pack (proj x)%4=2↔len3 x=4:=by
 rcases x with ⟨s,a⟩
 cases s<;>so[proj,pkEq,len3,Bool.false_eq_true,
  ↓reduceIte,za0]<;>(try split_ifs)<;>om

pL fTest (i:N):
  W i%4=2↔len3 (B7 i)=4:=by
 Hv h:=fProj (B7 i)
 rw[B7,proj_step3_iter] at h
 simpa only [wordAt,proj,B7] using h

theorem fastCount_eq_shortCount (i:N):F i=shortCount i:=by
 induction i with
 |zero=>rfl
 |succ i ih=>so[fastCount,shortCount,ih,fTest]

pL fTime (i:N):T7 i+4*F i=3+8*i:=by
 rw[fastCount_eq_shortCount,time_identity]

pL time_ge (i:N):i≤T7 i:=by
 induction i with
 |zero=>simp[blockTime]
 |succ i ih=>
   rcases stLen (B7 i) with h | h<;>rw[blockTime,h]<;>om

pL locB {k:N}(hk:3≤k):
  ∃i,T7 i≤k∧k<T7 (i+1):=by
 Hv hex:∃j,k<T7 (j+1):=⟨k,by Hv:=time_ge (k+1);om⟩
 rf ⟨N.find hex,?_,N.find_spec hex⟩
 cases h:N.find hex with
 |zero=>go hk
 |succ n=>
   go not_lt.mp (N.find_min hex ((byO:n<N.find hex)))

pL blockTime_mono:Monotone T7:=by
 ap monotone_nat_of_le_succ
 iN t
 rw[blockTime]
 go lar _ _

pL locA {n k:N}(hk:T7 n≤k):
  ∃i≥n,T7 i≤k∧k<T7 (i+1):=by
 ob ⟨i,hi,hj⟩:=locB ((blockTime_mono (n0L _)).trans hk)
 rf ⟨i,?_,hi,hj⟩
 cx h
 go (not_lt.mpr ((blockTime_mono (N.succ_le_of_lt h)).trans hk)) hj

pL F_lip (i j:N):
  F (i+j)≤F i+j:=by
 induction j with
 |zero=>simp
 |succ j ih=>
   rw[N.add_succ,fastCount]
   split<;>om

theorem interpolate_fastCount {a i b:N}(hi:a≤ i)(hj:i≤b)
  (h:2*b+21≤9*F a+2*F b):
  2*i+21≤11*F i:=by
 Hv hleft:=F_mono hi
 Hv hright:=F_lip i (b-i)
 rw[(byO:i+(b-i)=b)] at hright
 om

/-- Toggle the last bit to encode a fast step as appending one. -/
def prefixWord (i:N):N:=W i^^^1

open Collatz.P.S0102Aux renaming prefixWord → U7

pL uChk (i:N):W i%4=2↔U7 i%4=3:=by
 un U7
 rw[show 4=2^2 by decide,xorM]
 generalize hr:W i%2^2=r
 Hv hlt:r<4:=hr ▸ modL _ byD
 interval_cases r<;>decide

pL U_next (i:N):
  U7 (i+1)=if U7 i%4=3 then
   Λ (2*U7 i+1) else Λ (U7 i):=by
 bc h:W i%4=2
 · rw[ifL ((uChk i).mp h)]
   Hv he:W i=2*(W i/2):=byO
   Hv hx:U7 i=W i+1:=by
    un U7
    conv_lhs=>rw[he,xc7,one_xor_two_mul]
    om
   rw[hx,U7,wSuc,fast_as_linear h,
    show 2*(W i+1)+1=1^^^(2*(W i+1)) by rw[one_xor_two_mul];om,
    linX,xc7 (Λ 1)]
   rfl
 · rw[ifR (fun hp=>h ((uChk i).mpr hp)),U7,
     wSuc,wordStep,ifR h,U7,linX]
   rfl

pL U_step (i:N):
  U7 (i+1)>>>(F (i+1)-F i)=Λ (U7 i):=by
 rw[U_next,fastCount]
 so[uChk]
 split
 · rw[linSh];simp[shrD];congr 1;om
 · simp

/-- Old bits evolve linearly. -/
theorem prefix_transport (i j:N):
  U7 (i+j)>>>(F (i+j)-F i)=Λ^[j] (U7 i):=by
 induction j with
 |zero=>simp
 |succ j ih=>
   Hv h₁:=F_mono ((byO:i≤ i+j))
   Hv h₂:=F_mono ((byO:i+j≤ i+j+1))
   rw[N.add_succ,show F (i+j+1)-F i =
    (F (i+j+1)-F (i+j))+(F (i+j)-F i) by om]
   rw[shrA,U_step,linSh,ih,
    itS']

pL dyad_lt (e:N)(he:2≤e)(i:N)(hi:i≤2^e):
  U7 i<2^(2^e):=by
 let n:=(2:N)^e
 Hv hn:4≤n:=p2L he
 Hv hf:=F_lip 4 (n-4)
 rw[(byO:4+(n-4)=n),show F 4=1 by decide +kernel] at hf
 Hv hm:F i≤F n:=F_mono hi
 Hv hw:W i<2^n:=(word_width i).trans_le
  (p2L byO)
 go xlt hw (otp byO)

/-- Nested prefixes from time four onward. -/
theorem dyadic_word_prefix (e:N)(he:2≤e):
  U7 (2^(e+1))>>>(F (2^(e+1))-F (2^e))=U7 (2^e):=by
 let n:=(2:N)^e
 rw[show (2:N)^(e+1)=n+n by dsr[n];rw[ps];om,prefix_transport]
 go linear_period (dyad_lt e he n lre)

pL itShr (i v d:N):
  (Λ^[i] v)>>>d=Λ^[i] (v>>>d):=by
 induction i with
 |zero=>rfl
 |succ i ih=>rw[itS',linSh,ih,
     itS']

/-- A dyadic endpoint encodes all earlier words. -/
theorem read_dyadic_word {e i:N}(he:2≤e)(hi:i≤2^e):
  (Λ^[i] (U7 (2^e)))>>>(F (2^e)-F i)=U7 i:=by
 Hv hn:i+(2^e-i)=2^e:=byO
 Hv ht:=prefix_transport i (2^e-i)
 rw[hn] at ht
 rw[itShr,ht,←itA,hn]
 go linear_period (dyad_lt e he i hi)

/-- A short block corresponds to a shifted binary 11. -/
theorem fast_test_dyadic_word {i e:N}(he:2≤e)(hi:i≤2^e):
  len3 (B7 i)=4 ↔
   ((Λ^[i] (U7 (2^e)))>>>(F (2^e)-F i))%4=3:=by
 rw[read_dyadic_word he hi,←fTest,uChk]

def rankWord (e m:N):N:=
 U7 (2^e)>>>(F (2^e)-m)

theorem rankWord_stable {e m:N}(he:2≤e)(hm:m≤F (2^e)):
  rankWord (e+1) m=rankWord e m:=by
 Hv hf:F (2^e)≤F (2^(e+1)):=
  F_mono (p2L (N.le_succ e))
 un rankWord
 rw[show F (2^(e+1))-m =
  (F (2^(e+1))-F (2^e))+(F (2^e)-m) by om,
  shrA,dyadic_word_prefix e he]

/-- A schedule of marked pairs may skip earlier visits. -/
theorem rank_of_linear_schedule {e m:N}(he:2≤e)(hm:m≤F (2^e))
  (t:N→N)(ht:StrictMono t)
  (marks:∀r<m,((Λ^[t r] (rankWord e m))>>>(m-r))%4=3):
  m≤F (t m):=by
 bc hend:2^e≤t m
 · go hm.trans (F_mono hend)
 Hv reach (r:N) (hr:r≤m):r≤F (t r):=by
  induction r with
  |zero=>om
  |succ r ih=>
    Hv hlt:r<m:=hr
    Hv hnow:=ih hlt.le
    Hv hstep:t r+1≤t (r+1):=ht (lss r)
    Hv hafter:=F_mono hstep
    bc heq:F (t r)=r
    · Hv hmark:=marks r hlt
      Hv htime:t r≤2^e:=(ht.monotone hlt.le).trans byO
      rw[rankWord,←itShr,←shrA,
       (byO:F (2^e)-m+(m-r)=F (2^e)-F (t r)),
       read_dyadic_word he htime] at hmark
      Hv hfast:=(uChk (t r)).mpr hmark
      rw[fastCount,ifL hfast] at hafter
      om
    · go ((byO:r+1≤F (t r))).trans
        (F_mono (ht.monotone (N.le_succ r)))
 go reach m lre

/-! Boundary polynomial (1+x)u+x. A short step trades x for P=1+x+x². -/

private def adjacent (u:N):N:=u^^^(2*u)

def boundaryWord (u:N):N:=adjacent u^^^2

open Collatz.P.S0102Aux renaming boundaryWord → bw

pL adjX (a b:N):
  adjacent (a^^^b)=adjacent a^^^adjacent b:=by
 un adjacent
 rw[tx7,xor_four]

pL adj2 (u:N):adjacent (2*u)=2*adjacent u:=by
 so[adjacent,tx7]

pL bdXor (a b:N):
  bw (a^^^b)=bw a^^^adjacent b:=by
 rw[bw,adjX,xr7]
 rfl

pL adj_P (u:N):adjacent (P7 u)=P7 (adjacent u):=by
 so[adjacent,clMul_xor_right,clMul_two_mul_right]

pL adj4 (u:N):adjacent (4*u)=4*adjacent u:=by
 rw[(byO:4*u=2*(2*u)),adj2,adj2]
 om

pL seven4 (u:N):P7 (4*u)=4*P7 u:=by
 rw[(byO:4*u=2*(2*u)),clMul_two_mul_right,clMul_two_mul_right]
 om

pL W_split (r a:N)(hr:r<4):
  wordStep (r+4*a)=wordStep r ^^^
   (if r=2 then 2*P7 a else P7 a):=by
 Hv hm:(r+4*a)%4=r:=byO
 un wordStep
 rw[hm,mEL hr,←xor_eq_add_of_lt_four hr,linX,lin4]
 bc h:r=2
 · so[h,↓reduceIte,tx7,xr7 (2*Λ 2)]
 · simp[h]

/-- Replace x² by P on the high part, multiplying by x on a zero digit. -/
def digitStep (v:N):N:=
 if v%4=0 then 2*P7 (v/4) else P7 (v/4)^^^(v%4)

local notation "δ"=>digitStep
open Collatz.P.S0102Aux renaming digitStep → dig7

pL stSplit (b a:N):
  δ (b^^^(4*a))=δ b ^^^
   (if b%4=0 then 2*P7 a else P7 a):=by
 Hv hm:(b^^^(4*a))%4=b%4:=by
  rw[show 4=2^2 by decide,xorM,N.mul_mod_right,xz7]
 Hv hd:(b^^^(4*a))/4=b/4^^^a:=by
  Hv hs:=xShr b (4*a) 2
  simpa [shrD] using hs
 so[dig7,hm,hd,clMul_xor_right]
 split
 · go tx7 _ _
 · go xr7 _ _ _

theorem boundary_step (u:N):bw (wordStep u)=δ (bw u):=by
 obtain ⟨r,a,hr,rfl⟩:∃r a:N,r<4∧u=r+4*a:=
  ⟨u%4,u/4,modL _ byD,byO⟩
 Hv hs:bw (r+4*a)=bw r^^^(4*adjacent a):=by
  rw[←xor_eq_add_of_lt_four hr,bdXor,adj4]
 rw[W_split _ _ hr,bdXor,hs,stSplit]
 Hv hb:bw r%4=0↔r=2:=by interval_cases r<;>decide +kernel
 so[hb]
 Hv hl:bw (wordStep r)=δ (bw r):=by
  interval_cases r<;>decide +kernel
 rw[hl]
 split<;>so[adj2,adj_P]

pL bTest (u:N):4∣bw u↔u%4=2:=by
 obtain ⟨r,a,hr,rfl⟩:∃r a:N,r<4∧u=r+4*a:=
  ⟨u%4,u/4,modL _ byD,byO⟩
 Hv hm:(r+4*a)%4=r:=byO
 rw[hm,←xor_eq_add_of_lt_four hr,bdXor,adj4,dvdM,
  show 4=2^2 by decide,xorM]
 so[show 2^2=4 by decide,N.mul_mod_right,xz7]
 interval_cases r<;>decide

pL pPar (a:N):P7 a%2=a%2:=by
 rw[clMul_seven,mx7,mx7]
 rcases m2e a with h | h <;>
  simp[h,(byO:2*a%2=0),(byO:4*a%2=0)]

pL mapDv (f:N→N)(double:∀a,f (2*a)=2*f a)
  (parity:∀a,f a%2=a%2)(r a:N):2^r∣f a↔2^r∣a:=by
 induction r generalizing a with
 |zero=>simp
 |succ r ih=>
   bc h:2∣a
   · ob ⟨b,rfl⟩:=h
     rw[ps',double]
     simpa only [N.mul_dvd_mul_iff_left (byD:0<2)] using ih b
   · Hv hs:¬ 2∣f a:=by simpa [dvdM,parity] using h
     Hv hd:2∣2^(r+1):=dvd_pow_self _ byO
     go ⟨fun h'=>(hs (hd.trans h')).elim,fun h'=>(h (hd.trans h')).elim⟩

pL P_dvd (r a:N):2^r∣P7 a↔2^r∣a:=
 mapDv (P7) (clMul_two_mul_right 7) pPar r a

def boundaryAt (i:N):N:=bw (W i)

local notation "β"=>boundaryAt

pL beta_step (i:N)(h:W i%4=2):
  2*β (i+1)=P7 (β i):=by
 ob ⟨a,ha⟩:=(bTest (W i)).mpr h
 un boundaryAt
 rw[wSuc,boundary_step,ha,dig7]
 simp[seven4,(byO:2*(2*P7 a)=4*P7 a)]

pL allSh (i r:N):F (i+r)=F i+r ↔
  ∀j<r,W (i+j)%4=2:=by
 induction r with
 |zero=>simp
 |succ r ih=>
   Hv hb:=F_lip i r
   rw[N.add_succ,fastCount]
   bc h:W (i+r)%4=2
   · so[h,↓reduceIte]
     ct
     · iN hh j hj
       rcases N.lt_or_eq_of_le (N.le_of_lt_succ hj) with hl | rfl
       · go ih.mp byO j hl
       · go h
     · iN hh
       Hv:=ih.mpr (fun j hj=>hh j byO)
       om
   · so[h,↓reduceIte,az0]
     go ⟨fun hh=>byO,fun hh=>(h (hh r byO)).elim⟩

/-- Future shorts correspond to trailing zeros. -/
theorem short_run_iff (i r:N):
  F (i+(r+1))=F i+(r+1)↔2^(r+2)∣β i:=by
 rw[allSh]
 induction r generalizing i with
 |zero=>simpa [boundaryAt,N.lt_one_iff] using (bTest (W i)).symm
 |succ r ih=>
   Hv hsplit:(∀j<r+1+1,W (i+j)%4=2) ↔
     W i%4=2∧∀j<r+1,W (i+1+j)%4=2:=by
    ct
    · iN h
      go ⟨by simpa using h 0 byO,fun j hj=>by
       simpa [aAs,aCo 1 j] using h (j+1) byO⟩
    · rintro ⟨h₀,h⟩ (_ | j) hj
      · go h₀
      · simpa [aAs,aCo 1 j] using h j byO
   rw[hsplit,ih]
   Hv hsmall:4∣2^(r+1+2):=powD 2 (byO:2≤r+1+2)
   bc h:W i%4=2
   · so[h,true_and]
     Hv hs:=beta_step i h
     Hv hp:=P_dvd (r+1+2) (β i)
     rw[←hs,(byO:r+1+2=(r+2)+1),ps'] at hp
     rw[N.mul_dvd_mul_iff_left (byD:0<2)] at hp
     simpa only [(byO:r+1+2=(r+2)+1),ps'] using hp
   · Hv hn:¬ 4∣β i:=fun hh=>h ((bTest _).mp hh)
     go ⟨fun hh=>(h hh.1).elim,fun hh=>(hn (hsmall.trans hh)).elim⟩

theorem boundary_orbit (i:N):β i=δ^[i] 4:=by
 induction i with
 |zero=>decide +kernel
 |succ i ih=>
   rw[itS',←ih]
   go (cgA bw (wSuc i)).trans (boundary_step _)

open Collatz.P.S0102Aux renaming boundary_orbit → orbit4

/-- The output modulo P recovers the input digit. -/
theorem digit_remainder (v:N):modP (δ v)=modP (v%4):=by
 un dig7
 split<;>rename_i h
 · rw[modP_two_mul,modP_clMul_seven,h,modP_zero]
   rfl
 · go modP_clMul7_xor _ _

private def dividesP (r v:N):Prop:=∃a,v=(P7)^[r] a

pL pn2 (r a:N):
  (P7)^[r] (2*a)=2*((P7)^[r] a):=by
 induction r with
 |zero=>rfl
 |succ r ih=>rw[itS',ih,clMul_two_mul_right,
     itS']

pL pnMod (r a:N):((P7)^[r] a)%2=a%2:=by
 induction r with
 |zero=>rfl
 |succ r ih=>rw[itS',pPar,ih]

pL divP2 (r v:N):
  dividesP r (2*v)↔dividesP r v:=by
 ct
 · rintro ⟨a,ha⟩
   Hv hp:=pnMod r a
   Hv he:a=2*(a/2):=byO
   rw[he,pn2] at ha
   go ⟨a/2,byO⟩
 · rintro ⟨a,rfl⟩
   go ⟨2*a,(pn2 r a).symm⟩

pL divPM (r v:N):
  dividesP (r+1) (P7 v)↔dividesP r v:=by
 ct
 · rintro ⟨a,ha⟩
   rw[itS'] at ha
   go ⟨a,clMul_injective_of_odd (byD:7%2=1) ha⟩
 · rintro ⟨a,ha⟩
   go ⟨a,by rw[itS',←ha]⟩

pL divP_next (r v:N):
  dividesP (r+1) (δ v)↔v%4=0∧dividesP r v:=by
 bc h:v%4=0
 · Hv hv:v=4*(v/4):=byO
   so[dig7,h,↓reduceIte,true_and]
   rw[divP2]
   conv_rhs=>rw[hv,(byO:4*(v/4)=2*(2*(v/4))),
    divP2,divP2]
   go divPM r _
 · suffices hno:¬ dividesP (r+1) (δ v) by simp[h,hno]
   rintro ⟨a,ha⟩
   Hv hp:=digit_remainder v
   rw[ha,itS',modP_clMul_seven] at hp
   generalize hh:v%4=d at h hp
   Hv hl:d<4:=hh ▸ modL _ byD
   interval_cases d<;>first | contradiction | revert hp;decide +kernel

/-- Past shorts correspond to powers of P. -/
theorem past_short_run_iff (i r:N):
  F (i+r)=F i+r↔∃a,β (i+r)=(P7)^[r] a:=by
 ch _↔dividesP r (β (i+r))
 induction r with
 |zero=>simp[dividesP]
 |succ r ih=>
   Hv hstep:β (i+r+1)=δ (β (i+r)):=by
    rw[orbit4,orbit4,itS']
   rw[N.add_succ,hstep,divP_next,←ih,fastCount]
   Hv hfast:β (i+r)%4=0↔W (i+r)%4=2:=by
    simpa [dvdM,boundaryAt] using bTest (W (i+r))
   Hv hb:=F_lip i r
   bc h:W (i+r)%4=2<;>simp[hfast,h]<;>om

pL loEq (h a b:N):
  2^h∣(a^^^b)↔a%2^h=b%2^h:=by
 rw[dvdM,xorM,xor_eq_zero_iff]

pL diffSp {a b:N}(h:a%4=b%4):
  a^^^b=4*(a/4^^^b/4):=by
 Hv hs (v:N):v%4^^^(4*(v/4))=v:=by
  rw[xor_eq_add_of_lt_four (modL _ byD)]
  om
 conv_lhs=>rw[←hs a,←hs b,h,xor_four,xs7,zx7,←four_mul_xor]

pL digDiff {a b:N}(h:a%4=b%4):
  δ a^^^δ b =
   (if a%4=0 then 2 else 1)*P7 (a/4^^^b/4):=by
 so[dig7,←h,clMul_xor_right]
 split
 · go (tx7 _ _).symm
 · rw[xor_four,xs7,xz7,one_mul]

pL shDvd (m s v:N):
  2^(s+m)∣2^s*v↔2^m∣v:=by
 rw[pa,N.mul_dvd_mul_iff_left byP]

pL agreeSt {a b:N}(h:a%4=b%4)(k:N):
  2^(k+2)∣(δ a^^^δ b) ↔
   2^((if a%4=0 then 1 else 2)+k+2)∣(a^^^b):=by
 rw[digDiff h,diffSp h]
 bc hz:a%4=0
 · so[hz,↓reduceIte]
   rw[(byO:k+2=1+(k+1)),(byO:1+k+2=2+(k+1))]
   go (shDvd (k+1) 1 _).trans
    ((P_dvd (k+1) _).trans (shDvd (k+1) 2 _).symm)
 · so[hz,↓reduceIte,one_mul]
   rw[(byO:2+k+2=2+(k+2))]
   go (P_dvd (k+2) _).trans (shDvd (k+2) 2 _).symm

/-- Zero consumes one bit, other digits two. -/
def bitsUsed:N→N→N
 | 0,_=>0
 | n+1,v=>(if v%4=0 then 1 else 2)+bitsUsed n (δ v)

open Collatz.P.S0102Aux renaming bitsUsed → μ

/-- The first n+1 digits determine exactly one binary residue class. -/
theorem digit_prefix_iff (n a b:N):
  (∀j≤n,(δ^[j] a)%4=(δ^[j] b)%4) ↔
   a%2^(μ n a+2)=b%2^(μ n a+2):=by
 rw[←loEq]
 induction n generalizing a b with
 |zero=>simpa [μ] using (loEq 2 a b).symm
 |succ n ih=>
   Hv splitPrefix:(∀j≤n+1,(δ^[j] a)%4=(δ^[j] b)%4) ↔
     a%4=b%4∧∀j≤n,(δ^[j] (δ a))%4 =
      (δ^[j] (δ b))%4:=by
    ct
    · iN hall
      rf ⟨hall 0 byO,?_⟩
      iN j hj
      simpa only [itS] using hall (j+1) byO
    · rintro ⟨h₀,ht⟩ (_ | j) hj
      · go h₀
      · simpa only [itS] using ht j byO
   rw[splitPrefix,ih,μ]
   bc heq:a%4=b%4
   · rw[and_iff_right heq]
     go agreeSt heq _
   · Hv hd:4∣2^((if a%4=0 then 1 else 2)+μ n (δ a)+2):=
       powD 2 (byO:2≤(if a%4=0 then 1 else 2)+μ n (δ a)+2)
     go ⟨fun hh=>(heq hh.1).elim,fun hh=>
      (heq ((loEq 2 a b).mp (hd.trans hh))).elim⟩

pL cost_at (n i:N):
  μ n (β i)+F (i+n)=2*n+F i:=by
 induction n generalizing i with
 |zero=>simp[μ]
 |succ n ih=>
   Hv hs:δ (β i)=β (i+1):=
    ((cgA bw (wSuc i)).trans (boundary_step _)).symm
   Hv hfast:β i%4=0↔W i%4=2:=by
    simpa [dvdM,boundaryAt] using bTest (W i)
   Hv h:=ih (i+1)
   rw[(byO:i+1+n = i+(n+1)),fastCount] at h
   rw[μ,hs]
   bc hf:W i%4=2<;>simp[hfast,hf] at h ⊢<;>om

pL bitIff (n v p:N):
  (∀j≤n,(δ^[j] v)%4=(δ^[j] (v^^^2^p))%4)↔μ n v+2≤p:=by
 rw[digit_prefix_iff,←loEq,←xa7,xs7,zx7]
 go ⟨fun h=>(N.pow_le_pow_iff_right (byD:1<2)).mp
  (ldv byP h),powD 2⟩

pL bits4 (n:N):μ n 4+F n=2*n:=by
 Hv h:=cost_at n 0
 simpa only [show β 0=4 by decide,show F 0=0 by rfl,za0,az0] using h

/-- Exact time at which a flipped input bit becomes visible. -/
theorem bit_visibility (n p:N):
  (∀j≤n,(δ^[j] 4)%4=(δ^[j] (4^^^2^p))%4) ↔
   2*n+2≤p+F n:=by
 rw[bitIff]
 Hv:=bits4 n
 om

pL one_tail (v s a:N)(hs:1≤s):
  δ (v^^^(2^((if v%4=0 then 1 else 2)+s)*a)) =
   δ v^^^(2^s*P7 a):=by
 bc hz:v%4=0
 · ob ⟨t,rfl⟩:=nec (byO:s≠0)
   Hv hh:(2:N)^(1+(t+1))*a=4*(2^t*a):=by
    rw[(byO:1+(t+1)=2+t),pa]
    ring
   rw[ifL hz,hh,stSplit,ifL hz,pSh,ps']
   congr 1
   ring
 · rw[ifR hz,pa,show (2:N)^2=4 by decide,mAs,stSplit,
     ifR hz,pSh]

/-- A tail acquires one factor P per step until read. -/
theorem digit_tail_transport (n v s a:N)(hs:1≤s):
  δ^[n] (v^^^(2^(μ n v+s)*a)) =
   δ^[n] v^^^(2^s*(P7)^[n] a):=by
 induction n generalizing v a with
 |zero=>simp[μ]
 |succ n ih=>
   rw[itS,μ,aAs,one_tail _ _ _ byO,
    ih,itS,itS]

open Collatz.P.S0102Aux renaming digit_tail_transport → move_tail

pL bits_onto (f:N→N)
  (hx:∀a b,f (a^^^b)=f a^^^f b)(hd:∀a,f (2*a)=2*f a)
  (hp:∀a,f a%2=a%2)(k y:N):∃a,f a%2^k=y%2^k:=by
 let perm (a:Fin (2^k)):Fin (2^k):=⟨f a.val%2^k,modL _ byP⟩
 Hv hinj:Injective perm:=by
  iN a b h
  Hv he:=cgA Fin.val h
  ch f a.val%2^k=f b.val%2^k at he
  rw[←loEq,←hx,mapDv f hd hp,loEq,
   mEL a.isLt,mEL b.isLt] at he
  go Fin.ext he
 ob ⟨a,ha⟩:=Finite.surjective_of_injective hinj ⟨y%2^k,modL _ byP⟩
 go ⟨a.val,cgA Fin.val ha⟩

pL pnX (n a b:N):
  (P7)^[n] (a^^^b)=(P7)^[n] a^^^(P7)^[n] b:=by
 induction n with
 |zero=>rfl
 |succ n ih=>so[itS',ih,clMul_xor_right]

pL adjM2 (a:N):adjacent a%2=a%2:=by
 rw[adjacent,mx7]
 rcases m2e a with h | h<;>simp[h,(byO:2*a%2=0)]

pL xor_low (k a b c:N)(h:b%2^k=c%2^k):
  (a^^^(2*b))%2^k=(a^^^(2*c))%2^k:=by
 rw[xorM,xorM,N.mul_mod,h,←N.mul_mod]

pL feeLt (v:N):StrictMono (fun n=>μ n v):=by
 ap strictMono_nat_of_lt_succ
 iN n
 induction n generalizing v with
 |zero=>simp[μ];split<;>decide
 |succ n ih=>
   simpa only [μ] using N.add_lt_add_left (ih (δ v))
    (if v%4=0 then 1 else 2)

pL step_inj:Injective δ:=by
 iN a b h
 Hv hd:a%4=b%4:=by
  Hv hb:=digit_remainder b
  rw[←h,digit_remainder] at hb
  generalize ha:a%4=r at hb ⊢
  generalize hc:b%4=s at hb ⊢
  Hv hr:r<4:=ha ▸ modL _ byD
  Hv hs:s<4:=hc ▸ modL _ byD
  interval_cases r<;>interval_cases s<;>first | rfl | revert hb;decide +kernel
 Hv hq:P7 (a/4)=P7 (b/4):=by
  bc hz:a%4=0
  · so[dig7,←hd,hz,↓reduceIte] at h
    om
  · so[dig7,←hd,hz,↓reduceIte] at h
    rw[xc7 _ (a%4),xc7 (P7 (b/4))] at h
    go xor_cancel_left h
 Hv:=clMul_injective_of_odd (byD:7%2=1) hq
 om

pL past_diff (r a b:N):
  dividesP (r+1) (δ a^^^δ b) ↔
   a%4=b%4∧dividesP r (a^^^b):=by
 bc heq:a%4=b%4
 · rw[and_iff_right heq,digDiff heq,diffSp heq]
   rw[(byO:4*(a/4^^^b/4)=2*(2*(a/4^^^b/4))),
    divP2,divP2]
   split<;>so[one_mul,divP2,divPM]
 · rw[iff_false_intro heq,false_and,iff_false]
   rintro ⟨w,hw⟩
   rw[itS'] at hw
   Hv hd:δ a=P7 ((P7)^[r] w)^^^δ b:=by
    rw[←hw,xa7,xs7,xz7]
   Hv hh:=cgA modP hd
   rw[modP_clMul7_xor,digit_remainder,digit_remainder] at hh
   generalize ha:a%4=d at heq hh
   generalize hb:b%4=f at heq hh
   Hv h₁:d<4:=ha ▸ modL _ byD
   Hv h₂:f<4:=hb ▸ modL _ byD
   interval_cases d<;>interval_cases f<;>first | go heq rfl | revert hh;decide +kernel

/-- One residue modulo P^n recovers the preceding n digits. -/
theorem past_digits_iff (n a b:N):
  (∀j<n,(δ^[j] a)%4=(δ^[j] b)%4) ↔
   ∃c,δ^[n] a^^^δ^[n] b=(P7)^[n] c:=by
 ch _↔dividesP n _
 induction n with
 |zero=>simp[dividesP]
 |succ n ih=>
   rw[itS',itS',past_diff,←ih]
   ct
   · iN h
     go ⟨h n byO,fun j hj=>h j byO⟩
   · rintro ⟨hl,h⟩ j hj
     rcases N.lt_or_eq_of_le (N.le_of_lt_succ hj) with h' | rfl
     · go h j h'
     · go hl

pL pnSh (n s a:N):
  (P7)^[n] (2^s*a)=2^s*(P7)^[n] a:=by
 induction n with
 |zero=>rfl
 |succ n ih=>so[itS',ih,pSh]

theorem quarter_iff_endpoint (n:N):
  n+8≤4*F n↔∃s:N,2≤s ∧
   δ^[n] 4^^^δ^[n] (4^^^2^(7*n/4))=2^s*(P7)^[n] 1:=by
 let p:=7*n/4
 let b:=4^^^2^p
 Hv hc:=bits4 n
 ct
 · iN h
   let s:=p-μ n 4
   Hv hs:2≤s:=by dsr[s,p];om
   Hv he:μ n 4+s=p:=by dsr[s,p] at *;om
   Hv ht:=move_tail n 4 s 1 byO
   rw[he,m1] at ht
   go ⟨s,hs,by rw[ht,←xa7,xs7,zx7]⟩
 · rintro ⟨s,hs,hdelta⟩
   ch δ^[n] 4^^^δ^[n] b=_ at hdelta
   Hv hp:=(past_digits_iff n 4 b).mpr
    ⟨2^s*1,hdelta.trans (pnSh n s 1).symm⟩
   Hv hlast:(δ^[n] 4)%4=(δ^[n] b)%4:=by
    ap (loEq 2 _ _).mp
    rw[hdelta]
    go (powD 2 hs).trans (dvd_mul_right ..)
   Hv hagree:∀j≤n,(δ^[j] 4)%4=(δ^[j] b)%4:=by
    iN j hj
    rcases N.lt_or_eq_of_le hj with h | rfl
    · go hp j h
    · go hlast
   Hv:=(bit_visibility n p).mp hagree
   dsr[p] at this
   om

pL xorB {v a d:N}(hlo:2^d≤v)(hhi:v<2^(d+1))(ha:a<2^d):
  2^d≤v^^^a∧v^^^a<2^(d+1):=by
 Hv hq:=xShr v a d
 so[shrD,del ha,xz7] at hq
 Hv hp:0<(2:N)^d:=byP
 Hv hv:v/2^d<2:=(dlm hp).mpr (by simpa [ps'] using hhi)
 Hv hl:1≤v/2^d:=N.div_pos hlo hp
 Hv hh:1*2^d≤v^^^a:=(N.le_div_iff_mul_le hp).mp (by rwa [hq])
 rf ⟨by simpa using hh,?_⟩
 rw[ps',←dlm hp,hq]
 go hv

pL deg_step {v:N}(hv:0<v):
  0<δ v∧log 2 (δ v) =
   log 2 v+(if v%4=0 then 1 else 0):=by
 let d:=log 2 v
 let q:=v/4
 Hv hlo:2^d≤v:=plg 2 hv.ne'
 Hv hhi:v<2^(d+1):=lgP byD _
 Hv hq:2*q<2^d:=by dsr[q];rw[ps'] at hhi;om
 Hv hadj:adjacent q<2^d:=xlt byO hq
 ob ⟨hl,hh⟩:=xorB hlo hhi hadj
 Hv hlin:P7 q^^^(v%4)=v^^^adjacent q:=by
  Hv hr:v=v%4^^^(4*q):=by
   rw[xor_eq_add_of_lt_four (modL _ byD)]
   dsr[q];om
  conv_rhs=>lhs;rw[hr]
  rw[xc7 (v%4^^^4*q) (adjacent q),
   xc7 (v%4) (4*q),←xa7,clMul_seven]
  rfl
 Hv hp:0<v^^^adjacent q:=(by positivity:0<(2:N)^d).trans_le hl
 Hv hlog:log 2 (v^^^adjacent q)=d:=N.log_eq_of_pow_le_of_lt_pow hl hh
 bc hz:v%4=0
 · rw[hz,xz7] at hlin
   so[dig7,hz,↓reduceIte]
   ch 0<2*P7 q∧log 2 (2*P7 q)=d+1
   rw[hlin,mCo,N.log_mul_base byD hp.ne',hlog]
   om
 · so[dig7,hz,↓reduceIte,az0]
   ch 0<P7 q^^^(v%4)∧log 2 (P7 q^^^(v%4))=d
   rw[hlin]
   go ⟨hp,hlog⟩

pL degFee (n v:N)(hv:0<v):
  0<δ^[n] v∧log 2 (δ^[n] v)+μ n v=log 2 v+2*n:=by
 induction n generalizing v with
 |zero=>simpa only [iterate_zero_apply,μ,mul_zero,az0,and_true] using hv
 |succ n ih=>
   ob ⟨hp,hh⟩:=deg_step hv
   ob ⟨ht,hi⟩:=ih _ hp
   rw[itS,μ]
   rf ⟨ht,?_⟩
   bc hz:v%4=0<;>simp[hz] at hh ⊢<;>om

theorem budget_iff_sparse_degree (n p:N)(hp:3≤p):
  2*n+2≤p+F n↔2^(2*n+2)≤δ^[n] (4^^^2^p):=by
 let b:=4^^^2^p
 Hv hclear:b^^^2^p=4:=by
  ds[b];rw[xa7,xs7,xz7]
 Hv hsmall:4<2^p:=(byD:4<2^3).trans_le
  (p2L hp)
 Hv hb:=xorB (v:=2^p) lre
  (N.pow_lt_pow_right (byD:1<2) (lss p)) hsmall
 rw[xc7 (2^p) 4] at hb
 Hv hbpos:0<b:=(by positivity:0<(2:N)^p).trans_le hb.1
 Hv hh:=degFee n b hbpos
 rw[show log 2 b=p from N.log_eq_of_pow_le_of_lt_pow hb.1 hb.2] at hh
 Hv hbgt:=bitIff n b p
 rw[hclear] at hbgt
 Hv hsym:(∀j≤n,(δ^[j] b)%4=(δ^[j] 4)%4) ↔
   (∀j≤n,(δ^[j] 4)%4=(δ^[j] b)%4):=
  ⟨fun h j hj=>(h j hj).symm,fun h j hj=>(h j hj).symm⟩
 rw[hsym] at hbgt
 Hv hv:=(bit_visibility n p).symm.trans hbgt
 ch _↔2^(2*n+2)≤δ^[n] b
 rw[←lgL byD hh.1.ne']
 om

/-- Test a quarter via the degree from x²+x^floor(7n/4). -/
theorem quarter_iff_sparse_degree {n:N}(hn:4≤n):
  n+8≤4*F n ↔
   2^(2*n+2)≤δ^[n] (4^^^2^(7*n/4)):=by
 rw[←budget_iff_sparse_degree n _ byO]
 om

pL pnDy (e v:N):
  (P7)^[2^e] v=v^^^2^(2^e)*v^^^2^(2*2^e)*v:=by
 let q:=(2:N)^e
 Hv hf:=linFac q 0 v
 so[az0,pow_zero,one_mul] at hf
 rw[←hf,linear_pow,jump,shrD,shrD]
 ch 2^(2*q)*v^^^(2^(2*q)*v/2^q)^^^(2^(2*q)*v/2^(q+q))=_
 rw[←two_mul q,N.mul_div_cancel_left _ byP]
 Hv hd:2^(2*q)*v/2^q=2^q*v:=by
  rw[two_mul,pa,mAs,N.mul_div_cancel_left _ byP]
 rw[hd,xc7 (2^(2*q)*v) (2^q*v),xr7,
  xc7 (2^q*v) v]

pL scXor (s a b:N):2^s*(a^^^b)=2^s*a^^^2^s*b:=by
 induction s with
 |zero=>simp
 |succ s ih=>rw[ps',mAs,ih,tx7,←mAs,←mAs]

pL pnTri (e:N):
  let q:=(2:N)^e
  (P7)^[3*q] 1=1^^^2^q^^^2^(3*q)^^^2^(5*q)^^^2^(6*q):=by
 let q:=(2:N)^e
 ch (P7)^[3*q] 1=_
 Hv hd:2^(e+1)=2*q:=ps' ..
 conv_lhs=>
  rw[show 3*q=2^(e+1)+2^e by rw[hd];dsr[q];om,
   itA,pnDy e 1,pnDy (e+1),hd]
 so[m1,scXor,←pa]
 ch (1^^^2^q^^^2^(2*q))^^^(2^(2*q)^^^2^(2*q+q)^^^2^(2*q+2*q)) ^^^
  (2^(2*(2*q))^^^2^(2*(2*q)+q)^^^2^(2*(2*q)+2*q))=_
 rw[(byO:2*q+q=3*q),(byO:2*q+2*q=4*q),
  (byO:2*(2*q)=4*q),(byO:4*q+q=5*q),
  (byO:4*q+2*q=6*q)]
 Hv cancel (a b c d u f g:N):
   (a^^^b^^^c)^^^(c^^^d^^^u)^^^(u^^^f^^^g)=a^^^b^^^d^^^f^^^g:=by
  so[xa7,←xa7 c c,xs7,zx7,
   ←xa7 u u]
 go cancel ..

pL rootInj {v:N}(hv:modP v=(false,false))(ho:v%2=1):
  Injective (fun i:N=>δ^[i] v):=by
 Hv root (b:N):δ b≠v:=by
  iN hb
  Hv hh:=digit_remainder b
  rw[hb,hv] at hh
  Hv hz:b%4=0:=by
   generalize he:b%4=d at hh ⊢
   Hv hlt:d<4:=he ▸ modL _ byD
   interval_cases d<;>first | rfl | revert hh;decide +kernel
  rw[dig7,ifL hz] at hb
  om
 iN i j hij
 wlog hle:i≤j generalizing i j
 · go (this hij.symm byO).symm
 ob ⟨d,rfl⟩:=N.exists_eq_add_of_le hle
 ch δ^[i] v=δ^[i+d] v at hij
 rw[itA] at hij
 Hv he:=(step_inj.iterate i) hij
 cases d with
 |zero=>rfl
 |succ d=>
   rw[itS'] at he
   go (root _ he.symm).elim

pL adjSh (s a:N):adjacent (2^s*a)=2^s*adjacent a:=by
 induction s with
 |zero=>simp
 |succ s ih=>rw[ps',mAs,adj2,ih,mAs]

/-- An injective shadow can wait arbitrarily long. -/
theorem divergent_shadow (N L:ℕ):∃u:ℕ,
  (∃s a:ℕ,N≤s∧0<a∧u=2^^^(2*(2^s*P7 (P7 a)))) ∧
  Injective (fun t:ℕ=>δ^[t] (bw u)) ∧
  (∀j≤N,(δ^[j] (bw u))%4=(δ^[j] 4)%4) ∧
  (∀j≤L,(δ^[N+1+j] (bw u))%4≠0):=by
 let n:=N+2
 let K:=μ n 7+1
 let v:=δ^[n] 7
 let c:=if v%2=0 then 2 else 1
 Hv hc:c=1∨c=2:=by dsr[c];split<;>simp
 Hv hpar:v%2=c%2:=by dsr[c];split<;>om
 Hv hdiff:v^^^c=2*((v^^^c)/2):=by
  Hv:=(loEq 1 v c).mpr hpar
  om
 let k:=μ L c+2
 let g:=fun a=>(P7)^[n+1] (adjacent a)
 let y:=(v^^^c)/2
 ob ⟨a,hres⟩:=bits_onto g
  (fun a b=>by so[g,adjX,pnX])
  (fun a=>by so[g,adj2,pn2])
  (fun a=>by so[g,pnMod,adjM2]) (k+1) (2^k+y%2^k)
 Hv hy:=modL y (by positivity:0<2^k)
 Hv hcap:2^k+y%2^k<2^(k+1):=by rw[ps 2 k];om
 rw[mEL hcap] at hres
 Hv ha:g a%2^k=y%2^k:=by
  Hv hh:=cgA (fun z=>z%2^k) hres
  simpa only [mDv _ (powD 2 (Nat.le_succ k)),
   Nat.add_mod_left,modM] using hh
 Hv ha_pos:0<a:=by
  cx hn
  Hv gh:g a=0:=by
   Hv h₀:a=0:=byO
   simpa only [g,h₀,show adjacent 0=0 by decide] using
    iterate_fixed (clMul_zero_right 7) (n+1)
  rw[gh,Nat.zero_mod] at hres
  Hv:0<(2:ℕ)^k:=byP
  om
 let parent:=3^^^(2^K*P7 a)
 let u:=wordStep parent
 let z:=bw parent
 Hv hz:z=7^^^(2^K*P7 (adjacent a)):=by
  ds[z,parent]
  rw[bdXor,adjSh,adj_P]
  rfl
 Hv hroot:modP z=(false,false):=by
  Hv hmul:z=P7 (1^^^(2^K*adjacent a)):=by
   rw[hz,clMul_xor_right,pSh,show P7 1=7 by decide +kernel]
  rw[hmul,modP_clMul_seven]
 Hv hodd:z%2=1:=by
  rw[hz,mx7]
  Hv h2:2^K*P7 (adjacent a)%2=0:=by
   ds[K];rw[ps',mAs];om
  rw[h2]
  decide
 Hv hzu:bw u=δ z:=boundary_step parent
 Hv hinj:=rootInj hroot hodd
 rf ⟨u,?_,?_,?_,?_⟩
 · let s:=K-3
   Hv hbits:n≤μ n 7:=(feeLt 7).id_le n
   Hv hbound:N≤s:=by dsr[s,K,n] at *;om
   Hv hK:K=(s+1)+2:=by dsr[s,K,n] at *;om
   Hv htail:2^K*P7 a=4*(2^(s+1)*P7 a):=by rw[hK,pa];ring
   Hv hparent:parent=3+4*(2^(s+1)*P7 a):=by
    ds[parent]
    rw[htail,xor_eq_add_of_lt_four byD]
   rf ⟨s,a,hbound,ha_pos,?_⟩
   ds[u]
   rw[hparent,W_split _ _ byD,ifR (byD:3≠2),
    show wordStep 3=2 by decide,pSh,ps',mAs]
 · iN i j heq
   ch δ^[i] (bw u)=δ^[j] (bw u) at heq
   rw[hzu,←itS,←itS] at heq
   go Nat.succ.inj (hinj heq)
 · Hv hs:=feeLt 7 (lss (N+1))
   Hv hK:μ (N+1) 7+2≤K:=by
    ch μ (N+1) 7<μ (N+2) 7 at hs
    dsr[K,n];om
   Hv hmod:7%2^(μ (N+1) 7+2)=z%2^(μ (N+1) 7+2):=by
    rw[←loEq,hz,←xa7,xs7,zx7]
    go (powD 2 hK).trans (dvd_mul_right ..)
   iN j hj
   Hv:=(digit_prefix_iff (N+1) 7 z).mpr hmod (j+1) byO
   rw[itS,itS,
    show δ 7=4 by decide +kernel,←hzu] at this
   go this.symm
 · Hv hend:δ^[n] z=v^^^(2*g a):=by
     rw[hz,move_tail n 7 1 _ byD]
     rfl
   Hv hmod:(δ^[n] z)%2^k=c%2^k:=by
    rw[hend,xor_low k v (g a) ((v^^^c)/2) ha,←hdiff,
     ←xa7,xs7,zx7]
   Hv hfix:δ c=c:=by rcases hc with h | h<;>rw[h]<;>decide +kernel
   Hv hnz:c%4≠0:=byO
   iN j hj
   Hv hh:=(digit_prefix_iff L c (δ^[n] z)).mpr hmod.symm j hj
   Hv hfixiter:δ^[j] c=c:=iterate_fixed hfix j
   rw[hfixiter] at hh
   rw[hzu,←itS,show (N+1+j).succ=j+n by dsr[n];om,
    itA,←hh]
   go hnz

private def elapsed (x:State×N):N→N
 | 0=>0
 | i+1=>elapsed x i+len3 (step3^[i] x)

pL liftT (x:State×N)(i:N):
  CL7^[elapsed x i] (lift x)=lift (step3^[i] x):=by
 induction i with
 |zero=>rfl
 |succ i ih=>
   rw[elapsed,aCo,itA,ih,lift_step3,
    itS']

pL elOdds (x:State×N)(i:N):
  OC7 (lift x) (elapsed x i)+stateOffset x.1 =
   4*i+stateOffset (step3^[i] x).1:=by
 induction i with
 |zero=>rfl
 |succ i ih=>
   rw[elapsed,cntAdd,liftT,itS']
   Hv h:=block_count (step3^[i] x)
   om

pL tBounds (x:State×N)(i:N):
  4*i≤elapsed x i∧elapsed x i≤8*i:=by
 induction i with
 |zero=>go ⟨lre,lre⟩
 |succ i ih=>
   Hv:=stLen (step3^[i] x)
   rw[elapsed];om

pL long_tail (x:State×N)(n l:N)
  (h:∀j<l,len3 (step3^[n+j] x)=8):
  elapsed x (n+l)=elapsed x n+8*l:=by
 induction l with
 |zero=>simp
 |succ l ih=>
   rw[N.add_succ,elapsed,ih (fun j hj=>h j byO),h l byO]
   om

pL liftE (x:State×N)(i:N):
  bw (pack (proj (step3^[i] x)))=δ^[i] (bw (pack (proj x))):=by
 induction i with
 |zero=>rfl
 |succ i ih=>
   rw[itS',proj_step3,pack_step,boundary_step,ih,
    itS']

pL lift_ge (x:State×N)
  (h:Injective (fun i:N=>δ^[i] (bw (pack (proj x))))):
  ∀B:N,∃t,B<CL7^[t] (lift x):=by
 iN B
 cx hb
 Hv hm:∀i∈rg (B+2),lift (step3^[i] x)∈rg (B+1):=by
  iN i _
  rw[mr,←liftT]
  go N.lt_succ_of_le (hb _)
 ob ⟨i,_,j,_,hne,he⟩:=exists_ne_map_eq_of_card_lt_of_maps_to
  (by simp:(rg (B+1)).card<(rg (B+2)).card) hm
 ap hne
 ap h
 ch δ^[i] _=δ^[j] _
 rw[←liftE,←liftE,lift_injective he]

pL exp4Sh (s a:N):expand4 (2^s*a)=2^(4*s)*expand4 a:=by
 induction s with
 |zero=>simp
 |succ s ih=>
   rw[ps',mAs,expand4_two_mul,ih,(byO:4*(s+1)=4+4*s),pa]
   ring

pL mulSh (c s a:N):clMul c (2^s*a)=2^s*clMul c a:=by
 induction s with
 |zero=>simp
 |succ s ih=>rw[ps',mAs,clMul_two_mul_right,ih,mAs]

pL rawPre (n a b:N)(h:a%2^n=b%2^n):
  ∀j<n,(CL7^[j] a)%2=(CL7^[j] b)%2:=by
 induction n generalizing a b with
 |zero=>om
 |succ n ih=>
   Hv hpar:a%2=b%2:=ModEq.of_dvd (dvd_pow_self 2 byO) h
   Hv hd (v:N):(v/2)%2^n=(v%2^(n+1))/2:=by
    rw[ps',N.mod_mul_right_div_self]
   Hv hm (c:N):(c*a)%2^(n+1)=(c*b)%2^(n+1):=by
    rw[N.mul_mod,h,←N.mul_mod]
   Hv hs:(CL7 a)%2^n=(CL7 b)%2^n:=by
    un CL7
    rw[hpar]
    split<;>so[hd,xorM,h,hm]
   iN j hj
   cases j with
   |zero=>go hpar
   |succ j=>simpa only [itS] using ih _ _ hs j byO

pL liftB (s:State)(a:N):
  (lift (s,a))%2^8=(lift (s,a%4))%2^8:=by
 Hv ha:a=a%4^^^(4*(a/4)):=by
  rw[xor_eq_add_of_lt_four (modL _ byD)];om
 Hv hm (c m:N):(c^^^clMul m (expand4 a))%2^8 =
   (c^^^clMul m (expand4 (a%4)))%2^8:=by
  Hv hscale:clMul m (256*expand4 (a/4))=256*clMul m (expand4 (a/4)):=
   mulSh m 8 (expand4 (a/4))
  conv_lhs=>rw[ha,expand4_xor,expand4_four_mul,clMul_xor_right,
   hscale,←xa7,xorM]
  rw[show (2:N)^8=256 by decide,N.mul_mod_right,xz7]
 cases s<;>ap hm

pL liftCnt (s:State)(a r:N)(hr:r≤8):
  OC7 (lift (s,a)) r=OC7 (lift (s,a%4)) r:=by
 induction r with
 |zero=>rfl
 |succ r ih=>
   rw[oddCount,oddCount,ih byO,
    rawPre 8 _ _ (liftB s a) r byO]

/-- Worst prefix correction by state and low digit. -/
def phaseFee:State→Fin 4→N
 | .s0,a=>if a.val%2=0 then 6 else 4
 | .s1,a=>match a.val with | 0=>2 | 1=>8 | 2=>3 | _=>0
 | .s2,a=>match a.val with | 0=>0 | 1=>8 | 2=>8 | _=>5

pL phCert (s:State)(a:Fin 4):
  (∀r:Fin 8,r.val<len3 (s,a.val) →
   11*r.val+20≤4*phaseFee s a+20*stateOffset s+20*OC7 (lift (s,a.val)) r.val+7) ∧
  (∃r:Fin 8,r.val<len3 (s,a.val) ∧
   4*phaseFee s a+20*stateOffset s+20*OC7 (lift (s,a.val)) r.val+7<11*r.val+24):=by
 cases s<;>revert a<;>decide +kernel

def blockFee (i:N):N:=
 phaseFee (B7 i).1 ⟨(B7 i).2%4,modL _ byD⟩

pL bfLe (i:N):blockFee i≤8:=by
 Hv hf (s:State) (a:Fin 4):phaseFee s a≤8:=by
  cases s<;>revert a<;>decide
 ap hf

pL blkIff (i:N):
  (∀r<len3 (B7 i),
   11*(T7 i+r)≤20*O (T7 i+r)) ↔
  2*i+blockFee i≤11*F i+5:=by
 let s:=(B7 i).1
 let a:=(B7 i).2
 let d:Fin 4:=⟨a%4,modL _ byD⟩
 Hv hs:B7 i=(s,a):=rfl
 Hv hl:len3 (B7 i)=len3 (s,d.val):=by
  rw[hs];ds[d];cases s<;>simp[len3,mDv]
 Hv hlen:=stLen (B7 i)
 ob ⟨hc,⟨r,hr,hw⟩⟩:=phCert s d
 Hv ht:=fTime i
 Hv hp (j:N) (hj:j≤8):O (T7 i+j) =
   2+4*i+stateOffset s+OC7 (lift (s,d.val)) j:=by
  rw[cntAdd,odd_identity,reaches_block,hs,liftCnt s a j hj]
 ch _↔2*i+phaseFee s d≤11*F i+5
 ct
 · iN hh
   specialize hh r.val (hl ▸ hr)
   rw[hp r.val byO] at hh
   om
 · iN hh j hj
   Hv hj8:j<8:=byO
   Hv hb:=hc ⟨j,hj8⟩ (hl ▸ hj)
   ds at hb
   rw[hp j hj8.le]
   om

theorem density_iff_phase_budget :
  S0102↔∃I:N,∀i≥I,2*i+blockFee i≤11*F i+5:=by
 ct
 · rintro ⟨K,hK⟩
   rf ⟨K,fun i hi=>(blkIff i).mp (fun r _=>hK _ ?_)⟩
   go hi.trans ((time_ge i).trans (lar ..))
 · rintro ⟨I,hI⟩
   rf ⟨T7 I,fun k hk=>?_⟩
   ob ⟨i,hii,hi,hj⟩:=locA hk
   rw[blockTime] at hj
   Hv hh:=(blkIff i).mpr (hI i hii) (k-T7 i) byO
   rwa [(byO:T7 i+(k-T7 i)=k)] at hh

theorem density_iff_phase_degree :
  S0102↔∃I:N,∀i≥I,
   2^(2*i+2)≤δ^[i] (4^^^2^((20*i+27-blockFee i)/11)):=by
 Hv heq (i:N) (hi:2≤ i):
   (2*i+blockFee i≤11*F i+5) ↔
   2^(2*i+2)≤δ^[i] (4^^^2^((20*i+27-blockFee i)/11)):=by
  Hv hh:=bfLe i
  rw[←budget_iff_sparse_degree i _ byO]
  om
 rw[density_iff_phase_budget]
 ct<;>rintro ⟨I,hI⟩<;>rf ⟨max I 2,fun i hi=>?_⟩
 · go (heq i ((le_max_right ..).trans hi)).mp (hI _ ((le_max_left ..).trans hi))
 · go (heq i ((le_max_right ..).trans hi)).mpr (hI _ ((le_max_left ..).trans hi))

/-- The worst phase costs three units of slack. -/
theorem density_of_fastCount_margin_three
  (h:∃I:N,∀i≥I,2*i+3≤11*F i):S0102:=by
 ob ⟨I,hI⟩:=h
 rf density_iff_phase_budget.mpr ⟨I,fun i hi=>?_⟩
 Hv:=bfLe i
 Hv:=hI i hi
 om

open Collatz.P.S0102Aux renaming density_of_fastCount_margin_three → by_margin

theorem density_of_eventual_fastCount
  (h:∃I:N,∀i≥I,2*i+21≤11*F i):S0102:=by
 ob ⟨I,hI⟩:=h
 go by_margin ⟨I,fun i hi=>by Hv:=hI i hi;om⟩

/-- One checkpoint per doubling. -/
theorem density_of_dyadic_fastCount
  (h:∃E:N,∀e≥E,4*2^e+25≤13*F (2^e)):S0102:=by
 ob ⟨E,hE⟩:=h
 rf density_of_eventual_fastCount ⟨2^E,fun i hi=>?_⟩
 ob ⟨e,hge,hlo,hhi⟩:=dyad hi
 Hv ha:=hE e hge
 Hv hb:=hE (e+1) byO
 rw[ps'] at hb hhi
 ap interpolate_fastCount hlo (N.le_of_lt hhi)
 om

/-- A second checkpoint lowers the threshold to 1/4. -/
theorem density_of_quarter_checkpoints
  (h:∃E:N,∀e≥E, let n:=2^e
   2*n+8≤4*F (2*n)∧3*n+8≤4*F (3*n)):S0102:=by
 ob ⟨E,hE⟩:=h
 rf density_of_eventual_fastCount ⟨2^(E+1),fun i hi=>?_⟩
 ob ⟨_|e,he,hlo,hhi⟩:=dyad hi
 · om
 let n:=(2:N)^e
 Hv hd':2^(e+1)=2*n:=ps' 2 e
 ob ⟨ha,hb⟩:=hE e byO
 Hv hc:=(hE (e+1) byO).1
 ch 2*n+8≤4*F (2*n) at ha
 ch 3*n+8≤4*F (3*n) at hb
 rw[ps',hd'] at hhi
 rw[hd'] at hlo hc
 bc hmid:i≤3*n
 · go interpolate_fastCount hlo hmid byO
 · go interpolate_fastCount ((byO:3*n≤ i)) (N.le_of_lt hhi) byO

theorem density_of_rank_deadlines
  (h:∃M:N,∀m≥M,∃t,m+1≤F t∧2*t+19≤11*m):
  S0102:=by
 ob ⟨M,hM⟩:=h
 ob ⟨T,hT,_⟩:=hM M lre
 rf density_of_eventual_fastCount ⟨T,fun i hi=>?_⟩
 Hv hm:M≤F i:=(N.le_succ M).trans (hT.trans (F_mono hi))
 ob ⟨t,hr,htime⟩:=hM (F i) hm
 Hv hlt:i<t:=by
  cx hle
  Hv:=F_mono hle
  om
 om

theorem density_of_sparse_degree
  (h:∃E:N,∀e≥E, let q:=(2:N)^e
   2^(2*q+2)≤δ^[q] (4^^^2^(7*q/4)) ∧
   2^(2*(3*q)+2)≤δ^[3*q] (4^^^2^(7*(3*q)/4))):S0102:=by
 ob ⟨E,hE⟩:=h
 rf density_of_quarter_checkpoints ⟨max E 2,fun e he=>?_⟩
 Hv heE:E≤e:=(le_max_left ..).trans he
 Hv he2:2≤e:=(le_max_right ..).trans he
 Hv hq:4≤(2:N)^e:=p2L he2
 ct
 · ap (quarter_iff_sparse_degree (n:=2*2^e) byO).mpr
   simpa only [ps' 2 e] using (hE (e+1) byO).1
 · go (quarter_iff_sparse_degree (n:=3*2^e) byO).mpr (hE e heE).2

/-- Three- and five-bit endpoint masks suffice. -/
theorem density_of_sparse_pairs
  (h:∃E:N,∀e≥E, let q:=(2:N)^e
   (∃s≥2,δ^[q] 4^^^δ^[q] (4^^^2^(7*q/4)) =
    2^s*(1^^^2^q^^^2^(2*q))) ∧
   (∃s≥2,δ^[3*q] 4^^^δ^[3*q] (4^^^2^(7*(3*q)/4)) =
    2^s*(1^^^2^q^^^2^(3*q)^^^2^(5*q)^^^2^(6*q)))):S0102:=by
 ob ⟨E,hE⟩:=h
 rf density_of_quarter_checkpoints ⟨E,fun e he=>?_⟩
 ct
 · Hv hh:=(hE (e+1) byO).1
   rw[←ps',quarter_iff_endpoint,pnDy]
   simpa only [m1] using hh
 · rw[quarter_iff_endpoint,pnTri]
   go (hE e he).2

pL to_tail (b:N):
  CL7^[3] (71^^^clMul 18200 (expand4 b))=lift (.s0,1^^^P7 b):=by
 Hv h:=CL7_iter_affine 3 (71,18200) (expand4 b) byK
 rw[h]
 ch (symStep^[3] (71,18200)).1^^^clMul (symStep^[3] (71,18200)).2 (expand4 b) =
  10^^^clMul 175 (expand4 (1^^^P7 b))
 rw[expand4_xor,clMul_xor_right,clMul_expand4_1,clMul_expand4_clMul7,←xa7,
  show (symStep^[3] (71,18200))=(165,42335) by decide +kernel]
 rfl

pL seed_inj:Injective (fun b=>71^^^clMul 18200 (expand4 b)):=by
 iN a b he
 Hv hh:=xor_cancel_left he
 rw[show 18200=2*(2*(2*2275)) by decide] at hh
 so[clMul_two_mul_left,N.mul_right_inj (byD:(2:N)≠0)] at hh
 go expand4_injective (clMul_injective_of_odd (byD:2275%2=1) hh)

theorem unbounded_near_half_interval (N H:ℕ):∃seed:ℕ,
  seed≠71∧seed%2^N=71%2^N ∧
  (∀j<N,(CL7^[j] seed)%2=(CL7^[j] 71)%2) ∧
  (∀B:ℕ,∃t,B<CL7^[t] seed) ∧
  ∀k,8*N+11≤k→k≤H →
   k≤2*OC7 seed k+6∧2*OC7 seed k≤k+4*N+14:=by
 let l:=H+1
 ob ⟨u,⟨s,a,hs,ha,hu⟩,hinj,_,hlong⟩:=divergent_shadow N l
 let b:=2^s*P7 a
 let x:State×ℕ:=(.s0,1^^^P7 b)
 Hv hx:pack (proj x)=u:=by
  rw[hu]
  ch (if false then 1 else 0)^^^(2*(1^^^P7 b))=_
  rw[pSh (a:=P7 a),tx7]
  so[Bool.false_eq_true,↓reduceIte,zx7,m1]
 let seed:=71^^^clMul 18200 (expand4 b)
 Hv hstart:CL7^[3] seed=lift x:=to_tail b
 Hv ht:∀j<l,len3 (step3^[N+1+j] x)=8:=by
  iN j hj
  rcases stLen (step3^[N+1+j] x) with hh | hh
  · Hv hf:=(fProj _).mpr hh
    Hv hd:=(bTest _).mpr hf
    rw[dvdM,liftE,hx] at hd
    go (hlong j hj.le hd).elim
  · go hh
 Hv hseed:seed%2^N=71%2^N:=by
  ch (71^^^clMul 18200 (expand4 (2^s*P7 a)))%2^N=_
  rw[exp4Sh,mulSh,xorM]
  Hv hd:2^N∣2^(4*s)*clMul 18200 (expand4 (P7 a)):=
   (powD 2 (byO:N≤4*s)).trans (dvd_mul_right ..)
  rw[dv0 hd,xz7]
 rf ⟨seed,?_,hseed,rawPre N seed 71 hseed,?_,?_⟩
 · iN he
   Hv hprod:2^s*P7 a=0:=seed_inj (show 71^^^clMul 18200 (expand4 b)=
    71^^^clMul 18200 (expand4 0) by simpa [expand4_zero,clMul_zero_right] using he)
   Hv hpa:P7 a=0:=(Nat.mul_eq_zero.mp hprod).resolve_left byP
   Hv:=clMul_injective_of_odd (byD:7%2=1) (hpa.trans (clMul_zero_right 7).symm)
   om
 · iN B
   ob ⟨t,hh⟩:=lift_ge x (hx ▸ hinj) B
   go ⟨t+3,by rwa [itA,hstart]⟩
 · iN k hk hH
   let t:=3+elapsed x (N+1)
   let j:=(k-t)/8
   let r:=(k-t)%8
   Hv hb:=tBounds x (N+1)
   Hv hj:j≤l:=by dsr[j,l];om
   Hv htime:=long_tail x (N+1) j (fun a ha=>ht a byO)
   Hv hk':3+elapsed x (N+1+j)+r=k:=by dsr[r,j,t] at *;om
   Hv hr:r<8:=modL _ byD
   Hv hthree:OC7 seed 3=2:=
    (affCnt 3 (71,18200) (expand4 b) byK).trans byK
   Hv ho:=elOdds x (N+1+j)
   Hv hz:stateOffset x.1=0:=rfl
   Hv hoff:stateOffset (step3^[N+1+j] x).1≤1:=by
    cases (step3^[N+1+j] x).1<;>decide
   Hv htail (v s:ℕ):OC7 v s≤s:=by
    induction s with
    |zero=>rfl
    |succ s ih=>rw[oddCount];om
   rw[←hk',cntAdd,cntAdd,hstart,hthree]
   Hv:=htail (CL7^[3+elapsed x (N+1+j)] seed) r
   om

/-- Every binary neighborhood of 71 has late failures. -/
theorem unbounded_low_density_neighbors (N H:ℕ):∃seed k:ℕ,
  seed≠71∧seed%2^N=71%2^N∧H≤k ∧
  (∀j<N,(CL7^[j] seed)%2=(CL7^[j] 71)%2) ∧
  (∀B:ℕ,∃t,B<CL7^[t] seed)∧20*OC7 seed k<11*k:=by
 let k:=H+40*N+141
 ob ⟨seed,hne,hm,hp,hu,hi⟩:=unbounded_near_half_interval N k
 Hv hh:=(hi k (by dsr[k];om) lre).2
 go ⟨seed,k,hne,hm,by dsr[k];om,hp,hu,by dsr[k] at *;om⟩

/-! Short-block clock from successive linear returns. -/

abbrev MarkedWord:={u:N // u%4=3}

open Collatz.P.S0102Aux renaming MarkedWord → Mark

pL next_mark_exists (u:Mark):
  ∃k:N,(Λ^[k+1] (2*u.val+1))%4=3:=by
 let w:=2*u.val+1
 Hv hlt:w<2^(2^w):=(lt2).trans (lt2)
 Hv hp:=linear_period (e:=w) hlt
 Hv hq:0<(2:N)^w:=byP
 rf ⟨2^w-1,?_⟩
 ch (Λ^[(2^w-1)+1] w)%4=3
 rw[(byO:(2^w-1)+1=2^w),hp]
 Hv:=u.property
 dsr[w];om

/-- Append one and wait for the next 11. -/
noncomputable def markGap (u:Mark):N:=N.find (next_mark_exists u)+1

noncomputable def nextMark (u:Mark):Mark:=
 ⟨Λ^[markGap u] (2*u.val+1),N.find_spec (next_mark_exists u)⟩

noncomputable def hitWord:N→Mark
 | 0=>⟨3,rfl⟩
 | r+1=>nextMark (hitWord r)

open Collatz.P.S0102Aux renaming hitWord → H7

noncomputable def hitTime:N→N
 | 0=>0
 | r+1=>hitTime r+markGap (H7 r)

local notation "τ"=>hitTime

pL preM {u:Mark}{j:N}(hj:0<j)(hg:j<markGap u):
  (Λ^[j] (2*u.val+1))%4≠3:=by
 ob ⟨a,rfl⟩:=nec hj.ne'
 go N.find_min (next_mark_exists u) (by un markGap at hg;om)

pL to_mark {i:N}{u:Mark}(h:U7 i=u.val)
  (j:N)(hj:j≤markGap u)(hp:0<j):
  U7 (i+j)=Λ^[j] (2*u.val+1)∧F (i+j)=F i+1:=by
 induction j with
 |zero=>om
 |succ j ih=>
   Hv hm:=h ▸ u.property
   ch U7 i%4=3 at hm
   bc hz:j=0
   · subst j
     so[za0,iterate_one,U_next,fastCount,
      ifL ((uChk i).mpr hm),h,u.property,↓reduceIte,and_self]
   · ob ⟨hw,hc⟩:=ih byO byO
     Hv hn:U7 (i+j)%4≠3:=hw ▸ preM byO (byO:j<markGap u)
     rw[N.add_succ,U_next,ifR hn,hw,itS',
      fastCount,ifR (fun hh=>hn ((uChk _).mp hh)),az0,hc]
     trivial

theorem hit_exact (r:N):
  U7 (τ r)=(H7 r).val∧F (τ r)=r:=by
 induction r with
 |zero=>decide +kernel
 |succ r ih=>
   Hv hg:0<markGap (H7 r):=N.zero_lt_succ _
   ob ⟨hw,hc⟩:=to_mark ih.1 _ lre hg
   go ⟨hw,hc.trans (by rw[ih.2])⟩

open Collatz.P.S0102Aux renaming hit_exact → hitEx
pL hit_lt:StrictMono hitTime:=by
 ap strictMono_nat_of_lt_succ
 iN r
 rw[hitTime,markGap];om

pL markFee (i:N)(h:U7 i%4=3):blockFee i=4:=by
 Hv hs:=(fTest i).mp ((uChk i).mpr h)
 Hv hf (s:State) (a:N) (hh:len3 (s,a)=4):
   phaseFee s ⟨a%4,modL _ byD⟩=4:=by
  cases s<;>simp[len3,phaseFee] at hh ⊢
  go hh
 go hf _ _ hs

pL hit_fee (r:N):blockFee (τ r)=4:=by
 ap markFee
 rw[(hitEx r).1]
 go (H7 r).property

pL nextH (i:N):
  ∃r,i≤τ r∧F i=r:=by
 Hv hex:∃r,i≤τ r:=⟨i,hit_lt.id_le i⟩
 let r:=N.find hex
 Hv hi:i≤τ r:=N.find_spec hex
 rf ⟨r,hi,?_⟩
 cases hr:r with
 |zero=>
   Hv he:τ r=0:=by rw[hr];rfl
   Hv:i=0:=byO
   rw[this];rfl
 |succ p=>
   Hv hprev:τ p < i:=lt_of_not_ge
    (N.find_min hex (show p<N.find hex by ch p<r;om))
   Hv hj:i-τ p≤markGap (H7 p):=by rw[hr,hitTime] at hi;om
   Hv hh:=(to_mark (hitEx p).1 _ hj byO).2
   rw[(byO:τ p+(i-τ p) = i),(hitEx p).2] at hh
   go hh

/-- A fee of eight just before a hit tightens its deadline by one block. -/
theorem density_iff_hit_deadlines :
  S0102↔∃R:N,∀r≥R,
   2*τ r+(if blockFee (τ r-1)=8 then 2 else 0)≤11*r+1:=by
 rw[density_iff_phase_budget]
 ct
 · rintro ⟨I,hI⟩
   rf ⟨I+1,fun r hr=>?_⟩
   Hv htr:r≤τ r:=hit_lt.id_le r
   Hv hb:=hI (τ r) byO
   rw[hit_fee,(hitEx r).2] at hb
   split_ifs with hf
   · Hv hp:=hI (τ r-1) byO
     Hv hh:=F_mono (subL (τ r) 1)
     rw[(hitEx r).2] at hh
     om
   · om
 · rintro ⟨R,hR⟩
   rf ⟨τ R,fun i hi=>?_⟩
   ob ⟨r,ht,hc⟩:=nextH i
   Hv hge:=F_mono hi
   rw[(hitEx R).2,hc] at hge
   Hv hh:=hR r hge
   Hv hmax:=bfLe i
   rw[hc]
   bc he:i=τ r
   · rw[he,hit_fee];split_ifs at hh<;>om
   bc ha:i+1=τ r
   · rw[←ha,asc] at hh
     bc hf:blockFee i=7
     · Hv impossible (s:State) (a:Fin 4):phaseFee s a≠7:=by
         cases s<;>revert a<;>decide
       go (impossible _ _ hf).elim
     · split_ifs at hh<;>om
   · split_ifs at hh<;>om

pL linPair (v:N):Λ v%4=Λ (v%16)%4:=by
 Hv hd (n:N):(n/2)%4=((n%16)/2)%4:=byO
 Hv hq (n:N):(n/4)%4=((n%16)/4)%4:=byO
 so[linD,show 4=2^2 by decide,xorM]
 ch v%4^^^(v/2)%4^^^(v/4)%4 =
  (v%16)%4^^^((v%16)/2)%4^^^((v%16)/4)%4
 rw[hd v,hq v,(byO:(v%16)%4=v%4)]

/-- Immediate return iff the suffix is 111. -/
theorem markGap_one_iff (u:Mark):markGap u=1↔u.val%8=7:=by
 Hv ht:(Λ (2*u.val+1))%4=3↔u.val%8=7:=by
  rw[linPair]
  Hv hp:=u.property
  rcases ((byO:u.val%8=3∨u.val%8=7)) with h | h
  · rw[(byO:(2*u.val+1)%16=7),h];decide
  · rw[(byO:(2*u.val+1)%16=15),h];decide
 ct
 · iN h
   Hv hw:=(nextMark u).property
   ch (Λ^[markGap u] (2*u.val+1))%4=3 at hw
   rw[h,iterate_one] at hw
   go ht.mp hw
 · iN h
   Hv hmin:=N.find_min' (next_mark_exists u) (m:=0) (ht.mpr h)
   un markGap;om

pL gap_le (u:Mark)(e:N)(hw:2*u.val+1<2^(2^e)):
  markGap u≤2^e:=by
 Hv hp:=linear_period hw
 Hv hpos:0<(2:N)^e:=byP
 Hv h:=u.property
 Hv hm:(Λ^[(2^e-1)+1] (2*u.val+1))%4=3:=by
  rw[(byO:(2^e-1)+1=2^e),hp];om
 Hv hh:=N.find_min' (next_mark_exists u) hm
 un markGap;om

/-- Near-full waits force an immediate return. -/
theorem near_full_wait_forces_one (u:Mark)(e:N)
  (hw:2*u.val+1<2^(2^e))(hg:2^e≤markGap u+1):
  markGap (nextMark u)=1:=by
 rw[markGap_one_iff]
 Hv hp:=linear_period hw
 Hv hmax:=gap_le u e hw
 Hv hm:=u.property
 rcases ((byO:markGap u=2^e∨markGap u+1=2^e)) with h | h
 · ch (Λ^[markGap u] (2*u.val+1))%8=7
   rw[h,hp];om
 · let v:=(nextMark u).val
   ch v%8=7
   Hv hv:v%4=3:=(nextMark u).property
   Hv hl:Λ v=2*u.val+1:=by
    ch Λ (Λ^[markGap u] (2*u.val+1))=_
    rw[←itS' Λ (markGap u) (2*u.val+1)]
    go (cgA (fun j=>Λ^[j] (2*u.val+1)) h).trans hp
   Hv hodd:(Λ v%4)%2=1:=by rw[hl];om
   rw[linPair] at hodd
   cx hn
   rcases ((byO:v%16=3∨v%16=11)) with h | h
   · rw[h] at hodd;go (byD:(Λ 3%4)%2≠1) hodd
   · rw[h] at hodd;go (byD:(Λ 11%4)%2≠1) hodd

theorem adjacent_wait_bound (u:Mark)(e:N)(he:2≤e)
  (hw:2*u.val+1<2^(2^e))(hv:2*(nextMark u).val+1<2^(2^e)):
  markGap u+markGap (nextMark u)+2≤2*2^e:=by
 Hv h₁:=gap_le u e hw
 Hv h₂:=gap_le (nextMark u) e hv
 Hv hq:4≤(2:N)^e:=p2L he
 bc h:2^e≤markGap u+1
 · Hv:=near_full_wait_forces_one u e hw h;om
 · om

pL itLt (n k v:N):
  Λ^[n] v<2^k↔v<2^k:=by
 Hv hf (j a:N) (h:a<2^k):Λ^[j] a<2^k:=by
  induction j with
  |zero=>go h
  |succ j ih=>rw[itS'];go lin_lt ih
 rf ⟨fun h=>?_,hf n v⟩
 let q:=(2:N)^(max n v)
 Hv hq:n≤q:=(le_max_left n v).trans lt2.le
 Hv hp:Λ^[q] v=v:=linear_period <|
  (le_max_right n v).trans_lt (lt2.trans lt2)
 Hv hh:=hf (q-n) (Λ^[n] v) h
 rwa [←itA,(byO:q-n+n=q),hp] at hh

pL linear_inj:Injective Λ:=by
 iN a b h
 Hv hh:Λ^[1] (a^^^b)<2^0:=by
  rw[iterate_one,linX,h,xs7];decide
 go xor_eq_zero_iff.mp (by Hv:=(itLt ..).mp hh;om)

private def linearPeriodSize (w:Mark):=2^(log 2 (log 2 w.val)+1)

pL perFix (w:Mark):
  Λ^[linearPeriodSize w] w.val=w.val:=by
 ap linear_period
 Hv hh:=lgP (byD:1<2) (log 2 w.val)
 go (lgP (byD:1<2) w.val).trans_le
  (p2L hh)

private def phases (w:Mark):=
 (rg (linearPeriodSize w)).filter fun j=>(Λ^[j] w.val)%4=3

pL phases_nonempty (w:Mark):(phases w).Nonempty:=by
 rf ⟨0,mf.mpr ⟨mr.mpr ?_,w.property⟩⟩
 dsr[linearPeriodSize];positivity

private def lastPhase (w:Mark):=(phases w).max' (phases_nonempty w)

pL last_spec (w:Mark):lastPhase w<linearPeriodSize w ∧
  (Λ^[lastPhase w] w.val)%4=3:=by
 ob ⟨hr,hm⟩:=mf.mp (max'_mem _ (phases_nonempty w))
 go ⟨mr.mp hr,hm⟩

/-- Search for the previous mark at fixed width. -/
def priorMark (w:Mark):Mark:=
 ⟨Λ^[lastPhase w] w.val,(last_spec w).2⟩

def priorWait (w:Mark):=linearPeriodSize w-lastPhase w

pL prevSpec (w:Mark):
  0<priorWait w∧Λ^[priorWait w] (priorMark w).val=w.val ∧
  ∀j,0<j→j<priorWait w→(Λ^[j] (priorMark w).val)%4≠3:=by
 Hv hl:=(last_spec w).1
 rf ⟨N.sub_pos_of_lt hl,?_,?_⟩
 · ch Λ^[linearPeriodSize w-lastPhase w] (Λ^[lastPhase w] w.val)=_
   rw[←itA,sac hl.le,perFix]
 · iN j hj hb he
   ch (Λ^[j] (Λ^[lastPhase w] w.val))%4=3 at he
   rw[←itA] at he
   Hv hh:j+lastPhase w∈phases w:=
    mf.mpr ⟨mr.mpr (by un priorWait at hb;om),he⟩
   Hv hmax:j+lastPhase w≤lastPhase w:=le_max' _ _ hh
   om

pL markUniq {a b s t:N}(ha:a%4=3)(hb:b%4=3)
  (hs:0<s)(ht:0<t)(he:Λ^[s] a=Λ^[t] b)
  (h₁:∀j,0<j→j<s→(Λ^[j] a)%4≠3)
  (h₂:∀j,0<j→j<t→(Λ^[j] b)%4≠3):a=b∧s=t:=by
 Hv avoid {u v i j:N} (hu:u%4=3) (hi:0 < i)
   (hh:Λ^[i] u=Λ^[j] v)
   (hn:∀k,0<k→k<j→(Λ^[k] v)%4≠3):j≤ i:=by
  cx hlt
  Hv heq:Λ^[i] u=Λ^[i] (Λ^[j-i] v):=by
   rwa [←itA,(byO:i+(j-i)=j)]
  Hv he':=(linear_inj.iterate i) heq
  go hn _ byO byO (he' ▸ hu)
 Hv hst:=le_antisymm (avoid hb ht he.symm h₁) (avoid ha hs he h₂)
 go ⟨(linear_inj.iterate s) (hst ▸ he),hst⟩

theorem prior_of_next (u:Mark):
  (priorMark (nextMark u)).val=2*u.val+1∧priorWait (nextMark u)=markGap u:=by
 ob ⟨hp,he,hn⟩:=prevSpec (nextMark u)
 Hv hh:=u.property
 go markUniq (priorMark _).property byO hp (N.zero_lt_succ _)
  he hn (fun _ h₁ h₂=>preM h₁ h₂)

/-- Decode a parent or identify a root. -/
def markParent (w:Mark):Option Mark:=
 let b:=(priorMark w).val
 if h:b%8=7 then some ⟨b/2,byO⟩ else none

theorem markParent_iff (w u:Mark):markParent w=some u↔nextMark u=w:=by
 ct
 · iN h
   ds[markParent] at h
   split at h<;>rename_i hbits
   · Hv hv:=cgA (fun z:Option Mark=>z.map Subtype.val) h
     so[Option.map_some,Option.some.injEq] at hv
     Hv hp:(priorMark w).val=2*u.val+1:=byO
     ob ⟨hg,he,hn⟩:=prevSpec w
     rw[hp] at he hn
     Hv h₁:=N.find_min' (next_mark_exists u) (m:=priorWait w-1) (by
      rw[(byO:priorWait w-1+1=priorWait w),he];go w.property)
     Hv h₂:priorWait w≤markGap u:=by
      cx hlt
      go hn _ (N.zero_lt_succ _) hlt (nextMark u).property
     Hv hlen:markGap u=priorWait w:=by un markGap at *;om
     ap Subtype.ext
     ch Λ^[markGap u] _=_
     rwa [hlen]
   · contradiction
 · rintro rfl
   Hv h:=(prior_of_next u).1
   un markParent
   so[h]
   Hv hm:=u.property
   rw[dite_eq_left byO]
   congr 1
   ap Subtype.ext;dsimp;om

pL nextW (w:Mark)(k:N):
  (nextMark w).val<2^(k+1)↔w.val<2^k:=by
 ch Λ^[markGap w] (2*w.val+1)<2^(k+1)↔_
 rw[itLt,ps' 2 k];om

/-- Width and ancestry characterize the rank word. -/
theorem deep_mark_iff (r:N)(w:Mark):
  w=H7 r↔w.val<2^(r+2)∧∃u,nextMark^[r] u=w:=by
 Hv hwidth (j:N) (v:Mark):(nextMark^[j] v).val<2^(j+2)↔v.val<4:=by
  induction j with
  |zero=>rfl
  |succ j ih=>
    rw[itS',(byO:j+1+2=(j+2)+1),nextW,ih]
 Hv ho (j:N):H7 j=nextMark^[j] (H7 0):=by
  induction j with
  |zero=>rfl
  |succ j ih=>
    ch nextMark (H7 j)=_
    rw[ih,itS']
 ct
 · rintro rfl
   rw[ho]
   go ⟨(hwidth ..).mpr byK,_,rfl⟩
 · rintro ⟨hw,u,rfl⟩
   Hv hu:=(hwidth r u).mp hw
   Hv hp:=u.property
   Hv hx:u=H7 0:=Subtype.ext ((byO:u.val=3))
   rw[hx,←ho]

def recoverClock:N→Mark→Option N
 | 0,w=>if w.val=3 then some 0 else none
 | r+1,w=>(markParent w).bind fun p=>
     (recoverClock r p).map fun t=>t+priorWait w

theorem recoverClock_iff (r:N)(w:Mark)(t:N):
  recoverClock r w=some t↔w=H7 r∧t=τ r:=by
 induction r generalizing w t with
 |zero=>
   ch (if w.val=3 then some 0 else none)=some t↔w=H7 0∧t=0
   bc h:w.val=3
   · Hv hw:w=H7 0:=Subtype.ext h
     rw[ifL h]
     so[Option.some.injEq,hw,true_and]
     go eq_comm
   · Hv hn:w≠H7 0:=fun he=>h (cgA Subtype.val he)
     simp[h,hn]
 |succ r ih=>
   ct
   · iN h
     rw[recoverClock] at h
     cases hp:markParent w with
     | none=>simp[hp] at h
     | some p=>
       cases ht:recoverClock r p with
       | none=>simp[hp,ht] at h
       | some z=>
         ob ⟨rfl,rfl⟩:=(ih p z).mp ht
         Hv he:=(markParent_iff _ _).mp hp
         subst w
         so[hp,ht,Option.bind_some,Option.map_some,Option.some.injEq] at h
         rw[(prior_of_next _).2] at h
         go ⟨rfl,h.symm⟩
   · rintro ⟨rfl,rfl⟩
     Hv hp:=(markParent_iff (H7 (r+1)) (H7 r)).mpr rfl
     rw[recoverClock,hp,Option.bind_some,(ih ..).mpr ⟨rfl,rfl⟩,Option.map_some]
     ch some (τ r+priorWait (nextMark (H7 r)))=_
     rw[(prior_of_next _).2];rfl

pL state_hit (r:N):
  B7 (τ r)=(.s0,(H7 r).val/2):=by
 let i:=τ r
 Hv hm:U7 i%4=3:=(hitEx r).1 ▸ (H7 r).property
 Hv hs:=(fTest i).mp ((uChk i).mpr hm)
 Hv hw:pack (proj (B7 i))=W i:=by
  rw[B7,proj_step3_iter];rfl
 Hv hh:=(hitEx r).1
 ch W i^^^1=(H7 r).val at hh
 ch B7 i=_
 obtain ⟨s,a,he⟩:∃s a,B7 i=(s,a):=
  ⟨(B7 i).1,(B7 i).2,rfl⟩
 rw[he] at hs hw ⊢
 cases s<;>so[len3] at hs
 · ch 0^^^(2*a)=W i at hw
   rw[zx7] at hw
   rw[←hw,xc7,one_xor_two_mul] at hh
   congr 1;om
 · contradiction
 · contradiction

private def stateFee (x:State×N):=phaseFee x.1 ⟨x.2%4,modL _ byD⟩

private def decodedFee (w:Mark):N:=
 match markParent w with
 | none=>4
 | some p=>stateFee (step3^[priorWait w-1] (.s0,p.val/2))

pL decHit (r:N):decodedFee (H7 (r+1)) =
  blockFee (τ (r+1)-1):=by
 let u:=H7 r
 Hv hp:=(markParent_iff (H7 (r+1)) u).mpr rfl
 Hv hw:priorWait (H7 (r+1))=markGap u:=(prior_of_next u).2
 Hv hg:0<markGap u:=N.zero_lt_succ _
 Hv ht:τ (r+1)-1=(markGap u-1)+τ r:=by
  ch τ r+markGap u-1=_
  om
 rw[decodedFee,hp]
 ch stateFee (step3^[priorWait (H7 (r+1))-1] (.s0,u.val/2)) =
  stateFee (B7 (τ (r+1)-1))
 rw[hw,ht,B7,itA,←B7,state_hit]

theorem density_iff_backward_clocks :
  S0102↔∃R:N,∀r≥R,∀(w:Mark)(t:N),
   recoverClock r w=some t →
    2*t+(if decodedFee w=8 then 2 else 0)≤11*r+1:=by
 rw[density_iff_hit_deadlines]
 ct
 · rintro ⟨R,hR⟩
   rf ⟨R+1,fun r hr w t hh=>?_⟩
   ob ⟨rfl,rfl⟩:=(recoverClock_iff ..).mp hh
   cases r with
   |zero=>om
   |succ r=>rw[decHit];go hR _ byO
 · rintro ⟨R,hR⟩
   rf ⟨R+1,fun r hr=>?_⟩
   cases r with
   |zero=>om
   |succ r=>
     rw[←decHit]
     go hR _ byO _ _ ((recoverClock_iff ..).mpr ⟨rfl,rfl⟩)

/-! Finite completion averages do not control the distinguished seed. -/

def digitShorts:N→N→N
 | 0,_=>0
 | n+1,v=>(if v%4=0 then 1 else 0)+digitShorts n (δ v)

local notation "σ"=>digitShorts
open Collatz.P.S0102Aux renaming digitShorts → sh7

pL feeEq (n v:N):σ n v+μ n v=2*n:=by
 induction n generalizing v with
 |zero=>rfl
 |succ n ih=>
   rw[sh7,μ]
   Hv:=ih (δ v)
   split<;>om

theorem shorts_from_71 (n i:N):
  σ n (β i)+F i=F (i+n):=by
 Hv:=feeEq n (β i)
 Hv:=cost_at n i
 om

pL feeAdd (m n v:N):
  μ (m+n) v=μ m v+μ n (δ^[m] v):=by
 induction m generalizing v with
 |zero=>simp[μ]
 |succ m ih=>
   rw[N.succ_add,μ,μ,ih,itS,aAs]

pL shAdd (m n v:N):
  σ (m+n) v=σ m v+σ n (δ^[m] v):=by
 Hv h₁:=feeEq m v
 Hv h₂:=feeEq n (δ^[m] v)
 Hv h₃:=feeEq (m+n) v
 rw[feeAdd] at h₃
 om

pL shorts4 (n:N):σ n 4=F n:=by
 Hv:=bits4 n
 Hv:=feeEq n 4
 om

pL shLe (n v:N):σ n v≤n:=by
 Hv:=feeEq n v
 Hv h:n≤μ n v:=(feeLt v).id_le n
 om

pL histCnt (n a b:N)
  (h:∀j<n,(δ^[j] a)%4=(δ^[j] b)%4):
  σ n a=σ n b:=by
 induction n generalizing a b with
 |zero=>rfl
 |succ n ih=>
   Hv hz:=h 0 byO
   ch a%4=b%4 at hz
   rw[sh7,sh7,hz,ih (δ a) (δ b) (fun j hj=>?_)]
   simpa only [←itS] using h (j+1) byO

theorem shorts_stable {n k a b:N}(hk:2*n≤k∨2*n<k+σ n a)(hm:a%2^k=b%2^k):
  σ n a=σ n b:=by
 cases n with
 |zero=>rfl
 |succ n=>
   Hv:=feeEq n a
   Hv:=feeEq (n+1) a
   Hv ht:μ n a<μ (n+1) a:=feeLt a (lss n)
   Hv hh:=(digit_prefix_iff n a b).mpr
    (ModEq.of_dvd (powD 2 (byO:μ n a+2≤k)) hm)
   go histCnt _ _ _ (fun j hj=>hh j byO)

pL shMod {n k a b:N}(hk:2*n≤k)(hm:a%2^k=b%2^k):
  σ n a=σ n b:=shorts_stable (.inl hk) hm

private def cube (k:N)(f:N→N):=∑a∈rg (2^k),f a

pL cubePerm (k c:N)(g:N→N)
  (gx:∀a b,g (a^^^b)=g a^^^g b)(gd:∀a,g (2*a)=2*g a)
  (gp:∀a,g a%2=a%2)(f:N→N)
  (hm:∀a b:N,a%2^k=b%2^k→f a=f b):
  cube k (fun a=>f (c^^^g a))=cube k f:=by
 let perm (a:Fin (2^k)):Fin (2^k):=
  ⟨(c^^^g a.val)%2^k,modL _ byP⟩
 Hv hinj:Injective perm:=by
  iN a b hab
  Hv he:=cgA Fin.val hab
  ch (c^^^g a.val)%2^k=(c^^^g b.val)%2^k at he
  rw[xorM,xorM] at he
  Hv he':=xor_cancel_left he
  rw[←loEq,←gx,mapDv _ gd gp,loEq,mEL a.isLt,
   mEL b.isLt] at he'
  go Fin.ext he'
 un cube
 rw[←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
 ap Fintype.sum_equiv (Equiv.ofBijective perm ⟨hinj,Finite.surjective_of_injective hinj⟩)
 iN a
 ap hm
 go (modM ..).symm

pL cubeAff (k h c:N)(f:N→N)
  (hm:∀a b:N,a%2^k=b%2^k→f a=f b):
  cube k (fun a=>f (c^^^(P7)^[h] a))=cube k f:=
 cubePerm k c _ (pnX h) (pn2 h) (pnMod h) f hm

pL cubeDiv (k:N)(f:N→N):
  cube (k+1) f=cube k (fun a=>f (2*a))+cube k (fun a=>f (2*a+1)):=by
 Hv hs (m:N):(∑a∈rg (2*m),f a) =
   (∑a∈rg m,f (2*a))+∑a∈rg m,f (2*a+1):=by
  induction m with
  |zero=>simp
  |succ m ih=>
    rw[(byO:2*(m+1)=(2*m+1)+1)]
    so[sum_range_succ,ih];om
 simpa only [cube,ps' 2 k] using hs (2^k)

pL cubeRep (k:N)(f:N→N)(h:∀a,f (2^k+a)=f a):
  cube (k+1) f=2*cube k f:=by
 rw[cube,ps',two_mul,sum_range_add]
 so[h,cube,two_mul]

private def wt (n v:N):N:=2^(n-σ n v)

pL wt_step (n v:N):
  wt (n+1) v=(if v%4=0 then 1 else 2)*wt n (δ v):=by
 un wt
 rw[sh7]
 Hv:=shLe n (δ v)
 bc hz:v%4=0
 · simp[hz,aCo 1]
 · so[hz,↓reduceIte,za0]
   rw[(byO:n+1-σ n (δ v)=(n-σ n (δ v))+1),
    ps']

pL wt_mod {n k a b:N}(hk:2*n≤k)(hm:a%2^k=b%2^k):
  wt n a=wt n b:=by
 un wt;rw[shMod hk hm]

private def fiber (n d:N)(f:N→N):=cube (2*n) (fun a=>f (4*a+d))

private def moment (n d:N):=fiber n d (wt n)

pL cubeT (k c:N)(f:N→N):
  cube k (fun a=>c*f a)=c*cube k f:=(mul_sum ..).symm

pL sumSh (n:N)(value:N→N)
  (hv:∀a b:N,a%2^(2*n)=b%2^(2*n)→value a=value b):
  fiber (n+1) 0 (fun a=>value (δ a)) =
   2*(fiber n 0 value+fiber n 2 value):=by
 let k:=2*n
 let f:=fun a=>value (2*a)
 Hv hm {s a b:N} (hs:k≤s) (hab:a%2^s=b%2^s):f a=f b:=by
  ap hv
  go ModEq.of_dvd (powD 2 hs) (ModEq.mul_left 2 hab)
 Hv ha:=cubeAff (k+1+1) 1 0 f (fun a b h=>hm byO h)
 so[zx7,iterate_one] at ha
 Hv hstep (a:N):value (δ (4*a+0))=f (P7 a):=by simp[f,dig7]
 un fiber
 rw[show 2*(n+1)=k+1+1 by dsr[k];om]
 simp_rw[hstep]
 rw[ha,cubeRep (k+1) f (fun a=>hm (byO:k≤k+1)
  (by simp)),cubeDiv k f]
 so[f,mul_add,←mAs,N.reduceMul,az0]
 rfl

pL sumLg (n d:N)(hd:0<d)(hf:d<4)(value:N→N)
  (hv:∀a b:N,a%2^(2*n)=b%2^(2*n)→value a=value b):
  fiber (n+1) d (fun a=>value (δ a)) =
   fiber n 0 value+fiber n 1 value+fiber n 2 value+fiber n 3 value:=by
 let k:=2*n
 Hv hs (a:N):value (δ (4*a+d))=value (d^^^P7 a):=by
  Hv hm:(4*a+d)%4=d:=byO
  Hv hq:(4*a+d)/4=a:=byO
  simp[hm,hq,hd.ne',dig7,xc7 d]
 Hv ha:=cubeAff (k+1+1) 1 d value
  (fun a b h=>hv _ _ (ModEq.of_dvd (powD 2 (show 2*n≤k+1+1 by dsr[k];om)) h))
 so[iterate_one] at ha
 un fiber
 rw[show 2*(n+1)=k+1+1 by dsr[k];om]
 simp_rw[hs]
 rw[ha,cubeDiv (k+1),cubeDiv k,cubeDiv k]
 so[mul_add,←mAs,N.reduceMul,m1,az0,aAs,
  N.reduceAdd]
 ds[k]
 ac_rfl

/-- A two-state exponential moment estimate with an integer scale E. -/
private lemma mgf (w:N→N→N)(a b A B C D E n:N)
  (h0:∀v,w 0 v=1)(hs:∀n v,w (n+1) v=(if v%4=0 then b else a)*w n (δ v))
  (hm:∀n u v,u%2^(2*n)=v%2^(2*n)→w n u=w n v)
  (ha:E≤A)(hb:E≤B)(hu:D*b*2*(A+B)≤A*C)(hv:D*a*(A+3*B)≤B*C):
  E*D^n*fiber n 0 (w n)≤A*C^n ∧
  ∀d,0<d→d<4→E*D^n*fiber n d (w n)≤B*C^n:=by
 induction n with
 |zero=>simp[fiber,cube,h0,ha,hb]
 |succ n ih=>
   Hv h₀:=ih.1
   Hv h₁:=ih.2 1 byD byD
   Hv h₂:=ih.2 2 byD byD
   Hv h₃:=ih.2 3 byD byD
   Hv step (d:N) (hd:d<4):
     fiber (n+1) d (w (n+1))=(if d=0 then b else a)*
      fiber (n+1) d (fun v=>w n (δ v)):=by
    Hv h (z:N):w (n+1) (4*z+d)=(if d=0 then b else a)*w n (δ (4*z+d)):=by
     rw[hs,(byO:(4*z+d)%4=d)]
    un fiber;simp_rw[h];go cubeT ..
   rw[ps' D,ps' C]
   ct
   · rw[step 0 byD,ifL rfl,sumSh n _ (hm n)]
     linarith only [mulL (D*b*2) (N.add_le_add h₀ h₂),mulR (C^n) hu]
   · iN d hd hf
     rw[step d hf,ifR hd.ne',sumLg n d hd hf _ (hm n)]
     linarith only [mulL (D*a) (N.add_le_add (N.add_le_add h₀ h₁)
      (N.add_le_add h₂ h₃)),mulR (C^n) hv]

pL mom_le (n:N):
  6^n*moment n 0≤5*41^n ∧
  ∀d,0<d→d<4→6^n*moment n d≤12*41^n:=by
 simpa only [moment,one_mul] using mgf wt 2 1 5 12 41 6 1 n
  (by simp[wt]) wt_step (fun _ _ _=>wt_mod lre)
  byD byD byD byD

private def totalS (n d:N):=fiber n d (σ n)

pL sumS_zero (n:N):
  totalS (n+1) 0=4^(n+1)+2*(totalS n 0+totalS n 2):=by
 un totalS
 rw[←sumSh n (σ n) (fun _ _=>shMod lre)]
 un fiber cube
 so[sh7,az0,N.mul_mod_right,↓reduceIte,sad,
  sum_const,cr,smul_eq_mul,m1]
 rw[pm];rfl

pL sumS_long (n d:N)(hd:0<d)(hf:d<4):
  totalS (n+1) d=totalS n 0+totalS n 1+totalS n 2+totalS n 3:=by
 un totalS
 rw[←sumLg n d hd hf (σ n) (fun _ _=>shMod lre)]
 Hv hs (a:N):σ (n+1) (4*a+d)=σ n (δ (4*a+d)):=by
  Hv hr:(4*a+d)%4=d:=byO
  rw[sh7,hr,ifR hd.ne',za0]
 un fiber;simp_rw[hs]

pL totEq (n:N):
  9*totalS n 0+8=(3*n+8)*4^n∧∀d,0<d→d<4 →
   9*totalS n d+4*4^n=3*n*4^n+4:=by
 induction n with
 |zero=>simp[totalS,fiber,cube,sh7]
 |succ n ih=>
   Hv h₀:=ih.1
   Hv h₁:=ih.2 1 byD byD
   Hv h₂:=ih.2 2 byD byD
   Hv h₃:=ih.2 3 byD byD
   ct
   · rw[sumS_zero,ps' 4 n]
     nl[h₀,h₂]
   · iN d hd hf
     rw[sumS_long n d hd hf,ps' 4 n]
     nl[h₀,h₁,h₂,h₃]

/-- Vary high bits after fixing the history. -/
def continuation (m v a:N):N:=v^^^(2^(μ m v+2)*a)

theorem continuation_history (m v a:N):
  ∀j≤m,(δ^[j] v)%4=(δ^[j] (continuation m v a))%4:=by
 ap (digit_prefix_iff m _ _).mpr
 rw[←loEq,continuation,←xa7,xs7,zx7]
 go dvd_mul_right ..

open Collatz.P.S0102Aux renaming continuation → cont7
pL contS (m n v:N)(f:N→N)
  (hv:∀a b:N,a%2^(2*n)=b%2^(2*n)→f a=f b):
  cube (2*n) (fun a=>f (δ^[m] (cont7 m v a))) =
   fiber n ((δ^[m] v)%4) f:=by
 let z:=δ^[m] v
 Hv hz:z=z%4^^^(4*(z/4)):=by
  rw[xor_eq_add_of_lt_four (modL _ byD)];om
 Hv hs (a:N):δ^[m] (cont7 m v a) =
   4*((z/4)^^^(P7)^[m] a)+z%4:=by
  rw[cont7,move_tail m v 2 a byD]
  ch z^^^(4*(P7)^[m] a)=_
  conv_lhs=>lhs;rw[hz]
  rw[xa7,←four_mul_xor,xor_eq_add_of_lt_four (modL _ byD),
   aCo]
 simp_rw[hs]
 ap cubeAff (2*n) m (z/4) (fun a=>f (4*a+z%4))
 iN a b hab
 go hv _ _ ((ModEq.mul_left 4 hab).add_right (z%4))

theorem exact_continuation_mean (m n:N):
  let s:=∑a∈rg (4^n),
   σ n (δ^[m] (cont7 m 4 a))
  if (β m)%4=0 then 9*s+8=(3*n+8)*4^n
  else 9*s+4*4^n=3*n*4^n+4:=by
 Hv hp:4^n=2^(2*n):=by rw[pm];rfl
 Hv hs:=contS m n 4 (σ n) (fun _ _=>shMod lre)
 rw[←orbit4] at hs
 ch cube (2*n) _=totalS n ((β m)%4) at hs
 ds
 so[cube] at hs
 rw[←hp] at hs
 rw[hs]
 split_ifs with hz
 · rw[hz];go (totEq n).1
 · go (totEq n).2 _ byO (modL _ byD)

/-- Completions with few short blocks in the next 11t steps. -/
def thinCompletions (m t:N)(slack:N:=0):N:=
 ((rg (2^(2*(11*t)))).filter fun a=>
  σ (11*t) (δ^[m] (cont7 m 4 a))≤2*t+slack).card

theorem thin_completion_bound (m t:N)(slack:N:=0):
  4^t*thinCompletions m t slack≤(2^slack*12)*3^t*4^(11*t):=by
 let n:=11*t
 let d:=(δ^[m] 4)%4
 let state:=fun a=>δ^[m] (cont7 m 4 a)
 Hv hsum:cube (2*n) (fun a=>wt n (state a))=moment n d:=
  contS m n 4 _ (fun _ _=>wt_mod lre)
 Hv hcount:2^(9*t)*thinCompletions m t slack≤2^slack*moment n d:=by
  rw[←hsum]
  un thinCompletions cube
  rw[card_eq_sum_ones,mul_sum,sum_filter,mul_sum]
  ap sls
  iN a _
  split_ifs with h
  · rw[m1,wt,←pa]
    ap p2L
    ch σ n (state a)≤2*t+slack at h
    ds[n] at *;om
  · go n0L _
 Hv hb:6^n*moment n d≤12*41^n:=by
  bc hd:d=0
  · rw[hd];go (mom_le n).1.trans byO
  · go (mom_le n).2 d byO (modL _ byD)
 let B:=(6:N)^11*2^9
 let C:=(41:N)^11
 Hv hbad:B^t*thinCompletions m t slack≤(2^slack*12)*C^t:=by
  Hv hh:=mulL (6^n) hcount
  rw[mul_left_comm (6^n) (2^slack)] at hh
  Hv hh':=hh.trans (mulL (2^slack) hb)
  simpa only [B,C,mul_pow,←pm,←mAs,n] using hh'
 Hv hnum:4*C≤3*4^11*B:=byK
 Hv hpow:=powL hnum t
 rw[mul_pow,mul_pow,mul_pow,←pm (4:N) 11 t] at hpow
 rf canM ?_ (show 0<B^t by dsr[B];positivity)
 calc
  B^t*(4^t*thinCompletions m t slack)=4^t*(B^t*thinCompletions m t slack):=by ring
  _≤4^t*((2^slack*12)*C^t):=mulL _ hbad
  _=(2^slack*12)*(4^t*C^t):=by ring
  _≤(2^slack*12)*((3^t*4^(11*t))*B^t):=mulL _ hpow
  _=B^t*((2^slack*12)*3^t*4^(11*t)):=by ring

/-! Natural unbounded starts, with parameter zero giving 71. -/

private def seedTail (m a:N):=2^(μ m 4+1)*P7 a

def familySeed (m a:N):=71^^^clMul 18200 (expand4 (seedTail m a))

def familyState (m a:N):State×N:=(.s0,1^^^P7 (seedTail m a))

open Collatz.P.S0102Aux renaming familyState → fam

private def mixTail (a:N):=(P7)^[2] (adjacent a)

@[simp] theorem familySeed_zero (m:N):familySeed m 0=71:=by
 simp[familySeed,seedTail,clMul_zero_right,expand4_zero]

theorem familySeed_injective (m:N):Injective (familySeed m):=by
 iN a b he
 Hv htail:seedTail m a=seedTail m b:=seed_inj he
 un seedTail at htail
 go clMul_injective_of_odd (byD:7%2=1)
  (N.eq_of_mul_eq_mul_left byP htail)

pL famHit (m a:N):CL7^[3] (familySeed m a)=lift (fam m a):=
 to_tail _

pL famW (m a:N):
  bw (pack (proj (fam m a)))=cont7 m 4 (mixTail a):=by
 let s:=μ m 4+1
 Hv hpack:pack (proj (fam m a))=2^^^(2*P7 (seedTail m a)):=by
  ch (0^^^(2*(1^^^P7 (seedTail m a))))=_
  rw[zx7,tx7]
 rw[hpack,bdXor,adj2,adj_P,seedTail,adjSh,
  adj_P,pSh]
 ch 4^^^(2*(2^s*P7 (P7 (adjacent a)))) =
  4^^^(2^(s+1)*P7 (P7 (adjacent a)))
 rw[ps' 2 s,mAs]

theorem familySeed_prefix (m a:N):
  ∀j<T7 m,(CL7^[j] (familySeed m a))%2=(CL7^[j] 71)%2:=by
 ap rawPre
 Hv hc:=bits4 m
 Hv ht:=fTime m
 un familySeed seedTail
 rw[exp4Sh,mulSh,xorM]
 Hv hd:2^(T7 m)∣2^(4*(μ m 4+1))*clMul 18200 (expand4 (P7 a)):=
  (powD 2 byO).trans (dvd_mul_right ..)
 rw[dv0 hd,xz7]

theorem familySeed_unbounded (m a B:N):∃t,B<CL7^[t] (familySeed m a):=by
 let p:=μ m 4+2
 let z:=7^^^(2^(p+2)*P7 (adjacent a))
 Hv hz:modP z=(false,false):=by
  Hv he:z=P7 (1^^^(2^(p+2)*adjacent a)):=by
   rw[clMul_xor_right,pSh,show P7 1=7 by decide +kernel]
  rw[he,modP_clMul_seven]
 Hv ho:z%2=1:=by
  ds[z]
  rw[mx7,ps',mAs,(byO:2*(2^(p+1)*P7 (adjacent a))%2=0)]
  decide
 Hv hnext:δ z=cont7 m 4 (mixTail a):=by
  Hv he:2^(p+2)*P7 (adjacent a)=4*(2^p*P7 (adjacent a)):=by
   rw[pa];ring
  ds[z]
  rw[he,stSplit,ifR (byD:7%4≠0),pSh]
  rw[show δ 7=4 by decide +kernel]
  rfl
 Hv hinj:=rootInj hz ho
 Hv hi:Injective (fun j:N=>δ^[j] (bw (pack (proj (fam m a))))):=by
  iN i j he
  ch δ^[i] _=δ^[j] _ at he
  rw[famW,←hnext,←itS,←itS] at he
  go N.succ.inj (hinj he)
 ob ⟨t,ht⟩:=lift_ge (fam m a) hi B
 go ⟨t+3,by rwa [itA,famHit]⟩

pL elShort (x:State×N)(i:N):
  elapsed x i+4*σ i (bw (pack (proj x)))=8*i:=by
 induction i with
 |zero=>rfl
 |succ i ih=>
   rw[elapsed,shAdd,sh7,sh7,az0,←liftE]
   Hv he:=(bTest (pack (proj (step3^[i] x)))).trans (fProj _)
   rw[dvdM] at he
   rcases stLen (step3^[i] x) with hh | hh
   · rw[ifL (he.mpr hh)];om
   · rw[ifR (fun hz=>by Hv:=he.mp hz;om)];om

pL family_at (m a:N):
  CL7^[T7 m] (familySeed m a)=lift (step3^[m] (fam m a)):=by
 Hv he:=elShort (fam m a) m
 rw[famW] at he
 Hv hhist:=continuation_history m 4 (mixTail a)
 Hv hs:=histCnt m _ _ (fun j hj=>hhist j hj.le)
 Hv hcount:=shorts4 m
 Hv ht:=fTime m
 rw[(byO:T7 m=elapsed (fam m a) m+3),
  itA,famHit,liftT]

/-- Raw length of the following 11t blocks. -/
def familyWindow (m t a:N):=elapsed (step3^[m] (fam m a)) (11*t)

private def windowShorts (m t a:N):=
 σ (11*t) (δ^[m] (cont7 m 4 (mixTail a)))

pL rawWin {m t a:N}
  (h:20*OC7 (CL7^[T7 m] (familySeed m a)) (familyWindow m t a) <
   11*familyWindow m t a):windowShorts m t a≤2*t:=by
 rw[family_at] at h
 let x:=step3^[m] (fam m a)
 Hv ht:=elShort x (11*t)
 ch elapsed x (11*t)+4*σ (11*t)
  (bw (pack (proj (step3^[m] (fam m a)))))=_ at ht
 rw[liftE,famW] at ht
 Hv ho:=elOdds x (11*t)
 Hv hoff:stateOffset x.1≤1:=by cases x.1<;>decide
 ch 20*OC7 (lift x) (elapsed x (11*t))<11*elapsed x (11*t) at h
 un windowShorts;om

pL reindex (m n:N)(f:N→N)
  (hf:∀a b:N,a%2^(2*n)=b%2^(2*n)→f a=f b):
  cube (2*n) (fun a=>f (δ^[m] (cont7 m 4 (mixTail a)))) =
  cube (2*n) (fun a=>f (δ^[m] (cont7 m 4 a))):=by
 let k:=2*n
 let score:=fun a=>f (δ^[m] (cont7 m 4 a))
 Hv hcomp (a b:N) (hab:a%2^k=b%2^k):score a=score b:=by
  Hv he:((P7)^[m] a)%2^k=((P7)^[m] b)%2^k:=by
   rw[←loEq,←pnX]
   go (mapDv _ (pn2 m) (pnMod m) k _).mpr
    ((loEq k _ _).mpr hab)
  ap hf
  un cont7
  rw[move_tail m 4 2 a byD,move_tail m 4 2 b byD,
   xorM,xorM,ModEq.mul_left (2^2) he]
 Hv hs:=cubePerm k 0 mixTail
  (fun a b=>by so[mixTail,adjX,pnX])
  (fun a=>by so[mixTail,adj2,pn2])
  (fun a=>by so[mixTail,pnMod,adjM2]) score hcomp
 so[zx7] at hs
 go hs

pL famLe (m t slack:N)(P:N→Prop) [DecidablePred P]
  (hP:∀a,P a→windowShorts m t a≤2*t+slack):
  4^t*((rg (2^(2*(11*t)))).filter P).card ≤
   (2^slack*12)*3^t*4^(11*t):=by
 let n:=11*t
 let k:=2*n
 let score:=fun a=>if σ n (δ^[m] (cont7 m 4 a))≤2*t+slack then 1 else 0
 Hv hs:cube k (fun a=>score (mixTail a))=cube k score:=by
  ap reindex m n (fun v=>if σ n v≤2*t+slack then 1 else 0)
  iN a b hab
  rw[shMod lre hab]
 Hv hcard:cube k score=thinCompletions m t slack:=by
  un cube thinCompletions
  rw[card_eq_sum_ones,sum_filter]
 rf (mulL (4^t) ?_).trans (thin_completion_bound m t slack)
 rw[←hcard,←hs,card_eq_sum_ones,sum_filter]
 ap sls
 iN a _
 ds[score]
 split_ifs with h hs' hs'<;>first | om | go (hs' (hP a h)).elim

theorem family_low_density_bound (m t:N):
  let bad:=(rg (2^(2*(11*t)))).filter fun a=>
   20*OC7 (CL7^[T7 m] (familySeed m a)) (familyWindow m t a) <
    11*familyWindow m t a
  4^t*bad.card≤12*3^t*4^(11*t):=by
 go famLe m t 0 _ (fun _ h=>rawWin h)

/-- Test all prefixes in eleven blocks. -/
def badGroup (t a:N):Prop:=
 ∃j:Fin 11,∃r:Fin 8,
  let i:=11*t+j.val
  let x:=fam 0 a
  let k:=3+elapsed x i+r.val
  r.val<len3 (step3^[i] x)∧20*OC7 (familySeed 0 a) k<11*k

private instance (t a:N):Decidable (badGroup t a):=by un badGroup;infer_instance

pL shMono (n j v:N):σ n v≤σ (n+j) v:=by
 rw[shAdd];go lar ..

pL partGain (s:State)(a j:N)(hj:j<len3 (s,a)):
  j≤1+2*stateOffset s+2*OC7 (lift (s,a)) j ∧
  2*stateOffset s+2*OC7 (lift (s,a)) j≤j+4:=by
 Hv hj8:j<8:=by Hv:=stLen (s,a);om
 rw[liftCnt s a j hj8.le]
 let d:Fin 4:=⟨a%4,modL _ byD⟩
 Hv hl:len3 (s,a)=len3 (s,d.val):=by
  ds[d];cases s<;>simp[len3,mDv]
 Hv hc (u:State) (b:Fin 4):∀t:Fin 8,t.val<len3 (u,b.val) →
   t.val≤1+2*stateOffset u+2*OC7 (lift (u,b.val)) t.val ∧
   2*stateOffset u+2*OC7 (lift (u,b.val)) t.val≤t.val+4:=by
  cases u<;>revert b<;>decide +kernel
 go hc s d ⟨j,hj8⟩ (hl ▸ hj)

pL bad_thin {t a:N}(h:badGroup t a):
  windowShorts 0 t a≤2*t+2:=by
 ob ⟨j,r,hrange,hh⟩:=h
 let x:=fam 0 a
 let i:=11*t+j.val
 let v:=bw (pack (proj x))
 ch 20*OC7 (familySeed 0 a) (3+elapsed x i+r.val)<11*(3+elapsed x i+r.val) at hh
 rw[cntAdd,cntAdd,famHit] at hh
 Hv hthree:OC7 (familySeed 0 a) 3=2:=
  (affCnt 3 (71,18200) (expand4 (seedTail 0 a)) byK).trans byK
 Hv ht:elapsed x i+4*σ i v=8*i:=elShort x i
 Hv ho:=elOdds x i
 Hv hz:stateOffset x.1=0:=rfl
 Hv hmono:σ (11*t) v≤σ i v:=shMono _ j.val _
 Hv hv:v=cont7 0 4 (mixTail a):=famW 0 a
 ch σ (11*t) (cont7 0 4 (mixTail a))≤_
 rw[←hv]
 Hv hj:=j.isLt
 Hv hr:=r.isLt
 Hv hstart:CL7^[3+elapsed x i] (familySeed 0 a)=lift (step3^[i] x):=by
  rw[aCo,itA,famHit]
  go liftT x i
 Hv hphase:=(partGain (step3^[i] x).1 (step3^[i] x).2 r.val hrange).1
 ch r.val≤1+2*stateOffset (step3^[i] x).1+2*OC7 (lift (step3^[i] x)) r.val at hphase
 rw[hstart] at hh
 ch 20*(OC7 (familySeed 0 a) 3+OC7 (lift x) (elapsed x i)+_)<_ at hh
 ds[i] at *;om

/-- An exponentially small exceptional fraction. -/
theorem bad_group_bound (t:N):
  4^t*((rg (4^(11*t))).filter (badGroup t)).card≤48*3^t*4^(11*t):=by
 conv_lhs=>rw[show (4:N)^(11*t)=2^(2*(11*t)) by rw[pm (2:N) 2 (11*t)];rfl]
 go famLe 0 t 2 _ (fun _ h=>bad_thin h)

/-- The distinguished parameter must eventually avoid all bad groups. -/
theorem density_iff_zero_avoids_bad_groups :
  S0102↔∃T:N,∀t≥T,¬ badGroup t 0:=by
 Hv hx:fam 0 0=(.s0,1):=by
  simp[fam,seedTail,clMul_zero_right]
 Hv ht (i:N):3+elapsed (.s0,1) i=T7 i:=by
  induction i with
  |zero=>rfl
  |succ i ih=>rw[elapsed,blockTime,←aAs,ih];rfl
 ct
 · rintro ⟨K,hK⟩
   rf ⟨K,fun t hT hh=>?_⟩
   ob ⟨j,r,_,h⟩:=hh
   so[hx,ht,familySeed_zero] at h
   Hv hb:=time_ge (11*t+j.val)
   go (not_lt.mpr (hK _ byO)) h
 · rintro ⟨T,hT⟩
   rf ⟨T7 (11*T),fun k hk=>?_⟩
   ob ⟨i,hge,hi,hj⟩:=locA hk
   rw[blockTime] at hj
   Hv hs:=stLen (B7 i)
   cx hfail
   ap hT (i/11) byO
   rf ⟨⟨i%11,byO⟩,⟨k-T7 i,byO⟩,?_⟩
   so[hx,ht,familySeed_zero,(byO:11*(i/11)+i%11=i)]
   ch k-T7 i<len3 (B7 i)∧_
   rw[(byO:T7 i+(k-T7 i)=k)]
   go ⟨byO,hfail⟩

/-! Exact joint law of waiting times in the finite cylinders. -/

def matchesFlags:List Bool→N→Bool
 | [],_=>true
 | b::l,v=>(decide (v%4=0) == b) && matchesFlags l (δ v)

def flagValue (l:List Bool)(v:N):N:=if matchesFlags l v then 1 else 0

pL flMod (l:List Bool)(a b:N)
  (hm:a%2^(2*l.length)=b%2^(2*l.length)):flagValue l a=flagValue l b:=by
 Hv hist (l:List Bool) (u v:N)
   (h:∀j<l.length,(δ^[j] u)%4=(δ^[j] v)%4):
   matchesFlags l u=matchesFlags l v:=by
  induction l generalizing u v with
  |nil=>rfl
  |cons c l ih=>
    Hv h₀:=h 0 (by simp)
    ch u%4=v%4 at h₀
    so[matchesFlags,h₀]
    rw[ih (δ u) (δ v) (fun j hj=>?_)]
    simpa only [←itS] using h (j+1) (by simpa using hj)
 cases l with
 |nil=>rfl
 |cons c l=>
   Hv hb:=feeEq l.length a
   Hv hp:=(digit_prefix_iff l.length a b).mpr (ModEq.of_dvd
    (powD 2 (by so[List.length_cons];om :
     μ l.length a+2≤2*(c::l).length)) hm)
   un flagValue
   rw[hist _ _ _ (fun j hj=>hp j (by simpa using hj))]

private def flagMass:Bool→List Bool→N
 | _,[]=>1
 | b,c::l=>(if b then 2 else if c then 1 else 3)*flagMass c l

pL flagSum (b:Bool)(l:List Bool)(d:N)(hd:d<4):
  fiber (b::l).length d (flagValue (b::l)) =
   if decide (d%4=0)=b then 4*flagMass b l else 0:=by
 Hv hstep (a:N):flagValue (b::l) (4*a+d) =
   if decide (d%4=0)=b then flagValue l (δ (4*a+d)) else 0:=by
  Hv hm:(4*a+d)%4=d%4:=byO
  so[flagValue,matchesFlags,hm]
  bc h:decide (d%4=0)=b<;>simp[h]
 bc h:decide (d%4=0)=b
 · rw[ifL h]
   Hv he:fiber (b::l).length d (flagValue (b::l)) =
     fiber (l.length+1) d (fun v=>flagValue l (δ v)):=by
    un fiber
    simp_rw[hstep,ifL h];rfl
   rw[he];clear hstep he
   cases l with
   |nil=>simp[fiber,cube,flagValue,matchesFlags,flagMass]
   |cons c l=>
     Hv hrec:=flagSum c l
     bc hz:d=0
     · subst d
       rw[sumSh _ _ (flMod _),hrec 0 byD,hrec 2 byD]
       cases b<;>cases c<;>simp_all [flagMass]<;>om
     · rw[sumLg _ d byO hd _ (flMod _),hrec 0 byD,
         hrec 1 byD,hrec 2 byD,hrec 3 byD]
       Hv hd':d%4≠0:=byO
       cases b<;>cases c<;>simp_all [flagMass]
       om
 · rw[ifR h]
   un fiber cube
   ap sum_eq_zero
   iN a _
   rw[hstep,ifR h]

/-- Long runs before successive short blocks. -/
def gapFlags:List N→List Bool
 | []=>[]
 | k::ks=>List.replicate k false ++ true ::gapFlags ks

pL gapMass (ks:List N):
  flagMass true (gapFlags ks)=(ks.map fun k=>2*3^(k-1)).prod:=by
 Hv hl (k:N) (l:List Bool):
   flagMass false (List.replicate k false ++ true::l)=3^k*flagMass true l:=by
  induction k with
  |zero=>simp[flagMass]
  |succ k ih=>
    rw[List.replicate_succ,List.cons_append,flagMass,ih,ps'];simp[mAs]
 induction ks with
 |nil=>rfl
 |cons k ks ih=>
   cases k with
   |zero=>simp[gapFlags,flagMass,ih]
   |succ k=>
     so[gapFlags,List.replicate_succ,List.cons_append,flagMass,↓reduceIte,
      hl,ih,List.map_cons,List.prod_cons,asc]
     ring

/-- Finite waiting-time probabilities factor after a known short block. -/
theorem return_pattern_mass (r:N)(ks:List N):
  let m:=τ r
  let l:=true ::gapFlags ks
  (∑a∈rg (4^l.length),flagValue l
   (δ^[m] (cont7 m 4 a)))=4*(ks.map fun k=>2*3^(k-1)).prod:=by
 let m:=τ r
 let l:=true ::gapFlags ks
 Hv hh:=(hitEx r).1
 Hv hfast:=(uChk m).mpr (hh ▸ (H7 r).property)
 Hv hz:=(bTest _).mpr hfast
 ch 4∣β m at hz
 rw[dvdM,orbit4] at hz
 Hv ha:=contS m l.length 4 (flagValue l) (flMod l)
 rw[hz] at ha
 ch (∑a∈rg (4^l.length),flagValue l (δ^[m] (cont7 m 4 a)))=_
 rw[show (4:N)^l.length=2^(2*l.length) by rw[pm];rfl]
 ch cube (2*l.length) _=4*(ks.map fun k=>2*3^(k-1)).prod
 rw[ha,flagSum true (gapFlags ks) 0 byD,ifL byD,gapMass]

theorem family_return_pattern_mass (r:N)(ks:List N):
  let m:=τ r
  let l:=true ::gapFlags ks
  (∑a∈rg (4^l.length),flagValue l
   (bw (pack (proj (step3^[m] (fam m a)))))) =
   4*(ks.map fun k=>2*3^(k-1)).prod:=by
 let m:=τ r
 let l:=true ::gapFlags ks
 Hv hp:(4:N)^l.length=2^(2*l.length):=by rw[pm (2:N) 2 l.length];rfl
 Hv h:=return_pattern_mass r ks
 ch (∑a∈rg (4^l.length),flagValue l (δ^[m] (cont7 m 4 a)))=_ at h
 ch (∑a∈rg (4^l.length),flagValue l
  (bw (pack (proj (step3^[m] (fam m a))))))=_
 simp_rw[liftE,famW]
 rw[hp] at h ⊢
 go (reindex m l.length (flagValue l) (flMod l)).trans h

theorem family_history_iff (m n a:N):
  (∀j≤m+n,(δ^[j] 4)%4 =
   (δ^[j] (bw (pack (proj (fam m a)))))%4) ↔
  2^(μ n (β m))∣a:=by
 rw[famW,digit_prefix_iff,←loEq,cont7,
  ←xa7,xs7,zx7,feeAdd,orbit4,
  show μ m 4+μ n (δ^[m] 4)+2 =
   (μ m 4+2)+μ n (δ^[m] 4) by om,
  pa,N.mul_dvd_mul_iff_left byP]
 go mapDv mixTail
  (fun a=>by so[mixTail,adj2,pn2])
  (fun a=>by so[mixTail,pnMod,adjM2]) _ _

pL multiples (h s:N):
  ((rg (2^h*2^s)).filter (fun a=>2^h∣a)).card=2^s:=by
 Hv he:(rg (2^h*2^s)).filter (fun a=>2^h∣a) =
   (rg (2^s)).image (fun a=>2^h*a):=by
  ext a
  so[mf,mr,mIm]
  ct
  · rintro ⟨hlt,k,rfl⟩
    go ⟨k,N.lt_of_mul_lt_mul_left hlt,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    go ⟨N.mul_lt_mul_of_pos_left hk byP,dvd_mul_right ..⟩
 rw[he,card_image_of_injective _ (fun _ _ h=>N.eq_of_mul_eq_mul_left byP h),
  cr]

/-- Each short doubles the number of exact copies. -/
theorem family_history_count (m n:N):
  ((rg (4^n)).filter (fun a=>∀j:Fin (m+n+1),(δ^[j.val] 4)%4 =
   (δ^[j.val] (bw (pack (proj (fam m a)))))%4)).card =
  2^(σ n (β m)):=by
 Hv hf:((rg (4^n)).filter (fun a=>∀j:Fin (m+n+1),(δ^[j.val] 4)%4 =
   (δ^[j.val] (bw (pack (proj (fam m a)))))%4)) =
   (rg (4^n)).filter (fun a=>2^(μ n (β m))∣a):=by
  ap filter_congr
  iN a _
  rw[←family_history_iff]
  go ⟨fun h j hj=>h ⟨j,byO⟩,fun h j=>h j.val (by Hv:=j.isLt;om)⟩
 Hv h:=feeEq n (β m)
 Hv he:(4:N)^n=2^(μ n (β m))*2^(σ n (β m)):=by
  rw[←pa,(byO:μ n (β m)+σ n (β m)=2*n),
   pm]
  rfl
 rw[hf,he,multiples]

/-- Each completed short adds four to the surplus. -/
theorem prefix_surplus_ge_four_shorts (i j:N)(hj:j<len3 (B7 i)):
  T7 i+j+4*F i≤2*O (T7 i+j):=by
 Hv hp:=(partGain (B7 i).1 (B7 i).2 j hj).1
 Hv ht:=fTime i
 rw[cntAdd,odd_identity,reaches_block]
 ch j≤1+2*stateOffset (B7 i).1+2*OC7 (lift (B7 i)) j at hp
 om

/-- Two zero bits for n steps detect 2n initial zeros. -/
theorem linear_zero_trace_iff (n w:N):
  (∀j<n,(Λ^[j] w)%4=0)↔2^(2*n)∣w:=by
 induction n generalizing w with
 |zero=>simp
 |succ n ih=>
   Hv hs:(∀j<n+1,(Λ^[j] w)%4=0) ↔
     w%4=0∧∀j<n,(Λ^[j] (Λ w))%4=0:=by
    ct
    · iN h
      go ⟨h 0 byO,fun j hj=>itS Λ j w ▸ h (j+1) byO⟩
    · rintro ⟨h,k⟩ (_|j) hj
      · go h
      · rw[itS];go k j byO
   rw[hs,ih,(byO:2*(n+1)=2+2*n),pa]
   bc h:w%4=0
   · ob ⟨a,rfl⟩:=N.dvd_of_mod_eq_zero h
     rw[lin4,mapDv (P7) (clMul_two_mul_right 7) pPar,
      show (2:N)^2=4 by decide,N.mul_dvd_mul_iff_left (byD:0<4)]
     simp
   · go iff_of_false (fun hh=>h hh.1) (fun hh=>
       h (dv0 ((dvd_mul_right (2^2) _).trans hh)))

private def fourQuiet (w:N):Prop:=∀d<4,(w>>>d)%4≠3

pL shift5 (w d:N)(hd:d≤3):
  ((w%32)>>>d)%4=(w>>>d)%4:=by
 interval_cases d<;>simp[shrD]<;>om

pL lin5 (w:N):Λ (w%32)%8=Λ w%8:=by
 Hv hs (d:N) (hd:d≤2):((w%32)>>>d)%8=(w>>>d)%8:=by
  interval_cases d<;>simp[shrD]<;>om
 so[linear,jump,show (8:N)=2^3 by decide,xorM]
 so[N.reducePow,N.reduceAdd]
 rw[hs 1 byD,hs 2 byD,(byO:w%32%8=w%8)]

/-- Four quiet columns force alternation after entry. -/
private lemma four_local (w:N)(ha:fourQuiet w)(hb:fourQuiet (Λ w))
  (entry:(w>>>3)%2=1∨w%8=2∨w%8=5):w%32=10∨w%32=21:=by
 Hv hcert:∀a:Fin 32,
   (∀d:Fin 4,(a.val>>>d.val)%4≠3) →
   (∀d:Fin 2,(Λ a.val>>>d.val)%4≠3) →
   ((a.val>>>3)%2=1∨a.val%8=2∨a.val%8=5)→a.val=10∨a.val=21:=by
  decide +kernel
 ap hcert ⟨w%32,modL _ byD⟩
 · iN d;ds;rw[shift5 w _ (by Hv:=d.isLt;om)];go ha _ d.isLt
 · iN d
   Hv he:=lin5 w
   Hv h:=hb d.val (by Hv:=d.isLt;om)
   Hv hd:d.val=0∨d.val=1:=by Hv:=d.isLt;om
   rcases hd with hd|hd<;>so[hd,shrD,N.reducePow] at*<;> om
 · ds
   so[shrD,N.reducePow] at entry ⊢
   om

pL wtLe (r j e:N)(hw:r+j+2≤2^e):
  τ (r+j)≤τ r+j*2^e:=by
 induction j with
 |zero=>simp
 |succ j ih=>
   Hv ha:=((deep_mark_iff (r+j) _).mp rfl).1
   Hv hb:2*(H7 (r+j)).val+1<2^((r+j+2)+1):=by
    rw[ps'];om
   Hv hg:=gap_le (H7 (r+j)) e
    (hb.trans_le (p2L (byO:r+j+2+1≤2^e)))
   Hv hi:=ih byO
   rw[N.add_succ,hitTime,N.succ_mul];om

pL projHit (k d:N):
  (H7 (k+1+d)).val>>>d =
  Λ^[τ (k+1+d)-τ k] (2*(H7 k).val+1):=by
 let n:=k+1+d
 Hv hm:τ (k+1)≤τ n:=hit_lt.monotone (by ds[n];om)
 Hv ht:=prefix_transport (τ (k+1)) (τ n-τ (k+1))
 rw[(byO:τ (k+1)+(τ n-τ (k+1))=τ n),
  (hitEx n).1,(hitEx n).2,(hitEx (k+1)).1,(hitEx (k+1)).2,
  show n-(k+1)=d by ds[n];om] at ht
 ch (H7 n).val>>>d =
  Λ^[τ n-τ (k+1)] (Λ^[markGap (H7 k)] (2*(H7 k).val+1)) at ht
 rw[←itA] at ht
 Hv hs:τ (k+1)=τ k+markGap (H7 k):=rfl
 rwa [(byO:τ n-τ (k+1)+markGap (H7 k)=τ n-τ k)] at ht

pL wtAdd {v e:N}(hw:v<2^(2^e))(k m:N):
  Λ^[k*2^e+m] v=Λ^[m] v:=by
 Hv hh (a:N):Λ^[a*2^e] v=v:=by
  induction a with
  |zero=>simp
  |succ a ih=>rw[N.succ_mul,itA,linear_period hw,ih]
 rw[aCo,itA,hh]

def parityWeight:List Bool→N
 | []=>0
 | b::l=>parityWeight l+b.toNat

open Collatz.P.S0102Aux renaming parityWeight → pWt

/-- Sum of x^i P^(later odd count) over odd positions. -/
def parityTaps:List Bool→N
 | []=>0
 | false::l=>2*parityTaps l
 | true::l=>(P7)^[pWt l] 1^^^(2*parityTaps l)

def rawWord:N→N→List Bool
 | 0,_=>[]
 | n+1,v=>decide (v%2=1) ::rawWord n (CL7 v)

pL rawLen (n v:N):(rawWord n v).length=n:=by
 induction n generalizing v with
 |zero=>rfl
 |succ n ih=>simp[rawWord,ih]

theorem rawWord_weight (n v:N):pWt (rawWord n v)=OC7 v n:=by
 induction n generalizing v with
 |zero=>rfl
 |succ n ih=>
   rw[rawWord,pWt,ih,(byO:n+1=1+n),cntAdd]
   Hv hp:=m2e v
   rcases hp with hp|hp<;>simp[hp,oddCount,aCo]

private def parityStep (b:Bool)(v:N):=if b then P7 v^^^1 else v

pL evenIff (b:Bool)(v:N):
  2∣parityStep b v↔b=decide (v%2=1):=by
 rw[dvdM]
 Hv hp:=m2e v
 cases b<;>rcases hp with h|h<;>simp[parityStep,mx7,pPar,h]

pL stHalf (v:N):
  parityStep (decide (v%2=1)) v/2=CL7 v:=by
 rcases m2e v with h|h<;>simp[parityStep,CL7,h,clMul_seven]

pL tapCons (b:Bool)(l:List Bool)(v:N):
  (P7)^[pWt (b::l)] v^^^parityTaps (b::l) =
  (P7)^[pWt l] (parityStep b v)^^^(2*parityTaps l):=by
 cases b
 · rfl
 · so[pWt,Bool.toNat_true,itS,
     parityTaps,parityStep,↓reduceIte,pnX,xa7]

pL tapPar (b:Bool)(l:List Bool)(v:N):
  2∣((P7)^[pWt (b::l)] v^^^parityTaps (b::l))↔b=decide (v%2=1):=by
 rw[tapCons,←evenIff,dvdM,dvdM,
  mx7,pnMod]
 Hv:=m2e (parityStep b v)
 rcases this with h|h<;>simp[h]

/-- Test the parity history modulo x^length. -/
theorem parity_certificate_iff (l:List Bool)(v:N):
  l=rawWord l.length v ↔
  (P7)^[pWt l] v%2^l.length=parityTaps l%2^l.length:=by
 rw[←loEq]
 induction l generalizing v with
 |nil=>simp[rawWord]
 |cons b l ih=>
   so[List.length_cons,rawWord,List.cons.injEq,ps' 2 l.length]
   bc hb:b=decide (v%2=1)
   · ob ⟨a,ha⟩:=(evenIff b v).mpr hb
     Hv hv:CL7 v=a:=by rw[←stHalf,←hb,ha];om
     rw[tapCons,ha,pn2,←tx7,
      N.mul_dvd_mul_iff_left (byD:0<2),hv,ih]
     simp[hb]
   · rf iff_of_false (fun h=>hb h.1) (fun h=>hb ((tapPar b l v).mp ?_))
     go (dvd_mul_right 2 _).trans h

pL wtApp (a b:List Bool):
  pWt (a++b)=pWt a+pWt b:=by
 induction a with
 |nil=>simp[pWt]
 |cons c a ih=>so[List.cons_append,pWt,ih];om

theorem parityTaps_append (a b:List Bool):
  parityTaps (a++b) =
  (P7)^[pWt b] (parityTaps a)^^^(2^a.length*parityTaps b):=by
 induction a with
 |nil=>
   Hv hz:∀j,(P7)^[j] 0=0:=by
    iN j;induction j with
    |zero=>rfl
    |succ j ih=>rw[itS',ih,clMul_zero_right]
   simp[parityTaps,hz]
 |cons c a ih=>
   cases c
   · so[List.cons_append,parityTaps,ih,List.length_cons,ps',
       pn2,tx7,mAs]
   · so[List.cons_append,parityTaps,ih,List.length_cons,ps',
       pnX,pn2,tx7,mAs,xa7]
     rw[wtApp,aCo (pWt a),itA]

theorem density_iff_no_bad_certificate :
  S0102↔∃K:N,∀l:List Bool,K≤l.length →
   20*pWt l<11*l.length →
   (P7)^[pWt l] 71%2^l.length≠parityTaps l%2^l.length:=by
 ct
 · rintro ⟨K,hK⟩
   rf ⟨K,fun l hlen hbad heq=>?_⟩
   Hv hw:=cgA pWt ((parity_certificate_iff l 71).mpr heq)
   rw[rawWord_weight] at hw
   Hv:=hK l.length hlen;om
 · rintro ⟨K,hK⟩
   rf ⟨K,fun k hk=>?_⟩
   cx h
   let l:=rawWord k 71
   Hv hl:l.length=k:=rawLen k 71
   ap hK l byO (by rw[hl];go (rawWord_weight k 71) ▸ h)
   ap (parity_certificate_iff l 71).mp;rw[hl]

pL gain_at (i k:N)(hi:T7 i≤k)(hj:k<T7 (i+1)):
  k+4*F i≤2*O k ∧
  2*O k≤k+4*F i+5:=by
 rw[blockTime] at hj
 let j:=k-T7 i
 Hv hstep:j<len3 (B7 i):=by dsr[j];om
 Hv htime:T7 i+j=k:=by dsr[j];om
 Hv hl:=prefix_surplus_ge_four_shorts i j hstep
 rw[htime] at hl
 rf ⟨hl,?_⟩
 Hv hp:=(partGain (B7 i).1 (B7 i).2 j hstep).2
 ch 2*stateOffset (B7 i).1+2*OC7 (lift (B7 i)) j≤j+4 at hp
 Hv ht:=fTime i
 rw[←htime,cntAdd,odd_identity,reaches_block]
 om

pL rawH {k:N}(h:3≤k):k≤2*O k:=by
 ob ⟨i,hi,hj⟩:=locB h
 Hv:=(gain_at i k hi hj).1
 om

/-- A prefix reserve pays for later raw steps. -/
theorem density_from_accumulated_count {n k:N}(hstart:T7 n≤k)
  (hbudget:k+60≤40*F n):11*k≤20*O k:=by
 ob ⟨i,hni,hi,hj⟩:=locA hstart
 Hv:=F_mono hni
 Hv:=(gain_at i k hi hj).1
 om

/-- The odd surplus drops by at most five after time three. -/
theorem raw_surplus_drawdown {j k:N}(hj:3≤j)(hjk:j≤k):
  2*O j+k≤2*O k+j+5:=by
 ob ⟨a,ha,hb⟩:=locB hj
 ob ⟨b,hle,hc,hd⟩:=locA (ha.trans hjk)
 Hv:=(gain_at a j ha hb).2
 Hv:=(gain_at b k hc hd).1
 Hv:=F_mono hle
 om

/-- The bound five is attained between prefix lengths 21 and 30. -/
theorem raw_surplus_drawdown_sharp :
  2*O 21+30=2*O 30+21+5:=byK

pL oddsI {a b:N}(hab:a≤b):
  O a≤O b ∧
  O b+a≤O a+b:=by
 ob ⟨d,rfl⟩:=N.exists_eq_add_of_le hab
 induction d with
 |zero=>simp
 |succ d ih=>
   rw[←aAs,oddCount]
   Hv:=modL (CL7^[a+d] 71) (byD:0<2)
   om

pL odd_le (k:N):O k≤k:=by
 simpa [oddCount] using (oddsI (n0L k)).2

pL coverOk {l:List Bool}{m k:N}
  (hm:pWt l=m)(hshort:11*l.length+55≤19*m)
  (hcert:(P7)^[m] 71%2^l.length=parityTaps l%2^l.length)
  (hl:m≤O k)(hh:2*O k≤3*m):
  11*k≤20*O k:=by
 Hv heq:=(parity_certificate_iff l 71).mpr (hm ▸ hcert)
 Hv ho:=cgA pWt heq
 rw[rawWord_weight,hm] at ho
 bc h:k≤l.length
 · om
 Hv hinit:3≤l.length:=by
  Hv:=odd_le l.length;om
 Hv:=raw_surplus_drawdown hinit (byO:l.length≤k)
 om

private def seedTaps (v:N):=v^^^(2^1*v)^^^(2^2*v)^^^(2^6*v)

pL tapIt (m:N):
  (P7)^[m] 71=seedTaps ((P7)^[m] 1):=by
 conv_lhs=>rw[show (71:N)=seedTaps 1 by decide]
 so[seedTaps,pnX,pnSh]

pL tapX (u v:N):
  seedTaps (u^^^v)=seedTaps u^^^seedTaps v:=by
 so[seedTaps,scXor]
 ac_rfl

pL tapSh (t:N):seedTaps (2^t)=2^t*71:=by
 conv_rhs=>rw[show (71:N)=seedTaps 1 by decide]
 so[seedTaps,scXor,m1]
 ac_rfl

pL dropHi {h s a b:N}(hs:h≤s):
  (a^^^(2^s*b))%2^h=a%2^h:=by
 rw[xorM,dv0 ((powD 2 hs).trans
  (dvd_mul_right ..)),xz7]

theorem density_of_sparse_parity_certificates
  (h:∃E:N,∀e≥E, let q:=(2:N)^e
   (∃l:List Bool,pWt l=2*q∧11*l.length+55≤19*(2*q) ∧
    parityTaps l%2^l.length=(71^^^(2^(2*q)*71))%2^l.length) ∧
   (∃l:List Bool,pWt l=3*q∧11*l.length+55≤19*(3*q) ∧
    parityTaps l%2^l.length =
     (71^^^(2^q*71)^^^(2^(3*q)*71)^^^(2^(5*q)*71))%2^l.length)):
  S0102:=by
 ob ⟨E,hE⟩:=h
 rf ⟨4*2^E+3,fun k hk=>?_⟩
 let m:=O k
 Hv hl:k≤2*m:=rawH byO
 ob ⟨_|e,he,hlow,hhigh⟩:=dyad (show 2^(E+1)≤m by rw[ps'];om)
 · om
 let q:=(2:N)^e
 Hv hp:2^(e+1)=2*q:=ps' 2 e
 rw[hp] at hlow
 rw[ps' 2 (e+1),hp] at hhigh
 ob ⟨hw₂,hw₃⟩:=hE e byO
 bc hcase:m<3*q
 · ob ⟨l,hwt,hlen,hw⟩:=hw₂
   ap coverOk hwt hlen _ hlow (by ch 2*m≤_;om)
   rw[←hp,pnDy,hp,dropHi (byO:l.length≤2*(2*q))]
   go hw.symm
 · ob ⟨l,hwt,hlen,hw⟩:=hw₃
   ap coverOk hwt hlen _ (by ch _≤m;om) (by ch 2*m≤_;om)
   rw[tapIt,pnTri]
   so[tapX,tapSh,show seedTaps 1=71 by decide]
   rw[dropHi (byO:l.length≤6*q)]
   go hw.symm

/-! Cancel the lowest monomial after each multiplication by P. -/

/-- Zero by convention at zero. -/
def lowIndex (v:N):N:=
 if h:v=0∨v%2=1 then 0 else lowIndex (v/2)+1
termination_by v
decreasing_by ap N.div_lt_self<;>om

pL loSh (s v:N)(hv:v≠0):
  lowIndex (2^s*v)=s+lowIndex v:=by
 induction s with
 |zero=>simp
 |succ s ih=>
   rw[ps',mAs,lowIndex,
    dite_eq_right (show ¬(2*(2^s*v)=0∨2*(2^s*v)%2=1) by
     Hv:0<2^s*v:=N.mul_pos byP (N.pos_of_ne_zero hv);om),
    (byO:2*(2^s*v)/2=2^s*v),ih]
   om

def cancelLowest (v:N):=P7 v^^^2^(lowIndex v)

pL rawNZ (k:N):CL7^[k] 71≠0:=by
 induction k with
 |zero=>decide
 |succ k ih=>
   rw[itS']
   let v:=CL7^[k] 71
   ch CL7 v≠0
   ch v≠0 at ih
   un CL7
   split<;>rename_i h
   · om
   · rw[←clMul_seven]
     Hv hn:P7 v^^^1≠0:=by
      iN hz
      Hv hm:=modP_clMul_seven v
      rw[xor_eq_zero_iff.mp hz] at hm
      rw[modP_one] at hm;contradiction
     Hv hp:=pPar v
     Hv he:(P7 v^^^1)%2=0:=by rw[mx7];split_ifs<;>om
     om

/-- Even steps leave the residual polynomial unchanged. -/
theorem cancellation_orbit (k:N):
  cancelLowest^[O k] 71=2^k*CL7^[k] 71:=by
 induction k with
 |zero=>rfl
 |succ k ih=>
   let v:=CL7^[k] 71
   Hv hv:=rawNZ k
   ch cancelLowest^[O k] 71=2^k*v at ih
   rw[oddCount,itS' CL7,ps]
   ch cancelLowest^[O k+v%2] 71=2^k*2*CL7 v
   rcases m2e v with he|ho
   · rw[he,az0,ih,CL7,ifL he,mAs,
       (byO:2*(v/2)=v)]
   · Hv hlo:lowIndex v=0:=by rw[lowIndex,dite_eq_left (Or.inr ho)]
     Hv hp:(P7 v^^^1)%2=0:=by rw[mx7,pPar,ho];decide
     rw[ho,itS',ih,cancelLowest,pSh,
      loSh k v hv,hlo,az0,CL7,ifR byO,←clMul_seven,mAs,
      (byO:2*((P7 v^^^1)/2)=P7 v^^^1),scXor,m1]

pL rank_hit (m:N):
  ∃k≥m,O k=m∧(CL7^[k] 71)%2=1:=by
 Hv hex:∃k,m<O (k+1):=⟨2*m+2,by
  Hv:=rawH ((byO:3≤2*m+2+1))
  om⟩
 let k:=N.find hex
 Hv h₁:m<O k+(CL7^[k] 71)%2:=N.find_spec hex
 Hv h₂:O k≤m:=by
  bc hz:k=0
  · rw[hz];go n0L _
  · Hv hh:=N.find_min hex (show k-1<N.find hex by ch k-1<k;om)
    rwa [(byO:k-1+1=k),not_lt] at hh
 Hv h₄:=odd_le k
 Hv:=m2e (CL7^[k] 71)
 go ⟨k,byO,byO,byO⟩

/-- The lowest bit gives the zero-based odd time. -/
theorem lowest_is_odd_time (m:N):
  let k:=lowIndex (cancelLowest^[m] 71)
  m≤k∧O k=m∧(CL7^[k] 71)%2=1:=by
 ob ⟨k,hk,ho,hb⟩:=rank_hit m
 Hv h:=cancellation_orbit k
 rw[ho] at h
 Hv hz:lowIndex (CL7^[k] 71)=0:=by rw[lowIndex,dite_eq_left (Or.inr hb)]
 ds
 rw[h,loSh k _ (rawNZ k),hz,az0]
 go ⟨hk,ho,hb⟩

theorem density_iff_lowest_bit :
  S0102↔∃M:N,∀m≥M,11*lowIndex (cancelLowest^[m] 71)≤20*m:=by
 ct
 · rintro ⟨K,hK⟩
   rf ⟨K,fun m hm=>?_⟩
   ob ⟨hk,ho,_⟩:=lowest_is_odd_time m
   simpa only [ho] using hK _ (hm.trans hk)
 · rintro ⟨M,hM⟩
   rf ⟨2*M+3,fun k hk=>?_⟩
   Hv:=rawH ((byO:3≤k))
   Hv hclock:=hM (O k) byO
   rw[cancellation_orbit,loSh k _ (rawNZ k)] at hclock
   om

theorem density_of_sparse_low_bits
  (h:∃E:N,∀e≥E, let q:=(2:N)^e
   11*lowIndex (cancelLowest^[2*q] 71)+55≤19*(2*q) ∧
   11*lowIndex (cancelLowest^[3*q] 71)+55≤19*(3*q)):S0102:=by
 ob ⟨E,hE⟩:=h
 ap density_of_sparse_parity_certificates
 rf ⟨E,fun e he=>?_⟩
 let q:=(2:N)^e
 Hv make (m:N) (ht:11*lowIndex (cancelLowest^[m] 71)+55≤19*m):
   ∃l:List Bool,pWt l=m∧11*l.length+55≤19*m ∧
   parityTaps l%2^l.length=(P7)^[m] 71%2^l.length:=by
  let k:=lowIndex (cancelLowest^[m] 71)
  let l:=rawWord k 71
  Hv hl:l.length=k:=rawLen k 71
  Hv ho:pWt l=m:=(rawWord_weight k 71).trans (lowest_is_odd_time m).2.1
  rf ⟨l,ho,by rwa [hl],?_⟩
  rw[←ho]
  go ((parity_certificate_iff l 71).mp (by rw[hl])).symm
 ob ⟨h₂,h₃⟩:=hE e he
 ct
 · ob ⟨l,hm,hl,hmask⟩:=make (2*q) h₂
   rf ⟨l,hm,hl,?_⟩
   Hv hp:2^(e+1)=2*q:=ps' 2 e
   rw[←hp,pnDy,hp,dropHi (byO:l.length≤2*(2*q))] at hmask
   go hmask
 · ob ⟨l,hm,hl,hmask⟩:=make (3*q) h₃
   rf ⟨l,hm,hl,?_⟩
   rw[tapIt,pnTri] at hmask
   so[tapX,tapSh,show seedTaps 1=71 by decide] at hmask
   rwa [dropHi (byO:l.length≤6*q)] at hmask

/-- One checkpoint per doubling controls drawdown. -/
theorem density_of_dyadic_prefixes
  (h:∃E:N,∀e≥E,∃j:N,O j=2^e ∧
   13*j+65≤22*2^e):S0102:=by
 ob ⟨E,hE⟩:=h
 rf ⟨2*2^E+3,fun k hk=>?_⟩
 let m:=O k
 Hv hl:k≤2*m:=rawH byO
 Hv hm:2^E≤m:=byO
 ob ⟨e,he,hlo,hhi⟩:=dyad hm
 let q:=(2:N)^e
 Hv hp:2^(e+1)=2*q:=ps' 2 e
 rw[hp] at hhi
 ob ⟨a,ha,hfast⟩:=hE e he
 ob ⟨b,hb,hnext⟩:=hE (e+1) byO
 ch O a=q at ha
 ch 13*a+65≤22*q at hfast
 rw[hp] at hb hnext
 Hv hkb:k≤b:=by
  cx hlt
  Hv hh:=(oddsI hlt.le).1
  ch O b≤m at hh
  om
 Hv hr:=(oddsI hkb).2
 ch O b+k≤m+b at hr
 ch 11*k≤20*m
 bc hak:a≤k
 · Hv hh:=odd_le a
   Hv hd:=raw_surplus_drawdown (byO:3≤a) hak
   ch 2*O a+k≤2*m+a+5 at hd
   bc hcut:13*m≤22*q<;>om
 · om

/-- Only 71 and its q-bit shift contribute at odd rank q. -/
theorem density_of_dyadic_certificates
  (h:∃E:N,∀e≥E, let q:=(2:N)^e
   ∃l:List Bool,pWt l=q∧13*l.length+65≤22*q ∧
   parityTaps l%2^l.length=(71^^^(2^q*71))%2^l.length):S0102:=by
 ob ⟨E,hE⟩:=h
 ap density_of_dyadic_prefixes
 rf ⟨E,fun e he=>?_⟩
 ob ⟨l,hw,hs,hmask⟩:=hE e he
 Hv hc:=(parity_certificate_iff l 71).mpr (by
  rw[hw,pnDy,dropHi (byO:l.length≤2*2^e)]
  go hmask.symm)
 go ⟨l.length,(rawWord_weight l.length 71).symm.trans ((cgA pWt hc).symm.trans hw),hs⟩

theorem density_of_dyadic_low_bits
  (h:∃E:N,∀e≥E, let q:=(2:N)^e
   13*lowIndex (cancelLowest^[q] 71)+65≤22*q):S0102:=by
 ob ⟨E,hE⟩:=h
 go density_of_dyadic_prefixes ⟨E,fun e he=>
  ⟨_,(lowest_is_odd_time (2^e)).2.1,hE e he⟩⟩

theorem low_bit_block_time (n:N):
  lowIndex (cancelLowest^[4*n] 71)+4*F n≤8*n+1:=by
 let t:=lowIndex (cancelLowest^[4*n] 71)
 Hv ho:O t=4*n:=(lowest_is_odd_time (4*n)).2.1
 Hv hb:=odd_identity n
 Hv hle:t≤T7 n:=by
  cx h
  Hv:=(oddsI h.le).1
  om
 Hv hr:=(oddsI hle).2
 Hv ht:=fTime n
 ch t+4*F n≤8*n+1
 om

theorem low_bit_from_short_count (n:N)(hf:4*n+20≤13*F n):
  13*lowIndex (cancelLowest^[4*n] 71)+65≤22*(4*n):=by
 Hv:=low_bit_block_time n
 om

theorem rawWord_eq_iff_mod (n a b:N):
  rawWord n a=rawWord n b↔a%2^n=b%2^n:=by
 let l:=rawWord n a
 Hv hl:l.length=n:=rawLen n a
 Hv cert (v:N):l=rawWord n v ↔
   (P7)^[pWt l] v%2^n=parityTaps l%2^n:=by
  simpa only [hl] using parity_certificate_iff l v
 Hv ha:=(cert a).mp rfl
 ch l=rawWord n b↔_
 rw[cert,←ha,←loEq,←pnX,
  mapDv _ (pn2 _) (pnMod _),loEq]
 go eq_comm

pL rawSW {v n:N}(hv:v<2^n):CL7 v<2^(n+1):=by
 Hv hq:(2:N)^(n+2)=4*2^n:=by rw[pa];ring
 Hv hx:v^^^(2*v)^^^(4*v)^^^1<2^(n+2):=by
  ap xlt
  · ap xlt
    · ap xlt<;>rw[hq]<;>om
    · rw[hq];om
  · go otp byO
 rw[hq] at hx
 rw[CL7,ps']
 split<;>om

pL rawNoRet (p:N)(hp:0<p):CL7^[p] 71≠71:=by
 iN hc
 let B:=(rg p).sup (fun j=>CL7^[j] 71)
 Hv bounded (k:N):CL7^[k] 71≤B:=by
  induction k using N.strong_induction_on with
  | ind k ih=>
    bc hk:k<p
    · go le_sup (s:=rg p) (f:=fun j=>CL7^[j] 71)
        (mr.mpr hk)
    · Hv he:CL7^[k-p] (CL7^[p] 71)=CL7^[k] 71:=by
        rw[←itA,sac byO]
      rw[←he,hc]
      go ih (k-p) byO
 ob ⟨k,hk⟩:=Collatz.P.S0018 B
 go (N.not_lt_of_ge (bounded k)) hk

/-- No nonempty raw parity prefix repeats immediately. -/
theorem no_doubled_raw_prefix (p:N)(hp:0<p):
  rawWord p 71≠rawWord p (CL7^[p] 71):=by
 bc hs:p<15
 · Hv hsmall:∀j:Fin 15,0<j.val →
       rawWord j.val 71≠rawWord j.val (CL7^[j.val] 71):=byK
   go hsmall ⟨p,hs⟩ hp
 · Hv hw (j:N):CL7^[15+j] 71<2^(15+j):=by
     induction j with
     |zero=>decide +kernel
     |succ j ih=>
       rw[←aAs,itS']
       go rawSW ih
   Hv ha:71<2^p:=lt_of_lt_of_le (byD:71<2^7)
    (p2L (byO:7≤p))
   Hv hb:=hw (p-15)
   rw[(byO:15+(p-15)=p)] at hb
   iN he
   Hv:=(rawWord_eq_iff_mod p 71 _).mp he
   rw[mEL ha,mEL hb] at this
   go rawNoRet p hp this.symm

/-- Replace x by x⁴ and multiply by (1+x²)(1+x⁴). -/
def quadrupleSeed (v:N):=clMul 85 (expand4 v)

open Collatz.P.S0102Aux renaming quadrupleSeed → quad

pL quadEv (b:N):quad (2*b)=16*quad b:=by
 rw[quad,expand4_two_mul,show (16:N)=2^4 by decide,mulSh]
 rfl

pL quad_odd (b:N):quad (1+2*b)=85^^^(16*quad b):=by
 rw[←one_xor_two_mul,quad,expand4_xor,clMul_xor_right,
  clMul_expand4_1,←quad,quadEv]

pL quad_step (v:N):
  CL7^[4] (quad v)=quad (CL7 v):=by
 let b:=v/2
 Hv dbl (u:N):CL7 (2*u)=u:=by rw[CL7,ifL byO];om
 rcases m2e v with h|h
 · rw[show v=2*b by dsr[b];om,quadEv,dbl,
     show 16*quad b=2*(2*(2*(2*quad b))) by ring]
   simp[itS,dbl]
 · Hv hc:CL7 (1+2*b)=P7 b^^^3:=by
     rw[CL7,ifR byO,←clMul_seven,←one_xor_two_mul,clMul_xor_right,
      clMul_one_right,clMul_two_mul_right,xr7,div_two_xor,
      show (7^^^1)/2=3 by decide,show 2*P7 b/2=P7 b by om,
      xc7]
   rw[show v=1+2*b by dsr[b];om,hc]
   simpa only [quad,zx7] using
    transition_mod2 0 85 4 0 85 3 85 1360 1285 20485 b
     byK byD byK byK
     byK byD

/-- Repeat each parity symbol four times. -/
theorem quadruple_parity (v i r:N)(hr:r<4):
  (CL7^[4*i+r] (quad v))%2=(CL7^[i] v)%2:=by
 Hv atGroup (t:N):CL7^[4*t] (quad v)=quad (CL7^[t] v):=by
  induction t with
  |zero=>rfl
  |succ t ih=>
    rw[(byO:4*(t+1)=4+4*t),itA,ih,quad_step,
     itS']
 rw[aCo,itA,atGroup]
 let u:=CL7^[i] v
 ch (CL7^[r] (quad u))%2=u%2
 rcases m2e u with h|h
 · Hv hmod:quad u%2^4=0%2^4:=by
     rw[(byO:u=2*(u/2)),quadEv];om
   rw[rawPre 4 _ 0 hmod r hr,h]
   interval_cases r<;>decide
 · Hv hmod:quad u%2^4=85%2^4:=by
     conv_lhs=>rw[(byO:u=1+2*(u/2)),quad_odd,xorM,
      (byO:(16*quad (u/2))%2^4=0),xz7]
   rw[rawPre 4 _ 85 hmod r hr,h]
   interval_cases r<;>decide

/-- Eight evens violate the drawdown bound. -/
theorem quadruple_prefix_absent (j:N):
  rawWord 90 (CL7^[j] 71)≠rawWord 90 (quad 71):=by
 iN he
 Hv hmod:=(rawWord_eq_iff_mod 90 _ _).mp he
 Hv heven (r:N) (hr:r<6):(CL7^[j+84+r] 71)%2=0:=by
  Hv hh:(CL7^[21+r/4] 71)%2=0:=by
   rcases ((byO:r/4=0∨r/4=1)) with h|h<;>rw[h]<;>decide +kernel
  Hv ht:4*(21+r/4)+r%4<90:=byO
  rw[(byO:j+84+r=(4*(21+r/4)+r%4)+j),itA,
   rawPre 90 _ _ hmod _ ht,
   quadruple_parity 71 _ _ (modL _ byD),hh]
 Hv hc (r:N) (hr:r≤6):O (j+84+r)=O (j+84):=by
  induction r with
  |zero=>rfl
  |succ r ih=>rw[←aAs,oddCount,heven r byO,az0,ih byO]
 Hv hd:=raw_surplus_drawdown (byO:3≤j+84) (byO:j+84≤j+84+6)
 rw[hc 6 byD] at hd
 om

/-! Transport the unread tail by two shifts over a dyadic window. -/

pL splitLo (v h:N):
  v%2^h^^^(2^h*(v/2^h))=v:=by
 let z:=v%2^h^^^(2^h*(v/2^h))
 Hv hp:0<(2:N)^h:=byP
 Hv lo:z%2^h=v%2^h:=by
  rw[show z=v%2^h^^^(2^h*(v/2^h)) by rfl,xorM,
   modM,N.mul_mod_right,xz7]
 Hv hi:z/2^h=v/2^h:=by
  Hv hh:=xShr (v%2^h) (2^h*(v/2^h)) h
  simpa only [shrD,del (modL v hp),
   N.mul_div_cancel_left _ hp,zx7] using hh
 ch z=v
 calc
  z=z%2^h+2^h*(z/2^h):=(N.mod_add_div ..).symm
  _=v:=by rw[lo,hi,N.mod_add_div]

private def widenChunk (q v:N)(run:N→N×N):N×N:=
 let width:=2*q+1
 let (low,shorts):=run (v%2^width)
 let high:=v>>>width
 let folded:=high^^^(high <<< q)^^^(high <<< (2*q))
 (low^^^(folded <<< (shorts+1)),shorts)

pL widenOk (e v:N)(run:N→N×N)
  (hrun:∀a,run a=(δ^[2^e] a,σ (2^e) a)):
  widenChunk (2^e) v run=(δ^[2^e] v,σ (2^e) v):=by
 let q:=(2:N)^e
 let width:=2*q+1
 let a:=v%2^width
 let u:=v/2^width
 let s:=σ q a+1
 Hv hc:=feeEq q a
 Hv he:μ q a+s=width:=by dsr[s,width];om
 Hv ht:=move_tail q a s u (by dsr[s];om)
 Hv hv:a^^^(2^width*u)=v:=splitLo v width
 rw[he,hv,pnDy] at ht
 Hv hs:σ q a=σ q v:=
  shMod (k:=width) (by dsr[width];om) (modM ..)
 so[widenChunk,hrun,shrD,N.shiftLeft_eq]
 ap Prod.ext
 · simpa only [q,a,width,u,s,mCo] using ht.symm
 · go hs

private def smallChunk:N→N→N→N×N
 | 0,v,c=>(v,c)
 | n+1,v,c=>
   let d:=v%4
   let a:=v>>>2
   let p:=a^^^(a <<< 1)^^^(a <<< 2)
   if d=0 then smallChunk n (p <<< 1) (c+1)
   else smallChunk n (p^^^d) c

pL smallOk (n v c:N):
  smallChunk n v c=(δ^[n] v,c+σ n v):=by
 induction n generalizing v c with
 |zero=>simp[smallChunk,sh7]
 |succ n ih=>
   so[smallChunk,sh7,itS,dig7,
    clMul_seven,N.shiftLeft_eq,shrD,
    show (2:N)^2=4 by decide,show (2:N)^1=2 by decide]
   split<;>so[ih,mCo _ 2,mCo _ 4,za0]
   congr 1
   om

/-- Return the endpoint and short count. -/
def dyadicBlocks:N→N→N×N
 | 0,v=>(δ v,if v%4=0 then 1 else 0)
 | e+1,v=>
   if e<4 then smallChunk (2^(e+1)) v 0
   else
    let half:=fun a=>widenChunk (2^e) a (dyadicBlocks e)
    let (middle,left):=half v
    let (last,right):=half middle
    (last,left+right)

theorem dyadicBlocks_spec (e v:N):
  dyadicBlocks e v=(δ^[2^e] v,σ (2^e) v):=by
 induction e generalizing v with
 |zero=>simp[dyadicBlocks,sh7]
 |succ e ih=>
   let q:=(2:N)^e
   Hv h (a:N):=widenOk e a _ ih
   bc he:e<4
   · so[dyadicBlocks,he,↓reduceIte,smallOk,za0]
   so[dyadicBlocks,he,↓reduceIte,h]
   Hv hp:(2:N)^(e+1)=q+q:=by dsr[q];rw[ps'];om
   rw[hp,itA,shAdd]

pL dyCnt (e:N):(dyadicBlocks e 4).2=F (2^e):=by
 rw[dyadicBlocks_spec];go shorts4 _

set_option maxRecDepth 2048 in
pL initBand (e:N)(hlo:5≤e)(hhi:e≤13):
  4*2^e+25≤13*F (2^e):=by
 rw[←dyCnt]
 interval_cases e<;>decide +kernel

set_option maxRecDepth 2048 in
pL key8k :
  F (2^13)=2749∧F (2^14)=5449∧F (2^15)=10860∧F (2^16)=21779:=by
 so[←dyCnt]
 decide +kernel

theorem initial_dyadic_low_bits (e:N)(hl:7≤e)(hu:e≤15):
  13*lowIndex (cancelLowest^[2^e] 71)+65≤22*2^e:=by
 let n:=(2:N)^(e-2)
 Hv hq:(2:N)^e=4*n:=by
  ds[n]
  conv_lhs=>rw[(byO:e=2+(e-2)),pa]
  rfl
 Hv hf:=initBand (e-2) byO byO
 ch 4*n+25≤13*F n at hf
 rw[hq]
 go low_bit_from_short_count n byO

def dyadicOddTime (e:N):=lowIndex (cancelLowest^[2^e] 71)

open Collatz.P.S0102Aux renaming dyadicOddTime → D7

/-- Three doublings per group with allowance 512 times 4^b. -/
theorem density_of_dyadic_drift
  (h:∀b r:N,r<3→let e:=15+3*b+r
   D7 (e+1)≤2*D7 e+512*4^b):S0102:=by
 Hv reserve (b:N):let e:=15+3*b
   13*D7 e+23*(512*4^b)+65≤22*2^e:=by
  induction b with
  |zero=>
    Hv ht:=low_bit_block_time 8192
    so[show F 8192=2749 from key8k.1] at ht
    Hv arithmetic (z:N) (hz:z+4*2749≤8*8192+1):
      13*z+23*512+65≤22*(4*8192):=byO
    ds
    so[mul_zero,az0,pow_zero,m1,D7,
     show (2:N)^15=4*8192 by decide]
    go arithmetic _ ht
  |succ b ih=>
    let e:=15+3*b
    Hv h₀:=h b 0 byD
    Hv h₁:=h b 1 byD
    Hv h₂:=h b 2 byD
    ch D7 (e+1)≤2*D7 e+512*4^b at h₀
    ch D7 (e+2)≤2*D7 (e+1)+512*4^b at h₁
    ch D7 (e+3)≤2*D7 (e+2)+512*4^b at h₂
    ch 13*D7 e+23*(512*4^b)+65≤22*2^e at ih
    ds
    rw[show 15+3*(b+1)=e+3 by dsr[e];om,ps' 4 b,pa 2 e 3]
    om
 ap density_of_dyadic_low_bits
 rf ⟨15,fun e he=>?_⟩
 let b:=(e-15)/3
 let a:=15+3*b
 Hv hh:=reserve b
 ch 13*D7 a+23*(512*4^b)+65≤22*2^a at hh
 Hv h₀:=h b 0 byD
 Hv h₁:=h b 1 byD
 ch D7 (a+1)≤2*D7 a+512*4^b at h₀
 ch D7 (a+2)≤2*D7 (a+1)+512*4^b at h₁
 ch 13*D7 e+65≤22*2^e
 rcases (show e=a∨e=a+1∨e=a+2 by dsr[a,b];om) with h|h|h
 · rw[h];om
 · rw[h,ps' 2 a];om
 · rw[h,pa 2 a 2];om

/-- Retain eight blocks to locate the odd symbol. -/
private def pre8:N→N→N×N
 | 0,v=>(v,0)
 | e+1,v=>
   let (middle,left):=dyadicBlocks (e+3) v
   let (last,right):=pre8 e middle
   (last,left+right)

pL pre8_spec (e v:N):
  let m:=(2:N)^(e+3)-8
  pre8 e v=(δ^[m] v,σ m v):=by
 induction e generalizing v with
 |zero=>rfl
 |succ e ih=>
   let q:=(2:N)^(e+3)
   Hv hq:8≤q:=p2L ((byO:3≤e+3))
   Hv hs:2^(e+1+3)-8=q+(q-8):=by
    rw[(byO:e+1+3=(e+3)+1),ps'];ch 2*q-8=_;om
   ds
   so[pre8,dyadicBlocks_spec,ih]
   rw[hs,shAdd]
   rw[aCo q (q-8),itA]

private def snapshot (e:N):N×N:=
 let (v,f):=pre8 e 4
 (v%131072,f)

pL snapOk (e:N):let m:=(2:N)^(e+3)-8
  snapshot e=(β m%131072,F m):=by
 so[snapshot,pre8_spec,orbit4,shorts4]

pL low_iff (k u w:N):
  bw u%2^k=bw w%2^k↔u%2^k=w%2^k:=by
 rw[←loEq,←loEq]
 Hv he:bw u^^^bw w=adjacent (u^^^w):=by
  rw[bw,bw,xor_four,xs7,xz7,adjX]
 rw[he,mapDv _ adj2 adjM2]

pL sample_at {m b:N}
  (hs:β m%131072=bw (2*b)%131072):
  (B7 m).1=.s0∧(B7 m).2%65536=b%65536:=by
 Hv hpack:pack (proj (B7 m))=W m:=by
  rw[B7,proj_step3_iter];rfl
 Hv hw:=(low_iff 17 _ _).mp hs
 rw[←hpack] at hw
 obtain ⟨s,a,hsa⟩:∃s a,B7 m=(s,a):=⟨_,_,rfl⟩
 rw[hsa] at hw ⊢
 cases s<;>so[proj,pkEq,Bool.false_eq_true,↓reduceIte,za0] at hw ⊢
 · ch (2*a)%(2*65536)=(2*b)%(2*65536) at hw
   rw[N.mul_mod_mul_left,N.mul_mod_mul_left] at hw
   go ⟨True.intro,byO⟩
 all_goals ch (1+2*a)%131072=2*b%131072 at hw
 all_goals om

pL liftS0 {a b:N}(h:a%65536=b%65536):
  lift (.s0,a)%2^64=lift (.s0,b)%2^64:=by
 ob ⟨t,ht⟩:=(loEq 16 a b).mpr h
 ap (loEq 64 _ _).mp
 rw[lift,lift,xor_four,xs7,zx7,←clMul_xor_right,
  ←expand4_xor,ht,exp4Sh,mulSh]
 go dvd_mul_right ..

pL sampT (e m d f b r:N)
  (hm:(2:N)^(e+3)-8=m)(hs:snapshot e=(d,f))
  (hd:bw (2*b)%131072=d)(hr:r<64)
  (hc:OC7 (lift (.s0,b)) r=30)(ho:(CL7^[r] (lift (.s0,b)))%2=1):
  lowIndex (cancelLowest^[4*(m+8)] 71)+4*f=3+8*m+r:=by
 Hv he:=snapOk e
 ds at he
 rw[hm,hs,Prod.mk.injEq] at he
 ob ⟨hstate,hpar⟩:=sample_at (he.1.symm.trans hd.symm)
 obtain ⟨s,a,hx⟩:∃s a,B7 m=(s,a):=⟨_,_,rfl⟩
 rw[hx] at hstate hpar
 ch s=.s0 at hstate
 subst s
 Hv hl:=liftS0 hpar
 Hv hraw:=(rawWord_eq_iff_mod r _ _).mpr
  (ModEq.of_dvd (powD 2 hr.le) hl)
 Hv hcnt:=cgA pWt hraw
 rw[rawWord_weight,rawWord_weight,hc] at hcnt
 Hv hp:=rawPre 64 _ _ hl r hr
 rw[ho] at hp
 let k:=T7 m+r
 Hv hcount:O k=4*(m+8):=by
  rw[show k=T7 m+r by rfl,cntAdd,odd_identity,reaches_block]
  so[hx,stateOffset,hcnt,az0]
  om
 Hv hodd:(CL7^[k] 71)%2=1:=by
  rw[show k=r+T7 m by dsr[k];om,itA,reaches_block]
  rw[hx];go hp
 Hv hrun:=cancellation_orbit k
 rw[hcount] at hrun
 Hv hz:lowIndex (CL7^[k] 71)=0:=by rw[lowIndex,dite_eq_left (Or.inr hodd)]
 rw[hrun,loSh k _ (rawNZ k),hz,az0]
 Hv htime:=fTime m
 rw[←he.2] at htime
 ds[k];om

pL atSamp (e m d f b r v:N)
  (hm:(2:N)^(e+3)-8=m)(hs:snapshot e=(d,f))
  (hd:bw (2*b)%131072=d)(hr:r<64)
  (hc:OC7 (lift (.s0,b)) r=30)(ho:(CL7^[r] (lift (.s0,b)))%2=1)
  (hv:v+4*f=3+8*m+r):D7 (e+5)=v:=by
 Hv ht:=sampT e m d f b r hm hs hd hr hc ho
 Hv hq:8≤(2:N)^(e+3):=p2L ((byO:3≤e+3))
 Hv hpow:(2:N)^(e+5)=4*(m+8):=by
  rw[(byO:e+5=(e+3)+2),pa];om
 un D7
 rw[hpow]
 go N.add_right_cancel (ht.trans hv.symm)

set_option maxRecDepth 2048 in
theorem exact_odd_checkpoints :
  D7 15=54537∧D7 16=109277 ∧
  D7 17=218701∧D7 18=437168:=by
 rf ⟨atSamp 10 8184 53288 2746 10227 46 54537 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
  atSamp 11 16376 115428 5445 41169 46 109277 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
  atSamp 12 32760 2640 10857 64743 46 218701 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
  atSamp 13 65528 88484 21778 39857 53 437168 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩<;>decide +kernel

/-- Raw offset for odd index 4(n+1). -/
def rankOffset (s:State)(a:N):N:=
 match s with
 | .s0=>if a%2=1 then 2 else 3
 | .s1=>2
 | .s2=>if a%4=1 then 5 else if a%4=3 then 4 else 1

pL offAt (s:State)(a:N):
  let j:=rankOffset s a
  stateOffset s+OC7 (lift (s,a)) j=2 ∧
  (CL7^[j] (lift (s,a)))%2=1 ∧
  j+2≤len3 (s,a)∧len3 (s,a)≤j+7:=by
 let d:Fin 4:=⟨a%4,modL _ byD⟩
 Hv hc (u:State) (b:Fin 4):let j:=rankOffset u b.val
   stateOffset u+OC7 (lift (u,b.val)) j=2 ∧
   (CL7^[j] (lift (u,b.val)))%2=1∧j<8 ∧
   j+2≤len3 (u,b.val)∧len3 (u,b.val)≤j+7:=by
  cases u<;>revert b<;>decide +kernel
 Hv hj:rankOffset s a=rankOffset s d.val:=by
  ds[d];cases s<;>simp[rankOffset,mDv]
 Hv hl:len3 (s,a)=len3 (s,d.val):=by
  ds[d];cases s<;>simp[len3,mDv]
 ob ⟨hw,ho,hu,hs,ht⟩:=hc s d
 ds
 rw[hj,hl,liftCnt s a _ hu.le,rawPre 8 _ _ (liftB s a) _ hu]
 go ⟨hw,ho,hs,ht⟩

theorem odd_time_from_block (n:N):
  lowIndex (cancelLowest^[4*(n+1)] 71) =
   T7 n+rankOffset (B7 n).1 (B7 n).2:=by
 let j:=rankOffset (B7 n).1 (B7 n).2
 let k:=T7 n+j
 ob ⟨hc,ho,_,_⟩:=offAt (B7 n).1 (B7 n).2
 Hv hcnt:O k=4*(n+1):=by
  ds[k]
  rw[cntAdd,odd_identity,reaches_block]
  ch stateOffset (B7 n).1+OC7 (lift (B7 n)) j=2 at hc
  om
 Hv hodd:(CL7^[k] 71)%2=1:=by
  ds[k];rw[aCo,itA,reaches_block];go ho
 Hv hz:lowIndex (CL7^[k] 71)=0:=by rw[lowIndex,dite_eq_left (Or.inr hodd)]
 Hv horb:=cancellation_orbit k
 rw[hcnt] at horb
 rw[horb,loSh k _ (rawNZ k),hz,az0]

/-- Uniform two- to seven-step correction. -/
theorem odd_time_window (n:N)(hn:0<n):
  let t:=lowIndex (cancelLowest^[4*n] 71)
  t+2≤T7 n∧T7 n≤t+7:=by
 ob ⟨j,rfl⟩:=nec hn.ne'
 ob ⟨_,_,hl,hu⟩:=offAt (B7 j).1 (B7 j).2
 ch rankOffset (B7 j).1 (B7 j).2+2≤len3 (B7 j) at hl
 ch len3 (B7 j)≤rankOffset (B7 j).1 (B7 j).2+7 at hu
 ds
 rw[odd_time_from_block,blockTime]
 om

/-- Doubling error from the short deficit. -/
theorem doubled_time_discrepancy (n:N)(hn:0<n):
  let t:=lowIndex (cancelLowest^[4*n] 71)
  let u:=lowIndex (cancelLowest^[4*(2*n)] 71)
  let first:=F n
  let second:=σ n (β n)
  u+4*second≤2*t+4*first+9∧2*t+4*first≤u+4*second+6:=by
 ob ⟨h₁,h₂⟩:=odd_time_window n hn
 ob ⟨h₃,h₄⟩:=odd_time_window (2*n) byO
 Hv hn₁:=fTime n
 Hv hn₂:=fTime (2*n)
 Hv hc:=shorts_from_71 n n
 rw[(byO:n+n=2*n)] at hc
 ds
 om

theorem dyadic_discrepancy (e:N):
  let n:=(2:N)^e
  let second:=σ n (β n)
  D7 (e+3)+4*second≤2*D7 (e+2)+4*F n+9 ∧
  2*D7 (e+2)+4*F n≤D7 (e+3)+4*second+6:=by
 Hv h:=doubled_time_discrepancy (2^e) byP
 un D7
 rw[show (2:N)^(e+2)=4*2^e by rw[pa];ring,
  show (2:N)^(e+3)=4*(2*2^e) by rw[pa];ring]
 go h

/-- The first three signed doubling errors are exactly 203, 147, -234. -/
theorem exact_first_drifts :
  D7 16=2*D7 15+203∧D7 17=2*D7 16+147 ∧
  D7 18+234=2*D7 17:=by
 ob ⟨a,b,c,d⟩:=exact_odd_checkpoints
 om

pL grpDrift (t:N→N)
  (initial:t 16=2*t 15+203∧t 17=2*t 16+147∧t 18+234=2*t 17)
  (later:∀b r:N,1≤b→ r<3→let e:=13+3*b+r
   t (e+3)≤2*t (e+2)+512*4^b):
  ∀b r:N,r<3→let e:=15+3*b+r
   t (e+1)≤2*t e+512*4^b:=by
 iN b r hr
 bc hb:b=0
 · subst b
   ob ⟨hx,hy,hz⟩:=initial
   rcases ((byO:r=0∨r=1∨r=2)) with h₀|h₁|h₂
   · subst r;ch t 16≤2*t 15+512;om
   · subst r;ch t 17≤2*t 16+512;om
   · subst r;ch t 18≤2*t 17+512;om
 · let e:=13+3*b+r
   ds
   rw[show 15+3*b+r=e+2 by dsr[e];om,show e+2+1=e+3 by om]
   go later b r byO hr

theorem density_of_half_deficits
  (h:∀b r:N,1≤b→ r<3→let n:=(2:N)^(13+3*b+r)
   4*F n+9≤4*σ n (β n)+512*4^b):S0102:=by
 ap density_of_dyadic_drift
 ap grpDrift D7 exact_first_drifts
 iN b r hb hr
 let e:=13+3*b+r
 let n:=(2:N)^e
 Hv combine (u t f s z:N) (ha:u+4*s≤2*t+4*f+9) (hb:4*f+9≤4*s+z):
   u≤2*t+z:=byO
 go combine (D7 (e+3)) (D7 (e+2)) (F n)
  (σ n (β n)) (512*4^b) (dyadic_discrepancy e).1 (h b r hb hr)

pL shRun (n a:N):
  δ^[n] (2^(n+1)*a)=2*(P7)^[n] a ∧
  σ n (2^(n+1)*a)=n:=by
 induction n generalizing a with
 |zero=>simp[sh7]
 |succ n ih=>
   Hv hshift:(2:N)^(n+1+1)*a=4*(2^n*a):=by ring
   Hv hstep:δ (4*(2^n*a))=2^(n+1)*P7 a:=by
    rw[dig7,ifL byO,(byO:4*(2^n*a)/4=2^n*a),
     pSh,ps',mAs]
   rw[hshift,itS,sh7,hstep,ifL byO,
    (ih (P7 a)).1,(ih (P7 a)).2,itS]
   om

pL shadow2 (n a:N):
  let z:=2^^^(2^(2*n+1)*a)
  σ n z=0∧δ^[n] z=2^^^(2*(P7)^[n] a):=by
 Hv ht (m:N):δ^[m] 2=2:=by
  induction m with
  |zero=>rfl
  |succ m ih=>rw[itS',ih];decide +kernel
 Hv hc (m:N):σ m 2=0:=by
  induction m with
  |zero=>rfl
  |succ m ih=>simpa only [sh7,show (2:N)%4≠0 by decide,
      ↓reduceIte,za0,show δ 2=2 by decide +kernel] using ih
 Hv hbits:=feeEq n 2
 rw[hc,za0] at hbits
 Hv he:=move_tail n 2 1 a byD
 rw[hbits,ht] at he
 go ⟨(shMod (k:=2*n) lre
  (dropHi (a:=2) (b:=a) (byO:2*n≤2*n+1))).trans (hc n),he⟩

/-- Three monomials force q shorts, q longs, then a short. -/
theorem three_bit_extremal (e:N):
  let q:=(2:N)^e
  let z:=2^(q+1)*(1^^^2^q^^^2^(2*q))
  σ q z=q∧σ q (δ^[q] z)=0 ∧
  (δ^[2*q] z)%4=0:=by
 let q:=(2:N)^e
 let a:=(P7)^[q] 1
 Hv hq:0<q:=by dsr[q];positivity
 Hv ha:a=1^^^2^q^^^2^(2*q):=by so[a,q,pnDy,m1]
 ds
 rw[←show (P7)^[2^e] 1=1^^^2^(2^e)^^^2^(2*2^e) by go ha]
 ob ⟨ht,hc⟩:=shRun q a
 let b:=1^^^2^(2*q)
 Hv hp:2^(e+1)=2*q:=ps' 2 e
 Hv he:2*(P7)^[q] a=2^^^(2^(2*q+1)*b):=by
  ds[a,b]
  rw[←itA,(byO:q+q=2^(e+1)),pnDy,hp]
  rw[scXor (2*q+1) 1 (2^(2*q))]
  so[m1,tx7,ps' 2 (2*q)]
  rw[(byO:2*(2*q)=2*q+2*q),pa];ac_rfl
 Hv hlong:=shadow2 q b
 Hv hb:b%2=1:=by
  ds[b]
  Hv hp':=ps' 2 (2*q-1)
  rw[(byO:2*q-1+1=2*q)] at hp'
  rw[mx7,hp',ifR byO]
 Hv hpar:=pnMod q b
 Hv hlast:(2^^^(2*(P7)^[q] b))%4=0:=by
  rw[show (4:N)=2^2 by decide,xorM]
  Hv hh:2*(P7)^[q] b%2^2=2:=byO
  rw[hh];decide
 ch σ q (2^(q+1)*a)=q∧_
 rf ⟨hc,?_,?_⟩
 · ch σ q (δ^[q] (2^(q+1)*a))=0
   rw[ht,he];go hlong.1
 · ch (δ^[2*q] (2^(q+1)*a))%4=0
   rw[(byO:2*q=q+q),itA,ht,he,hlong.2];go hlast

/-- Warm up a single monomial. -/
def paddedWord (q:N):=δ^[q] (2^(q+2))

pL padPow (e:N):let q:=(2:N)^e
  paddedWord q=4^^^2^(q+2)^^^2^(2*q+2):=by
 let q:=(2:N)^e
 Hv ht:=(shRun q 2).1
 rw[←ps] at ht
 Hv h (k:N):2*(2^k*2)=2^(k+2):=by rw[pa];ring
 rw[show (P7)^[q] 2=2^^^2^q*2^^^2^(2*q)*2 by go pnDy e 2,
  tx7,tx7,h,h] at ht
 go ht

pL trace2 {n a b p t:N}(ht:0<t)(hd:a^^^b=2^p^^^2^(p+t)):
  (∀j≤n,(δ^[j] a)%4=(δ^[j] b)%4)↔μ n a+2≤p:=by
 let k:=μ n a+2
 rw[digit_prefix_iff,←loEq,hd]
 ch (2^k∣(2^p^^^2^(p+t)))↔k≤p
 ct
 · iN hh
   cx hlt
   Hv hc:=(powD 2 ((byO:p+1≤k))).trans hh
   rw[dvdM,xorM,
    dv0 (powD 2 ((byO:p+1≤p+t))),xz7,
    mEL (N.pow_lt_pow_right (byD:1<2) (lss p))] at hc
   go (N.ne_of_gt byP) hc
 · iN hk
   rw[dvdM,xorM,dv0 (powD 2 hk),
    dv0 (powD 2 ((byO:k≤p+t))),xz7]

pL padD (e:N):let q:=(2:N)^e
  4^^^paddedWord q=2^(q+2)^^^2^(q+2+q):=by
 ds
 rw[padPow,xa7,←xa7 4 4,xs7,zx7,
  (byO:2*2^e+2=2^e+2+2^e)]

pL padChk (e n:N):let q:=(2:N)^e
  2*n≤q+F n↔μ n (paddedWord q)≤q:=by
 Hv hd:=padD e
 ds at hd
 Hv hp:=pos2 e
 Hv ha:=trace2 (n:=n) hp hd
 rw[xc7] at hd
 Hv hb:=trace2 (n:=n) hp hd
 Hv:=bits4 n
 ds
 go ⟨fun h=>by Hv:=hb.mp (fun j hj=>(ha.mpr byO j hj).symm);om,
  fun h=>by Hv:=ha.mp (fun j hj=>(hb.mpr byO j hj).symm);om⟩

/-- Warmup lengths q and 2q test consumption of at most q bits. -/
theorem paired_monomial_trace (e n:N):let q:=(2:N)^e
  (∀j≤n,(δ^[j] (paddedWord q))%4=(δ^[j] (paddedWord (2*q)))%4) ↔
  2*n≤q+F n:=by
 let q:=(2:N)^e
 Hv h:=padD (e+1)
 ds at h
 rw[ps' 2 e] at h
 Hv hd:paddedWord q^^^paddedWord (2*q)=2^(q+2)^^^2^(q+2+3*q):=by
  Hv ha:=padD e
  ds[q] at *
  trans (4^^^paddedWord (2^e))^^^(4^^^paddedWord (2*2^e))
  · rw[←xa7,xr7 4,xs7,zx7]
  rw[ha,h,(byO:2*2^e+2=2^e+2+2^e),
   (byO:2^e+2+2^e+2*2^e=2^e+2+3*2^e)]
  rw[xa7,←xa7 (2^(2^e+2+2^e)),xs7,zx7]
 go (trace2 (n:=n) (by dsr[q];positivity:0<3*q) hd).trans
  (by Hv:=padChk e n;ds[q] at *;om)

theorem density_of_paired_monomials
  (h:∃E:N,∀e≥E, let t:=(2:N)^e
   ∀j≤19*t,(δ^[j] (paddedWord (32*t)))%4 =
    (δ^[j] (paddedWord (64*t)))%4):S0102:=by
 ob ⟨E,hE⟩:=h
 Hv checkpoint (e:N) (he:E≤e):6*2^e≤F (19*2^e):=by
  let t:=(2:N)^e
  Hv hs:=paired_monomial_trace (e+5) (19*t)
  ds at hs
  rw[show (2:N)^(e+5)=32*t by ds[t];rw[pa];ring,
   (byO:2*(32*t)=64*t)] at hs
  Hv hh:=hs.mp (hE e he)
  ch 6*t≤F (19*t)
  om
 let M:=max E 4
 rf density_of_eventual_fastCount ⟨19*2^M,fun i hi=>?_⟩
 ob ⟨e,hge,lo,up⟩:=dyad ((byO:2^M≤ i/19))
 Hv h₁:=checkpoint e ((le_max_left E 4).trans hge)
 Hv h₂:=checkpoint (e+1) (by Hv:=le_max_left E 4;om)
 Hv h₃:16≤(2:N)^e:=p2L ((le_max_right E 4).trans hge)
 rw[ps'] at up h₂
 go interpolate_fastCount ((byO:19*2^e≤ i)) ((byO:i≤19*(2*2^e))) byO

private def count19 (e:N):N:=
 let (v,x):=dyadicBlocks (e+4) 4
 let (w,y):=dyadicBlocks (e+1) v
 x+y+(dyadicBlocks e w).2

pL cnt19 (e:N):count19 e=F (19*2^e):=by
 let t:=(2:N)^e
 rw[←shorts4]
 so[count19,dyadicBlocks_spec]
 rw[show (2:N)^(e+4)=16*t by dsr[t];rw[pa];ring,
  show (2:N)^(e+1)=2*t by go ps' 2 e]
 rw[show 19*2^e=(16*t+2*t)+t by dsr[t];ring,shAdd,shAdd]
 rw[aCo (16*t) (2*t),itA]

set_option maxRecDepth 2048 in
pL early_nineteen:∀e:Fin 12,6*2^e.val≤count19 e.val:=byK

set_option maxRecDepth 2048 in
pL nineteen_twelve:count19 12=25750:=byK

theorem initial_monomial_agreements (e:N)(he:e≤12):let t:=(2:N)^e
  ∀j≤19*t,(δ^[j] (paddedWord (32*t)))%4=(δ^[j] (paddedWord (64*t)))%4:=by
 let t:=(2:N)^e
 Hv hn:6*2^e≤count19 e:=by
  rcases N.lt_or_eq_of_le he with h|rfl
  · go early_nineteen ⟨e,h⟩
  · rw[nineteen_twelve];decide
 rw[cnt19] at hn
 Hv hs:=paired_monomial_trace (e+5) (19*t)
 ds at hs
 rw[show (2:N)^(e+5)=32*t by ds[t];rw[pa];ring,
  (byO:2*(32*t)=64*t)] at hs
 go hs.mpr (by ch 6*t≤F (19*t) at hn;om)

pL padH (q:N):
  0<paddedWord q∧log 2 (paddedWord q)=2*q+2:=by
 let z:=(2:N)^(q+2)
 Hv hs:=(shRun q 2).2
 rw[←ps] at hs
 ch σ q z=q at hs
 Hv cost:=feeEq q z
 Hv hstart:=degFee q z (by dsr[z];positivity)
 ch 0<paddedWord q∧log 2 (paddedWord q)+μ q z=log 2 z+2*q at hstart
 Hv hz:log 2 z=q+2:=N.log_eq_of_pow_le_of_lt_pow lre
  (N.pow_lt_pow_right (byD:1<2) (lss _))
 go ⟨hstart.1,byO⟩

/-- Test a single monomial degree after warmup. -/
theorem monomial_endpoint (e n:N):let q:=(2:N)^e
  2*n≤q+F n↔2^(2*n+q+2)≤δ^[q+n] (2^(q+2)):=by
 let q:=(2:N)^e
 Hv hh:=degFee n _ (padH q).1
 rw[(padH q).2] at hh
 ds
 Hv hp:=padChk e n
 ds at hp
 rw[hp,aCo (2^e) n,itA]
 ch μ n (paddedWord q)≤q↔2^(2*n+q+2)≤δ^[n] (paddedWord q)
 rw[←lgL byD hh.1.ne']
 om

pL monoAt (e:N):let t:=(2:N)^e
  (∀j≤19*t,(δ^[j] (paddedWord (32*t)))%4=(δ^[j] (paddedWord (64*t)))%4) ↔
   2^(70*t+2)≤δ^[51*t] (2^(32*t+2)):=by
 let t:=(2:N)^e
 Hv ha:=paired_monomial_trace (e+5) (19*t)
 Hv hb:=monomial_endpoint (e+5) (19*t)
 ds at ha hb
 Hv hq:(2:N)^(e+5)=32*t:=by dsr[t];rw[pa];ring
 rw[hq,(byO:2*(32*t)=64*t)] at ha
 rw[hq,(byO:2*(19*t)+32*t+2=70*t+2),(byO:32*t+19*t=51*t)] at hb
 go ha.trans hb

theorem density_of_monomial_endpoints
  (h:∃E:N,∀e≥E, let t:=(2:N)^e
   2^(70*t+2)≤δ^[51*t] (2^(32*t+2))):S0102:=by
 ob ⟨E,hE⟩:=h
 go density_of_paired_monomials ⟨E,fun e he=>(monoAt e).mpr (hE e he)⟩

theorem initial_monomial_endpoints (e:N)(he:e≤12):let t:=(2:N)^e
  2^(70*t+2)≤δ^[51*t] (2^(32*t+2)):=
 (monoAt e).mp (initial_monomial_agreements e he)

/-- Double padding makes the excess degree equal the short count. -/
def monomialHeight (n:N):=log 2 (δ^[3*n] (2^(2*n+2)))

theorem monomialHeight_eq (e:N):let n:=(2:N)^e
  monomialHeight n=4*n+2+F n:=by
 let n:=(2:N)^e
 Hv hd:=padD (e+1)
 ds at hd
 rw[ps' 2 e] at hd
 Hv hh:=(trace2 (n:=n) (by positivity:0<2*2^e) hd).mpr
  (by Hv:=bits4 n;un n at *;om)
 Hv hs:=histCnt n _ _ (fun j hj=>hh j hj.le)
 rw[shorts4] at hs
 ch F n=σ n (paddedWord (2*n)) at hs
 Hv ht:=(degFee n _ (padH (2*n)).1).2
 rw[(padH (2*n)).2] at ht
 Hv:=feeEq n (paddedWord (2*n))
 ch monomialHeight n=_
 rw[monomialHeight,(byO:3*n=n+2*n),itA]
 ch log 2 (δ^[n] (paddedWord (2*n)))=4*n+2+F n
 om

theorem density_of_monomial_doublings
  (h:∀b r:N,1≤b→ r<3→let n:=(2:N)^(13+3*b+r)
   8*monomialHeight n+1≤4*monomialHeight (2*n)+512*4^b):S0102:=by
 ap density_of_half_deficits
 iN b r hb hr
 let e:=13+3*b+r
 let n:=(2:N)^e
 Hv ha:=monomialHeight_eq e
 Hv hc:=monomialHeight_eq (e+1)
 ds at hc
 rw[show (2:N)^(e+1)=2*n by go ps' 2 e] at hc
 Hv hs:=shorts_from_71 n n
 rw[(byO:n+n=2*n)] at hs
 Hv hd:=h b r hb hr
 ch monomialHeight n=4*n+2+F n at ha
 ch 8*monomialHeight n+1≤4*monomialHeight (2*n)+512*4^b at hd
 ch 4*F n+9≤4*σ n (β n)+512*4^b
 om

/-- The excess degree starts at 6, 14, 27, ruling out exact doubling. -/
theorem first_monomial_heights :
  log 2 (δ^[51] (2^34))=72∧log 2 (δ^[102] (2^66))=144 ∧
  log 2 (δ^[204] (2^130))=285:=byK

/-- Frobenius squaring over the binary field. -/
def squareBits (v:N):N:=
 if v=0 then 0 else v%2^^^(4*squareBits (v/2))
termination_by v
decreasing_by om

open Collatz.P.S0102Aux renaming squareBits → sqrBits

pL sq_bits (v:N):sqrBits v=v%2^^^(4*sqrBits (v/2)):=by
 bc hv:v=0
 · subst v;simp[sqrBits]
 · conv_lhs=>unfold sqrBits
   rw[ifR hv]

pL sqX (a b:N):sqrBits (a^^^b)=sqrBits a^^^sqrBits b:=by
 induction s:a+b using N.strong_induction_on generalizing a b with
 | ind s ih=>
   bc h:a=0∧b=0
   · ob ⟨rfl,rfl⟩:=h;decide +kernel
   rw[sq_bits (a^^^b),sq_bits a,sq_bits b,div_two_xor,
    ih (a/2+b/2) byO (a/2) (b/2) rfl,four_mul_xor]
   rw[show (a^^^b)%2=a%2^^^(b%2) by ch (a^^^b)%2^1=a%2^1^^^(b%2^1);go xorM,xor_four]

pL sqSh (k v:N):sqrBits (2^k*v)=2^(2*k)*sqrBits v:=by
 induction k with
 |zero=>simp
 |succ k ih=>
   rw[ps' 2 k,mAs,sq_bits (2*(2^k*v)),(byO:2*(2^k*v)%2=0),
    (byO:2*(2^k*v)/2=2^k*v),zx7,ih,(byO:2*(k+1)=2+2*k),pa]
   ring

pL sq_seven (v:N):sqrBits (P7 v)=(P7)^[2] (sqrBits v):=by
 rw[clMul_seven,sqX,sqX,
  show (P7)^[2] (sqrBits v)=sqrBits v^^^4*sqrBits v^^^16*sqrBits v from pnDy 1 _,
  show sqrBits (2*v)=4*sqrBits v from sqSh 1 v,
  show sqrBits (4*v)=16*sqrBits v from sqSh 2 v]

private def sqAdjust (r z:N):=if r%4=2 then 2*z^^^3 else z

pL adjTail (r z k a:N):
  sqAdjust r (z^^^(2^k*a))=sqAdjust r z ^^^
   (2^(k+(if r%4=2 then 1 else 0))*a):=by
 bc h:r%4=2
 · so[sqAdjust,h,↓reduceIte,tx7,ps',mAs]
   ac_rfl
 · simp[sqAdjust,h]

/-- Only digit 2 requires a shift and mask correction. -/
theorem squareBits_two_steps (v:N):δ^[2] (sqrBits v)=
  if v%4=2 then 2*sqrBits (δ v)^^^3 else sqrBits (δ v):=by
 let r:=v%8
 let a:=v/8
 Hv hv:r^^^(2^3*a)=v:=splitLo v 3
 Hv localCase:∀d:Fin 8,δ^[2] (sqrBits d.val)=
    sqAdjust d.val (sqrBits (δ d.val))∧μ 1 d.val≤2 ∧
    μ 2 (sqrBits d.val)+(2*(3-μ 1 d.val)+(if d.val%4=2 then 1 else 0))=6:=by
  decide +kernel
 ob ⟨hl,hb,hw⟩:=localCase ⟨r,modL v byD⟩
 let k:=3-μ 1 r
 let s:=2*k+(if r%4=2 then 1 else 0)
 ch μ 1 r≤2 at hb
 ch μ 2 (sqrBits r)+s=6 at hw
 ch δ^[2] (sqrBits r)=sqAdjust r (sqrBits (δ r)) at hl
 Hv hk:μ 1 r+k=3:=by dsr[k];om
 Hv hs:=move_tail 1 r k a (by dsr[k];om)
 rw[hk,hv] at hs
 ch δ v=δ r^^^(2^k*P7 a) at hs
 Hv hu:sqrBits r^^^(2^6*sqrBits a)=sqrBits v:=by
  conv_rhs=>rw[←hv,sqX,sqSh]
 Hv ht:=move_tail 2 (sqrBits r) s (sqrBits a)
  (by dsr[s,k];split<;>om)
 rw[hw,hu,hl] at ht
 Hv hr:v%4=r%4:=by dsr[r];om
 ch δ^[2] (sqrBits v)=sqAdjust v (sqrBits (δ v))
 rw[show sqAdjust v=sqAdjust r by funext z;so[sqAdjust,hr],
  hs,sqX,sqSh,sq_seven,adjTail]
 go ht

/-! Three quiet columns preserve a nonzero triple, preventing a long four-column overlap. -/

pL quiet3 (v:N)(hn:v%8≠0)
  (h:∀d<3,(v>>>d)%4≠3):Λ v%8≠0:=by
 Hv localRule:∀a:Fin 32,a.val%8≠0 →
   (∀d:Fin 3,(a.val>>>d.val)%4≠3)→Λ a.val%8≠0:=by
  decide +kernel
 rw[←lin5]
 ap localRule ⟨v%32,modL _ byD⟩ (by ds;om)
 iN d
 ds
 rw[shift5 _ _ (by Hv:=d.isLt;om)]
 go h _ d.isLt

pL triple_in (v:N)(h:(v>>>2)%8=7):
  v%8≠0∧Λ v%8≠0:=by
 Hv localRule:∀a:Fin 32,(a.val>>>2)%8=7 →
   a.val%8≠0∧Λ a.val%8≠0:=byK
 rw[←lin5,(byO:v%8=v%32%8)]
 ap localRule ⟨v%32,modL _ byD⟩
 so[shrD,N.reducePow] at h ⊢
 om

pL phProj (k d e:N)(hw:k+1+d+2≤2^e):
  (Λ^[(d+1)*2^e+τ k-τ (k+1+d)] (H7 (k+1+d)).val)>>>d =
   2*(H7 k).val+1:=by
 Hv hb:=wtLe k (d+1) e byO
 rw[(byO:k+(d+1)=k+1+d)] at hb
 Hv hl:=hit_lt.monotone ((byO:k≤k+1+d))
 Hv ha:=((deep_mark_iff k _).mp rfl).1
 Hv hsmall:2*(H7 k).val+1<2^((k+2)+1):=by rw[ps'];om
 Hv hp:=hsmall.trans_le (p2L
  ((byO:k+2+1≤2^e)))
 rw[itShr,projHit,←itA,
  show (d+1)*2^e+τ k-τ (k+1+d)+(τ (k+1+d)-τ k) =
   (d+1)*2^e+0 by om,wtAdd hp]
 rfl

pL failPh (s e n p d j:N)(hpd:p+d=n)(hw:s+(n+1)+2≤2^e)
  (hj:0<j)(hlen:n*2^e+j<τ (s+(n+1))-τ s):
  ((Λ^[(n+1)*2^e+τ s-τ (s+(n+1))+j] (H7 (s+(n+1))).val)>>>d)%4≠3:=by
 let q:=(2:N)^e
 let k:=s+p
 Hv hstart:=wtLe s p e byO
 Hv hend:=wtLe (k+1) d e (by ds[k];om)
 Hv hall:=wtLe s (n+1) e byO
 Hv hind:k+1+d=s+(n+1):=by ds[k];om
 rw[hind] at hend
 Hv hkg:τ (k+1)=τ k+markGap (H7 k):=rfl
 Hv hpq:p*q+d*q=n*q:=by rw[←add_mul,hpd]
 ch τ k≤τ s+p*q at hstart
 ch τ (s+(n+1))≤τ (k+1)+d*q at hend
 ch τ (s+(n+1))≤τ s+(n+1)*q at hall
 rw[N.succ_mul n q] at hall
 ch n*q+j<_ at hlen
 let phase:=τ s+p*q-τ k+j
 Hv ph:0<phase∧phase<markGap (H7 k):=by ds[phase];om
 Hv proj:=phProj k d e byO
 rw[hind] at proj
 Hv hb:=wtLe k (d+1) e byO
 rw[(byO:k+(d+1)=s+(n+1)),N.succ_mul] at hb
 ch τ (s+(n+1))≤τ k+(d*q+q) at hb
 ch ((Λ^[(n+1)*q+τ s-τ (s+(n+1))+j] _ )>>>d)%4≠3
 rw[show (n+1)*q+τ s-τ (s+(n+1))+j =
   phase+((d+1)*2^e+τ k-τ (s+(n+1))) by
    ch _=phase+((d+1)*q+τ k-τ (s+(n+1)))
    rw[N.succ_mul d q,N.succ_mul n q];ds[phase];om,
  itA,itShr,proj]
 go preM ph.1 ph.2

pL strip3 (s e j:N)(hw:s+5≤2^e)
  (hlen:2*2^e+j<τ (s+3)-τ s):
  (Λ^[3*2^e+τ s-τ (s+3)+j] (H7 (s+3)).val)%8≠0:=by
 let u:=Λ^[3*2^e+τ s-τ (s+3)] (H7 (s+3)).val
 Hv hp:u>>>2=2*(H7 s).val+1:=phProj s 2 e hw
 Hv he:=triple_in u (by rw[hp];Hv:=(H7 s).property;om)
 induction j with
 |zero=>go he.1
 |succ j ih=>
   rw[←aAs,itS']
   rcases j with _ | j
   · go he.2
   · ap quiet3 _ (ih byO)
     iN d hd
     go failPh s e 2 (2-d) d (j+1) byO hw byO
      (by ch 2*2^e+(j+1)<τ (s+3)-τ s;om)

theorem four_wait_three_periods (r e:N)(hw:r+6≤2^e):
  τ (r+4)≤τ r+3*2^e+2:=by
 cx h
 let q:=(2:N)^e
 let a:=q+τ r-τ (r+1)
 let v:=Λ^[4*q+τ r-τ (r+4)] (H7 (r+4)).val
 Hv h₁:=wtLe r 1 e byO
 Hv h₃:=wtLe (r+1) 3 e byO
 ch τ (r+1)≤τ r+1*q at h₁
 ch τ (r+4)≤τ (r+1)+3*q at h₃
 ch τ r+3*q+2<τ (r+4) at h
 Hv hv:v%8≠0:=by
  Hv ha:2*q+a<τ (r+4)-τ (r+1):=by dsr[a];om
  Hv hn:=strip3 (r+1) e a hw ha
  ch (Λ^[3*q+τ (r+1)-τ (r+4)+a] (H7 (r+4)).val)%8≠0 at hn
  rw[show 3*q+τ (r+1)-τ (r+4)+a=4*q+τ r-τ (r+4) by
   dsr[a];om] at hn
  go hn
 Hv hquiet (j:N) (hj:j≤1):fourQuiet (Λ^[j] (Λ v)):=by
  iN d hd
  ds[v]
  rw[←itS' Λ (4*q+τ r-τ (r+4)),
   ←itA,aCo j]
  rw[aAs _ 1 j]
  go failPh r e 3 (3-d) d (1+j) byO hw byO
   (by ch 3*q+(1+j)<τ (r+4)-τ r;om)
 Hv hp:v>>>3=2*(H7 r).val+1:=phProj r 3 e hw
 Hv hent:(Λ v>>>3)%2=1:=by
  rw[linSh,hp,linD,mx7,mx7]
  Hv:=(H7 r).property
  split_ifs<;>om
 Hv halt:=four_local (Λ v) (hquiet 0 byD) (hquiet 1 byD) (Or.inl hent)
 Hv hs:Λ v%8=2:=by
  rw[shrD] at hent
  rcases halt with h|h<;>om
 Hv hh:(v>>>3)%4=3:=by rw[hp];Hv:=(H7 r).property;om
 Hv test:∀b:Fin 32,(b.val>>>3)%4=3→Λ b.val%8=2→b.val%8=0:=by
  decide +kernel
 Hv hz:=test ⟨v%32,modL _ byD⟩ (by
  ds;rw[shift5 _ _ byD];go hh) ((lin5 v).trans hs)
 ds at hz
 om

pL grpRet (r e m:N)(hw:r+4*m+2≤2^e):
  τ (r+4*m)≤τ r+(3*2^e+2)*m:=by
 induction m with
 |zero=>simp
 |succ m ih=>
   Hv h:=ih byO
   Hv hf:=four_wait_three_periods (r+4*m) e byO
   rw[(byO:r+4*(m+1)=r+4*m+4),N.mul_succ]
   om

/-- Propagate a fixed saving through dyadic ranks. -/
theorem propagate_dyadic_clock (b C:N)(hb:2≤b)
  (hbase:2*τ (2^b-2)+C≤(2^b)^2+2^b)
  (e:N)(he:b≤e):
  2*τ (2^e-2)+C≤(2^e)^2+2^e:=by
 induction e,he using N.le_induction with
 |base=>go hbase
 |succ e he ih=>
   let q:=(2:N)^e
   Hv hq:4≤q:=p2L (hb.trans he)
   Hv hd:4∣q:=powD 2 (hb.trans he)
   Hv heq:=N.mul_div_cancel' hd
   Hv hp:2^(e+1)=2*q:=ps' 2 e
   Hv hg:=grpRet (q-2) (e+1) (q/4) (by rw[heq,hp];om)
   rw[heq,hp,(byO:q-2+q=2*q-2)] at hg
   ch 2*τ (q-2)+C≤q^2+q at ih
   rw[hp]
   Hv hstep:2*((3*(2*q)+2)*(q/4))=(3*q+1)*q:=by
    calc
     _=(3*q+1)*(4*(q/4)):=by ring
     _=_:=by rw[heq]
   nl[ih,hg,hstep]

pL time_two:τ 2=5:=by
 Hv h₁:F 5=2:=byK
 Hv h₂:(W 5)%4=2:=byK
 ob ⟨r,hr,hc⟩:=nextH 5
 rw[h₁] at hc
 subst r
 cx h
 Hv hf:=F_mono ((byO:6≤τ 2))
 rw[(hitEx 2).2,fastCount,ifL h₂,h₁] at hf
 om

pL bandUp (r e j:N)(hw:r+j+2≤2^e):
  4*τ (r+j)+6≤4*τ r+(3*2^e+2)*j+3*2^e:=by
 let m:=j/4
 let a:=j%4
 let q:=(2:N)^e
 Hv ha:a≤3∧j=4*m+a:=by dsr[m,a];om
 Hv h:=grpRet r e m byO
 Hv hu:=wtLe (r+4*m) a e byO
 rw[(byO:r+4*m+a=r+j)] at hu
 Hv hq:2≤q:=by dsr[q];om
 Hv ht:4*(a*q)+6≤(3*q+2)*a+3*q:=by
  nl[mulR (q-2) ha.1,
   (byO:q=q-2+2),cgA (fun x=>a*x) ((byO:q=q-2+2))]
 Hv heq:(3*q+2)*j=4*((3*q+2)*m)+(3*q+2)*a:=by rw[ha.2];ring
 ch τ (r+4*m)≤τ r+(3*q+2)*m at h
 ch τ (r+j)≤τ (r+4*m)+a*q at hu
 ch 4*τ (r+j)+6≤4*τ r+(3*q+2)*j+3*q
 om

theorem three_period_prefix_clock (i:N):
  16*i+88≤9*(F i+2)^2+26*(F i+2):=by
 ob ⟨r,hi,hr⟩:=nextH i
 rw[hr]
 bc hsmall:r<2
 · Hv h:τ 1<τ 2:=hit_lt byD
   rw[time_two] at h
   interval_cases r
   · rw[show τ 0=0 by rfl] at hi;om
   · om
 ob ⟨e,he,hlo,hhi⟩:=dyad ((byO:2^2≤r+2))
 let q:=(2:N)^e
 rw[ps'] at hhi
 Hv hq:4≤q:=p2L he
 let j:=r+2-q
 Hv hj:r+2=q+j:=by dsr[j];om
 Hv hp:2^(e+1)=2*q:=ps' 2 e
 Hv hs:=propagate_dyadic_clock 2 10 byD (by
  ch 2*τ 2+10≤20;rw[time_two]) e he
 ch 2*τ (q-2)+10≤q^2+q at hs
 Hv hb:=bandUp (q-2) (e+1) j (by rw[hp];om)
 rw[hp,(byO:q-2+j=r)] at hb
 Hv hsq:8*(q^2+3*q*j)+32*q+8*j≤9*(q+j)^2+26*(q+j)+9:=by
  zify
  nlinarith [sq_nonneg ((q:ℤ)-3*j-3)]
 rw[hj]
 nl[hi,hb,hs,hsq]

theorem paired_dyadic_clock (e:N)(he:1≤e):
  let q:=(2:N)^e
  3*τ (q-2)+3*q+2≤2*q^2:=by
 rcases N.eq_or_lt_of_le he with h | h
 · subst e;decide +kernel
 Hv ht:=propagate_dyadic_clock 2 10 byD (by
  ch 2*τ 2+10≤20;rw[time_two]) e h
 ds at ht ⊢
 generalize (2:N)^e=q at ht ⊢
 zify at ht ⊢
 nlinarith [sq_nonneg (2*(q:ℤ)-9)]

theorem paired_prefix_clock (i:N):
  4*(i+F i+2)≤3*(F i+2)^2+1:=by
 bc h:i<64
 · go (show ∀j:Fin 64,4*(j.val+F j.val+2) ≤
     3*(F j.val+2)^2+1 by decide +kernel) ⟨i,h⟩
 Hv hf:10≤F i:=
  (show 10≤F 64 by decide +kernel).trans (F_mono (not_lt.mp h))
 nlinarith [three_period_prefix_clock i]

theorem fastCount_quadratic (i:N):
  i<(F i+1)*(F i+2):=by
 nlinarith [paired_prefix_clock i,n0L (F i)]

theorem fastCount_at_quadratic_time (n:N):n≤F (n*(n+1)):=by
 cx h
 Hv:=N.mul_le_mul ((byO:F (n*(n+1))+1≤n))
  ((byO:F (n*(n+1))+2≤n+1))
 go not_lt.mpr this (fastCount_quadratic _)

theorem fastCount_dyadic_quadratic (i:N):4*i<3*(F i+2)^2:=by
 Hv:=paired_prefix_clock i
 om

theorem four_wait_bound (r e:N)(hw:r+6≤2^e):
  2*(τ (r+4)-τ r)≤6*2^e+r+8:=by
 Hv:=four_wait_three_periods r e hw
 om

theorem four_wait_defect (r e:N)(hw:r+6≤2^e):
  let a:=Λ (2*(H7 r).val+1)
  2*(τ (r+4)-τ r)≤6*2^e+6+lowIndex (a^^^(a>>>2)):=by
 Hv:=four_wait_three_periods r e hw
 ds
 om

theorem four_dyadic_clock (e:N)(he:2≤e):
  let q:=(2:N)^e
  16*τ (q-2)+96≤9*q^2+8*q:=by
 Hv h:=propagate_dyadic_clock 2 10 byD (by
  ch 2*τ 2+10≤20;rw[time_two]) e he
 Hv hq:4≤(2:N)^e:=p2L he
 ds
 nlinarith

theorem four_prefix_clock (i:N):
  8*i≤5*(F i+2)^2+16*(F i+2):=by
 nlinarith [three_period_prefix_clock i]

theorem monomial_endpoint_uniform (e:N):let t:=(2:N)^e
  let d:=log 2 (δ^[51*t] (2^(32*t+2)))
  64*t+2≤d∧128*t≤5*(d+2-64*t)^2:=by
 let t:=(2:N)^e
 let z:=(2:N)^(32*t+2)
 let v:=δ^[48*t] z
 let d:=log 2 (δ^[51*t] z)
 Hv ht:=monomialHeight_eq (e+4)
 ds at ht
 rw[show (2:N)^(e+4)=16*t by dsr[t];rw[pa];ring,monomialHeight,
  (byO:3*(16*t)=48*t),(byO:2*(16*t)=32*t),
  (byO:4*(16*t)=64*t)] at ht
 ch log 2 v=64*t+2+F (16*t) at ht
 Hv hv:0<v:=(degFee (48*t) z (by dsr[z];positivity)).1
 Hv tail:=(degFee (3*t) v hv).2
 Hv cost:=feeEq (3*t) v
 Hv hd:d=log 2 (δ^[3*t] v):=by
  ds[d,v];rw[←itA,(byO:3*t+48*t=51*t)]
 Hv hs:=four_prefix_clock (16*t)
 Hv hlo:64*t+2+F (16*t)≤d:=byO
 Hv hsq:=powL ((byO:F (16*t)+4≤d+2-64*t)) 2
 ch 64*t+2≤d∧128*t≤5*(d+2-64*t)^2
 rf ⟨byO,?_⟩
 nl[hs,hsq,n0L (F (16*t))]

/-- Carry the endpoint through two intervals per doubling. -/
private def bandSweep:N→N→N→N→N×Bool
 | 0,_,_,c=>(c,true)
 | m+1,e,v,c=>
   let q:=2^e
   let (mid,x):=dyadicBlocks e v
   let (last,y):=dyadicBlocks e mid
   let (total,ok):=bandSweep m (e+1) last (c+x+y)
   (total,decide (12*q+6≤13*c+4*(c+x)) &&
    decide (16*q+6≤13*(c+x)+4*(c+x+y)) && ok)

pL interp17 {a i b:N}(hi:a≤ i)(hj:i≤b)
  (h:4*b+6≤13*F a+4*F b):
  4*i+6≤17*F i:=by
 Hv hleft:=F_mono hi
 Hv hright:=F_lip i (b-i)
 rw[(byO:i+(b-i)=b)] at hright
 om

pL sweep_ok (m e c:N)
  (h:bandSweep m e (β (2*2^e)) (F (2*2^e))=(c,true)):
  F (2*2^(e+m))=c ∧
  ∀i,2*2^e≤ i→i<2*2^(e+m)→4*i+6≤17*F i:=by
 induction m generalizing e with
 |zero=>go ⟨(Prod.mk.inj h).1,fun i ha hb=>by rw[az0] at hb;om⟩
 |succ m ih=>
   let q:=(2:N)^e
   Hv hval (j:N):dyadicBlocks e (β j) =
     (β (j+q),σ q (β j)):=by
    rw[dyadicBlocks_spec,orbit4,orbit4,aCo j q,
     itA]
   Hv hs (j:N):F j+σ q (β j)=F (j+q):=by
    rw[aCo];go shorts_from_71 q j
   Hv h₂:2*2^e+q=3*q:=by ch 2*q+q=3*q;om
   Hv h₃:3*q+q=2*2^(e+1):=by rw[ps' 2 e];dsr[q];om
   so[bandSweep,hval,hs,h₂,h₃] at h
   generalize hnext:bandSweep m (e+1) (β (2*2^(e+1)))
    (F (2*2^(e+1)))=z at h
   ob ⟨z,ok⟩:=z
   so[Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq] at h
   ob ⟨hz,⟨ha,hb⟩,hok⟩:=h
   subst z ok
   ob ⟨hc,ht⟩:=ih (e+1) hnext
   rw[(byO:e+m.succ=e+1+m)]
   rf ⟨hc,fun i hlo hhi=>?_⟩
   bc hm:i≤3*q
   · ap interp17 hlo hm
     ch 12*q+6≤_ at ha
     om
   bc hu:i≤2*2^(e+1)
   · ap interp17 ((byO:3*q≤ i)) hu
     ch 16*q+6≤_ at hb
     om
   go ht i byO hhi

private def runSweep (m e:N):N×Bool:=
 let (v,c):=dyadicBlocks (e+1) 4
 bandSweep m e v c

pL runEq (m e:N):
  runSweep m e=bandSweep m e (β (2*2^e)) (F (2*2^e)):=by
 so[runSweep,dyadicBlocks_spec,ps' 2 e,orbit4,shorts4]

set_option maxRecDepth 2048 in
pL sweep_certificate:runSweep 13 5=(174129,true):=byK

pL sweep_result :
  F 524288=174129∧∀i,64≤ i→i<524288→4*i+6≤17*F i:=
 sweep_ok 13 5 174129 ((runEq 13 5).symm.trans sweep_certificate)

private def first17:N→N→N→N→Bool
 | 0,_,_,_=>true
 | len+1,n,k,c=>
     decide (17*k≤30*c) && first17 len (CL7 n) (k+1) (c+n%2)

pL ok17 (len k:N)
  (h:first17 len (CL7^[k] 71) k (O k)=true):
  ∀j,k≤j→j<k+len→17*j≤30*O j:=by
 induction len generalizing k with
 |zero=>om
 |succ len ih=>
   so[first17,Bool.and_eq_true,decide_eq_true_eq] at h
   iN j hlo hhi
   bc he:j=k
   · simpa [he] using h.1
   · ap ih (k+1) _ j byO byO
     simpa only [itS',oddCount] using h.2

set_option maxRecDepth 2048 in
pL early17 {k:N}(hk:3≤k)(hu:k<522):
  17*k≤30*O k:=
 ok17 519 3 byK k hk hu

pL lastSh {k:N}(hk:3≤k):
  ∃i,k+4*F i≤8*i+10∧k+4*F i≤2*O k:=by
 ob ⟨i,hi,hj⟩:=locB hk
 Hv ht:=fTime i
 rf ⟨i,?_,(gain_at i k hi hj).1⟩
 Hv:=stLen (B7 i)
 rw[blockTime] at hj
 om

theorem density_of_run {n c k:N}(h:F n=c∧∀i,64≤ i→i<n→4*i+6≤17*F i)
  (hk:3≤k):(k≤30*c→17*k≤30*O k)∧(k≤40*c→11*k≤20*O k):=by
 bc he:k<522
 · Hv:=early17 hk he;om
 ob ⟨i,ht,hc⟩:=lastSh hk
 bc hi:i<n
 · Hv:=h.2 i byO hi;om
 Hv hm:=F_mono ((byO:n≤ i))
 rw[h.1] at hm
 om

/-- Minimum 17/30 at length 30. -/
theorem sharp_finite_density :
  O 30=17 ∧
  ∀k,3≤k→k≤1302540→17*k≤30*O k:=
 ⟨byK,fun _ hk hu=>(density_of_run sweep_result hk).1 byO⟩

theorem density_through_6965160 {k:N}(h:3≤k):
  (k≤5223870→17*k≤30*O k)∧(k≤6965160→11*k≤20*O k):=
 density_of_run sweep_result h

theorem density_through_3487520 {k:N}(h:3≤k)(u:k≤3487520):
  11*k≤20*O k:=(density_of_run sweep_result h).2 byO

theorem density_through_1736720 {k:N}(hk:3≤k)(hu:k≤1736720):
  11*k≤20*O k:=density_through_3487520 hk byO

theorem initial_density {k:N}(hk:3≤k)(hmax:k≤109900):
  11*k≤20*O k:=density_through_1736720 hk byO

theorem density_through_871100 {k:N}(hk:3≤k)(hend:k≤871100):
  11*k≤20*O k:=density_through_1736720 hk byO

theorem density_through_1029940 {k:N}(hk:3≤k)(hend:k≤1029940):
  11*k≤20*O k:=density_through_1736720 hk byO

/-! A short deficit forces low-bit collisions. -/

/-- Multiplicity of a residue. -/
def lowVisits (w N a:ℕ):ℕ:=
 ((rg N).filter fun j=>β j%2^w=a).card

/-- Ordered equal-residue pairs, including the diagonal. -/
def lowCollisions (w N:ℕ):ℕ:=∑a∈rg (2^w),(lowVisits w N a)^2

pL histEq (w N:ℕ)(f:ℕ→ℕ)
  (hf:∀v,f (v%2^w)=f v):
  (∑a∈rg (2^w),lowVisits w N a*f a) =
   ∑j∈rg N,f (β j):=by
 so[lowVisits,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
 rw[sum_comm]
 ap sum_congr rfl
 iN j _
 rw[sum_ite_eq,ifL (mr.mpr (modL _ byP)),hf]

pL cubeSc (k j:N)(f:N→N)
  (hf:∀a b,a%2^k=b%2^k→f a=f b):
  cube (k+j) f=2^j*cube k f:=by
 induction j with
 |zero=>simp
 |succ j ih=>
   rw[←aAs,cubeRep,ih,ps',mAs]
   iN a
   ap hf
   rw[pa,N.mul_add_mod_self_left]

pL cubeBlk (n:N)(f:N→N)
  (hf:∀a b,a%2^(2*n)=b%2^(2*n)→f a=f b):
  4*cube (2*n) f=fiber n 0 f+fiber n 1 f+fiber n 2 f+fiber n 3 f:=by
 Hv ht:cube (2*n+1+1) f=4*cube (2*n) f:=cubeSc _ 2 f hf
 rw[←ht,cubeDiv (2*n+1),cubeDiv (2*n),cubeDiv (2*n)]
 un fiber
 so[mul_add,←mAs,N.reduceMul,m1,aAs,
  N.reduceAdd,az0]
 ac_rfl

pL wtBnd (n:N):
  6^n*cube (2*n) (wt n)≤12*41^n:=by
 let f:=wt n
 let k:=2*n
 Hv ha:4*cube k f=moment n 0+moment n 1+moment n 2+moment n 3:=
  cubeBlk n f (fun _ _=>wt_mod lre)
 Hv h:=mom_le n
 Hv h₀:=h.1
 Hv h₁:=h.2 1 byD byD
 Hv h₂:=h.2 2 byD byD
 Hv h₃:=h.2 3 byD byD
 ch 6^n*cube k f≤12*41^n
 Hv he:=cgA (fun x=>6^n*x) ha
 nl[he,h₀,h₁,h₂,h₃,n0L (41^n)]

private def localDeficit (t v:N):=4*t+1-σ (22*t) v

pL defSq (m:N):(m+1)^2≤3*2^m:=by
 induction m with
 |zero=>decide
 |succ m ih=>
   bc h:m<2
   · interval_cases m<;>decide
   rw[ps' 2 m]
   nlinarith [(byO:2≤m)]

pL defWt (t v:N):
  2^(18*t)*(localDeficit t v)^2≤3*wt (22*t) v:=by
 let c:=σ (22*t) v
 bc h:c≤4*t
 · Hv hd:localDeficit t v=4*t-c+1:=by un localDeficit;dsr[c] at *;om
   rw[hd,wt]
   ch _≤3*2^(22*t-c)
   rw[(byO:22*t-c=18*t+(4*t-c)),pa,mul_left_comm 3]
   go mulL _ (defSq _)
 · Hv hd:localDeficit t v=0:=by un localDeficit;dsr[c] at *;om
   rw[hd];simp

/-- Second moment on the finite cube. -/
theorem deficit_square_sum (t:N):
  (∑v∈rg (2^(44*t)),(localDeficit t v)^2)≤36*2^(43*t):=by
 let n:=22*t
 let A:=(6:N)^n*2^(18*t)
 let S:=∑v∈rg (2^(44*t)),(localDeficit t v)^2
 Hv hb:A*S≤36*41^n:=by
  Hv hi:2^(18*t)*S≤3*cube (2*n) (wt n):=by
   ds[S,cube]
   rw[show 2*n=44*t by dsr[n];om,mul_sum,mul_sum]
   ap sls
   iN v _
   go defWt t v
  calc
   A*S=6^n*(2^(18*t)*S):=by rw[←mAs]
   _≤6^n*(3*cube (2*n) (wt n)):=mulL _ hi
   _=3*(6^n*cube (2*n) (wt n)):=by ring
   _≤3*(12*41^n):=mulL _ (wtBnd n)
   _=36*41^n:=by ring
 Hv num:(41:N)^22≤6^22*2^18*2^43:=byK
 Hv hh:=powL num t
 rw[mul_pow,mul_pow,←pm,←pm,←pm,←pm] at hh
 ch 41^n≤A*2^(43*t) at hh
 ap canM _ (show 0<A by dsr[A];positivity)
 go hb.trans ((mulL 36 hh).trans_eq (by ring))

pL totDef (t N:ℕ)
  (h:2^(43*t+8)*lowCollisions (44*t) N≤N^2):
  8*(∑j∈rg N,localDeficit t (β j))≤3*N:=by
 Hv hf (v:ℕ):localDeficit t (v%2^(44*t))=localDeficit t v:=by
  un localDeficit
  rw[shMod (k:=44*t) (byO:2*(22*t)≤44*t) (modM ..)]
 rw[←histEq (44*t) N _ hf]
 Hv hc:=sum_mul_sq_le_sq_mul_sq (rg (2^(44*t)))
  (lowVisits (44*t) N) (localDeficit t)
 Hv hh:=hc.trans (mulL _ (deficit_square_sum t))
 let z:=∑a∈rg (2^(44*t)),lowVisits (44*t) N a*localDeficit t a
 ch z^2≤lowCollisions (44*t) N*(36*2^(43*t)) at hh
 rw[pa] at h
 ap Nat.mul_self_le_mul_self_iff.mp
 ch (8*z)*(8*z)≤3*N*(3*N)
 nl[h,hh]

/-- Overlapping windows cost at most m² at the boundary. -/
private lemma sliding (m i:N):
  (∑j∈rg i,σ m (β j))≤m*(F i+m):=by
 Hv hsum:(∑j∈rg i,σ m (β j)) +
   (∑j∈rg i,F j)=∑j∈rg i,F (j+m):=by
  rw[←sad];simp_rw[shorts_from_71]
 Hv h₁:=sum_range_add F i m
 Hv h₂:=sum_range_add F m i
 rw[aCo m i] at h₂
 simp_rw[aCo m] at h₂
 Hv htop:(∑j∈rg m,F (i+j))≤m*(F i+m):=by
  calc
   _≤∑_j∈rg m,(F i+m):=by
    ap sls
    iN j hj
    Hv:=mr.mp hj
    Hv:=F_lip i j
    om
   _=_:=by simp
 om

theorem lowCollisions_pairs (w N:ℕ):
  lowCollisions w N=∑i∈rg N,
   ((rg N).filter fun j=>β j%2^w=β i%2^w).card:=by
 let f:=fun v=>lowVisits w N (v%2^w)
 Hv he:=histEq w N f (fun v=>by simp[f])
 ch _=∑j∈rg N,f (β j)
 rw[←he]
 ap sum_congr rfl
 iN a ha
 ds[f]
 rw[mEL (mr.mp ha),sq]

pL colAnti {a b:ℕ}(hab:a≤b)(N:ℕ):
  lowCollisions b N≤lowCollisions a N:=by
 rw[lowCollisions_pairs,lowCollisions_pairs]
 ap sls
 iN i _
 ap clc
 iN j hj
 ob ⟨hj,h⟩:=mf.mp hj
 go mf.mpr ⟨hj,ModEq.of_dvd (powD 2 hab) h⟩

theorem fastCount_of_few_collisions (t N i:ℕ)(ht:0<t)
  (hlo:N≤2*i)(hhi:i≤N)(hsize:4*((22*t)^2+6*t)≤ i)
  (hc:2^(43*t+8)*lowCollisions (44*t) N≤N^2):
  2*i+3≤11*F i:=by
 Hv hd:=totDef t N hc
 Hv hl:(∑j∈rg i,localDeficit t (β j)) ≤
   ∑j∈rg N,localDeficit t (β j):=
  sum_le_sum_of_subset_of_nonneg (range_mono hhi) (by intros;om)
 Hv htally:i*(4*t+1)≤(∑j∈rg i,localDeficit t (β j)) +
   ∑j∈rg i,σ (22*t) (β j):=by
  rw[←sad]
  calc
   _=∑_j∈rg i,(4*t+1):=by simp
   _≤_:=by
    ap sls
    iN j _
    un localDeficit
    om
 Hv hsl:=sliding (22*t) i
 Hv hbudget:4*(i*(4*t+1))≤3*i+4*(22*t*(F i+22*t)):=byO
 ap canM _ ht
 nl[hbudget,hsize]

/-- One fixed width suffices at all large scales. -/
theorem density_of_fixed_collisions
  (h:∃t E:N,0<t∧∀e≥E,
   2^(43*t+8)*lowCollisions (44*t) (2^e)≤(2^e)^2):S0102:=by
 ob ⟨t,E,ht,hE⟩:=h
 ap by_margin
 rf ⟨2^E+4*((22*t)^2+6*t),fun i hi=>?_⟩
 ob ⟨e,hge,hlo,hhi⟩:=dyad ((byO:2^E≤ i))
 Hv:=pos2 E
 Hv he:=hge.trans (N.le_succ e)
 go fastCount_of_few_collisions t (2^(e+1)) i ht (by rw[ps'];om)
  hhi.le byO (hE _ he)

pL quadFit (e:N)(he:32≤e):
  8*((22*e)^2+6*e)≤2^e:=by
 induction e,he using N.le_induction with
 |base=>decide
 |succ e he ih=>
   rw[ps' 2 e]
   nlinarith [show 32≤e from he]

/-- Quasi-linear collision counts suffice. -/
theorem density_of_low_collisions
  (h:∃B E:N,∀e≥E,lowCollisions e (2^e)≤2^(e+e/45+B)):S0102:=by
 ob ⟨B,E,hE⟩:=h
 let M:=max E (2000*(B+51))
 ap by_margin
 rf ⟨2^M,fun i hi=>?_⟩
 ob ⟨d,hd,hlo,hhi⟩:=dyad hi
 let e:=d+1
 Hv he:M≤e:=hd.trans (N.le_succ d)
 Hv hlarge:=(le_max_right E (2000*(B+51))).trans he
 Hv hhalf:2^e≤2*i:=by ds[e];rw[ps'];om
 let t:=(e+43)/44
 Hv ht:0<t∧e≤44*t∧t≤e∧43*t+8+(e+e/45+B)≤e*2:=by ds[t];om
 Hv hsize:4*((22*t)^2+6*t)≤ i:=by
  Hv hh:=quadFit e byO
  Hv:=powL ((byO:22*t≤22*e)) 2
  om
 rf fastCount_of_few_collisions t (2^e) i ht.1 hhalf hhi.le hsize ?_
 Hv hc:=(colAnti ht.2.1 (2^e)).trans (hE e ((le_max_left ..).trans he))
 ap (mulL (2^(43*t+8)) hc).trans
 rw[←pa,←pm]
 go p2L ht.2.2.2

theorem many_low_collisions_of_failure (h:¬ S0102)(B E:N):
  ∃e≥E,2^(e+e/45+B)<lowCollisions e (2^e):=by
 cx hs
 go h (density_of_low_collisions ⟨B,E,hs⟩)

pL manyVis (e B:N)
  (h:2^(e+e/45+B)<lowCollisions e (2^e)):
  ∃a<2^e,2^(e/45+B)<lowVisits e (2^e) a:=by
 cx hs
 ap (not_le.mpr h)
 rw[lowCollisions_pairs]
 calc
  _≤∑_i∈rg (2^e),2^(e/45+B):=by
   ap sls
   iN i _
   go hs _ (modL _ byP)
  _=_:=by rw[sum_const,cr,smul_eq_mul,←pa,aAs]

pL copy_at {e i j:N}(hp:β i%2^e=β j%2^e)
  (d:N)(hd:d<e/2):β (i+d)%4=β (j+d)%4:=by
 Hv hc:=feeEq d (β i)
 Hv hm:=(digit_prefix_iff d (β i) (β j)).mpr
  (ModEq.of_dvd (powD 2 (byO:μ d (β i)+2≤e)) hp)
 Hv hstep (x:N):β (x+d)=δ^[d] (β x):=by
  rw[orbit4,orbit4,aCo,itA]
 rw[hstep,hstep]
 go hm d lre

/-- Overlapping copies with equal low bits. -/
theorem repeated_string_of_failure (h:¬ S0102)(B E:N):
  ∃e≥E,∃A:Finset N,A⊆rg (2^e)∧2^(e/45+B)<A.card ∧
   ∀i∈A,∀j∈A,β i%2^e=β j%2^e ∧
    ∀d<e/2,β (i+d)%4=β (j+d)%4:=by
 ob ⟨e,he,hc⟩:=many_low_collisions_of_failure h B E
 ob ⟨a,_,ha⟩:=manyVis e B hc
 let A:=(rg (2^e)).filter fun j=>β j%2^e=a
 rf ⟨e,he,A,filter_subset _ _,ha,?_⟩
 iN i hi j hj
 Hv hp:β i%2^e=β j%2^e:=
  (mf.mp hi).2.trans (mf.mp hj).2.symm
 go ⟨hp,copy_at hp⟩

private def sqSum (n d:N):=fiber n d (fun v=>σ n v^2)

pL ss_zero (n:N):
  sqSum (n+1) 0=2*(sqSum n 0+sqSum n 2) +
   4*(totalS n 0+totalS n 2)+4^(n+1):=by
 Hv hs:∀a b:N,a%2^(2*n)=b%2^(2*n) →
   σ n a^2=σ n b^2:=
  fun _ _ h=>cgA (·^2) (shMod lre h)
 un sqSum totalS
 rw[←sumSh n _ hs,show 4*(fiber n 0 (σ n)+fiber n 2 (σ n)) =
  2*(2*(fiber n 0 (σ n)+fiber n 2 (σ n))) by ring,
  ←sumSh n (σ n) (fun _ _=>shMod lre)]
 Hv he:4^(n+1)=∑_i∈rg (2^(2*(n+1))),(1:N):=by
  rw[pm];simp
 un fiber cube
 rw[he,mul_sum,←sad,←sad]
 ap sum_congr rfl
 iN a _
 so[sh7,az0,N.mul_mod_right,↓reduceIte]
 ring

pL ss_long (n d:N)(hd:0<d)(hf:d<4):
  sqSum (n+1) d=sqSum n 0+sqSum n 1+
   sqSum n 2+sqSum n 3:=by
 un sqSum
 rw[←sumLg n d hd hf _ (fun _ _ h=>cgA (·^2) (shMod lre h))]
 un fiber
 ap cgA (cube _)
 funext a
 ch σ (n+1) (4*a+d)^2=σ n (δ (4*a+d))^2
 rw[sh7,ifR (byO:(4*a+d)%4≠0),za0]

pL sqExact (n:N):
  81*sqSum n 0+96*n+24=(9*n^2+78*n+24)*4^n ∧
  ∀d,0<d→d<4 →
   81*sqSum n d+36*4^n=(9*n^2+6*n)*4^n+48*n+36:=by
 induction n with
 |zero=>simp[sqSum,fiber,cube,sh7]
 |succ n ih=>
   Hv h₀:=ih.1
   Hv h₁:=ih.2 1 byD byD
   Hv h₂:=ih.2 2 byD byD
   Hv h₃:=ih.2 3 byD byD
   ct
   · rw[ss_zero,ps' 4 n]
     nl[h₀,h₂,(totEq n).1,(totEq n).2 2 byD byD]
   · iN d hd hf
     rw[ss_long n d hd hf,ps' 4 n]
     nl[h₀,h₁,h₂,h₃]

private def deviation (m v:N):=(m-3*σ m v)+(3*σ m v-m)

pL dev_eq (n v:N):
  deviation n v^2+6*n*σ n v=n^2+9*σ n v^2:=by
 let c:=σ n v
 ch (n-3*c+(3*c-n))^2+6*n*c=n^2+9*c^2
 rcases le_total n (3*c) with h|h
 · rw[N.sub_eq_zero_of_le h,za0]
   Hv he:3*c-n+n=3*c:=byO
   nlinarith [cgA (·^2) he,cgA (fun z=>z*n) he]
 · rw[N.sub_eq_zero_of_le h,az0]
   Hv he:n-3*c+3*c=n:=byO
   nlinarith [cgA (·^2) he,cgA (fun z=>z*c) he]

/-- Exact mean square of the centered short count. -/
theorem exact_square_deviation (n:N):
  9*(∑v∈rg (2^(2*n)),deviation n v^2)+21*4^n =
   30*n*4^n+6*n+21:=by
 Hv hm:=cubeBlk n (σ n) (fun _ _=>shMod lre)
 Hv hq:=cubeBlk n (fun v=>σ n v^2)
  (fun _ _ h=>cgA (·^2) (shMod lre h))
 ch _=totalS n 0+totalS n 1+totalS n 2+totalS n 3 at hm
 ch _=sqSum n 0+sqSum n 1+sqSum n 2+sqSum n 3 at hq
 Hv hm':36*cube (2*n) (σ n)+4*4^n=12*n*4^n+4:=by
  ob ⟨h₀,h⟩:=totEq n
  nl[hm,h₀,h 1 byD byD,h 2 byD byD,
   h 3 byD byD]
 Hv hq':324*cube (2*n) (fun v=>σ n v^2)+84*4^n =
   (36*n^2+96*n)*4^n+48*n+84:=by
  ob ⟨h₀,h⟩:=sqExact n
  nl[hq,h₀,h 1 byD byD,h 2 byD byD,
   h 3 byD byD]
 Hv hh:=sum_congr (s₁:=rg (2^(2*n))) rfl
  (fun v _=>dev_eq n v)
 rw[sad,sad,←mul_sum,
  ←mul_sum,sum_const,cr,smul_eq_mul,
  show (2:N)^(2*n)=4^n by rw[pm];rfl] at hh
 so[cube,show (2:N)^(2*n)=4^n by rw[pm];rfl] at hm' hq' ⊢
 nl[hh,hq',cgA (fun z=>z*n) hm']

pL dev_bound (n w:N)(hw:2*n≤w):
  cube w (fun v=>deviation n v^2)≤4*n*2^w:=by
 induction w,hw using N.le_induction with
 |base=>
   Hv h:=exact_square_deviation n
   Hv le:n<4^n:=N.lt_of_lt_of_le lt2
    (powL (byD:2≤4) n)
   un cube
   so[show (2:N)^(2*n)=4^n by rw[pm];rfl] at h ⊢
   nl[h,le,show 0<(4:N)^n by positivity,n0L (n*4^n)]
 |succ w hw ih=>
   Hv hr (a:N):deviation n (2^w+a)^2=deviation n a^2:=by
    Hv hm:(2^w+a)%2^w=a%2^w:=by rw[N.add_mod,N.mod_self,za0,modM]
    un deviation
    rw[shMod hw hm]
   rw[cubeRep w _ hr,ps' 2 w]
   nl[ih]

/-- Distinct low residues. -/
def lowWords (w i:N):Finset N:=
 (rg i).image (fun j=>β j%2^w)

pL lowSub (w i:N):lowWords w i⊆rg (2^w):=by
 iN a ha
 ob ⟨j,_,rfl⟩:=mIm.mp ha
 go mr.mpr (modL _ byP)

pL rep_sum (w i n:N)(hw:2*n≤w):
  (∑a∈lowWords w i,σ n a)≤n*(F i+n):=by
 Hv hf (v:N):σ n (v%2^w)=σ n v:=shMod hw (modM ..)
 ap le_trans _ (sliding n i)
 rw[←histEq w i _ hf]
 ap le_trans _ (sum_le_sum_of_subset (lowSub w i))
 ap sls
 iN a ha
 ob ⟨j,hj,h⟩:=mIm.mp ha
 Hv ho:0<lowVisits w i a:=card_pos.mpr ⟨j,mf.mpr ⟨hj,h⟩⟩
 go N.le_mul_of_pos_left _ ho

theorem support_inequality (w i n:N)(hw:2*n≤w):
  (n*(lowWords w i).card-3*(n*(F i+n)))^2≤ i*(4*n*2^w):=by
 let A:=lowWords w i
 Hv hA:A.card≤ i:=(card_image_le (s:=rg i)
  (f:=fun j=>β j%2^w)).trans_eq (cr i)
 Hv hh:n*A.card≤(∑a∈A,deviation n a)+3*(∑a∈A,σ n a):=by
  rw[mul_sum,←sad]
  calc
   _=∑_a∈A,n:=by simp[mCo]
   _≤_:=sls (fun a _=>by un deviation;om)
 Hv hc:=sum_mul_sq_le_sq_mul_sq A (fun _=>(1:N)) (deviation n)
 so[one_mul,one_pow,sum_const,smul_eq_mul,m1] at hc
 Hv ht:=rep_sum w i n hw
 ch (∑a∈A,σ n a)≤_ at ht
 ch (n*A.card-3*(n*(F i+n)))^2≤_
 ap (powL (show n*A.card-3*(n*(F i+n)) ≤
   ∑a∈A,deviation n a by om) 2).trans
 go hc.trans (N.mul_le_mul hA
  ((sum_le_sum_of_subset (lowSub w i)).trans (dev_bound n w hw)))

pL margin (w i n:N)(hw:2*n≤w)
  (hn:0<n)(hi:8192*n≤ i)(hscale:262144*2^w≤n*i)
  (h:11*i≤20*(lowWords w i).card):2*i+3≤11*F i:=by
 let z:=n*(lowWords w i).card-3*(n*(F i+n))
 Hv hh:z^2≤ i*(4*n*2^w):=support_inequality w i n hw
 Hv hs:(256*z)^2≤(n*i)^2:=by
  calc
   _≤256^2*(i*(4*n*2^w)):=by rw[mul_pow];go mulL _ hh
   _=n*i*(262144*2^w):=by ring
   _≤n*i*(n*i):=mulL _ hscale
   _=_:=by ring
 rw[sq,sq,N.mul_self_le_mul_self_iff] at hs
 Hv hlin:256*(lowWords w i).card≤768*(F i+n)+i:=by
  ap canM _ (byO:0<n)
  Hv hh':n*(lowWords w i).card≤z+3*(n*(F i+n)):=by dsr[z];om
  nl[hs,hh']
 om

pL grow {w v:N}(i:N)(hv:w≤v):
  (lowWords w i).card≤(lowWords v i).card:=by
 Hv he:(lowWords v i).image (·%2^w)=lowWords w i:=by
  so[lowWords,image_image,comp_def,
   mDv _ (powD 2 hv)]
 rw[←he]
 go card_image_le

pL suppLip (w i j:N)(h:i≤j):
  (lowWords w i).card≤(lowWords w j).card ∧
  (lowWords w j).card≤(lowWords w i).card+(j-i):=by
 rf ⟨clc (image_mono _ (range_mono h)),?_⟩
 Hv hu:rg j=rg i∪(rg (j-i)).map (addLeftEmbedding i):=
  (cgA rg (asl h)).symm.trans (range_add_eq_union ..)
 un lowWords
 rw[hu,image_union]
 ap (cul ..).trans
 ap N.add_le_add_left
 go (card_image_le.trans_eq (card_map _)).trans_eq (cr _)

/-- Allow order N log N labels. -/
def sampleWidth (e:N):=e+1+(log 2 e-22)

/-- 71% distinct labels suffice, even with the rest concentrated. -/
theorem density_of_distinct_words
  (h:∃E:N,∀e≥E,71*2^e≤100*(lowWords (sampleWidth e) (2^e)).card):
  S0102:=by
 ob ⟨E,hE⟩:=h
 let M:=max E (2^22)
 ap by_margin
 rf ⟨2^M,fun i hi=>?_⟩
 ob ⟨e,he,hlo,hhi⟩:=dyad hi
 Hv hlarge:2^22≤e:=(le_max_right ..).trans he
 let w:=sampleWidth (e+1)
 Hv hg:sampleWidth e≤w:=by
  Hv hlog:log 2 e≤log 2 (e+1):=N.log_mono_right (N.le_succ e)
  ds[w,sampleWidth];om
 Hv h₁:=hE e ((le_max_left ..).trans he)
 Hv h₂:=hE (e+1) (by Hv:=(le_max_left E (2^22)).trans he;om)
 Hv h₃:=grow (2^e) hg
 Hv h₄:=(suppLip w _ _ hlo).1
 Hv h₅:=(suppLip w _ _ hhi.le).2
 Hv hs:11*i≤20*(lowWords w i).card:=by
  ch 71*2^(e+1)≤100*(lowWords w (2^(e+1))).card at h₂
  rw[ps' 2 e] at h₂ h₅ hhi
  om
 let d:=log 2 (e+1)-22
 let n:=2^(20+d)
 Hv hn:4*n≤e+1:=by
  Hv hl:22≤log 2 (e+1):=(lgL byD byO).mpr byO
  calc
   _=2^(2+(20+d)):=by rw[pa];rfl
   _=2^log 2 (e+1):=by congr 1;ds[d];om
   _≤_:=plg _ byO
 Hv heq:w=e+(2+d):=by ds[w,sampleWidth,d];om
 ap margin w i n byO (by ds[n];positivity) _ _ hs
 · Hv hh:=quadFit e byO
   nl[hh,hlo,hn,hlarge]
 · rw[heq,pa,pa 2 2 d]
   ds[n]
   rw[pa 2 20 d]
   calc
    _=(2^20*2^d)*2^e:=by ring
    _≤_:=mulL _ hlo

theorem density_of_fixed_extra_bits (c:N)
  (h:∃E:N,∀e≥E,71*2^e≤100*(lowWords (e+c) (2^e)).card):
  S0102:=by
 ob ⟨E,hE⟩:=h
 ap density_of_distinct_words
 rf ⟨max E (2^(c+22)),fun e he=>?_⟩
 Hv ht:2^(c+22)≤e:=(le_max_right ..).trans he
 Hv hl:c+22≤log 2 e:=(lgL byD
  (N.ne_of_gt (lt_of_lt_of_le byP ht))).mpr ht
 go (hE _ ((le_max_left ..).trans he)).trans (mulL _
  (grow _ (by un sampleWidth;om)))

/-- Positions in classes of size above K. -/
def crowded (w N K:ℕ):Finset ℕ:=
 (rg N).filter fun j=>K<lowVisits w N (β j%2^w)

private def thinFlag (t a:N):N:=if σ (44*t) a<9*t then 1 else 0

pL thinMod (t v:N):thinFlag t (v%2^(88*t))=thinFlag t v:=by
 un thinFlag
 rw[shMod (k:=88*t) (byO:2*(44*t)≤88*t) (modM ..)]

pL thinSum (t:N):
  cube (88*t) (thinFlag t)≤12*2^(87*t):=by
 let n:=44*t
 Hv hs:2^(35*t)*cube (88*t) (thinFlag t)≤cube (2*n) (wt n):=by
  un cube
  rw[mul_sum,show 2*n=88*t by dsr[n];om]
  ap sls
  iN a _
  un thinFlag wt
  split
  · rw[m1]
    go p2L (by dsr[n];om)
  · rw[mul_zero];go n0L _
 Hv num:(41:N)^44≤6^44*2^35*2^87:=byK
 Hv hb:=powL num t
 rw[mul_pow,mul_pow,←pm,←pm,←pm,←pm] at hb
 ch 41^n≤6^n*2^(35*t)*2^(87*t) at hb
 ap canM _ (show 0<6^n*2^(35*t) by positivity)
 rw[mAs (6^n)]
 go (mulL _ hs).trans ((wtBnd n).trans
  ((mulL 12 hb).trans_eq (by ring)))

pL visitSub {w e:ℕ}(he:e≤w)(N v:ℕ):
  lowVisits w N (v%2^w)≤lowVisits e N (v%2^e):=by
 ap clc
 iN j hj
 ob ⟨hj,h⟩:=mf.mp hj
 go mf.mpr ⟨hj,ModEq.of_dvd (powD 2 he) h⟩

pL thin_le (e N K t:ℕ)(he:e≤88*t):
  (∑j∈rg N,thinFlag t (β j)) ≤
   (crowded e N K).card+K*(12*2^(87*t)):=by
 let w:=88*t
 let f:=fun a=>if lowVisits w N (a%2^w)≤K then thinFlag t a else 0
 Hv hf (a:ℕ):f (a%2^w)=f a:=by
  so[f,w,modM,thinMod]
 Hv small:(∑j∈rg N,f (β j))≤K*(12*2^(87*t)):=by
  rw[←histEq w N _ hf]
  ap le_trans _ (mulL K (thinSum t))
  un cube
  rw[mul_sum]
  ap sls
  iN a ha
  Hv hw:a<2^w:=mr.mp ha
  ds[f]
  rw[mEL hw]
  split
  · go mulR _ ‹_›
  · rw[mul_zero];om
 ap le_trans _ (Nat.add_le_add_left small _)
 un crowded
 rw[card_filter,←sad]
 ap sls
 iN j _
 split
 · un thinFlag;split<;>om
 · rename_i hn
   Hv hl:=(visitSub he N (β j)).trans (not_lt.mp hn)
   ds[f]
   rw[ifL hl,za0]

pL thin_cost (i t:N)(ht:0<t):
  9*i≤9*(∑j∈rg i,thinFlag t (β j))+44*(F i+44*t):=by
 Hv hs:9*t*i≤9*t*(∑j∈rg i,thinFlag t (β j)) +
   ∑j∈rg i,σ (44*t) (β j):=by
  rw[mul_sum,←sad]
  calc
   _=∑_j∈rg i,9*t:=by simp[mCo]
   _≤_:=by
    ap sls
    iN j _
    un thinFlag
    split<;>so[m1,mul_zero]<;>om
 Hv hh:=sliding (44*t) i
 ap canM _ ht
 nl[hs,hh]

/-- Allow arbitrary multiplicities on 1/19 of the positions. -/
theorem fastCount_of_few_crowded (e i:N)(he:100000≤e)
  (h₁:2^e≤2*i)(h₂:i≤2^e)
  (hc:19*(crowded e (2^e) (2^(e/100))).card≤2^e):
  2*i+3≤11*F i:=by
 let t:=(e+87)/88
 Hv htop:0<t∧e≤88*t∧t≤e∧14+e/100+87*t≤e:=by ds[t];om
 Hv hbound:1024*(2^(e/100)*(12*2^(87*t)))≤2^e:=by
  calc
   _=(1024*12)*(2^(e/100)*2^(87*t)):=by ring
   _≤2^14*(2^(e/100)*2^(87*t)):=mulR _ byD
   _=2^(14+e/100+87*t):=by rw[pa,pa];ring
   _≤_:=p2L htop.2.2.2
 Hv hu:=thin_le e (2^e) (2^(e/100)) t htop.2.1
 Hv hl:(∑j∈rg i,thinFlag t (β j)) ≤
   ∑j∈rg (2^e),thinFlag t (β j):=
  sum_le_sum_of_subset (range_mono h₂)
 Hv hsize:100000*(t+1)≤ i:=by
  Hv hh:=quadFit e byO
  Hv ht:=htop.2.2.1
  nl[h₁,hh,ht,he]
 Hv:=thin_cost i t htop.1
 om

theorem crowded_mass_of_failure (h:¬ S0102)(E:N):
  ∃e≥E,2^e<19*(crowded e (2^e) (2^(e/100))).card:=by
 cx hs
 ap h
 let M:=max E 100000
 ap by_margin
 rf ⟨2^M,fun i hi=>?_⟩
 ob ⟨d,hd,hl,hu⟩:=dyad hi
 Hv he:=hd.trans (N.le_succ d)
 go fastCount_of_few_crowded (d+1) i ((le_max_right ..).trans he)
  (by rw[ps'];om) hu.le (hs _ ((le_max_left ..).trans he))

/-- Ignore the most recent D positions. -/
def distantRepeats (w N K D:ℕ):Finset ℕ:=
 (rg N).filter fun j=>K<lowVisits w (j-D) (β j%2^w)

pL entries (A:Finset N)(K D:N)
  (h:∀i∈A,(A.filter fun j=>j < i-D).card≤K):
  A.card≤K+D+1:=by
 bc ha:A.Nonempty
 · let b:=A.max' ha
   Hv hu:A⊆(A.filter fun j=>j<b-D)∪Icc (b-D) b:=by
    iN j hj
    bc hl:j<b-D
    · go mem_union_left _ (mf.mpr ⟨hj,hl⟩)
    · go mem_union_right _ (mIc.mpr ⟨not_lt.mp hl,le_max' A j hj⟩)
   Hv:=(clc hu).trans (cul ..)
   rw[N.card_Icc] at this
   Hv:=h b (max'_mem A ha)
   om
 · simp[not_nonempty_iff_eq_empty.mp ha]

pL charge {w N H L:ℕ}{A:Finset ℕ}
  (ha:A⊆crowded w N H)
  (hl:∀a,(A.filter fun j=>β j%2^w=a).card≤L):
  H*A.card≤N*L:=by
 calc
  _=∑_j∈A,H:=by simp[mCo]
  _≤∑j∈A,lowVisits w N (β j%2^w):=by
   ap sls
   iN j hj
   go (mf.mp (ha hj)).2.le
  _=∑i∈rg N,(A.filter fun j=>β j%2^w=β i%2^w).card:=by
   so[lowVisits,card_filter]
   rw[sum_comm]
   so[eq_comm]
  _≤∑_i∈rg N,L:=sls fun i _=>hl _
  _=_:=by simp

/-- At most K+D+1 exceptions per class. -/
theorem distant_exception_bound (w N H K D:ℕ):
  H*((crowded w N H) \ (distantRepeats w N K D)).card≤N*(K+D+1):=by
 ap charge sdiff_subset
 iN a
 ap entries
 iN i hi
 ob ⟨hi,he⟩:=mf.mp hi
 ob ⟨hh,hn⟩:=mem_sdiff.mp hi
 Hv hl:lowVisits w (i-D) a≤K:=by
  cx h
  go hn (mf.mpr ⟨(mf.mp hh).1,by rwa [he]⟩)
 ap le_trans _ hl
 ap clc
 iN j hj
 ob ⟨hj,lt⟩:=mf.mp hj
 go mf.mpr ⟨mr.mpr lt,(mf.mp hj).2⟩

theorem distant_repeats_of_failure (h:¬ S0102)(E:N):
  ∃e≥E, let K:=2^(e/100-10)
      2^e<20*(distantRepeats e (2^e) K K).card:=by
 ob ⟨e,he,hc⟩:=crowded_mass_of_failure h (max E 1100)
 rf ⟨e,(le_max_left ..).trans he,?_⟩
 Hv he':1100≤e:=(le_max_right ..).trans he
 let K:=2^(e/100-10)
 let A:=crowded e (2^e) (2^(e/100))
 let B:=distantRepeats e (2^e) K K
 Hv hs:400*(K+K+1)≤2^(e/100):=by
  Hv hk:2≤K:=N.le_self_pow (byO:e/100-10≠0) 2
  Hv hh:2^(e/100)=1024*K:=by
   rw[(byO:e/100=10+(e/100-10)),pa]
   rfl
  om
 Hv hx:400*(A \ B).card≤2^e:=by
  ap canM _ (byO:0<K+K+1)
  calc
   _=400*(K+K+1)*(A \ B).card:=by ring
   _≤2^(e/100)*(A \ B).card:=mulR _ hs
   _≤_:=(distant_exception_bound ..).trans_eq (mCo ..)
 Hv hu:A.card≤(A \ B).card+B.card:=by
  calc
   _≤((A \ B)∪B).card:=clc fun j hj=>
    mem_union.mpr (or_iff_not_imp_right.mpr fun hn=>mem_sdiff.mpr ⟨hj,hn⟩)
   _≤_:=cul ..
 ch 2^e<19*A.card at hc
 ch 2^e<20*B.card
 om

theorem disjoint_copies_of_failure (h:¬ S0102)(E:N):
  ∃e≥E,∃A:Finset N,A⊆rg (2^e)∧2^e<20*A.card ∧
   ∀i∈A,∃T:Finset N,2^(e/100-10)/e<T.card ∧
    (∀j∈T,j+e < i∧β j%2^e=β i%2^e ∧
     ∀d<e/2,β (j+d)%4=β (i+d)%4) ∧
    ∀j∈T,∀k∈T,j<k→j+e≤k:=by
 ob ⟨e,he,hc⟩:=distant_repeats_of_failure h (max E 4200)
 Hv he':4200≤e:=(le_max_right ..).trans he
 let K:=2^(e/100-10)
 Hv hk:e≤K:=by
  Hv hf:=quadFit (e/100-10) byO
  Hv hh:e≤100*(e/100-10)+1100:=byO
  Hv hz:32≤e/100-10:=byO
  un K
  generalize e/100-10=z at hf hh hz ⊢
  nl[hf,hh,hz]
 rf ⟨e,(le_max_left ..).trans he,distantRepeats e (2^e) K K,filter_subset _ _,hc,?_⟩
 iN i hi
 let S:=(rg (i-K)).filter fun j=>β j%2^e=β i%2^e
 Hv hS:K<S.card:=(mf.mp hi).2
 ob ⟨r,_,hr⟩:=exists_lt_card_fiber_of_mul_lt_card_of_maps_to
  (s:=S) (t:=rg e) (f:=fun j=>j%e) (n:=K/e)
  (fun _ _=>mr.mpr (modL _ byO))
  (by rw[cr];go lt_of_le_of_lt (N.mul_div_le K e) hS)
 rf ⟨_,hr,?_,?_⟩
 · iN j hj
   ob ⟨hj,hp⟩:=mf.mp (mf.mp hj).1
   Hv:=mr.mp hj
   go ⟨byO,hp,copy_at hp⟩
 · iN j hj k hk' hjk
   Hv hm:j ≡ k [MOD e]:=
    (mf.mp hj).2.trans (mf.mp hk').2.symm
   Hv:=ldv (byO:0<k-j) ((N.modEq_iff_dvd' hjk.le).mp hm)
   om

/-- Discard the first K occurrences per color and word after the cutoff R. -/
theorem colored_recurrence {α:Type} [DecidableEq α] (C:Finset α)(f:ℕ→α)
  (w N H K R:ℕ)(hf:∀i<N,f i∈C)(hh:400*(C.card*(K+R+1))≤H)
  (hc:N<19*(crowded w N H).card):
  ∃A⊆rg N,N<20*A.card ∧
   ∀i∈A,∃T:Finset ℕ,K<T.card∧∀j∈T,R≤j∧j < i∧f j=f i ∧
    β j%2^w=β i%2^w:=by
 let S:=crowded w N H
 let past:=fun i=>(Ico R i).filter fun j=>
  f j=f i∧β j%2^w=β i%2^w
 let A:=S.filter fun i=>K<(past i).card
 let B:=S \ A
 Hv hb:H*B.card≤N*(C.card*(K+R+1)):=by
  ap charge (show B⊆S from sdiff_subset)
  iN a
  let U:=B.filter fun j=>β j%2^w=a
  Hv hm:Set.MapsTo f (↑U) (↑C):=fun j hj=>
   hf j (mr.mp (mf.mp
    (mem_sdiff.mp (mf.mp hj).1).1).1)
  ch U.card≤_
  rw[card_eq_sum_card_fiberwise hm]
  ap le_trans (sls (g:=fun _=>K+R+1) ?_) (by simp)
  iN c _
  ap entries _ (K+R) 0
  iN i hi
  ob ⟨hi,hi'⟩:=mf.mp hi
  ob ⟨hi,he⟩:=mf.mp hi
  Hv hsmall:(past i).card≤K:=by
   cx hn
   go (mem_sdiff.mp hi).2 (mf.mpr ⟨(mem_sdiff.mp hi).1,hn⟩)
  let V:=(U.filter fun j=>f j=c).filter fun j=>j < i
  Hv sub:V⊆rg R∪past i:=by
   iN j hj
   ob ⟨hj,hl⟩:=mf.mp hj
   ob ⟨hj,hf'⟩:=mf.mp hj
   bc ht:j<R
   · go mem_union_left _ (mr.mpr ht)
   · go mem_union_right _ (mf.mpr
       ⟨mem_Ico.mpr ⟨byO,byO⟩,hf'.trans hi'.symm,
        (mf.mp hj).2.trans he.symm⟩)
  Hv hs:=(clc sub).trans (cul ..)
  rw[cr] at hs
  ch V.card≤_
  om
 Hv hl:400*B.card≤N:=by
  bc hp:C.card*(K+R+1)=0
  · Hv hN:N≠0:=by iN hn;subst N;simp[crowded] at hc
    Hv:=card_pos.mpr (show C.Nonempty from ⟨_,hf 0 byO⟩)
    go ((Nat.ne_of_gt (Nat.mul_pos this byO)) hp).elim
  ap canM _ (Nat.pos_of_ne_zero hp)
  calc
   _=400*(C.card*(K+R+1))*B.card:=by ring
   _≤H*B.card:=mulR _ hh
   _≤_:=hb.trans_eq (mCo ..)
 Hv hs:B.card+A.card=S.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
 ch N<19*S.card at hc
 rf ⟨A,fun j hj=>(mf.mp (mf.mp hj).1).1,byO,?_⟩
 iN i hi
 rf ⟨past i,(mf.mp hi).2,?_⟩
 iN j hj
 ob ⟨hj,he⟩:=mf.mp hj
 go ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2,he⟩

/-- Align at the leading one. -/
def leading (w i:N):=U7 i>>>(F i+2-w)

pL leadW {w i:N}(hw:0<w)(hi:w≤F i+2):
  2^(w-1)≤leading w i∧leading w i<2^w:=by
 Hv hl:2≤U7 i>>>F i:=by
  Hv hs:=prefix_transport 0 i
  rw[za0,show F 0=0 by rfl,N.sub_zero,show U7 0=3 by decide] at hs
  Hv h:Λ^[i] 3=2∨Λ^[i] 3=3:=by
   clear hi hs
   induction i with
   |zero=>go Or.inr rfl
   |succ i ih=>
     rw[itS']
     rcases ih with h|h<;>rw[h]<;>decide
  om
 rw[shrD,N.le_div_iff_mul_le byP] at hl
 un leading
 rw[shrD,N.le_div_iff_mul_le byP,
  dlm byP,←pa,←pa,
  (byO:w-1+(F i+2-w)=F i+1),
  (byO:w+(F i+2-w)=F i+2),ps' 2 (F i)]
 go ⟨hl,xlt (word_width i) (otp byO)⟩

/-- The top w bits have exact period the least power of two≥w. -/
theorem leading_eq_iff {w b i j:N}(h₁:2^b<w)(h₂:w≤2^(b+1))
  (hj:w≤F j+2)(hji:j≤ i):
  leading w i=leading w j↔2^(b+1)∣i-j:=by
 Hv ht:=prefix_transport j (i-j)
 rw[asl hji] at ht
 Hv he:leading w i=Λ^[i-j] (leading w j):=by
  Hv:=F_mono hji
  un leading
  rw[(byO:F i+2-w=F i-F j+(F j+2-w)),
   shrA,ht,itShr]
 ob ⟨hl,hu⟩:=leadW byO hj
 Hv hper:IsPeriodicPt Λ (2^(b+1)) (leading w j):=
  linear_period (hu.trans_le (p2L h₂))
 ob ⟨k,hk,hm⟩:=(N.dvd_prime_pow N.prime_two).mp hper.minimalPeriod_dvd
 Hv hk':k=b+1:=by
  cx hn
  Hv hd:IsPeriodicPt Λ (2^b) (leading w j):=
   isPeriodicPt_iff_minimalPeriod_dvd.mpr (hm ▸ powD 2 (byO:k≤b))
  go (not_lt.mpr ((p2L
   (byO:2^b≤w-1)).trans hl)) ((linear_period_iff b _).mp hd)
 rw[he]
 ch IsPeriodicPt Λ (i-j) (leading w j)↔_
 rw[isPeriodicPt_iff_minimalPeriod_dvd,hm,hk']

/-- Equal high and low parts cannot cover a flat word. -/
theorem flat_gap_bound {w b i j:N}(hji:j < i)(hf:F i=F j)
  (hd:2^b∣i-j)(hw:β j%2^w=β i%2^w):
  w+2^b<F j+2:=by
 cx hn
 Hv hu:U7 j>>>w<2^(2^b):=by
  rw[shrD,dlm byP,←pa,aCo]
  go (xlt (word_width j) (otp byO)).trans_le
   (p2L hn)
 Hv ht:=prefix_transport j (i-j)
 rw[asl hji.le,hf,N.sub_self,N.shiftRight_zero] at ht
 ob ⟨d,hd⟩:=hd
 Hv he:U7 j>>>w=U7 i>>>w:=by
  rw[ht,itShr,hd,iterate_mul,iterate_fixed (linear_period hu)]
 rw[shrD,shrD] at he
 Hv hl:U7 j%2^w=U7 i%2^w:=by
  so[U7,xorM,(low_iff w _ _).mp hw]
 Hv hh:=N.mod_add_div (U7 j) (2^w)
 rw[hl,he,N.mod_add_div] at hh
 un U7 at hh
 rw[xc7 _ 1,xc7 (W j) 1] at hh
 go hji.ne (W_inj (xor_cancel_left hh)).symm

/-- Simultaneous returns at both ends for over 5% of positions. -/
theorem aligned_returns_of_failure (h:¬ S0102)(E:N):
  ∃e≥E, let q:=2^(e/600)
      ∃A⊆rg (2^e),2^e<20*A.card ∧
       ∀i∈A,∃T:Finset N,q^2<T.card∧∀j∈T,
        q^2≤j∧j < i∧q*(i-j)<2^e∧q∣i-j∧q∣F i-F j ∧
        leading q j=leading q i∧β j%2^e=β i%2^e:=by
 ob ⟨e,he,hc⟩:=crowded_mass_of_failure h (max E 6600)
 Hv he':6600≤e:=(le_max_right ..).trans he
 let m:=e/600
 let q:=2^m
 let L:=2^(e-m)
 Hv hm:11≤m∧6*m≤e/100∧m≤e:=by dsr[m];om
 Hv hq:2048≤q:=p2L hm.1
 Hv hp:0<q:=byO
 Hv hl:0<L:=by dsr[L];positivity
 Hv hn:q*L=2^e:=by dsr[q,L];rw[←pa,asl hm.2.2]
 let C:=rg q ×ˢ (rg q ×ˢ rg q)
 let f:=fun i=>(i/L,i%q,F i%q)
 Hv hf:∀i<2^e,f i∈C:=by
  iN i hi
  so[f,C,mPr,mr,dlm hl,hn]
  go ⟨hi,modL _ hp,modL _ hp⟩
 Hv hb:400*(C.card*(q^2+q^2+1))≤2^(e/100):=by
  so[C,card_product,cr]
  calc
   _≤1200*q^5:=by
    Hv ht:q^2+q^2+1≤3*q^2:=by nlinarith
    nl[mulL (q^3) ht]
   _≤q*q^5:=mulR _ byO
   _=2^(6*m):=by rw[mCo 6,pm];dsr[q];ring
   _≤_:=p2L hm.2.1
 ob ⟨A,ha,ht,hs⟩:=colored_recurrence C f e (2^e) _ (q^2) (q^2) hf hb hc
 rf ⟨e,(le_max_left ..).trans he,A,ha,ht,?_⟩
 iN i hi
 ob ⟨T,ht',hu⟩:=hs i hi
 rf ⟨T,ht',?_⟩
 iN j hj
 ob ⟨hj',hji,heq,hw⟩:=hu j hj
 so[f,Prod.mk.injEq] at heq
 Hv hd:=(N.modEq_iff_dvd' hji.le).mp (show j ≡ i [MOD q] from heq.2.1)
 Hv hg:=(N.modEq_iff_dvd' (F_mono hji.le)).mp
  (show F j ≡ F i [MOD q] from heq.2.2)
 Hv hgap:i-j<L:=by
  Hv h₁:=N.div_add_mod j L
  rw[heq.1] at h₁
  Hv:=N.div_add_mod i L
  Hv:=modL i hl
  om
 Hv hwidth:q≤F j+2:=by
  Hv hh:=fastCount_dyadic_quadratic j
  cx hlt
  Hv:=powL hlt.le 2
  om
 Hv hpow:2^(m-1+1)=q:=by rw[sac (byO:1≤m)]
 Hv hhalf:2^(m-1)<q:=N.pow_lt_pow_right byD (byO:m-1<m)
 go ⟨hj',hji,(N.mul_lt_mul_of_pos_left hgap hp).trans_eq hn,hd,hg,
  ((leading_eq_iff hhalf hpow.ge hwidth hji.le).mpr (by rwa [hpow])).symm,hw⟩

/-- Repetition costs short blocks, with a penalty on flat intervals. -/
theorem repeat_cost {i j n b:N}(hij:i<j)(hd:2^b∣j-i)
  (h:∀d≤n,β (i+d)%4=β (j+d)%4):
  2*n+1+(if F i=F j then 2^b else 0)≤F (j+n):=by
 let w:=μ n (β j)+2
 Hv hw:β i%2^w=β j%2^w:=by
  symm
  ap (digit_prefix_iff n _ _).mp
  iN d he
  Hv ht (x:N):β (x+d)=δ^[d] (β x):=by
   rw[orbit4,orbit4,aCo,itA]
  rw[←ht,←ht,h d he]
 Hv hb:=cost_at n j
 split
 · rename_i he
   Hv:=flat_gap_bound hij he.symm hd hw
   dsr[w] at this;om
 · Hv hlt:w<F j+2:=by
     cx hn
     Hv hu:=(low_iff w _ _).mp hw
     Hv hs (x:N) (hx:x≤j):W x<2^w:=
      (word_width x).trans_le (p2L (by Hv:=F_mono hx;om))
     rw[mEL (hs i hij.le),mEL (hs j lre)] at hu
     go hij.ne (W_inj hu)
   dsr[w] at hlt;om

theorem repeat_cost_sharp :
  (∀d≤1,β (0+d)%4=β (5+d)%4)∧F 6=3 ∧
  (∀d≤1,β (12+d)%4=β (13+d)%4) ∧
  F 12=F 13∧F 14=4:=by
 rf ⟨?_,byK,?_,byK,byK⟩ <;>
  iN d hd<;>interval_cases d<;>decide +kernel

/-- Positions with the same low word exactly d blocks later. -/
def lagMatches (w N d:ℕ):Finset ℕ:=
 (rg N).filter fun i=>i+d<N∧β i%2^w=β (i+d)%2^w

private def translated (w N a s:ℕ):=
 ((rg N).filter fun i=>β i%2^w=a).image (·+s)

pL ovBound (w N s t:ℕ)(hst:s≤t):
  (∑a∈rg (2^w),(translated w N a s∩translated w N a t).card) ≤
   (lagMatches w N (t-s)).card:=by
 let f:=fun i=>β i%2^w
 Hv hm:Set.MapsTo f (↑(lagMatches w N (t-s))) (↑(rg (2^w))):=
  fun _ _=>mr.mpr (modL _ byP)
 rw[card_eq_sum_card_fiberwise hm]
 ap sls
 iN a _
 ap le_trans _ (card_image_le (f:=fun i=>i+t))
 ap clc
 iN x hx
 ob ⟨hs,ht⟩:=mem_inter.mp hx
 ob ⟨i,hi,rfl⟩:=mIm.mp ht
 ob ⟨j,hj,he⟩:=mIm.mp hs
 ob ⟨hi,ha⟩:=mf.mp hi
 ob ⟨hj,hb⟩:=mf.mp hj
 rf mIm.mpr ⟨i,mf.mpr ⟨?_,ha⟩,rfl⟩
 ap mf.mpr
 rw[(byO:i+(t-s)=j)]
 go ⟨hi,mr.mp hj,ha.trans hb.symm⟩

pL spreadW (w N a:ℕ)(S:Finset ℕ)(hs:S⊆rg N):
  S.card^2*lowVisits w N a^2 ≤
   2*N*(∑s∈S,∑t∈S,(translated w N a s∩translated w N a t).card):=by
 let I:=rg (2*N)
 let U:=translated w N a
 let f:=fun x s=>if x∈U s then (1:ℕ) else 0
 Hv hu (s:ℕ) (h:s∈S):U s⊆I:=by
  iN x hx
  ob ⟨i,hi,rfl⟩:=mIm.mp hx
  Hv:=mr.mp (mf.mp hi).1
  Hv:=mr.mp (hs h)
  go mr.mpr byO
 Hv he (s:ℕ) (h:s∈S):∑x∈I,f x s=lowVisits w N a:=by
  Hv hh:(I.filter fun x=>x∈U s)=U s:=by
   ext x;simp;go fun hx=>hu s h hx
  un f
  rw[←card_filter,hh]
  go card_image_of_injective _ (fun _ _ h=>Nat.add_right_cancel h)
 Hv hc:=sum_mul_sq_le_sq_mul_sq I (fun _=>(1:ℕ)) (fun x=>∑s∈S,f x s)
 so[one_mul,one_pow,sum_const,smul_eq_mul,m1] at hc
 rw[sum_comm,sum_congr rfl he,sum_const,smul_eq_mul,mul_pow] at hc
 ap hc.trans
 rw[show I.card=2*N by simp[I]]
 ap mulL
 simp_rw[sq,sum_mul_sum]
 rw[sum_comm]
 ap sls
 iN s h
 rw[sum_comm]
 ap sls
 iN t _
 Hv hh:(I.filter fun x=>x∈U s∧x∈U t)=U s∩U t:=by
  ext x
  so[mf,mem_inter]
  go and_iff_right_of_imp fun hx=>hu s h hx.1
 ch _≤(U s∩U t).card
 rw[←hh,card_filter]
 ap sls
 iN x _
 un f
 bc h₁:x∈U s<;>bc h₂:x∈U t<;>simp[h₁,h₂]

/-- Only the total overlap over shifts from each offset matters. -/
theorem lag_sieve {w N K:ℕ}{S:Finset ℕ}(hs:S⊆rg N)
  (h:∀s∈S,(∑t∈S with s≤t,(lagMatches w N (t-s)).card)≤K):
  S.card^2*lowCollisions w N≤4*N*(S.card*K):=by
 let g:=fun s t=>∑a∈rg (2^w),
  (translated w N a s∩translated w N a t).card
 let f:=fun s t=>if s≤t then (lagMatches w N (t-s)).card else 0
 Hv hu:(∑s∈S,∑t∈S,f s t)≤S.card*K:=by
  rw[←smul_eq_mul,←sum_const]
  ap sls
  iN s ha
  simpa only [sum_filter,f] using h s ha
 un lowCollisions
 rw[mul_sum]
 ap le_trans (sls fun a _=>spreadW w N a S hs)
 rw[←mul_sum,sum_comm,show 4*N*(S.card*K)=2*N*(S.card*K+S.card*K) by ring]
 ap mulL
 calc
  _≤∑s∈S,∑t∈S,(f s t+f t s):=by
   ap sls
   iN s _
   rw[sum_comm]
   ap sls
   iN t _
   ch g s t≤_
   un f
   rcases le_total s t with hl|hl
   · rw[ifL hl];go (ovBound w N s t hl).trans (lar ..)
   · Hv he:g s t=g t s:=by un g;simp_rw[inter_comm _ (translated w N _ t)]
     rw[he,ifL hl];go (ovBound w N t s hl).trans (Nat.le_add_left ..)
  _≤_:=by
   simp_rw[sad]
   go Nat.add_le_add hu ((sum_comm ..).le.trans hu)

/-- Failure forces large overlap sums for every offset set. -/
theorem lag_mass_of_failure (h:¬ S0102)(B E:N):
  ∃e≥E,∀S⊆rg (2^e),0<S.card→∃s∈S,
   S.card*2^(e/45+B)<∑t∈S with s≤t,(lagMatches e (2^e) (t-s)).card:=by
 ob ⟨e,he,hc⟩:=many_low_collisions_of_failure h (B+2) E
 rf ⟨e,he,?_⟩
 iN S hs hp
 cx hb
 ap (not_lt.mpr (lag_sieve hs hb))
 rw[(byO:e+e/45+(B+2)=e+(e/45+B)+2),pa,pa 2 e] at hc
 ap lt_of_eq_of_lt _ (N.mul_lt_mul_of_pos_left hc (by positivity:0<S.card^2))
 ring

/-- Linear total matches on one progression per scale suffice. -/
theorem density_of_lag_progressions
  (h:∃B E:N,∀e≥E,∃p:N,0<p∧p≤2^(e/45) ∧
   (∑d∈rg (2^(e-e/45)),(lagMatches e (2^e) (d*p)).card)≤2^(e+B)):
  S0102:=by
 ob ⟨B,E,hE⟩:=h
 by_contra hn
 ob ⟨e,he,hl⟩:=lag_mass_of_failure hn B E
 ob ⟨p,hp,hu,hs⟩:=hE e he
 let L:=2^(e-e/45)
 Hv hx:L*2^(e/45)=2^e:=by un L;rw[←pa,sac byO]
 let S:=(rg L).image (·*p)
 Hv hi:S⊆rg (2^e):=by
  iN s h
  ob ⟨i,hi,rfl⟩:=mIm.mp h
  go mr.mpr ((N.mul_lt_mul_of_pos_right (mr.mp hi) hp).trans_le
   ((mulL L hu).trans_eq hx))
 Hv hc:S.card=L:=by
  un S
  rw[card_image_of_injective _ (fun _ _ h=>N.eq_of_mul_eq_mul_right hp h),
   cr]
 ob ⟨s,hs',ha⟩:=hl S hi (by rw[hc];un L;positivity)
 ob ⟨i,hi,rfl⟩:=mIm.mp hs'
 rw[hc,pa 2 (e/45),←mAs,hx,←pa] at ha
 ap (not_lt.mpr hs)
 ap ha.trans_le
 un S
 rw[sum_filter,sum_image (fun _ _ _ _ h=>N.eq_of_mul_eq_mul_right hp h),
  ←sum_filter]
 ap sum_le_sum_of_injOn (·-i)
 · iN j hj k hk he
   Hv:=N.le_of_mul_le_mul_right (mf.mp hj).2 hp
   Hv:=N.le_of_mul_le_mul_right (mf.mp hk).2 hp
   dsimp at he;om
 · iN d hd
   ob ⟨j,hj,rfl⟩:=mIm.mp hd
   go mr.mpr ((subL ..).trans_lt (mr.mp (mf.mp hj).1))
 · iN j _;so[N.sub_mul,le_refl]
 · intros;om

/-! Each rank has a forbidden phase interval before its next mark.
Two overlapping triples of quiet columns, displaced by four, force an
altRun strip. A small total saving across eight windows forces a whole
progression of altRun strips, contradicting the leading bit. -/

private def strip (v:N):Prop:=
 v%8≠0∧∀d<3,(v>>>d)%4≠3

private def stripe (a:N):Prop:=a=1∨a=2∨a=4∨a=5∨a=9∨a=10

pL strOf {v:N}(h:strip v):stripe (v%16):=by
 ob ⟨hn,h⟩:=h
 Hv:=h 0 byD
 Hv:=h 1 byD
 Hv:=h 2 byD
 un stripe
 so[shrD,N.reducePow] at *
 om

private def both (v:N):Prop:=strip v∧strip (v>>>4)

pL altRun (v:N)(h:∀i<4,both (Λ^[i] v)):
  v%64=21∨v%64=42:=by
 let A:=fun x:N=>x=21∨x=26∨x=33∨x=42
 let B:=fun x:N=>x=21∨x=26∨x=42
 let C:=fun x:N=>x=21∨x=42
 Hv step (x:N) (hx:both x):
   (both (Λ x)→A (x%64))∧(A (Λ x%64)→B (x%64)) ∧
   (B (Λ x%64)→C (x%64)):=by
  Hv key:∀z:Fin 256,stripe (z.val%16)→stripe (z.val/16) →
    (stripe (Λ z.val%16)→Λ z.val/16%4≠3→A (z.val%64)) ∧
    (A (Λ z.val%64)→B (z.val%64))∧(B (Λ z.val%64)→C (z.val%64)):=by
   un stripe A B C
   decide +kernel
  Hv ht:=strOf hx.2
  rw[shrD] at ht
  Hv hz:=key ⟨x%256,byO⟩ (by dsimp;rw[(byO:x%256%16=x%16)];go strOf hx.1)
   (by dsimp;ch stripe (x/16%16) at ht;rwa [(byO:x%256/16=x/16%16)])
  Hv he:Λ (x%256)%64=Λ x%64:=by
   so[linear,jump,shrD,show 64=2^6 by decide,xorM]
   rw[(byO:x%256%2^6=x%2^6),(byO:x%256/2^1%2^6=x/2^1%2^6),
    (byO:x%256/2^(1+1)%2^6=x/2^(1+1)%2^6)]
  ds at hz
  rw[(byO:x%256%64=x%64),he] at hz
  rf ⟨fun hs=>hz.1 ?_ ?_,hz.2⟩
  · rw[(byO:Λ (x%256)%16=Λ x%16)];go strOf hs.1
  · Hv:=hs.2.2 0 byD
    so[shrD,N.reducePow] at this
    om
 go (step v (h 0 byD)).2.2 ((step _ (h 1 byD)).2.1
  ((step _ (h 2 byD)).1 (h 3 byD)))

private noncomputable def loss (r e j:N):=
 j*2^e+τ r-τ (r+j)

private noncomputable def wave (r e t m:N):=
 Λ^[t+loss r e m] (H7 (r+m)).val

pL strWave {r e j k t m:N}(hw:r+m+2≤2^e)(hj:j+3≤m)
  (ha:k*2^e<t+loss r e j)(hb:t+loss r e (j+3)<(k+1)*2^e):
  strip (wave r e t m>>>(m-3-j)):=by
 let q:=(2:N)^e
 let a:=r+j
 let z:=t+loss r e j-k*q
 Hv hz:0<z:=N.sub_pos_of_lt ha
 Hv h₁:=wtLe r j e byO
 Hv h₂:=wtLe r (j+3) e byO
 Hv h₃:=wtLe r m e hw
 Hv h₄:=wtLe a 3 e (by dsr[a];om)
 Hv ht:=hit_lt.monotone (show a+3≤r+m by dsr[a];om)
 Hv hl:2*2^e+z<τ (a+3)-τ a:=by
  ds[z,q,a,loss] at *
  rw[add_mul j 3] at h₂ hb
  rw[N.succ_mul k] at hb
  rw[←aAs r j 3] at h₂ hb
  om
 Hv hp:=prefix_transport (τ (a+3)) (τ (r+m)-τ (a+3))
 rw[asl ht,(hitEx _).1,(hitEx _).1,(hitEx _).2,(hitEx _).2,
  show r+m-(a+3)=m-3-j by dsr[a];om] at hp
 Hv hv:=((deep_mark_iff (a+3) _).mp rfl).1.trans_le (N.pow_le_pow_right
  (byD:0<2) (show a+3+2≤2^e by dsr[a];om))
 un wave
 rw[itShr,hp,←itA,
  show t+loss r e m+(τ (r+m)-τ (a+3)) =
   (m-3-j+k)*2^e+(3*2^e+τ a-τ (a+3)+z) by
    rw[add_mul,N.sub_mul]
    Hv:=mulR (2^e) hj
    rw[add_mul] at this
    rw[N.sub_mul]
    Hv:=mulR (2^e) ((byO:3≤m))
    ds[z,q,a,loss] at *
    om,wtAdd hv]
 Hv hw':a+5≤2^e:=by dsr[a];om
 rf ⟨strip3 a e z hw' hl,fun d hd=>?_⟩
 go failPh a e 2 (2-d) d z byO hw' hz hl


pL rowX (j a b:N):
  Λ^[j] (a^^^b)=Λ^[j] a^^^Λ^[j] b:=by
 induction j with
 |zero=>rfl
 |succ j ih=>so[itS',ih,linX]

/-- Each bisection strips half a period of bits from the word. -/
private lemma trace_drop (e d n v c:N)(hn:2*n≤2^e)(hc:d=0→c=0)
  (hl:2^(2^(e+d)-2^e)≤v)(hu:v<2^(2^(e+d)-2^e+2*n))
  (h:∀i<n,∀j<2^d,(Λ^[i+j*2^e] v)%4=c):False:=by
 induction d generalizing v c with
 |zero=>
   so[az0,N.sub_self,za0,pow_zero] at hl hu
   Hv hd:=(linear_zero_trace_iff n v).mp (fun i hi=>by
    simpa [hc rfl] using h i hi 0 byD)
   Hv:=N.eq_zero_of_dvd_of_lt hd hu
   om
 |succ d ih=>
   let p:=(2:N)^(e+d)
   Hv he:p=2^d*2^e:=by un p;rw[aCo,pa]
   Hv hs:2^e≤p:=p2L byO
   rw[←aAs,ps' 2 (e+d)] at hl hu
   ch 2^(2*p-2^e)≤v at hl
   ch v<2^(2*p-2^e+2*n) at hu
   Hv hp:Λ^[p] v=v^^^(v>>>p):=by
    Hv hz:v>>>(p+p)=0:=by
     rw[shrD]
     go del (hu.trans_le (p2L byO))
    rw[linear_pow,jump,hz,xz7]
   ap ih (v>>>p) 0 (by simp)
   · rw[shrD,N.le_div_iff_mul_le byP,←pa]
     go (p2L (by un p at *;om)).trans hl
   · rw[shrD,dlm byP,←pa]
     go hu.trans_le (p2L (by un p at *;om))
   iN i hi j hj
   Hv hb:=h i hi (j+2^d) (by rw[ps'];om)
   rw[add_mul,←he,←aAs,itA,hp,rowX,
    show 4=2^2 by decide,xorM] at hb
   Hv ha:=h i hi j (by rw[ps'];om)
   rw[show 4=2^2 by decide] at ha
   rw[ha] at hb
   go xor_cancel_left (hb.trans (xz7 _).symm)

pL free_slot (D:N→N)(q s n:N)
  (h₀:D 0=0)(h₄:∀j≤7,D j+q≤D (j+4)+2)
  (hs:D 8+D 9+D 10+D 11+4*n+30<D 0+D 1+D 2+D 3+8*q+s):
  ∃t:N,∀k,(k+1)*s≤q→∃j<4,
   2*q+3≤t+k*s+D (j+1)∧t+k*s+D (j+8)+n+4<4*q:=by
 let bad:=fun j=>Ico (4*q-(D (j+8)+n+4)) (2*q+3+2*(1-j)-D j)
 let gaps:=(rg 4).biUnion bad
 Hv bound (j:N) (hj:j<4):
   (bad j).card+D j+2*q≤D (j+8)+n+7+2*(1-j):=by
  Hv h:=h₄ j byO
  Hv hh:=h₄ (j+4) byO
  rw[(byO:j+4+4=j+8)] at hh
  un bad;rw[N.card_Ico];om
 Hv hg:gaps.card<s:=by
  Hv h:gaps.card≤∑j∈rg 4,(bad j).card:=card_biUnion_le
  Hv:=bound 0 byD
  Hv:=bound 1 byD
  Hv:=bound 2 byD
  Hv:=bound 3 byD
  so[sum_range_succ,sum_range_zero,N.reduceAdd,N.reduceSub] at *
  om
 let f:=fun x=>(x-(q+5))%s
 Hv hn:¬ rg s⊆gaps.image f:=by
  iN h
  Hv:=(clc h).trans card_image_le
  rw[cr] at this;om
 ob ⟨b,hb,hn⟩:=not_subset.mp hn
 Hv hbs:=mr.mp hb
 rf ⟨q+5+b,fun k hk=>?_⟩
 rw[N.succ_mul] at hk
 let t:=q+5+b+k*s
 Hv avoid (j:N) (hj:j<4) (hl:t+D j≤2*q+2+2*(1-j)):
   t+D (j+8)+n+4<4*q:=by
  cx h
  Hv ht:t∈gaps:=mem_biUnion.mpr ⟨j,mr.mpr hj,mem_Ico.mpr ⟨byO,byO⟩⟩
  ap hn
  ap mIm.mpr
  rf ⟨t,ht,?_⟩
  dsr[f,t];rw[(byO:q+5+b+k*s-(q+5)=b+k*s),
   N.add_mul_mod_self_right,mEL hbs]
 Hv:=h₄ 0 byD
 so[za0,h₀] at this
 bc h₁:2*q+3≤t+D 1
 · go ⟨0,byD,h₁,avoid 0 byD (by dsr[t];om)⟩
 bc h₂:2*q+3≤t+D 2
 · go ⟨1,byD,h₂,avoid 1 byD byO⟩
 bc h₃:2*q+3≤t+D 3
 · go ⟨2,byD,h₃,avoid 2 byD byO⟩
 go ⟨3,byD,by ch _≤t+D 4;dsr[t];om,avoid 3 byD byO⟩

pL loss4 {r e b:N}(hb:r+b+6≤2^e):
  loss r e b+2^e≤loss r e (b+4)+2:=by
 Hv h:=four_wait_three_periods (r+b) e hb
 Hv:=wtLe r b e byO
 un loss;rw[add_mul,←aAs];om

pL bands {r e n t j k m:N}(hw:r+m+2≤2^e)(hj:j+7≤m)
  (ha:k*2^e+3≤t+loss r e j)(hb:t+loss r e (j+7)+n+4<(k+2)*2^e)
  (i:N)(hi:i<n):
  let v:=wave r e (t+i) m>>>(m-3-(j+4))
  v%64=21∨v%64=42:=by
 let v:=wave r e (t+i) m>>>(m-3-(j+4))
 ap altRun v
 iN x hx
 Hv h₂:=loss4 (r:=r) (e:=e) (b:=j) byO
 Hv h₃:=loss4 (r:=r) (e:=e) (b:=j+3) byO
 rw[(byO:j+3+4=j+7)] at h₃
 Hv he:Λ^[x] v=wave r e (t+i+x) m>>>(m-3-(j+4)):=by
  un v wave
  rw[←itShr,←itA,(byO:x+(t+i+loss r e m)=t+i+x+loss r e m)]
 rw[he]
 rw[add_mul k 2] at hb
 ct
 · ap strWave (k:=k+1) hw byO
   · rw[N.succ_mul];om
   · rw[(byO:j+4+3=j+7),add_mul k 2];om
 · rw[←shrA,(byO:m-3-(j+4)+4=m-3-j)]
   ap strWave (k:=k) hw byO
   · om
   · rw[N.succ_mul];om

pL surface {r e n t j:N}(hw:r+13≤2^e)(hj:j<4)
  (ha:2*2^e+3≤t+loss r e (j+1))(hb:t+loss r e (j+8)+n+4<4*2^e):
  ∀i<n,((wave r e (t+i) 11)>>>3)%8=2∨((wave r e (t+i) 11)>>>3)%8=5:=by
 iN i hi
 Hv hd:=bands (m:=11) (k:=2) (j:=j+1) (r:=r) (e:=e) (t:=t) (n:=n) hw byO ha hb i hi
 ds at hd
 rw[(byO:11-3-(j+1+4)=3-j)] at hd
 rw[shrD] at hd ⊢
 interval_cases j<;>om

private def defect (x:N):=x^^^(x>>>2)


noncomputable def clockSum (r:N):=
 τ r+τ (r+1)+τ (r+2)+τ (r+3)

/-- Sum the savings across all eight four-wait windows. The comparison
uses every phase in a progression of length 2^d. -/
theorem dyadic_wait_mass (r e d n:N)(hd:0<d)(hn:2*n≤2^e)
  (hw:r+13≤2^(e+d))(hl:2^(e+d)-2^e≤r+9)
  (hu:r+10≤2^(e+d)-2^e+2*n):
  clockSum (r+8)+2^e≤clockSum r+24*2^(e+d)+4*n+30:=by
 let E:=e+d
 let q:=(2:N)^E
 let D:=loss r E
 ch r+13≤q at hw
 Hv he (j:N) (hj:j≤11):D j+τ (r+j)=j*q+τ r:=
  sac ((wtLe r j E (by ch _≤q;om)).trans_eq (aCo ..))
 Hv h₄ (j:N) (hj:j≤7):D j+q≤D (j+4)+2:=loss4 (by ch _≤q;om)
 cx h
 Hv hm:D 8+D 9+D 10+D 11+4*n+30<D 0+D 1+D 2+D 3+8*q+2^e:=by
  ch clockSum r+24*q+4*n+30<clockSum (r+8)+2^e at h
  un clockSum at h
  Hv:=he 0 byD
  Hv:=he 1 byD
  Hv:=he 2 byD
  Hv:=he 3 byD
  Hv:=he 8 byD
  Hv:=he 9 byD
  Hv:=he 10 byD
  Hv:=he 11 byD
  so[aAs,az0,N.reduceAdd] at *
  om
 ob ⟨t,ht⟩:=free_slot D q (2^e) n (by simp[D,loss]) h₄ hm
 let v:=wave r E t 11>>>3
 Hv hv:2^(r+9)≤v∧v<2^(r+10):=by
  Hv hc:=(hitEx (r+11)).2
  Hv hh:=leadW (w:=r+10) (i:=τ (r+11)) byO byO
  un leading at hh
  rw[hc,(hitEx _).1,(byO:r+11+2-(r+10)=3),(byO:r+10-1=r+9)] at hh
  un v wave
  rw[itShr,←not_lt,itLt,itLt]
  om
 Hv hval:=xorB hv.1 hv.2 (show v>>>1<2^(r+9) by
  rw[shrD,dlm byD,←pa];go hv.2)
 ap trace_drop e d n (v^^^(v>>>1)) 3 hn byO
  ((p2L hl).trans hval.1) (hval.2.trans_le (p2L hu))
 iN i hi k hk
 Hv hk':(k+1)*2^e≤q:=by
  un q E;rw[aCo e d,pa];go mulR _ hk
 ob ⟨j,hj,ha,hb⟩:=ht k hk'
 Hv hh:=surface (r:=r) (e:=E) (t:=t+k*2^e) (n:=n) hw hj ha hb i hi
 Hv hv':Λ^[i+k*2^e] v=wave r E (t+k*2^e+i) 11>>>3:=by
  un v wave
  rw[←itShr,←itA,show
   i+k*2^e+(t+loss r E 11)=t+k*2^e+i+loss r E 11 by om]
 rw[←hv'] at hh
 rw[rowX,←itShr _ v 1,show 4=2^2 by decide,xorM,
  shrD _ 1]
 generalize Λ^[i+k*2^e] v=x at *
 rcases hh with hx|hx
 · rw[(byO:x%2^2=2),(byO:x/2^1%2^2=1)];decide
 · rw[(byO:x%2^2=1),(byO:x/2^1%2^2=2)];decide

/-- In the lower part of every dyadic band, some four consecutive
waits out of eleven beat three periods by a linear margin. -/
theorem eleven_wait_saving (r e a:N)(hl:4*2^e≤r+9)
  (hu:r+26+4*a≤6*2^e):
  ∃j≤7,τ (r+j+4)+a<τ (r+j)+3*2^(e+3):=by
 Hv hv:=dyadic_wait_mass r (e+2) 1 (2^e-2*a-8) byD
  (by rw[pa];om)
  (by rw[(byO:e+2+1=e+3),pa];om)
  (by rw[(byO:e+2+1=e+3),pa,pa];om)
  (by rw[(byO:e+2+1=e+3),pa,pa];om)
 cx h
 Hv hf (j:N) (hj:j≤3):τ (r+j)+6*2^(e+3)≤τ (r+8+j)+2*a:=by
  Hv h₁:=h j byO
  Hv h₂:=h (j+4) byO
  rw[←aAs r j 4,(byO:r+j+4+4=r+8+j)] at h₂
  om
 Hv:=hf 0 byD
 Hv:=hf 1 byD
 Hv:=hf 2 byD
 Hv:=hf 3 byD
 un clockSum at hv
 so[az0,(byO:e+2+1=e+3),pa 2 e] at *
 om

pL rows (e d i:N)(hd:0<d)(hi:i≤2^e):
  let m:=(2:N)^e
  let q:=(2:N)^(e+4+d)
  let r:=q-16*m-2
  clockSum (r+8*i)+16*m*i≤clockSum r+24*q*i+8*i^2+38*i:=by
 let m:=(2:N)^e
 let q:=(2:N)^(e+4+d)
 let r:=q-16*m-2
 Hv hs:2^(e+4)=16*m:=by un m;rw[pa];ring
 Hv hp:32*m≤q:=by
  Hv:=p2L ((byO:e+4+1≤e+4+d))
  rw[ps',hs] at this;ch 2*(16*m)≤q at this;om
 ch i≤m at hi
 ch clockSum (r+8*i)+16*m*i≤clockSum r+24*q*i+8*i^2+38*i
 induction i with
 |zero=>simp
 |succ i ih=>
   Hv hh:=dyadic_wait_mass (r+8*i) (e+4) d (4*i+4) hd byO
    (by ch _≤q;un r;om)
    (by ch q-2^(e+4)≤_;un r;om)
    (by ch _≤q-2^(e+4)+_;un r;om)
   rw[hs] at hh
   rw[N.mul_succ 8,←aAs r (8*i) 8]
   ch clockSum (r+8*i+8)+16*m≤clockSum (r+8*i)+24*q+4*(4*i+4)+30 at hh
   nl[hh,ih byO]

pL clkLo (r:N):4*τ r≤clockSum r:=by
 Hv h (j:N):=hit_lt.monotone (lar r j)
 Hv:=h 1
 Hv:=h 2
 Hv:=h 3
 un clockSum;om

/-- Halving the distance to the band endpoint uses twice as many phases. -/
private lemma tail_sum (e d:N)(hd:0<d):
  let m:=(2:N)^e
  let q:=(2:N)^(e+4+d)
  12*τ (q-2)+32*m^2≤3*clockSum (q-16*m-2)+144*q*m+228*m:=by
 induction e generalizing d with
 |zero=>
   let q:=(2:N)^(0+4+d)
   let r:=q-16-2
   Hv hp:32≤q:=p2L (byO:5≤0+4+d)
   Hv h:=grpRet r (0+4+d) 4 (by ch _≤q;un r;om)
   rw[show r+4*4=q-2 by un r;om] at h
   ch τ (q-2)≤τ r+(3*q+2)*4 at h
   ch 12*τ (q-2)+32≤3*clockSum r+144*q*1+228
   Hv:=clkLo r
   om
 |succ e ih=>
   let m:=(2:N)^e
   let q:=(2:N)^(e+1+4+d)
   Hv hp:64*m≤q:=by
    Hv:=p2L ((byO:e+6≤e+1+4+d))
    rw[pa,mCo] at this;go this
   Hv hh:=rows (e+1) d (2^(e+1)) hd lre
   Hv ht:=ih (d+1) byO
   ds at hh ht ⊢
   rw[(byO:e+4+(d+1)=e+1+4+d)] at ht
   rw[ps' 2 e] at hh ⊢
   rw[(byO:q-16*(2*m)-2+8*(2*m)=q-16*m-2)] at hh
   nl[hh,ht]

pL clkHi (r e:N)(hw:r+5≤2^e):
  clockSum r≤4*τ r+6*2^e:=by
 Hv h (j:N) (hj:j≤3):=wtLe r j e byO
 Hv:=h 1 byD
 Hv:=h 2 byD
 Hv:=h 3 byD
 un clockSum;om

theorem dyadic_ceiling (e:N)(he:2≤e):
  let q:=(2:N)^e
  288*τ (q-2)≤143*q^2+1206*q:=by
 Hv small (j:N) (hj:2≤j) (hk:j≤4):
   288*τ (2^j-2)≤143*(2^j)^2+1206*2^j:=by
  Hv:=propagate_dyadic_clock 2 10 byD (by
   ch 2*τ 2+10≤20;rw[time_two]) j hj
  Hv h:2^j≤16:=p2L hk
  Hv:=powL h 2
  om
 induction e,he using N.le_induction with
 |base=>go small 2 lre byD
 |succ e he ih=>
   bc hl:e<4
   · go small _ byO byO
   let m:=(2:N)^(e-4)
   let p:=(2:N)^e
   Hv hp:16*m=p:=by
    ch 2^4*2^(e-4)=2^e
    rw[←pa,asl byO]
   Hv hq:2^(e+1)=2*p:=ps' ..
   Hv hm:16≤p:=p2L (byO:4≤e)
   Hv h:=tail_sum (e-4) 1 byD
   ds at h ih ⊢
   rw[(byO:e-4+4+1=e+1),hq,hp,(byO:2*p-p=p)] at h
   Hv hu:=clkHi (p-2) (e+1) (by rw[hq];om)
   rw[hq] at hu ⊢
   ch 288*τ (p-2)≤143*p^2+1206*p at ih
   ch 12*τ (2*p-2)+32*m^2≤3*clockSum (p-2)+144*(2*p)*m+228*m at h
   rw[←hp] at h ih hu ⊢
   nl[h,ih,hu]

pL strAt (i r e:N)(hi:i≤τ r)
  (he:4≤e)(hl:2^e≤r+2)(hu:r+2<2*2^e):
  312192*i≤173781*(r+2)^2+2780460*(r+2):=by
 let q:=(2:N)^e
 let m:=(2:N)^(e-4)
 let j:=r+2-q
 let b:=min (j/8) m
 Hv hm:16*m=q:=by
  ch 2^4*2^(e-4)=2^e
  rw[←pa,asl he]
 ch q≤r+2 at hl
 ch r+2<2*q at hu
 Hv hq:16≤q:=p2L he
 Hv hj:r+2=q+j:=by un j;om
 Hv hb:8*b≤j∧(j≤8*b+7∨16*b=q):=by un b;om
 Hv ht:=dyadic_ceiling e byO
 ch 288*τ (q-2)≤143*q^2+1206*q at ht
 Hv hp:2^(e+1)=2*q:=ps' ..
 Hv hs:=rows (e-4) 1 b byD (min_le_right ..)
 ds at hs
 rw[(byO:e-4+4+1=e+1),hp,hm,(byO:2*q-q=q)] at hs
 Hv h₀:=clkHi (q-2) (e+1) (by rw[hp];om)
 rw[hp] at h₀
 Hv h₁:=clkLo (q-2+8*b)
 Hv h₂:=bandUp (q-2+8*b) (e+1) (j-8*b) (by rw[hp];om)
 rw[hp,(byO:q-2+8*b+(j-8*b)=r)] at h₂
 Hv h₃:(8*b)^2+q*j≤j^2+q*(8*b)+7*q:=by
  rcases hb.2 with h|h
  · nlinarith [mulR q h,powL hb.1 2]
  · rw[←h];zify;nlinarith [sq_nonneg ((j:ℤ)-8*b)]
 Hv ha:j-8*b+8*b=j:=sac hb.1
 Hv hc:288*i+271*q^2≤405*q*(r+2)+9*(r+2)^2+2565*(r+2):=by
  rw[hj]
  nl[hi,ht,hs,h₀,h₁,h₂,h₃,ha,cgA (q*·) ha,hb.1,n0L j]
 zify at hc ⊢
 nl[hc,sq_nonneg (542*(q:ℤ)-405*((r:ℤ)+2))]

/-- A bound without a constant offset. The starting index is sharp. -/
theorem uniform_surplus {k:N}(hk:110≤k):
  1437*k≤400*(2*O k-k)^2:=by
 bc hf:k<203
 · Hv h:∀a:Fin 93, let j:=a.val+110
       1437*j≤400*(2*O j-j)^2:=byK
   simpa only [sac hk] using h ⟨k-110,byO⟩
 bc hl:k≤5223870
 · Hv:=(density_through_6965160 (k:=k) byO).1 hl
   Hv hh:2*k≤15*(2*O k-k):=byO
   nl[powL hh 2,mulR k (not_lt.mp hf)]
 ob ⟨i,hi,ho⟩:=lastSh (byO:3≤k)
 ob ⟨r,hr,hr'⟩:=nextH i
 rw[hr'] at hi ho
 Hv hm:16≤r+2:=by
  cx h
  Hv:=hit_lt.monotone ((byO:r≤14))
  Hv hh:=three_period_prefix_clock (τ 14)
  rw[(hitEx 14).2] at hh
  om
 ob ⟨e,he,hw₁,hu⟩:=dyad (E:=4) hm
 Hv hw:=strAt i r e hr he hw₁ (by rwa [ps'] at hu)
 Hv hs:696511≤2*O k-k:=by
  Hv:=raw_surplus_drawdown (byD:3≤5223870) (not_le.mp hl).le
  Hv:=(density_through_6965160 (k:=5223870) byD).1 lre
  om
 Hv hh:4*(r+2)≤2*O k-k+8:=byO
 generalize 2*O k-k=z at hs hh ⊢
 nl[hw,hs,hh,hi,powL hh 2,mulR z hs,n0L r]

theorem surplus_from_110 {k:N}(hk:110≤k):
  359*k≤100*(2*O k-k)^2:=by Hv:=uniform_surplus hk;om

theorem surplus_cutoff:100*(2*O 109-109)^2<359*109:=byK

theorem surplus_peaks (H:N):∃k≥H,
  145*k≤36*(2*O k-k)^2:=by
 let e:=H+20
 let q:=(2:N)^e
 let r:=q-2
 let i:=τ r
 Hv hm:1048576≤q:=p2L (show 20≤e by un e;om)
 Hv hH:H<q:=(show H≤e by un e;om).trans_lt lt2
 Hv h:=dyadic_ceiling e (by un e;om)
 ch 288*i≤143*q^2+1206*q at h
 Hv ht:=fTime i
 rw[(hitEx r).2] at ht
 Hv ho:=odd_identity i
 Hv hi:r≤ i:=hit_lt.id_le r
 Hv hr:r+2=q:=by un r;om
 rf ⟨T7 i,byO,?_⟩
 Hv hs:4*q≤2*O (T7 i)-T7 i+7:=byO
 Hv hk:36*T7 i≤143*q^2+1062*q+396:=byO
 generalize 2*O (T7 i)-T7 i=z at hs ⊢
 zify at hs hm hk ⊢
 nl[hs,hm,hk,mul_nonneg (sub_nonneg.mpr hs)
  ((byO:(0:ℤ)≤z+4*(q:ℤ)-7)),mul_nonneg (sub_nonneg.mpr hm)
  ((byO:(0:ℤ)≤(q:ℤ)))]

theorem strip_clock (e:N):
  let m:=(2:N)^e
  τ (64*m-2)≤2047*m^2+226*m:=by
 bc h:e<3
 · Hv hh:=propagate_dyadic_clock 2 10 byD (by
     ch 2*τ 2+10≤20;rw[time_two]) (e+6) byO
   rw[pa,mCo (2^e),show (2:N)^6=64 by decide] at hh
   ds
   Hv hm:2^e≤4:=p2L (byO:e≤2)
   nl[hh,mulR (2^e) hm,n0L (2^e)]
 Hv hs:=dyadic_ceiling (e+6) byO
 ds at hs ⊢
 rw[pa,mCo (2^e),show (2:N)^6=64 by decide] at hs
 Hv hm:8≤2^e:=p2L (byO:3≤e)
 nl[hs,mulR (2^e) hm]

theorem strip_surplus (H:N):∃k≥H,
  2049*k≤512*(2*O k-k)^2:=by
 ob ⟨k,hk,h⟩:=surplus_peaks H
 go ⟨k,hk,byO⟩

theorem strip_uniform {k:N}(hk:3≤k):
  4097*k≤1152*(2*O k-k+32)^2:=by
 bc h:110≤k
 · Hv:=surplus_from_110 h
   generalize 2*O k-k=z at *
   nlinarith [n0L z]
 go ((byO:4097*k≤1152*32^2)).trans
  (mulL _ (powL byO 2))

/-! Earlier surplus estimates follow from the same clock. -/

theorem quadratic_surplus {k:N}(hk:3≤k):
  let e:=2*O k+6-k
  2*k<(e+4)*(e+8)+20:=by
 ob ⟨i,ht,hc⟩:=lastSh hk
 Hv hh:=fastCount_quadratic i
 ds
 Hv hs:4*F i≤2*O k+6-k:=byO
 generalize 2*O k+6-k=z at *
 nl[ht,hh,hs,powL hs 2,n0L (F i)]

theorem paired_prefix_surplus {k:N}(hk:3≤k):
  let s:=2*O k-k
  8*k≤3*(s+4)^2+112:=by
 ob ⟨i,ht,hc⟩:=lastSh hk
 ds
 Hv hs:4*F i≤2*O k-k:=byO
 generalize 2*O k-k=z at *
 nl[ht,paired_prefix_clock i,hs,powL hs 2]

theorem quadratic_surplus_dyadic {k:N}(hk:3≤k):
  let e:=2*O k+6-k
  8*k<3*(e+8)^2+80:=by
 Hv hh:=paired_prefix_surplus hk
 ds at hh ⊢
 Hv h:2*O k-k+4+4≤2*O k+6-k+8:=byO
 Hv:=powL h 2
 generalize 2*O k-k+4=z at *
 nl[this,hh,n0L z]

theorem three_period_prefix_surplus {k:N}(hk:3≤k):
  32*k+976≤9*(2*O k-k+12)^2:=by
 ob ⟨i,ht,hc⟩:=lastSh hk
 Hv hs:4*F i≤2*O k-k:=byO
 generalize 2*O k-k=z at *
 nl[ht,three_period_prefix_clock i,hs,powL hs 2]

theorem four_prefix_surplus {k:N}(hk:3≤k):
  16*k≤5*(2*O k-k+15)^2:=by
 Hv h:=three_period_prefix_surplus hk
 generalize 2*O k-k=z at *
 nl[h,n0L z,n0L (z^2)]

theorem three_period_surplus_arbitrarily_late (H:N):∃k≥H,
  4*k+4293132260≤(2*O k-k+3)^2:=by
 ob ⟨k,hk,h⟩:=surplus_peaks (H+36*4293132260)
 rf ⟨k,byO,?_⟩
 generalize 2*O k-k=z at *
 nl[hk,h,n0L z,n0L H]

theorem paired_surplus_arbitrarily_late (H:N):∃k≥H,
  3*k+3≤(2*O k-k-1)^2:=by
 ob ⟨k,hk,h⟩:=three_period_surplus_arbitrarily_late H
 rf ⟨k,hk,?_⟩
 generalize 2*O k-k=z at *
 Hv hz:z+3≤z-1+4:=byO
 Hv:=powL hz 2
 generalize z-1=y at *
 zify at h this ⊢
 nlinarith [sq_nonneg ((y:ℤ)-12)]

theorem surplus_at_arbitrarily_late_stages (H:N):∃k≥H,
  3*k+7≤(2*O k+3-k)^2:=by
 ob ⟨k,hk,h⟩:=three_period_surplus_arbitrarily_late H
 Hv hp:k≤2*O k:=by
  cx hn
  rw[N.sub_eq_zero_of_le hn.le] at h
  om
 go ⟨k,hk,by rw[(byO:2*O k+3-k=2*O k-k+3)];om⟩

theorem four_surplus_arbitrarily_late (H:N):∃k≥H,
  32*k+1056≤9*(2*O k-k+3)^2:=by
 ob ⟨k,hk,h⟩:=three_period_surplus_arbitrarily_late H
 go ⟨k,hk,byO⟩

/-! Sparse return tests. At scale e, each test uses at most 33 pairs of
bits, even though the last test is 8*2^e steps from the launch. -/

def probes:N→Finset N
 | 0=>Icc 1 8
 | e+1=>probes e∪(Icc 9 16).image (·*2^e)

theorem probes_spec (e:N):
  probes e⊆Icc 1 (8*2^e)∧(probes e).card=8+8*e:=by
 induction e with
 |zero=>simp[probes]
 |succ e ih=>
   let T:=(Icc 9 16).image (·*2^e)
   Hv hb (t) (ht:t∈T):8*2^e<t∧t≤8*2^(e+1):=by
    ob ⟨j,hj,rfl⟩:=mIm.mp ht
    rw[mIc] at hj
    Hv:=mulR (2^e) hj.1
    Hv:=mulR (2^e) hj.2
    Hv:=pos2 e
    rw[ps'] at *
    om
   Hv hd:Disjoint (probes e) T:=disjoint_left.mpr fun t ht hu=>
    not_lt.mpr (mIc.mp (ih.1 ht)).2 (hb t hu).1
   rw[probes,card_union_of_disjoint hd,ih.2,card_image_of_injective _
    (fun _ _ h=>N.eq_of_mul_eq_mul_right byP h),N.card_Icc]
   ct
   · iN t ht
     rcases mem_union.mp ht with h|h
     · Hv:=mIc.mp (ih.1 h);rw[mIc,ps'];om
     · Hv:=hb _ h;rw[mIc];om
   · om

theorem sampled_jump (e j v:N):
  Λ^[j*2^e] v=(jump (2^e))^[j] v:=by
 rw[mCo,iterate_mul,show Λ^[2^e]=jump (2^e) from funext (linear_pow e)]

theorem return_of_pair {u:Mark}{e:N}
  (h:((2*u.val+1)>>>2^e)%4=((2*u.val+1)>>>(2^e+2^e))%4):
  markGap u≤2^e:=by
 cx hn
 ap preM (pos2 e) hn
 Hv:=u.property
 rw[linear_pow,jump]
 generalize hv:2*u.val+1=v at h ⊢
 rw[show 4=2^2 by decide,xorM,xorM,
  h,xa7,xs7,xz7]
 om

noncomputable def missed (n e:N):=
 ((rg n).filter fun r=>∀t∈probes e,
  (Λ^[t] (2*(H7 r).val+1))%4≠3).card

noncomputable def capped (n e:N):=
 ∑r∈rg n,min (8*2^e) (markGap (H7 r))

pL capSt (n e b:N):
  capped n b≤capped n e+(8*2^b-8*2^e)*missed n e:=by
 un capped missed
 rw[card_eq_sum_ones,mul_sum,sum_filter,←sad]
 ap sls
 iN r _
 split
 · om
 · rename_i h
   push Not at h
   ob ⟨t,ht,hh⟩:=h
   Hv:=mIc.mp ((probes_spec e).1 ht)
   Hv hg:markGap (H7 r)≤t:=le_of_not_gt fun hm=>preM this.1 hm hh
   om

pL capAll {n e:N}(h:n+2≤8*2^e):capped n e=τ n:=by
 induction n with
 |zero=>simp[capped,hitTime]
 |succ n ih=>
   Hv ht:=wtLe n 1 (3+e) (by rw[pa];om)
   rw[pa,hitTime] at ht
   rw[capped,sum_range_succ,←capped,ih byO,hitTime,min_eq_right byO]

/-- A single test depth per square scale suffices for a 2/3 power. -/
theorem clock_of_sparse_probes (e:N)(h:missed (4^e) e≤2^e):
  τ (4^e)≤12*(2^e)^3:=by
 Hv hq (d:N):(4:N)^d=(2^d)^2:=by rw[←pm,mCo,pm];rfl
 Hv hb:capped (4^e) e≤4^e*(8*2^e):=by
  un capped
  simpa using (sum_le_card_nsmul (rg (4^e)) (fun r=>min (8*2^e) (markGap (H7 r)))
   (8*2^e) (fun _ _=>min_le_left ..))
 cases e with
 |zero=>rw[←capAll (e:=0) byD];om
 |succ e=>
   Hv hh:=capSt (4^(e+1)) (e+1) (e+e+1)
   Hv hx:8*2^(e+e+1)=4*4^(e+1):=by rw[hq,ps 2 (e+e),pa,ps];ring
   Hv ht:0<(4:N)^(e+1):=byP
   rw[capAll (by rw[hx];om),hx] at hh
   rw[hq] at hb hh h ⊢
   nl[hb,hh,N.mul_le_mul (subL (4*(2^(e+1))^2) (8*2^(e+1))) h]

theorem surplus_two_thirds (h:∃E,∀e≥E,missed (4^e) e≤2^e):
  ∃K,∀k≥K,k^2≤9216*(2*O k-k)^3:=by
 ob ⟨E,hE⟩:=h
 rf ⟨8*τ (4^E+3)+11,fun k hk=>?_⟩
 ob ⟨i,hi,ho⟩:=lastSh (byO:3≤k)
 ob ⟨r,hr,hr'⟩:=nextH i
 rw[hr'] at hi ho
 Hv hl:4^E+3<r:=hit_lt.lt_iff_lt.mp byO
 Hv hn:3<r:=(N.le_add_left ..).trans_lt hl
 let e:=log 4 r
 Hv he:E≤e:=(lgL byD byO).mpr byO
 Hv hq:4^(e+1)≤4*r:=by rw[ps'];go mulL _ (plg _ byO)
 Hv ht:=(hit_lt.monotone (lgP (byD:1<4) r).le).trans
  (clock_of_sparse_probes (e+1) (hE _ byO))
 ch τ r≤12*(2^(e+1))^3 at ht
 Hv hs:k≤8*(12*(2^(e+1))^3):=byO
 Hv hp:(2^(e+1))^2≤2*O k-k:=by
  rw[←pm,mCo,pm,show 2^2=4 by rfl];om
 go (powL hs 2).trans (by
  rw[show (8*(12*(2^(e+1))^3))^2=9216*((2^(e+1))^2)^3 by ring]
  go mulL _ (powL hp 3))

theorem linear_clock_of_probes {n:N}(hn:0<n)(h:capped n 0≤3*n)
  (hm:∀e,12*8^e*missed n e≤n):τ n<4*n:=by
 Hv hs (e:N):4^e*capped n e+n≤4^e*(4*n):=by
  induction e with
  |zero=>simp;om
  |succ e ih=>
    Hv hc:=capSt n e (e+1)
    rw[ps',(byO:8*(2*2^e)-8*2^e=8*2^e)] at hc
    Hv hd:=hm e
    rw[show 8^e=4^e*2^e by rw[←mul_pow];rfl] at hd
    rw[ps']
    nl[ih,hd,mulL (4*4^e) hc,hn]
 Hv hh:=hs (n+2)
 rw[capAll (by Hv:=lt2 (n:=n+2);om)] at hh
 go N.lt_of_mul_lt_mul_left ((byO:4^(n+2)*τ n<4^(n+2)*(4*n)))

pL hitSt {r m:N}(h:r≤m):τ r+m≤τ m+r:=by
 induction m,h using N.le_induction with
 |base=>go lre
 |succ m _ ih=>Hv:τ m<τ (m+1):=hit_lt (lss m);om

theorem density_of_probes (h:∃E,∀e≥E,∀a:N,2≤a→a≤3 →
  let n:=a*2^e
  capped n 0≤3*n∧∀b,12*8^b*missed n b≤n):S0102:=by
 ob ⟨E,hE⟩:=h
 ap density_iff_hit_deadlines.mpr
 rf ⟨2^(E+1),fun r hr=>?_⟩
 ob ⟨_|e,he,hlo,hhi⟩:=dyad hr
 · om
 rw[ps'] at hlo
 rw[ps',ps'] at hhi
 obtain ⟨n,hs,hu,hh⟩:∃n,r≤n∧2*n≤3*r∧τ n<4*n:=by
  bc hl:r≤3*2^e
  · ob ⟨hc,hm⟩:=hE e byO 3 byD lre
    go ⟨_,hl,byO,linear_clock_of_probes byP hc hm⟩
  · ob ⟨hc,hm⟩:=hE (e+1) byO 2 lre byD
    rf ⟨2*2^(e+1),by rw[ps'];om,by rw[ps'];om,
     linear_clock_of_probes byP hc hm⟩
 Hv:=hitSt hs
 split<;>om

/-- Charge only the part of each wait beyond the first 16 steps. -/
noncomputable def tailCost (n m:N):=∑b∈rg m,2^b*missed n (b+1)

theorem tail_clock (n m:N)(hn:n+2≤16*2^m):
  τ n≤capped n 1+16*tailCost n m:=by
 Hv aux (b:N):capped n (b+1)≤capped n 1+16*tailCost n b:=by
  induction b with
  |zero=>simp[tailCost]
  |succ b ih=>
    Hv hc:=capSt n (b+1) (b+1+1)
    rw[ps' 2 (b+1),ps' 2 b,show
     8*(2*(2*2^b))-8*(2*2^b)=16*2^b by om,mAs 16 (2^b)] at hc
    rw[tailCost,sum_range_succ,←tailCost]
    om
 rw[←capAll (n:=n) (e:=m+1) (by rw[ps'];om)]
 go aux m

theorem density_of_tail_cost (h:∃E,∀e≥E, let n:=(2:N)^e
  4*capped n 1+64*tailCost n (e-3)≤13*n):S0102:=by
 ob ⟨E,hE⟩:=h
 ap density_iff_hit_deadlines.mpr
 rf ⟨2^(E+3)+1,fun r hr=>?_⟩
 ob ⟨d,he,hl,hs⟩:=dyad ((byO:2^(E+3)≤r-1))
 let e:=d+1
 ch r-1<2^e at hs
 Hv:=pos2 (E+3)
 Hv hu:2^e≤2*(r-1):=by rw[ps'];om
 Hv hx:2^(e-3)*8=2^e:=by
  rw[show 8=2^3 by rfl,←pa,sac (by un e;om)]
 Hv hh:=tail_clock (2^e) (e-3) byO
 Hv hc:=hE e (by un e;om)
 Hv:=hitSt ((byO:r≤2^e))
 ds at hc
 split<;>om

theorem tail_series (n m:N)(h:∀b<m,64*(b+1)*(b+2)*2^b*missed n (b+1)≤n):
  64*(m+1)*tailCost n m≤m*n:=by
 induction m with
 |zero=>simp[tailCost]
 |succ m ih=>
   Hv hi:=ih (fun b hb=>h _ byO)
   Hv hh:=h m byO
   rw[tailCost,sum_range_succ,←tailCost]
   ap canM _ ((byO:0<m+1))
   nl[mulL (m+2) hi,hh]

theorem density_of_summable_misses (h:∃E,∀e≥E, let n:=(2:N)^e
  capped n 1≤3*n∧∀b<e-3,64*(b+1)*(b+2)*2^b*missed n (b+1)≤n):
  S0102:=by
 ob ⟨E,hE⟩:=h
 ap density_of_tail_cost
 rf ⟨E,fun e he=>?_⟩
 ob ⟨hc,hm⟩:=hE e he
 Hv ht:=tail_series _ _ hm
 ds
 Hv:64*tailCost (2^e) (e-3)≤2^e:=by
  ap canM _ ((byO:0<e-3+1))
  nl[ht,n0L (2^e)]
 om

/-- All pairs read at successive phases are independent over a full word. -/
theorem pair_trace_bijective (n:N):
  Bijective (fun (v:Fin (4^n))(t:Fin n)=>
   (⟨(Λ^[t.val] v.val)%4,byO⟩:Fin 4)):=by
 ap (Fintype.bijective_iff_injective_and_card _).mpr
 rf ⟨?_,by simp⟩
 iN a b h
 Hv hx:2^(2*n)∣a.val^^^b.val:=by
  ap (linear_zero_trace_iff ..).mp
  iN j hj
  Hv ht:(Λ^[j] a.val)%4=(Λ^[j] b.val)%4:=
   cgA Fin.val (congrFun h ⟨j,hj⟩)
  rw[rowX]
  go dvdM.mp ((loEq 2 _ _).mpr ht)
 rw[loEq,pm,show 2^2=4 by rfl,mEL a.isLt,mEL b.isLt] at hx
 go Fin.ext hx

/-- Count all launches ending in 111 that miss every sparse test. -/
theorem probe_mass (e n:N)(hn:8*2^e<n):
  (univ.filter fun v:Fin (4^n)=>v.val%8=7 ∧
   ∀t∈probes e,(Λ^[t] v.val)%4≠3).card=3^(7+8*e)*4^(n-(9+8*e)):=by
 let S:=probes e
 Hv h₁:1∈S:=by
  un S
  clear hn
  induction e with
  |zero=>decide
  |succ e ih=>rw[probes];go mem_union_left _ ih
 Hv hb (t) (ht:t∈S):1≤t∧t<n:=by
  Hv:=mIc.mp ((probes_spec e).1 ht);om
 Hv h₀:0∉S:=fun h=>(by Hv:=hb 0 h;om)
 Hv hn':=(hb 1 h₁).2
 let A:=fun t:N=>if t=0 then ({3}:Finset (Fin 4)) else
  if t=1 then {1} else if t∈S then univ.erase 3 else univ
 let f:=Equiv.ofBijective _ (pair_trace_bijective n)
 trans (Fintype.piFinset (fun i:Fin n=>A i.val)).card
 · ap card_equiv f
   iN v
   rw[mf,Fintype.mem_piFinset]
   Hv hl:v.val%8=7∧Λ v.val%4≠3↔v.val%4=3∧Λ v.val%4=1:=by
    rw[linPair,(byO:v.val%8=v.val%16%8),(byO:v.val%4=v.val%16%4)]
    go (show ∀z:Fin 16,z.val%8=7∧Λ z.val%4≠3 ↔
     z.val%4=3∧Λ z.val%4=1 by decide +kernel) ⟨_,byO⟩
   Hv he (i:Fin n):(f v i).val=(Λ^[i.val] v.val)%4:=rfl
   ct
   · rintro ⟨_,ha,h⟩ i
     Hv hx:=hl.mp ⟨ha,h 1 h₁⟩
     so[A]
     split
     · rename_i hi;rw[mem_singleton];ap Fin.ext;rw[he,hi];go hx.1
     split
     · rename_i hi;rw[mem_singleton];ap Fin.ext;rw[he,hi];go hx.2
     split
     · rename_i hi;go mem_erase.mpr ⟨fun hv=>h _ hi ((he i).symm.trans
         (cgA Fin.val hv)),mem_univ _⟩
     go mem_univ _
   · iN h
     Hv h0:f v ⟨0,byO⟩=3:=by simpa [A] using h ⟨0,byO⟩
     Hv h1:f v ⟨1,hn'⟩=1:=by simpa [A] using h ⟨1,hn'⟩
     Hv hx:=hl.mpr ⟨cgA Fin.val h0,cgA Fin.val h1⟩
     rf ⟨mem_univ _,hx.1,fun t ht=>?_⟩
     bc h1:t=1
     · subst t;go hx.2
     ch t∈S at ht
     Hv hu:=hb _ ht
     Hv hv:=h ⟨t,hu.2⟩
     so[A,show t≠0 by om,h1,ht,↓reduceIte,mem_erase] at hv
     go fun heq=>hv.1 (Fin.ext heq)
 rw[Fintype.card_piFinset,Fin.prod_univ_eq_prod_range (fun i=>(A i).card)]
 Hv hh:insert 0 S⊆rg n:=by
  iN t ht;rw[mem_insert] at ht
  go mr.mpr (ht.elim (by rintro rfl;om) (fun h=>(hb _ h).2))
 rw[←prod_sdiff hh,prod_insert h₀,←mul_prod_erase S _ h₁]
 Hv hS:S.card=8+8*e:=(probes_spec e).2
 Hv ha:∏ t∈S.erase 1,(A t).card=∏ _t∈S.erase 1,3:=by
  ap prod_congr rfl
  iN t ht
  ob ⟨h,h'⟩:=mem_erase.mp ht
  Hv:=hb _ h'
  simp[A,show t≠0 by om,h,h',card_erase_of_mem]
 Hv hb':∏ t∈rg n \ insert 0 S,(A t).card=∏ _t∈rg n \ insert 0 S,4:=by
  ap prod_congr rfl
  iN t ht
  Hv hx:=(mem_sdiff.mp ht).2
  so[mem_insert,not_or] at hx
  simp[A,hx.1,show t≠1 by rintro rfl;go hx.2 h₁,hx.2]
 rw[ha,hb',prod_const,prod_const,card_erase_of_mem h₁,card_sdiff_of_subset hh,cr,
  cin h₀,hS,(byO:8+8*e-1=7+8*e),(byO:8+8*e+1=9+8*e)]
 simp[A,mCo]

/-- Read one bit at each power-of-two offset from the leading one. -/
def phaseBits (b i:N)(j:Fin b):Fin 2:=
 ⟨leading (2^j.val+1) i%2,byO⟩

theorem phaseBits_dvd {b i j:N}(hj:2^b≤2*(F j+1))(hji:j≤ i)
  (h:phaseBits b i=phaseBits b j):2^b∣i-j:=by
 induction b with
 |zero=>simp
 |succ b ih=>
   rw[ps'] at hj
   Hv hd:=ih byO (funext fun k=>congrFun h k.castSucc)
   Hv hw:∀a,j≤a→leading (2^b+1) a/2=leading (2^b) a:=by
    iN a ha
    Hv:=F_mono ha
    un leading
    rw[(byO:F a+2-2^b=F a+2-(2^b+1)+1),shrA,
     shrD _ 1,pow_one]
   Hv hu:leading (2^b) i=leading (2^b) j:=by
    cases b with
    |zero=>
      Hv:=leadW (w:=1) (i:=i) byD byO
      Hv:=leadW (w:=1) (i:=j) byD byO
      so[pow_zero];om
    |succ b=>go (leading_eq_iff (b:=b) (by rw[ps'];Hv:=pos2 b;om)
        lre byO hji).mpr hd
   Hv hl:leading (2^b+1) i%2=leading (2^b+1) j%2:=
    cgA Fin.val (congrFun h ⟨b,byO⟩)
   ap (leading_eq_iff (lss (2^b)) (by
    rw[ps'];Hv:=pos2 b;om) byO hji).mp
   ch leading (2^b+1) i=leading (2^b+1) j
   Hv:=hw i hji
   Hv:=hw j lre
   om

theorem phaseBits_bijective (b t:N)(ht:2^b≤2*(F t+1)):
  Bijective (fun i:Fin (2^b)=>phaseBits b (t+i.val)):=by
 ap (Fintype.bijective_iff_injective_and_card _).mpr
 rf ⟨?_,by simp⟩
 suffices ∀i j:Fin (2^b),j≤ i→phaseBits b (t+i.val)=phaseBits b (t+j.val)→i=j by
  iN i j h
  rcases le_total j i with h'|h'
  · go this _ _ h' h
  · go (this _ _ h' h.symm).symm
 iN i j hji h
 Hv:=F_mono (lar t j.val)
 Hv hd:=phaseBits_dvd byO byO h
 Hv:=N.eq_zero_of_dvd_of_lt hd byO
 go Fin.ext byO

theorem phaseBits_iff {b i j:N}(hj:2^b≤2*(F j+1))(hji:j≤ i):
  phaseBits b i=phaseBits b j↔2^b∣i-j:=by
 rf ⟨phaseBits_dvd hj hji,fun h=>?_⟩
 ob ⟨a,ha⟩:=(phaseBits_bijective b i (by Hv:=F_mono hji;om)).2
  (phaseBits b j)
 Hv hd:=phaseBits_dvd hj byO ha
 rw[(byO:i+a.val-j=i-j+a.val),←N.dvd_add_iff_right h] at hd
 simpa [N.eq_zero_of_dvd_of_lt hd a.isLt] using ha

theorem phase_zero {i:N}(hi:89≤ i):phaseBits 6 i=0↔i%64=3:=by
 Hv ha:phaseBits 6 131=0:=by funext j;fin_cases j<;>decide +kernel
 Hv ht:31≤F 89:=byK
 rw[←ha]
 rcases le_total 131 i with h|h
 · rw[phaseBits_iff (by Hv:=F_mono (byD:89≤131);om) h];om
 · rw[eq_comm,phaseBits_iff (by Hv:=F_mono hi;om) h];om

theorem weak_iff {a b:N}(h:a%2^115=b%2^115):σ 64 a<14↔σ 64 b<14:=by
 ct<;>iN ha<;>cx hb
 · Hv:=shorts_stable (n:=64) (.inr byO) h.symm;om
 · Hv:=shorts_stable (n:=64) (.inr byO) h;om

theorem weak_sharp:σ 64 86=13∧σ 64 (86+2^114)=14:=byK

/-- One 115-bit test at the chosen phase of each 64-block window. -/
def weakWindows (n:N)(z:Fin 6→Fin 2):=
 ((rg n).filter fun i=>phaseBits 6 i=z∧σ 64 (β i%2^115)<14).card

pL wkMono {m n:N}(h:m≤n)(z:Fin 6→Fin 2):
  weakWindows m z≤weakWindows n z:=
 clc (filter_subset_filter _ (range_mono h))

theorem phase_floor (t m:N)(ht:31≤F t)(z:Fin 6→Fin 2)(hz:phaseBits 6 t=z):
  14*m≤F (t+64*m)+14*weakWindows (t+64*m) z:=by
 Hv hp (j:N):phaseBits 6 (t+64*j)=z:=by
  rw[←hz,phaseBits_iff byO byO]
  om
 induction m with
 |zero=>simp
 |succ m ih=>
   rw[N.mul_succ 64,←aAs]
   let i:=t+64*m
   Hv hh:=shorts_from_71 64 i
   Hv hl:=wkMono ((byO:i≤ i+64)) z
   bc h:σ 64 (β i%2^115)<14
   · Hv hs:weakWindows (i+1) z=weakWindows i z+1:=by
       Hv he:phaseBits 6 i=z:=hp m
       un weakWindows
       rw[range_add_one,filter_insert,ifL (And.intro he h),cin (by simp)]
     Hv:=wkMono ((byO:i+1≤ i+64)) z
     un i at *;om
   · rw[weak_iff (a:=β i%2^115) (b:=β i) (modM ..)] at h
     un i at *;om

/-- At each large scale one phase suffices. Its choice may vary with e. -/
theorem density_of_one_phase
  (h:∃E,∀e≥E,∃z,768*weakWindows (2^e) z≤2^e):S0102:=by
 ob ⟨E,hE⟩:=h
 ap by_margin
 rf ⟨2^E+200000,fun i hi=>?_⟩
 ob ⟨d,he,hl,hs⟩:=dyad ((byO:2^E≤ i))
 let e:=d+1
 ch i<2^e at hs
 Hv:=pos2 E
 Hv hu:2^e≤2*i:=by rw[ps'];om
 ob ⟨z,hz⟩:=hE e (by un e;om)
 Hv ht:31≤F 89:=byK
 ob ⟨a,ha⟩:=(phaseBits_bijective 6 89 byO).2 z
 let t:=89+a.val
 let m:=(i-t)/64
 Hv h₁:t+64*m≤ i:=by un m t;om
 Hv h₂:=phase_floor t m (ht.trans (F_mono (lar ..))) z ha
 Hv:=F_mono h₁
 Hv:=wkMono (h₁.trans hs.le) z
 un m t at *
 om

/-- Indicator for the two-state counting recurrence. -/
private def few (n k v:N):=if σ n v<k then 1 else 0

private def counts:N→N→N×N
 | 0,k=>(if k=0 then 0 else 1,if k=0 then 0 else 1)
 | n+1,k=>
   let a:=counts n (k-1)
   let b:=counts n k
   (2*(a.1+a.2),b.1+3*b.2)

pL counts_eq (n k:N):
  fiber n 0 (few n k)=(counts n k).1 ∧
  ∀d,0<d→d<4→fiber n d (few n k)=(counts n k).2:=by
 Hv h (n k a b:N) (hm:a%2^(2*n)=b%2^(2*n)):few n k a=few n k b:=by
  un few;rw[shMod lre hm]
 induction n generalizing k with
 |zero=>cases k<;>simp[counts,fiber,cube,few,sh7]
 |succ n ih=>
   ct
   · Hv he (a:N):few (n+1) k (4*a+0)=few n (k-1) (δ (4*a+0)):=by
       so[few,sh7,N.mul_mod_right,az0,↓reduceIte]
       split_ifs<;>om
     rw[counts,←(ih (k-1)).1,←(ih (k-1)).2 2 byD byD,
      ←sumSh _ _ (h n (k-1))]
     un fiber;simp_rw[he]
   · iN d hd hf
     Hv he (a:N):few (n+1) k (4*a+d)=few n k (δ (4*a+d)):=by
      so[few,sh7,ifR (byO:(4*a+d)%4≠0),za0]
     Hv hi:=(ih k).2
     trans fiber (n+1) d (fun v=>few n k (δ v))
     · un fiber;simp_rw[he]
     rw[sumLg n d hd hf _ (h n k),(ih k).1,hi 1 byD byD,
      hi 2 byD byD,hi 3 byD byD,counts]
     ds;om

theorem weak_window_mass :
  ((rg (2^115)).filter fun v=>σ 64 v<14).card=2092611599256123509713851299723973:=by
 Hv hm:=cubeBlk 64 (few 64 14) (fun a b h=>by un few;rw[shMod lre h])
 ob ⟨ha,hb⟩:=counts_eq 64 14
 rw[ha,hb 1 byD byD,hb 2 byD byD,hb 3 byD byD,
  show counts 64 14=(10174208045597360558350422639575334912,19465496279609098202651018916593270784)
   by decide +kernel] at hm
 rw[card_eq_sum_ones,sum_filter]
 ch cube 115 (few 64 14)=_
 Hv hs:=cubeSc 115 13 (few 64 14) (fun a b h=>by so[few,weak_iff h])
 ch cube (2*64) (few 64 14)=_ at hs
 rw[hs] at hm
 ds at hm
 om

/-- A start fails if no nonempty prefix through m reaches one third. -/
def stalled (m v:N):Prop:=∀j∈Icc 1 m,3*σ j v<j

instance (m v:N):Decidable (stalled m v):=by un stalled;infer_instance

theorem stalled_orbit (m i:N):
  stalled m (β i)↔∀j∈Icc 1 m,3*F (i+j)<3*F i+j:=by
 un stalled
 go forall_congr' fun j=>forall_congr' fun _=>by
  Hv:=shorts_from_71 j i
  om

def stalls (g:N→N)(n:N):=((rg n).filter fun i=>stalled (g i) (β i)).card

pL stMono (g:N→N){a b:N}(h:a≤b):stalls g a≤stalls g b:=
 clc (filter_subset_filter _ (range_mono h))

/-- A successful jump may overshoot the endpoint. Charge only the uncovered part. -/
theorem recovery_cut (g:N→N){s n:N}(hs:s≤n):
  let a:=3*F s+stalls g s
  ∃i≤n,i+a≤s+3*F n+stalls g i∧3*n+a≤s+3*F n+stalls g i+2*(i+g i):=by
 ds
 let P:=fun i=>i+3*F s+stalls g s≤s+3*F i+stalls g i
 let i:=N.findGreatest P n
 Hv hi:i≤n:=N.findGreatest_le n
 Hv hp:P i:=N.findGreatest_spec hs lre
 un P at hp
 Hv:=F_mono hi
 rf ⟨i,hi,byO,?_⟩
 bc he:i=n
 · om
 Hv hn:¬stalled (g i) (β i):=by
  iN hfail
  Hv hc:stalls g (i+1)=stalls g i+1:=by
   un stalls
   rw[range_add_one,filter_insert,ifL hfail,cin (by simp)]
  Hv:=F_mono (lar i 1)
  Hv hu:i+1≤n:=byO
  go N.findGreatest_is_greatest ((byO:i < i+1)) hu (by un P;om)
 rw[stalled_orbit] at hn
 push Not at hn
 ob ⟨j,hj,h⟩:=hn
 rw[mIc] at hj
 Hv hh:n < i+j:=by
  cx hle
  Hv:=stMono g (lar i j)
  go N.findGreatest_is_greatest ((byO:i < i+j)) hle (by un P;om)
 Hv hl:=F_lip n (i+j-n)
 rw[asl hh.le] at hl
 om

/-- At each start i, allow a recovery anywhere up to 2i. -/
theorem density_of_doubling_recovery
  (h:∃E,∀e≥E,22*stalls id (2^e)+14≤2^e):S0102:=by
 ob ⟨E,hE⟩:=h
 ap by_margin
 rf ⟨3*2^E+10,fun n hn=>?_⟩
 ob ⟨i,_,ha,hb⟩:=recovery_cut id (n0L n)
 rw[id] at hb
 ob ⟨e,he,hl,hu⟩:=dyad (le_max_left (2^E) i)
 Hv hs:=hE (e+1) byO
 Hv hm:=stMono id ((le_max_right ..).trans hu.le)
 rw[ps'] at hs hm
 om

theorem stalled_six (v:N):stalled 6 v↔σ 3 v=0∧σ 6 v<2:=by
 ct
 · iN h
   Hv:=h 3 byD
   Hv:=h 6 byD
   om
 rintro ⟨ha,hb⟩ j hj
 rw[mIc] at hj
 Hv le (k) (hk:j≤k):σ j v≤σ k v:=by
  simpa only [asl hk] using shMono j (k-j) v
 bc h:j≤3
 · Hv:=le 3 h;om
 Hv:=le 6 hj.2
 om

theorem stalled_bits {v w:N}(h:v%2048=w%2048):stalled 6 v↔stalled 6 w:=by
 ch v%2^11=w%2^11 at h
 rw[stalled_six,stalled_six,shMod (n:=3) byD h]
 ap and_congr_right
 iN _
 ct<;>iN hv<;>cx hw
 · Hv:=shorts_stable (n:=6) (.inr byO) h.symm;om
 · Hv:=shorts_stable (n:=6) (.inr byO) h;om

theorem stalled_sharp:stalled 6 9∧¬stalled 6 (9+2^10):=by
 rw[stalled_six,stalled_six];decide +kernel

/-- Test just the last eleven bits at each start. -/
theorem density_of_six
  (h:∃E,∀e≥E, let B:=stalls (fun _=>6)
   5*B (2^e)+6*B (2^(e+1))+53≤5*2^e):S0102:=by
 ob ⟨E,hE⟩:=h
 ap by_margin
 rf ⟨2^E,fun n hn=>?_⟩
 ob ⟨e,he,hl,hu⟩:=dyad hn
 Hv ha:=hE e he
 ds at ha
 Hv:=F_mono hl
 Hv:=stMono (fun _=>6) hu.le
 Hv hc (i:N):i≤3*F i+stalls (fun _=>6) i+4:=by
  ob ⟨j,hj,ha,hb⟩:=recovery_cut (fun _=>6) (n0L i)
  Hv:=stMono (fun _=>6) hj
  om
 Hv:=hc (2^e)
 Hv:=hc n
 om

/-- For N = 2^e, choose a horizon m for [N,2N). Each failure costs six.
The term 4m pays for the last jump crossing the target prefix. -/
theorem density_of_band_recovery
  (h:∃E,∀e≥E,∃m, let B:=stalls (fun _=>m)
   6*2^e+6*B (2^(e+1))+4*m+9≤33*F (2^e)+6*B (2^e)):S0102:=by
 ob ⟨E,hE⟩:=h
 ap by_margin
 rf ⟨2^E,fun n hn=>?_⟩
 ob ⟨e,he,hl,hu⟩:=dyad hn
 ob ⟨m,hm⟩:=hE e he
 ds at hm
 ob ⟨j,hj,ha,hb⟩:=recovery_cut (fun _=>m) hl
 Hv:=stMono (fun _=>m) (hj.trans hu.le)
 Hv:=F_mono hl
 om

open scoped Classical in
private noncomputable def stay (n x v:N):=
 if ∀j∈Icc 1 n,3*σ j v<x+j then 1 else 0

pL stayMod (n x a b:N)(h:a%2^(2*n)=b%2^(2*n)):
  stay n x a=stay n x b:=by
 Hv he (j) (hj:j∈Icc 1 n):σ j a=σ j b:=
  shMod (by rw[mIc] at hj;om) h
 un stay
 congr 1
 go propext (forall_congr' fun j=>forall_congr' fun hj=>by rw[he j hj])

pL staySt (n x v:N):
  stay (n+1) x v=if 3*(if v%4=0 then 1 else 0)≤x then
   stay n (x+1-3*(if v%4=0 then 1 else 0)) (δ v) else 0:=by
 classical
 un stay
 so[mIc]
 bc hx:3*(if v%4=0 then 1 else 0)≤x
 · rw[ifL hx]
   congr 1
   ap propext
   ct
   · iN h j hj
     Hv:=h (j+1) byO
     rw[sh7] at this;om
   · iN h j hj
     cases j with
     |zero=>om
     |succ j=>
       rw[sh7]
       bc hz:j=0
       · subst j;rw[sh7];om
       Hv:=h j byO
       om
 · rw[ifR hx]
   ap ifR
   iN h
   Hv:=h 1 byO
   rw[sh7,sh7] at this
   om

pL stay_le (n x d:N):fiber n d (stay n x)≤4^n:=by
 un fiber cube
 calc
  _≤∑_a∈rg (2^(2*n)),1:=sls (by intros;un stay;split<;>om)
  _ = _:=by simp[pm]

pL stay0 (n x:N)(h:x<3):
  fiber (n+1) 0 (stay (n+1) x)=0:=by
 un fiber cube
 ap sum_eq_zero
 iN a _
 rw[staySt,ifR (by simp;om)]

pL staySp (n a d:N)(hd:d<4):
  fiber (n+1) d (stay (n+1) (if d=0 then a+3 else a)) =
  if d=0 then 2*(fiber n 0 (stay n (a+1))+fiber n 2 (stay n (a+1)))
  else fiber n 0 (stay n (a+1))+fiber n 1 (stay n (a+1))+
   fiber n 2 (stay n (a+1))+fiber n 3 (stay n (a+1)):=by
 trans fiber (n+1) d (fun v=>stay n (a+1) (δ v))
 · un fiber cube
   ap sum_congr rfl
   iN b _
   ds
   rw[staySt,(byO:(4*b+d)%4=d)]
   split_ifs<;>first | om | congr 1
 split
 · subst d;go sumSh _ _ (stayMod _ _)
 go sumLg _ d byO hd _ (stayMod _ _)

-- The mean of y is unchanged. Its variance per step is 4 or 3.
pL stayB (L n:N)(hn:3*n+1≤L^2)(x d:N)(hd:d<4):
  let y:=if d=0 then x-1 else x+3
  y≤L+1→3*n*fiber (n+1) d (stay (n+1) x)+y^2*4^(n+1)≤2*L*y*4^(n+1):=by
 induction n generalizing x d with
 |zero=>
   iN y hy
   Hv:y≤2*L:=by
    bc h:L=0
    · subst L;norm_num at hn
    om
   so[mul_zero,zero_mul,za0,sq]
   go mulR _ (mulR y this)
 |succ n ih=>
   iN y hy
   Hv hu:=stay_le (n+1+1) x d
   bc hb:L≤y
   · Hv h:3*(n+1)+y^2≤2*L*y:=by
       rcases ((byO:y=L∨y=L+1)) with h|h<;>rw[h]<;>nl[hn]
     nl[mulR (4^(n+1+1)) h,mulL (3*(n+1)) hu]
   bc hf:d=0∧x<3
   · ob ⟨rfl,hx⟩:=hf
     rw[stay0 _ _ hx]
     nl[mulR (4^(n+1+1)) (mulR y ((byO:y≤2*L)))]
   obtain ⟨a,ha,hx⟩:∃a,x=(if d=0 then a+3 else a)∧y=(if d=0 then a+2 else a+3):=by
    un y;split<;>[go ⟨x-3,byO,byO⟩;go ⟨x,rfl,rfl⟩]
   Hv hi:=ih byO (a+1)
   Hv ha':a+4≤L+1:=by split at hx<;>om
   Hv h₀:=hi 0 byD ((byO:a≤L+1))
   Hv h₁:=hi 1 byD ha'
   Hv h₂:=hi 2 byD ha'
   Hv h₃:=hi 3 byD ha'
   norm_num at h₀ h₁ h₂ h₃
   rw[ha,staySp _ _ d hd,ps' 4 (n+1)] at hu
   rw[ha,staySp _ _ d hd,ps' 4 (n+1),hx]
   split_ifs at hu ⊢
   · nl[h₀,h₂,hu,n0L (4^(n+1))]
   · nl[h₀,h₁,h₂,h₃,hu]

/-- Uniform inputs. Take L near the square root of 3n+1. -/
theorem stalled_mass (n L:N)(hl:2≤L)(hn:3*n+1≤L^2):
  4*n*((rg (4^(n+1))).filter (stalled (n+1))).card+9*4^(n+1)≤6*L*4^(n+1):=by
 Hv hm:=cubeBlk (n+1) (stay (n+1) 0) (stayMod _ _)
 rw[stay0 _ _ byD] at hm
 Hv h:=stayB L n hn 0
 Hv h₁:=h 1 byD ((byO:3≤L+1))
 Hv h₂:=h 2 byD ((byO:3≤L+1))
 Hv h₃:=h 3 byD ((byO:3≤L+1))
 norm_num at h₁ h₂ h₃
 Hv he:((rg (4^(n+1))).filter (stalled (n+1))).card=
   cube (2*(n+1)) (stay (n+1) 0):=by
  rw[card_eq_sum_ones,sum_filter,cube,pm]
  ap sum_congr rfl
  iN v _
  simp[stay,stalled]
 rw[he]
 nl[h₁,h₂,h₃,cgA (n*·) hm]

/-- If the target fails, a whole rg of horizons must all stall often. -/
theorem stalled_excess (h:¬S0102)(N:ℕ):
  ∃n≥N,∀r:ℕ,0<r→let m:=48*r^2+1
   10*m+9≤n →
   8*r*((rg (4^m)).filter (stalled m)).card≤3*4^m ∧
   3*n<8*stalls (fun _=>m) n:=by
 Hv hh:¬∀n≥N,2*n+3≤11*F n:=
  fun hn=>h (by_margin ⟨N,hn⟩)
 push Not at hh
 ob ⟨n,hn,hf⟩:=hh
 rf ⟨n,hn,?_⟩
 iN r hr m hm
 Hv hs:3*n<8*stalls (fun _=>m) n:=by
  ob ⟨j,hj,ha,hb⟩:=recovery_cut (fun _=>m) (n0L n)
  Hv:=stMono (fun _=>m) hj
  om
 rf ⟨?_,hs⟩
 Hv he:=stalled_mass (48*r^2) (12*r+1) byO (by nlinarith)
 un m
 ap canM _ ((byO:0<24*r))
 nl[he,n0L (4^(48*r^2+1))]

/-- A step crossing a level of i-3F(i) exactly once on the prefix. -/
def cuts (n:N):=(rg n).filter fun i=>
 (∀j∈rg n,j≤ i→j+3*F i≤ i+3*F j) ∧
 ∀j∈Ioc i n,i+3*F j< j+3*F i

private def fence (G:N→N)(n:N):=(rg n).filter fun i=>
 (∀j∈rg n,j≤ i→5*j+G i<5*i+5+G j) ∧
 ∀j∈Ioc i n,5*i+G j<5*j+G i

/-- Charge each long step for up to five levels, first and last crossings separately. -/
private lemma fence_bound (G:N→N)(n:N)
  (hg:∀i,F (i+1)=F i∧G (i+1)=G i∨G i+5≤G (i+1)):
  5*n+5*F n≤2*G n+5*(fence G n).card:=by
 let L:=(rg n).filter fun i=>F (i+1)=F i
 let A:=L.filter fun i=>∀j∈rg n,j≤ i→5*j+G i<5*i+5+G j
 let B:=L.filter fun i=>∀j∈Ioc i n,5*i+G j<5*j+G i
 let f:=fun p:N×N=>5*p.1+p.2-G p.1
 Hv hit (S:Finset N) (i k:N) (hl:5*i≤k+G i) (hu:k+G (i+1)<5*(i+1))
   (hs:F (i+1)=F i→G (i+1)=G i→i∈S):k∈(S ×ˢ rg 5).image f:=by
  Hv:=hg i
  go mIm.mpr ⟨(i,k+G i-5*i),mPr.mpr
   ⟨hs byO byO,mr.mpr (by dsimp;om)⟩,by dsr[f];om⟩
 Hv hl:L.card+F n=n:=by
  un L
  induction n with
  |zero=>simp[fastCount]
  |succ n ih=>
    rw[range_add_one,filter_insert]
    Hv ht:n∉(rg n).filter fun i=>F (i+1)=F i:=by simp
    rw[fastCount]
    split_ifs<;>simp_all only [cin ht]<;>om
 Hv ha:rg (5*n-G n)⊆(A ×ˢ rg 5).image f:=by
  iN k hk
  rw[mr] at hk
  Hv h:∃j,k+G j<5*j:=⟨n,byO⟩
  Hv hu:=N.find_min' h ((byO:k+G n<5*n))
  Hv hv:k+G (N.find h)<5*N.find h:=N.find_spec h
  ob ⟨i,hi⟩:=nec ((byO:N.find h≠0))
  rw[hi,N.succ_eq_add_one] at hv hu
  Hv hp (j) (hj:j< i+1):5*j≤k+G j:=
   not_lt.mp (N.find_min h (hi.symm ▸ hj:j<N.find h))
  ap hit A i k (hp i (lss i)) hv
  iN he he'
  go mf.mpr ⟨mf.mpr ⟨mr.mpr byO,he⟩,
   fun j _ hj=>by Hv:=hp j byO;om⟩
 Hv hb:rg (5*n-G n)⊆(B ×ˢ rg 5).image f:=by
  iN k hk
  rw[mr] at hk
  let P:=fun j=>5*j≤k+G j
  let i:=N.findGreatest P n
  Hv hi:i≤n:=N.findGreatest_le _
  Hv hv:5*i≤k+G i:=N.findGreatest_spec (n0L n) (show P 0 by simp[P])
  Hv hn:i<n:=by cx h;rw[(byO:i=n)] at hv;om
  Hv hp (j) (hj:i<j) (h':j≤n):k+G j<5*j:=
   not_le.mp (N.findGreatest_is_greatest (P:=P) (n:=n) hj h')
  ap hit B i k hv (hp (i+1) (lss i) hn)
  iN he he'
  go mf.mpr ⟨mf.mpr ⟨mr.mpr hn,he⟩,
   fun j hj=>by ob ⟨h,h'⟩:=mem_Ioc.mp hj;Hv:=hp j h h';om⟩
 Hv hu:A∪B⊆L:=union_subset (filter_subset ..) (filter_subset ..)
 Hv hi:A∩B⊆fence G n:=by
  iN i h
  ob ⟨ha,hb⟩:=mem_inter.mp h
  ob ⟨hl,h⟩:=mf.mp ha
  go mf.mpr ⟨(mf.mp hl).1,h,(mf.mp hb).2⟩
 Hv h₁:=(clc ha).trans card_image_le
 Hv h₂:=(clc hb).trans card_image_le
 so[cr,card_product] at h₁ h₂
 Hv:=card_union_add_card_inter A B
 Hv:=clc hu
 Hv:=clc hi
 om

/-- The first and last upcrossings each cover n-3F levels among n-F long steps. -/
theorem cut_count (n:N):n≤5*F n+(cuts n).card:=by
 Hv h:=fence_bound (fun i=>15*F i) n (by
  iN i;Hv :F i≤F (i+1):=F_mono (N.le_succ i);om)
 Hv hs:fence (fun i=>15*F i) n⊆cuts n:=by
  iN i hi
  ob ⟨hi,ha,hb⟩:=mf.mp hi
  ds at ha hb
  go mf.mpr ⟨hi,fun j hj h=>by Hv:=ha j hj h;om,
   fun j hj=>by Hv:=hb j hj;om⟩
 Hv:=clc hs
 om

private def tape:N→N→List Bool
 | 0,_=>[]
 | n+1,v=>decide (v%4=0)::tape n (δ v)

pL tapeLen (n v:N):(tape n v).length=n:=by
 induction n generalizing v<;>simp_all [tape]

pL tapeSp (n k v:N):
  tape (n+k) v=tape n v++tape k (δ^[n] v):=by
 induction n generalizing v with
 |zero=>simp[tape]
 |succ n ih=>rw[N.succ_add,tape,ih,tape,List.cons_append,itS]

pL tapeCnt {j n:N}(h:j≤n)(v:N):
  ((tape n v).take j).count true=σ j v:=by
 induction j generalizing n v with
 |zero=>simp[sh7]
 |succ j ih=>
   cases n with
   |zero=>om
   |succ n=>
     rw[tape,List.take_succ_cons,List.count_cons,ih byO,sh7]
     simp[aCo]

private def wordsOf (l:List Bool):=(rg (4^l.length)).filter fun v=>tape l.length v=l

pL wordMass (l:List Bool):(wordsOf l).card=flagMass false l:=by
 Hv hp (a:List Bool) (v:N):matchesFlags a v=true↔tape a.length v=a:=by
  induction a generalizing v with
  |nil=>simp[matchesFlags,tape]
  |cons b a ih=>simp[matchesFlags,tape,ih]
 Hv he:(wordsOf l).card=cube (2*l.length) (flagValue l):=by
  so[wordsOf,card_filter,cube,flagValue,hp,pm,show 2^2=4 by decide]
 rw[he]
 cases l with
 |nil=>simp[cube,flagValue,matchesFlags,flagMass]
 |cons b l=>
   Hv h:=cubeBlk _ _ (flMod (b::l))
   rw[flagSum _ _ 0 byD,flagSum _ _ 1 byD,
    flagSum _ _ 2 byD,flagSum _ _ 3 byD] at h
   cases b<;>norm_num [flagMass] at h ⊢<;>om

-- Detailed balance for the two flags, with stationary weights 2 and 1.
pL mirMass (a b:List Bool):
  flagMass false (a.reverse++false::b)≤3*flagMass false a*flagMass false b:=by
 let w:=fun c:Bool=>if c then 1 else 2
 Hv h (x y:Bool) (l r:List Bool):
   w x*flagMass x (l.reverse++y::r)=w y*flagMass y (l++[x])*flagMass y r:=by
  induction l generalizing y r with
  |nil=>cases x<;>cases y<;>simp[flagMass,w];ring
  |cons c l ih=>
    rw[List.reverse_cons,List.append_assoc,List.singleton_append,ih,List.cons_append]
    cases y<;>cases c<;>so[flagMass,w,Bool.false_eq_true,↓reduceIte]<;>ring
 Hv he (l:List Bool) (c:Bool):flagMass c (l++[false])≤3*flagMass c l:=by
  induction l generalizing c with
  |nil=>cases c<;>decide
  |cons d l ih=>
    rw[List.cons_append,flagMass]
    conv_rhs=>rw[flagMass,mul_left_comm 3]
    go N.mul_le_mul_left _ (ih d)
 Hv hh:=h false false a b
 so[w,Bool.false_eq_true,↓reduceIte,mAs] at hh
 rw[N.eq_of_mul_eq_mul_left (byD:0<2) hh]
 go N.mul_le_mul_right _ (he a false)


private def wings (m:N):=
 (univ.image (List.ofFn (n:=m) (α:=Bool))).filter fun l=>
  ∀j∈rg (m+1),3*(l.take j).count true≤j

pL wingIn {m:N}{l:List Bool}:
  l∈wings m↔l.length=m∧∀j∈rg (m+1),3*(l.take j).count true≤j:=by
 rw[wings,mf,mIm]
 rf and_congr_left' ⟨?_,?_⟩
 · rintro ⟨f,_,rfl⟩;rw[List.length_ofFn]
 · rintro rfl;go ⟨l.get,mem_univ _,List.ofFn_get l⟩

pL wing_mass (m:N):
  3*(∑a∈wings m,flagMass false a)≤((rg (4^(m+1))).filter (stalled (m+1))).card:=by
 let s:=fun a=>wordsOf (false::a)
 Hv hd:(↑(wings m):Set _).PairwiseDisjoint s:=by
  iN a ha b hb h
  ap Finset.disjoint_left.mpr
  iN v hv hw
  Hv h₁:=(mf.mp hv).2
  Hv h₂:=(mf.mp hw).2
  rw[List.length_cons,(wingIn.mp ha).1] at h₁
  rw[List.length_cons,(wingIn.mp hb).1] at h₂
  go h (List.cons.inj (h₁.symm.trans h₂)).2
 Hv he:3*(∑a∈wings m,flagMass false a)=((wings m).biUnion s).card:=by
  rw[card_biUnion hd,mul_sum]
  go sum_congr rfl fun a _=>(wordMass (false::a)).symm
 rw[he]
 ap clc
 iN v hv
 ob ⟨a,ha,hv⟩:=mem_biUnion.mp hv
 ob ⟨hl,hp⟩:=wingIn.mp ha
 ob ⟨hr,ht⟩:=mf.mp hv
 rw[List.length_cons,hl] at hr ht
 rf mf.mpr ⟨hr,?_⟩
 rintro (_|j) hj
 · simp at hj
 rw[mIc] at hj
 Hv h:=hp j (mr.mpr byO)
 rw[←tapeCnt (n:=m+1) byO v,ht,List.take_succ_cons,List.count_cons_of_ne (byD:false≠true)]
 om

/-- Both directions start at the shared centre and extend by up to m blocks. -/
def pivot (m v:N):Prop:=
 (∀j∈rg (m+1),3*σ m v≤j+3*σ (m-j) v)∧stalled (m+1) (δ^[m] v)

instance (m v:N):Decidable (pivot m v):=by un pivot;infer_instance

pL pivotW {m v:N}(h:pivot m v):
  ∃a∈wings m,∃b∈wings m,tape (m+(m+1)) v=a.reverse++false::b:=by
 let z:=δ^[m] v
 Hv hz:z%4≠0:=by
  Hv hh:3*σ 1 z<1:=h.2 1 (by simp)
  iN he;simp[sh7,he] at hh
 rf ⟨(tape m v).reverse,wingIn.mpr ⟨by simp[tapeLen],?_⟩,
  tape m (δ z),wingIn.mpr ⟨tapeLen ..,?_⟩,?_⟩
 · iN j hj
   rw[List.take_reverse,List.count_reverse,tapeLen]
   Hv hc:=cgA (List.count true) (List.take_append_drop (m-j) (tape m v))
   Hv ht:=tapeCnt (le_refl m) v
   rw[List.take_of_length_le (tapeLen ..).le] at ht
   rw[List.count_append,tapeCnt (subL ..),ht] at hc
   Hv:=h.1 j hj
   om
 · iN j hj
   Hv hj':=mr.mp hj
   Hv hh:3*σ (j+1) z<j+1:=h.2 _ (mIc.mpr byO)
   rw[sh7,ifR hz] at hh
   rw[tapeCnt byO]
   om
 · rw[tapeSp,List.reverse_reverse,tape]
   simp[show δ^[m] v%4≠0 from hz,z]

/-- A shared centre costs at most a factor 4/3 over two independent stalls. -/
theorem pivot_mass (m:N):
  3*((rg (4^(m+(m+1)))).filter (pivot m)).card≤
   ((rg (4^(m+1))).filter (stalled (m+1))).card^2:=by
 let A:=wings m
 let s:=fun p:List Bool×List Bool=>wordsOf (p.1.reverse++false::p.2)
 Hv hs:(rg (4^(m+(m+1)))).filter (pivot m)⊆(A ×ˢ A).biUnion s:=by
  iN v hv
  ob ⟨hr,h⟩:=mf.mp hv
  ob ⟨a,ha,b,hb,he⟩:=pivotW h
  rf mem_biUnion.mpr ⟨(a,b),mPr.mpr ⟨ha,hb⟩,?_⟩
  so[s,wordsOf,List.length_append,List.length_reverse,List.length_cons,
   (wingIn.mp ha).1,(wingIn.mp hb).1,mf]
  go ⟨hr,he⟩
 ap (N.mul_le_mul_left 3 ((clc hs).trans card_biUnion_le)).trans
 ap le_trans _ (N.pow_le_pow_left (wing_mass m) 2)
 rw[sum_product]
 Hv hu (a:List Bool) (_:a∈A):
   (∑b∈A,(s (a,b)).card)≤3*flagMass false a*(∑b∈A,flagMass false b):=by
  rw[mul_sum]
  go sls fun b _=>(wordMass _).trans_le (mirMass a b)
 ap (N.mul_le_mul_left _ (sls hu)).trans
 rw[←sum_mul,←mul_sum]
 un A
 go le_of_eq (by ring)

def pivots (m n:N):=((rg n).filter fun i=>pivot m (β i)).card

pL shBound {n:N}(m:N)(P Q:N→Prop) [DecidablePred P] [DecidablePred Q]
  (h:∀i,m≤ i→i+m<n→P i→Q (i-m)):
  ((rg n).filter P).card≤((rg n).filter Q).card+2*m:=by
 let S:=(rg n).filter Q
 Hv hs:(rg n).filter P⊆rg m∪S.image (·+m)∪Ico (n-m) n:=by
  iN i hi
  ob ⟨hi,hp⟩:=mf.mp hi
  rw[mr] at hi
  rw[mem_union,mem_union,mr,mem_Ico]
  bc hl:i<m
  · go .inl (.inl hl)
  bc hr:n≤ i+m
  · go .inr ⟨byO,hi⟩
  go .inl (.inr (mIm.mpr ⟨i-m,mf.mpr ⟨mr.mpr byO,
   h i byO byO hp⟩,byO⟩))
 Hv:=clc hs
 Hv:=cul (rg m∪S.image (·+m)) (Ico (n-m) n)
 Hv:=cul (rg m) (S.image (·+m))
 Hv he:(S.image (·+m)).card≤S.card:=card_image_le
 ch _≤S.card+2*m
 so[cr,N.card_Ico] at *
 om

theorem pivot_budget (m n:N):n≤5*F n+pivots m n+2*m:=by
 Hv hs:(cuts n).card≤pivots m n+2*m:=by
  un cuts pivots
  ap shBound
  iN i h h' ⟨ha,hb⟩
  ct
  · iN j hj
    rw[mr] at hj
    Hv h₁:=shorts_from_71 m (i-m)
    Hv h₂:=shorts_from_71 (m-j) (i-m)
    rw[sac byO] at h₁
    rw[(byO:i-m+(m-j)=i-j)] at h₂
    Hv:=ha (i-j) (mr.mpr byO) byO
    om
  · rw[orbit4,←itA,(byO:m+(i-m)=i),←orbit4,stalled_orbit]
    iN j hj
    rw[mIc] at hj
    Hv:=hb (i+j) (mem_Ioc.mpr byO)
    om
 Hv:=cut_count n
 om

theorem pivots_of_failure (h:¬S0102)(N:ℕ):
  ∃n≥N,∀m,n<11*pivots m n+22*m+11:=by
 cx hh
 ap h
 ap by_margin
 rf ⟨N,fun n hn=>?_⟩
 ob ⟨m,hm⟩:=hh n hn
 Hv:=pivot_budget m n
 om

/-- The middle state only matters modulo P^m x^(2m+2-floor(m/3)). -/
theorem pivot_residue {m v w a:N}
  (h:δ^[m] v^^^δ^[m] w=(P7)^[m] (2^(2*m+2-m/3)*a)):
  pivot m v↔pivot m w:=by
 Hv hp:=(past_digits_iff m v w).mpr ⟨_,h⟩
 Hv he (j) (hj:j≤m):σ j v=σ j w:=
  histCnt _ _ _ fun i hi=>hp i (hi.trans_le hj)
 Hv hr:2^(2*m+2-m/3)∣(δ^[m] v^^^δ^[m] w):=by
  rw[h,pnSh];go dvd_mul_right ..
 Hv hl:=(loEq ..).mp hr
 un pivot
 so[he m lre,he _ (subL m _)]
 ap and_congr_right
 iN _
 un stalled
 rf forall_congr' fun j=>forall_congr' fun hj=>?_
 rw[mIc] at hj
 ct<;>iN ht<;>cx hh
 · Hv:=shorts_stable (n:=j) (.inr byO) hl.symm;om
 · Hv:=shorts_stable (n:=j) (.inr byO) hl;om

/-- At each large n a single radius with at most 9% two-sided stalls suffices. -/
theorem density_of_few_pivots
  (h:∃N,∀n≥N,∃m,2200*m+1100≤n∧100*pivots m n≤9*n):S0102:=by
 ob ⟨N,hN⟩:=h
 by_contra bad
 ob ⟨n,hn,hp⟩:=pivots_of_failure bad N
 ob ⟨m,hm,hc⟩:=hN n hn
 Hv:=hp m
 om

/-- A stricter two-sided test. Include the common long centre in both lengths. -/
def saddle (m v:N):Prop:=
 (∀j∈rg (m+1),16*σ m v<5*(j+1)+16*σ (m-j) v) ∧
 ∀j∈Icc 1 (m+1),16*σ j (δ^[m] v)<5*j

instance (m v:N):Decidable (saddle m v):=by un saddle;infer_instance

def saddles (m n:N):=((rg n).filter fun i=>saddle m (β i)).card

pL atCentre {i m n:N}(h:i∈fence (fun j=>16*F j) n)
  (hl:m≤ i)(hr:i+m<n){v:N}(hv:β (i-m)%2^(4*m+2)=v%2^(4*m+2)):
  saddle m v:=by
 ob ⟨_,ha,hb⟩:=mf.mp h
 ds at ha hb
 Hv he (d:N) (hd:d≤2*m+1):σ d v+F (i-m)=F (i-m+d):=by
  rw[←shMod byO hv,shorts_from_71]
 Hv hh:=he m byO
 rw[sac hl] at hh
 ct
 · iN j hj
   rw[mr] at hj
   Hv hh':=he (m-j) byO
   rw[(byO:i-m+(m-j)=i-j)] at hh'
   Hv:=ha (i-j) (mr.mpr byO) byO
   om
 · iN j hj
   rw[mIc] at hj
   Hv hh':=he (m+j) byO
   rw[shAdd,←aAs,sac hl] at hh'
   Hv:=hb (i+j) (mem_Ioc.mpr byO)
   om

theorem saddle_budget (m n:N):5*n≤27*F n+5*saddles m n+10*m:=by
 Hv hs:(fence (fun i=>16*F i) n).card≤saddles m n+2*m:=by
  un fence saddles
  ap shBound
  iN i h h' hi
  go atCentre (mf.mpr ⟨mr.mpr byO,hi⟩) h h' rfl
 Hv:=fence_bound (fun i=>16*F i) n (by
  iN i;Hv :F i≤F (i+1):=F_mono (N.le_succ i);om)
 om

theorem saddles_of_failure (h:¬S0102)(N:ℕ):
  ∃n≥N,∀m,n≤55*saddles m n+110*m+54:=by
 cx hh
 ap h
 ap by_margin
 rf ⟨N,fun n hn=>?_⟩
 ob ⟨m,hm⟩:=hh n hn
 Hv:=saddle_budget m n
 om

theorem density_of_few_saddles
  (h:∃N,∀n≥N,∃m,11000*m+5400<n∧500*saddles m n≤9*n):S0102:=by
 ob ⟨N,hN⟩:=h
 by_contra bad
 ob ⟨n,hn,hp⟩:=saddles_of_failure bad N
 ob ⟨m,hm,hc⟩:=hN n hn
 Hv:=hp m
 om

private def tilt (n v:N):=756^(n-σ n v)*715^σ n v

pL tilt_le (n:N):13*cube (2*n) (tilt n)≤14*2970^n:=by
 Hv hs (j v:N):tilt (j+1) v=(if v%4=0 then 715 else 756)*tilt j (δ v):=by
  un tilt;rw[sh7]
  Hv:=shLe j (δ v)
  split
  · rw[aCo 1,N.add_sub_add_right,ps' 715,mul_left_comm]
  · rw[za0,(byO:j+1-σ j (δ v)=j-σ j (δ v)+1),ps',mAs]
 Hv hm (j a b:N) (h:a%2^(2*j)=b%2^(2*j)):tilt j a=tilt j b:=by
  un tilt;rw[shMod lre h]
 Hv h:=mgf tilt 756 715 13 14 2970 1 13 n (by simp[tilt,sh7])
  hs hm byD byD byD byD
 so[one_pow,m1] at h
 Hv:=cubeBlk n _ (hm n)
 Hv:=h.1
 Hv:=h.2 1 byD byD
 Hv:=h.2 2 byD byD
 Hv:=h.2 3 byD byD
 om

/-- On the uniform cube, the upper bound halves every 584 extra blocks per side. -/
theorem saddle_mass (t:N):
  13*2^t*((rg (4^(1168*t+1))).filter (saddle (584*t))).card≤14*4^(1168*t+1):=by
 let n:=1168*t+1
 let S:=(rg (4^n)).filter (saddle (584*t))
 let w:=756^(803*t+1)*715^(365*t)
 Hv hs:w*S.card≤cube (2*n) (tilt n):=by
  un cube
  rw[pm,show 2^2=4 by decide]
  ap le_trans _ (sum_le_sum_of_subset (filter_subset ..) :(∑v∈S,tilt n v)≤_)
  rw[card_eq_sum_ones,mul_sum]
  ap sls
  iN v hv
  Hv h:=(mf.mp hv).2
  Hv hl:=h.1 (584*t) (mr.mpr byO)
  rw[N.sub_self,sh7] at hl
  Hv hr:=h.2 (584*t+1) (mIc.mpr byO)
  Hv hx:σ n v≤365*t:=by
   rw[show n=584*t+(584*t+1) by un n;om,shAdd]
   om
  un w tilt
  rw[m1,show n-σ n v=803*t+1+(365*t-σ n v) by un n at *;om,
   pa 756 (803*t+1),mAs]
  conv_lhs=>rw[←sac hx,pa 715]
  go mulL _ (mulR _ (powL (byD:715≤756) _))
 Hv num:2*2970^1168≤4^1168*(756^803*715^365):=byK
 Hv hp:=powL num t
 rw[mul_pow,mul_pow,mul_pow,←pm,←pm,←pm,←pm] at hp
 Hv hw:2^t*2970^n≤4^n*w:=by
  un n w
  rw[ps,ps,ps]
  rw[←mAs]
  go (N.mul_le_mul hp (byD:2970≤4*756)).trans_eq (by ac_rfl)
 ch 13*2^t*S.card≤14*4^n
 ap canM _ (show 0<w by un w;positivity)
 calc
  _=2^t*(13*(w*S.card)):=by ac_rfl
  _≤2^t*(14*2970^n):=mulL _ ((mulL _ hs).trans (tilt_le n))
  _=14*(2^t*2970^n):=by ac_rfl
  _≤14*(4^n*w):=mulL _ hw
  _=w*(14*4^n):=by ac_rfl

/-- Failure forces a positive frequency even as the uniform bound tends to zero. -/
theorem saddle_excess (h:¬S0102)(T:N):
  ∃t≥T,1600*t<saddles (584*t) (160000*t) ∧
   13*2^t*((rg (4^(1168*t+1))).filter (saddle (584*t))).card≤14*4^(1168*t+1):=by
 ob ⟨n,hn,hp⟩:=saddles_of_failure h (160000*T+3200000)
 let t:=n/160000+1
 rf ⟨t,by un t;om,?_,saddle_mass t⟩
 Hv hm:saddles (584*t) n≤saddles (584*t) (160000*t):=
  clc (filter_subset_filter _ (range_mono (by un t;om)))
 Hv:=hp (584*t)
 un t at *
 om

theorem density_of_saddle_ray
  (h:∃T,∀t≥T,saddles (584*t) (160000*t)≤1600*t):S0102:=by
 ob ⟨T,hT⟩:=h
 by_contra hn
 ob ⟨t,ht,ha,_⟩:=saddle_excess hn T
 go ha.not_ge (hT t ht)

/-- Earlier copies with time and short count synchronized modulo 2^k. -/
def returnsAt (k i:N):Prop:=
 let m:=2920*k
 let q:=2^k
 2*m<q∧m≤ i∧saddle m (β (i-m))∧∃T:Finset N,q≤T.card∧∀j∈T,
  m≤j∧j< i∧i-j<2^(11679*k+2)∧q∣i-j∧q∣F i-F j ∧
  16*(F i-F j)<5*(i-j)∧β (j-m)%2^(4*m+2)=β (i-m)%2^(4*m+2)

pL missRet {n k:N}{S:Finset N}(hS:S⊆fence (fun i=>16*F i) n)
  (hk:17≤k)(hs:∀i∈S,2920*k≤ i∧i+2920*k<n)(hn:2^(11679*k+2)≤n)
  [DecidablePred (returnsAt k)]:
  2^k*(S.filter fun i=>¬returnsAt k i).card≤3*n:=by
 let m:=2920*k
 let q:=2^k
 let L:=2^(11679*k+2)
 let B:=S.filter fun i=>¬returnsAt k i
 let D:=(rg (2^(4*m+2))).filter (saddle m)
 let C:=rg (n/L+1) ×ˢ rg q ×ˢ rg q ×ˢ D
 let f:=fun i=>(i/L,i%q,F i%q,β (i-m)%2^(4*m+2))
 Hv hl:0<L:=pos2 _
 Hv hq:0<q:=pos2 _
 Hv hf (i) (hi:i∈B):f i∈C:=by
  Hv h:=(mf.mp hi).1
  ob ⟨ha,hb⟩:=hs i h
  go mPr.mpr ⟨mr.mpr (N.lt_succ_of_le (N.div_le_div_right byO)),
   mPr.mpr ⟨mr.mpr (modL _ hq),mPr.mpr ⟨mr.mpr (modL _ hq),
    mf.mpr ⟨mr.mpr (modL _ (pos2 _)),
     atCentre (hS h) ha hb (modM ..).symm⟩⟩⟩⟩
 -- At most q missing returns for each label.
 Hv hb:B.card≤C.card*q:=by
  cx h
  ob ⟨c,_,hc⟩:=exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf h
  let A:=B.filter fun i=>f i=c
  ch q<A.card at hc
  let i:=A.max' (card_pos.mp (hq.trans hc))
  ob ⟨hi,he⟩:=mf.mp (show i∈A from max'_mem ..)
  ob ⟨hi,hno⟩:=mf.mp hi
  ob ⟨ha,hb⟩:=hs i hi
  ap hno
  Hv hsep:2*m<q:=by
   un m q
   clear * - hk
   induction k,hk using N.le_induction with
   |base=>decide
   |succ k hk ih=>rw[ps'];om
  rf ⟨hsep,ha,atCentre (hS hi) ha hb rfl,A.erase i,by rw[card_erase_of_mem (max'_mem ..)];om,?_⟩
  iN j hj
  ob ⟨hne,hj⟩:=mem_erase.mp hj
  Hv lt:j< i:=lt_of_le_of_ne (le_max' _ _ hj) hne
  ob ⟨hj,hf⟩:=mf.mp hj
  Hv e:=hf.trans he.symm
  so[f,Prod.mk.injEq] at e
  Hv hg:i-j<L:=by
   Hv hu:=N.div_add_mod j L
   rw[e.1] at hu
   Hv:=N.div_add_mod i L
   Hv:=modL i hl
   om
  Hv hj':=(mf.mp hj).1
  Hv ht:=(mf.mp (hS hj')).2.2 i (mem_Ioc.mpr ⟨lt,byO⟩)
  ds at ht
  go ⟨(hs j hj').1,lt,hg,(N.modEq_iff_dvd' lt.le).mp e.2.1,
   (N.modEq_iff_dvd' (F_mono lt.le)).mp e.2.2.1,byO,e.2.2.2⟩
 Hv hd:13*q^4*D.card≤14*L:=by
  Hv hh:=saddle_mass (5*k)
  rw[show 584*(5*k)=m by un m;om,
   show 4^(1168*(5*k)+1)=2^(4*m+2) by
    rw[show 4=2^2 by decide,←pm];congr 1;un m;om] at hh
  ch 13*2^(5*k)*D.card≤14*2^(4*m+2) at hh
  rw[show 4*m+2=k+(11679*k+2) by un m;om,pa,
   (byO:5*k=k*4+k),pa,pm] at hh
  ch 13*(q^4*q)*D.card≤14*(q*L) at hh
  ap canM _ hq
  go (le_of_eq (by ac_rfl)).trans (hh.trans_eq (by ac_rfl))
 so[C,card_product,cr] at hb
 Hv hw:(n/L+1)*L≤2*n:=by
  rw[N.succ_mul,mCo (n/L)]
  Hv:=N.mul_div_le n L
  ch L≤n at hn
  om
 Hv hu:13*(q*B.card)≤14*(2*n):=calc
  _≤13*(q*((n/L+1)*(q*(q*D.card))*q)):=mulL _ (mulL _ hb)
  _=(n/L+1)*(13*q^4*D.card):=by ring
  _≤(n/L+1)*(14*L):=mulL _ hd
  _≤_:=by rw[mul_left_comm];go mulL _ hw
 ch q*B.card≤3*n
 om

/-- The very same centres work at every scale that fits the prefix. -/
theorem simultaneous_returns_of_failure (h:¬S0102)(N:ℕ):
  ∃n≥N,∃A⊆rg n,181*n<10000*A.card ∧
   ∀i∈A,∀k≥17,2^(11679*k+2)≤n→ returnsAt k i:=by
 classical
 Hv bad:∃n≥N+1000000,11*F n<2*n+3:=by
  cx hn
  go h (by_margin ⟨_,hn⟩)
 ob ⟨n,hn,hf⟩:=bad
 let D:=fence (fun i=>16*F i) n
 let r:=n/100000
 let S:=D.filter fun i=>r≤ i∧i+r<n
 Hv hs:S⊆D:=filter_subset ..
 Hv hd:D.card≤S.card+2*r:=by
  Hv hu:D⊆S∪rg r∪Ico (n-r) n:=by
   iN i hi
   Hv:=mr.mp (mf.mp hi).1
   so[S,mem_union,mf,hi,mr,mem_Ico,true_and]
   om
  Hv:=clc hu
  Hv:=cul (S∪rg r) (Ico (n-r) n)
  Hv:=cul S (rg r)
  so[Nat.card_Ico,cr] at *
  om
 let B:=fun k=>S.filter fun i=>¬returnsAt k i
 Hv hb (k) (hk:17≤k) (hl:2^(11679*k+2)≤n):2^k*(B k).card≤3*n:=by
  Hv hm:2920*k≤r:=by
   Hv hh:=(quadFit (11679*k+2) byO).trans hl
   un r
   rw[Nat.le_div_iff_mul_le byD]
   nl[hh,hk]
  go missRet hs hk (fun i hi=>by Hv:=(mf.mp hi).2;om) hl
 -- Sum the losses over all admissible scales by descending induction.
 Hv all (a:ℕ) (ha:17≤a) (hu:a≤n):
   ∃U:Finset ℕ,2^a*U.card≤6*n ∧
    ∀k≥a,2^(11679*k+2)≤n→B k⊆U:=by
  induction hu using Nat.decreasingInduction with
  | self=>
    rf ⟨∅,by simp,fun k hk hl=>?_⟩
    Hv:=lt2 (n:=11679*k+2)
    om
  | of_succ a ha' ih=>
    ob ⟨U,hU,hu⟩:=ih byO
    bc hl:2^(11679*a+2)≤n
    · rf ⟨B a∪U,?_,?_⟩
      · rw[ps',mAs] at hU
        Hv:=mulL (2^a) (cul (B a) U)
        rw[mul_add] at this
        Hv:=hb a ha hl
        om
      · iN k hk h
        rcases hk.eq_or_lt with rfl|ht
        · go subset_union_left
        · go (hu k ht h).trans subset_union_right
    · go ⟨∅,by simp,fun k hk h=>(hl ((p2L byO).trans h)).elim⟩
 ob ⟨U,hU,hu⟩:=all 17 lre byO
 rf ⟨n,byO,S \ U,fun i hi=>(mf.mp (hs (mem_sdiff.mp hi).1)).1,?_,?_⟩
 · Hv hh:=fence_bound (fun i=>16*F i) n (by
     iN i;Hv :F i≤F (i+1):=F_mono (Nat.le_succ i);om)
   ch 5*n+5*F n≤2*(16*F n)+5*D.card at hh
   Hv:=clc (show S⊆S \ U∪U from fun i hi=>by
    bc ht:i∈U
    · go mem_union_right _ ht
    · go mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩))
   Hv:=cul (S \ U) U
   un r at hd
   om
 · iN i hi k hk hl
   by_contra hh
   go (mem_sdiff.mp hi).2 (hu k hk hl (mf.mpr ⟨(mem_sdiff.mp hi).1,hh⟩))

/-- A repeated window imposes both low zeros and a polynomial factor at the centre. -/
theorem return_factor {m a b:N}(h:β a%2^(4*m+2)=β b%2^(4*m+2)):
  (∀d≤2*m,β (a+d)%4=β (b+d)%4) ∧
  ∃c,β (a+m)^^^β (b+m)=2^(2*m+2+σ m (β a))*(P7)^[m] c:=by
 ob ⟨c,hc⟩:=(loEq ..).mpr h
 rf ⟨fun d hd=>copy_at h d byO,c,?_⟩
 Hv he:=move_tail m (β a) (2*m+2+σ m (β a)) c byO
 rw[show μ m (β a)+(2*m+2+σ m (β a))=4*m+2 by Hv:=feeEq m (β a);om,
  ←hc,←xa7,xs7,zx7] at he
 Hv step (x):β (x+m)=δ^[m] (β x):=by rw[orbit4,orbit4,aCo,itA]
 rw[step,step,he,←xa7,xs7,zx7]

theorem return_spacing {i a b m q:N}(hm:2*m<q)
  (ha:q∣i-a)(hb:q∣i-b)(h:a<b)(hi:b≤ i):a+2*m<b:=by
 Hv hd:=N.dvd_sub ha hb
 rw[(byO:i-a-(i-b)=b-a)] at hd
 Hv:=ldv byO hd
 om

/-- Equal ranks force the entire span, even of overlapping copies, to be long. -/
theorem flat_span {x y m:N}(h:m≤x)(lt:x<y)(hr:F x=F y)
  (he:β (x-m)%2^(4*m+2)=β (y-m)%2^(4*m+2)):
  F (x-m)=F (y+m+1):=by
 Hv same (t) (ht:t≤2*m+1):σ t (β (x-m))=σ t (β (y-m)):=
  shorts_stable (.inl byO) he
 Hv ha:=shorts_from_71 m (x-m)
 Hv hb:=shorts_from_71 m (y-m)
 rw[sac h,same m byO] at ha
 rw[sac byO] at hb
 Hv flat (t) (ht:t≤2*m+1):F (x-m)=F (y-m+t):=by
  induction t with
  |zero=>rw[az0];om
  |succ t ih=>
    Hv:=ih byO
    Hv a:=F_mono ((byO:x-m+(t+1)≤y-m+t))
    Hv b:=F_mono (lar (x-m) (t+1))
    Hv c:=shorts_from_71 (t+1) (x-m)
    rw[same _ ht] at c
    Hv:=shorts_from_71 (t+1) (y-m)
    om
 rw[←(byO:y-m+(2*m+1)=y+m+1),flat _ lre]

/-- More than R times 2^b copies in R rank classes require a long flat span. -/
theorem copy_limit {i m k b R:N}{A:Finset N}(hc:R*2^b<A.card)
  (ha:∀j∈A,m≤j∧j≤ i∧2^k∣i-j∧2^k∣F i-F j ∧
   F i-F j<R*2^k∧β (j-m)%2^(4*m+2)=β (i-m)%2^(4*m+2)):
  σ (2*m+1) (β (i-m))=0∧∃x∈A,∃y∈A,x<y∧2^(k+b)∣y-x ∧
   F (x-m)=F (y+m+1)∧4*m+2+2^(k+b)<F (x-m)+2:=by
 let q:=2^k
 let f:=fun j=>((F i-F j)/q,(i-j)/q%2^b)
 Hv hu:Set.MapsTo f ↑A ↑(rg R ×ˢ rg (2^b)):=by
  iN j hj
  go mPr.mpr ⟨mr.mpr ((dlm (pos2 k)).mpr
   (ha j hj).2.2.2.2.1),mr.mpr (modL _ (pos2 b))⟩
 ob ⟨x,hx,y,hy,hne,e⟩:=exists_ne_map_eq_of_card_lt_of_maps_to
  (by rw[card_product,cr,cr];go hc) hu
 wlog h:x<y generalizing x y
 · go this y hy x hx hne.symm e.symm byO
 ob ⟨ax,bx,dx,rx,_,ex⟩:=ha x hx
 ob ⟨ay,by',dy,ry,_,ey⟩:=ha y hy
 Hv eq:=cgA (q*·) (cgA Prod.fst e)
 ch 2^k*((F i-F x)/2^k)=2^k*((F i-F y)/2^k) at eq
 rw[N.mul_div_cancel' rx,N.mul_div_cancel' ry] at eq
 Hv ht:=N.ModEq.mul_left' q (show (i-y)/q ≡ (i-x)/q [MOD 2^b] from cgA Prod.snd e.symm)
 un q at ht
 rw[N.mul_div_cancel' dy,N.mul_div_cancel' dx,←pa] at ht
 Hv hd:=(N.modEq_iff_dvd' ((byO:i-y≤ i-x))).mp ht
 rw[(byO:i-x-(i-y)=y-x)] at hd
 Hv he:=ex.trans ey.symm
 Hv:=F_mono bx
 Hv:=F_mono by'
 Hv hf:=flat_span ax h ((byO:F x=F y)) he
 Hv hg:=F_mono ((byO:x-m≤y-m))
 Hv hh:=F_mono ((byO:y-m≤y+m+1))
 rf ⟨?_,x,hx,y,hy,h,hd,hf,flat_gap_bound (b:=k+b) ((byO:x-m<y-m)) byO
  (by rwa [(byO:y-m-(x-m)=y-x)]) he⟩
 Hv hw:=shorts_from_71 (2*m+1) (y-m)
 rw[shorts_stable (.inl byO) ey,(byO:y-m+(2*m+1)=y+m+1)] at hw
 om

/-- Trade rank growth against an uninterrupted run of long blocks. -/
theorem return_tradeoff {k i:N}(h:returnsAt k i)(b:N)(hb:b≤k):
  let m:=2920*k
  let L:=2^(11679*k+2)
  (∃j< i,i-j<L∧2^(k-b+k)≤F i-F j∧16*2^(k-b+k)<5*(i-j) ∧
   2^k∣i-j∧β (j-m)%2^(4*m+2)=β (i-m)%2^(4*m+2)) ∨
  (σ (2*m+1) (β (i-m))=0∧∃x, i<x+L∧m≤x∧x+2^(k+b)≤ i ∧
   F (x-m)=F (x+2^(k+b)+m+1)∧4*m+2+2^(k+b)<F (x-m)+2):=by
 ob ⟨_,hi,_,T,ht,hs⟩:=h
 ds
 bc he:∃j∈T,2^(k-b+k)≤F i-F j
 · ob ⟨j,hj,hr⟩:=he
   ob ⟨_,lt,hl,hd,_,hg,hw⟩:=hs j hj
   go .inl ⟨j,lt,hl,hr,byO,hd,hw⟩
 push Not at he
 Hv ha:i ∉ T:=fun hi=>(lt_irrefl i) (hs i hi).2.1
 Hv hc:2^(k-b)*2^b<(insert i T).card:=by
  rw[←pa,sac hb,cin ha];om
 ob ⟨hz,x,hx,y,hy,hxy,hd,hf,hr⟩:=copy_limit (i:=i) (m:=2920*k) (k:=k) hc (by
  iN j hj
  rw[←pa]
  rcases mem_insert.mp hj with rfl|h
  · go ⟨hi,lre,by simp,by simp,by rw[N.sub_self];go pos2 _,rfl⟩
  ob ⟨a,c,_,d,e,_,f⟩:=hs j h
  go ⟨a,c.le,d,e,he j h,f⟩)
 Hv hy':y≤ i:=(mem_insert.mp hy).elim (fun e=>e.le) (fun h=>(hs y h).2.1.le)
 ob ⟨hm,_,hl,_⟩:=hs x ((mem_insert.mp hx).resolve_left byO)
 Hv:=ldv (byO:0<y-x) hd
 rf .inr ⟨hz,x,byO,hm,byO,?_,hr⟩
 go le_antisymm (F_mono byO) ((F_mono ((byO:x+2^(k+b)+2920*k+1≤y+2920*k+1))).trans hf.ge)

theorem return_floor {k i:N}(h:returnsAt k i):2^(k+k/2)≤F i:=by
 rcases return_tradeoff h (k/2) byO with ⟨j,_,_,hr,_⟩|⟨_,x,_,_,hx,_,hr⟩
 · go (p2L byO).trans (hr.trans (subL ..))
 · Hv:=F_mono ((subL x (2920*k)).trans ((lar ..).trans hx))
   om

/-- Visits to one residue with disjoint input intervals. -/
def echo (w:N)(T:Finset N)(v:N):Prop:=
 ∀a∈T,∀b∈T,a<b→μ a v+w≤μ b v∧(δ^[a] v)%2^(w+1)=(δ^[b] v)%2^(w+1)

pL echoFee {n v z:N}(h:v%2^(μ n v+1)=z%2^(μ n v+1)):
  μ n v=μ n z:=by
 Hv:=feeEq n v
 Hv:=feeEq n z
 Hv:=shorts_stable (n:=n) (.inr byO) h
 om

/-- Each repeat fixes w bits. -/
theorem echo_mass (w D:N)(T A:Finset N)(ht:∀n∈T,2*n+w+1≤D)
  (ha:A⊆rg (2^D))(he:∀v∈A,echo w T v):
  A.card*2^(w*(T.card-1))≤2^D:=by
 Hv h:=clc ha
 rw[cr] at h
 induction T using Finset.induction_on_max generalizing A with
 | empty=>simpa using h
 | insert n T hn ih=>
   rw[cin (fun a=>(hn n a).false),asc]
   rcases T.eq_empty_or_nonempty with rfl|⟨a,ha'⟩
   · simpa using h
   let f:=fun p:N×N=>p.1^^^(2^(μ n p.1+1)*p.2)
   let S:=A ×ˢ rg (2^w)
   Hv last:=mem_insert_self n T
   Hv keep {v x:N} (hv:v∈A) (b) (hb:b∈T):
     μ b v=μ b (f (v,x))∧(δ^[b] v)%2^(w+1)=(δ^[b] (f (v,x)))%2^(w+1):=by
    Hv hh:=(he v hv b (mem_insert_of_mem hb) n last (hn b hb)).1
    Hv hd:2^(μ b v+1)∣v^^^f (v,x):=by
     dsr[f]
     rw[←xa7,xs7,zx7]
     go dvd_mul_of_dvd_left (powD 2 byO) _
    rf ⟨echoFee ((loEq ..).mp hd),?_⟩
    dsr[f]
    rw[(byO:μ n v+1=μ b v+(μ n v+1-μ b v)),move_tail _ _ _ _ byO,
     ←loEq,←xa7,xs7,zx7]
    go dvd_mul_of_dvd_left (powD 2 byO) _
   Hv read {v x:N} (hv:v∈A):
     (δ^[a] (f (v,x))^^^δ^[n] (f (v,x)))%2^(w+1)=(2*(P7)^[n] x)%2^(w+1):=by
    rw[xorM,←(keep hv a ha').2,(he v hv a (mem_insert_of_mem ha') n last (hn a ha')).2]
    dsr[f]
    rw[move_tail _ _ _ _ byD,pow_one,←xorM,←xa7,xs7,zx7]
   Hv hi:Set.InjOn f ↑S:=by
    rintro ⟨v,x⟩ hv ⟨u,y⟩ hu eq
    ob ⟨hv,hx⟩:=mPr.mp hv
    ob ⟨hu,hy⟩:=mPr.mp hu
    Hv hx':=read (x:=x) hv
    rw[eq,read hu,←loEq,←tx7,←pnX,ps',
     N.mul_dvd_mul_iff_left byD,mapDv _ (pn2 n) (pnMod n),loEq,
     mEL (mr.mp hx),mEL (mr.mp hy)] at hx'
    ch y=x at hx'
    subst y
    Hv hc (b):μ n b=μ n (f (b,x)):=by
     ap echoFee
     dsr[f]
     rw[←loEq,←xa7,xs7,zx7]
     go dvd_mul_right ..
    Hv hg:=hc v
    rw[eq,←hc] at hg
    dsr[f] at eq
    rw[hg,xc7,xc7 u] at eq
    go Prod.ext (xor_cancel_left eq) rfl
   Hv hs:S.image f⊆rg (2^D):=by
    iN z hz
    ob ⟨⟨v,x⟩,hv,rfl⟩:=mIm.mp hz
    ob ⟨hv,hx⟩:=mPr.mp hv
    ap mr.mpr
    rf xlt (mr.mp (ha hv)) ?_
    Hv:=feeEq n v
    Hv:=ht n last
    go (N.mul_lt_mul_of_pos_left (mr.mp hx) (pos2 (μ n v+1))).trans_le
     (by rw[←pa];go p2L byO)
   Hv hi':=ih _ (fun b hb=>ht b (mem_insert_of_mem hb)) hs (by
    iN z hz b hb c hc hbc
    ob ⟨⟨v,x⟩,hv,rfl⟩:=mIm.mp hz
    Hv hv:v∈A:=(mPr.mp hv).1
    rw[←(keep hv b hb).1,←(keep hv c hc).1,←(keep hv b hb).2,←(keep hv c hc).2]
    go he v hv b (mem_insert_of_mem hb) c (mem_insert_of_mem hc) hbc)
    ((clc hs).trans_eq (cr _))
   rw[card_image_of_injOn hi,card_product,cr,mAs,←pa,
    show w+w*(T.card-1)=w*T.card by
     rw[←mul_one_add, show 1+(T.card-1)=T.card by Hv:=card_pos.mpr ⟨a,ha'⟩;om]] at hi'
   go hi'
private def slots (k:N):=((rg (2^(11679*k+2))).filter fun t=>2^k∣t)

def cluster (k v:N):Prop:=
 ∃T∈(slots k).powersetCard (2^k),echo (11680*k+1) (insert (2^(11679*k+2)) T) v

/-- Union bound over all aligned schedules. -/
theorem cluster_mass {k D:N}(hk:1≤k)(hd:2*2^(11679*k+2)+11680*k+2≤D)
  (A:Finset N)(ha:A⊆rg (2^D))(he:∀v∈A,cluster k v):
  A.card*2^((2*k-1)*2^k)≤2^D:=by
 classical
 let L:=2^(11679*k+2)
 let q:=2^k
 let w:=11680*k+1
 let s:=11678*k+2
 let B:=(slots k).powersetCard q
 let C:=fun T:Finset N=>A.filter (echo w (insert L T))
 Hv hu:A⊆B.biUnion C:=by
  iN v hv
  ob ⟨T,ht,h⟩:=he v hv
  go mem_biUnion.mpr ⟨T,ht,mf.mpr ⟨hv,h⟩⟩
 Hv hc:(slots k).card≤2^s:=by
  rw[←cr (2^s)]
  ap card_le_card_of_injOn (fun t=>t/q)
  · iN t ht
    rw[mem_coe,slots,mf] at ht
    ap mr.mpr
    ch t/2^k<2^s
    rw[dlm (pos2 k),←pa,show s+k=11679*k+2 by un s;om]
    go mr.mp ht.1
  · iN x hx y hy h
    Hv hh:=cgA (q*·) h
    rw[N.mul_div_cancel' (mf.mp hx).2,N.mul_div_cancel' (mf.mp hy).2] at hh
    go hh
 Hv hb:B.card≤2^(s*q):=by
  un B
  rw[card_powersetCard,pm]
  go (N.choose_le_pow ..).trans (powL hc _)
 Hv ht:A.card*2^(w*q)≤2^(s*q)*2^D:=by
  ap (mulR _ ((clc hu).trans card_biUnion_le)).trans
  rw[Finset.sum_mul]
  ap le_trans _ (mulR _ hb)
  rw[←smul_eq_mul B.card (2^D),←sum_const]
  ap sls
  iN T hT
  ob ⟨hs,hh⟩:=mem_powersetCard.mp hT
  Hv hl (n) (hn:n∈T):n<L:=mr.mp (mf.mp (hs hn)).1
  Hv h:=echo_mass w D (insert L T) (C T) (by
   iN n hn
   Hv hn:n≤L:=(mem_insert.mp hn).elim Eq.le (fun t=>(hl n t).le)
   un w;un L at hn;om)
   ((filter_subset ..).trans ha) (fun v hv=>(mf.mp hv).2)
  rwa [cin (fun hn=>(hl L hn).false),hh,asc] at h
 rw[show w=s+(2*k-1) by un w s;om,add_mul,pa,mul_left_comm] at ht
 go canM ht byP

/-- A long centre separates the input intervals, even at minimum lag. -/
theorem cluster_of_return {k a D:N}(hd:2*2^(11679*k+2)+11680*k+2≤D)
  (h:returnsAt k (a+2^(11679*k+2)+2920*k)):cluster k (β a%2^D):=by
 let L:=2^(11679*k+2)
 let q:=2^k
 let m:=2920*k
 let i:=a+L+m
 let w:=11680*k+1
 Hv hw:w+1=4*m+2:=by un w m;om
 ob ⟨hq,_,hs,T,ht,hT⟩:=h
 ch 2*m<q at hq
 rw[show a+2^(11679*k+2)+2920*k-2920*k=a+L by go asc ..] at hs hT
 ob ⟨S,hS,hc⟩:=exists_subset_card_eq ht
 let f:=fun j:N=>j-m-a
 Hv row (j) (hj:j∈S):a+f j+m=j∧f j<L∧q∣f j:=by
  ob ⟨_,lt,hl,d,_⟩:=hT j (hS hj)
  ch j < i at lt
  ch i-j<L at hl
  ch q∣i-j at d
  un i at lt hl d
  Hv hh:q∣L:=powD 2 byO
  un f
  rw[(byO:j-m-a=L-(a+L+m-j))]
  go ⟨byO,byO,N.dvd_sub hh d⟩
 rf ⟨S.image f,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
 · iN t ht
   ob ⟨j,hj,rfl⟩:=mIm.mp ht
   go mf.mpr ⟨mr.mpr (row j hj).2.1,(row j hj).2.2⟩
 · rwa [card_image_of_injOn (show Set.InjOn f ↑S from fun x hx y hy e=>
     (row x hx).1.symm.trans (by rw[e,(row y hy).1]))]
 Hv get (t) (ht:t∈insert L (S.image f)):
   t≤L∧q∣t∧q∣F i-F (a+t+m)∧β (a+t)%2^(w+1)=β (a+L)%2^(w+1):=by
  rcases mem_insert.mp ht with rfl|ht
  · go ⟨lre,powD 2 byO,by un i;simp,rfl⟩
  ob ⟨j,hj,rfl⟩:=mIm.mp ht
  ob ⟨eq,hl,d⟩:=row j hj
  ob ⟨_,_,_,_,dr,_,he⟩:=hT j (hS hj)
  rw[eq,hw,(byO:a+f j=j-m)]
  go ⟨hl.le,d,dr,he⟩
 Hv info (t) (ht:t∈insert L (S.image f)):
   t≤L∧q∣t∧q∣F (a+L)-F (a+t)∧F (a+t+m+1)=F (a+t+m) ∧
   μ t (β a)=μ t (β a%2^D)∧(δ^[t] (β a%2^D))%2^(w+1)=β (a+L)%2^(w+1):=by
  ob ⟨hl,d,dr,he⟩:=get t ht
  Hv hs':=hs.2 1 (mIc.mpr ⟨lre,byO⟩)
  Hv same (b) (hb:b≤m+1):σ b (β (a+L))+F (a+t)=F (a+t+b):=by
   rw[←shorts_stable (.inl byO) he,shorts_from_71]
  Hv:=same m byO
  Hv hu:=same (m+1) byO
  rw[shAdd,←aAs (a+t) m 1] at hu
  Hv:=shorts_from_71 m (a+L)
  ch 16*σ 1 (δ^[m] (β (a+L)))<5*1 at hs'
  un i at dr
  rw[(byO:F (a+L+m)-F (a+t+m)=F (a+L)-F (a+t))] at dr
  rf ⟨hl,d,dr,byO,echoFee ?_,?_⟩
  · Hv:=feeEq t (β a)
    go (mDv _ (powD 2 (by un L at hl;om:μ t (β a)+1≤D))).symm
  Hv hh:μ t (β a)+(w+1)≤D:=by Hv:=feeEq t (β a);un w;un L at hl;om
  ob ⟨c,hc⟩:=(loEq _ (β a) (β a%2^D)).mpr (mDv _ (powD 2 hh)).symm
  rw[←he,show β (a+t)=δ^[t] (β a) by rw[orbit4,orbit4,aCo,itA]]
  Hv hh':=move_tail t (β a) (w+1) c byO
  rw[←hc,←xa7,xs7,zx7] at hh'
  rw[hh',←loEq,xr7,xs7,zx7]
  go dvd_mul_right ..
 iN x hx y hy hxy
 ob ⟨_,dx,rx,hf,ex,hx'⟩:=info x hx
 ob ⟨hl,dy,ry,_,ey,hy'⟩:=info y hy
 rf ⟨?_,hx'.trans hy'.symm⟩
 Hv d:=N.dvd_sub dy dx
 Hv:=ldv (byO:0<y-x) d
 Hv p:=F_lip (a+x) m
 Hv z:=F_lip (a+x+m+1) (y-x-m-1)
 rw[(byO:a+x+m+1+(y-x-m-1)=a+y)] at z
 Hv r:=N.dvd_sub rx ry
 Hv:=F_mono ((byO:a+y≤a+L))
 rw[(byO:F (a+L)-F (a+x)-(F (a+L)-F (a+y))=F (a+y)-F (a+x))] at r
 Hv:=ldv (byO:0<y-x-(F (a+y)-F (a+x))) (N.dvd_sub d r)
 Hv:=cost_at x a
 Hv:=cost_at y a
 ch μ x (β a%2^D)+w≤μ y (β a%2^D)
 om

/-- Failure forces over 1.8% clustered starts at every fixed level. -/
theorem clusters_of_failure (h:¬S0102){k D:N}(hk:17≤k)
  (hd:2*2^(11679*k+2)+11680*k+2≤D)(B:N):
  ∃n≥B,∃A⊆rg n,9*n<500*A.card∧∀a∈A,cluster k (β a%2^D):=by
 let L:=2^(11679*k+2)+2920*k
 ob ⟨n,hn,A,ha,hc,hs⟩:=simultaneous_returns_of_failure h (B+10000*L)
 let S:=A \ rg L
 Hv hl {i} (hi:i∈S):L≤ i:=not_lt.mp (fun e=>(mem_sdiff.mp hi).2 (mr.mpr e))
 rf ⟨n,byO,S.image (·-L),?_,?_,?_⟩
 · iN a h
   ob ⟨i,hi,rfl⟩:=mIm.mp h
   go mr.mpr (lt_of_le_of_lt (subL ..) (mr.mp (ha (mem_sdiff.mp hi).1)))
 · rw[card_image_of_injOn (show Set.InjOn (·-L) ↑S from fun a x b y e=>by
     Hv:=hl x;Hv:=hl y;ch a-L=b-L at e;om)]
   Hv:=clc (show A⊆S∪rg L from fun i hi=>by
    bc ht:i∈rg L
    · go mem_union_right _ ht
    · go mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩))
   Hv hu:=cul S (rg L)
   rw[cr] at hu
   om
 · iN a ht
   ob ⟨i,hi,rfl⟩:=mIm.mp ht
   ap cluster_of_return hd
   rw[aAs,sac (hl hi)]
   go hs i (mem_sdiff.mp hi).1 k hk (by un L at hn;om)
/-- Count odd digits and twos among the next n boundary digits, starting at step one. -/
def samples:N→N→N×N
 | 0,_=>(0,0)
 | n+1,v=>
   let z:=δ v
   let p:=samples n z
   (p.1+z%2,p.2+if z%4=2 then 1 else 0)

theorem samples_total (n v:N):
  (samples n v).1+(samples n v).2+σ n (δ v)=n:=by
 induction n generalizing v with
 |zero=>rfl
 |succ n ih=>
   Hv:=ih (δ v)
   rw[samples,sh7]
   ds
   split_ifs<;>om

/-- First test the low bit after a long block. When even, test the second bit. -/
theorem density_of_two_bits (h:∃I,∀n≥I,let p:=samples n 4
  8*p.1≤5*(n-F n)∧8*p.2≤5*(n-p.1)):S0102:=by
 ob ⟨I,hI⟩:=h
 ap by_margin
 rf ⟨I+147,fun n hn=>?_⟩
 Hv ht:=hI n byO
 ds at ht
 Hv:=samples_total n 4
 Hv he:=shorts_from_71 (n+1) 0
 rw[show β 0=4 by decide,show F 0=0 by rfl,za0,az0,sh7,
  ifL (byD:4%4=0)] at he
 Hv:=F_lip n 1
 Hv:=F_lip 0 n
 so[za0,show F 0=0 by rfl] at *
 om

/-- Exact next-digit law over all four-bit extensions of any prescribed history. -/
theorem next_digit_mass (m v:N)(f:N→N):
  (∑a∈rg 16,f ((δ^[m+1] (cont7 m v a))%4))=
  if δ^[m] v%4=0 then 8*(f 0+f 2) else 4*(f 0+f 1+f 2+f 3):=by
 let g:=fun z:N=>f (z%4)
 Hv hg (a b:N) (h:a%2^(2*1)=b%2^(2*1)):g a=g b:=cgA f h
 Hv hw (a b:N) (h:a%2^(2*2)=b%2^(2*2)):g (δ a)=g (δ b):=by
  Hv:=feeEq 1 a
  go cgA f ((digit_prefix_iff 1 a b).mpr (ModEq.of_dvd (powD 2 byO) h) 1 lre)
 Hv ht (d:N) (hd:d<4):fiber 1 d g=4*f d:=by
  Hv eq (a:N):g (4*a+d)=f d:=cgA f (byO: (4*a+d)%4=d)
  un fiber cube
  simp_rw[eq]
  rw[sum_const,cr,smul_eq_mul]
  rfl
 simp_rw[itS' δ m]
 ch cube (2*2) (fun a=>g (δ (δ^[m] (cont7 m v a))))=_
 rw[contS m 2 v (fun z=>g (δ z)) hw]
 split
 · rename_i he
   rw[he,sumSh 1 g hg,ht 0 byD,ht 2 byD];ring
 · rename_i he
   rw[sumLg 1 _ byO byO g hg,ht 0 byD,ht 1 byD,ht 2 byD,ht 3 byD];ring

/-- A single bit observed for the width of the word detects every nonzero word. -/
theorem low_trace {v n:N}(hv:v<2^n)(hp:0<v):∃t<n,Λ^[t] v%2=1:=by
 induction n generalizing v with
 |zero=>simp at hv;om
 |succ n ih=>
   cx h
   Hv z (t) (ht:t<n+1):Λ^[t] v%2=0:=by Hv:=h t ht;om
   Hv h0:v%2=0:=z 0 byO
   Hv hs:v^^^Λ v<2^n:=by
    rw[linD,←xa7,←xa7,xs7,zx7]
    rw[ps'] at hv
    go xlt byO byO
   Hv hn:0<v^^^Λ v:=by
    cx he
    Hv ht:Λ v=v:=(xor_eq_zero_iff.mp (byO:v^^^Λ v=0)).symm
    Hv hh:v<2:=(linear_period_iff 0 v).mp ht
    om
   ob ⟨t,ht,he⟩:=ih hs hn
   rw[rowX,←itS,mx7,z t byO,z (t+1) byO] at he
   contradiction

pL pairD (i:N):β i%4=(U7 i+1)%4:=by
 Hv he:β i%4=bw (W i%4)%4:=(low_iff 2 _ _).mpr (modM ..).symm
 Hv hu:U7 i%4=(W i%4)^^^1:=by un U7;rw[show 4=2^2 by decide,xorM]
 rw[he,(byO:(U7 i+1)%4=(U7 i%4+1)%4),hu]
 generalize hr:W i%4=z
 Hv hz:z<4:=hr ▸ modL _ byD
 interval_cases z<;>decide +kernel

/-- A flat span as long as the current word contains all three long digits. -/
theorem flat_digits {i:N}(h:F (i+(F i+2))=F i)(d:N)(hd:1≤d)(hu:d≤3):
  ∃t<F i+2,β (i+t)%4=d:=by
 let n:=F i+2
 let u:=U7 i
 ob ⟨lo,hi⟩:=leadW (i:=i) (w:=F i+2) byO lre
 rw[leading,N.sub_self,N.shiftRight_zero] at lo hi
 rw[(byO:F i+2-1=F i+1)] at lo
 Hv he:2≤u:=(p2L ((byO:1≤F i+1))).trans lo
 Hv step (t) (ht:t<n):U7 (i+t)=Λ^[t] u∧U7 (i+t)%4≠3:=by
  Hv hl:=F_mono ((byO:i≤ i+t))
  Hv hr:=F_mono (show i+t+1≤ i+(F i+2) by un n at ht;om)
  Hv hx:=shorts_from_71 1 (i+t)
  rw[sh7,sh7] at hx
  Hv hh:=prefix_transport i t
  rw[show F (i+t)-F i=0 by Hv:=F_mono (show i+t≤ i+t+1 by om);om,N.shiftRight_zero] at hh
  rw[pairD] at hx
  rf ⟨hh,?_⟩
  split at hx<;>om
 Hv hv:u/2<2^(F i+1):=by ch u<2^(F i+1+1) at hi;rw[ps'] at hi;om
 Hv hs:u/2<2^n:=hv.trans_le (p2L (by un n;om))
 interval_cases d
 · let v:=u^^^(u>>>1)^^^1
   Hv hv':0<v:=by
    cx hh
    Hv hh':u=(u>>>1)^^^1:=xor_eq_zero_iff.mp (by rw[←xa7];ch v=0;om)
    rw[shrD,pow_one] at hh'
    Hv hlow:u<2^(F i+1):=hh'.symm ▸ xlt hv (otp byO)
    go (not_lt.mpr lo) hlow
   Hv hv'':v<2^n:=xlt (xlt hi (by rw[shrD];go hs)) (otp byO)
   ob ⟨t,ht,e⟩:=low_trace hv'' hv'
   ob ⟨a,b⟩:=step t ht
   rf ⟨t,ht,?_⟩
   un v at e
   rw[rowX,rowX,←itShr,←a,iterate_fixed (show Λ 1=1 by decide),shrD,pow_one,
    mx7,mx7] at e
   rw[pairD]
   Hv hx:U7 (i+t)%4=U7 (i+t)%2+2*(U7 (i+t)/2%2):=N.mod_mul (a:=2) (b:=2)
   Hv h0:U7 (i+t)%4=0:=by split_ifs at e<;>om
   om
 · ob ⟨t,ht,e⟩:=low_trace (v:=u) (n:=n) hi byO
   ob ⟨a,b⟩:=step t ht
   rw[←a] at e
   rf ⟨t,ht,?_⟩
   rw[pairD];om
 · ob ⟨t,ht,e⟩:=low_trace (v:=u>>>1) (n:=n) (by rw[shrD];go hs) (by rw[shrD,pow_one];om)
   ob ⟨a,b⟩:=step t ht
   rw[←itShr,←a,shrD,pow_one] at e
   rf ⟨t,ht,?_⟩
   rw[pairD];om

/-- If the second wait overruns q, the first odd phase of the projected
word is a deadline. The last odd phase at an odd index before q bounds it. -/
theorem folded_wait (u:Mark)(e:N)(hx:2*u.val+1<2^(2^(e+1))):
  let q:=2^(e+1)
  let p:=markGap u
  let g:=markGap (nextMark u)
  p+g≤2*q∧g≤3*2^e:=by
 let q:=2^(e+1)
 let x:=2*u.val+1
 let p:=markGap u
 let y:=(nextMark u).val
 let v:=2*y+1
 let g:=markGap (nextMark u)
 Hv hq:q=2*2^e:=ps' ..
 Hv hpos:=pos2 e
 Hv hp:p≤q:=gap_le _ _ hx
 Hv hy:y<2^q:=(itLt p q x).mpr hx
 Hv he:y=Λ^[p] x:=rfl
 Hv hm:=u.property
 ch p+g≤2*q∧g≤3*2^e
 bc hg:g≤q
 · om
 Hv h8:y%8=3:=by
  Hv hh:y%4=3:=(nextMark u).property
  Hv h:y%8≠7:=fun h=>hg (by ch markGap (nextMark u)≤q;rw[(markGap_one_iff _).mpr h];om)
  om
 Hv ht:Λ^[q-p] y=x:=by rw[he,←itA,sac hp,linear_period hx]
 Hv hp':p<q:=by
  cx h
  rw[(byO:q-p=0),iterate_zero_apply] at ht
  un x at ht;om
 Hv hl:v>>>q=1:=by
  Hv hv:2^q≤v:=le_of_not_gt fun h=>hg (gap_le _ _ h)
  rw[shrD];un v at *
  go N.div_eq_of_lt_le byO byO
 Hv hv:Λ^[q] v=v^^^1:=by
  rw[linear_pow,jump,←show q=2^(e+1) by rfl,shrA,hl,shrD,del (otp byO),xz7]
 Hv proj (t:N):Λ^[t] v/2=Λ^[t] y:=by
  rw[show Λ^[t] v/2=Λ^[t] v>>>1 by rw[shrD,pow_one],itShr,shrD,pow_one,
   show v/2=y by un v;om]
 Hv miss (t:N) (a:0<t) (b:t<g):Λ^[t] v%4≠3:=preM a b
 Hv first (t:N) (a:0<t) (b:t+q<g):Λ^[t] y%2=0:=by
  Hv h1:=miss t a byO
  Hv h2:=miss (t+q) byO b
  cx h
  Hv hd:Λ^[t] v%4=2:=by Hv:=proj t;om
  rw[itA,hv,rowX,iterate_fixed (show Λ 1=1 by decide),show 4=2^2 by decide,xorM,
   show Λ^[t] v%2^2=2 from hd] at h2
  go h2 byD
 ct
 · cx h
   Hv:=first (q-p) byO byO
   rw[ht] at this;un x at this;om
 cx h
 Hv hr (t:N) (a:0<t) (b:t≤2^e):Λ^[t] y%2=0:=first _ a byO
 Hv hpr:0<p:=N.zero_lt_succ _
 Hv x1:Λ x%2=1:=by rw[linD,mx7,mx7];un x;split_ifs<;>om
 Hv hex:∃s:N,s≤p∧s%2=1∧Λ^[q-s] y%2=1:=by
  bc b:p%2=1
  · go ⟨p,lre,b,by rw[ht];un x;om⟩
  rf ⟨p-1,byO,byO,?_⟩
  rw[(byO:q-(p-1)=q-p+1),itS',ht,x1]
 let s:=N.find hex
 obtain ⟨hs,hs',hw⟩:s≤p∧s%2=1∧Λ^[q-s] y%2=1:=N.find_spec hex
 Hv hs0:s≤q:=hs.trans hp
 let w:=Λ^[q-s] y
 ch w%2=1 at hw
 Hv hh (j:N) (hj:1≤j) (hj':j≤e):Λ^[2^j] w%2=0:=by
  Hv hb:=p2L hj'
  Hv ha:2∣2^j:=dvd_pow_self _ byO
  Hv ht':=dv0 ha
  un w
  rw[←itA]
  bc hjs:2^j<s
  · Hv lt:2^j≤s:=hjs.le
    rw[show 2^j+(q-s)=q-(s-2^j) by symm;ap N.sub_eq_of_eq_add;rw[aCo (2^j),aAs,asl lt,sac hs0]]
    cx hn
    go N.find_min hex (m:=s-2^j) (by ch _<s;Hv:=pos2 j;om) ⟨(subL ..).trans hs,by clear * - ht' hs' lt;om,by clear * - hn;om⟩
  rw[(byO:2^j+(q-s)=2^j-s+q),itA,linear_period hy]
  go hr _ byO byO
 Hv hz:w<2^q:=(itLt ..).mpr hy
 Hv agree (j:N) (hj:1≤j) (hj':j≤e+1):(w>>>2^j)%2=(y>>>2^j)%2:=by
  induction hj' using N.decreasingInduction with
  | self=>rw[shrD,shrD,del hz,del hy]
  | of_succ j hj' ih=>
    Hv hw':=hh j hj byO
    Hv hy':=hr (2^j) (pos2 j) (p2L byO)
    Hv hi:=ih byO
    rw[show 2^(j+1)=2^j+2^j by rw[ps];om] at hi
    so[linear_pow,jump,mx7] at hw' hy'
    split_ifs at hw' hy'<;>om
 Hv ht2:=agree 1 byD byO
 rw[shrD,shrD] at ht2
 Hv ht3:w%4≠3:=by
  bc hsp:s=p
  · un w at *;rw[hsp,ht] at ht2;un x at ht2;om
  un w
  rw[he,←itA,(byO:q-s+p=p-s+q),itA,linear_period hx]
  go preM (u:=u) byO (by ch _<p;om)
 Hv h3:=miss (q-s) byO byO
 Hv h4:=miss (q-s+1) byO byO
 Hv he':Λ^[q-s] v/2=w:=proj _
 rw[itS',linPair,(byO:Λ^[q-s] v%16=2)] at h4
 go h4 byD

/-- Sum of the two waits straddling the dyadic boundary. -/
theorem boundary_wait (e r:N)(hr:r+3=2^e):τ (r+2)≤τ r+2*2^e:=by
 cases e with
 |zero=>om
 |succ e=>
   Hv hx:2*(H7 r).val+1<2^(2^(e+1)):=by
    Hv:=((deep_mark_iff r _).mp rfl).1
    rw[←hr,ps'];om
   Hv hh:=(folded_wait (H7 r) e hx).1
   ch τ r+markGap (H7 r)+markGap (nextMark (H7 r))≤_
   om

pL echo_bit {e a v:N}(hv:v<2^(2^e))(hz:v%4=0)
  (ha:a<e)(ho:Λ^[2^a] v%2=1):
  ∃b<e,b≠a∧Λ^[2^b] v%2=1:=by
 let s:=fun j:N=>(v>>>2^j)%2
 Hv hs (j:N):Λ^[2^j] v%2=1↔s j≠s (j+1):=by
  un s
  rw[linear_pow,jump,ps',two_mul,xa7,mx7,mx7,(byO:v%2=0)]
  split_ifs<;>simp_all only [ne_eq,not_true_eq_false,not_false_eq_true]
 cx h
 Hv z (j) (hj:j≤e):s j=if j≤a then 0 else 1:=by
  induction j with
  |zero=>simp[s,shrD];om
  |succ j ih=>
    Hv:=ih byO
    bc he:j=a
    · subst j;Hv:=(hs a).mp ho;un s at *;split_ifs at *<;>om
    Hv hh:¬ (s j≠s (j+1)):=fun ht=>h j hj he ((hs j).mpr ht)
    split_ifs at *<;>om
 Hv:=z e lre
 rw[ifR (not_le.mpr ha),show s e=0 by simp[s,shrD,del hv]] at this
 contradiction

pL pOrd {i j:N}(h:i<j):2*2^i≤2^j:=by rw[←ps'];go p2L h

pL diffRig {a b c d:N}(ha:a<c)(hd:d≠c)
  (he:2^a+2^d=2^c+2^b):False:=by
 Hv:=pOrd ha;Hv:=pos2 c
 Hv:=pos2 b
 rcases lt_or_gt_of_ne hd with h|h
 · Hv:=pOrd h;om
 Hv:=pOrd h
 bc hb:b<d
 · Hv:=pOrd hb;Hv:=pos2 a;om
 Hv:=p2L (not_lt.mp hb);om

/-- A nonzero word has at least e/2 phases with a nonzero low pair.
A missed phase forces an echo at a distinct difference of powers of two. -/
theorem pair_support {e v:N}(hv:v<2^(2^e))(hp:0<v):
  e≤2*((rg (2^e)).filter fun t=>Λ^[t] v%4≠0).card:=by
 let q:=2^e
 let S:=(rg q).filter fun t=>Λ^[t] v%4≠0
 ob ⟨u,hu,ho⟩:=low_trace hv hp
 let T:=fun a:N=>u+q-2^a
 Hv hper:IsPeriodicPt Λ q v:=linear_period hv
 Hv mem (j:N):j%q∈S↔Λ^[j] v%4≠0:=by
  rw[mf,mr,hper.iterate_mod_apply]
  go and_iff_right (modL j (pos2 _))
 let A:=(rg e).filter fun a=>T a%q∈S
 Hv hin:A.card≤S.card:=by
  ap card_le_card_of_injOn (fun a=>T a%q)
  · go fun a ha=>(mf.mp ha).2
  iN a ha c hc h
  Hv ha:=pOrd (mr.mp (mf.mp ha).1)
  Hv hc:=pOrd (mr.mp (mf.mp hc).1)
  Hv hx:T a=T c:=ModEq.eq_of_abs_lt h (by rw[abs_lt];un T q;om)
  un T q at hx
  rcases lt_trichotomy a c with h|h|h
  · Hv:=pOrd h;Hv:=pos2 a;om
  · go h
  · Hv:=pOrd h;Hv:=pos2 c;om
 Hv he (a:N) (ha:a∈rg e \ A):∃b<e,b≠a∧(T a+2^b)%q∈S:=by
  ob ⟨h₀,h₁⟩:=mem_sdiff.mp ha
  Hv hz:Λ^[T a] v%4=0:=by_contra fun h=>h₁ (mf.mpr ⟨h₀,(mem _).mpr h⟩)
  Hv hx:Λ^[2^a] (Λ^[T a] v)%2=1:=by
   rw[←itA,show 2^a+T a=u+q by un T q;Hv:=pOrd (mr.mp h₀);om,
    itA,hper.eq,ho]
  ob ⟨b,hb,hn,h⟩:=echo_bit ((itLt ..).mpr hv) hz (mr.mp h₀) hx
  rw[←itA,aCo] at h
  go ⟨b,hb,hn,(mem _).mpr byO⟩
 choose! b hb using he
 Hv hout:(rg e \ A).card≤S.card:=by
  ap card_le_card_of_injOn (fun a=>(T a+2^(b a))%q)
  · go fun a ha=>(hb a ha).2.2
  iN a ha c hc h
  Hv ha':=pOrd (mr.mp (mem_sdiff.mp ha).1)
  Hv hc':=pOrd (mr.mp (mem_sdiff.mp hc).1)
  Hv:=pOrd (hb a ha).1
  Hv:=pOrd (hb c hc).1
  Hv:=pos2 a
  Hv:=pos2 c
  Hv hx:T a+2^(b a)=T c+2^(b c):=ModEq.eq_of_abs_lt h (by rw[abs_lt];un T q;om)
  un T q at hx
  rcases lt_trichotomy a c with h|h|h
  · go (diffRig (b:=b a) h (hb c hc).2.1 byO).elim
  · go h
  · go (diffRig (b:=b c) h (hb a ha).2.1 byO).elim
 rw[card_sdiff_of_subset (filter_subset ..),cr] at hout
 ch e≤2*S.card;un A at hin;om
/- The right shift S satisfies S²+S=I+Λ over the binary field.
The recurrence below gives fb d = S^d + (I+S)^d. Each positive d
preserves the leading bit. Multiplying these operators for d=1..m
converts any two silent columns at distance d into a silent pair. -/
private def fb:N→N→N
 | 0,_=>0
 | d+1,v=>v>>>d^^^fb d v^^^(fb d v>>>1)
private def foldRows:N→N→N
 | 0,v=>v
 | m+1,v=>fb (m+1) (foldRows m v)
pL fb_shr (m v i:N):fb m v>>>i=fb m (v>>>i):=by
 induction m with
 |zero=>simp[fb]
 |succ m ih=>
   rw[fb,fb,xShr,xShr,←shrA,aCo,shrA,←shrA,←shrA,aCo 1 i,shrA (fb m v) i 1,ih]
pL fbIt (m v t:N):Λ^[t] (fb m v)=fb m (Λ^[t] v):=by
 induction m with
 |zero=>simp[fb,iterate_fixed (show Λ 0=0 from rfl)]
 |succ m ih=>rw[fb,fb,rowX,rowX,←itShr,←itShr,ih]
pL foldSh (m v i:N):foldRows m v>>>i=foldRows m (v>>>i):=by
 induction m with
 |zero=>rfl
 |succ m ih=>rw[foldRows,foldRows,fb_shr,ih]
pL foldIt (m v t:N):Λ^[t] (foldRows m v)=foldRows m (Λ^[t] v):=by
 induction m with
 |zero=>rfl
 |succ m ih=>rw[foldRows,foldRows,fbIt,ih]
pL foldW {v d:N}(m:N)(h:2^d≤v∧v<2^(d+1)):
  2^d≤foldRows m v∧foldRows m v<2^(d+1):=by
 Hv one (j:N):fb (j+1) 1=1:=by
  induction j with
  |zero=>rfl
  |succ j ih=>rw[fb,ih,shrD,del (otp byO)];rfl
 Hv fx:foldRows m 1=1:=by
  induction m with
  |zero=>rfl
  |succ m ih=>rw[foldRows,ih,one]
 Hv hh (x:N):x>>>d=1↔2^d≤x∧x<2^(d+1):=by
  rw[shrD,(byO:x/2^d=1↔1≤x/2^d∧x/2^d<2),
   N.le_div_iff_mul_le byP,dlm byP,one_mul,ps']
 rw[←hh,foldSh,(hh v).mpr h,fx]
pL fb_high (d v:N):
  fb (d+1) v>>>1=v>>>(d+1)^^^(fb d v^^^Λ (fb d v)):=by
 rw[fb,xShr,xShr,←shrA,←shrA,linear,jump,
  ←xa7 (fb d v),←xa7 (fb d v),xs7,zx7,xa7]
pL fbTr {v d r:N}(h:∀t≤d,Λ^[t] v%2^r=0):fb d v%2^r=0:=by
 induction d using N.strong_induction_on generalizing v with
 | ind d ih=>
   match d with
   | 0=>simp[fb]
   | 1=>simpa [fb] using h 0 byD
   | k+2=>
     rw[fb,fb_high,←xa7,xr7 (v>>>(k+1)),
      xs7,zx7,xorM,xorM,ih (k+1) byO (fun t ht=>h t byO),
      ih k byO (fun t ht=>h t byO),←show Λ^[1] (fb k v)=Λ (fb k v) from rfl,
      fbIt,ih k byO (fun t ht=>by rw[←itA];go h _ byO)]
     rfl
pL fb_pair {v d:N}(h:∀t≤d+1,Λ^[t] v%2=0∧(Λ^[t] v>>>(d+1))%2=0):
  fb (d+1) v%4=0:=by
 Hv h₀:=fbTr (r:=1) (d:=d+1) (v:=v) (fun t ht=>(h t ht).1)
 Hv h₁:fb (d+1) v>>>1%2=0:=by
  rw[fb_high,show 2=2^1 by rfl,xorM,xorM,
   fbTr (r:=1) (d:=d) (v:=v) (fun t ht=>(h t byO).1),
   ←show Λ^[1] (fb d v)=Λ (fb d v) from rfl,fbIt,
   fbTr (r:=1) (d:=d) (v:=Λ^[1] v) (fun t ht=>by rw[←itA];go (h _ byO).1)]
  Hv hs:v>>>(d+1)%2^1=0:=(h 0 byO).2
  rw[hs];rfl
 rw[shrD] at h₁
 om
pL foldTr {v m r:N}(h:∀t≤m^2,Λ^[t] v%2^r=0):foldRows m v%2^r=0:=by
 induction m generalizing v with
 |zero=>go h 0 byO
 |succ m ih=>
   rw[foldRows]
   ap fbTr
   iN t ht
   rw[foldIt]
   go ih (fun j hj=>by rw[←itA];go h _ (by nlinarith))
pL fold_pair {m v d:N}(hd:0<d)(hm:d≤m)
  (h:∀t≤m^2,Λ^[t] v%2=0∧(Λ^[t] v>>>d)%2=0):foldRows m v%4=0:=by
 induction m generalizing v with
 |zero=>om
 |succ m ih=>
   rw[foldRows]
   bc he:d=m+1
   · subst d
     ap fb_pair
     iN t ht
     rw[foldIt,foldSh]
     ct
     · go foldTr (r:=1) (fun j hj=>by rw[←itA];go (h _ (by nlinarith)).1)
     · go foldTr (r:=1) (fun j hj=>by rw[←itShr,←itA];go (h _ (by nlinarith)).2)
   ap fbTr (r:=2)
   iN t ht
   rw[foldIt]
   go ih byO (fun j hj=>by rw[←itA];go h _ (by nlinarith))
private def silent (m v j:N):Prop:=
 ∀i≤m^2+m,(Λ^[i] v>>>(m-3-j+1))%2=0

pL join_gaps {m v a b:N}(ha:silent m v a)(hb:silent m v b)(hl:a<b)(hu:b+3≤m):
  (foldRows m v>>>m)%4=0:=by
 let d:=m-3-b+1
 Hv hv:2^(2*(m+1))∣foldRows m v>>>d:=by
  ap (linear_zero_trace_iff ..).mp
  iN i hi
  rw[foldSh,foldIt]
  ap fold_pair (d:=b-a) byO byO
  iN t ht
  rw[←itA,←itShr,←shrA,show d+(b-a)=m-3-a+1 by un d;om]
  go ⟨hb _ byO,ha _ byO⟩
 rw[show (foldRows m v>>>m)=(foldRows m v>>>d)>>>(b+2) by
  rw[←shrA,show d+(b+2)=m by un d;om],shrD,←dvdM,
  N.dvd_div_iff_mul_dvd (dvd_trans (powD 2 byO) hv)]
 ch 2^(b+2)*2^2∣_
 rw[←pa];go dvd_trans (powD 2 byO) hv

pL strEven {x:N}(hx:strip x)(hy:strip (Λ x)):
  (defect x>>>1)%2=0:=by
 Hv h:=strOf hx
 Hv hh:=hy.2 0 byD
 rw[N.shiftRight_zero,linPair] at hh
 Hv ht:∀z:Fin 16,stripe z.val→Λ z.val%4≠3→(z.val/2)%2=(z.val/8)%2:=by un stripe;decide +kernel
 Hv hs:=ht ⟨x%16,byO⟩ h hh
 ds at hs
 rw[defect,xShr,←shrA,mx7,shrD,shrD];split<;>om

pL gapSilent {r e j k m u:N}(hw:r+m+2≤2^e)(hj:j+3≤m)
  (ha:k*2^e≤u+loss r e j)(hb:u+loss r e (j+3)+(m^2+m+4)<(k+1)*2^e):
  silent m (defect (wave r e (u+3) m)) j:=by
 iN i hi
 let d:=m-3-j
 Hv strip_at' (t:N) (ht:t≤ i+1):strip (Λ^[t] (wave r e (u+3) m>>>d)):=by
  un wave
  rw[←itShr,←itA,←aAs]
  go strWave (k:=k) hw hj (by ch _<t+(u+3)+_;om) (by ch t+(u+3)+_ < _;om)
 Hv hh:=strip_at' (i+1) lre
 rw[itS'] at hh
 Hv he:=strEven (strip_at' i byO) hh
 rw[defect,←itShr,xShr,←shrA,←shrA,←shrA] at he
 rw[defect,rowX,←itShr _ _ 2,xShr,←shrA]
 rw[show 2+(m-3-j+1)=d+2+1 by un d;om]
 go he

/-- A suitable phase avoids all endpoint intervals. At this phase each
group of three waits saves a period, with at most one extra wait in total.
Two failures would give two silent columns and annihilate the chosen pair. -/
theorem three_wait_batches (r e L:N)
  (hw:r+(3*L+1)+2≤2^e)(he:4*(L*((3*L+1)^2+(3*L+1)+4))<e):
  τ (r+(3*L+1))<τ r+(2*L+2)*2^e:=by
 let q:=2^e
 let m:=3*L+1
 let n:=m^2+m+4
 let D:=loss r e
 let v:=wave r e 3 m>>>m
 Hv hv:2^(r+1)≤v∧v<2^(r+2):=by
  Hv hh:=leadW (w:=r+2) (i:=τ (r+m)) byO (by rw[(hitEx _).2];om)
  rw[leading,(hitEx _).1,(hitEx _).2,(byO:r+m+2-(r+2)=m),(byO:r+2-1=r+1)] at hh
  un v wave
  rw[itShr,←not_lt,itLt,itLt]
  om
 Hv hW:=foldW m (xorB hv.1 hv.2 (show v>>>2<2^(r+1) by
  rw[shrD,dlm byD,←pa];go hv.2.trans_le (p2L byO)))
 let w:=foldRows m (defect v)
 Hv hs:=pair_support (e:=e) (v:=w) (hW.2.trans_le (p2L byO)) ((pos2 _).trans_le hW.1)
 let gap:=fun a j=>Ico ((a+1)*q-(D j+n)) ((a+1)*q-D j)
 let bad:=fun a=>gap a (3*a+3)∪gap a (3*a+4)
 let S:=(rg L).biUnion bad
 Hv hc:S.card≤L*(2*n):=by
  calc
   _≤∑a∈rg L,(bad a).card:=card_biUnion_le
   _≤∑_a∈rg L,2*n:=sls fun a _=>by
    ap (cul ..).trans;un gap;rw[N.card_Ico,N.card_Ico];om
   _=L*(2*n):=by rw[sum_const,cr,smul_eq_mul]
 ob ⟨u,hu,hn⟩:=not_subset.mp (show ¬ ((rg q).filter fun t=>Λ^[t] w%4≠0)⊆S from
  fun h=>by
   Hv:=clc h
   ch e≤2*((rg q).filter fun t=>Λ^[t] w%4≠0).card at hs
   rw[←mAs,mCo L 2,mAs] at hc
   ch 4*(L*n)<e at he
   om)
 ob ⟨hu,hv'⟩:=mf.mp hu
 Hv ht:=mr.mp hu
 let V:=defect (wave r e (u+3) m)
 Hv hz:(foldRows m V>>>m)%4≠0:=by
  un w v defect wave at hv'
  rw[foldIt,rowX,←itShr _ _ 2,←itShr _ _ m,←itA,←aAs] at hv'
  un V defect
  rw[foldSh,xShr,←shrA,aCo 2 m,shrA]
  go hv'
 Hv step (a:N) (ha:a≤L):a*q≤u+D (3*a) ∨
   a*q≤u+D (3*a+1)∧∃j<3*a,silent m V j:=by
  induction a with
  |zero=>simp
  |succ a ih=>
    Hv hh:u∉bad a:=fun h=>hn (mem_biUnion.mpr ⟨a,mr.mpr ha,h⟩)
    un bad gap at hh
    rw[mem_union,mem_Ico,mem_Ico] at hh
    rw[N.mul_succ 3,(byO:3*a+3+1=3*a+4)]
    rcases ih byO with h|⟨h,j,hj,hj'⟩
    · bc hd:(a+1)*q≤u+D (3*a+3)
      · go Or.inl hd
      Hv h4:=loss4 (r:=r) (e:=e) (b:=3*a) byO
      ch D (3*a)+q≤D (3*a+4)+2 at h4
      Hv hq:(a+1)*q=a*q+q:=N.succ_mul ..
      Hv hn':4≤n:=by un n;om
      rf Or.inr ⟨byO,3*a,byO,?_⟩
      go gapSilent (r:=r) (e:=e) (k:=a) hw (by un m;om) h
       (by ch u+D (3*a+3)+n<(a+1)*q;om)
    · right
      rf ⟨?_,j,byO,hj'⟩
      cx hd
      Hv hj₂:silent m V (3*a+1):=gapSilent (r:=r) (e:=e) (k:=a) hw (by un m;om) h
       (by ch u+D (3*a+4)+n<(a+1)*q;om)
      go hz (join_gaps hj' hj₂ byO (by un m;om))
 Hv h:L*q≤u+D m:=by
  rcases step L lre with h|h
  · Hv:=wtLe (r+3*L) 1 e (by rw[aAs];go hw)
    un D loss m q at *
    rw[add_mul,←aAs r (3*L)]
    om
  go h.1
 un D loss m q at h
 Hv h₀:=wtLe r (3*L+1) e hw
 ch u<2^e at ht
 nl[h,ht,h₀,sac (h₀.trans_eq (aCo ..))]

/-- Uniform and subsequential square surplus bounds with coefficients
approaching 4 and 9/2 respectively. -/
theorem batch_surplus (L:N)(hL:0<L):
  (∃K,∀k≥K,8*(3*L+1)*k≤(6*L+7)*(2*O k-k)^2)∧
  ∀H,∃k≥H,6*(3*L+1)*k≤(4*L+5)*(2*O k-k)^2:=by
 let A:=3*L+1
 let B:=2*L+2
 let E:=4*(L*((3*L+1)^2+(3*L+1)+4))+2
 let C:=3*A*τ (2^E-2)+6*A^2
 Hv ha:0<A:=by un A;om
 Hv hb:6*A^2≤C:=by un C;om
 Hv hE:2≤E:=by un E;om
 Hv step (e r j:N) (he:E≤e) (hw:r+j+2≤2^e):
   A*τ (r+j)≤A*τ r+B*j*2^e+A^2*2^e:=by
  induction j using N.strong_induction_on with
  | ind j ih=>
    bc hj:j<A
    · Hv:=wtLe r j e hw
      nl[mulL A this,mulR (A*2^e) hj.le,n0L (B*j*2^e)]
    obtain ⟨i,hi⟩:∃i,j=i+A:=⟨j-A,sac (not_lt.mp hj) |>.symm⟩
    subst j
    Hv h:=three_wait_batches (r+i) e L (by ch r+i+A+2≤_;om) (by un E at he;om)
    ch τ (r+i+A)<τ (r+i)+B*2^e at h
    rw[←aAs r i A]
    nl[ih i byO byO,mulL A h.le]
 Hv endpt (e:N) (he:E≤e):3*A*τ (2^e-2)≤2*B*(2^e)^2+C*2^e:=by
  induction e,he using N.le_induction with
  |base=>
    Hv h:3*A*τ (2^E-2)≤C:=by un C;om
    go h.trans ((N.le_mul_of_pos_right C (pos2 E)).trans (N.le_add_left ..))
  |succ e he ih=>
    Hv hq:4≤2^e:=p2L (hE.trans he)
    Hv h:=step (e+1) (2^e-2) (2^e) byO (by rw[ps'];om)
    rw[ps',(byO:2^e-2+2^e=2*2^e-2)] at h
    rw[ps']
    nl[h,ih,mulR (2^e) hb]
 let R:=2^E+72*B+16*C+4
 ct
 · rf ⟨8*τ R+11,fun k hk=>?_⟩
   ob ⟨i,hi,ho⟩:=lastSh (byO:3≤k)
   ob ⟨r,hr,hf⟩:=nextH i
   rw[hf] at hi ho
   Hv hR:R≤r:=le_of_not_gt fun hn=>by Hv:=hit_lt hn;om
   Hv h₄:4≤r:=(N.le_add_left 4 _).trans hR
   un R at hR
   ob ⟨e,he,hl,hu⟩:=dyad (E:=E) (byO:2^E≤r+2)
   Hv hq:4≤2^e:=p2L (hE.trans he)
   let j:=r+2-2^e
   Hv hj:2^e+j=r+2:=asl hl
   Hv h:=step (e+1) (2^e-2) j byO (by un j;om)
   rw[ps',(byO:2^e-2+j=r)] at h
   Hv hs:8*(2^e)^2+24*j*2^e≤9*(r+2)^2:=by
    rw[←hj];zify;nl[sq_nonneg ((2:ℤ)^e-3*j)]
   Hv hc:12*A*τ r≤(9*B+3)*r^2:=by
    nl[h,endpt e he,mulL B hs,mulR (2^e) hb,
     mulL C hl,hR,mulR r hR,n0L (2^E*r),n0L (2^E),n0L r]
   Hv hu':=mulL A ((byO:k≤8*τ r))
   Hv hx:=mulL (3*B+1) (powL ((byO:4*r≤2*O k-k)) 2)
   ds[A,B] at hu' hc hx
   nl[hu',hc,hx]
 iN H
 let e:=E+R+H
 let r:=2^e-2
 Hv hh:e<2^e:=lt2
 Hv hr:R+H≤r:=by un r;un e at *;om
 Hv he:E≤e:=(lar E R).trans (lar _ H)
 Hv h:=endpt e he
 rw[show 2^e=r+2 from (sac (byO:2≤2^e)).symm,asc] at h
 Hv h₁:=fTime (τ r)
 Hv h₂:=odd_identity (τ r)
 rw[(hitEx r).2] at h₁
 Hv hi:r≤τ r:=hit_lt.id_le r
 Hv h₄:4≤r:=(N.le_add_left 4 _).trans ((lar R H).trans hr)
 Hv hH:H≤r:=(N.le_add_left ..).trans hr
 un R at hr
 rf ⟨T7 (τ r),byO,?_⟩
 Hv hc:3*A*τ r≤(2*B+1)*r^2:=by
  nl[h,hr,mulR r hr,n0L (2^E*r),n0L (2^E),
   n0L (H*r),n0L H,n0L r,n0L B,n0L C,n0L (B*r),n0L (C*r)]
 Hv hu:=mulL A ((byO:T7 (τ r)≤8*τ r))
 Hv hx:=mulL (2*B+1) (powL ((byO:4*r≤2*O (T7 (τ r))-T7 (τ r))) 2)
 ds[A,B] at hu hc hx
 nl[hu,hc,hx]

/-- Number of the first n complete waits longer than k. -/
noncomputable def slowWaits (n k:N):=∑i∈rg n,if k<markGap (H7 i) then 1 else 0

private noncomputable def excessW (n k:N):=∑i∈rg n,(markGap (H7 i)-k)

/-- Telescoping at k=2,4,8,... uses k/((k+1)(k+2))=2/(k+2)-2/(2k+2). -/
theorem wait_tail_bound (n:N)(hn:0<n)
 (h:∀k:N,(∃j:N,k=2^(j+1))→(k+1)*(k+2)*slowWaits n k≤7*n):
  2*τ n<11*n:=by
 Hv aux (m k:N) (hm:τ n≤k+m) (hk:∃j:N,k=2^(j+1)):
   (k+2)*excessW n k<14*n:=by
  induction m generalizing k with
  |zero=>
    Hv hz:excessW n k=0:=by
     ap sum_eq_zero
     iN i hi
     Hv hh:=hit_lt.monotone (mr.mp hi : i+1≤n)
     rw[hitTime] at hh
     om
    rw[hz];om
  |succ m ih=>
    Hv hb:=h k hk
    ob ⟨j,hj⟩:=hk
    Hv hp:0<k:=hj ▸ pos2 _
    Hv ha:=ih (2*k) byO ⟨j+1,by rw[ps' 2 (j+1),hj]⟩
    Hv hc:excessW n k≤k*slowWaits n k+excessW n (2*k):=by
     un excessW slowWaits
     rw[Finset.mul_sum,←sad]
     ap sls
     iN i _
     split<;>om
    ap N.lt_of_mul_lt_mul_left (a:=k+1)
    nl[mulL k hb,mulL ((k+1)*(k+2)) hc,
     N.mul_lt_mul_of_pos_left ha (byO:0<k+2)]
 Hv ha:=aux (τ n) 2 byO ⟨0,rfl⟩
 Hv hb (r:N):τ r≤2*r+excessW r 2:=by
  induction r with
  |zero=>simp[hitTime,excessW]
  |succ r ih=>
    un excessW at *
    rw[hitTime,sum_range_succ];om
 Hv:=hb n
 om

theorem density_of_wait_tails
 (h:∃R:N,∀n≥R,∀j:N,let k:=2^(j+1); (k+1)*(k+2)*slowWaits n k≤7*n):
 S0102:=by
 ob ⟨R,hr⟩:=h
 ap density_iff_hit_deadlines.mpr
 rf ⟨R+1,fun n hn=>?_⟩
 Hv:=wait_tail_bound n byO (by rintro k ⟨j,rfl⟩;go hr n byO j)
 split<;>om

theorem density_of_mean_wait (h:∃R:N,∀r≥R,τ r≤5*r):S0102:=by
 ob ⟨R,hr⟩:=h
 ap density_iff_hit_deadlines.mpr
 rf ⟨R+1,fun r h=>?_⟩
 Hv:=hr r byO
 split<;>om

-- Stop on the first crossing. The two state weights 3,5 solve
-- 27*(3+5)/2=36*3 and 40*(3+3*5)/4=36*5.
private def alarm:N→N→N→N→N
 | 0,_,_,_=>0
 | n+1,a,b,v=>if b≤a*(if v%4=0 then 3 else 5) then 1 else
    alarm n (a*(if v%4=0 then 27 else 40)) (b*36) (δ v)

pL alMod (n a b u v:N)(h:u%2^(2*n)=v%2^(2*n)):
 alarm n a b u=alarm n a b v:=by
 Hv hh:∀j<n,(δ^[j] u)%4=(δ^[j] v)%4:=by
  cases n with
  |zero=>iN j hj;om
  |succ n=>
    Hv:=feeEq n u
    go fun j hj=>(digit_prefix_iff n u v).mpr
      (ModEq.of_dvd (powD 2 (byO:μ n u+2≤2*(n+1))) h) j byO
 clear h
 induction n generalizing a b u v with
 |zero=>rfl
 |succ n ih=>
   Hv hz:=hh 0 byO
   ch u%4=v%4 at hz
   rw[alarm,alarm,hz,ih _ _ (δ u) (δ v) (fun j hj=>?_)]
   simpa only [←itS] using hh (j+1) (by simpa using hj)

pL alMass (n a b d:N)(hd:d<4):
 b*fiber n d (alarm n a b)≤a*(if d=0 then 3 else 5)*2^(2*n):=by
 induction n generalizing a b d with
 |zero=>simp[fiber,cube,alarm]
 |succ n ih=>
   Hv hs (x:N):alarm (n+1) a b (4*x+d)=
     if b≤a*(if d=0 then 3 else 5) then 1 else
      alarm n (a*(if d=0 then 27 else 40)) (b*36) (δ (4*x+d)):=by
    rw[alarm,(byO:(4*x+d)%4=d)]
   bc h:b≤a*(if d=0 then 3 else 5)
   · un fiber cube
     simp_rw[hs,ifL h]
     simpa using mulR (2^(2*(n+1))) h
   Hv he:fiber (n+1) d (alarm (n+1) a b)=
    fiber (n+1) d (fun v=>alarm n (a*(if d=0 then 27 else 40)) (b*36) (δ v)):=by
     un fiber cube
     simp_rw[hs,ifR h]
   rw[he,show 2*(n+1)=2*n+2 by om,pa]
   bc hz:d=0
   · subst d
     rw[ifL rfl,ifL rfl,sumSh n _ (alMod n _ _)]
     Hv h₀:=ih (a*27) (b*36) 0 byD
     Hv h₂:=ih (a*27) (b*36) 2 byD
     norm_num at h₀ h₂
     linarith only [h₀,h₂]
   · rw[ifR hz,ifR hz,sumLg n d byO hd _ (alMod n _ _)]
     Hv hh:=ih (a*40) (b*36)
     Hv h₀:=hh 0 byD
     Hv h₁:=hh 1 byD
     Hv h₂:=hh 2 byD
     Hv h₃:=hh 3 byD
     norm_num at h₀ h₁ h₂ h₃
     linarith only [h₀,h₁,h₂,h₃]

pL trip (t n a b v:N)(ht:t<n)
 (h:b*36^t*40^(σ t v)≤3*a*40^t*27^(σ t v)):alarm n a b v=1:=by
 induction t generalizing n a b v with
 |zero=>
   cases n with
   |zero=>om
   |succ n=>
     simp[sh7] at h
     rw[alarm,ifL (by split<;>om)]
 |succ t ih=>
   cases n with
   |zero=>om
   |succ n=>
     rw[alarm]
     rw[sh7,ps,ps,pa,pa] at h
     split_ifs with hz hb<;>try rfl
     all_goals
      ap ih n _ _ _ byO
      simp[hz] at h
      linarith only [h]


pL crossPow {r R f:N}(hr:R≤r)(hf:f≤r):
 3*2500^R*36^(5*r)*40^f≤3*2187^R*40^(5*r)*27^f:=by
 Hv hh:=powL (byD:2500*36^5*40≤2187*40^5*27) r
 rw[mul_pow,mul_pow,mul_pow,mul_pow,←pm,←pm] at hh
 Hv shift {i a b:N} (hi:i≤r) (hab:a≤b):b^i*a^r≤a^i*b^r:=by
  rw[←sac hi,pa,pa]
  linarith only [mulL (a^i*b^i) (powL hab (r-i))]
 rf canM ?_ (show 0<2500^r*2187^r*40^r*27^r by positivity)
 linarith only [N.mul_le_mul hh (N.mul_le_mul
  (shift hr (byD:2187≤2500)) (shift hf (byD:27≤40)))]

/-- A single bound for a crossing at any rank R through L, after any
 fixed history ending at a short block. -/
theorem wait_crossings (m R L:N)(hm:(δ^[m] 4)%4=0):
 let n:=5*L+1
 2500^R*((rg (2^(2*n))).filter fun x=>∃r∈Icc R L,
   σ (5*r) (δ^[m] (cont7 m 4 x))≤r).card≤2187^R*2^(2*n):=by
 let n:=5*L+1
 let a:=2187^R
 let b:=3*2500^R
 Hv hc:=alMass n a b 0 byD
 rw[ifL rfl,←hm,←contS m n 4 _ (alMod n a b)] at hc
 ds
 rf canM ?_ (byD:0<3)
 rw[←mAs]
 rf le_trans (mulL b ?_) (by simpa only [mCo a 3,mAs] using hc)
 un cube
 rw[card_eq_sum_ones,sum_filter]
 ap sls
 iN x hx
 split
 · rename_i h
   ob ⟨r,hr,hf⟩:=h
   ob ⟨h₁,h₂⟩:=mIc.mp hr
   go le_of_eq (trip (5*r) n a b _ (by un n;om) (crossPow h₁ hf)).symm
 · go n0L _

/-- The same arbitrarily late rank must violate the tail test and
 cross the five-block line. -/
theorem wait_obstruction (h:¬S0102)(R:N):∃r≥R,
 11*r≤2*τ r∧F (5*r)≤r∧∃j:N,let k:=2^(j+1);7*r<(k+1)*(k+2)*slowWaits r k:=by
 rw[density_iff_hit_deadlines] at h
 push Not at h
 ob ⟨r,hr,hf⟩:=h (R+1)
 Hv ha:11*r≤2*τ r:=by split at hf<;>om
 rf ⟨r,byO,ha,(F_mono (byO:5*r≤τ r)).trans_eq (hitEx r).2,?_⟩
 cx hc
 ap (not_lt.mpr ha)
 ap wait_tail_bound r byO
 rintro k ⟨j,rfl⟩
 go le_of_not_gt (hc j)

/-- Reserve the first six steps of competing odd starts. -/
def reserveWait (v:N):N:=
 if v%4=1 then if Λ^[2] (2*v+1)%4=3 then 2 else
  if Λ^[3] (2*v+1)%4=3 then 3 else
  if Λ^[4] (2*v+1)%4=3 then 4 else
  if Λ^[5] (2*v+1)%4=3 then 5 else 6
 else 0

noncomputable def shareWait (v:N):N:=
 if h:v%4=3 then markGap ⟨v,h⟩ else reserveWait v

pL share_spec {v j:N}(h:0<j)(g:j≤shareWait v):
  (2*v+1)%4=3∧∀l,0<l→l<j→(Λ^[l] (2*v+1))%4≠3:=by
 un shareWait reserveWait at g
 split at g
 · rename_i hv
   go ⟨byO,fun l hl hu=>preM (u:=⟨v,hv⟩) hl byO⟩
 split at g
 · rf ⟨byO,fun l hl hu=>?_⟩
   bc he:l=1
   · rw[he,iterate_one,linPair]
     rcases (byO:(2*v+1)%16=3∨(2*v+1)%16=11) with hw|hw<;>rw[hw]<;>decide
   split_ifs at g<;>first | om | rcases (byO:l=2∨l=3∨l=4∨l=5) with rfl|rfl|rfl|rfl<;>om
 · om

/-- No two first-return paths overlap in the lifted orbit. -/
theorem phase_sharing {S:Finset N}(hs:∀v∈S,Λ v∈S):
  ∑v∈S,shareWait v≤2*S.card:=by
 let w:=fun a:Σ _:N,N=>Λ^[a.2+1] (2*a.1+1)
 suffices #(S.sigma fun u=>rg (shareWait u))≤#(rg 2 ×ˢ S) by
  simpa only [card_sigma,card_product,cr] using this
 ap card_le_card_of_injOn (fun a=>(w a%2,w a/2))
 · rintro ⟨u,j⟩ h
   Hv hv:∀t,Λ^[t] u∈S:=by
    iN t
    induction t with
    |zero=>go (mem_sigma.mp h).1
    |succ t ih=>rw[itS'];go hs _ ih
   rf mPr.mpr ⟨mr.mpr (modL _ byD),?_⟩
   ch Λ^[j+1] (2*u+1)/2∈S
   rw[←show 2^1=2 by rfl,←shrD,itShr,shrD,(byO:(2^1*u+1)/2^1=u)]
   go hv _
 · rintro ⟨u,j⟩ h ⟨v,k⟩ g e
   ob ⟨hu,hh⟩:=share_spec (v:=u) (j:=j+1) byO (mr.mp (mem_sigma.mp h).2)
   ob ⟨hv,hg⟩:=share_spec (v:=v) (j:=k+1) byO (mr.mp (mem_sigma.mp g).2)
   Hv he:w ⟨u,j⟩=w ⟨v,k⟩:=by
    ob ⟨a,b⟩:=Prod.mk.inj e
    om
   ob ⟨a,b⟩:=markUniq hu hv (s:=j+1) (t:=k+1) byO byO he hh hg
   go Sigma.ext (byO:u=v) (heq_of_eq (byO:j=k))

theorem reserve2048:(∑v∈rg 2048,reserveWait v)=2074:=byK

pL reserve_shift (v a:N):reserveWait (2048*v+a)=reserveWait a:=by
 Hv c {x y k:N} (h:x%2^(k+2)=y%2^(k+2)):Λ x%2^k=Λ y%2^k:=by
  rw[linD,linD,xorM,xorM,xorM,xorM]
  rw[←N.mod_mul_left_div_self x 2,←N.mod_mul_left_div_self y 2,
   ←N.mod_mul_left_div_self x 4,←N.mod_mul_left_div_self y 4]
  Hv e:x%2^k=y%2^k:=ModEq.of_dvd (powD 2 byO) h
  Hv f:x%(2^k*2)=y%(2^k*2):=ModEq.of_dvd (by rw[←ps];go powD 2 byO) h
  rw[pa] at h
  rw[e,f,show 4=2^2 by rfl,h]
 Hv h (j:N) (hj:j≤5):Λ^[j] (2*(2048*v+a)+1)%4=Λ^[j] (2*a+1)%4:=by
  rw[show 4=2^2 by rfl]
  interval_cases j<;>so[itS',iterate_zero_apply]<;>repeat' first | ap c | om
 rw[reserveWait,reserveWait,(byO:(2048*v+a)%4=a%4),h 2 byD,h 3 byD,h 4 byD,h 5 byD]

noncomputable def markedWait (v:N):N:=shareWait v-reserveWait v

/-- Each high word has 512 marked suffixes. Averaging over them and
 a closed phase set costs at most 2022/512 per wait. -/
theorem phase_fibers {S:Finset N}(hs:∀v∈S,Λ v∈S):
  ∑v∈S,∑a∈rg 2048,markedWait (2048*v+a)≤2022*S.card:=by
 let f:=fun p:N×N=>2048*p.1+p.2
 let T:=S ×ˢ rg 2048
 Hv hin:Set.InjOn f ↑T:=by
  rintro ⟨u,j⟩ h ⟨v,k⟩ g e
  Hv hj:j<2048:=mr.mp (mPr.mp h).2
  Hv hk:k<2048:=mr.mp (mPr.mp g).2
  ch 2048*u+j=2048*v+k at e
  go Prod.ext (byO:u=v) (byO:j=k)
 Hv hh:=phase_sharing (S:=T.image f) (by
  iN w hw
  ob ⟨⟨u,j⟩,h,rfl⟩:=mIm.mp hw
  Hv hj:j<2048:=mr.mp (mPr.mp h).2
  let z:=Λ (2048*u+j)
  rf mIm.mpr ⟨(z/2048,z%2048),mPr.mpr ⟨?_,mr.mpr (modL _ byD)⟩,?_⟩
  · Hv e:=linSh (2048*u+j) 11
    rw[shrD,shrD,(byO:(2048*u+j)/2^11=u)] at e
    ch z/2048=Λ u at e
    rw[e];go hs u (mPr.mp h).1
  · ch 2048*(z/2048)+z%2048=z;om)
 un T at hh
 rw[sum_image hin,card_image_of_injOn hin,card_product,cr,sum_product] at hh
 Hv he (v a:N):shareWait (2048*v+a)=markedWait (2048*v+a)+reserveWait a:=by
  un markedWait
  rw[←reserve_shift v a,N.sub_add_cancel]
  un shareWait
  split
  · rw[reserveWait,ifR byO];om
  · go lre
 un f at hh
 so[he,sad,reserve2048,sum_const,smul_eq_mul] at hh
 om

end Collatz.P.S0102Aux
