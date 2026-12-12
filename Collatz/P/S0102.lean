import Collatz.S.S0102
import Collatz.P.S0018
import Mathlib.Combinatorics.Pigeonhole

/-! Partial S0102 results for the CL7 orbit of 71.
Finite density through 3487520. Two-sided stalls at slope 5/16 have
exponentially small uniform mass. Failure forces simultaneous aligned
returns on over 1.81% of centres at arbitrarily large prefix lengths.
Such returns require rank growth or a long uninterrupted run. -/

namespace Collatz.P.S0102Aux

open Collatz Function Finset
open _root_ renaming Nat → N
open Collatz.S (S0102)
open Nat (pow_log_le_self log
 mod_lt lt_two_pow_self xor_lt_two_pow pow_le_pow_left
 mod_eq_of_lt mod_two_eq_zero_or_one shiftRight_add le_log_iff_pow_le mod_mod ModEq)
open Function renaming iterate_succ_apply' → iter_succ',
 iterate_succ_apply → iter_succ,
 iterate_add_apply → iter_add
open _root_.Nat renaming shiftRight_eq_div_pow → shr_div,
 xor_mod_two_pow → xor_mod,
 lt_pow_succ_log_self → lt_pow_log,
 dvd_iff_mod_eq_zero → dvd_mod,
 pow_dvd_pow → pow_dvd,
 mul_le_mul_left → mul_le_left,
 mul_le_mul_right → mul_le_right,
 two_pow_pos → pow2_pos,le_of_mul_le_mul_left → cancel_mul,
 mod_eq_zero_of_dvd → dvd_zero,eq_of_testBit_eq → bits_ext,
 exists_eq_succ_of_ne_zero → succ_of_ne,mod_mod_of_dvd → mod_dvd,
 div_div_eq_div_mul → divs,zero_le → nat0_le
open Collatz.D.CarryLessFamily Collatz.P.S0018Aux
open Collatz.P.S0018Aux renaming step3Steps → len3,xor_comm → xor_comm7,xor_self → xor_self7,
 xor_right_comm → xor_right_comm7,xor_zero → xor_zero7

-- Keep repeated proof terms short under the submission size limit.
local macro "byO":term => `((by omega))
local macro "byD":term => `((by decide))
local macro "byP":term => `((by positivity))
local macro "byK":term => `((by decide +kernel))
local macro "om":tactic => `(tactic|omega)

local notation "O" => oddCount CL7 71

local notation "P7" => clMul 7

private lemma pow2_le {m n:N} (h: m≤n): 2^m≤2^n:=
 Nat.pow_le_pow_right byD h

private lemma dyad {E n:N} (h: 2^E≤n):
   ∃ e≥E,2^e≤n ∧ n<2^(e+1):=by
 have hn:=((pow2_pos _).trans_le h).ne'
 exact ⟨_,(le_log_iff_pow_le byD hn).mpr h,pow_log_le_self _ hn,lt_pow_log byD n⟩

def pack (x:Bool × N):N:=(if x.1 then 1 else 0) ^^^ (2*x.2)

private lemma pack_eq (b:Bool) (a:N):
   pack (b,a)=(if b then 1 else 0)+2*a:=by
 cases b
 · simp [pack]
 · exact one_xor_two_mul a

private lemma pack_inj: Injective pack:=by
 rintro ⟨b,a⟩ ⟨c,d⟩ h
 rw [pack_eq,pack_eq] at h
 cases b <;> cases c <;> simp only [Bool.false_eq_true,↓reduceIte,zero_add] at h <;>
   first | exact Prod.ext rfl byO | om

def jump (q u:N):N:=u ^^^ (u >>> q) ^^^ (u >>> (q+q))

def linear (u:N):N:=jump 1 u

local notation "Λ" => linear

def wordStep (u:N):N:=
 if u%4=2 then (2*Λ u) ^^^ 2 else Λ u

private lemma lin_div (u:N):
   Λ u=u ^^^ (u/2) ^^^ (u/4):=by
 simp [linear,jump,shr_div]

private lemma xor_shr (a b s:N):
   (a ^^^ b) >>> s=(a >>> s) ^^^ (b >>> s):=by
 apply bits_ext
 intro j
 simp only [Nat.testBit_xor,Nat.testBit_shiftRight]

private lemma lin_xor (a b:N):
   Λ (a ^^^ b)=Λ a ^^^ Λ b:=by
 simp only [linear,jump,xor_shr]
 ac_rfl

private lemma lin8 (a:N):
   Λ (8*a)=2*P7 a:=by
 rw [linear,jump,clMul_seven,two_mul_xor,two_mul_xor]
 simp only [shr_div,Nat.reducePow,Nat.reduceAdd]
 rw [show 8*a/2=2*(2*a) by om,show 8*a/4=2*a by om]
 rw [show 8*a=2*(4*a) by ring]
 apply bits_ext
 intro j
 simp only [Nat.testBit_xor]
 cases (2*(4*a)).testBit j <;> cases (2*(2*a)).testBit j <;>
   cases (2*a).testBit j <;> decide

private lemma pack_add (b:Bool) (r a:N) (hr: r<4):
   pack (b,r+4*a)=pack (b,r) ^^^ (8*a):=by
 rw [←xor_eq_add_of_lt_four hr a]
 simp only [pack,two_mul_xor,xor_assoc]
 rw [show 2*(4*a)=8*a by ring]

private lemma lin_pack (b:Bool) (r a:N) (hr: r<4):
   Λ (pack (b,r+4*a))=Λ (pack (b,r)) ^^^ (2*P7 a):=by
 rw [pack_add b r a hr,lin_xor,lin8]

private lemma pack_clMul (b:Bool) (r a:N):
   pack (b,P7 a ^^^ r)=pack (b,r) ^^^ (2*P7 a):=by
 simp only [pack,two_mul_xor]
 rw [xor_comm7 (2*P7 a) (2*r),←xor_assoc]

private lemma twice_xor_low (b a r:N):
   (2*(b ^^^ (2*a))) ^^^ r=(2*b ^^^ r) ^^^ (4*a):=by
 rw [two_mul_xor,xor_right_comm7,show 2*(2*a)=4*a by ring]

private lemma pack_mod_four (b:Bool) (r a:N):
   pack (b,r+4*a)%4=pack (b,r)%4:=by
 rw [pack_eq,pack_eq]
 om

/-- Packed dynamics with one exceptional residue. -/
theorem pack_step (x:Bool × N): pack (step2 x)=wordStep (pack x):=by
 rcases x with ⟨b,a⟩
 obtain ⟨r,u,hr,rfl⟩: ∃ r u:N,r<4 ∧ a=r+4*u:=
   ⟨a%4,a/4,mod_lt _ byD,byO⟩
 have h2: (r+4*u)%2=r%2:=byO
 have h4: (r+4*u)%4=r:=byO
 have hd: (r+4*u)/4=u:=byO
 have hd': (r+4*u)/2=r/2+2*u:=byO
 have hu0: 4*u%2=0:=byO
 have hu4: 4*u%4=0:=byO
 have hud: 4*u/4=u:=byO
 unfold wordStep
 rw [pack_mod_four,lin_pack _ _ _ hr]
 interval_cases r <;> cases b <;>
   simp only [step2,h2,h4,hd,hd',hu0,hu4,hud,Nat.reduceMod,Nat.reduceDiv,Nat.reduceEqDiff,
     ↓reduceIte,zero_add]
 · conv_lhs => rw [←xor_zero (P7 u),pack_clMul]
   rfl
 · conv_lhs => rw [←xor_zero (P7 u),pack_clMul]
   rfl
 · rw [pack_clMul,clMul_two_mul_right]
   change 4 ^^^ (2*(2*P7 u)) =
     (2*(3 ^^^ (2*P7 u))) ^^^ 2
   rw [twice_xor_low,show 2*(2*P7 u)=4*P7 u by ring]
   rfl
 · rw [pack_clMul]
   rfl
 · rw [pack_clMul]
   rfl
 · rw [pack_clMul]
   rfl
 · rw [←one_xor_two_mul,clMul_xor_right,clMul_one_right,
     xor_right_comm7,xor_comm7 (7 ^^^ 2),pack_clMul,clMul_two_mul_right]
   change 10 ^^^ (2*(2*P7 u)) =
     (2*(4 ^^^ (2*P7 u))) ^^^ 2
   rw [twice_xor_low,show 2*(2*P7 u)=4*P7 u by ring]
   rfl
 · rw [pack_clMul]
   rfl

private lemma jump_double (q u:N):
   jump q (jump q u)=jump (q+q) u:=by
 apply bits_ext
 intro j
 simp only [jump,Nat.testBit_xor,Nat.testBit_shiftRight]
 simp only [add_left_comm,add_comm]
 have cancel (a b c d e:Bool):
     ((a ^^ b ^^ c) ^^ (b ^^ c ^^ d) ^^ (c ^^ d ^^ e))=(a ^^ c ^^ e):=by
   cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
 exact cancel (u.testBit j) (u.testBit (q+j)) (u.testBit (q+(q+j)))
   (u.testBit (q+(q+(q+j)))) (u.testBit (q+(q+(q+(q+j)))))

theorem linear_pow (e u:N): Λ^[2^e] u=jump (2^e) u:=by
 induction e generalizing u with
 | zero => rfl
 | succ e ih =>
   rw [show 2^(e+1)=2^e+2^e by rw [pow_succ]; om,
     iter_add,ih,ih,jump_double]

theorem linear_period {e u:N} (h: u<2^(2^e)): Λ^[2^e] u=u:=by
 rw [linear_pow,jump,shr_div,shr_div,
   Nat.div_eq_of_lt h,Nat.div_eq_of_lt (h.trans_le
     (pow2_le (Nat.le_add_right _ _))),xor_zero,xor_zero]

theorem linear_period_iff (e u:N):
   Λ^[2^e] u=u ↔ u<2^(2^e):=by
 constructor
 · intro h
   let q:=(2:N)^e
   rw [linear_pow,jump,shr_div,shr_div,
     xor_assoc] at h
   conv_rhs at h => rw [←xor_zero7 u]
   change u ^^^ (u/2^q ^^^ u/2^(q+q))=u ^^^ 0 at h
   have hdiv:=xor_eq_zero_iff.mp (xor_cancel_left h)
   by_contra! hu
   change 2^q≤u at hu
   have hpos: 0<u/2^q:=Nat.div_pos hu byP
   have hql: 1<(2:N)^q:=Nat.one_lt_two_pow (by dsimp [q]; positivity)
   have hlt: u/2^(q+q)<u/2^q:=by
     rw [pow_add,←divs]
     exact Nat.div_lt_self hpos hql
   om
 · exact linear_period

def wordAt (i:N):N:=pack (step2^[i] (false,1))

local notation "W" => wordAt

private lemma W_succ (i:N): W (i+1)=wordStep (W i):=by
 rw [wordAt,iter_succ',pack_step]
 rfl

private lemma W_inj: Injective W:=
 pack_inj.comp step2_iter_injective

/-! Insert a bit before the linear update. -/

theorem fast_as_linear {u:N} (h: u%4=2):
   wordStep u=Λ (2*(u+1)):=by
 let v:=u+1
 have hu: u=2*(u/2):=byO
 have huv: v=1 ^^^ u:=by
   calc
     v=1+2*(u/2):=by dsimp [v]; om
     _=1 ^^^ (2*(u/2)):=(one_xor_two_mul _).symm
     _=1 ^^^ u:=by rw [←hu]
 have hv₁: v=1 ^^^ (2*(v/2)):=by
   rw [one_xor_two_mul]
   dsimp [v]
   om
 have hv₂: v/2=1 ^^^ (2*(v/4)):=by
   rw [one_xor_two_mul]
   dsimp [v]
   om
 have hp: v ^^^ (v/2)=2*(v/2) ^^^ 2*(v/4):=by
   calc
     _=(1 ^^^ 2*(v/2)) ^^^ (1 ^^^ 2*(v/4)):=
       congrArg₂ Nat.xor hv₁ hv₂
     _=_:=by rw [xor_four,xor_self7,zero_xor]
 have hh: Λ (2*v)=2*Λ v:=by
   rw [lin_div,show 2*v/2=v by om,show 2*v/4=v/2 by om,
     xor_assoc,hp,lin_div v,two_mul_xor,two_mul_xor,
     xor_assoc]
 rw [wordStep,ite_eq_left h]
 change _=Λ (2*v)
 rw [hh,huv,lin_xor,two_mul_xor,xor_comm7 (2*Λ 1)]
 rfl

private lemma follow (i k u:N) (h₀: W i=u)
   (h: ∀ j<k,(Λ^[j] u)%4≠2):
   W (i+k)=Λ^[k] u:=by
 induction k with
 | zero => exact h₀
 | succ k ih =>
   have heq:=ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k)))
   rw [Nat.add_succ,W_succ,heq,wordStep,
     ite_eq_right (h k (Nat.lt_succ_self k)),iter_succ']

theorem wordAt_fast_return {i r:N} (hi: W i%4=2) (hr: 0<r)
   (h: ∀ j:N,0<j → j<r →
     (Λ^[j] (2*(W i+1)))%4≠2):
   W (i+r)=Λ^[r] (2*(W i+1)):=by
 obtain ⟨t,rfl⟩:=succ_of_ne hr.ne'
 let u:=2*(W i+1)
 have hs: W (i+1)=Λ u:=by rw [W_succ]; exact fast_as_linear hi
 have h': ∀ j<t,(Λ^[j] (Λ u))%4≠2:=by
   intro j hj
   rw [←iter_succ]
   exact h (j+1) byO byO
 rw [show i+(t+1)=(i+1)+t by om]
 exact (follow (i+1) t (Λ u) hs h').trans
   (iter_succ Λ t u).symm

private def trailWord:N → N
 | 0 => 0
 | n+1 => 6+8*trailWord n

private lemma eight_mul_xor (a b:N): 8*(a ^^^ b)=8*a ^^^ 8*b:=by
 rw [show 8*(a ^^^ b)=2*(4*(a ^^^ b)) by ring,four_mul_xor,two_mul_xor]
 congr 1 <;> ring

private lemma low_xor_eight (r a:N) (hr: r<4):
   (2*r) ^^^ (8*a)=2*r+8*a:=by
 rw [show 8*a=2*(4*a) by ring,←two_mul_xor,xor_eq_add_of_lt_four hr]
 ring

private lemma lin8_two (a:N) (ha: a%4=2):
   Λ (8*a)=4 ^^^ (8*Λ a):=by
 have h₁: 8*a/2=8*(a/2):=byO
 have h₂: 8*a/4=4+8*(a/4):=byO
 rw [lin_div,lin_div a,h₁,h₂,←low_xor_eight 2 (a/4) byD,
   eight_mul_xor,eight_mul_xor]
 rw [xor_comm7 4 (8*(a/4)),←xor_assoc,
   xor_comm7 4]

private lemma lin_trail (n:N):
   Λ (trailWord (n+1))=4*8^n:=by
 induction n with
 | zero => decide
 | succ n ih =>
   rw [trailWord,←low_xor_eight 3 (trailWord (n+1)) byD,lin_xor,
     show Λ 6=4 by decide,
     lin8_two _ (by rw [trailWord]; om),
     ←xor_assoc,xor_self7,zero_xor,ih,pow_succ]
   ring

private lemma lin4 (a:N): Λ (4*a)=P7 a:=by
 rw [lin_div,clMul_seven,show 4*a/2=2*a by om,show 4*a/4=a by om,
   xor_right_comm7 (4*a),xor_comm7 (4*a)]
 exact xor_right_comm7 _ _ _

private lemma P_shift (t a:N): P7 (2^t*a)=2^t*P7 a:=by
 induction t with
 | zero => simp
 | succ t ih => rw [pow_succ',mul_assoc,clMul_two_mul_right,ih,mul_assoc]

private lemma lin_fact (t r a:N):
   Λ^[t] (2^(2*t+r)*a)=2^r*(P7)^[t] a:=by
 induction t generalizing a with
 | zero => simp
 | succ t ih =>
   rw [iter_succ,iter_succ,
     show 2*(t+1)+r=(2*t+r)+2 by om,pow_add]
   rw [show 2^(2*t+r)*2^2*a=4*(2^(2*t+r)*a) by ring,
     lin4,P_shift,ih]

private lemma clMul_iter_odd (t:N): ((P7)^[t] 1)%2=1:=by
 induction t with
 | zero => decide
 | succ t ih =>
   let a:=(P7)^[t] 1
   rw [iter_succ',clMul_seven,mod_two_xor,mod_two_xor]
   change (if (if a%2=(2*a)%2 then 0 else 1)=(4*a)%2 then 0 else 1)=1
   have ha: a%2=1:=ih
   simp [ha,show (2*a)%2=0 by om,show (4*a)%2=0 by om]

/-- Other seeds allow arbitrarily long first returns. -/
theorem long_first_return_family (n:N):
   ∃ u:N,u%4=2 ∧
     (∀ j,0<j → j<3*n+3 → (Λ^[j] (2*(u+1)))%4≠2) ∧
     (Λ^[3*n+3] (2*(u+1)))%4=2:=by
 let u:=2+4*trailWord (2*n+1)
 have hu: u%4=2:=by dsimp [u]; om
 have ht: 2*(u+1)=trailWord (2*n+2):=by
   dsimp [u]
   conv_rhs => rw [show 2*n+2=(2*n+1)+1 by om,trailWord]
   ring
 have hw: Λ (2*(u+1))=2^(6*n+5):=by
   rw [ht,lin_trail,show (4:N)=2^2 by decide,show (8:N)=2^3 by decide,
     ←pow_mul,←pow_add]
   congr 1; om
 refine ⟨u,hu,?_,?_⟩
 · intro j hj hl
   obtain ⟨t,rfl⟩:=succ_of_ne hj.ne'
   have hl': 2*t+3≤6*n+5:=byO
   let r:=(6*n+5)-2*t
   have he: 6*n+5=2*t+r:=by dsimp [r]; om
   have hr: 2≤r:=by dsimp [r]; om
   rw [iter_succ,hw,he,←mul_one (2^(2*t+r)),lin_fact]
   rw [show r=(r-2)+2 by om,pow_add,
     show (2:N)^2=4 by decide,mul_comm (2^(r-2)) 4,mul_assoc]
   om
 · rw [show 3*n+3=(3*n+2)+1 by om,iter_succ,hw,
     show 6*n+5=2*(3*n+2)+1 by om,←mul_one (2^(2*(3*n+2)+1)),lin_fact]
   have hb:=clMul_iter_odd (3*n+2)
   change (2*((P7)^[3*n+2] 1))%4=2
   om

private lemma lin_seg (i k:N)
   (h: ∀ j<k,W (i+j)%4≠2):
   W (i+k)=Λ^[k] (W i):=by
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [Nat.add_succ,W_succ,wordStep,
     ite_eq_right (h k (Nat.lt_succ_self k)),iter_succ']
   exact congrArg Λ (ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k))))

theorem fast_within_period {i e:N} (h: W i<2^(2^e)):
   ∃ j<2^e,W (i+j)%4=2:=by
 by_contra! hslow
 have hp:=lin_seg i (2^e) hslow
 rw [linear_period h] at hp
 have hi:=W_inj hp
 have he: 0<(2:N)^e:=byP
 om

def fastCount:N → N
 | 0 => 0
 | i+1 => fastCount i+if W i%4=2 then 1 else 0

local notation "F" => fastCount

theorem fastCount_mono: Monotone fastCount:=by
 apply monotone_nat_of_le_succ
 intro i
 rw [fastCount]
 exact Nat.le_add_right _ _

open Collatz.P.S0102Aux renaming fastCount_mono → F_mono

private lemma lin_shr (u s:N):
   Λ u >>> s=Λ (u >>> s):=by
 apply bits_ext
 intro j
 simp only [linear,jump,Nat.testBit_shiftRight,Nat.testBit_xor,
   add_assoc,add_comm]

private lemma twice_shift_succ (a s:N):
   (2*a) >>> (s+1)=a >>> s:=by
 apply bits_ext
 intro j
 simp only [Nat.testBit_shiftRight]
 rw [show (s+1)+j=(s+j)+1 by om,testBit_two_mul_succ]

def topFour (i:N):N:=W i >>> (F i-2)

private lemma top_step {i:N} (hi: 3≤F i):
   topFour (i+1)=Λ (topFour i):=by
 unfold topFour
 rw [W_succ,wordStep,fastCount]
 split <;> rename_i h
 · have hs: F i+1-2=(F i-2)+1:=byO
   have hz: (2:N) >>> ((F i-2)+1)=0:=by
     rw [shr_div]
     exact Nat.div_eq_of_lt (lt_of_lt_of_le (by decide: (2:N)<2^2)
       (pow2_le byO))
   rw [hs,xor_shr,twice_shift_succ,hz,xor_zero,lin_shr]
 · rw [add_zero,lin_shr]

/-- The top four bits of 71 follow a four-cycle. -/
theorem topFour_class {i:N} (hi: 6 ≤ i):
   topFour i=12 ∨ topFour i=9 ∨ topFour i=15 ∨ topFour i=11:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hi
 induction j with
 | zero => decide +kernel
 | succ j ih =>
   have hc: 3≤F (6+j):=(by decide +kernel: 3≤F 6).trans
     (F_mono byO)
   rw [Nat.add_succ,top_step hc]
   rcases ih byO with h | h | h | h <;> (rw [h]; decide)

private lemma trail_input_top (n:N):
   (2+4*trailWord (n+1)) >>> (3*n+1)=13:=by
 induction n with
 | zero => decide
 | succ n ih =>
   let v:=2+4*trailWord (n+1)
   let k:=3*n
   have h₁: (2+4*trailWord (n+1+1))/8=v+1:=by
     rw [trailWord]
     dsimp [v]
     om
   have h₂: (v+1)/2=v/2:=by dsimp [v]; om
   rw [shr_div] at ih ⊢
   change v/2^(k+1)=13 at ih
   rw [show 3*(n+1)+1=3+(k+1) by dsimp [k]; om,pow_add,
     ←divs,show (2:N)^3=8 by decide,h₁,
     pow_succ',←divs,h₂,
     divs,←pow_succ']
   exact ih

private lemma top_shift_unique {u a b:N}
   (ha: 8≤u >>> a ∧ u >>> a<16)
   (hb: 8≤u >>> b ∧ u >>> b<16): a=b:=by
 wlog h: a≤b generalizing a b
 · exact (this hb ha byO).symm
 by_contra! hn
 rw [shr_div] at ha hb
 have hlo: 8*2^b≤u:=(Nat.le_div_iff_mul_le byP).mp hb.1
 have hhi: u<16*2^a:=(Nat.div_lt_iff_lt_mul byP).mp ha.2
 have hp: 2*2^a≤(2:N)^b:=by
   rw [mul_comm,←pow_succ]
   exact pow2_le byO
 om

/-- After six steps 71 avoids the trail family. -/
theorem excludes_trail_inputs {i:N} (hi: 6 ≤ i) (n:N):
   W i≠2+4*trailWord (n+1):=by
 intro h
 have ht:=trail_input_top n
 rw [←h] at ht
 have hc:=topFour_class hi
 have h₀: 8≤W i >>> (F i-2) ∧ W i >>> (F i-2)<16:=by
   change 8≤topFour i ∧ topFour i<16
   om
 have h₁: 8≤W i >>> (3*n+1) ∧ W i >>> (3*n+1)<16:=by
   rw [ht]
   decide
 have he:=top_shift_unique h₀ h₁
 have he': topFour i=13:=by rw [topFour,he,ht]
 om

private lemma lin_lt {u e:N} (h: u<2^e): Λ u<2^e:=by
 have hr (k:N): u >>> k<2^e:=by
   rw [shr_div]
   exact (Nat.div_le_self _ _).trans_lt h
 exact xor_lt_two_pow (xor_lt_two_pow h (hr 1)) (hr (1+1))

theorem word_width (i:N): W i<2^(F i+2):=by
 induction i with
 | zero => decide
 | succ i ih =>
   rw [W_succ,wordStep,fastCount]
   have hl:=lin_lt ih
   split <;> rename_i h
   · have hshift: 2*Λ (W i)<2^(F i+1+2):=by
       rw [show F i+1+2=F i+2+1 by om,pow_succ]
       om
     exact xor_lt_two_pow hshift
       (lt_of_lt_of_le (by decide: (2:N)<2^2)
         (pow2_le byO))
   · simpa [h] using hl

theorem next_fast (i:N): ∃ j<2*(F i+1),W (i+j)%4=2:=by
 let e:=log 2 (F i+1)+1
 have hlow: F i+1<2^e:=
   lt_pow_log byD _
 have hhigh: 2^e≤2*(F i+1):=by
   dsimp [e]
   rw [pow_succ]
   have h:=pow_log_le_self 2 (by om: F i+1≠0)
   om
 obtain ⟨j,hj,hfast⟩:=fast_within_period
   ((word_width i).trans_le (pow2_le (by om :
     F i+2≤2^e)))
 exact ⟨j,hj.trans_le hhigh,hfast⟩

/-! The phase counts below use the public Lean derivation at
https://github.com/collatzgraph/collatzgraph/issues/202#issuecomment-7511301536. -/

private lemma count_succ (f:N → N) (n:N) (k:N):
   oddCount f n (k+1)=n%2+oddCount f (f n) k:=by
 induction k with
 | zero => simp [oddCount]
 | succ k ih =>
   simp only [oddCount,iter_succ] at ih ⊢
   om

private def symCount:N → N × N → N
 | 0,_ => 0
 | k+1,p => p.1%2+symCount k (symStep p)

private lemma affine_count (k:N) (p:N × N) (u:N)
   (hv: symValid k p=true):
   oddCount CL7 (p.1 ^^^ clMul p.2 u) k=symCount k p:=by
 induction k generalizing p with
 | zero => rfl
 | succ k ih =>
   rcases p with ⟨a,b⟩
   simp only [symValid,Bool.and_eq_true,beq_iff_eq] at hv
   have hpar: (a ^^^ clMul b u)%2=a%2:=by
     rw [mod_two_xor,clMul_even_mod_two b u hv.1]
     rcases mod_two_eq_zero_or_one a with h | h <;> simp [h]
   rw [count_succ]
   rw [hpar,CL7_affine a b u hv.1,ih _ hv.2]
   rfl

private lemma class_count (c m r k b:N) (hr: r<4)
   (hv: symValid k (c ^^^ clMul m (expand4 r),256*m)=true):
   oddCount CL7 (c ^^^ clMul m (expand4 (r+4*b))) k =
     symCount k (c ^^^ clMul m (expand4 r),256*m):=by
 rw [←xor_eq_add_of_lt_four hr,expand4_xor,expand4_four_mul,clMul_xor_right,
     clMul_256_mul_right,←xor_assoc]
 exact affine_count k _ _ hv

def stateOffset: State → N
 | .s0 => 0
 | _ => 1

/-- Four odds per block plus a telescoping correction. -/
theorem block_count (x: State × N):
   oddCount CL7 (lift x) (len3 x)+stateOffset x.1 =
     4+stateOffset (step3 x).1:=by
 rcases x with ⟨s,a⟩
 rw [show a=a%4+4*(a/4) by om]
 generalize a/4=b
 generalize hr: a%4=r
 have hr': r<4:=byO
 have h2: (r+4*b)%2=r%2:=byO
 have h4: (r+4*b)%4=r:=byO
 interval_cases r <;> cases s <;>
   simp only [len3,step3,lift,h2,h4,stateOffset,
     Nat.reduceMod,Nat.reduceEqDiff,ite_true,ite_false] <;>
   rw [class_count _ _ _ _ b byD byK] <;> decide +kernel

def blockState (i:N): State × N:=step3^[i] (.s0,1)

open Collatz.P.S0102Aux renaming blockState → B7

def shortCount:N → N
 | 0 => 0
 | i+1 => shortCount i+if len3 (B7 i)=4 then 1 else 0

def blockTime:N → N
 | 0 => 3
 | i+1 => blockTime i+len3 (B7 i)

local notation "T7" => blockTime

private lemma step_length (x: State × N): len3 x=4 ∨ len3 x=8:=by
 rcases x with ⟨s,a⟩
 cases s with
 | s0 =>
   by_cases ha: a%2=1
   · exact Or.inl (by simp [len3,ha])
   · exact Or.inr (by simp [len3,ha])
 | s1 => exact Or.inr rfl
 | s2 => exact Or.inr rfl

theorem time_identity (i:N): T7 i+4*shortCount i=3+8*i:=by
 induction i with
 | zero => rfl
 | succ i ih =>
   simp only [blockTime,shortCount]
   rcases step_length (B7 i) with h | h <;> (simp [h]; om)

theorem reaches_block (i:N): CL7^[T7 i] 71=lift (B7 i):=by
 induction i with
 | zero =>
   change CL7^[3] 71=10 ^^^ clMul 175 (expand4 1)
   rw [clMul_expand4_1]
   decide
 | succ i ih =>
   rw [blockTime,add_comm,iter_add,ih,lift_step3]
   change lift (step3 (step3^[i] (.s0,1)))=lift (step3^[i+1] (.s0,1))
   rw [iter_succ']

private lemma count_add (n t k:N):
   oddCount CL7 n (t+k)=oddCount CL7 n t+oddCount CL7 (CL7^[t] n) k:=by
 induction k with
 | zero => simp [oddCount]
 | succ k ih =>
   rw [Nat.add_succ,oddCount,ih,oddCount,add_comm t k,iter_add]
   om

theorem odd_identity (i:N):
   O (T7 i)=2+4*i+stateOffset (B7 i).1:=by
 induction i with
 | zero => decide
 | succ i ih =>
   rw [blockTime,count_add,reaches_block,ih]
   have h:=block_count (B7 i)
   have hs: B7 (i+1)=step3 (B7 i):=iter_succ' ..
   rw [hs]
   om

private lemma fast_test_proj (x: State × N):
   pack (proj x)%4=2 ↔ len3 x=4:=by
 rcases x with ⟨s,a⟩
 cases s <;> simp only [proj,pack_eq,len3,Bool.false_eq_true,
   ↓reduceIte,zero_add] <;> (try split_ifs) <;> om

private lemma fast_test (i:N):
   W i%4=2 ↔ len3 (B7 i)=4:=by
 have h:=fast_test_proj (B7 i)
 rw [B7,proj_step3_iter] at h
 simpa only [wordAt,proj,B7] using h

theorem fastCount_eq_shortCount (i:N): F i=shortCount i:=by
 induction i with
 | zero => rfl
 | succ i ih => simp only [fastCount,shortCount,ih,fast_test]

private lemma fast_time (i:N): T7 i+4*F i=3+8*i:=by
 rw [fastCount_eq_shortCount,time_identity]

private lemma time_ge (i:N): i≤T7 i:=by
 induction i with
 | zero => simp [blockTime]
 | succ i ih =>
   rcases step_length (B7 i) with h | h <;> rw [blockTime,h] <;> om

private lemma locate_block {k:N} (hk: 3≤k):
   ∃ i,T7 i≤k ∧ k<T7 (i+1):=by
 have hex: ∃ j,k<T7 (j+1):=⟨k,by have:=time_ge (k+1); om⟩
 refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
 cases h: Nat.find hex with
 | zero => exact hk
 | succ n =>
   exact not_lt.mp (Nat.find_min hex (show n<Nat.find hex by om))

private lemma blockTime_mono: Monotone T7:=by
 apply monotone_nat_of_le_succ
 intro t
 rw [blockTime]
 exact Nat.le_add_right _ _

private lemma locate_after {n k:N} (hk: T7 n≤k):
   ∃ i≥n,T7 i≤k ∧ k<T7 (i+1):=by
 obtain ⟨i,hi,hj⟩:=locate_block ((blockTime_mono (nat0_le _)).trans hk)
 refine ⟨i,?_,hi,hj⟩
 by_contra! h
 exact (not_lt.mpr ((blockTime_mono (Nat.succ_le_of_lt h)).trans hk)) hj

private lemma F_lip (i j:N):
   F (i+j)≤F i+j:=by
 induction j with
 | zero => simp
 | succ j ih =>
   rw [Nat.add_succ,fastCount]
   split <;> om

theorem interpolate_fastCount {a i b:N} (hi: a ≤ i) (hj: i≤b)
   (h: 2*b+21≤9*F a+2*F b):
   2*i+21≤11*F i:=by
 have hleft:=F_mono hi
 have hright:=F_lip i (b-i)
 rw [show i+(b-i)=b by om] at hright
 om

/-- Toggle the last bit to encode a fast step as appending one. -/
def prefixWord (i:N):N:=W i ^^^ 1

open Collatz.P.S0102Aux renaming prefixWord → U7

private lemma U_test (i:N): W i%4=2 ↔ U7 i%4=3:=by
 unfold U7
 rw [show 4=2^2 by decide,xor_mod]
 generalize hr: W i%2^2=r
 have hlt: r<4:=hr ▸ mod_lt _ byD
 interval_cases r <;> decide

private lemma U_next (i:N):
   U7 (i+1)=if U7 i%4=3 then
     Λ (2*U7 i+1) else Λ (U7 i):=by
 by_cases h: W i%4=2
 · rw [ite_eq_left ((U_test i).mp h)]
   have he: W i=2*(W i/2):=byO
   have hx: U7 i=W i+1:=by
     unfold U7
     conv_lhs => rw [he,xor_comm7,one_xor_two_mul]
     om
   rw [hx,U7,W_succ,fast_as_linear h,
     show 2*(W i+1)+1=1 ^^^ (2*(W i+1)) by rw [one_xor_two_mul]; om,
     lin_xor,xor_comm7 (Λ 1)]
   rfl
 · rw [ite_eq_right (fun hp => h ((U_test i).mpr hp)),U7,
     W_succ,wordStep,ite_eq_right h,U7,lin_xor]
   rfl

private lemma U_step (i:N):
   U7 (i+1) >>> (F (i+1)-F i)=Λ (U7 i):=by
 rw [U_next,fastCount]
 simp only [U_test]
 split
 · rw [lin_shr]; simp [shr_div]; congr 1; om
 · simp

/-- Old bits evolve linearly. -/
theorem prefix_transport (i j:N):
   U7 (i+j) >>> (F (i+j)-F i)=Λ^[j] (U7 i):=by
 induction j with
 | zero => simp
 | succ j ih =>
   have h₁:=F_mono (show i ≤ i+j by om)
   have h₂:=F_mono (show i+j ≤ i+j+1 by om)
   rw [Nat.add_succ,show F (i+j+1)-F i =
     (F (i+j+1)-F (i+j))+(F (i+j)-F i) by om]
   rw [shiftRight_add,U_step,lin_shr,ih,
     iter_succ']

private lemma dyad_lt (e:N) (he: 2≤e) (i:N) (hi: i≤2^e):
   U7 i<2^(2^e):=by
 let n:=(2:N)^e
 have hn: 4≤n:=pow2_le he
 have hf:=F_lip 4 (n-4)
 rw [show 4+(n-4)=n by om,show F 4=1 by decide +kernel] at hf
 have hm: F i≤F n:=F_mono hi
 have hw: W i<2^n:=(word_width i).trans_le
   (pow2_le byO)
 exact xor_lt_two_pow hw (Nat.one_lt_two_pow byO)

/-- Nested prefixes from time four onward. -/
theorem dyadic_word_prefix (e:N) (he: 2≤e):
   U7 (2^(e+1)) >>> (F (2^(e+1))-F (2^e))=U7 (2^e):=by
 let n:=(2:N)^e
 rw [show (2:N)^(e+1)=n+n by dsimp [n]; rw [pow_succ]; om,prefix_transport]
 exact linear_period (dyad_lt e he n le_rfl)

private lemma iter_shr (i v d:N):
   (Λ^[i] v) >>> d=Λ^[i] (v >>> d):=by
 induction i with
 | zero => rfl
 | succ i ih => rw [iter_succ',lin_shr,ih,
     iter_succ']

/-- A dyadic endpoint encodes all earlier words. -/
theorem read_dyadic_word {e i:N} (he: 2≤e) (hi: i≤2^e):
   (Λ^[i] (U7 (2^e))) >>> (F (2^e)-F i)=U7 i:=by
 have hn: i+(2^e-i)=2^e:=byO
 have ht:=prefix_transport i (2^e-i)
 rw [hn] at ht
 rw [iter_shr,ht,←iter_add,hn]
 exact linear_period (dyad_lt e he i hi)

/-- A short block corresponds to a shifted binary 11. -/
theorem fast_test_dyadic_word {i e:N} (he: 2≤e) (hi: i≤2^e):
   len3 (B7 i)=4 ↔
     ((Λ^[i] (U7 (2^e))) >>> (F (2^e)-F i))%4=3:=by
 rw [read_dyadic_word he hi,←fast_test,U_test]

def rankWord (e m:N):N:=
 U7 (2^e) >>> (F (2^e)-m)

theorem rankWord_stable {e m:N} (he: 2≤e) (hm: m≤F (2^e)):
   rankWord (e+1) m=rankWord e m:=by
 have hf: F (2^e)≤F (2^(e+1)):=
   F_mono (pow2_le (Nat.le_succ e))
 unfold rankWord
 rw [show F (2^(e+1))-m =
   (F (2^(e+1))-F (2^e))+(F (2^e)-m) by om,
   shiftRight_add,dyadic_word_prefix e he]

/-- A schedule of marked pairs may skip earlier visits. -/
theorem rank_of_linear_schedule {e m:N} (he: 2≤e) (hm: m≤F (2^e))
   (t:N → N) (ht: StrictMono t)
   (marks: ∀ r<m,((Λ^[t r] (rankWord e m)) >>> (m-r))%4=3):
   m≤F (t m):=by
 by_cases hend: 2^e≤t m
 · exact hm.trans (F_mono hend)
 have reach (r:N) (hr: r≤m): r≤F (t r):=by
   induction r with
   | zero => om
   | succ r ih =>
     have hlt: r<m:=hr
     have hnow:=ih hlt.le
     have hstep: t r+1≤t (r+1):=ht (Nat.lt_succ_self r)
     have hafter:=F_mono hstep
     by_cases heq: F (t r)=r
     · have hmark:=marks r hlt
       have htime: t r≤2^e:=(ht.monotone hlt.le).trans byO
       rw [rankWord,←iter_shr,←shiftRight_add,
         show F (2^e)-m+(m-r)=F (2^e)-F (t r) by om,
         read_dyadic_word he htime] at hmark
       have hfast:=(U_test (t r)).mpr hmark
       rw [fastCount,ite_eq_left hfast] at hafter
       om
     · exact (show r+1≤F (t r) by om).trans
         (F_mono (ht.monotone (Nat.le_succ r)))
 exact reach m le_rfl

/-! Boundary polynomial (1+x)u+x. A short step trades x for P=1+x+x². -/

private def adjacent (u:N):N:=u ^^^ (2*u)

def boundaryWord (u:N):N:=adjacent u ^^^ 2

open Collatz.P.S0102Aux renaming boundaryWord → bw

private lemma adj_xor (a b:N):
   adjacent (a ^^^ b)=adjacent a ^^^ adjacent b:=by
 unfold adjacent
 rw [two_mul_xor,xor_four]

private lemma adj_two (u:N): adjacent (2*u)=2*adjacent u:=by
 simp only [adjacent,two_mul_xor]

private lemma boundary_xor (a b:N):
   bw (a ^^^ b)=bw a ^^^ adjacent b:=by
 rw [bw,adj_xor,xor_right_comm7]
 rfl

private lemma adj_P (u:N): adjacent (P7 u)=P7 (adjacent u):=by
 simp only [adjacent,clMul_xor_right,clMul_two_mul_right]

private lemma adj_four (u:N): adjacent (4*u)=4*adjacent u:=by
 rw [show 4*u=2*(2*u) by om,adj_two,adj_two]
 om

private lemma seven_four (u:N): P7 (4*u)=4*P7 u:=by
 rw [show 4*u=2*(2*u) by om,clMul_two_mul_right,clMul_two_mul_right]
 om

private lemma W_split (r a:N) (hr: r<4):
   wordStep (r+4*a)=wordStep r ^^^
     (if r=2 then 2*P7 a else P7 a):=by
 have hm: (r+4*a)%4=r:=byO
 unfold wordStep
 rw [hm,mod_eq_of_lt hr,←xor_eq_add_of_lt_four hr,lin_xor,lin4]
 by_cases h: r=2
 · simp only [h,↓reduceIte,two_mul_xor,xor_right_comm7 (2*Λ 2)]
 · simp [h]

/-- Replace x² by P on the high part, multiplying by x on a zero digit. -/
def digitStep (v:N):N:=
 if v%4=0 then 2*P7 (v/4) else P7 (v/4) ^^^ (v%4)

local notation "δ" => digitStep

private lemma step_split (b a:N):
   δ (b ^^^ (4*a))=δ b ^^^
     (if b%4=0 then 2*P7 a else P7 a):=by
 have hm: (b ^^^ (4*a))%4=b%4:=by
   rw [show 4=2^2 by decide,xor_mod,Nat.mul_mod_right,xor_zero]
 have hd: (b ^^^ (4*a))/4=b/4 ^^^ a:=by
   have hs:=xor_shr b (4*a) 2
   simpa [shr_div] using hs
 simp only [digitStep,hm,hd,clMul_xor_right]
 split
 · exact two_mul_xor _ _
 · exact xor_right_comm7 _ _ _

theorem boundary_step (u:N): bw (wordStep u)=δ (bw u):=by
 obtain ⟨r,a,hr,rfl⟩: ∃ r a:N,r<4 ∧ u=r+4*a:=
   ⟨u%4,u/4,mod_lt _ byD,byO⟩
 have hs: bw (r+4*a)=bw r ^^^ (4*adjacent a):=by
   rw [←xor_eq_add_of_lt_four hr,boundary_xor,adj_four]
 rw [W_split _ _ hr,boundary_xor,hs,step_split]
 have hb: bw r%4=0 ↔ r=2:=by interval_cases r <;> decide +kernel
 simp only [hb]
 have hl: bw (wordStep r)=δ (bw r):=by
   interval_cases r <;> decide +kernel
 rw [hl]
 split <;> simp only [adj_two,adj_P]

private lemma beta_test (u:N): 4 ∣ bw u ↔ u%4=2:=by
 obtain ⟨r,a,hr,rfl⟩: ∃ r a:N,r<4 ∧ u=r+4*a:=
   ⟨u%4,u/4,mod_lt _ byD,byO⟩
 have hm: (r+4*a)%4=r:=byO
 rw [hm,←xor_eq_add_of_lt_four hr,boundary_xor,adj_four,dvd_mod,
   show 4=2^2 by decide,xor_mod]
 simp only [show 2^2=4 by decide,Nat.mul_mod_right,xor_zero]
 interval_cases r <;> decide

private lemma P_parity (a:N): P7 a%2=a%2:=by
 rw [clMul_seven,mod_two_xor,mod_two_xor]
 rcases mod_two_eq_zero_or_one a with h | h <;>
   simp [h,show 2*a%2=0 by om,show 4*a%2=0 by om]

private lemma map_dvd (f:N → N) (double: ∀ a,f (2*a)=2*f a)
   (parity: ∀ a,f a%2=a%2) (r a:N): 2^r ∣ f a ↔ 2^r ∣ a:=by
 induction r generalizing a with
 | zero => simp
 | succ r ih =>
   by_cases h: 2 ∣ a
   · obtain ⟨b,rfl⟩:=h
     rw [pow_succ',double]
     simpa only [Nat.mul_dvd_mul_iff_left (by decide: 0<2)] using ih b
   · have hs: ¬ 2 ∣ f a:=by simpa [dvd_mod,parity] using h
     have hd: 2 ∣ 2^(r+1):=dvd_pow_self _ byO
     exact ⟨fun h' => (hs (hd.trans h')).elim,fun h' => (h (hd.trans h')).elim⟩

private lemma P_dvd (r a:N): 2^r ∣ P7 a ↔ 2^r ∣ a:=
 map_dvd (P7) (clMul_two_mul_right 7) P_parity r a

def boundaryAt (i:N):N:=bw (W i)

local notation "β" => boundaryAt

private lemma beta_step (i:N) (h: W i%4=2):
   2*β (i+1)=P7 (β i):=by
 obtain ⟨a,ha⟩:=(beta_test (W i)).mpr h
 unfold boundaryAt
 rw [W_succ,boundary_step,ha,digitStep]
 simp [seven_four,show 2*(2*P7 a)=4*P7 a by om]

private lemma all_short_iff (i r:N): F (i+r)=F i+r ↔
   ∀ j<r,W (i+j)%4=2:=by
 induction r with
 | zero => simp
 | succ r ih =>
   have hb:=F_lip i r
   rw [Nat.add_succ,fastCount]
   by_cases h: W (i+r)%4=2
   · simp only [h,↓reduceIte]
     constructor
     · intro hh j hj
       rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
       · exact ih.mp byO j hl
       · exact h
     · intro hh
       have:=ih.mpr (fun j hj => hh j byO)
       om
   · simp only [h,↓reduceIte,add_zero]
     exact ⟨fun hh => byO,fun hh => (h (hh r byO)).elim⟩

/-- Future shorts correspond to trailing zeros. -/
theorem short_run_iff (i r:N):
   F (i+(r+1))=F i+(r+1) ↔ 2^(r+2) ∣ β i:=by
 rw [all_short_iff]
 induction r generalizing i with
 | zero => simpa [boundaryAt,Nat.lt_one_iff] using (beta_test (W i)).symm
 | succ r ih =>
   have hsplit: (∀ j<r+1+1,W (i+j)%4=2) ↔
       W i%4=2 ∧ ∀ j<r+1,W (i+1+j)%4=2:=by
     constructor
     · intro h
       exact ⟨by simpa using h 0 byO,fun j hj => by
         simpa [add_assoc,add_comm 1 j] using h (j+1) byO⟩
     · rintro ⟨h₀,h⟩ (_ | j) hj
       · exact h₀
       · simpa [add_assoc,add_comm 1 j] using h j byO
   rw [hsplit,ih]
   have hsmall: 4 ∣ 2^(r+1+2):=pow_dvd 2 (by om: 2≤r+1+2)
   by_cases h: W i%4=2
   · simp only [h,true_and]
     have hs:=beta_step i h
     have hp:=P_dvd (r+1+2) (β i)
     rw [←hs,show r+1+2=(r+2)+1 by om,pow_succ'] at hp
     rw [Nat.mul_dvd_mul_iff_left (by decide: 0<2)] at hp
     simpa only [show r+1+2=(r+2)+1 by om,pow_succ'] using hp
   · have hn: ¬ 4 ∣ β i:=fun hh => h ((beta_test _).mp hh)
     exact ⟨fun hh => (h hh.1).elim,fun hh => (hn (hsmall.trans hh)).elim⟩

theorem boundary_orbit (i:N): β i=δ^[i] 4:=by
 induction i with
 | zero => decide +kernel
 | succ i ih =>
   rw [iter_succ',←ih]
   exact (congrArg bw (W_succ i)).trans (boundary_step _)

open Collatz.P.S0102Aux renaming boundary_orbit → orbit4

/-- The output modulo P recovers the input digit. -/
theorem digit_remainder (v:N): modP (δ v)=modP (v%4):=by
 unfold digitStep
 split <;> rename_i h
 · rw [modP_two_mul,modP_clMul_seven,h,modP_zero]
   rfl
 · exact modP_clMul7_xor _ _

private def dividesP (r v:N): Prop:=∃ a,v=(P7)^[r] a

private lemma Pn_two (r a:N):
   (P7)^[r] (2*a)=2*((P7)^[r] a):=by
 induction r with
 | zero => rfl
 | succ r ih => rw [iter_succ',ih,clMul_two_mul_right,
     iter_succ']

private lemma Pn_mod2 (r a:N): ((P7)^[r] a)%2=a%2:=by
 induction r with
 | zero => rfl
 | succ r ih => rw [iter_succ',P_parity,ih]

private lemma divP_two (r v:N):
   dividesP r (2*v) ↔ dividesP r v:=by
 constructor
 · rintro ⟨a,ha⟩
   have hp:=Pn_mod2 r a
   have he: a=2*(a/2):=byO
   rw [he,Pn_two] at ha
   exact ⟨a/2,byO⟩
 · rintro ⟨a,rfl⟩
   exact ⟨2*a,(Pn_two r a).symm⟩

private lemma divP_mul (r v:N):
   dividesP (r+1) (P7 v) ↔ dividesP r v:=by
 constructor
 · rintro ⟨a,ha⟩
   rw [iter_succ'] at ha
   exact ⟨a,clMul_injective_of_odd (by decide: 7%2=1) ha⟩
 · rintro ⟨a,ha⟩
   exact ⟨a,by rw [iter_succ',←ha]⟩

private lemma divP_next (r v:N):
   dividesP (r+1) (δ v) ↔ v%4=0 ∧ dividesP r v:=by
 by_cases h: v%4=0
 · have hv: v=4*(v/4):=byO
   simp only [digitStep,h,↓reduceIte,true_and]
   rw [divP_two]
   conv_rhs => rw [hv,show 4*(v/4)=2*(2*(v/4)) by om,
     divP_two,divP_two]
   exact divP_mul r _
 · suffices hno: ¬ dividesP (r+1) (δ v) by simp [h,hno]
   rintro ⟨a,ha⟩
   have hp:=digit_remainder v
   rw [ha,iter_succ',modP_clMul_seven] at hp
   generalize hh: v%4=d at h hp
   have hl: d<4:=hh ▸ mod_lt _ byD
   interval_cases d <;> first | contradiction | revert hp; decide +kernel

/-- Past shorts correspond to powers of P. -/
theorem past_short_run_iff (i r:N):
   F (i+r)=F i+r ↔ ∃ a,β (i+r)=(P7)^[r] a:=by
 change _ ↔ dividesP r (β (i+r))
 induction r with
 | zero => simp [dividesP]
 | succ r ih =>
   have hstep: β (i+r+1)=δ (β (i+r)):=by
     rw [orbit4,orbit4,iter_succ']
   rw [Nat.add_succ,hstep,divP_next,←ih,fastCount]
   have hfast: β (i+r)%4=0 ↔ W (i+r)%4=2:=by
     simpa [dvd_mod,boundaryAt] using beta_test (W (i+r))
   have hb:=F_lip i r
   by_cases h: W (i+r)%4=2 <;> simp [hfast,h] <;> om

private lemma low_eq (h a b:N):
   2^h ∣ (a ^^^ b) ↔ a%2^h=b%2^h:=by
 rw [dvd_mod,xor_mod,xor_eq_zero_iff]

private lemma diff_split {a b:N} (h: a%4=b%4):
   a ^^^ b=4*(a/4 ^^^ b/4):=by
 have hs (v:N): v%4 ^^^ (4*(v/4))=v:=by
   rw [xor_eq_add_of_lt_four (mod_lt _ byD)]
   om
 conv_lhs => rw [←hs a,←hs b,h,xor_four,xor_self7,zero_xor,←four_mul_xor]

private lemma digit_diff {a b:N} (h: a%4=b%4):
   δ a ^^^ δ b =
     (if a%4=0 then 2 else 1)*P7 (a/4 ^^^ b/4):=by
 simp only [digitStep,←h,clMul_xor_right]
 split
 · exact (two_mul_xor _ _).symm
 · rw [xor_four,xor_self7,xor_zero,one_mul]

private lemma shift_dvd (m s v:N):
   2^(s+m) ∣ 2^s*v ↔ 2^m ∣ v:=by
 rw [pow_add,Nat.mul_dvd_mul_iff_left byP]

private lemma agree_step {a b:N} (h: a%4=b%4) (k:N):
   2^(k+2) ∣ (δ a ^^^ δ b) ↔
     2^((if a%4=0 then 1 else 2)+k+2) ∣ (a ^^^ b):=by
 rw [digit_diff h,diff_split h]
 by_cases hz: a%4=0
 · simp only [hz,↓reduceIte]
   rw [show k+2=1+(k+1) by om,show 1+k+2=2+(k+1) by om]
   exact (shift_dvd (k+1) 1 _).trans
     ((P_dvd (k+1) _).trans (shift_dvd (k+1) 2 _).symm)
 · simp only [hz,↓reduceIte,one_mul]
   rw [show 2+k+2=2+(k+2) by om]
   exact (P_dvd (k+2) _).trans (shift_dvd (k+2) 2 _).symm

/-- Zero consumes one bit, other digits two. -/
def bitsUsed:N → N → N
 | 0,_ => 0
 | n+1,v => (if v%4=0 then 1 else 2)+bitsUsed n (δ v)

open Collatz.P.S0102Aux renaming bitsUsed → μ

/-- The first n+1 digits determine exactly one binary residue class. -/
theorem digit_prefix_iff (n a b:N):
   (∀ j≤n,(δ^[j] a)%4=(δ^[j] b)%4) ↔
     a%2^(μ n a+2)=b%2^(μ n a+2):=by
 rw [←low_eq]
 induction n generalizing a b with
 | zero => simpa [μ] using (low_eq 2 a b).symm
 | succ n ih =>
   have splitPrefix: (∀ j≤n+1,(δ^[j] a)%4=(δ^[j] b)%4) ↔
       a%4=b%4 ∧ ∀ j≤n,(δ^[j] (δ a))%4 =
         (δ^[j] (δ b))%4:=by
     constructor
     · intro hall
       refine ⟨hall 0 byO,?_⟩
       intro j hj
       simpa only [iter_succ] using hall (j+1) byO
     · rintro ⟨h₀,ht⟩ (_ | j) hj
       · exact h₀
       · simpa only [iter_succ] using ht j byO
   rw [splitPrefix,ih,μ]
   by_cases heq: a%4=b%4
   · rw [and_iff_right heq]
     exact agree_step heq _
   · have hd: 4 ∣ 2^((if a%4=0 then 1 else 2)+μ n (δ a)+2):=
       pow_dvd 2 (by om: 2≤(if a%4=0 then 1 else 2)+μ n (δ a)+2)
     exact ⟨fun hh => (heq hh.1).elim,fun hh =>
       (heq ((low_eq 2 a b).mp (hd.trans hh))).elim⟩

private lemma cost_at (n i:N):
   μ n (β i)+F (i+n)=2*n+F i:=by
 induction n generalizing i with
 | zero => simp [μ]
 | succ n ih =>
   have hs: δ (β i)=β (i+1):=
     ((congrArg bw (W_succ i)).trans (boundary_step _)).symm
   have hfast: β i%4=0 ↔ W i%4=2:=by
     simpa [dvd_mod,boundaryAt] using beta_test (W i)
   have h:=ih (i+1)
   rw [show i+1+n = i+(n+1) by om,fastCount] at h
   rw [μ,hs]
   by_cases hf: W i%4=2 <;> simp [hfast,hf] at h ⊢ <;> om

private lemma bit_budget_iff (n v p:N):
   (∀ j≤n,(δ^[j] v)%4=(δ^[j] (v ^^^ 2^p))%4) ↔ μ n v+2≤p:=by
 rw [digit_prefix_iff,←low_eq,←xor_assoc,xor_self7,zero_xor]
 exact ⟨fun h => (Nat.pow_le_pow_iff_right (by decide: 1<2)).mp
   (Nat.le_of_dvd byP h),pow_dvd 2⟩

private lemma bits4 (n:N): μ n 4+F n=2*n:=by
 have h:=cost_at n 0
 simpa only [show β 0=4 by decide,show F 0=0 by rfl,zero_add,add_zero] using h

/-- Exact time at which a flipped input bit becomes visible. -/
theorem bit_visibility (n p:N):
   (∀ j≤n,(δ^[j] 4)%4=(δ^[j] (4 ^^^ 2^p))%4) ↔
     2*n+2≤p+F n:=by
 rw [bit_budget_iff]
 have:=bits4 n
 om

private lemma one_tail (v s a:N) (hs: 1≤s):
   δ (v ^^^ (2^((if v%4=0 then 1 else 2)+s)*a)) =
     δ v ^^^ (2^s*P7 a):=by
 by_cases hz: v%4=0
 · obtain ⟨t,rfl⟩:=succ_of_ne (by om: s≠0)
   have hh: (2:N)^(1+(t+1))*a=4*(2^t*a):=by
     rw [show 1+(t+1)=2+t by om,pow_add]
     ring
   rw [ite_eq_left hz,hh,step_split,ite_eq_left hz,P_shift,pow_succ']
   congr 1
   ring
 · rw [ite_eq_right hz,pow_add,show (2:N)^2=4 by decide,mul_assoc,step_split,
     ite_eq_right hz,P_shift]

/-- A tail acquires one factor P per step until read. -/
theorem digit_tail_transport (n v s a:N) (hs: 1≤s):
   δ^[n] (v ^^^ (2^(μ n v+s)*a)) =
     δ^[n] v ^^^ (2^s*(P7)^[n] a):=by
 induction n generalizing v a with
 | zero => simp [μ]
 | succ n ih =>
   rw [iter_succ,μ,add_assoc,one_tail _ _ _ byO,
     ih,iter_succ,iter_succ]

open Collatz.P.S0102Aux renaming digit_tail_transport → move_tail

private lemma bits_onto (f:N → N)
   (hx: ∀ a b,f (a ^^^ b)=f a ^^^ f b) (hd: ∀ a,f (2*a)=2*f a)
   (hp: ∀ a,f a%2=a%2) (k y:N): ∃ a,f a%2^k=y%2^k:=by
 let perm (a:Fin (2^k)):Fin (2^k):=⟨f a.val%2^k,mod_lt _ byP⟩
 have hinj: Injective perm:=by
   intro a b h
   have he:=congrArg Fin.val h
   change f a.val%2^k=f b.val%2^k at he
   rw [←low_eq,←hx,map_dvd f hd hp,low_eq,
     mod_eq_of_lt a.isLt,mod_eq_of_lt b.isLt] at he
   exact Fin.ext he
 obtain ⟨a,ha⟩:=Finite.surjective_of_injective hinj ⟨y%2^k,mod_lt _ byP⟩
 exact ⟨a.val,congrArg Fin.val ha⟩

private lemma Pn_xor (n a b:N):
   (P7)^[n] (a ^^^ b)=(P7)^[n] a ^^^ (P7)^[n] b:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [iter_succ',ih,clMul_xor_right]

private lemma adj_mod2 (a:N): adjacent a%2=a%2:=by
 rw [adjacent,mod_two_xor]
 rcases mod_two_eq_zero_or_one a with h | h <;> simp [h,show 2*a%2=0 by om]

private lemma xor_low (k a b c:N) (h: b%2^k=c%2^k):
   (a ^^^ (2*b))%2^k=(a ^^^ (2*c))%2^k:=by
 rw [xor_mod,xor_mod,Nat.mul_mod,h,←Nat.mul_mod]

private lemma cost_lt (v:N): StrictMono (fun n => μ n v):=by
 apply strictMono_nat_of_lt_succ
 intro n
 induction n generalizing v with
 | zero => simp [μ]; split <;> decide
 | succ n ih =>
   simpa only [μ] using Nat.add_lt_add_left (ih (δ v))
     (if v%4=0 then 1 else 2)

private lemma step_inj: Injective δ:=by
 intro a b h
 have hd: a%4=b%4:=by
   have hb:=digit_remainder b
   rw [←h,digit_remainder] at hb
   generalize ha: a%4=r at hb ⊢
   generalize hc: b%4=s at hb ⊢
   have hr: r<4:=ha ▸ mod_lt _ byD
   have hs: s<4:=hc ▸ mod_lt _ byD
   interval_cases r <;> interval_cases s <;> first | rfl | revert hb; decide +kernel
 have hq: P7 (a/4)=P7 (b/4):=by
   by_cases hz: a%4=0
   · simp only [digitStep,←hd,hz,↓reduceIte] at h
     om
   · simp only [digitStep,←hd,hz,↓reduceIte] at h
     rw [xor_comm7 _ (a%4),xor_comm7 (P7 (b/4))] at h
     exact xor_cancel_left h
 have:=clMul_injective_of_odd (by decide: 7%2=1) hq
 om

private lemma past_diff (r a b:N):
   dividesP (r+1) (δ a ^^^ δ b) ↔
     a%4=b%4 ∧ dividesP r (a ^^^ b):=by
 by_cases heq: a%4=b%4
 · rw [and_iff_right heq,digit_diff heq,diff_split heq]
   rw [show 4*(a/4 ^^^ b/4)=2*(2*(a/4 ^^^ b/4)) by om,
     divP_two,divP_two]
   split <;> simp only [one_mul,divP_two,divP_mul]
 · rw [iff_false_intro heq,false_and,iff_false]
   rintro ⟨w,hw⟩
   rw [iter_succ'] at hw
   have hd: δ a=P7 ((P7)^[r] w) ^^^ δ b:=by
     rw [←hw,xor_assoc,xor_self7,xor_zero]
   have hh:=congrArg modP hd
   rw [modP_clMul7_xor,digit_remainder,digit_remainder] at hh
   generalize ha: a%4=d at heq hh
   generalize hb: b%4=f at heq hh
   have h₁: d<4:=ha ▸ mod_lt _ byD
   have h₂: f<4:=hb ▸ mod_lt _ byD
   interval_cases d <;> interval_cases f <;> first | exact heq rfl | revert hh; decide +kernel

/-- One residue modulo P^n recovers the preceding n digits. -/
theorem past_digits_iff (n a b:N):
   (∀ j<n,(δ^[j] a)%4=(δ^[j] b)%4) ↔
     ∃ c,δ^[n] a ^^^ δ^[n] b=(P7)^[n] c:=by
 change _ ↔ dividesP n _
 induction n with
 | zero => simp [dividesP]
 | succ n ih =>
   rw [iter_succ',iter_succ',past_diff,←ih]
   constructor
   · intro h
     exact ⟨h n byO,fun j hj => h j byO⟩
   · rintro ⟨hl,h⟩ j hj
     rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
     · exact h j h'
     · exact hl

private lemma Pn_shift (n s a:N):
   (P7)^[n] (2^s*a)=2^s*(P7)^[n] a:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [iter_succ',ih,P_shift]

theorem quarter_iff_endpoint (n:N):
   n+8≤4*F n ↔ ∃ s:N,2≤s ∧
     δ^[n] 4 ^^^ δ^[n] (4 ^^^ 2^(7*n/4))=2^s*(P7)^[n] 1:=by
 let p:=7*n/4
 let b:=4 ^^^ 2^p
 have hc:=bits4 n
 constructor
 · intro h
   let s:=p-μ n 4
   have hs: 2≤s:=by dsimp [s,p]; om
   have he: μ n 4+s=p:=by dsimp [s,p] at *; om
   have ht:=move_tail n 4 s 1 byO
   rw [he,mul_one] at ht
   exact ⟨s,hs,by rw [ht,←xor_assoc,xor_self7,zero_xor]⟩
 · rintro ⟨s,hs,hdelta⟩
   change δ^[n] 4 ^^^ δ^[n] b=_ at hdelta
   have hp:=(past_digits_iff n 4 b).mpr
     ⟨2^s*1,hdelta.trans (Pn_shift n s 1).symm⟩
   have hlast: (δ^[n] 4)%4=(δ^[n] b)%4:=by
     apply (low_eq 2 _ _).mp
     rw [hdelta]
     exact (pow_dvd 2 hs).trans (dvd_mul_right ..)
   have hagree: ∀ j≤n,(δ^[j] 4)%4=(δ^[j] b)%4:=by
     intro j hj
     rcases Nat.lt_or_eq_of_le hj with h | rfl
     · exact hp j h
     · exact hlast
   have:=(bit_visibility n p).mp hagree
   dsimp [p] at this
   om

private lemma xor_band {v a d:N} (hlo: 2^d≤v) (hhi: v<2^(d+1)) (ha: a<2^d):
   2^d≤v ^^^ a ∧ v ^^^ a<2^(d+1):=by
 have hq:=xor_shr v a d
 simp only [shr_div,Nat.div_eq_of_lt ha,xor_zero] at hq
 have hp: 0<(2:N)^d:=byP
 have hv: v/2^d<2:=(Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ'] using hhi)
 have hl: 1≤v/2^d:=Nat.div_pos hlo hp
 have hh: 1*2^d≤v ^^^ a:=(Nat.le_div_iff_mul_le hp).mp (by rwa [hq])
 refine ⟨by simpa using hh,?_⟩
 rw [pow_succ',←Nat.div_lt_iff_lt_mul hp,hq]
 exact hv

private lemma deg_step {v:N} (hv: 0<v):
   0<δ v ∧ log 2 (δ v) =
     log 2 v+(if v%4=0 then 1 else 0):=by
 let d:=log 2 v
 let q:=v/4
 have hlo: 2^d≤v:=pow_log_le_self 2 hv.ne'
 have hhi: v<2^(d+1):=lt_pow_log byD _
 have hq: 2*q<2^d:=by dsimp [q]; rw [pow_succ'] at hhi; om
 have hadj: adjacent q<2^d:=xor_lt_two_pow byO hq
 obtain ⟨hl,hh⟩:=xor_band hlo hhi hadj
 have hlin: P7 q ^^^ (v%4)=v ^^^ adjacent q:=by
   have hr: v=v%4 ^^^ (4*q):=by
     rw [xor_eq_add_of_lt_four (mod_lt _ byD)]
     dsimp [q]; om
   conv_rhs => lhs; rw [hr]
   rw [xor_comm7 (v%4 ^^^ 4*q) (adjacent q),
     xor_comm7 (v%4) (4*q),←xor_assoc,clMul_seven]
   rfl
 have hp: 0<v ^^^ adjacent q:=(by positivity: 0<(2:N)^d).trans_le hl
 have hlog: log 2 (v ^^^ adjacent q)=d:=Nat.log_eq_of_pow_le_of_lt_pow hl hh
 by_cases hz: v%4=0
 · rw [hz,xor_zero] at hlin
   simp only [digitStep,hz,↓reduceIte]
   change 0<2*P7 q ∧ log 2 (2*P7 q)=d+1
   rw [hlin,mul_comm,Nat.log_mul_base byD hp.ne',hlog]
   om
 · simp only [digitStep,hz,↓reduceIte,add_zero]
   change 0<P7 q ^^^ (v%4) ∧ log 2 (P7 q ^^^ (v%4))=d
   rw [hlin]
   exact ⟨hp,hlog⟩

private lemma deg_cost (n v:N) (hv: 0<v):
   0<δ^[n] v ∧ log 2 (δ^[n] v)+μ n v=log 2 v+2*n:=by
 induction n generalizing v with
 | zero => simpa only [iterate_zero_apply,μ,mul_zero,add_zero,and_true] using hv
 | succ n ih =>
   obtain ⟨hp,hh⟩:=deg_step hv
   obtain ⟨ht,hi⟩:=ih _ hp
   rw [iter_succ,μ]
   refine ⟨ht,?_⟩
   by_cases hz: v%4=0 <;> simp [hz] at hh ⊢ <;> om

theorem budget_iff_sparse_degree (n p:N) (hp: 3≤p):
   2*n+2≤p+F n ↔ 2^(2*n+2)≤δ^[n] (4 ^^^ 2^p):=by
 let b:=4 ^^^ 2^p
 have hclear: b ^^^ 2^p=4:=by
   dsimp only [b]; rw [xor_assoc,xor_self7,xor_zero]
 have hsmall: 4<2^p:=(by decide: 4<2^3).trans_le
   (pow2_le hp)
 have hb:=xor_band (v:=2^p) le_rfl
   (Nat.pow_lt_pow_right (by decide: 1<2) (Nat.lt_succ_self p)) hsmall
 rw [xor_comm7 (2^p) 4] at hb
 have hbpos: 0<b:=(by positivity: 0<(2:N)^p).trans_le hb.1
 have hh:=deg_cost n b hbpos
 rw [show log 2 b=p from Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2] at hh
 have hbgt:=bit_budget_iff n b p
 rw [hclear] at hbgt
 have hsym: (∀ j≤n,(δ^[j] b)%4=(δ^[j] 4)%4) ↔
     (∀ j≤n,(δ^[j] 4)%4=(δ^[j] b)%4):=
   ⟨fun h j hj => (h j hj).symm,fun h j hj => (h j hj).symm⟩
 rw [hsym] at hbgt
 have hv:=(bit_visibility n p).symm.trans hbgt
 change _ ↔ 2^(2*n+2)≤δ^[n] b
 rw [←le_log_iff_pow_le byD hh.1.ne']
 om

/-- Test a quarter via the degree from x²+x^floor(7n/4). -/
theorem quarter_iff_sparse_degree {n:N} (hn: 4≤n):
   n+8≤4*F n ↔
     2^(2*n+2)≤δ^[n] (4 ^^^ 2^(7*n/4)):=by
 rw [←budget_iff_sparse_degree n _ byO]
 om

private lemma Pn_dyad (e v:N):
   (P7)^[2^e] v=v ^^^ 2^(2^e)*v ^^^ 2^(2*2^e)*v:=by
 let q:=(2:N)^e
 have hf:=lin_fact q 0 v
 simp only [add_zero,pow_zero,one_mul] at hf
 rw [←hf,linear_pow,jump,shr_div,shr_div]
 change 2^(2*q)*v ^^^ (2^(2*q)*v/2^q) ^^^ (2^(2*q)*v/2^(q+q))=_
 rw [←two_mul q,Nat.mul_div_cancel_left _ byP]
 have hd: 2^(2*q)*v/2^q=2^q*v:=by
   rw [two_mul,pow_add,mul_assoc,Nat.mul_div_cancel_left _ byP]
 rw [hd,xor_comm7 (2^(2*q)*v) (2^q*v),xor_right_comm7,
   xor_comm7 (2^q*v) v]

private lemma scale_xor (s a b:N): 2^s*(a ^^^ b)=2^s*a ^^^ 2^s*b:=by
 induction s with
 | zero => simp
 | succ s ih => rw [pow_succ',mul_assoc,ih,two_mul_xor,←mul_assoc,←mul_assoc]

private lemma Pn_triad (e:N):
   let q:=(2:N)^e
   (P7)^[3*q] 1=1 ^^^ 2^q ^^^ 2^(3*q) ^^^ 2^(5*q) ^^^ 2^(6*q):=by
 let q:=(2:N)^e
 change (P7)^[3*q] 1=_
 have hd: 2^(e+1)=2*q:=pow_succ' ..
 conv_lhs =>
   rw [show 3*q=2^(e+1)+2^e by rw [hd]; dsimp [q]; om,
     iter_add,Pn_dyad e 1,Pn_dyad (e+1),hd]
 simp only [mul_one,scale_xor,←pow_add]
 change (1 ^^^ 2^q ^^^ 2^(2*q)) ^^^ (2^(2*q) ^^^ 2^(2*q+q) ^^^ 2^(2*q+2*q)) ^^^
   (2^(2*(2*q)) ^^^ 2^(2*(2*q)+q) ^^^ 2^(2*(2*q)+2*q))=_
 rw [show 2*q+q=3*q by om,show 2*q+2*q=4*q by om,
   show 2*(2*q)=4*q by om,show 4*q+q=5*q by om,
   show 4*q+2*q=6*q by om]
 have cancel (a b c d u f g:N):
     (a ^^^ b ^^^ c) ^^^ (c ^^^ d ^^^ u) ^^^ (u ^^^ f ^^^ g)=a ^^^ b ^^^ d ^^^ f ^^^ g:=by
   simp only [xor_assoc,←xor_assoc c c,xor_self7,zero_xor,
     ←xor_assoc u u]
 exact cancel ..

private lemma root_inj {v:N} (hv: modP v=(false,false)) (ho: v%2=1):
   Injective (fun i:N => δ^[i] v):=by
 have root (b:N): δ b≠v:=by
   intro hb
   have hh:=digit_remainder b
   rw [hb,hv] at hh
   have hz: b%4=0:=by
     generalize he: b%4=d at hh ⊢
     have hlt: d<4:=he ▸ mod_lt _ byD
     interval_cases d <;> first | rfl | revert hh; decide +kernel
   rw [digitStep,ite_eq_left hz] at hb
   om
 intro i j hij
 wlog hle: i≤j generalizing i j
 · exact (this hij.symm byO).symm
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hle
 change δ^[i] v=δ^[i+d] v at hij
 rw [iter_add] at hij
 have he:=(step_inj.iterate i) hij
 cases d with
 | zero => rfl
 | succ d =>
   rw [iter_succ'] at he
   exact (root _ he.symm).elim

private lemma adj_shift (s a:N): adjacent (2^s*a)=2^s*adjacent a:=by
 induction s with
 | zero => simp
 | succ s ih => rw [pow_succ',mul_assoc,adj_two,ih,mul_assoc]

/-- An injective shadow can wait arbitrarily long. -/
theorem divergent_shadow (N L:ℕ): ∃ u:ℕ,
   (∃ s a:ℕ,N≤s ∧ 0<a ∧ u=2 ^^^ (2*(2^s*P7 (P7 a)))) ∧
   Injective (fun t:ℕ => δ^[t] (bw u)) ∧
   (∀ j≤N,(δ^[j] (bw u))%4=(δ^[j] 4)%4) ∧
   (∀ j≤L,(δ^[N+1+j] (bw u))%4≠0):=by
 let n:=N+2
 let K:=μ n 7+1
 let v:=δ^[n] 7
 let c:=if v%2=0 then 2 else 1
 have hc: c=1 ∨ c=2:=by dsimp [c]; split <;> simp
 have hpar: v%2=c%2:=by dsimp [c]; split <;> om
 have hdiff: v ^^^ c=2*((v ^^^ c)/2):=by
   have:=(low_eq 1 v c).mpr hpar
   om
 let k:=μ L c+2
 let g:=fun a => (P7)^[n+1] (adjacent a)
 let y:=(v ^^^ c)/2
 obtain ⟨a,hres⟩:=bits_onto g
   (fun a b => by simp only [g,adj_xor,Pn_xor])
   (fun a => by simp only [g,adj_two,Pn_two])
   (fun a => by simp only [g,Pn_mod2,adj_mod2]) (k+1) (2^k+y%2^k)
 have hy:=mod_lt y (by positivity: 0<2^k)
 have hcap: 2^k+y%2^k<2^(k+1):=by rw [pow_succ 2 k]; om
 rw [mod_eq_of_lt hcap] at hres
 have ha: g a%2^k=y%2^k:=by
   have hh:=congrArg (fun z => z%2^k) hres
   simpa only [mod_dvd _ (pow_dvd 2 (Nat.le_succ k)),
     Nat.add_mod_left,mod_mod] using hh
 have ha_pos: 0<a:=by
   by_contra! hn
   have gh: g a=0:=by
     have h₀: a=0:=byO
     simpa only [g,h₀,show adjacent 0=0 by decide] using
       iterate_fixed (clMul_zero_right 7) (n+1)
   rw [gh,Nat.zero_mod] at hres
   have: 0<(2:ℕ)^k:=byP
   om
 let parent:=3 ^^^ (2^K*P7 a)
 let u:=wordStep parent
 let z:=bw parent
 have hz: z=7 ^^^ (2^K*P7 (adjacent a)):=by
   dsimp only [z,parent]
   rw [boundary_xor,adj_shift,adj_P]
   rfl
 have hroot: modP z=(false,false):=by
   have hmul: z=P7 (1 ^^^ (2^K*adjacent a)):=by
     rw [hz,clMul_xor_right,P_shift,show P7 1=7 by decide +kernel]
   rw [hmul,modP_clMul_seven]
 have hodd: z%2=1:=by
   rw [hz,mod_two_xor]
   have h2: 2^K*P7 (adjacent a)%2=0:=by
     dsimp only [K]; rw [pow_succ',mul_assoc]; om
   rw [h2]
   decide
 have hzu: bw u=δ z:=boundary_step parent
 have hinj:=root_inj hroot hodd
 refine ⟨u,?_,?_,?_,?_⟩
 · let s:=K-3
   have hbits: n≤μ n 7:=(cost_lt 7).id_le n
   have hbound: N≤s:=by dsimp [s,K,n] at *; om
   have hK: K=(s+1)+2:=by dsimp [s,K,n] at *; om
   have htail: 2^K*P7 a=4*(2^(s+1)*P7 a):=by rw [hK,pow_add]; ring
   have hparent: parent=3+4*(2^(s+1)*P7 a):=by
     dsimp only [parent]
     rw [htail,xor_eq_add_of_lt_four byD]
   refine ⟨s,a,hbound,ha_pos,?_⟩
   dsimp only [u]
   rw [hparent,W_split _ _ byD,ite_eq_right (by decide: 3≠2),
     show wordStep 3=2 by decide,P_shift,pow_succ',mul_assoc]
 · intro i j heq
   change δ^[i] (bw u)=δ^[j] (bw u) at heq
   rw [hzu,←iter_succ,←iter_succ] at heq
   exact Nat.succ.inj (hinj heq)
 · have hs:=cost_lt 7 (Nat.lt_succ_self (N+1))
   have hK: μ (N+1) 7+2≤K:=by
     change μ (N+1) 7<μ (N+2) 7 at hs
     dsimp [K,n]; om
   have hmod: 7%2^(μ (N+1) 7+2)=z%2^(μ (N+1) 7+2):=by
     rw [←low_eq,hz,←xor_assoc,xor_self7,zero_xor]
     exact (pow_dvd 2 hK).trans (dvd_mul_right ..)
   intro j hj
   have:=(digit_prefix_iff (N+1) 7 z).mpr hmod (j+1) byO
   rw [iter_succ,iter_succ,
     show δ 7=4 by decide +kernel,←hzu] at this
   exact this.symm
 · have hend: δ^[n] z=v ^^^ (2*g a):=by
     rw [hz,move_tail n 7 1 _ byD]
     rfl
   have hmod: (δ^[n] z)%2^k=c%2^k:=by
     rw [hend,xor_low k v (g a) ((v ^^^ c)/2) ha,←hdiff,
       ←xor_assoc,xor_self7,zero_xor]
   have hfix: δ c=c:=by rcases hc with h | h <;> rw [h] <;> decide +kernel
   have hnz: c%4≠0:=byO
   intro j hj
   have hh:=(digit_prefix_iff L c (δ^[n] z)).mpr hmod.symm j hj
   have hfixiter: δ^[j] c=c:=iterate_fixed hfix j
   rw [hfixiter] at hh
   rw [hzu,←iter_succ,show (N+1+j).succ=j+n by dsimp [n]; om,
     iter_add,←hh]
   exact hnz

private def elapsed (x: State × N):N → N
 | 0 => 0
 | i+1 => elapsed x i+len3 (step3^[i] x)

private lemma lift_time (x: State × N) (i:N):
   CL7^[elapsed x i] (lift x)=lift (step3^[i] x):=by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [elapsed,add_comm,iter_add,ih,lift_step3,
     iter_succ']

private lemma odds_elapsed (x: State × N) (i:N):
   oddCount CL7 (lift x) (elapsed x i)+stateOffset x.1 =
     4*i+stateOffset (step3^[i] x).1:=by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [elapsed,count_add,lift_time,iter_succ']
   have h:=block_count (step3^[i] x)
   om

private lemma time_bounds (x: State × N) (i:N):
   4*i≤elapsed x i ∧ elapsed x i≤8*i:=by
 induction i with
 | zero => exact ⟨le_rfl,le_rfl⟩
 | succ i ih =>
   have:=step_length (step3^[i] x)
   rw [elapsed]; om

private lemma long_tail (x: State × N) (n l:N)
   (h: ∀ j<l,len3 (step3^[n+j] x)=8):
   elapsed x (n+l)=elapsed x n+8*l:=by
 induction l with
 | zero => simp
 | succ l ih =>
   rw [Nat.add_succ,elapsed,ih (fun j hj => h j byO),h l byO]
   om

private lemma lift_end (x: State × N) (i:N):
   bw (pack (proj (step3^[i] x)))=δ^[i] (bw (pack (proj x))):=by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [iter_succ',proj_step3,pack_step,boundary_step,ih,
     iter_succ']

private lemma lift_ge (x: State × N)
   (h: Injective (fun i:N => δ^[i] (bw (pack (proj x))))):
   ∀ B:N,∃ t,B<CL7^[t] (lift x):=by
 intro B
 by_contra! hb
 have hm: ∀ i ∈ range (B+2),lift (step3^[i] x) ∈ range (B+1):=by
   intro i _
   rw [mem_range,←lift_time]
   exact Nat.lt_succ_of_le (hb _)
 obtain ⟨i,_,j,_,hne,he⟩:=exists_ne_map_eq_of_card_lt_of_maps_to
   (by simp: (range (B+1)).card<(range (B+2)).card) hm
 apply hne
 apply h
 change δ^[i] _=δ^[j] _
 rw [←lift_end,←lift_end,lift_injective he]

private lemma expand4_shift (s a:N): expand4 (2^s*a)=2^(4*s)*expand4 a:=by
 induction s with
 | zero => simp
 | succ s ih =>
   rw [pow_succ',mul_assoc,expand4_two_mul,ih,show 4*(s+1)=4+4*s by om,pow_add]
   ring

private lemma clMul_shift (c s a:N): clMul c (2^s*a)=2^s*clMul c a:=by
 induction s with
 | zero => simp
 | succ s ih => rw [pow_succ',mul_assoc,clMul_two_mul_right,ih,mul_assoc]

private lemma raw_prefix (n a b:N) (h: a%2^n=b%2^n):
   ∀ j<n,(CL7^[j] a)%2=(CL7^[j] b)%2:=by
 induction n generalizing a b with
 | zero => om
 | succ n ih =>
   have hpar: a%2=b%2:=ModEq.of_dvd (dvd_pow_self 2 byO) h
   have hd (v:N): (v/2)%2^n=(v%2^(n+1))/2:=by
     rw [pow_succ',Nat.mod_mul_right_div_self]
   have hm (c:N): (c*a)%2^(n+1)=(c*b)%2^(n+1):=by
     rw [Nat.mul_mod,h,←Nat.mul_mod]
   have hs: (CL7 a)%2^n=(CL7 b)%2^n:=by
     unfold CL7
     rw [hpar]
     split <;> simp only [hd,xor_mod,h,hm]
   intro j hj
   cases j with
   | zero => exact hpar
   | succ j => simpa only [iter_succ] using ih _ _ hs j byO

private lemma lift_byte (s: State) (a:N):
   (lift (s,a))%2^8=(lift (s,a%4))%2^8:=by
 have ha: a=a%4 ^^^ (4*(a/4)):=by
   rw [xor_eq_add_of_lt_four (mod_lt _ byD)]; om
 have hm (c m:N): (c ^^^ clMul m (expand4 a))%2^8 =
     (c ^^^ clMul m (expand4 (a%4)))%2^8:=by
   have hscale: clMul m (256*expand4 (a/4))=256*clMul m (expand4 (a/4)):=
     clMul_shift m 8 (expand4 (a/4))
   conv_lhs => rw [ha,expand4_xor,expand4_four_mul,clMul_xor_right,
     hscale,←xor_assoc,xor_mod]
   rw [show (2:N)^8=256 by decide,Nat.mul_mod_right,xor_zero]
 cases s <;> apply hm

private lemma lift_count (s: State) (a r:N) (hr: r≤8):
   oddCount CL7 (lift (s,a)) r=oddCount CL7 (lift (s,a%4)) r:=by
 induction r with
 | zero => rfl
 | succ r ih =>
   rw [oddCount,oddCount,ih byO,
     raw_prefix 8 _ _ (lift_byte s a) r byO]

/-- Worst prefix correction by state and low digit. -/
def phaseFee: State → Fin 4 → N
 | .s0,a => if a.val%2=0 then 6 else 4
 | .s1,a => match a.val with | 0 => 2 | 1 => 8 | 2 => 3 | _ => 0
 | .s2,a => match a.val with | 0 => 0 | 1 => 8 | 2 => 8 | _ => 5

private lemma phase_cert (s: State) (a:Fin 4):
   (∀ r:Fin 8,r.val<len3 (s,a.val) →
     11*r.val+20≤4*phaseFee s a+20*stateOffset s+20*oddCount CL7 (lift (s,a.val)) r.val+7) ∧
   (∃ r:Fin 8,r.val<len3 (s,a.val) ∧
     4*phaseFee s a+20*stateOffset s+20*oddCount CL7 (lift (s,a.val)) r.val+7<11*r.val+24):=by
 cases s <;> revert a <;> decide +kernel

def blockFee (i:N):N:=
 phaseFee (B7 i).1 ⟨(B7 i).2%4,mod_lt _ byD⟩

private lemma blockFee_le (i:N): blockFee i≤8:=by
 have hf (s: State) (a:Fin 4): phaseFee s a≤8:=by
   cases s <;> revert a <;> decide
 apply hf

private lemma block_iff (i:N):
   (∀ r<len3 (B7 i),
     11*(T7 i+r)≤20*O (T7 i+r)) ↔
   2*i+blockFee i≤11*F i+5:=by
 let s:=(B7 i).1
 let a:=(B7 i).2
 let d:Fin 4:=⟨a%4,mod_lt _ byD⟩
 have hs: B7 i=(s,a):=rfl
 have hl: len3 (B7 i)=len3 (s,d.val):=by
   rw [hs]; dsimp only [d]; cases s <;> simp [len3,mod_dvd]
 have hlen:=step_length (B7 i)
 obtain ⟨hc,⟨r,hr,hw⟩⟩:=phase_cert s d
 have ht:=fast_time i
 have hp (j:N) (hj: j≤8): O (T7 i+j) =
     2+4*i+stateOffset s+oddCount CL7 (lift (s,d.val)) j:=by
   rw [count_add,odd_identity,reaches_block,hs,lift_count s a j hj]
 change _ ↔ 2*i+phaseFee s d≤11*F i+5
 constructor
 · intro hh
   specialize hh r.val (hl ▸ hr)
   rw [hp r.val byO] at hh
   om
 · intro hh j hj
   have hj8: j<8:=byO
   have hb:=hc ⟨j,hj8⟩ (hl ▸ hj)
   dsimp only at hb
   rw [hp j hj8.le]
   om

theorem density_iff_phase_budget :
   S0102 ↔ ∃ I:N,∀ i≥I,2*i+blockFee i≤11*F i+5:=by
 constructor
 · rintro ⟨K,hK⟩
   refine ⟨K,fun i hi => (block_iff i).mp (fun r _ => hK _ ?_)⟩
   exact hi.trans ((time_ge i).trans (Nat.le_add_right ..))
 · rintro ⟨I,hI⟩
   refine ⟨T7 I,fun k hk => ?_⟩
   obtain ⟨i,hii,hi,hj⟩:=locate_after hk
   rw [blockTime] at hj
   have hh:=(block_iff i).mpr (hI i hii) (k-T7 i) byO
   rwa [show T7 i+(k-T7 i)=k by om] at hh

theorem density_iff_phase_degree :
   S0102 ↔ ∃ I:N,∀ i≥I,
     2^(2*i+2)≤δ^[i] (4 ^^^ 2^((20*i+27-blockFee i)/11)):=by
 have heq (i:N) (hi: 2 ≤ i):
     (2*i+blockFee i≤11*F i+5) ↔
     2^(2*i+2)≤δ^[i] (4 ^^^ 2^((20*i+27-blockFee i)/11)):=by
   have hh:=blockFee_le i
   rw [←budget_iff_sparse_degree i _ byO]
   om
 rw [density_iff_phase_budget]
 constructor <;> rintro ⟨I,hI⟩ <;> refine ⟨max I 2,fun i hi => ?_⟩
 · exact (heq i ((le_max_right ..).trans hi)).mp (hI _ ((le_max_left ..).trans hi))
 · exact (heq i ((le_max_right ..).trans hi)).mpr (hI _ ((le_max_left ..).trans hi))

/-- The worst phase costs three units of slack. -/
theorem density_of_fastCount_margin_three
   (h: ∃ I:N,∀ i≥I,2*i+3≤11*F i): S0102:=by
 obtain ⟨I,hI⟩:=h
 refine density_iff_phase_budget.mpr ⟨I,fun i hi => ?_⟩
 have:=blockFee_le i
 have:=hI i hi
 om

open Collatz.P.S0102Aux renaming density_of_fastCount_margin_three → by_margin

theorem density_of_eventual_fastCount
   (h: ∃ I:N,∀ i≥I,2*i+21≤11*F i): S0102:=by
 obtain ⟨I,hI⟩:=h
 exact by_margin ⟨I,fun i hi => by have:=hI i hi; om⟩

/-- One checkpoint per doubling. -/
theorem density_of_dyadic_fastCount
   (h: ∃ E:N,∀ e≥E,4*2^e+25≤13*F (2^e)): S0102:=by
 obtain ⟨E,hE⟩:=h
 refine density_of_eventual_fastCount ⟨2^E,fun i hi => ?_⟩
 obtain ⟨e,hge,hlo,hhi⟩:=dyad hi
 have ha:=hE e hge
 have hb:=hE (e+1) byO
 rw [pow_succ'] at hb hhi
 apply interpolate_fastCount hlo (Nat.le_of_lt hhi)
 om

/-- A second checkpoint lowers the threshold to 1/4. -/
theorem density_of_quarter_checkpoints
   (h: ∃ E:N,∀ e≥E, let n:=2^e
     2*n+8≤4*F (2*n) ∧ 3*n+8≤4*F (3*n)): S0102:=by
 obtain ⟨E,hE⟩:=h
 refine density_of_eventual_fastCount ⟨2^(E+1),fun i hi => ?_⟩
 obtain ⟨_|e,he,hlo,hhi⟩:=dyad hi
 · om
 let n:=(2:N)^e
 have hd': 2^(e+1)=2*n:=pow_succ' 2 e
 obtain ⟨ha,hb⟩:=hE e byO
 have hc:=(hE (e+1) byO).1
 change 2*n+8≤4*F (2*n) at ha
 change 3*n+8≤4*F (3*n) at hb
 rw [pow_succ',hd'] at hhi
 rw [hd'] at hlo hc
 by_cases hmid: i≤3*n
 · exact interpolate_fastCount hlo hmid byO
 · exact interpolate_fastCount (show 3*n ≤ i by om) (Nat.le_of_lt hhi) byO

theorem density_of_rank_deadlines
   (h: ∃ M:N,∀ m≥M,∃ t,m+1≤F t ∧ 2*t+19≤11*m):
   S0102:=by
 obtain ⟨M,hM⟩:=h
 obtain ⟨T,hT,_⟩:=hM M le_rfl
 refine density_of_eventual_fastCount ⟨T,fun i hi => ?_⟩
 have hm: M≤F i:=(Nat.le_succ M).trans (hT.trans (F_mono hi))
 obtain ⟨t,hr,htime⟩:=hM (F i) hm
 have hlt: i<t:=by
   by_contra! hle
   have:=F_mono hle
   om
 om

theorem density_of_sparse_degree
   (h: ∃ E:N,∀ e≥E, let q:=(2:N)^e
     2^(2*q+2)≤δ^[q] (4 ^^^ 2^(7*q/4)) ∧
     2^(2*(3*q)+2)≤δ^[3*q] (4 ^^^ 2^(7*(3*q)/4))): S0102:=by
 obtain ⟨E,hE⟩:=h
 refine density_of_quarter_checkpoints ⟨max E 2,fun e he => ?_⟩
 have heE: E≤e:=(le_max_left ..).trans he
 have he2: 2≤e:=(le_max_right ..).trans he
 have hq: 4≤(2:N)^e:=pow2_le he2
 constructor
 · apply (quarter_iff_sparse_degree (n:=2*2^e) byO).mpr
   simpa only [pow_succ' 2 e] using (hE (e+1) byO).1
 · exact (quarter_iff_sparse_degree (n:=3*2^e) byO).mpr (hE e heE).2

/-- Three- and five-bit endpoint masks suffice. -/
theorem density_of_sparse_pairs
   (h: ∃ E:N,∀ e≥E, let q:=(2:N)^e
     (∃ s≥2,δ^[q] 4 ^^^ δ^[q] (4 ^^^ 2^(7*q/4)) =
       2^s*(1 ^^^ 2^q ^^^ 2^(2*q))) ∧
     (∃ s≥2,δ^[3*q] 4 ^^^ δ^[3*q] (4 ^^^ 2^(7*(3*q)/4)) =
       2^s*(1 ^^^ 2^q ^^^ 2^(3*q) ^^^ 2^(5*q) ^^^ 2^(6*q)))): S0102:=by
 obtain ⟨E,hE⟩:=h
 refine density_of_quarter_checkpoints ⟨E,fun e he => ?_⟩
 constructor
 · have hh:=(hE (e+1) byO).1
   rw [←pow_succ',quarter_iff_endpoint,Pn_dyad]
   simpa only [mul_one] using hh
 · rw [quarter_iff_endpoint,Pn_triad]
   exact (hE e he).2

private lemma to_tail (b:N):
   CL7^[3] (71 ^^^ clMul 18200 (expand4 b))=lift (.s0,1 ^^^ P7 b):=by
 have h:=CL7_iter_affine 3 (71,18200) (expand4 b) byK
 rw [h]
 change (symStep^[3] (71,18200)).1 ^^^ clMul (symStep^[3] (71,18200)).2 (expand4 b) =
   10 ^^^ clMul 175 (expand4 (1 ^^^ P7 b))
 rw [expand4_xor,clMul_xor_right,clMul_expand4_1,clMul_expand4_clMul7,←xor_assoc,
   show (symStep^[3] (71,18200))=(165,42335) by decide +kernel]
 rfl

private lemma seed_inj: Injective (fun b => 71 ^^^ clMul 18200 (expand4 b)):=by
 intro a b he
 have hh:=xor_cancel_left he
 rw [show 18200=2*(2*(2*2275)) by decide] at hh
 simp only [clMul_two_mul_left,Nat.mul_right_inj (by decide: (2:N)≠0)] at hh
 exact expand4_injective (clMul_injective_of_odd (by decide: 2275%2=1) hh)

theorem unbounded_near_half_interval (N H:ℕ): ∃ seed:ℕ,
   seed≠71 ∧ seed%2^N=71%2^N ∧
   (∀ j<N,(CL7^[j] seed)%2=(CL7^[j] 71)%2) ∧
   (∀ B:ℕ,∃ t,B<CL7^[t] seed) ∧
   ∀ k,8*N+11≤k → k≤H →
     k≤2*oddCount CL7 seed k+6 ∧ 2*oddCount CL7 seed k≤k+4*N+14:=by
 let l:=H+1
 obtain ⟨u,⟨s,a,hs,ha,hu⟩,hinj,_,hlong⟩:=divergent_shadow N l
 let b:=2^s*P7 a
 let x: State × ℕ:=(.s0,1 ^^^ P7 b)
 have hx: pack (proj x)=u:=by
   rw [hu]
   change (if false then 1 else 0) ^^^ (2*(1 ^^^ P7 b))=_
   rw [P_shift (a:=P7 a),two_mul_xor]
   simp only [Bool.false_eq_true,↓reduceIte,zero_xor,mul_one]
 let seed:=71 ^^^ clMul 18200 (expand4 b)
 have hstart: CL7^[3] seed=lift x:=to_tail b
 have ht: ∀ j<l,len3 (step3^[N+1+j] x)=8:=by
   intro j hj
   rcases step_length (step3^[N+1+j] x) with hh | hh
   · have hf:=(fast_test_proj _).mpr hh
     have hd:=(beta_test _).mpr hf
     rw [dvd_mod,lift_end,hx] at hd
     exact (hlong j hj.le hd).elim
   · exact hh
 have hseed: seed%2^N=71%2^N:=by
   change (71 ^^^ clMul 18200 (expand4 (2^s*P7 a)))%2^N=_
   rw [expand4_shift,clMul_shift,xor_mod]
   have hd: 2^N ∣ 2^(4*s)*clMul 18200 (expand4 (P7 a)):=
     (pow_dvd 2 (by om: N≤4*s)).trans (dvd_mul_right ..)
   rw [dvd_zero hd,xor_zero]
 refine ⟨seed,?_,hseed,raw_prefix N seed 71 hseed,?_,?_⟩
 · intro he
   have hprod: 2^s*P7 a=0:=seed_inj (show 71 ^^^ clMul 18200 (expand4 b)=
     71 ^^^ clMul 18200 (expand4 0) by simpa [expand4_zero,clMul_zero_right] using he)
   have hpa: P7 a=0:=(Nat.mul_eq_zero.mp hprod).resolve_left byP
   have:=clMul_injective_of_odd (by decide: 7%2=1) (hpa.trans (clMul_zero_right 7).symm)
   om
 · intro B
   obtain ⟨t,hh⟩:=lift_ge x (hx ▸ hinj) B
   exact ⟨t+3,by rwa [iter_add,hstart]⟩
 · intro k hk hH
   let t:=3+elapsed x (N+1)
   let j:=(k-t)/8
   let r:=(k-t)%8
   have hb:=time_bounds x (N+1)
   have hj: j≤l:=by dsimp [j,l]; om
   have htime:=long_tail x (N+1) j (fun a ha => ht a byO)
   have hk': 3+elapsed x (N+1+j)+r=k:=by dsimp [r,j,t] at *; om
   have hr: r<8:=mod_lt _ byD
   have hthree: oddCount CL7 seed 3=2:=
     (affine_count 3 (71,18200) (expand4 b) byK).trans byK
   have ho:=odds_elapsed x (N+1+j)
   have hz: stateOffset x.1=0:=rfl
   have hoff: stateOffset (step3^[N+1+j] x).1≤1:=by
     cases (step3^[N+1+j] x).1 <;> decide
   have htail (v s:ℕ): oddCount CL7 v s≤s:=by
     induction s with
     | zero => rfl
     | succ s ih => rw [oddCount]; om
   rw [←hk',count_add,count_add,hstart,hthree]
   have:=htail (CL7^[3+elapsed x (N+1+j)] seed) r
   om

/-- Every binary neighborhood of 71 has late failures. -/
theorem unbounded_low_density_neighbors (N H:ℕ): ∃ seed k:ℕ,
   seed≠71 ∧ seed%2^N=71%2^N ∧ H≤k ∧
   (∀ j<N,(CL7^[j] seed)%2=(CL7^[j] 71)%2) ∧
   (∀ B:ℕ,∃ t,B<CL7^[t] seed) ∧ 20*oddCount CL7 seed k<11*k:=by
 let k:=H+40*N+141
 obtain ⟨seed,hne,hm,hp,hu,hi⟩:=unbounded_near_half_interval N k
 have hh:=(hi k (by dsimp [k]; om) le_rfl).2
 exact ⟨seed,k,hne,hm,by dsimp [k]; om,hp,hu,by dsimp [k] at *; om⟩

/-! Short-block clock from successive linear returns. -/

abbrev MarkedWord:={u:N // u%4=3}

open Collatz.P.S0102Aux renaming MarkedWord → Mark

private lemma next_mark_exists (u: Mark):
   ∃ k:N,(Λ^[k+1] (2*u.val+1))%4=3:=by
 let w:=2*u.val+1
 have hlt: w<2^(2^w):=(lt_two_pow_self).trans (lt_two_pow_self)
 have hp:=linear_period (e:=w) hlt
 have hq: 0<(2:N)^w:=byP
 refine ⟨2^w-1,?_⟩
 change (Λ^[(2^w-1)+1] w)%4=3
 rw [show (2^w-1)+1=2^w by om,hp]
 have:=u.property
 dsimp [w]; om

/-- Append one and wait for the next 11. -/
noncomputable def markGap (u: Mark):N:=Nat.find (next_mark_exists u)+1

noncomputable def nextMark (u: Mark): Mark:=
 ⟨Λ^[markGap u] (2*u.val+1),Nat.find_spec (next_mark_exists u)⟩

noncomputable def hitWord:N → Mark
 | 0 => ⟨3,rfl⟩
 | r+1 => nextMark (hitWord r)

open Collatz.P.S0102Aux renaming hitWord → H7

noncomputable def hitTime:N → N
 | 0 => 0
 | r+1 => hitTime r+markGap (H7 r)

local notation "τ" => hitTime

private lemma pre_mark {u: Mark} {j:N} (hj: 0<j) (hg: j<markGap u):
   (Λ^[j] (2*u.val+1))%4≠3:=by
 obtain ⟨a,rfl⟩:=succ_of_ne hj.ne'
 exact Nat.find_min (next_mark_exists u) (by unfold markGap at hg; om)

private lemma to_mark {i:N} {u: Mark} (h: U7 i=u.val)
   (j:N) (hj: j≤markGap u) (hp: 0<j):
   U7 (i+j)=Λ^[j] (2*u.val+1) ∧ F (i+j)=F i+1:=by
 induction j with
 | zero => om
 | succ j ih =>
   have hm:=h ▸ u.property
   change U7 i%4=3 at hm
   by_cases hz: j=0
   · subst j
     simp only [zero_add,iterate_one,U_next,fastCount,
       ite_eq_left ((U_test i).mpr hm),h,u.property,↓reduceIte,and_self]
   · obtain ⟨hw,hc⟩:=ih byO byO
     have hn: U7 (i+j)%4≠3:=hw ▸ pre_mark byO (by om: j<markGap u)
     rw [Nat.add_succ,U_next,ite_eq_right hn,hw,iter_succ',
       fastCount,ite_eq_right (fun hh => hn ((U_test _).mp hh)),add_zero,hc]
     trivial

theorem hit_exact (r:N):
   U7 (τ r)=(H7 r).val ∧ F (τ r)=r:=by
 induction r with
 | zero => decide +kernel
 | succ r ih =>
   have hg: 0<markGap (H7 r):=Nat.zero_lt_succ _
   obtain ⟨hw,hc⟩:=to_mark ih.1 _ le_rfl hg
   exact ⟨hw,hc.trans (by rw [ih.2])⟩

private lemma hit_lt: StrictMono hitTime:=by
 apply strictMono_nat_of_lt_succ
 intro r
 rw [hitTime,markGap]; om

private lemma marked_fee (i:N) (h: U7 i%4=3): blockFee i=4:=by
 have hs:=(fast_test i).mp ((U_test i).mpr h)
 have hf (s: State) (a:N) (hh: len3 (s,a)=4):
     phaseFee s ⟨a%4,mod_lt _ byD⟩=4:=by
   cases s <;> simp [len3,phaseFee] at hh ⊢
   exact hh
 exact hf _ _ hs

private lemma hit_fee (r:N): blockFee (τ r)=4:=by
 apply marked_fee
 rw [(hit_exact r).1]
 exact (H7 r).property

private lemma next_hit (i:N):
   ∃ r,i≤τ r ∧ F i=r:=by
 have hex: ∃ r,i≤τ r:=⟨i,hit_lt.id_le i⟩
 let r:=Nat.find hex
 have hi: i≤τ r:=Nat.find_spec hex
 refine ⟨r,hi,?_⟩
 cases hr: r with
 | zero =>
   have he: τ r=0:=by rw [hr]; rfl
   have: i=0:=byO
   rw [this]; rfl
 | succ p =>
   have hprev: τ p < i:=lt_of_not_ge
     (Nat.find_min hex (show p<Nat.find hex by change p<r; om))
   have hj: i-τ p≤markGap (H7 p):=by rw [hr,hitTime] at hi; om
   have hh:=(to_mark (hit_exact p).1 _ hj byO).2
   rw [show τ p+(i-τ p) = i by om,(hit_exact p).2] at hh
   exact hh

/-- A fee of eight just before a hit tightens its deadline by one block. -/
theorem density_iff_hit_deadlines :
   S0102 ↔ ∃ R:N,∀ r≥R,
     2*τ r+(if blockFee (τ r-1)=8 then 2 else 0)≤11*r+1:=by
 rw [density_iff_phase_budget]
 constructor
 · rintro ⟨I,hI⟩
   refine ⟨I+1,fun r hr => ?_⟩
   have htr: r≤τ r:=hit_lt.id_le r
   have hb:=hI (τ r) byO
   rw [hit_fee,(hit_exact r).2] at hb
   split_ifs with hf
   · have hp:=hI (τ r-1) byO
     have hh:=F_mono (Nat.sub_le (τ r) 1)
     rw [(hit_exact r).2] at hh
     om
   · om
 · rintro ⟨R,hR⟩
   refine ⟨τ R,fun i hi => ?_⟩
   obtain ⟨r,ht,hc⟩:=next_hit i
   have hge:=F_mono hi
   rw [(hit_exact R).2,hc] at hge
   have hh:=hR r hge
   have hmax:=blockFee_le i
   rw [hc]
   by_cases he: i=τ r
   · rw [he,hit_fee]; split_ifs at hh <;> om
   by_cases ha: i+1=τ r
   · rw [←ha,Nat.add_sub_cancel] at hh
     by_cases hf: blockFee i=7
     · have impossible (s: State) (a:Fin 4): phaseFee s a≠7:=by
         cases s <;> revert a <;> decide
       exact (impossible _ _ hf).elim
     · split_ifs at hh <;> om
   · split_ifs at hh <;> om

private lemma linear_low_pair (v:N): Λ v%4=Λ (v%16)%4:=by
 have hd (n:N): (n/2)%4=((n%16)/2)%4:=byO
 have hq (n:N): (n/4)%4=((n%16)/4)%4:=byO
 simp only [lin_div,show 4=2^2 by decide,xor_mod]
 change v%4 ^^^ (v/2)%4 ^^^ (v/4)%4 =
   (v%16)%4 ^^^ ((v%16)/2)%4 ^^^ ((v%16)/4)%4
 rw [hd v,hq v,show (v%16)%4=v%4 by om]

/-- Immediate return iff the suffix is 111. -/
theorem markGap_one_iff (u: Mark): markGap u=1 ↔ u.val%8=7:=by
 have ht: (Λ (2*u.val+1))%4=3 ↔ u.val%8=7:=by
   rw [linear_low_pair]
   have hp:=u.property
   rcases (show u.val%8=3 ∨ u.val%8=7 by om) with h | h
   · rw [show (2*u.val+1)%16=7 by om,h]; decide
   · rw [show (2*u.val+1)%16=15 by om,h]; decide
 constructor
 · intro h
   have hw:=(nextMark u).property
   change (Λ^[markGap u] (2*u.val+1))%4=3 at hw
   rw [h,iterate_one] at hw
   exact ht.mp hw
 · intro h
   have hmin:=Nat.find_min' (next_mark_exists u) (m:=0) (ht.mpr h)
   unfold markGap; om

private lemma gap_le (u: Mark) (e:N) (hw: 2*u.val+1<2^(2^e)):
   markGap u≤2^e:=by
 have hp:=linear_period hw
 have hpos: 0<(2:N)^e:=byP
 have h:=u.property
 have hm: (Λ^[(2^e-1)+1] (2*u.val+1))%4=3:=by
   rw [show (2^e-1)+1=2^e by om,hp]; om
 have hh:=Nat.find_min' (next_mark_exists u) hm
 unfold markGap; om

/-- Near-full waits force an immediate return. -/
theorem near_full_wait_forces_one (u: Mark) (e:N)
   (hw: 2*u.val+1<2^(2^e)) (hg: 2^e≤markGap u+1):
   markGap (nextMark u)=1:=by
 rw [markGap_one_iff]
 have hp:=linear_period hw
 have hmax:=gap_le u e hw
 have hm:=u.property
 rcases (show markGap u=2^e ∨ markGap u+1=2^e by om) with h | h
 · change (Λ^[markGap u] (2*u.val+1))%8=7
   rw [h,hp]; om
 · let v:=(nextMark u).val
   change v%8=7
   have hv: v%4=3:=(nextMark u).property
   have hl: Λ v=2*u.val+1:=by
     change Λ (Λ^[markGap u] (2*u.val+1))=_
     rw [←iter_succ' Λ (markGap u) (2*u.val+1)]
     exact (congrArg (fun j => Λ^[j] (2*u.val+1)) h).trans hp
   have hodd: (Λ v%4)%2=1:=by rw [hl]; om
   rw [linear_low_pair] at hodd
   by_contra! hn
   rcases (show v%16=3 ∨ v%16=11 by om) with h | h
   · rw [h] at hodd; exact (by decide: (Λ 3%4)%2≠1) hodd
   · rw [h] at hodd; exact (by decide: (Λ 11%4)%2≠1) hodd

theorem adjacent_wait_bound (u: Mark) (e:N) (he: 2≤e)
   (hw: 2*u.val+1<2^(2^e)) (hv: 2*(nextMark u).val+1<2^(2^e)):
   markGap u+markGap (nextMark u)+2≤2*2^e:=by
 have h₁:=gap_le u e hw
 have h₂:=gap_le (nextMark u) e hv
 have hq: 4≤(2:N)^e:=pow2_le he
 by_cases h: 2^e≤markGap u+1
 · have:=near_full_wait_forces_one u e hw h; om
 · om

private lemma iter_lt (n k v:N):
   Λ^[n] v<2^k ↔ v<2^k:=by
 have hf (j a:N) (h: a<2^k): Λ^[j] a<2^k:=by
   induction j with
   | zero => exact h
   | succ j ih => rw [iter_succ']; exact lin_lt ih
 refine ⟨fun h => ?_,hf n v⟩
 let q:=(2:N)^(max n v)
 have hq: n≤q:=(le_max_left n v).trans lt_two_pow_self.le
 have hp: Λ^[q] v=v:=linear_period <|
   (le_max_right n v).trans_lt (lt_two_pow_self.trans lt_two_pow_self)
 have hh:=hf (q-n) (Λ^[n] v) h
 rwa [←iter_add,show q-n+n=q by om,hp] at hh

private lemma linear_inj: Injective Λ:=by
 intro a b h
 have hh: Λ^[1] (a ^^^ b)<2^0:=by
   rw [iterate_one,lin_xor,h,xor_self7]; decide
 exact xor_eq_zero_iff.mp (by have:=(iter_lt ..).mp hh; om)

private def linearPeriodSize (w: Mark):=2^(log 2 (log 2 w.val)+1)

private lemma period_fix (w: Mark):
   Λ^[linearPeriodSize w] w.val=w.val:=by
 apply linear_period
 have hh:=lt_pow_log (by decide: 1<2) (log 2 w.val)
 exact (lt_pow_log (by decide: 1<2) w.val).trans_le
   (pow2_le hh)

private def phases (w: Mark):=
 (range (linearPeriodSize w)).filter fun j => (Λ^[j] w.val)%4=3

private lemma phases_nonempty (w: Mark): (phases w).Nonempty:=by
 refine ⟨0,mem_filter.mpr ⟨mem_range.mpr ?_,w.property⟩⟩
 dsimp [linearPeriodSize]; positivity

private def lastPhase (w: Mark):=(phases w).max' (phases_nonempty w)

private lemma last_spec (w: Mark): lastPhase w<linearPeriodSize w ∧
   (Λ^[lastPhase w] w.val)%4=3:=by
 obtain ⟨hr,hm⟩:=mem_filter.mp (max'_mem _ (phases_nonempty w))
 exact ⟨mem_range.mp hr,hm⟩

/-- Search for the previous mark at fixed width. -/
def priorMark (w: Mark): Mark:=
 ⟨Λ^[lastPhase w] w.val,(last_spec w).2⟩

def priorWait (w: Mark):=linearPeriodSize w-lastPhase w

private lemma prior_spec (w: Mark):
   0<priorWait w ∧ Λ^[priorWait w] (priorMark w).val=w.val ∧
   ∀ j,0<j → j<priorWait w → (Λ^[j] (priorMark w).val)%4≠3:=by
 have hl:=(last_spec w).1
 refine ⟨Nat.sub_pos_of_lt hl,?_,?_⟩
 · change Λ^[linearPeriodSize w-lastPhase w] (Λ^[lastPhase w] w.val)=_
   rw [←iter_add,Nat.sub_add_cancel hl.le,period_fix]
 · intro j hj hb he
   change (Λ^[j] (Λ^[lastPhase w] w.val))%4=3 at he
   rw [←iter_add] at he
   have hh: j+lastPhase w ∈ phases w:=
     mem_filter.mpr ⟨mem_range.mpr (by unfold priorWait at hb; om),he⟩
   have hmax: j+lastPhase w≤lastPhase w:=le_max' _ _ hh
   om

private lemma marks_unique {a b s t:N} (ha: a%4=3) (hb: b%4=3)
   (hs: 0<s) (ht: 0<t) (he: Λ^[s] a=Λ^[t] b)
   (h₁: ∀ j,0<j → j<s → (Λ^[j] a)%4≠3)
   (h₂: ∀ j,0<j → j<t → (Λ^[j] b)%4≠3): a=b ∧ s=t:=by
 have avoid {u v i j:N} (hu: u%4=3) (hi: 0 < i)
     (hh: Λ^[i] u=Λ^[j] v)
     (hn: ∀ k,0<k → k<j → (Λ^[k] v)%4≠3): j ≤ i:=by
   by_contra! hlt
   have heq: Λ^[i] u=Λ^[i] (Λ^[j-i] v):=by
     rwa [←iter_add,show i+(j-i)=j by om]
   have he':=(linear_inj.iterate i) heq
   exact hn _ byO byO (he' ▸ hu)
 have hst:=le_antisymm (avoid hb ht he.symm h₁) (avoid ha hs he h₂)
 exact ⟨(linear_inj.iterate s) (hst ▸ he),hst⟩

theorem prior_of_next (u: Mark):
   (priorMark (nextMark u)).val=2*u.val+1 ∧ priorWait (nextMark u)=markGap u:=by
 obtain ⟨hp,he,hn⟩:=prior_spec (nextMark u)
 have hh:=u.property
 exact marks_unique (priorMark _).property byO hp (Nat.zero_lt_succ _)
   he hn (fun _ h₁ h₂ => pre_mark h₁ h₂)

/-- Decode a parent or identify a root. -/
def markParent (w: Mark): Option Mark:=
 let b:=(priorMark w).val
 if h: b%8=7 then some ⟨b/2,byO⟩ else none

theorem markParent_iff (w u: Mark): markParent w=some u ↔ nextMark u=w:=by
 constructor
 · intro h
   dsimp only [markParent] at h
   split at h <;> rename_i hbits
   · have hv:=congrArg (fun z: Option Mark => z.map Subtype.val) h
     simp only [Option.map_some,Option.some.injEq] at hv
     have hp: (priorMark w).val=2*u.val+1:=byO
     obtain ⟨hg,he,hn⟩:=prior_spec w
     rw [hp] at he hn
     have h₁:=Nat.find_min' (next_mark_exists u) (m:=priorWait w-1) (by
       rw [show priorWait w-1+1=priorWait w by om,he]; exact w.property)
     have h₂: priorWait w≤markGap u:=by
       by_contra! hlt
       exact hn _ (Nat.zero_lt_succ _) hlt (nextMark u).property
     have hlen: markGap u=priorWait w:=by unfold markGap at *; om
     apply Subtype.ext
     change Λ^[markGap u] _=_
     rwa [hlen]
   · contradiction
 · rintro rfl
   have h:=(prior_of_next u).1
   unfold markParent
   simp only [h]
   have hm:=u.property
   rw [dite_eq_left byO]
   congr 1
   apply Subtype.ext; dsimp; om

private lemma next_width (w: Mark) (k:N):
   (nextMark w).val<2^(k+1) ↔ w.val<2^k:=by
 change Λ^[markGap w] (2*w.val+1)<2^(k+1) ↔ _
 rw [iter_lt,pow_succ' 2 k]; om

/-- Width and ancestry characterize the rank word. -/
theorem deep_mark_iff (r:N) (w: Mark):
   w=H7 r ↔ w.val<2^(r+2) ∧ ∃ u,nextMark^[r] u=w:=by
 have hwidth (j:N) (v: Mark): (nextMark^[j] v).val<2^(j+2) ↔ v.val<4:=by
   induction j with
   | zero => rfl
   | succ j ih =>
     rw [iter_succ',show j+1+2=(j+2)+1 by om,next_width,ih]
 have ho (j:N): H7 j=nextMark^[j] (H7 0):=by
   induction j with
   | zero => rfl
   | succ j ih =>
     change nextMark (H7 j)=_
     rw [ih,iter_succ']
 constructor
 · rintro rfl
   rw [ho]
   exact ⟨(hwidth ..).mpr byK,_,rfl⟩
 · rintro ⟨hw,u,rfl⟩
   have hu:=(hwidth r u).mp hw
   have hp:=u.property
   have hx: u=H7 0:=Subtype.ext (show u.val=3 by om)
   rw [hx,←ho]

def recoverClock:N → Mark → Option N
 | 0,w => if w.val=3 then some 0 else none
 | r+1,w => (markParent w).bind fun p =>
     (recoverClock r p).map fun t => t+priorWait w

theorem recoverClock_iff (r:N) (w: Mark) (t:N):
   recoverClock r w=some t ↔ w=H7 r ∧ t=τ r:=by
 induction r generalizing w t with
 | zero =>
   change (if w.val=3 then some 0 else none)=some t ↔ w=H7 0 ∧ t=0
   by_cases h: w.val=3
   · have hw: w=H7 0:=Subtype.ext h
     rw [ite_eq_left h]
     simp only [Option.some.injEq,hw,true_and]
     exact eq_comm
   · have hn: w≠H7 0:=fun he => h (congrArg Subtype.val he)
     simp [h,hn]
 | succ r ih =>
   constructor
   · intro h
     rw [recoverClock] at h
     cases hp: markParent w with
     | none => simp [hp] at h
     | some p =>
       cases ht: recoverClock r p with
       | none => simp [hp,ht] at h
       | some z =>
         obtain ⟨rfl,rfl⟩:=(ih p z).mp ht
         have he:=(markParent_iff _ _).mp hp
         subst w
         simp only [hp,ht,Option.bind_some,Option.map_some,Option.some.injEq] at h
         rw [(prior_of_next _).2] at h
         exact ⟨rfl,h.symm⟩
   · rintro ⟨rfl,rfl⟩
     have hp:=(markParent_iff (H7 (r+1)) (H7 r)).mpr rfl
     rw [recoverClock,hp,Option.bind_some,(ih ..).mpr ⟨rfl,rfl⟩,Option.map_some]
     change some (τ r+priorWait (nextMark (H7 r)))=_
     rw [(prior_of_next _).2]; rfl

private lemma state_hit (r:N):
   B7 (τ r)=(.s0,(H7 r).val/2):=by
 let i:=τ r
 have hm: U7 i%4=3:=(hit_exact r).1 ▸ (H7 r).property
 have hs:=(fast_test i).mp ((U_test i).mpr hm)
 have hw: pack (proj (B7 i))=W i:=by
   rw [B7,proj_step3_iter]; rfl
 have hh:=(hit_exact r).1
 change W i ^^^ 1=(H7 r).val at hh
 change B7 i=_
 obtain ⟨s,a,he⟩: ∃ s a,B7 i=(s,a):=
   ⟨(B7 i).1,(B7 i).2,rfl⟩
 rw [he] at hs hw ⊢
 cases s <;> simp only [len3] at hs
 · change 0 ^^^ (2*a)=W i at hw
   rw [zero_xor] at hw
   rw [←hw,xor_comm7,one_xor_two_mul] at hh
   congr 1; om
 · contradiction
 · contradiction

private def stateFee (x: State × N):=phaseFee x.1 ⟨x.2%4,mod_lt _ byD⟩

private def decodedFee (w: Mark):N:=
 match markParent w with
 | none => 4
 | some p => stateFee (step3^[priorWait w-1] (.s0,p.val/2))

private lemma decodedFee_hit (r:N): decodedFee (H7 (r+1)) =
   blockFee (τ (r+1)-1):=by
 let u:=H7 r
 have hp:=(markParent_iff (H7 (r+1)) u).mpr rfl
 have hw: priorWait (H7 (r+1))=markGap u:=(prior_of_next u).2
 have hg: 0<markGap u:=Nat.zero_lt_succ _
 have ht: τ (r+1)-1=(markGap u-1)+τ r:=by
   change τ r+markGap u-1=_
   om
 rw [decodedFee,hp]
 change stateFee (step3^[priorWait (H7 (r+1))-1] (.s0,u.val/2)) =
   stateFee (B7 (τ (r+1)-1))
 rw [hw,ht,B7,iter_add,←B7,state_hit]

theorem density_iff_backward_clocks :
   S0102 ↔ ∃ R:N,∀ r≥R,∀ (w: Mark) (t:N),
     recoverClock r w=some t →
       2*t+(if decodedFee w=8 then 2 else 0)≤11*r+1:=by
 rw [density_iff_hit_deadlines]
 constructor
 · rintro ⟨R,hR⟩
   refine ⟨R+1,fun r hr w t hh => ?_⟩
   obtain ⟨rfl,rfl⟩:=(recoverClock_iff ..).mp hh
   cases r with
   | zero => om
   | succ r => rw [decodedFee_hit]; exact hR _ byO
 · rintro ⟨R,hR⟩
   refine ⟨R+1,fun r hr => ?_⟩
   cases r with
   | zero => om
   | succ r =>
     rw [←decodedFee_hit]
     exact hR _ byO _ _ ((recoverClock_iff ..).mpr ⟨rfl,rfl⟩)

/-! Finite completion averages do not control the distinguished seed. -/

def digitShorts:N → N → N
 | 0,_ => 0
 | n+1,v => (if v%4=0 then 1 else 0)+digitShorts n (δ v)

local notation "σ" => digitShorts

private lemma cost_eq (n v:N): σ n v+μ n v=2*n:=by
 induction n generalizing v with
 | zero => rfl
 | succ n ih =>
   rw [digitShorts,μ]
   have:=ih (δ v)
   split <;> om

theorem shorts_from_71 (n i:N):
   σ n (β i)+F i=F (i+n):=by
 have:=cost_eq n (β i)
 have:=cost_at n i
 om

private lemma cost_add (m n v:N):
   μ (m+n) v=μ m v+μ n (δ^[m] v):=by
 induction m generalizing v with
 | zero => simp [μ]
 | succ m ih =>
   rw [Nat.succ_add,μ,μ,ih,iter_succ,add_assoc]

private lemma shorts_add (m n v:N):
   σ (m+n) v=σ m v+σ n (δ^[m] v):=by
 have h₁:=cost_eq m v
 have h₂:=cost_eq n (δ^[m] v)
 have h₃:=cost_eq (m+n) v
 rw [cost_add] at h₃
 om

private lemma shorts4 (n:N): σ n 4=F n:=by
 have:=bits4 n
 have:=cost_eq n 4
 om

private lemma shorts_le (n v:N): σ n v≤n:=by
 have:=cost_eq n v
 have h: n≤μ n v:=(cost_lt v).id_le n
 om

private lemma hist_count (n a b:N)
   (h: ∀ j<n,(δ^[j] a)%4=(δ^[j] b)%4):
   σ n a=σ n b:=by
 induction n generalizing a b with
 | zero => rfl
 | succ n ih =>
   have hz:=h 0 byO
   change a%4=b%4 at hz
   rw [digitShorts,digitShorts,hz,ih (δ a) (δ b) (fun j hj => ?_)]
   simpa only [←iter_succ] using h (j+1) byO

theorem shorts_stable {n k a b:N} (hk: 2*n≤k ∨ 2*n<k+σ n a) (hm: a%2^k=b%2^k):
   σ n a=σ n b:=by
 cases n with
 | zero => rfl
 | succ n =>
   have:=cost_eq n a
   have:=cost_eq (n+1) a
   have ht: μ n a<μ (n+1) a:=cost_lt a (Nat.lt_succ_self n)
   have hh:=(digit_prefix_iff n a b).mpr
     (ModEq.of_dvd (pow_dvd 2 (by om: μ n a+2≤k)) hm)
   exact hist_count _ _ _ (fun j hj => hh j byO)

private lemma shorts_mod {n k a b:N} (hk: 2*n≤k) (hm: a%2^k=b%2^k):
   σ n a=σ n b:=shorts_stable (.inl hk) hm

private def cube (k:N) (f:N → N):=∑ a ∈ range (2^k),f a

private lemma cube_permute (k c:N) (g:N → N)
   (gx: ∀ a b,g (a ^^^ b)=g a ^^^ g b) (gd: ∀ a,g (2*a)=2*g a)
   (gp: ∀ a,g a%2=a%2) (f:N → N)
   (hm: ∀ a b:N,a%2^k=b%2^k → f a=f b):
   cube k (fun a => f (c ^^^ g a))=cube k f:=by
 let perm (a:Fin (2^k)):Fin (2^k):=
   ⟨(c ^^^ g a.val)%2^k,mod_lt _ byP⟩
 have hinj: Injective perm:=by
   intro a b hab
   have he:=congrArg Fin.val hab
   change (c ^^^ g a.val)%2^k=(c ^^^ g b.val)%2^k at he
   rw [xor_mod,xor_mod] at he
   have he':=xor_cancel_left he
   rw [←low_eq,←gx,map_dvd _ gd gp,low_eq,mod_eq_of_lt a.isLt,
     mod_eq_of_lt b.isLt] at he'
   exact Fin.ext he'
 unfold cube
 rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
 apply Fintype.sum_equiv (Equiv.ofBijective perm ⟨hinj,Finite.surjective_of_injective hinj⟩)
 intro a
 apply hm
 exact (mod_mod ..).symm

private lemma cube_affine (k h c:N) (f:N → N)
   (hm: ∀ a b:N,a%2^k=b%2^k → f a=f b):
   cube k (fun a => f (c ^^^ (P7)^[h] a))=cube k f:=
 cube_permute k c _ (Pn_xor h) (Pn_two h) (Pn_mod2 h) f hm

private lemma cube_split (k:N) (f:N → N):
   cube (k+1) f=cube k (fun a => f (2*a))+cube k (fun a => f (2*a+1)):=by
 have hs (m:N): (∑ a ∈ range (2*m),f a) =
     (∑ a ∈ range m,f (2*a))+∑ a ∈ range m,f (2*a+1):=by
   induction m with
   | zero => simp
   | succ m ih =>
     rw [show 2*(m+1)=(2*m+1)+1 by om]
     simp only [sum_range_succ,ih]; om
 simpa only [cube,pow_succ' 2 k] using hs (2^k)

private lemma cube_repeat (k:N) (f:N → N) (h: ∀ a,f (2^k+a)=f a):
   cube (k+1) f=2*cube k f:=by
 rw [cube,pow_succ',two_mul,sum_range_add]
 simp only [h,cube,two_mul]

private def wt (n v:N):N:=2^(n-σ n v)

private lemma wt_step (n v:N):
   wt (n+1) v=(if v%4=0 then 1 else 2)*wt n (δ v):=by
 unfold wt
 rw [digitShorts]
 have:=shorts_le n (δ v)
 by_cases hz: v%4=0
 · simp [hz,add_comm 1]
 · simp only [hz,↓reduceIte,zero_add]
   rw [show n+1-σ n (δ v)=(n-σ n (δ v))+1 by om,
     pow_succ']

private lemma wt_mod {n k a b:N} (hk: 2*n≤k) (hm: a%2^k=b%2^k):
   wt n a=wt n b:=by
 unfold wt; rw [shorts_mod hk hm]

private def fiber (n d:N) (f:N → N):=cube (2*n) (fun a => f (4*a+d))

private def moment (n d:N):=fiber n d (wt n)

private lemma cube_times (k c:N) (f:N → N):
   cube k (fun a => c*f a)=c*cube k f:=(mul_sum ..).symm

private lemma sum_short (n:N) (value:N → N)
   (hv: ∀ a b:N,a%2^(2*n)=b%2^(2*n) → value a=value b):
   fiber (n+1) 0 (fun a => value (δ a)) =
     2*(fiber n 0 value+fiber n 2 value):=by
 let k:=2*n
 let f:=fun a => value (2*a)
 have hm {s a b:N} (hs: k≤s) (hab: a%2^s=b%2^s): f a=f b:=by
   apply hv
   exact ModEq.of_dvd (pow_dvd 2 hs) (ModEq.mul_left 2 hab)
 have ha:=cube_affine (k+1+1) 1 0 f (fun a b h => hm byO h)
 simp only [zero_xor,iterate_one] at ha
 have hstep (a:N): value (δ (4*a+0))=f (P7 a):=by simp [f,digitStep]
 unfold fiber
 rw [show 2*(n+1)=k+1+1 by dsimp [k]; om]
 simp_rw [hstep]
 rw [ha,cube_repeat (k+1) f (fun a => hm (by om: k≤k+1)
   (by simp)),cube_split k f]
 simp only [f,mul_add,←mul_assoc,Nat.reduceMul,add_zero]
 rfl

private lemma sum_long (n d:N) (hd: 0<d) (hf: d<4) (value:N → N)
   (hv: ∀ a b:N,a%2^(2*n)=b%2^(2*n) → value a=value b):
   fiber (n+1) d (fun a => value (δ a)) =
     fiber n 0 value+fiber n 1 value+fiber n 2 value+fiber n 3 value:=by
 let k:=2*n
 have hs (a:N): value (δ (4*a+d))=value (d ^^^ P7 a):=by
   have hm: (4*a+d)%4=d:=byO
   have hq: (4*a+d)/4=a:=byO
   simp [hm,hq,hd.ne',digitStep,xor_comm7 d]
 have ha:=cube_affine (k+1+1) 1 d value
   (fun a b h => hv _ _ (ModEq.of_dvd (pow_dvd 2 (show 2*n≤k+1+1 by dsimp [k]; om)) h))
 simp only [iterate_one] at ha
 unfold fiber
 rw [show 2*(n+1)=k+1+1 by dsimp [k]; om]
 simp_rw [hs]
 rw [ha,cube_split (k+1),cube_split k,cube_split k]
 simp only [mul_add,←mul_assoc,Nat.reduceMul,mul_one,add_zero,add_assoc,
   Nat.reduceAdd]
 dsimp only [k]
 ac_rfl

/-- A two-state exponential moment estimate with an integer scale E. -/
private lemma mgf (w:N → N → N) (a b A B C D E n:N)
   (h0: ∀ v,w 0 v=1) (hs: ∀ n v,w (n+1) v=(if v%4=0 then b else a)*w n (δ v))
   (hm: ∀ n u v,u%2^(2*n)=v%2^(2*n) → w n u=w n v)
   (ha: E≤A) (hb: E≤B) (hu: D*b*2*(A+B)≤A*C) (hv: D*a*(A+3*B)≤B*C):
   E*D^n*fiber n 0 (w n)≤A*C^n ∧
   ∀ d,0<d → d<4 → E*D^n*fiber n d (w n)≤B*C^n:=by
 induction n with
 | zero => simp [fiber,cube,h0,ha,hb]
 | succ n ih =>
   have h₀:=ih.1
   have h₁:=ih.2 1 byD byD
   have h₂:=ih.2 2 byD byD
   have h₃:=ih.2 3 byD byD
   have step (d:N) (hd: d<4):
       fiber (n+1) d (w (n+1))=(if d=0 then b else a)*
         fiber (n+1) d (fun v => w n (δ v)):=by
     have h (z:N): w (n+1) (4*z+d)=(if d=0 then b else a)*w n (δ (4*z+d)):=by
       rw [hs,show (4*z+d)%4=d by om]
     unfold fiber; simp_rw [h]; exact cube_times ..
   rw [pow_succ' D,pow_succ' C]
   constructor
   · rw [step 0 byD,ite_eq_left rfl,sum_short n _ (hm n)]
     linarith only [mul_le_left (D*b*2) (Nat.add_le_add h₀ h₂),mul_le_right (C^n) hu]
   · intro d hd hf
     rw [step d hf,ite_eq_right hd.ne',sum_long n d hd hf _ (hm n)]
     linarith only [mul_le_left (D*a) (Nat.add_le_add (Nat.add_le_add h₀ h₁)
       (Nat.add_le_add h₂ h₃)),mul_le_right (C^n) hv]

private lemma mom_le (n:N):
   6^n*moment n 0≤5*41^n ∧
   ∀ d,0<d → d<4 → 6^n*moment n d≤12*41^n:=by
 simpa only [moment,one_mul] using mgf wt 2 1 5 12 41 6 1 n
   (by simp [wt]) wt_step (fun _ _ _ => wt_mod le_rfl)
   byD byD byD byD

private def totalS (n d:N):=fiber n d (σ n)

private lemma sumS_zero (n:N):
   totalS (n+1) 0=4^(n+1)+2*(totalS n 0+totalS n 2):=by
 unfold totalS
 rw [←sum_short n (σ n) (fun _ _ => shorts_mod le_rfl)]
 unfold fiber cube
 simp only [digitShorts,add_zero,Nat.mul_mod_right,↓reduceIte,sum_add_distrib,
   sum_const,card_range,smul_eq_mul,mul_one]
 rw [pow_mul]; rfl

private lemma sumS_long (n d:N) (hd: 0<d) (hf: d<4):
   totalS (n+1) d=totalS n 0+totalS n 1+totalS n 2+totalS n 3:=by
 unfold totalS
 rw [←sum_long n d hd hf (σ n) (fun _ _ => shorts_mod le_rfl)]
 have hs (a:N): σ (n+1) (4*a+d)=σ n (δ (4*a+d)):=by
   have hr: (4*a+d)%4=d:=byO
   rw [digitShorts,hr,ite_eq_right hd.ne',zero_add]
 unfold fiber; simp_rw [hs]

private lemma totalS_eq (n:N):
   9*totalS n 0+8=(3*n+8)*4^n ∧ ∀ d,0<d → d<4 →
     9*totalS n d+4*4^n=3*n*4^n+4:=by
 induction n with
 | zero => simp [totalS,fiber,cube,digitShorts]
 | succ n ih =>
   have h₀:=ih.1
   have h₁:=ih.2 1 byD byD
   have h₂:=ih.2 2 byD byD
   have h₃:=ih.2 3 byD byD
   constructor
   · rw [sumS_zero,pow_succ' 4 n]
     nlinarith only [h₀,h₂]
   · intro d hd hf
     rw [sumS_long n d hd hf,pow_succ' 4 n]
     nlinarith only [h₀,h₁,h₂,h₃]

/-- Vary high bits after fixing the history. -/
def continuation (m v a:N):N:=v ^^^ (2^(μ m v+2)*a)

theorem continuation_history (m v a:N):
   ∀ j≤m,(δ^[j] v)%4=(δ^[j] (continuation m v a))%4:=by
 apply (digit_prefix_iff m _ _).mpr
 rw [←low_eq,continuation,←xor_assoc,xor_self7,zero_xor]
 exact dvd_mul_right ..

private lemma cont_sum (m n v:N) (f:N → N)
   (hv: ∀ a b:N,a%2^(2*n)=b%2^(2*n) → f a=f b):
   cube (2*n) (fun a => f (δ^[m] (continuation m v a))) =
     fiber n ((δ^[m] v)%4) f:=by
 let z:=δ^[m] v
 have hz: z=z%4 ^^^ (4*(z/4)):=by
   rw [xor_eq_add_of_lt_four (mod_lt _ byD)]; om
 have hs (a:N): δ^[m] (continuation m v a) =
     4*((z/4) ^^^ (P7)^[m] a)+z%4:=by
   rw [continuation,move_tail m v 2 a byD]
   change z ^^^ (4*(P7)^[m] a)=_
   conv_lhs => lhs; rw [hz]
   rw [xor_assoc,←four_mul_xor,xor_eq_add_of_lt_four (mod_lt _ byD),
     add_comm]
 simp_rw [hs]
 apply cube_affine (2*n) m (z/4) (fun a => f (4*a+z%4))
 intro a b hab
 exact hv _ _ ((ModEq.mul_left 4 hab).add_right (z%4))

theorem exact_continuation_mean (m n:N):
   let s:=∑ a ∈ range (4^n),
     σ n (δ^[m] (continuation m 4 a))
   if (β m)%4=0 then 9*s+8=(3*n+8)*4^n
   else 9*s+4*4^n=3*n*4^n+4:=by
 have hp: 4^n=2^(2*n):=by rw [pow_mul]; rfl
 have hs:=cont_sum m n 4 (σ n) (fun _ _ => shorts_mod le_rfl)
 rw [←orbit4] at hs
 change cube (2*n) _=totalS n ((β m)%4) at hs
 dsimp only
 simp only [cube] at hs
 rw [←hp] at hs
 rw [hs]
 split_ifs with hz
 · rw [hz]; exact (totalS_eq n).1
 · exact (totalS_eq n).2 _ byO (mod_lt _ byD)

/-- Completions with few short blocks in the next 11t steps. -/
def thinCompletions (m t:N) (slack:N:=0):N:=
 ((range (2^(2*(11*t)))).filter fun a =>
   σ (11*t) (δ^[m] (continuation m 4 a))≤2*t+slack).card

theorem thin_completion_bound (m t:N) (slack:N:=0):
   4^t*thinCompletions m t slack≤(2^slack*12)*3^t*4^(11*t):=by
 let n:=11*t
 let d:=(δ^[m] 4)%4
 let state:=fun a => δ^[m] (continuation m 4 a)
 have hsum: cube (2*n) (fun a => wt n (state a))=moment n d:=
   cont_sum m n 4 _ (fun _ _ => wt_mod le_rfl)
 have hcount: 2^(9*t)*thinCompletions m t slack≤2^slack*moment n d:=by
   rw [←hsum]
   unfold thinCompletions cube
   rw [card_eq_sum_ones,mul_sum,sum_filter,mul_sum]
   apply sum_le_sum
   intro a _
   split_ifs with h
   · rw [mul_one,wt,←pow_add]
     apply pow2_le
     change σ n (state a)≤2*t+slack at h
     dsimp only [n] at *; om
   · exact nat0_le _
 have hb: 6^n*moment n d≤12*41^n:=by
   by_cases hd: d=0
   · rw [hd]; exact (mom_le n).1.trans byO
   · exact (mom_le n).2 d byO (mod_lt _ byD)
 let B:=(6:N)^11*2^9
 let C:=(41:N)^11
 have hbad: B^t*thinCompletions m t slack≤(2^slack*12)*C^t:=by
   have hh:=mul_le_left (6^n) hcount
   rw [mul_left_comm (6^n) (2^slack)] at hh
   have hh':=hh.trans (mul_le_left (2^slack) hb)
   simpa only [B,C,mul_pow,←pow_mul,←mul_assoc,n] using hh'
 have hnum: 4*C≤3*4^11*B:=byK
 have hpow:=pow_le_pow_left hnum t
 rw [mul_pow,mul_pow,mul_pow,←pow_mul (4:N) 11 t] at hpow
 refine cancel_mul ?_ (show 0<B^t by dsimp [B]; positivity)
 calc
   B^t*(4^t*thinCompletions m t slack)=4^t*(B^t*thinCompletions m t slack):=by ring
   _≤4^t*((2^slack*12)*C^t):=mul_le_left _ hbad
   _=(2^slack*12)*(4^t*C^t):=by ring
   _≤(2^slack*12)*((3^t*4^(11*t))*B^t):=mul_le_left _ hpow
   _=B^t*((2^slack*12)*3^t*4^(11*t)):=by ring

/-! Natural unbounded starts, with parameter zero giving 71. -/

private def seedTail (m a:N):=2^(μ m 4+1)*P7 a

def familySeed (m a:N):=71 ^^^ clMul 18200 (expand4 (seedTail m a))

def familyState (m a:N): State × N:=(.s0,1 ^^^ P7 (seedTail m a))

open Collatz.P.S0102Aux renaming familyState → fam

private def mixTail (a:N):=(P7)^[2] (adjacent a)

@[simp] theorem familySeed_zero (m:N): familySeed m 0=71:=by
 simp [familySeed,seedTail,clMul_zero_right,expand4_zero]

theorem familySeed_injective (m:N): Injective (familySeed m):=by
 intro a b he
 have htail: seedTail m a=seedTail m b:=seed_inj he
 unfold seedTail at htail
 exact clMul_injective_of_odd (by decide: 7%2=1)
   (Nat.eq_of_mul_eq_mul_left byP htail)

private lemma family_reaches (m a:N): CL7^[3] (familySeed m a)=lift (fam m a):=
 to_tail _

private lemma family_word (m a:N):
   bw (pack (proj (fam m a)))=continuation m 4 (mixTail a):=by
 let s:=μ m 4+1
 have hpack: pack (proj (fam m a))=2 ^^^ (2*P7 (seedTail m a)):=by
   change (0 ^^^ (2*(1 ^^^ P7 (seedTail m a))))=_
   rw [zero_xor,two_mul_xor]
 rw [hpack,boundary_xor,adj_two,adj_P,seedTail,adj_shift,
   adj_P,P_shift]
 change 4 ^^^ (2*(2^s*P7 (P7 (adjacent a)))) =
   4 ^^^ (2^(s+1)*P7 (P7 (adjacent a)))
 rw [pow_succ' 2 s,mul_assoc]

theorem familySeed_prefix (m a:N):
   ∀ j<T7 m,(CL7^[j] (familySeed m a))%2=(CL7^[j] 71)%2:=by
 apply raw_prefix
 have hc:=bits4 m
 have ht:=fast_time m
 unfold familySeed seedTail
 rw [expand4_shift,clMul_shift,xor_mod]
 have hd: 2^(T7 m) ∣ 2^(4*(μ m 4+1))*clMul 18200 (expand4 (P7 a)):=
   (pow_dvd 2 byO).trans (dvd_mul_right ..)
 rw [dvd_zero hd,xor_zero]

theorem familySeed_unbounded (m a B:N): ∃ t,B<CL7^[t] (familySeed m a):=by
 let p:=μ m 4+2
 let z:=7 ^^^ (2^(p+2)*P7 (adjacent a))
 have hz: modP z=(false,false):=by
   have he: z=P7 (1 ^^^ (2^(p+2)*adjacent a)):=by
     rw [clMul_xor_right,P_shift,show P7 1=7 by decide +kernel]
   rw [he,modP_clMul_seven]
 have ho: z%2=1:=by
   dsimp only [z]
   rw [mod_two_xor,pow_succ',mul_assoc,show 2*(2^(p+1)*P7 (adjacent a))%2=0 by om]
   decide
 have hnext: δ z=continuation m 4 (mixTail a):=by
   have he: 2^(p+2)*P7 (adjacent a)=4*(2^p*P7 (adjacent a)):=by
     rw [pow_add]; ring
   dsimp only [z]
   rw [he,step_split,ite_eq_right (by decide: 7%4≠0),P_shift]
   rw [show δ 7=4 by decide +kernel]
   rfl
 have hinj:=root_inj hz ho
 have hi: Injective (fun j:N => δ^[j] (bw (pack (proj (fam m a))))):=by
   intro i j he
   change δ^[i] _=δ^[j] _ at he
   rw [family_word,←hnext,←iter_succ,←iter_succ] at he
   exact Nat.succ.inj (hinj he)
 obtain ⟨t,ht⟩:=lift_ge (fam m a) hi B
 exact ⟨t+3,by rwa [iter_add,family_reaches]⟩

private lemma elapsed_shorts (x: State × N) (i:N):
   elapsed x i+4*σ i (bw (pack (proj x)))=8*i:=by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [elapsed,shorts_add,digitShorts,digitShorts,add_zero,←lift_end]
   have he:=(beta_test (pack (proj (step3^[i] x)))).trans (fast_test_proj _)
   rw [dvd_mod] at he
   rcases step_length (step3^[i] x) with hh | hh
   · rw [ite_eq_left (he.mpr hh)]; om
   · rw [ite_eq_right (fun hz => by have:=he.mp hz; om)]; om

private lemma family_at (m a:N):
   CL7^[T7 m] (familySeed m a)=lift (step3^[m] (fam m a)):=by
 have he:=elapsed_shorts (fam m a) m
 rw [family_word] at he
 have hhist:=continuation_history m 4 (mixTail a)
 have hs:=hist_count m _ _ (fun j hj => hhist j hj.le)
 have hcount:=shorts4 m
 have ht:=fast_time m
 rw [show T7 m=elapsed (fam m a) m+3 by om,
   iter_add,family_reaches,lift_time]

/-- Raw length of the following 11t blocks. -/
def familyWindow (m t a:N):=elapsed (step3^[m] (fam m a)) (11*t)

private def windowShorts (m t a:N):=
 σ (11*t) (δ^[m] (continuation m 4 (mixTail a)))

private lemma low_raw_window {m t a:N}
   (h: 20*oddCount CL7 (CL7^[T7 m] (familySeed m a)) (familyWindow m t a) <
     11*familyWindow m t a): windowShorts m t a≤2*t:=by
 rw [family_at] at h
 let x:=step3^[m] (fam m a)
 have ht:=elapsed_shorts x (11*t)
 change elapsed x (11*t)+4*σ (11*t)
   (bw (pack (proj (step3^[m] (fam m a)))))=_ at ht
 rw [lift_end,family_word] at ht
 have ho:=odds_elapsed x (11*t)
 have hoff: stateOffset x.1≤1:=by cases x.1 <;> decide
 change 20*oddCount CL7 (lift x) (elapsed x (11*t))<11*elapsed x (11*t) at h
 unfold windowShorts; om

private lemma reindex (m n:N) (f:N → N)
   (hf: ∀ a b:N,a%2^(2*n)=b%2^(2*n) → f a=f b):
   cube (2*n) (fun a => f (δ^[m] (continuation m 4 (mixTail a)))) =
   cube (2*n) (fun a => f (δ^[m] (continuation m 4 a))):=by
 let k:=2*n
 let score:=fun a => f (δ^[m] (continuation m 4 a))
 have hcomp (a b:N) (hab: a%2^k=b%2^k): score a=score b:=by
   have he: ((P7)^[m] a)%2^k=((P7)^[m] b)%2^k:=by
     rw [←low_eq,←Pn_xor]
     exact (map_dvd _ (Pn_two m) (Pn_mod2 m) k _).mpr
       ((low_eq k _ _).mpr hab)
   apply hf
   unfold continuation
   rw [move_tail m 4 2 a byD,move_tail m 4 2 b byD,
     xor_mod,xor_mod,ModEq.mul_left (2^2) he]
 have hs:=cube_permute k 0 mixTail
   (fun a b => by simp only [mixTail,adj_xor,Pn_xor])
   (fun a => by simp only [mixTail,adj_two,Pn_two])
   (fun a => by simp only [mixTail,Pn_mod2,adj_mod2]) score hcomp
 simp only [zero_xor] at hs
 exact hs

private lemma family_le (m t slack:N) (P:N → Prop) [DecidablePred P]
   (hP: ∀ a,P a → windowShorts m t a≤2*t+slack):
   4^t*((range (2^(2*(11*t)))).filter P).card ≤
     (2^slack*12)*3^t*4^(11*t):=by
 let n:=11*t
 let k:=2*n
 let score:=fun a => if σ n (δ^[m] (continuation m 4 a))≤2*t+slack then 1 else 0
 have hs: cube k (fun a => score (mixTail a))=cube k score:=by
   apply reindex m n (fun v => if σ n v≤2*t+slack then 1 else 0)
   intro a b hab
   rw [shorts_mod le_rfl hab]
 have hcard: cube k score=thinCompletions m t slack:=by
   unfold cube thinCompletions
   rw [card_eq_sum_ones,sum_filter]
 refine (mul_le_left (4^t) ?_).trans (thin_completion_bound m t slack)
 rw [←hcard,←hs,card_eq_sum_ones,sum_filter]
 apply sum_le_sum
 intro a _
 dsimp only [score]
 split_ifs with h hs' hs' <;> first | om | exact (hs' (hP a h)).elim

theorem family_low_density_bound (m t:N):
   let bad:=(range (2^(2*(11*t)))).filter fun a =>
     20*oddCount CL7 (CL7^[T7 m] (familySeed m a)) (familyWindow m t a) <
       11*familyWindow m t a
   4^t*bad.card≤12*3^t*4^(11*t):=by
 exact family_le m t 0 _ (fun _ h => low_raw_window h)

/-- Test all prefixes in eleven blocks. -/
def badGroup (t a:N): Prop:=
 ∃ j:Fin 11,∃ r:Fin 8,
   let i:=11*t+j.val
   let x:=fam 0 a
   let k:=3+elapsed x i+r.val
   r.val<len3 (step3^[i] x) ∧ 20*oddCount CL7 (familySeed 0 a) k<11*k

private instance (t a:N): Decidable (badGroup t a):=by unfold badGroup; infer_instance

private lemma shorts_mono (n j v:N): σ n v≤σ (n+j) v:=by
 rw [shorts_add]; exact Nat.le_add_right ..

private lemma partial_gain (s: State) (a j:N) (hj: j<len3 (s,a)):
   j≤1+2*stateOffset s+2*oddCount CL7 (lift (s,a)) j ∧
   2*stateOffset s+2*oddCount CL7 (lift (s,a)) j≤j+4:=by
 have hj8: j<8:=by have:=step_length (s,a); om
 rw [lift_count s a j hj8.le]
 let d:Fin 4:=⟨a%4,mod_lt _ byD⟩
 have hl: len3 (s,a)=len3 (s,d.val):=by
   dsimp only [d]; cases s <;> simp [len3,mod_dvd]
 have hc (u: State) (b:Fin 4): ∀ t:Fin 8,t.val<len3 (u,b.val) →
     t.val≤1+2*stateOffset u+2*oddCount CL7 (lift (u,b.val)) t.val ∧
     2*stateOffset u+2*oddCount CL7 (lift (u,b.val)) t.val≤t.val+4:=by
   cases u <;> revert b <;> decide +kernel
 exact hc s d ⟨j,hj8⟩ (hl ▸ hj)

private lemma bad_thin {t a:N} (h: badGroup t a):
   windowShorts 0 t a≤2*t+2:=by
 obtain ⟨j,r,hrange,hh⟩:=h
 let x:=fam 0 a
 let i:=11*t+j.val
 let v:=bw (pack (proj x))
 change 20*oddCount CL7 (familySeed 0 a) (3+elapsed x i+r.val)<11*(3+elapsed x i+r.val) at hh
 rw [count_add,count_add,family_reaches] at hh
 have hthree: oddCount CL7 (familySeed 0 a) 3=2:=
   (affine_count 3 (71,18200) (expand4 (seedTail 0 a)) byK).trans byK
 have ht: elapsed x i+4*σ i v=8*i:=elapsed_shorts x i
 have ho:=odds_elapsed x i
 have hz: stateOffset x.1=0:=rfl
 have hmono: σ (11*t) v≤σ i v:=shorts_mono _ j.val _
 have hv: v=continuation 0 4 (mixTail a):=family_word 0 a
 change σ (11*t) (continuation 0 4 (mixTail a))≤_
 rw [←hv]
 have hj:=j.isLt
 have hr:=r.isLt
 have hstart: CL7^[3+elapsed x i] (familySeed 0 a)=lift (step3^[i] x):=by
   rw [add_comm,iter_add,family_reaches]
   exact lift_time x i
 have hphase:=(partial_gain (step3^[i] x).1 (step3^[i] x).2 r.val hrange).1
 change r.val≤1+2*stateOffset (step3^[i] x).1+2*oddCount CL7 (lift (step3^[i] x)) r.val at hphase
 rw [hstart] at hh
 change 20*(oddCount CL7 (familySeed 0 a) 3+oddCount CL7 (lift x) (elapsed x i)+_)<_ at hh
 dsimp only [i] at *; om

/-- An exponentially small exceptional fraction. -/
theorem bad_group_bound (t:N):
   4^t*((range (4^(11*t))).filter (badGroup t)).card≤48*3^t*4^(11*t):=by
 conv_lhs => rw [show (4:N)^(11*t)=2^(2*(11*t)) by rw [pow_mul (2:N) 2 (11*t)]; rfl]
 exact family_le 0 t 2 _ (fun _ h => bad_thin h)

/-- The distinguished parameter must eventually avoid all bad groups. -/
theorem density_iff_zero_avoids_bad_groups :
   S0102 ↔ ∃ T:N,∀ t≥T,¬ badGroup t 0:=by
 have hx: fam 0 0=(.s0,1):=by
   simp [fam,seedTail,clMul_zero_right]
 have ht (i:N): 3+elapsed (.s0,1) i=T7 i:=by
   induction i with
   | zero => rfl
   | succ i ih => rw [elapsed,blockTime,←add_assoc,ih]; rfl
 constructor
 · rintro ⟨K,hK⟩
   refine ⟨K,fun t hT hh => ?_⟩
   obtain ⟨j,r,_,h⟩:=hh
   simp only [hx,ht,familySeed_zero] at h
   have hb:=time_ge (11*t+j.val)
   exact (not_lt.mpr (hK _ byO)) h
 · rintro ⟨T,hT⟩
   refine ⟨T7 (11*T),fun k hk => ?_⟩
   obtain ⟨i,hge,hi,hj⟩:=locate_after hk
   rw [blockTime] at hj
   have hs:=step_length (B7 i)
   by_contra! hfail
   apply hT (i/11) byO
   refine ⟨⟨i%11,byO⟩,⟨k-T7 i,byO⟩,?_⟩
   simp only [hx,ht,familySeed_zero,show 11*(i/11)+i%11=i by om]
   change k-T7 i<len3 (B7 i) ∧ _
   rw [show T7 i+(k-T7 i)=k by om]
   exact ⟨byO,hfail⟩

/-! Exact joint law of waiting times in the finite cylinders. -/

def matchesFlags:List Bool → N → Bool
 | [],_ => true
 | b::l,v => (decide (v%4=0) == b) && matchesFlags l (δ v)

def flagValue (l:List Bool) (v:N):N:=if matchesFlags l v then 1 else 0

private lemma flags_mod (l:List Bool) (a b:N)
   (hm: a%2^(2*l.length)=b%2^(2*l.length)): flagValue l a=flagValue l b:=by
 have hist (l:List Bool) (u v:N)
     (h: ∀ j<l.length,(δ^[j] u)%4=(δ^[j] v)%4):
     matchesFlags l u=matchesFlags l v:=by
   induction l generalizing u v with
   | nil => rfl
   | cons c l ih =>
     have h₀:=h 0 (by simp)
     change u%4=v%4 at h₀
     simp only [matchesFlags,h₀]
     rw [ih (δ u) (δ v) (fun j hj => ?_)]
     simpa only [←iter_succ] using h (j+1) (by simpa using hj)
 cases l with
 | nil => rfl
 | cons c l =>
   have hb:=cost_eq l.length a
   have hp:=(digit_prefix_iff l.length a b).mpr (ModEq.of_dvd
     (pow_dvd 2 (by simp only [List.length_cons]; om :
       μ l.length a+2≤2*(c::l).length)) hm)
   unfold flagValue
   rw [hist _ _ _ (fun j hj => hp j (by simpa using hj))]

private def flagMass:Bool → List Bool → N
 | _,[] => 1
 | b,c::l => (if b then 2 else if c then 1 else 3)*flagMass c l

private lemma flagSum (b:Bool) (l:List Bool) (d:N) (hd: d<4):
   fiber (b::l).length d (flagValue (b::l)) =
     if decide (d%4=0)=b then 4*flagMass b l else 0:=by
 have hstep (a:N): flagValue (b::l) (4*a+d) =
     if decide (d%4=0)=b then flagValue l (δ (4*a+d)) else 0:=by
   have hm: (4*a+d)%4=d%4:=byO
   simp only [flagValue,matchesFlags,hm]
   by_cases h: decide (d%4=0)=b <;> simp [h]
 by_cases h: decide (d%4=0)=b
 · rw [ite_eq_left h]
   have he: fiber (b::l).length d (flagValue (b::l)) =
       fiber (l.length+1) d (fun v => flagValue l (δ v)):=by
     unfold fiber
     simp_rw [hstep,ite_eq_left h]; rfl
   rw [he]; clear hstep he
   cases l with
   | nil => simp [fiber,cube,flagValue,matchesFlags,flagMass]
   | cons c l =>
     have hrec:=flagSum c l
     by_cases hz: d=0
     · subst d
       rw [sum_short _ _ (flags_mod _),hrec 0 byD,hrec 2 byD]
       cases b <;> cases c <;> simp_all [flagMass] <;> om
     · rw [sum_long _ d byO hd _ (flags_mod _),hrec 0 byD,
         hrec 1 byD,hrec 2 byD,hrec 3 byD]
       have hd': d%4≠0:=byO
       cases b <;> cases c <;> simp_all [flagMass]
       om
 · rw [ite_eq_right h]
   unfold fiber cube
   apply sum_eq_zero
   intro a _
   rw [hstep,ite_eq_right h]

/-- Long runs before successive short blocks. -/
def gapFlags:List N → List Bool
 | [] => []
 | k::ks => List.replicate k false ++ true :: gapFlags ks

private lemma gapMass (ks:List N):
   flagMass true (gapFlags ks)=(ks.map fun k => 2*3^(k-1)).prod:=by
 have hl (k:N) (l:List Bool):
     flagMass false (List.replicate k false ++ true::l)=3^k*flagMass true l:=by
   induction k with
   | zero => simp [flagMass]
   | succ k ih =>
     rw [List.replicate_succ,List.cons_append,flagMass,ih,pow_succ']; simp [mul_assoc]
 induction ks with
 | nil => rfl
 | cons k ks ih =>
   cases k with
   | zero => simp [gapFlags,flagMass,ih]
   | succ k =>
     simp only [gapFlags,List.replicate_succ,List.cons_append,flagMass,↓reduceIte,
       hl,ih,List.map_cons,List.prod_cons,Nat.add_sub_cancel]
     ring

/-- Finite waiting-time probabilities factor after a known short block. -/
theorem return_pattern_mass (r:N) (ks:List N):
   let m:=τ r
   let l:=true :: gapFlags ks
   (∑ a ∈ range (4^l.length),flagValue l
     (δ^[m] (continuation m 4 a)))=4*(ks.map fun k => 2*3^(k-1)).prod:=by
 let m:=τ r
 let l:=true :: gapFlags ks
 have hh:=(hit_exact r).1
 have hfast:=(U_test m).mpr (hh ▸ (H7 r).property)
 have hz:=(beta_test _).mpr hfast
 change 4 ∣ β m at hz
 rw [dvd_mod,orbit4] at hz
 have ha:=cont_sum m l.length 4 (flagValue l) (flags_mod l)
 rw [hz] at ha
 change (∑ a ∈ range (4^l.length),flagValue l (δ^[m] (continuation m 4 a)))=_
 rw [show (4:N)^l.length=2^(2*l.length) by rw [pow_mul]; rfl]
 change cube (2*l.length) _=4*(ks.map fun k => 2*3^(k-1)).prod
 rw [ha,flagSum true (gapFlags ks) 0 byD,ite_eq_left byD,gapMass]

theorem family_return_pattern_mass (r:N) (ks:List N):
   let m:=τ r
   let l:=true :: gapFlags ks
   (∑ a ∈ range (4^l.length),flagValue l
     (bw (pack (proj (step3^[m] (fam m a)))))) =
     4*(ks.map fun k => 2*3^(k-1)).prod:=by
 let m:=τ r
 let l:=true :: gapFlags ks
 have hp: (4:N)^l.length=2^(2*l.length):=by rw [pow_mul (2:N) 2 l.length]; rfl
 have h:=return_pattern_mass r ks
 change (∑ a ∈ range (4^l.length),flagValue l (δ^[m] (continuation m 4 a)))=_ at h
 change (∑ a ∈ range (4^l.length),flagValue l
   (bw (pack (proj (step3^[m] (fam m a))))))=_
 simp_rw [lift_end,family_word]
 rw [hp] at h ⊢
 exact (reindex m l.length (flagValue l) (flags_mod l)).trans h

theorem family_history_iff (m n a:N):
   (∀ j≤m+n,(δ^[j] 4)%4 =
     (δ^[j] (bw (pack (proj (fam m a)))))%4) ↔
   2^(μ n (β m)) ∣ a:=by
 rw [family_word,digit_prefix_iff,←low_eq,continuation,
   ←xor_assoc,xor_self7,zero_xor,cost_add,orbit4,
   show μ m 4+μ n (δ^[m] 4)+2 =
     (μ m 4+2)+μ n (δ^[m] 4) by om,
   pow_add,Nat.mul_dvd_mul_iff_left byP]
 exact map_dvd mixTail
   (fun a => by simp only [mixTail,adj_two,Pn_two])
   (fun a => by simp only [mixTail,Pn_mod2,adj_mod2]) _ _

private lemma multiples (h s:N):
   ((range (2^h*2^s)).filter (fun a => 2^h ∣ a)).card=2^s:=by
 have he: (range (2^h*2^s)).filter (fun a => 2^h ∣ a) =
     (range (2^s)).image (fun a => 2^h*a):=by
   ext a
   simp only [mem_filter,mem_range,mem_image]
   constructor
   · rintro ⟨hlt,k,rfl⟩
     exact ⟨k,Nat.lt_of_mul_lt_mul_left hlt,rfl⟩
   · rintro ⟨k,hk,rfl⟩
     exact ⟨Nat.mul_lt_mul_of_pos_left hk byP,dvd_mul_right ..⟩
 rw [he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left byP h),
   card_range]

/-- Each short doubles the number of exact copies. -/
theorem family_history_count (m n:N):
   ((range (4^n)).filter (fun a => ∀ j:Fin (m+n+1),(δ^[j.val] 4)%4 =
     (δ^[j.val] (bw (pack (proj (fam m a)))))%4)).card =
   2^(σ n (β m)):=by
 have hf: ((range (4^n)).filter (fun a => ∀ j:Fin (m+n+1),(δ^[j.val] 4)%4 =
     (δ^[j.val] (bw (pack (proj (fam m a)))))%4)) =
     (range (4^n)).filter (fun a => 2^(μ n (β m)) ∣ a):=by
   apply filter_congr
   intro a _
   rw [←family_history_iff]
   exact ⟨fun h j hj => h ⟨j,byO⟩,fun h j => h j.val (by have:=j.isLt; om)⟩
 have h:=cost_eq n (β m)
 have he: (4:N)^n=2^(μ n (β m))*2^(σ n (β m)):=by
   rw [←pow_add,show μ n (β m)+σ n (β m)=2*n by om,
     pow_mul]
   rfl
 rw [hf,he,multiples]

/-- Each completed short adds four to the surplus. -/
theorem prefix_surplus_ge_four_shorts (i j:N) (hj: j<len3 (B7 i)):
   T7 i+j+4*F i≤2*O (T7 i+j):=by
 have hp:=(partial_gain (B7 i).1 (B7 i).2 j hj).1
 have ht:=fast_time i
 rw [count_add,odd_identity,reaches_block]
 change j≤1+2*stateOffset (B7 i).1+2*oddCount CL7 (lift (B7 i)) j at hp
 om

/-- Two zero bits for n steps detect 2n initial zeros. -/
theorem linear_zero_trace_iff (n w:N):
   (∀ j<n,(Λ^[j] w)%4=0) ↔ 2^(2*n) ∣ w:=by
 induction n generalizing w with
 | zero => simp
 | succ n ih =>
   have hs: (∀ j<n+1,(Λ^[j] w)%4=0) ↔
       w%4=0 ∧ ∀ j<n,(Λ^[j] (Λ w))%4=0:=by
     constructor
     · intro h
       exact ⟨h 0 byO,fun j hj => iter_succ Λ j w ▸ h (j+1) byO⟩
     · rintro ⟨h,k⟩ (_|j) hj
       · exact h
       · rw [iter_succ]; exact k j byO
   rw [hs,ih,show 2*(n+1)=2+2*n by om,pow_add]
   by_cases h: w%4=0
   · obtain ⟨a,rfl⟩:=Nat.dvd_of_mod_eq_zero h
     rw [lin4,map_dvd (P7) (clMul_two_mul_right 7) P_parity,
       show (2:N)^2=4 by decide,Nat.mul_dvd_mul_iff_left (by decide: 0<4)]
     simp
   · exact iff_of_false (fun hh => h hh.1) (fun hh =>
       h (dvd_zero ((dvd_mul_right (2^2) _).trans hh)))

private def fourQuiet (w:N): Prop:=∀ d<4,(w >>> d)%4≠3

private lemma shift5 (w d:N) (hd: d≤3):
   ((w%32) >>> d)%4=(w >>> d)%4:=by
 interval_cases d <;> simp [shr_div] <;> om

private lemma lin5 (w:N): Λ (w%32)%8=Λ w%8:=by
 have hs (d:N) (hd: d≤2): ((w%32) >>> d)%8=(w >>> d)%8:=by
   interval_cases d <;> simp [shr_div] <;> om
 simp only [linear,jump,show (8:N)=2^3 by decide,xor_mod]
 simp only [Nat.reducePow,Nat.reduceAdd]
 rw [hs 1 byD,hs 2 byD,show w%32%8=w%8 by om]

/-- Four quiet columns force alternation after entry. -/
private lemma four_local (w:N) (ha: fourQuiet w) (hb: fourQuiet (Λ w))
   (entry: (w >>> 3)%2=1 ∨ w%8=2 ∨ w%8=5): w%32=10 ∨ w%32=21:=by
 have hcert: ∀ a:Fin 32,
     (∀ d:Fin 4,(a.val >>> d.val)%4≠3) →
     (∀ d:Fin 2,(Λ a.val >>> d.val)%4≠3) →
     ((a.val >>> 3)%2=1 ∨ a.val%8=2 ∨ a.val%8=5) → a.val=10 ∨ a.val=21:=by
   decide +kernel
 apply hcert ⟨w%32,mod_lt _ byD⟩
 · intro d; dsimp only; rw [shift5 w _ (by have:=d.isLt; om)]; exact ha _ d.isLt
 · intro d
   have he:=lin5 w
   have h:=hb d.val (by have:=d.isLt; om)
   have hd: d.val=0 ∨ d.val=1:=by have:=d.isLt; om
   rcases hd with hd|hd <;> simp only [hd,shr_div,Nat.reducePow] at*<;> om
 · dsimp only
   simp only [shr_div,Nat.reducePow] at entry ⊢
   om

private lemma wait_le (r j e:N) (hw: r+j+2≤2^e):
   τ (r+j)≤τ r+j*2^e:=by
 induction j with
 | zero => simp
 | succ j ih =>
   have ha:=((deep_mark_iff (r+j) _).mp rfl).1
   have hb: 2*(H7 (r+j)).val+1<2^((r+j+2)+1):=by
     rw [pow_succ']; om
   have hg:=gap_le (H7 (r+j)) e
     (hb.trans_le (pow2_le (by om: r+j+2+1≤2^e)))
   have hi:=ih byO
   rw [Nat.add_succ,hitTime,Nat.succ_mul]; om

private lemma project_hit (k d:N):
   (H7 (k+1+d)).val >>> d =
   Λ^[τ (k+1+d)-τ k] (2*(H7 k).val+1):=by
 let n:=k+1+d
 have hm: τ (k+1)≤τ n:=hit_lt.monotone (by dsimp only [n]; om)
 have ht:=prefix_transport (τ (k+1)) (τ n-τ (k+1))
 rw [show τ (k+1)+(τ n-τ (k+1))=τ n by om,
   (hit_exact n).1,(hit_exact n).2,(hit_exact (k+1)).1,(hit_exact (k+1)).2,
   show n-(k+1)=d by dsimp only [n]; om] at ht
 change (H7 n).val >>> d =
   Λ^[τ n-τ (k+1)] (Λ^[markGap (H7 k)] (2*(H7 k).val+1)) at ht
 rw [←iter_add] at ht
 have hs: τ (k+1)=τ k+markGap (H7 k):=rfl
 rwa [show τ n-τ (k+1)+markGap (H7 k)=τ n-τ k by om] at ht

private lemma wait_add {v e:N} (hw: v<2^(2^e)) (k m:N):
   Λ^[k*2^e+m] v=Λ^[m] v:=by
 have hh (a:N): Λ^[a*2^e] v=v:=by
   induction a with
   | zero => simp
   | succ a ih => rw [Nat.succ_mul,iter_add,linear_period hw,ih]
 rw [add_comm,iter_add,hh]

def parityWeight:List Bool → N
 | [] => 0
 | b::l => parityWeight l+b.toNat

open Collatz.P.S0102Aux renaming parityWeight → wtParity

/-- Sum of x^i P^(later odd count) over odd positions. -/
def parityTaps:List Bool → N
 | [] => 0
 | false::l => 2*parityTaps l
 | true::l => (P7)^[wtParity l] 1 ^^^ (2*parityTaps l)

def rawWord:N → N → List Bool
 | 0,_ => []
 | n+1,v => decide (v%2=1) :: rawWord n (CL7 v)

private lemma raw_len (n v:N): (rawWord n v).length=n:=by
 induction n generalizing v with
 | zero => rfl
 | succ n ih => simp [rawWord,ih]

theorem rawWord_weight (n v:N): wtParity (rawWord n v)=oddCount CL7 v n:=by
 induction n generalizing v with
 | zero => rfl
 | succ n ih =>
   rw [rawWord,wtParity,ih,show n+1=1+n by om,count_add]
   have hp:=mod_two_eq_zero_or_one v
   rcases hp with hp|hp <;> simp [hp,oddCount,add_comm]

private def parityStep (b:Bool) (v:N):=if b then P7 v ^^^ 1 else v

private lemma step_even_iff (b:Bool) (v:N):
   2 ∣ parityStep b v ↔ b=decide (v%2=1):=by
 rw [dvd_mod]
 have hp:=mod_two_eq_zero_or_one v
 cases b <;> rcases hp with h|h <;> simp [parityStep,mod_two_xor,P_parity,h]

private lemma step_halve (v:N):
   parityStep (decide (v%2=1)) v/2=CL7 v:=by
 rcases mod_two_eq_zero_or_one v with h|h <;> simp [parityStep,CL7,h,clMul_seven]

private lemma taps_cons (b:Bool) (l:List Bool) (v:N):
   (P7)^[wtParity (b::l)] v ^^^ parityTaps (b::l) =
   (P7)^[wtParity l] (parityStep b v) ^^^ (2*parityTaps l):=by
 cases b
 · rfl
 · simp only [wtParity,Bool.toNat_true,iter_succ,
     parityTaps,parityStep,↓reduceIte,Pn_xor,xor_assoc]

private lemma taps_parity (b:Bool) (l:List Bool) (v:N):
   2 ∣ ((P7)^[wtParity (b::l)] v ^^^ parityTaps (b::l)) ↔ b=decide (v%2=1):=by
 rw [taps_cons,←step_even_iff,dvd_mod,dvd_mod,
   mod_two_xor,Pn_mod2]
 have:=mod_two_eq_zero_or_one (parityStep b v)
 rcases this with h|h <;> simp [h]

/-- Test the parity history modulo x^length. -/
theorem parity_certificate_iff (l:List Bool) (v:N):
   l=rawWord l.length v ↔
   (P7)^[wtParity l] v%2^l.length=parityTaps l%2^l.length:=by
 rw [←low_eq]
 induction l generalizing v with
 | nil => simp [rawWord]
 | cons b l ih =>
   simp only [List.length_cons,rawWord,List.cons.injEq,pow_succ' 2 l.length]
   by_cases hb: b=decide (v%2=1)
   · obtain ⟨a,ha⟩:=(step_even_iff b v).mpr hb
     have hv: CL7 v=a:=by rw [←step_halve,←hb,ha]; om
     rw [taps_cons,ha,Pn_two,←two_mul_xor,
       Nat.mul_dvd_mul_iff_left (by decide: 0<2),hv,ih]
     simp [hb]
   · refine iff_of_false (fun h => hb h.1) (fun h => hb ((taps_parity b l v).mp ?_))
     exact (dvd_mul_right 2 _).trans h

private lemma parityWeight_append (a b:List Bool):
   wtParity (a++b)=wtParity a+wtParity b:=by
 induction a with
 | nil => simp [wtParity]
 | cons c a ih => simp only [List.cons_append,wtParity,ih]; om

theorem parityTaps_append (a b:List Bool):
   parityTaps (a++b) =
   (P7)^[wtParity b] (parityTaps a) ^^^ (2^a.length*parityTaps b):=by
 induction a with
 | nil =>
   have hz: ∀ j,(P7)^[j] 0=0:=by
     intro j; induction j with
     | zero => rfl
     | succ j ih => rw [iter_succ',ih,clMul_zero_right]
   simp [parityTaps,hz]
 | cons c a ih =>
   cases c
   · simp only [List.cons_append,parityTaps,ih,List.length_cons,pow_succ',
       Pn_two,two_mul_xor,mul_assoc]
   · simp only [List.cons_append,parityTaps,ih,List.length_cons,pow_succ',
       Pn_xor,Pn_two,two_mul_xor,mul_assoc,xor_assoc]
     rw [parityWeight_append,add_comm (wtParity a),iter_add]

theorem density_iff_no_bad_certificate :
   S0102 ↔ ∃ K:N,∀ l:List Bool,K≤l.length →
     20*wtParity l<11*l.length →
     (P7)^[wtParity l] 71%2^l.length≠parityTaps l%2^l.length:=by
 constructor
 · rintro ⟨K,hK⟩
   refine ⟨K,fun l hlen hbad heq => ?_⟩
   have hw:=congrArg wtParity ((parity_certificate_iff l 71).mpr heq)
   rw [rawWord_weight] at hw
   have:=hK l.length hlen; om
 · rintro ⟨K,hK⟩
   refine ⟨K,fun k hk => ?_⟩
   by_contra! h
   let l:=rawWord k 71
   have hl: l.length=k:=raw_len k 71
   apply hK l byO (by rw [hl]; exact (rawWord_weight k 71) ▸ h)
   apply (parity_certificate_iff l 71).mp; rw [hl]

private lemma gain_at (i k:N) (hi: T7 i≤k) (hj: k<T7 (i+1)):
   k+4*F i≤2*O k ∧
   2*O k≤k+4*F i+5:=by
 rw [blockTime] at hj
 let j:=k-T7 i
 have hstep: j<len3 (B7 i):=by dsimp [j]; om
 have htime: T7 i+j=k:=by dsimp [j]; om
 have hl:=prefix_surplus_ge_four_shorts i j hstep
 rw [htime] at hl
 refine ⟨hl,?_⟩
 have hp:=(partial_gain (B7 i).1 (B7 i).2 j hstep).2
 change 2*stateOffset (B7 i).1+2*oddCount CL7 (lift (B7 i)) j≤j+4 at hp
 have ht:=fast_time i
 rw [←htime,count_add,odd_identity,reaches_block]
 om

private lemma raw_half {k:N} (h: 3≤k): k≤2*O k:=by
 obtain ⟨i,hi,hj⟩:=locate_block h
 have:=(gain_at i k hi hj).1
 om

/-- A prefix reserve pays for later raw steps. -/
theorem density_from_accumulated_count {n k:N} (hstart: T7 n≤k)
   (hbudget: k+60≤40*F n): 11*k≤20*O k:=by
 obtain ⟨i,hni,hi,hj⟩:=locate_after hstart
 have:=F_mono hni
 have:=(gain_at i k hi hj).1
 om

/-- The odd surplus drops by at most five after time three. -/
theorem raw_surplus_drawdown {j k:N} (hj: 3≤j) (hjk: j≤k):
   2*O j+k≤2*O k+j+5:=by
 obtain ⟨a,ha,hb⟩:=locate_block hj
 obtain ⟨b,hle,hc,hd⟩:=locate_after (ha.trans hjk)
 have:=(gain_at a j ha hb).2
 have:=(gain_at b k hc hd).1
 have:=F_mono hle
 om

/-- The bound five is attained between prefix lengths 21 and 30. -/
theorem raw_surplus_drawdown_sharp :
   2*O 21+30=2*O 30+21+5:=byK

private lemma O_interval {a b:N} (hab: a≤b):
   O a≤O b ∧
   O b+a≤O a+b:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hab
 induction d with
 | zero => simp
 | succ d ih =>
   rw [←add_assoc,oddCount]
   have:=mod_lt (CL7^[a+d] 71) (by decide: 0<2)
   om

private lemma odd_le (k:N): O k≤k:=by
 simpa [oddCount] using (O_interval (nat0_le k)).2

private lemma cover_cert {l:List Bool} {m k:N}
   (hm: wtParity l=m) (hshort: 11*l.length+55≤19*m)
   (hcert: (P7)^[m] 71%2^l.length=parityTaps l%2^l.length)
   (hl: m≤O k) (hh: 2*O k≤3*m):
   11*k≤20*O k:=by
 have heq:=(parity_certificate_iff l 71).mpr (hm ▸ hcert)
 have ho:=congrArg wtParity heq
 rw [rawWord_weight,hm] at ho
 by_cases h: k≤l.length
 · om
 have hinit: 3≤l.length:=by
   have:=odd_le l.length; om
 have:=raw_surplus_drawdown hinit (by om: l.length≤k)
 om

private def seedTaps (v:N):=v ^^^ (2^1*v) ^^^ (2^2*v) ^^^ (2^6*v)

private lemma seedTaps_iter (m:N):
   (P7)^[m] 71=seedTaps ((P7)^[m] 1):=by
 conv_lhs => rw [show (71:N)=seedTaps 1 by decide]
 simp only [seedTaps,Pn_xor,Pn_shift]

private lemma seedTaps_xor (u v:N):
   seedTaps (u ^^^ v)=seedTaps u ^^^ seedTaps v:=by
 simp only [seedTaps,scale_xor]
 ac_rfl

private lemma seedTaps_shift (t:N): seedTaps (2^t)=2^t*71:=by
 conv_rhs => rw [show (71:N)=seedTaps 1 by decide]
 simp only [seedTaps,scale_xor,mul_one]
 ac_rfl

private lemma discard_high {h s a b:N} (hs: h≤s):
   (a ^^^ (2^s*b))%2^h=a%2^h:=by
 rw [xor_mod,dvd_zero ((pow_dvd 2 hs).trans
   (dvd_mul_right ..)),xor_zero]

theorem density_of_sparse_parity_certificates
   (h: ∃ E:N,∀ e≥E, let q:=(2:N)^e
     (∃ l:List Bool,wtParity l=2*q ∧ 11*l.length+55≤19*(2*q) ∧
       parityTaps l%2^l.length=(71 ^^^ (2^(2*q)*71))%2^l.length) ∧
     (∃ l:List Bool,wtParity l=3*q ∧ 11*l.length+55≤19*(3*q) ∧
       parityTaps l%2^l.length =
         (71 ^^^ (2^q*71) ^^^ (2^(3*q)*71) ^^^ (2^(5*q)*71))%2^l.length)):
   S0102:=by
 obtain ⟨E,hE⟩:=h
 refine ⟨4*2^E+3,fun k hk => ?_⟩
 let m:=O k
 have hl: k≤2*m:=raw_half byO
 obtain ⟨_|e,he,hlow,hhigh⟩:=dyad (show 2^(E+1)≤m by rw [pow_succ']; om)
 · om
 let q:=(2:N)^e
 have hp: 2^(e+1)=2*q:=pow_succ' 2 e
 rw [hp] at hlow
 rw [pow_succ' 2 (e+1),hp] at hhigh
 obtain ⟨hw₂,hw₃⟩:=hE e byO
 by_cases hcase: m<3*q
 · obtain ⟨l,hwt,hlen,hw⟩:=hw₂
   apply cover_cert hwt hlen _ hlow (by change 2*m≤_; om)
   rw [←hp,Pn_dyad,hp,discard_high (by om: l.length≤2*(2*q))]
   exact hw.symm
 · obtain ⟨l,hwt,hlen,hw⟩:=hw₃
   apply cover_cert hwt hlen _ (by change _≤m; om) (by change 2*m≤_; om)
   rw [seedTaps_iter,Pn_triad]
   simp only [seedTaps_xor,seedTaps_shift,show seedTaps 1=71 by decide]
   rw [discard_high (by om: l.length≤6*q)]
   exact hw.symm

/-! Cancel the lowest monomial after each multiplication by P. -/

/-- Zero by convention at zero. -/
def lowIndex (v:N):N:=
 if h: v=0 ∨ v%2=1 then 0 else lowIndex (v/2)+1
termination_by v
decreasing_by apply Nat.div_lt_self <;> om

private lemma low_shift (s v:N) (hv: v≠0):
   lowIndex (2^s*v)=s+lowIndex v:=by
 induction s with
 | zero => simp
 | succ s ih =>
   rw [pow_succ',mul_assoc,lowIndex,
     dite_eq_right (show ¬(2*(2^s*v)=0 ∨ 2*(2^s*v)%2=1) by
       have: 0<2^s*v:=Nat.mul_pos byP (Nat.pos_of_ne_zero hv); om),
     show 2*(2^s*v)/2=2^s*v by om,ih]
   om

def cancelLowest (v:N):=P7 v ^^^ 2^(lowIndex v)

private lemma nonzero_raw (k:N): CL7^[k] 71≠0:=by
 induction k with
 | zero => decide
 | succ k ih =>
   rw [iter_succ']
   let v:=CL7^[k] 71
   change CL7 v≠0
   change v≠0 at ih
   unfold CL7
   split <;> rename_i h
   · om
   · rw [←clMul_seven]
     have hn: P7 v ^^^ 1≠0:=by
       intro hz
       have hm:=modP_clMul_seven v
       rw [xor_eq_zero_iff.mp hz] at hm
       rw [modP_one] at hm; contradiction
     have hp:=P_parity v
     have he: (P7 v ^^^ 1)%2=0:=by rw [mod_two_xor]; split_ifs <;> om
     om

/-- Even steps leave the residual polynomial unchanged. -/
theorem cancellation_orbit (k:N):
   cancelLowest^[O k] 71=2^k*CL7^[k] 71:=by
 induction k with
 | zero => rfl
 | succ k ih =>
   let v:=CL7^[k] 71
   have hv:=nonzero_raw k
   change cancelLowest^[O k] 71=2^k*v at ih
   rw [oddCount,iter_succ' CL7,pow_succ]
   change cancelLowest^[O k+v%2] 71=2^k*2*CL7 v
   rcases mod_two_eq_zero_or_one v with he|ho
   · rw [he,add_zero,ih,CL7,ite_eq_left he,mul_assoc,
       show 2*(v/2)=v by om]
   · have hlo: lowIndex v=0:=by rw [lowIndex,dite_eq_left (Or.inr ho)]
     have hp: (P7 v ^^^ 1)%2=0:=by rw [mod_two_xor,P_parity,ho]; decide
     rw [ho,iter_succ',ih,cancelLowest,P_shift,
       low_shift k v hv,hlo,add_zero,CL7,ite_eq_right byO,←clMul_seven,mul_assoc,
       show 2*((P7 v ^^^ 1)/2)=P7 v ^^^ 1 by om,scale_xor,mul_one]

private lemma rank_hit (m:N):
   ∃ k≥m,O k=m ∧ (CL7^[k] 71)%2=1:=by
 have hex: ∃ k,m<O (k+1):=⟨2*m+2,by
   have:=raw_half (show 3≤2*m+2+1 by om)
   om⟩
 let k:=Nat.find hex
 have h₁: m<O k+(CL7^[k] 71)%2:=Nat.find_spec hex
 have h₂: O k≤m:=by
   by_cases hz: k=0
   · rw [hz]; exact nat0_le _
   · have hh:=Nat.find_min hex (show k-1<Nat.find hex by change k-1<k; om)
     rwa [show k-1+1=k by om,not_lt] at hh
 have h₄:=odd_le k
 have:=mod_two_eq_zero_or_one (CL7^[k] 71)
 exact ⟨k,byO,byO,byO⟩

/-- The lowest bit gives the zero-based odd time. -/
theorem lowest_is_odd_time (m:N):
   let k:=lowIndex (cancelLowest^[m] 71)
   m≤k ∧ O k=m ∧ (CL7^[k] 71)%2=1:=by
 obtain ⟨k,hk,ho,hb⟩:=rank_hit m
 have h:=cancellation_orbit k
 rw [ho] at h
 have hz: lowIndex (CL7^[k] 71)=0:=by rw [lowIndex,dite_eq_left (Or.inr hb)]
 dsimp only
 rw [h,low_shift k _ (nonzero_raw k),hz,add_zero]
 exact ⟨hk,ho,hb⟩

theorem density_iff_lowest_bit :
   S0102 ↔ ∃ M:N,∀ m≥M,11*lowIndex (cancelLowest^[m] 71)≤20*m:=by
 constructor
 · rintro ⟨K,hK⟩
   refine ⟨K,fun m hm => ?_⟩
   obtain ⟨hk,ho,_⟩:=lowest_is_odd_time m
   simpa only [ho] using hK _ (hm.trans hk)
 · rintro ⟨M,hM⟩
   refine ⟨2*M+3,fun k hk => ?_⟩
   have:=raw_half (show 3≤k by om)
   have hclock:=hM (O k) byO
   rw [cancellation_orbit,low_shift k _ (nonzero_raw k)] at hclock
   om

theorem density_of_sparse_low_bits
   (h: ∃ E:N,∀ e≥E, let q:=(2:N)^e
     11*lowIndex (cancelLowest^[2*q] 71)+55≤19*(2*q) ∧
     11*lowIndex (cancelLowest^[3*q] 71)+55≤19*(3*q)): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply density_of_sparse_parity_certificates
 refine ⟨E,fun e he => ?_⟩
 let q:=(2:N)^e
 have make (m:N) (ht: 11*lowIndex (cancelLowest^[m] 71)+55≤19*m):
     ∃ l:List Bool,wtParity l=m ∧ 11*l.length+55≤19*m ∧
     parityTaps l%2^l.length=(P7)^[m] 71%2^l.length:=by
   let k:=lowIndex (cancelLowest^[m] 71)
   let l:=rawWord k 71
   have hl: l.length=k:=raw_len k 71
   have ho: wtParity l=m:=(rawWord_weight k 71).trans (lowest_is_odd_time m).2.1
   refine ⟨l,ho,by rwa [hl],?_⟩
   rw [←ho]
   exact ((parity_certificate_iff l 71).mp (by rw [hl])).symm
 obtain ⟨h₂,h₃⟩:=hE e he
 constructor
 · obtain ⟨l,hm,hl,hmask⟩:=make (2*q) h₂
   refine ⟨l,hm,hl,?_⟩
   have hp: 2^(e+1)=2*q:=pow_succ' 2 e
   rw [←hp,Pn_dyad,hp,discard_high (by om: l.length≤2*(2*q))] at hmask
   exact hmask
 · obtain ⟨l,hm,hl,hmask⟩:=make (3*q) h₃
   refine ⟨l,hm,hl,?_⟩
   rw [seedTaps_iter,Pn_triad] at hmask
   simp only [seedTaps_xor,seedTaps_shift,show seedTaps 1=71 by decide] at hmask
   rwa [discard_high (by om: l.length≤6*q)] at hmask

/-- One checkpoint per doubling controls drawdown. -/
theorem density_of_dyadic_prefixes
   (h: ∃ E:N,∀ e≥E,∃ j:N,O j=2^e ∧
     13*j+65≤22*2^e): S0102:=by
 obtain ⟨E,hE⟩:=h
 refine ⟨2*2^E+3,fun k hk => ?_⟩
 let m:=O k
 have hl: k≤2*m:=raw_half byO
 have hm: 2^E≤m:=byO
 obtain ⟨e,he,hlo,hhi⟩:=dyad hm
 let q:=(2:N)^e
 have hp: 2^(e+1)=2*q:=pow_succ' 2 e
 rw [hp] at hhi
 obtain ⟨a,ha,hfast⟩:=hE e he
 obtain ⟨b,hb,hnext⟩:=hE (e+1) byO
 change O a=q at ha
 change 13*a+65≤22*q at hfast
 rw [hp] at hb hnext
 have hkb: k≤b:=by
   by_contra! hlt
   have hh:=(O_interval hlt.le).1
   change O b≤m at hh
   om
 have hr:=(O_interval hkb).2
 change O b+k≤m+b at hr
 change 11*k≤20*m
 by_cases hak: a≤k
 · have hh:=odd_le a
   have hd:=raw_surplus_drawdown (by om: 3≤a) hak
   change 2*O a+k≤2*m+a+5 at hd
   by_cases hcut: 13*m≤22*q <;> om
 · om

/-- Only 71 and its q-bit shift contribute at odd rank q. -/
theorem density_of_dyadic_certificates
   (h: ∃ E:N,∀ e≥E, let q:=(2:N)^e
     ∃ l:List Bool,wtParity l=q ∧ 13*l.length+65≤22*q ∧
     parityTaps l%2^l.length=(71 ^^^ (2^q*71))%2^l.length): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply density_of_dyadic_prefixes
 refine ⟨E,fun e he => ?_⟩
 obtain ⟨l,hw,hs,hmask⟩:=hE e he
 have hc:=(parity_certificate_iff l 71).mpr (by
   rw [hw,Pn_dyad,discard_high (by om: l.length≤2*2^e)]
   exact hmask.symm)
 exact ⟨l.length,(rawWord_weight l.length 71).symm.trans ((congrArg wtParity hc).symm.trans hw),hs⟩

theorem density_of_dyadic_low_bits
   (h: ∃ E:N,∀ e≥E, let q:=(2:N)^e
     13*lowIndex (cancelLowest^[q] 71)+65≤22*q): S0102:=by
 obtain ⟨E,hE⟩:=h
 exact density_of_dyadic_prefixes ⟨E,fun e he =>
   ⟨_,(lowest_is_odd_time (2^e)).2.1,hE e he⟩⟩

theorem low_bit_block_time (n:N):
   lowIndex (cancelLowest^[4*n] 71)+4*F n≤8*n+1:=by
 let t:=lowIndex (cancelLowest^[4*n] 71)
 have ho: O t=4*n:=(lowest_is_odd_time (4*n)).2.1
 have hb:=odd_identity n
 have hle: t≤T7 n:=by
   by_contra! h
   have:=(O_interval h.le).1
   om
 have hr:=(O_interval hle).2
 have ht:=fast_time n
 change t+4*F n≤8*n+1
 om

theorem low_bit_from_short_count (n:N) (hf: 4*n+20≤13*F n):
   13*lowIndex (cancelLowest^[4*n] 71)+65≤22*(4*n):=by
 have:=low_bit_block_time n
 om

theorem rawWord_eq_iff_mod (n a b:N):
   rawWord n a=rawWord n b ↔ a%2^n=b%2^n:=by
 let l:=rawWord n a
 have hl: l.length=n:=raw_len n a
 have cert (v:N): l=rawWord n v ↔
     (P7)^[wtParity l] v%2^n=parityTaps l%2^n:=by
   simpa only [hl] using parity_certificate_iff l v
 have ha:=(cert a).mp rfl
 change l=rawWord n b ↔ _
 rw [cert,←ha,←low_eq,←Pn_xor,
   map_dvd _ (Pn_two _) (Pn_mod2 _),low_eq]
 exact eq_comm

private lemma raw_step_width {v n:N} (hv: v<2^n): CL7 v<2^(n+1):=by
 have hq: (2:N)^(n+2)=4*2^n:=by rw [pow_add]; ring
 have hx: v ^^^ (2*v) ^^^ (4*v) ^^^ 1<2^(n+2):=by
   apply xor_lt_two_pow
   · apply xor_lt_two_pow
     · apply xor_lt_two_pow <;> rw [hq] <;> om
     · rw [hq]; om
   · exact Nat.one_lt_two_pow byO
 rw [hq] at hx
 rw [CL7,pow_succ']
 split <;> om

private lemma no_raw_return (p:N) (hp: 0<p): CL7^[p] 71≠71:=by
 intro hc
 let B:=(range p).sup (fun j => CL7^[j] 71)
 have bounded (k:N): CL7^[k] 71≤B:=by
   induction k using Nat.strong_induction_on with
   | ind k ih =>
     by_cases hk: k<p
     · exact le_sup (s:=range p) (f:=fun j => CL7^[j] 71)
         (mem_range.mpr hk)
     · have he: CL7^[k-p] (CL7^[p] 71)=CL7^[k] 71:=by
         rw [←iter_add,Nat.sub_add_cancel byO]
       rw [←he,hc]
       exact ih (k-p) byO
 obtain ⟨k,hk⟩:=Collatz.P.S0018 B
 exact (Nat.not_lt_of_ge (bounded k)) hk

/-- No nonempty raw parity prefix repeats immediately. -/
theorem no_doubled_raw_prefix (p:N) (hp: 0<p):
   rawWord p 71≠rawWord p (CL7^[p] 71):=by
 by_cases hs: p<15
 · have hsmall: ∀ j:Fin 15,0<j.val →
       rawWord j.val 71≠rawWord j.val (CL7^[j.val] 71):=byK
   exact hsmall ⟨p,hs⟩ hp
 · have hw (j:N): CL7^[15+j] 71<2^(15+j):=by
     induction j with
     | zero => decide +kernel
     | succ j ih =>
       rw [←add_assoc,iter_succ']
       exact raw_step_width ih
   have ha: 71<2^p:=lt_of_lt_of_le (by decide: 71<2^7)
     (pow2_le (by om: 7≤p))
   have hb:=hw (p-15)
   rw [show 15+(p-15)=p by om] at hb
   intro he
   have:=(rawWord_eq_iff_mod p 71 _).mp he
   rw [mod_eq_of_lt ha,mod_eq_of_lt hb] at this
   exact no_raw_return p hp this.symm

/-- Replace x by x⁴ and multiply by (1+x²)(1+x⁴). -/
def quadrupleSeed (v:N):=clMul 85 (expand4 v)

open Collatz.P.S0102Aux renaming quadrupleSeed → quad

private lemma quad_even (b:N): quad (2*b)=16*quad b:=by
 rw [quad,expand4_two_mul,show (16:N)=2^4 by decide,clMul_shift]
 rfl

private lemma quad_odd (b:N): quad (1+2*b)=85 ^^^ (16*quad b):=by
 rw [←one_xor_two_mul,quad,expand4_xor,clMul_xor_right,
   clMul_expand4_1,←quad,quad_even]

private lemma quad_step (v:N):
   CL7^[4] (quad v)=quad (CL7 v):=by
 let b:=v/2
 have dbl (u:N): CL7 (2*u)=u:=by rw [CL7,ite_eq_left byO]; om
 rcases mod_two_eq_zero_or_one v with h|h
 · rw [show v=2*b by dsimp [b]; om,quad_even,dbl,
     show 16*quad b=2*(2*(2*(2*quad b))) by ring]
   simp [iter_succ,dbl]
 · have hc: CL7 (1+2*b)=P7 b ^^^ 3:=by
     rw [CL7,ite_eq_right byO,←clMul_seven,←one_xor_two_mul,clMul_xor_right,
       clMul_one_right,clMul_two_mul_right,xor_right_comm7,div_two_xor,
       show (7 ^^^ 1)/2=3 by decide,show 2*P7 b/2=P7 b by om,
       xor_comm7]
   rw [show v=1+2*b by dsimp [b]; om,hc]
   simpa only [quad,zero_xor] using
     transition_mod2 0 85 4 0 85 3 85 1360 1285 20485 b
       byK byD byK byK
       byK byD

/-- Repeat each parity symbol four times. -/
theorem quadruple_parity (v i r:N) (hr: r<4):
   (CL7^[4*i+r] (quad v))%2=(CL7^[i] v)%2:=by
 have atGroup (t:N): CL7^[4*t] (quad v)=quad (CL7^[t] v):=by
   induction t with
   | zero => rfl
   | succ t ih =>
     rw [show 4*(t+1)=4+4*t by om,iter_add,ih,quad_step,
       iter_succ']
 rw [add_comm,iter_add,atGroup]
 let u:=CL7^[i] v
 change (CL7^[r] (quad u))%2=u%2
 rcases mod_two_eq_zero_or_one u with h|h
 · have hmod: quad u%2^4=0%2^4:=by
     rw [show u=2*(u/2) by om,quad_even]; om
   rw [raw_prefix 4 _ 0 hmod r hr,h]
   interval_cases r <;> decide
 · have hmod: quad u%2^4=85%2^4:=by
     conv_lhs => rw [show u=1+2*(u/2) by om,quad_odd,xor_mod,
       show (16*quad (u/2))%2^4=0 by om,xor_zero]
   rw [raw_prefix 4 _ 85 hmod r hr,h]
   interval_cases r <;> decide

/-- Eight evens violate the drawdown bound. -/
theorem quadruple_prefix_absent (j:N):
   rawWord 90 (CL7^[j] 71)≠rawWord 90 (quad 71):=by
 intro he
 have hmod:=(rawWord_eq_iff_mod 90 _ _).mp he
 have heven (r:N) (hr: r<6): (CL7^[j+84+r] 71)%2=0:=by
   have hh: (CL7^[21+r/4] 71)%2=0:=by
     rcases (show r/4=0 ∨ r/4=1 by om) with h|h <;> rw [h] <;> decide +kernel
   have ht: 4*(21+r/4)+r%4<90:=byO
   rw [show j+84+r=(4*(21+r/4)+r%4)+j by om,iter_add,
     raw_prefix 90 _ _ hmod _ ht,
     quadruple_parity 71 _ _ (mod_lt _ byD),hh]
 have hc (r:N) (hr: r≤6): O (j+84+r)=O (j+84):=by
   induction r with
   | zero => rfl
   | succ r ih => rw [←add_assoc,oddCount,heven r byO,add_zero,ih byO]
 have hd:=raw_surplus_drawdown (by om: 3≤j+84) (by om: j+84≤j+84+6)
 rw [hc 6 byD] at hd
 om

/-! Transport the unread tail by two shifts over a dyadic window. -/

private lemma split_low_bits (v h:N):
   v%2^h ^^^ (2^h*(v/2^h))=v:=by
 let z:=v%2^h ^^^ (2^h*(v/2^h))
 have hp: 0<(2:N)^h:=byP
 have lo: z%2^h=v%2^h:=by
   rw [show z=v%2^h ^^^ (2^h*(v/2^h)) by rfl,xor_mod,
     mod_mod,Nat.mul_mod_right,xor_zero]
 have hi: z/2^h=v/2^h:=by
   have hh:=xor_shr (v%2^h) (2^h*(v/2^h)) h
   simpa only [shr_div,Nat.div_eq_of_lt (mod_lt v hp),
     Nat.mul_div_cancel_left _ hp,zero_xor] using hh
 change z=v
 calc
   z=z%2^h+2^h*(z/2^h):=(Nat.mod_add_div ..).symm
   _=v:=by rw [lo,hi,Nat.mod_add_div]

private def widenChunk (q v:N) (run:N → N × N):N × N:=
 let width:=2*q+1
 let (low,shorts):=run (v%2^width)
 let high:=v >>> width
 let folded:=high ^^^ (high <<< q) ^^^ (high <<< (2*q))
 (low ^^^ (folded <<< (shorts+1)),shorts)

private lemma widen_spec (e v:N) (run:N → N × N)
   (hrun: ∀ a,run a=(δ^[2^e] a,σ (2^e) a)):
   widenChunk (2^e) v run=(δ^[2^e] v,σ (2^e) v):=by
 let q:=(2:N)^e
 let width:=2*q+1
 let a:=v%2^width
 let u:=v/2^width
 let s:=σ q a+1
 have hc:=cost_eq q a
 have he: μ q a+s=width:=by dsimp [s,width]; om
 have ht:=move_tail q a s u (by dsimp [s]; om)
 have hv: a ^^^ (2^width*u)=v:=split_low_bits v width
 rw [he,hv,Pn_dyad] at ht
 have hs: σ q a=σ q v:=
   shorts_mod (k:=width) (by dsimp [width]; om) (mod_mod ..)
 simp only [widenChunk,hrun,shr_div,Nat.shiftLeft_eq]
 apply Prod.ext
 · simpa only [q,a,width,u,s,mul_comm] using ht.symm
 · exact hs

private def smallChunk:N → N → N → N × N
 | 0,v,c => (v,c)
 | n+1,v,c =>
   let d:=v%4
   let a:=v >>> 2
   let p:=a ^^^ (a <<< 1) ^^^ (a <<< 2)
   if d=0 then smallChunk n (p <<< 1) (c+1)
   else smallChunk n (p ^^^ d) c

private lemma small_spec (n v c:N):
   smallChunk n v c=(δ^[n] v,c+σ n v):=by
 induction n generalizing v c with
 | zero => simp [smallChunk,digitShorts]
 | succ n ih =>
   simp only [smallChunk,digitShorts,iter_succ,digitStep,
     clMul_seven,Nat.shiftLeft_eq,shr_div,
     show (2:N)^2=4 by decide,show (2:N)^1=2 by decide]
   split <;> simp only [ih,mul_comm _ 2,mul_comm _ 4,zero_add]
   congr 1
   om

/-- Return the endpoint and short count. -/
def dyadicBlocks:N → N → N × N
 | 0,v => (δ v,if v%4=0 then 1 else 0)
 | e+1,v =>
   if e<4 then smallChunk (2^(e+1)) v 0
   else
     let half:=fun a => widenChunk (2^e) a (dyadicBlocks e)
     let (middle,left):=half v
     let (last,right):=half middle
     (last,left+right)

theorem dyadicBlocks_spec (e v:N):
   dyadicBlocks e v=(δ^[2^e] v,σ (2^e) v):=by
 induction e generalizing v with
 | zero => simp [dyadicBlocks,digitShorts]
 | succ e ih =>
   let q:=(2:N)^e
   have h (a:N):=widen_spec e a _ ih
   by_cases he: e<4
   · simp only [dyadicBlocks,he,↓reduceIte,small_spec,zero_add]
   simp only [dyadicBlocks,he,↓reduceIte,h]
   have hp: (2:N)^(e+1)=q+q:=by dsimp [q]; rw [pow_succ']; om
   rw [hp,iter_add,shorts_add]

private lemma dyadic_count (e:N): (dyadicBlocks e 4).2=F (2^e):=by
 rw [dyadicBlocks_spec]; exact shorts4 _

set_option maxRecDepth 2048 in
private lemma initial_band (e:N) (hlo: 5≤e) (hhi: e≤13):
   4*2^e+25≤13*F (2^e):=by
 rw [←dyadic_count]
 interval_cases e <;> decide +kernel

set_option maxRecDepth 2048 in
private lemma key8k :
   F (2^13)=2749 ∧ F (2^14)=5449 ∧ F (2^15)=10860 ∧ F (2^16)=21779:=by
 simp only [←dyadic_count]
 decide +kernel

theorem initial_dyadic_low_bits (e:N) (hl: 7≤e) (hu: e≤15):
   13*lowIndex (cancelLowest^[2^e] 71)+65≤22*2^e:=by
 let n:=(2:N)^(e-2)
 have hq: (2:N)^e=4*n:=by
   dsimp only [n]
   conv_lhs => rw [show e=2+(e-2) by om,pow_add]
   rfl
 have hf:=initial_band (e-2) byO byO
 change 4*n+25≤13*F n at hf
 rw [hq]
 exact low_bit_from_short_count n byO

def dyadicOddTime (e:N):=lowIndex (cancelLowest^[2^e] 71)

open Collatz.P.S0102Aux renaming dyadicOddTime → D7

/-- Three doublings per group with allowance 512 times 4^b. -/
theorem density_of_dyadic_drift
   (h: ∀ b r:N,r<3 → let e:=15+3*b+r
     D7 (e+1)≤2*D7 e+512*4^b): S0102:=by
 have reserve (b:N): let e:=15+3*b
     13*D7 e+23*(512*4^b)+65≤22*2^e:=by
   induction b with
   | zero =>
     have ht:=low_bit_block_time 8192
     simp only [show F 8192=2749 from key8k.1] at ht
     have arithmetic (z:N) (hz: z+4*2749≤8*8192+1):
         13*z+23*512+65≤22*(4*8192):=byO
     dsimp only
     simp only [mul_zero,add_zero,pow_zero,mul_one,D7,
       show (2:N)^15=4*8192 by decide]
     exact arithmetic _ ht
   | succ b ih =>
     let e:=15+3*b
     have h₀:=h b 0 byD
     have h₁:=h b 1 byD
     have h₂:=h b 2 byD
     change D7 (e+1)≤2*D7 e+512*4^b at h₀
     change D7 (e+2)≤2*D7 (e+1)+512*4^b at h₁
     change D7 (e+3)≤2*D7 (e+2)+512*4^b at h₂
     change 13*D7 e+23*(512*4^b)+65≤22*2^e at ih
     dsimp only
     rw [show 15+3*(b+1)=e+3 by dsimp [e]; om,pow_succ' 4 b,pow_add 2 e 3]
     om
 apply density_of_dyadic_low_bits
 refine ⟨15,fun e he => ?_⟩
 let b:=(e-15)/3
 let a:=15+3*b
 have hh:=reserve b
 change 13*D7 a+23*(512*4^b)+65≤22*2^a at hh
 have h₀:=h b 0 byD
 have h₁:=h b 1 byD
 change D7 (a+1)≤2*D7 a+512*4^b at h₀
 change D7 (a+2)≤2*D7 (a+1)+512*4^b at h₁
 change 13*D7 e+65≤22*2^e
 rcases (show e=a ∨ e=a+1 ∨ e=a+2 by dsimp [a,b]; om) with h|h|h
 · rw [h]; om
 · rw [h,pow_succ' 2 a]; om
 · rw [h,pow_add 2 a 2]; om

/-- Retain eight blocks to locate the odd symbol. -/
private def pre8:N → N → N × N
 | 0,v => (v,0)
 | e+1,v =>
   let (middle,left):=dyadicBlocks (e+3) v
   let (last,right):=pre8 e middle
   (last,left+right)

private lemma pre8_spec (e v:N):
   let m:=(2:N)^(e+3)-8
   pre8 e v=(δ^[m] v,σ m v):=by
 induction e generalizing v with
 | zero => rfl
 | succ e ih =>
   let q:=(2:N)^(e+3)
   have hq: 8≤q:=pow2_le (show 3≤e+3 by om)
   have hs: 2^(e+1+3)-8=q+(q-8):=by
     rw [show e+1+3=(e+3)+1 by om,pow_succ']; change 2*q-8=_; om
   dsimp only
   simp only [pre8,dyadicBlocks_spec,ih]
   rw [hs,shorts_add]
   rw [add_comm q (q-8),iter_add]

private def snapshot (e:N):N × N:=
 let (v,f):=pre8 e 4
 (v%131072,f)

private lemma snapshot_spec (e:N): let m:=(2:N)^(e+3)-8
   snapshot e=(β m%131072,F m):=by
 simp only [snapshot,pre8_spec,orbit4,shorts4]

private lemma low_iff (k u w:N):
   bw u%2^k=bw w%2^k ↔ u%2^k=w%2^k:=by
 rw [←low_eq,←low_eq]
 have he: bw u ^^^ bw w=adjacent (u ^^^ w):=by
   rw [bw,bw,xor_four,xor_self7,xor_zero,adj_xor]
 rw [he,map_dvd _ adj_two adj_mod2]

private lemma sample_at {m b:N}
   (hs: β m%131072=bw (2*b)%131072):
   (B7 m).1=.s0 ∧ (B7 m).2%65536=b%65536:=by
 have hpack: pack (proj (B7 m))=W m:=by
   rw [B7,proj_step3_iter]; rfl
 have hw:=(low_iff 17 _ _).mp hs
 rw [←hpack] at hw
 obtain ⟨s,a,hsa⟩: ∃ s a,B7 m=(s,a):=⟨_,_,rfl⟩
 rw [hsa] at hw ⊢
 cases s <;> simp only [proj,pack_eq,Bool.false_eq_true,↓reduceIte,zero_add] at hw ⊢
 · change (2*a)%(2*65536)=(2*b)%(2*65536) at hw
   rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hw
   exact ⟨True.intro,byO⟩
 all_goals change (1+2*a)%131072=2*b%131072 at hw
 all_goals om

private lemma lift_s0_low {a b:N} (h: a%65536=b%65536):
   lift (.s0,a)%2^64=lift (.s0,b)%2^64:=by
 obtain ⟨t,ht⟩:=(low_eq 16 a b).mpr h
 apply (low_eq 64 _ _).mp
 rw [lift,lift,xor_four,xor_self7,zero_xor,←clMul_xor_right,
   ←expand4_xor,ht,expand4_shift,clMul_shift]
 exact dvd_mul_right ..

private lemma sample_time (e m d f b r:N)
   (hm: (2:N)^(e+3)-8=m) (hs: snapshot e=(d,f))
   (hd: bw (2*b)%131072=d) (hr: r<64)
   (hc: oddCount CL7 (lift (.s0,b)) r=30) (ho: (CL7^[r] (lift (.s0,b)))%2=1):
   lowIndex (cancelLowest^[4*(m+8)] 71)+4*f=3+8*m+r:=by
 have he:=snapshot_spec e
 dsimp only at he
 rw [hm,hs,Prod.mk.injEq] at he
 obtain ⟨hstate,hpar⟩:=sample_at (he.1.symm.trans hd.symm)
 obtain ⟨s,a,hx⟩: ∃ s a,B7 m=(s,a):=⟨_,_,rfl⟩
 rw [hx] at hstate hpar
 change s=.s0 at hstate
 subst s
 have hl:=lift_s0_low hpar
 have hraw:=(rawWord_eq_iff_mod r _ _).mpr
   (ModEq.of_dvd (pow_dvd 2 hr.le) hl)
 have hcnt:=congrArg wtParity hraw
 rw [rawWord_weight,rawWord_weight,hc] at hcnt
 have hp:=raw_prefix 64 _ _ hl r hr
 rw [ho] at hp
 let k:=T7 m+r
 have hcount: O k=4*(m+8):=by
   rw [show k=T7 m+r by rfl,count_add,odd_identity,reaches_block]
   simp only [hx,stateOffset,hcnt,add_zero]
   om
 have hodd: (CL7^[k] 71)%2=1:=by
   rw [show k=r+T7 m by dsimp [k]; om,iter_add,reaches_block]
   rw [hx]; exact hp
 have hrun:=cancellation_orbit k
 rw [hcount] at hrun
 have hz: lowIndex (CL7^[k] 71)=0:=by rw [lowIndex,dite_eq_left (Or.inr hodd)]
 rw [hrun,low_shift k _ (nonzero_raw k),hz,add_zero]
 have htime:=fast_time m
 rw [←he.2] at htime
 dsimp only [k]; om

private lemma at_sample (e m d f b r v:N)
   (hm: (2:N)^(e+3)-8=m) (hs: snapshot e=(d,f))
   (hd: bw (2*b)%131072=d) (hr: r<64)
   (hc: oddCount CL7 (lift (.s0,b)) r=30) (ho: (CL7^[r] (lift (.s0,b)))%2=1)
   (hv: v+4*f=3+8*m+r): D7 (e+5)=v:=by
 have ht:=sample_time e m d f b r hm hs hd hr hc ho
 have hq: 8≤(2:N)^(e+3):=pow2_le (show 3≤e+3 by om)
 have hpow: (2:N)^(e+5)=4*(m+8):=by
   rw [show e+5=(e+3)+2 by om,pow_add]; om
 unfold D7
 rw [hpow]
 exact Nat.add_right_cancel (ht.trans hv.symm)

set_option maxRecDepth 2048 in
theorem exact_odd_checkpoints :
   D7 15=54537 ∧ D7 16=109277 ∧
   D7 17=218701 ∧ D7 18=437168:=by
 refine ⟨at_sample 10 8184 53288 2746 10227 46 54537 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
   at_sample 11 16376 115428 5445 41169 46 109277 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
   at_sample 12 32760 2640 10857 64743 46 218701 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
   at_sample 13 65528 88484 21778 39857 53 437168 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

/-- Raw offset for odd index 4(n+1). -/
def rankOffset (s: State) (a:N):N:=
 match s with
 | .s0 => if a%2=1 then 2 else 3
 | .s1 => 2
 | .s2 => if a%4=1 then 5 else if a%4=3 then 4 else 1

private lemma offset_at (s: State) (a:N):
   let j:=rankOffset s a
   stateOffset s+oddCount CL7 (lift (s,a)) j=2 ∧
   (CL7^[j] (lift (s,a)))%2=1 ∧
   j+2≤len3 (s,a) ∧ len3 (s,a)≤j+7:=by
 let d:Fin 4:=⟨a%4,mod_lt _ byD⟩
 have hc (u: State) (b:Fin 4): let j:=rankOffset u b.val
     stateOffset u+oddCount CL7 (lift (u,b.val)) j=2 ∧
     (CL7^[j] (lift (u,b.val)))%2=1 ∧ j<8 ∧
     j+2≤len3 (u,b.val) ∧ len3 (u,b.val)≤j+7:=by
   cases u <;> revert b <;> decide +kernel
 have hj: rankOffset s a=rankOffset s d.val:=by
   dsimp only [d]; cases s <;> simp [rankOffset,mod_dvd]
 have hl: len3 (s,a)=len3 (s,d.val):=by
   dsimp only [d]; cases s <;> simp [len3,mod_dvd]
 obtain ⟨hw,ho,hu,hs,ht⟩:=hc s d
 dsimp only
 rw [hj,hl,lift_count s a _ hu.le,raw_prefix 8 _ _ (lift_byte s a) _ hu]
 exact ⟨hw,ho,hs,ht⟩

theorem odd_time_from_block (n:N):
   lowIndex (cancelLowest^[4*(n+1)] 71) =
     T7 n+rankOffset (B7 n).1 (B7 n).2:=by
 let j:=rankOffset (B7 n).1 (B7 n).2
 let k:=T7 n+j
 obtain ⟨hc,ho,_,_⟩:=offset_at (B7 n).1 (B7 n).2
 have hcnt: O k=4*(n+1):=by
   dsimp only [k]
   rw [count_add,odd_identity,reaches_block]
   change stateOffset (B7 n).1+oddCount CL7 (lift (B7 n)) j=2 at hc
   om
 have hodd: (CL7^[k] 71)%2=1:=by
   dsimp only [k]; rw [add_comm,iter_add,reaches_block]; exact ho
 have hz: lowIndex (CL7^[k] 71)=0:=by rw [lowIndex,dite_eq_left (Or.inr hodd)]
 have horb:=cancellation_orbit k
 rw [hcnt] at horb
 rw [horb,low_shift k _ (nonzero_raw k),hz,add_zero]

/-- Uniform two- to seven-step correction. -/
theorem odd_time_window (n:N) (hn: 0<n):
   let t:=lowIndex (cancelLowest^[4*n] 71)
   t+2≤T7 n ∧ T7 n≤t+7:=by
 obtain ⟨j,rfl⟩:=succ_of_ne hn.ne'
 obtain ⟨_,_,hl,hu⟩:=offset_at (B7 j).1 (B7 j).2
 change rankOffset (B7 j).1 (B7 j).2+2≤len3 (B7 j) at hl
 change len3 (B7 j)≤rankOffset (B7 j).1 (B7 j).2+7 at hu
 dsimp only
 rw [odd_time_from_block,blockTime]
 om

/-- Doubling error from the short deficit. -/
theorem doubled_time_discrepancy (n:N) (hn: 0<n):
   let t:=lowIndex (cancelLowest^[4*n] 71)
   let u:=lowIndex (cancelLowest^[4*(2*n)] 71)
   let first:=F n
   let second:=σ n (β n)
   u+4*second≤2*t+4*first+9 ∧ 2*t+4*first≤u+4*second+6:=by
 obtain ⟨h₁,h₂⟩:=odd_time_window n hn
 obtain ⟨h₃,h₄⟩:=odd_time_window (2*n) byO
 have hn₁:=fast_time n
 have hn₂:=fast_time (2*n)
 have hc:=shorts_from_71 n n
 rw [show n+n=2*n by om] at hc
 dsimp only
 om

theorem dyadic_discrepancy (e:N):
   let n:=(2:N)^e
   let second:=σ n (β n)
   D7 (e+3)+4*second≤2*D7 (e+2)+4*F n+9 ∧
   2*D7 (e+2)+4*F n≤D7 (e+3)+4*second+6:=by
 have h:=doubled_time_discrepancy (2^e) byP
 unfold D7
 rw [show (2:N)^(e+2)=4*2^e by rw [pow_add]; ring,
   show (2:N)^(e+3)=4*(2*2^e) by rw [pow_add]; ring]
 exact h

/-- The first three signed doubling errors are exactly 203, 147, -234. -/
theorem exact_first_drifts :
   D7 16=2*D7 15+203 ∧ D7 17=2*D7 16+147 ∧
   D7 18+234=2*D7 17:=by
 obtain ⟨a,b,c,d⟩:=exact_odd_checkpoints
 om

private lemma group_drift (t:N → N)
   (initial: t 16=2*t 15+203 ∧ t 17=2*t 16+147 ∧ t 18+234=2*t 17)
   (later: ∀ b r:N,1≤b → r<3 → let e:=13+3*b+r
     t (e+3)≤2*t (e+2)+512*4^b):
   ∀ b r:N,r<3 → let e:=15+3*b+r
     t (e+1)≤2*t e+512*4^b:=by
 intro b r hr
 by_cases hb: b=0
 · subst b
   obtain ⟨hx,hy,hz⟩:=initial
   rcases (show r=0 ∨ r=1 ∨ r=2 by om) with h₀|h₁|h₂
   · subst r; change t 16≤2*t 15+512; om
   · subst r; change t 17≤2*t 16+512; om
   · subst r; change t 18≤2*t 17+512; om
 · let e:=13+3*b+r
   dsimp only
   rw [show 15+3*b+r=e+2 by dsimp [e]; om,show e+2+1=e+3 by om]
   exact later b r byO hr

theorem density_of_half_deficits
   (h: ∀ b r:N,1≤b → r<3 → let n:=(2:N)^(13+3*b+r)
     4*F n+9≤4*σ n (β n)+512*4^b): S0102:=by
 apply density_of_dyadic_drift
 apply group_drift D7 exact_first_drifts
 intro b r hb hr
 let e:=13+3*b+r
 let n:=(2:N)^e
 have combine (u t f s z:N) (ha: u+4*s≤2*t+4*f+9) (hb: 4*f+9≤4*s+z):
     u≤2*t+z:=byO
 exact combine (D7 (e+3)) (D7 (e+2)) (F n)
   (σ n (β n)) (512*4^b) (dyadic_discrepancy e).1 (h b r hb hr)

private lemma short_train (n a:N):
   δ^[n] (2^(n+1)*a)=2*(P7)^[n] a ∧
   σ n (2^(n+1)*a)=n:=by
 induction n generalizing a with
 | zero => simp [digitShorts]
 | succ n ih =>
   have hshift: (2:N)^(n+1+1)*a=4*(2^n*a):=by ring
   have hstep: δ (4*(2^n*a))=2^(n+1)*P7 a:=by
     rw [digitStep,ite_eq_left byO,show 4*(2^n*a)/4=2^n*a by om,
       P_shift,pow_succ',mul_assoc]
   rw [hshift,iter_succ,digitShorts,hstep,ite_eq_left byO,
     (ih (P7 a)).1,(ih (P7 a)).2,iter_succ]
   om

private lemma shadow2 (n a:N):
   let z:=2 ^^^ (2^(2*n+1)*a)
   σ n z=0 ∧ δ^[n] z=2 ^^^ (2*(P7)^[n] a):=by
 have ht (m:N): δ^[m] 2=2:=by
   induction m with
   | zero => rfl
   | succ m ih => rw [iter_succ',ih]; decide +kernel
 have hc (m:N): σ m 2=0:=by
   induction m with
   | zero => rfl
   | succ m ih => simpa only [digitShorts,show (2:N)%4≠0 by decide,
       ↓reduceIte,zero_add,show δ 2=2 by decide +kernel] using ih
 have hbits:=cost_eq n 2
 rw [hc,zero_add] at hbits
 have he:=move_tail n 2 1 a byD
 rw [hbits,ht] at he
 exact ⟨(shorts_mod (k:=2*n) le_rfl
   (discard_high (a:=2) (b:=a) (by om: 2*n≤2*n+1))).trans (hc n),he⟩

/-- Three monomials force q shorts, q longs, then a short. -/
theorem three_bit_extremal (e:N):
   let q:=(2:N)^e
   let z:=2^(q+1)*(1 ^^^ 2^q ^^^ 2^(2*q))
   σ q z=q ∧ σ q (δ^[q] z)=0 ∧
   (δ^[2*q] z)%4=0:=by
 let q:=(2:N)^e
 let a:=(P7)^[q] 1
 have hq: 0<q:=by dsimp [q]; positivity
 have ha: a=1 ^^^ 2^q ^^^ 2^(2*q):=by simp only [a,q,Pn_dyad,mul_one]
 dsimp only
 rw [←show (P7)^[2^e] 1=1 ^^^ 2^(2^e) ^^^ 2^(2*2^e) by exact ha]
 obtain ⟨ht,hc⟩:=short_train q a
 let b:=1 ^^^ 2^(2*q)
 have hp: 2^(e+1)=2*q:=pow_succ' 2 e
 have he: 2*(P7)^[q] a=2 ^^^ (2^(2*q+1)*b):=by
   dsimp only [a,b]
   rw [←iter_add,show q+q=2^(e+1) by om,Pn_dyad,hp]
   rw [scale_xor (2*q+1) 1 (2^(2*q))]
   simp only [mul_one,two_mul_xor,pow_succ' 2 (2*q)]
   rw [show 2*(2*q)=2*q+2*q by om,pow_add]; ac_rfl
 have hlong:=shadow2 q b
 have hb: b%2=1:=by
   dsimp only [b]
   have hp':=pow_succ' 2 (2*q-1)
   rw [show 2*q-1+1=2*q by om] at hp'
   rw [mod_two_xor,hp',ite_eq_right byO]
 have hpar:=Pn_mod2 q b
 have hlast: (2 ^^^ (2*(P7)^[q] b))%4=0:=by
   rw [show (4:N)=2^2 by decide,xor_mod]
   have hh: 2*(P7)^[q] b%2^2=2:=byO
   rw [hh]; decide
 change σ q (2^(q+1)*a)=q ∧ _
 refine ⟨hc,?_,?_⟩
 · change σ q (δ^[q] (2^(q+1)*a))=0
   rw [ht,he]; exact hlong.1
 · change (δ^[2*q] (2^(q+1)*a))%4=0
   rw [show 2*q=q+q by om,iter_add,ht,he,hlong.2]; exact hlast

/-- Warm up a single monomial. -/
def paddedWord (q:N):=δ^[q] (2^(q+2))

private lemma paddedWord_pow (e:N): let q:=(2:N)^e
   paddedWord q=4 ^^^ 2^(q+2) ^^^ 2^(2*q+2):=by
 let q:=(2:N)^e
 have ht:=(short_train q 2).1
 rw [←pow_succ] at ht
 have h (k:N): 2*(2^k*2)=2^(k+2):=by rw [pow_add]; ring
 rw [show (P7)^[q] 2=2 ^^^ 2^q*2 ^^^ 2^(2*q)*2 by exact Pn_dyad e 2,
   two_mul_xor,two_mul_xor,h,h] at ht
 exact ht

private lemma trace2 {n a b p t:N} (ht: 0<t) (hd: a ^^^ b=2^p ^^^ 2^(p+t)):
   (∀ j≤n,(δ^[j] a)%4=(δ^[j] b)%4) ↔ μ n a+2≤p:=by
 let k:=μ n a+2
 rw [digit_prefix_iff,←low_eq,hd]
 change (2^k ∣ (2^p ^^^ 2^(p+t))) ↔ k≤p
 constructor
 · intro hh
   by_contra! hlt
   have hc:=(pow_dvd 2 (show p+1≤k by om)).trans hh
   rw [dvd_mod,xor_mod,
     dvd_zero (pow_dvd 2 (show p+1≤p+t by om)),xor_zero,
     mod_eq_of_lt (Nat.pow_lt_pow_right (by decide: 1<2) (Nat.lt_succ_self p))] at hc
   exact (Nat.ne_of_gt byP) hc
 · intro hk
   rw [dvd_mod,xor_mod,dvd_zero (pow_dvd 2 hk),
     dvd_zero (pow_dvd 2 (show k≤p+t by om)),xor_zero]

private lemma pad_delta (e:N): let q:=(2:N)^e
   4 ^^^ paddedWord q=2^(q+2) ^^^ 2^(q+2+q):=by
 dsimp only
 rw [paddedWord_pow,xor_assoc,←xor_assoc 4 4,xor_self7,zero_xor,
   show 2*2^e+2=2^e+2+2^e by om]

private lemma pad_test (e n:N): let q:=(2:N)^e
   2*n≤q+F n ↔ μ n (paddedWord q)≤q:=by
 have hd:=pad_delta e
 dsimp only at hd
 have hp:=pow2_pos e
 have ha:=trace2 (n:=n) hp hd
 rw [xor_comm7] at hd
 have hb:=trace2 (n:=n) hp hd
 have:=bits4 n
 dsimp only
 exact ⟨fun h => by have:=hb.mp (fun j hj => (ha.mpr byO j hj).symm); om,
   fun h => by have:=ha.mp (fun j hj => (hb.mpr byO j hj).symm); om⟩

/-- Warmup lengths q and 2q test consumption of at most q bits. -/
theorem paired_monomial_trace (e n:N): let q:=(2:N)^e
   (∀ j≤n,(δ^[j] (paddedWord q))%4=(δ^[j] (paddedWord (2*q)))%4) ↔
   2*n≤q+F n:=by
 let q:=(2:N)^e
 have h:=pad_delta (e+1)
 dsimp only at h
 rw [pow_succ' 2 e] at h
 have hd: paddedWord q ^^^ paddedWord (2*q)=2^(q+2) ^^^ 2^(q+2+3*q):=by
   have ha:=pad_delta e
   dsimp only [q] at *
   trans (4 ^^^ paddedWord (2^e)) ^^^ (4 ^^^ paddedWord (2*2^e))
   · rw [←xor_assoc,xor_right_comm7 4,xor_self7,zero_xor]
   rw [ha,h,show 2*2^e+2=2^e+2+2^e by om,
     show 2^e+2+2^e+2*2^e=2^e+2+3*2^e by om]
   rw [xor_assoc,←xor_assoc (2^(2^e+2+2^e)),xor_self7,zero_xor]
 exact (trace2 (n:=n) (by dsimp [q]; positivity: 0<3*q) hd).trans
   (by have:=pad_test e n; dsimp only [q] at *; om)

theorem density_of_paired_monomials
   (h: ∃ E:N,∀ e≥E, let t:=(2:N)^e
     ∀ j≤19*t,(δ^[j] (paddedWord (32*t)))%4 =
       (δ^[j] (paddedWord (64*t)))%4): S0102:=by
 obtain ⟨E,hE⟩:=h
 have checkpoint (e:N) (he: E≤e): 6*2^e≤F (19*2^e):=by
   let t:=(2:N)^e
   have hs:=paired_monomial_trace (e+5) (19*t)
   dsimp only at hs
   rw [show (2:N)^(e+5)=32*t by dsimp only [t]; rw [pow_add]; ring,
     show 2*(32*t)=64*t by om] at hs
   have hh:=hs.mp (hE e he)
   change 6*t≤F (19*t)
   om
 let M:=max E 4
 refine density_of_eventual_fastCount ⟨19*2^M,fun i hi => ?_⟩
 obtain ⟨e,hge,lo,up⟩:=dyad (show 2^M≤ i/19 by om)
 have h₁:=checkpoint e ((le_max_left E 4).trans hge)
 have h₂:=checkpoint (e+1) (by have:=le_max_left E 4; om)
 have h₃: 16≤(2:N)^e:=pow2_le ((le_max_right E 4).trans hge)
 rw [pow_succ'] at up h₂
 exact interpolate_fastCount (show 19*2^e ≤ i by om) (show i≤19*(2*2^e) by om) byO

private def count19 (e:N):N:=
 let (v,x):=dyadicBlocks (e+4) 4
 let (w,y):=dyadicBlocks (e+1) v
 x+y+(dyadicBlocks e w).2

private lemma count19_eq (e:N): count19 e=F (19*2^e):=by
 let t:=(2:N)^e
 rw [←shorts4]
 simp only [count19,dyadicBlocks_spec]
 rw [show (2:N)^(e+4)=16*t by dsimp [t]; rw [pow_add]; ring,
   show (2:N)^(e+1)=2*t by exact pow_succ' 2 e]
 rw [show 19*2^e=(16*t+2*t)+t by dsimp [t]; ring,shorts_add,shorts_add]
 rw [add_comm (16*t) (2*t),iter_add]

set_option maxRecDepth 2048 in
private lemma early_nineteen: ∀ e:Fin 12,6*2^e.val≤count19 e.val:=byK

set_option maxRecDepth 2048 in
private lemma nineteen_twelve: count19 12=25750:=byK

theorem initial_monomial_agreements (e:N) (he: e≤12): let t:=(2:N)^e
   ∀ j≤19*t,(δ^[j] (paddedWord (32*t)))%4=(δ^[j] (paddedWord (64*t)))%4:=by
 let t:=(2:N)^e
 have hn: 6*2^e≤count19 e:=by
   rcases Nat.lt_or_eq_of_le he with h|rfl
   · exact early_nineteen ⟨e,h⟩
   · rw [nineteen_twelve]; decide
 rw [count19_eq] at hn
 have hs:=paired_monomial_trace (e+5) (19*t)
 dsimp only at hs
 rw [show (2:N)^(e+5)=32*t by dsimp only [t]; rw [pow_add]; ring,
   show 2*(32*t)=64*t by om] at hs
 exact hs.mpr (by change 6*t≤F (19*t) at hn; om)

private lemma padded_height (q:N):
   0<paddedWord q ∧ log 2 (paddedWord q)=2*q+2:=by
 let z:=(2:N)^(q+2)
 have hs:=(short_train q 2).2
 rw [←pow_succ] at hs
 change σ q z=q at hs
 have cost:=cost_eq q z
 have hstart:=deg_cost q z (by dsimp [z]; positivity)
 change 0<paddedWord q ∧ log 2 (paddedWord q)+μ q z=log 2 z+2*q at hstart
 have hz: log 2 z=q+2:=Nat.log_eq_of_pow_le_of_lt_pow le_rfl
   (Nat.pow_lt_pow_right (by decide: 1<2) (Nat.lt_succ_self _))
 exact ⟨hstart.1,byO⟩

/-- Test a single monomial degree after warmup. -/
theorem monomial_endpoint (e n:N): let q:=(2:N)^e
   2*n≤q+F n ↔ 2^(2*n+q+2)≤δ^[q+n] (2^(q+2)):=by
 let q:=(2:N)^e
 have hh:=deg_cost n _ (padded_height q).1
 rw [(padded_height q).2] at hh
 dsimp only
 have hp:=pad_test e n
 dsimp only at hp
 rw [hp,add_comm (2^e) n,iter_add]
 change μ n (paddedWord q)≤q ↔ 2^(2*n+q+2)≤δ^[n] (paddedWord q)
 rw [←le_log_iff_pow_le byD hh.1.ne']
 om

private lemma monomial_at_scale (e:N): let t:=(2:N)^e
   (∀ j≤19*t,(δ^[j] (paddedWord (32*t)))%4=(δ^[j] (paddedWord (64*t)))%4) ↔
     2^(70*t+2)≤δ^[51*t] (2^(32*t+2)):=by
 let t:=(2:N)^e
 have ha:=paired_monomial_trace (e+5) (19*t)
 have hb:=monomial_endpoint (e+5) (19*t)
 dsimp only at ha hb
 have hq: (2:N)^(e+5)=32*t:=by dsimp [t]; rw [pow_add]; ring
 rw [hq,show 2*(32*t)=64*t by om] at ha
 rw [hq,show 2*(19*t)+32*t+2=70*t+2 by om,show 32*t+19*t=51*t by om] at hb
 exact ha.trans hb

theorem density_of_monomial_endpoints
   (h: ∃ E:N,∀ e≥E, let t:=(2:N)^e
     2^(70*t+2)≤δ^[51*t] (2^(32*t+2))): S0102:=by
 obtain ⟨E,hE⟩:=h
 exact density_of_paired_monomials ⟨E,fun e he => (monomial_at_scale e).mpr (hE e he)⟩

theorem initial_monomial_endpoints (e:N) (he: e≤12): let t:=(2:N)^e
   2^(70*t+2)≤δ^[51*t] (2^(32*t+2)):=
 (monomial_at_scale e).mp (initial_monomial_agreements e he)

/-- Double padding makes the excess degree equal the short count. -/
def monomialHeight (n:N):=log 2 (δ^[3*n] (2^(2*n+2)))

theorem monomialHeight_eq (e:N): let n:=(2:N)^e
   monomialHeight n=4*n+2+F n:=by
 let n:=(2:N)^e
 have hd:=pad_delta (e+1)
 dsimp only at hd
 rw [pow_succ' 2 e] at hd
 have hh:=(trace2 (n:=n) (by positivity: 0<2*2^e) hd).mpr
   (by have:=bits4 n; unfold n at *; om)
 have hs:=hist_count n _ _ (fun j hj => hh j hj.le)
 rw [shorts4] at hs
 change F n=σ n (paddedWord (2*n)) at hs
 have ht:=(deg_cost n _ (padded_height (2*n)).1).2
 rw [(padded_height (2*n)).2] at ht
 have:=cost_eq n (paddedWord (2*n))
 change monomialHeight n=_
 rw [monomialHeight,show 3*n=n+2*n by om,iter_add]
 change log 2 (δ^[n] (paddedWord (2*n)))=4*n+2+F n
 om

theorem density_of_monomial_doublings
   (h: ∀ b r:N,1≤b → r<3 → let n:=(2:N)^(13+3*b+r)
     8*monomialHeight n+1≤4*monomialHeight (2*n)+512*4^b): S0102:=by
 apply density_of_half_deficits
 intro b r hb hr
 let e:=13+3*b+r
 let n:=(2:N)^e
 have ha:=monomialHeight_eq e
 have hc:=monomialHeight_eq (e+1)
 dsimp only at hc
 rw [show (2:N)^(e+1)=2*n by exact pow_succ' 2 e] at hc
 have hs:=shorts_from_71 n n
 rw [show n+n=2*n by om] at hs
 have hd:=h b r hb hr
 change monomialHeight n=4*n+2+F n at ha
 change 8*monomialHeight n+1≤4*monomialHeight (2*n)+512*4^b at hd
 change 4*F n+9≤4*σ n (β n)+512*4^b
 om

/-- The excess degree starts at 6, 14, 27, ruling out exact doubling. -/
theorem first_monomial_heights :
   log 2 (δ^[51] (2^34))=72 ∧ log 2 (δ^[102] (2^66))=144 ∧
   log 2 (δ^[204] (2^130))=285:=byK

/-- Frobenius squaring over the binary field. -/
def squareBits (v:N):N:=
 if v=0 then 0 else v%2 ^^^ (4*squareBits (v/2))
termination_by v
decreasing_by om

open Collatz.P.S0102Aux renaming squareBits → sqrBits

private lemma sq_bits (v:N): sqrBits v=v%2 ^^^ (4*sqrBits (v/2)):=by
 by_cases hv: v=0
 · subst v; simp [sqrBits]
 · conv_lhs => unfold sqrBits
   rw [ite_eq_right hv]

private lemma sq_xor (a b:N): sqrBits (a ^^^ b)=sqrBits a ^^^ sqrBits b:=by
 induction s: a+b using Nat.strong_induction_on generalizing a b with
 | ind s ih =>
   by_cases h: a=0 ∧ b=0
   · obtain ⟨rfl,rfl⟩:=h; decide +kernel
   rw [sq_bits (a ^^^ b),sq_bits a,sq_bits b,div_two_xor,
     ih (a/2+b/2) byO (a/2) (b/2) rfl,four_mul_xor]
   rw [show (a ^^^ b)%2=a%2 ^^^ (b%2) by change (a ^^^ b)%2^1=a%2^1 ^^^ (b%2^1); exact xor_mod,xor_four]

private lemma sq_shift (k v:N): sqrBits (2^k*v)=2^(2*k)*sqrBits v:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [pow_succ' 2 k,mul_assoc,sq_bits (2*(2^k*v)),show 2*(2^k*v)%2=0 by om,
     show 2*(2^k*v)/2=2^k*v by om,zero_xor,ih,show 2*(k+1)=2+2*k by om,pow_add]
   ring

private lemma sq_seven (v:N): sqrBits (P7 v)=(P7)^[2] (sqrBits v):=by
 rw [clMul_seven,sq_xor,sq_xor,
   show (P7)^[2] (sqrBits v)=sqrBits v ^^^ 4*sqrBits v ^^^ 16*sqrBits v from Pn_dyad 1 _,
   show sqrBits (2*v)=4*sqrBits v from sq_shift 1 v,
   show sqrBits (4*v)=16*sqrBits v from sq_shift 2 v]

private def sqAdjust (r z:N):=if r%4=2 then 2*z ^^^ 3 else z

private lemma sqAdjust_tail (r z k a:N):
   sqAdjust r (z ^^^ (2^k*a))=sqAdjust r z ^^^
     (2^(k+(if r%4=2 then 1 else 0))*a):=by
 by_cases h: r%4=2
 · simp only [sqAdjust,h,↓reduceIte,two_mul_xor,pow_succ',mul_assoc]
   ac_rfl
 · simp [sqAdjust,h]

/-- Only digit 2 requires a shift and mask correction. -/
theorem squareBits_two_steps (v:N): δ^[2] (sqrBits v)=
   if v%4=2 then 2*sqrBits (δ v) ^^^ 3 else sqrBits (δ v):=by
 let r:=v%8
 let a:=v/8
 have hv: r ^^^ (2^3*a)=v:=split_low_bits v 3
 have localCase: ∀ d:Fin 8,δ^[2] (sqrBits d.val)=
       sqAdjust d.val (sqrBits (δ d.val)) ∧ μ 1 d.val≤2 ∧
       μ 2 (sqrBits d.val)+(2*(3-μ 1 d.val)+(if d.val%4=2 then 1 else 0))=6:=by
   decide +kernel
 obtain ⟨hl,hb,hw⟩:=localCase ⟨r,mod_lt v byD⟩
 let k:=3-μ 1 r
 let s:=2*k+(if r%4=2 then 1 else 0)
 change μ 1 r≤2 at hb
 change μ 2 (sqrBits r)+s=6 at hw
 change δ^[2] (sqrBits r)=sqAdjust r (sqrBits (δ r)) at hl
 have hk: μ 1 r+k=3:=by dsimp [k]; om
 have hs:=move_tail 1 r k a (by dsimp [k]; om)
 rw [hk,hv] at hs
 change δ v=δ r ^^^ (2^k*P7 a) at hs
 have hu: sqrBits r ^^^ (2^6*sqrBits a)=sqrBits v:=by
   conv_rhs => rw [←hv,sq_xor,sq_shift]
 have ht:=move_tail 2 (sqrBits r) s (sqrBits a)
   (by dsimp [s,k]; split <;> om)
 rw [hw,hu,hl] at ht
 have hr: v%4=r%4:=by dsimp [r]; om
 change δ^[2] (sqrBits v)=sqAdjust v (sqrBits (δ v))
 rw [show sqAdjust v=sqAdjust r by funext z; simp only [sqAdjust,hr],
   hs,sq_xor,sq_shift,sq_seven,sqAdjust_tail]
 exact ht

/-! Three quiet columns preserve a nonzero triple, preventing a long four-column overlap. -/

private lemma quiet_triple (v:N) (hn: v%8≠0)
   (h: ∀ d<3,(v >>> d)%4≠3): Λ v%8≠0:=by
 have localRule: ∀ a:Fin 32,a.val%8≠0 →
     (∀ d:Fin 3,(a.val >>> d.val)%4≠3) → Λ a.val%8≠0:=by
   decide +kernel
 rw [←lin5]
 apply localRule ⟨v%32,mod_lt _ byD⟩ (by dsimp only; om)
 intro d
 dsimp only
 rw [shift5 _ _ (by have:=d.isLt; om)]
 exact h _ d.isLt

private lemma triple_in (v:N) (h: (v >>> 2)%8=7):
   v%8≠0 ∧ Λ v%8≠0:=by
 have localRule: ∀ a:Fin 32,(a.val >>> 2)%8=7 →
     a.val%8≠0 ∧ Λ a.val%8≠0:=byK
 rw [←lin5,show v%8=v%32%8 by om]
 apply localRule ⟨v%32,mod_lt _ byD⟩
 simp only [shr_div,Nat.reducePow] at h ⊢
 om

private lemma phase_proj (k d e:N) (hw: k+1+d+2≤2^e):
   (Λ^[(d+1)*2^e+τ k-τ (k+1+d)] (H7 (k+1+d)).val) >>> d =
     2*(H7 k).val+1:=by
 have hb:=wait_le k (d+1) e byO
 rw [show k+(d+1)=k+1+d by om] at hb
 have hl:=hit_lt.monotone (show k≤k+1+d by om)
 have ha:=((deep_mark_iff k _).mp rfl).1
 have hsmall: 2*(H7 k).val+1<2^((k+2)+1):=by rw [pow_succ']; om
 have hp:=hsmall.trans_le (pow2_le
   (show k+2+1≤2^e by om))
 rw [iter_shr,project_hit,←iter_add,
   show (d+1)*2^e+τ k-τ (k+1+d)+(τ (k+1+d)-τ k) =
     (d+1)*2^e+0 by om,wait_add hp]
 rfl

private lemma failed_phase (s e n p d j:N) (hpd: p+d=n) (hw: s+(n+1)+2≤2^e)
   (hj: 0<j) (hlen: n*2^e+j<τ (s+(n+1))-τ s):
   ((Λ^[(n+1)*2^e+τ s-τ (s+(n+1))+j] (H7 (s+(n+1))).val) >>> d)%4≠3:=by
 let q:=(2:N)^e
 let k:=s+p
 have hstart:=wait_le s p e byO
 have hend:=wait_le (k+1) d e (by dsimp only [k]; om)
 have hall:=wait_le s (n+1) e byO
 have hind: k+1+d=s+(n+1):=by dsimp only [k]; om
 rw [hind] at hend
 have hkg: τ (k+1)=τ k+markGap (H7 k):=rfl
 have hpq: p*q+d*q=n*q:=by rw [←add_mul,hpd]
 change τ k≤τ s+p*q at hstart
 change τ (s+(n+1))≤τ (k+1)+d*q at hend
 change τ (s+(n+1))≤τ s+(n+1)*q at hall
 rw [Nat.succ_mul n q] at hall
 change n*q+j<_ at hlen
 let phase:=τ s+p*q-τ k+j
 have ph: 0<phase ∧ phase<markGap (H7 k):=by dsimp only [phase]; om
 have proj:=phase_proj k d e byO
 rw [hind] at proj
 have hb:=wait_le k (d+1) e byO
 rw [show k+(d+1)=s+(n+1) by om,Nat.succ_mul] at hb
 change τ (s+(n+1))≤τ k+(d*q+q) at hb
 change ((Λ^[(n+1)*q+τ s-τ (s+(n+1))+j] _ ) >>> d)%4≠3
 rw [show (n+1)*q+τ s-τ (s+(n+1))+j =
     phase+((d+1)*2^e+τ k-τ (s+(n+1))) by
       change _=phase+((d+1)*q+τ k-τ (s+(n+1)))
       rw [Nat.succ_mul d q,Nat.succ_mul n q]; dsimp only [phase]; om,
   iter_add,iter_shr,proj]
 exact pre_mark ph.1 ph.2

private lemma strip3 (s e j:N) (hw: s+5≤2^e)
   (hlen: 2*2^e+j<τ (s+3)-τ s):
   (Λ^[3*2^e+τ s-τ (s+3)+j] (H7 (s+3)).val)%8≠0:=by
 let u:=Λ^[3*2^e+τ s-τ (s+3)] (H7 (s+3)).val
 have hp: u >>> 2=2*(H7 s).val+1:=phase_proj s 2 e hw
 have he:=triple_in u (by rw [hp]; have:=(H7 s).property; om)
 induction j with
 | zero => exact he.1
 | succ j ih =>
   rw [←add_assoc,iter_succ']
   rcases j with _ | j
   · exact he.2
   · apply quiet_triple _ (ih byO)
     intro d hd
     exact failed_phase s e 2 (2-d) d (j+1) byO hw byO
       (by change 2*2^e+(j+1)<τ (s+3)-τ s; om)

theorem four_wait_three_periods (r e:N) (hw: r+6≤2^e):
   τ (r+4)≤τ r+3*2^e+2:=by
 by_contra! h
 let q:=(2:N)^e
 let a:=q+τ r-τ (r+1)
 let v:=Λ^[4*q+τ r-τ (r+4)] (H7 (r+4)).val
 have h₁:=wait_le r 1 e byO
 have h₃:=wait_le (r+1) 3 e byO
 change τ (r+1)≤τ r+1*q at h₁
 change τ (r+4)≤τ (r+1)+3*q at h₃
 change τ r+3*q+2<τ (r+4) at h
 have hv: v%8≠0:=by
   have ha: 2*q+a<τ (r+4)-τ (r+1):=by dsimp [a]; om
   have hn:=strip3 (r+1) e a hw ha
   change (Λ^[3*q+τ (r+1)-τ (r+4)+a] (H7 (r+4)).val)%8≠0 at hn
   rw [show 3*q+τ (r+1)-τ (r+4)+a=4*q+τ r-τ (r+4) by
     dsimp [a]; om] at hn
   exact hn
 have hquiet (j:N) (hj: j≤1): fourQuiet (Λ^[j] (Λ v)):=by
   intro d hd
   dsimp only [v]
   rw [←iter_succ' Λ (4*q+τ r-τ (r+4)),
     ←iter_add,add_comm j]
   rw [add_assoc _ 1 j]
   exact failed_phase r e 3 (3-d) d (1+j) byO hw byO
     (by change 3*q+(1+j)<τ (r+4)-τ r; om)
 have hp: v >>> 3=2*(H7 r).val+1:=phase_proj r 3 e hw
 have hent: (Λ v >>> 3)%2=1:=by
   rw [lin_shr,hp,lin_div,mod_two_xor,mod_two_xor]
   have:=(H7 r).property
   split_ifs <;> om
 have halt:=four_local (Λ v) (hquiet 0 byD) (hquiet 1 byD) (Or.inl hent)
 have hs: Λ v%8=2:=by
   rw [shr_div] at hent
   rcases halt with h|h <;> om
 have hh: (v >>> 3)%4=3:=by rw [hp]; have:=(H7 r).property; om
 have test: ∀ b:Fin 32,(b.val >>> 3)%4=3 → Λ b.val%8=2 → b.val%8=0:=by
   decide +kernel
 have hz:=test ⟨v%32,mod_lt _ byD⟩ (by
   dsimp only; rw [shift5 _ _ byD]; exact hh) ((lin5 v).trans hs)
 dsimp only at hz
 om

private lemma grouped_returns (r e m:N) (hw: r+4*m+2≤2^e):
   τ (r+4*m)≤τ r+(3*2^e+2)*m:=by
 induction m with
 | zero => simp
 | succ m ih =>
   have h:=ih byO
   have hf:=four_wait_three_periods (r+4*m) e byO
   rw [show r+4*(m+1)=r+4*m+4 by om,Nat.mul_succ]
   om

/-- Propagate a fixed saving through dyadic ranks. -/
theorem propagate_dyadic_clock (b C:N) (hb: 2≤b)
   (hbase: 2*τ (2^b-2)+C≤(2^b)^2+2^b)
   (e:N) (he: b≤e):
   2*τ (2^e-2)+C≤(2^e)^2+2^e:=by
 induction e,he using Nat.le_induction with
 | base => exact hbase
 | succ e he ih =>
   let q:=(2:N)^e
   have hq: 4≤q:=pow2_le (hb.trans he)
   have hd: 4 ∣ q:=pow_dvd 2 (hb.trans he)
   have heq:=Nat.mul_div_cancel' hd
   have hp: 2^(e+1)=2*q:=pow_succ' 2 e
   have hg:=grouped_returns (q-2) (e+1) (q/4) (by rw [heq,hp]; om)
   rw [heq,hp,show q-2+q=2*q-2 by om] at hg
   change 2*τ (q-2)+C≤q^2+q at ih
   rw [hp]
   have hstep: 2*((3*(2*q)+2)*(q/4))=(3*q+1)*q:=by
     calc
       _=(3*q+1)*(4*(q/4)):=by ring
       _=_:=by rw [heq]
   nlinarith only [ih,hg,hstep]

private lemma time_two: τ 2=5:=by
 have h₁: F 5=2:=byK
 have h₂: (W 5)%4=2:=byK
 obtain ⟨r,hr,hc⟩:=next_hit 5
 rw [h₁] at hc
 subst r
 by_contra! h
 have hf:=F_mono (show 6≤τ 2 by om)
 rw [(hit_exact 2).2,fastCount,ite_eq_left h₂,h₁] at hf
 om

private lemma improved_band (r e j:N) (hw: r+j+2≤2^e):
   4*τ (r+j)+6≤4*τ r+(3*2^e+2)*j+3*2^e:=by
 let m:=j/4
 let a:=j%4
 let q:=(2:N)^e
 have ha: a≤3 ∧ j=4*m+a:=by dsimp [m,a]; om
 have h:=grouped_returns r e m byO
 have hu:=wait_le (r+4*m) a e byO
 rw [show r+4*m+a=r+j by om] at hu
 have hq: 2≤q:=by dsimp [q]; om
 have ht: 4*(a*q)+6≤(3*q+2)*a+3*q:=by
   nlinarith only [mul_le_right (q-2) ha.1,
     show q=q-2+2 by om,congrArg (fun x => a*x) (show q=q-2+2 by om)]
 have heq: (3*q+2)*j=4*((3*q+2)*m)+(3*q+2)*a:=by rw [ha.2]; ring
 change τ (r+4*m)≤τ r+(3*q+2)*m at h
 change τ (r+j)≤τ (r+4*m)+a*q at hu
 change 4*τ (r+j)+6≤4*τ r+(3*q+2)*j+3*q
 om

theorem three_period_prefix_clock (i:N):
   16*i+88≤9*(F i+2)^2+26*(F i+2):=by
 obtain ⟨r,hi,hr⟩:=next_hit i
 rw [hr]
 by_cases hsmall: r<2
 · have h: τ 1<τ 2:=hit_lt byD
   rw [time_two] at h
   interval_cases r
   · rw [show τ 0=0 by rfl] at hi; om
   · om
 obtain ⟨e,he,hlo,hhi⟩:=dyad (show 2^2≤r+2 by om)
 let q:=(2:N)^e
 rw [pow_succ'] at hhi
 have hq: 4≤q:=pow2_le he
 let j:=r+2-q
 have hj: r+2=q+j:=by dsimp [j]; om
 have hp: 2^(e+1)=2*q:=pow_succ' 2 e
 have hs:=propagate_dyadic_clock 2 10 byD (by
   change 2*τ 2+10≤20; rw [time_two]) e he
 change 2*τ (q-2)+10≤q^2+q at hs
 have hb:=improved_band (q-2) (e+1) j (by rw [hp]; om)
 rw [hp,show q-2+j=r by om] at hb
 have hsq: 8*(q^2+3*q*j)+32*q+8*j≤9*(q+j)^2+26*(q+j)+9:=by
   zify
   nlinarith [sq_nonneg ((q:ℤ)-3*j-3)]
 rw [hj]
 nlinarith only [hi,hb,hs,hsq]

theorem paired_dyadic_clock (e:N) (he: 1≤e):
   let q:=(2:N)^e
   3*τ (q-2)+3*q+2≤2*q^2:=by
 rcases Nat.eq_or_lt_of_le he with h | h
 · subst e; decide +kernel
 have ht:=propagate_dyadic_clock 2 10 byD (by
   change 2*τ 2+10≤20; rw [time_two]) e h
 dsimp only at ht ⊢
 generalize (2:N)^e=q at ht ⊢
 zify at ht ⊢
 nlinarith [sq_nonneg (2*(q:ℤ)-9)]

theorem paired_prefix_clock (i:N):
   4*(i+F i+2)≤3*(F i+2)^2+1:=by
 by_cases h: i<64
 · exact (show ∀ j:Fin 64,4*(j.val+F j.val+2) ≤
     3*(F j.val+2)^2+1 by decide +kernel) ⟨i,h⟩
 have hf: 10≤F i:=
   (show 10≤F 64 by decide +kernel).trans (F_mono (not_lt.mp h))
 nlinarith [three_period_prefix_clock i]

theorem fastCount_quadratic (i:N):
   i<(F i+1)*(F i+2):=by
 nlinarith [paired_prefix_clock i,nat0_le (F i)]

theorem fastCount_at_quadratic_time (n:N): n≤F (n*(n+1)):=by
 by_contra! h
 have:=Nat.mul_le_mul (show F (n*(n+1))+1≤n by om)
   (show F (n*(n+1))+2≤n+1 by om)
 exact not_lt.mpr this (fastCount_quadratic _)

theorem fastCount_dyadic_quadratic (i:N): 4*i<3*(F i+2)^2:=by
 have:=paired_prefix_clock i
 om

theorem four_wait_bound (r e:N) (hw: r+6≤2^e):
   2*(τ (r+4)-τ r)≤6*2^e+r+8:=by
 have:=four_wait_three_periods r e hw
 om

theorem four_wait_defect (r e:N) (hw: r+6≤2^e):
   let a:=Λ (2*(H7 r).val+1)
   2*(τ (r+4)-τ r)≤6*2^e+6+lowIndex (a ^^^ (a >>> 2)):=by
 have:=four_wait_three_periods r e hw
 dsimp only
 om

theorem four_dyadic_clock (e:N) (he: 2≤e):
   let q:=(2:N)^e
   16*τ (q-2)+96≤9*q^2+8*q:=by
 have h:=propagate_dyadic_clock 2 10 byD (by
   change 2*τ 2+10≤20; rw [time_two]) e he
 have hq: 4≤(2:N)^e:=pow2_le he
 dsimp only
 nlinarith

theorem four_prefix_clock (i:N):
   8*i≤5*(F i+2)^2+16*(F i+2):=by
 nlinarith [three_period_prefix_clock i]

theorem monomial_endpoint_uniform (e:N): let t:=(2:N)^e
   let d:=log 2 (δ^[51*t] (2^(32*t+2)))
   64*t+2≤d ∧ 128*t≤5*(d+2-64*t)^2:=by
 let t:=(2:N)^e
 let z:=(2:N)^(32*t+2)
 let v:=δ^[48*t] z
 let d:=log 2 (δ^[51*t] z)
 have ht:=monomialHeight_eq (e+4)
 dsimp only at ht
 rw [show (2:N)^(e+4)=16*t by dsimp [t]; rw [pow_add]; ring,monomialHeight,
   show 3*(16*t)=48*t by om,show 2*(16*t)=32*t by om,
   show 4*(16*t)=64*t by om] at ht
 change log 2 v=64*t+2+F (16*t) at ht
 have hv: 0<v:=(deg_cost (48*t) z (by dsimp [z]; positivity)).1
 have tail:=(deg_cost (3*t) v hv).2
 have cost:=cost_eq (3*t) v
 have hd: d=log 2 (δ^[3*t] v):=by
   dsimp only [d,v]; rw [←iter_add,show 3*t+48*t=51*t by om]
 have hs:=four_prefix_clock (16*t)
 have hlo: 64*t+2+F (16*t)≤d:=byO
 have hsq:=pow_le_pow_left (show F (16*t)+4≤d+2-64*t by om) 2
 change 64*t+2≤d ∧ 128*t≤5*(d+2-64*t)^2
 refine ⟨byO,?_⟩
 nlinarith only [hs,hsq,nat0_le (F (16*t))]

/-- Carry the endpoint through two intervals per doubling. -/
private def bandSweep:N → N → N → N → N × Bool
 | 0,_,_,c => (c,true)
 | m+1,e,v,c =>
   let q:=2^e
   let (mid,x):=dyadicBlocks e v
   let (last,y):=dyadicBlocks e mid
   let (total,ok):=bandSweep m (e+1) last (c+x+y)
   (total,decide (12*q+6≤13*c+4*(c+x)) &&
     decide (16*q+6≤13*(c+x)+4*(c+x+y)) && ok)

private lemma interp17 {a i b:N} (hi: a ≤ i) (hj: i≤b)
   (h: 4*b+6≤13*F a+4*F b):
   4*i+6≤17*F i:=by
 have hleft:=F_mono hi
 have hright:=F_lip i (b-i)
 rw [show i+(b-i)=b by om] at hright
 om

private lemma sweep_ok (m e c:N)
   (h: bandSweep m e (β (2*2^e)) (F (2*2^e))=(c,true)):
   F (2*2^(e+m))=c ∧
   ∀ i,2*2^e ≤ i → i<2*2^(e+m) → 4*i+6≤17*F i:=by
 induction m generalizing e with
 | zero => exact ⟨(Prod.mk.inj h).1,fun i ha hb => by rw [add_zero] at hb; om⟩
 | succ m ih =>
   let q:=(2:N)^e
   have hval (j:N): dyadicBlocks e (β j) =
       (β (j+q),σ q (β j)):=by
     rw [dyadicBlocks_spec,orbit4,orbit4,add_comm j q,
       iter_add]
   have hs (j:N): F j+σ q (β j)=F (j+q):=by
     rw [add_comm]; exact shorts_from_71 q j
   have h₂: 2*2^e+q=3*q:=by change 2*q+q=3*q; om
   have h₃: 3*q+q=2*2^(e+1):=by rw [pow_succ' 2 e]; dsimp [q]; om
   simp only [bandSweep,hval,hs,h₂,h₃] at h
   generalize hnext: bandSweep m (e+1) (β (2*2^(e+1)))
     (F (2*2^(e+1)))=z at h
   obtain ⟨z,ok⟩:=z
   simp only [Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq] at h
   obtain ⟨hz,⟨ha,hb⟩,hok⟩:=h
   subst z ok
   obtain ⟨hc,ht⟩:=ih (e+1) hnext
   rw [show e+m.succ=e+1+m by om]
   refine ⟨hc,fun i hlo hhi => ?_⟩
   by_cases hm: i≤3*q
   · apply interp17 hlo hm
     change 12*q+6≤_ at ha
     om
   by_cases hu: i≤2*2^(e+1)
   · apply interp17 (show 3*q ≤ i by om) hu
     change 16*q+6≤_ at hb
     om
   exact ht i byO hhi

private def runSweep (m e:N):N × Bool:=
 let (v,c):=dyadicBlocks (e+1) 4
 bandSweep m e v c

private lemma runSweep_eq (m e:N):
   runSweep m e=bandSweep m e (β (2*2^e)) (F (2*2^e)):=by
 simp only [runSweep,dyadicBlocks_spec,pow_succ' 2 e,orbit4,shorts4]

set_option maxRecDepth 2048 in
private lemma sweep_certificate: runSweep 12 5=(87188,true):=byK

private lemma sweep_result :
   F 262144=87188 ∧ ∀ i,64 ≤ i → i<262144 → 4*i+6≤17*F i:=
 sweep_ok 12 5 87188 ((runSweep_eq 12 5).symm.trans sweep_certificate)

private def first17:N → N → N → N → Bool
 | 0,_,_,_ => true
 | len+1,n,k,c =>
     decide (17*k≤30*c) && first17 len (CL7 n) (k+1) (c+n%2)

private lemma first17_ok (len k:N)
   (h: first17 len (CL7^[k] 71) k (O k)=true):
   ∀ j,k≤j → j<k+len → 17*j≤30*O j:=by
 induction len generalizing k with
 | zero => om
 | succ len ih =>
   simp only [first17,Bool.and_eq_true,decide_eq_true_eq] at h
   intro j hlo hhi
   by_cases he: j=k
   · simpa [he] using h.1
   · apply ih (k+1) _ j byO byO
     simpa only [iter_succ',oddCount] using h.2

set_option maxRecDepth 2048 in
private lemma early_seventeen {k:N} (hk: 3≤k) (hu: k<522):
   17*k≤30*O k:=
 first17_ok 519 3 byK k hk hu

private lemma last_short {k:N} (hk: 3≤k):
   ∃ i,k+4*F i≤8*i+10 ∧ k+4*F i≤2*O k:=by
 obtain ⟨i,hi,hj⟩:=locate_block hk
 have ht:=fast_time i
 refine ⟨i,?_,(gain_at i k hi hj).1⟩
 have:=step_length (B7 i)
 rw [blockTime] at hj
 om

theorem density_of_run {n c k:N} (h: F n=c ∧ ∀ i,64≤ i → i<n → 4*i+6≤17*F i)
   (hk: 3≤k): (k≤30*c → 17*k≤30*O k) ∧ (k≤40*c → 11*k≤20*O k):=by
 by_cases he: k<522
 · have:=early_seventeen hk he; om
 obtain ⟨i,ht,hc⟩:=last_short hk
 by_cases hi: i<n
 · have:=h.2 i byO hi; om
 have hm:=F_mono (show n≤ i by om)
 rw [h.1] at hm
 om

/-- Minimum 17/30 at length 30. -/
theorem sharp_finite_density :
   O 30=17 ∧
   ∀ k,3≤k → k≤1302540 → 17*k≤30*O k:=
 ⟨byK,fun _ hk hu => (density_of_run sweep_result hk).1 byO⟩

theorem density_through_3487520 {k:N} (h: 3≤k) (u: k≤3487520):
   11*k≤20*O k:=(density_of_run sweep_result h).2 u

theorem density_through_1736720 {k:N} (hk: 3≤k) (hu: k≤1736720):
   11*k≤20*O k:=density_through_3487520 hk byO

theorem initial_density {k:N} (hk: 3≤k) (hmax: k≤109900):
   11*k≤20*O k:=density_through_1736720 hk byO

theorem density_through_871100 {k:N} (hk: 3≤k) (hend: k≤871100):
   11*k≤20*O k:=density_through_1736720 hk byO

theorem density_through_1029940 {k:N} (hk: 3≤k) (hend: k≤1029940):
   11*k≤20*O k:=density_through_1736720 hk byO

/-! A short deficit forces low-bit collisions. -/

/-- Multiplicity of a residue. -/
def lowVisits (w N a:ℕ):ℕ:=
 ((range N).filter fun j => β j%2^w=a).card

/-- Ordered equal-residue pairs, including the diagonal. -/
def lowCollisions (w N:ℕ):ℕ:=∑ a ∈ range (2^w),(lowVisits w N a)^2

private lemma hist_eq (w N:ℕ) (f:ℕ → ℕ)
   (hf: ∀ v,f (v%2^w)=f v):
   (∑ a ∈ range (2^w),lowVisits w N a*f a) =
     ∑ j ∈ range N,f (β j):=by
 simp only [lowVisits,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
 rw [sum_comm]
 apply sum_congr rfl
 intro j _
 rw [sum_ite_eq,ite_eq_left (mem_range.mpr (mod_lt _ byP)),hf]

private lemma cube_scale (k j:N) (f:N → N)
   (hf: ∀ a b,a%2^k=b%2^k → f a=f b):
   cube (k+j) f=2^j*cube k f:=by
 induction j with
 | zero => simp
 | succ j ih =>
   rw [←add_assoc,cube_repeat,ih,pow_succ',mul_assoc]
   intro a
   apply hf
   rw [pow_add,Nat.mul_add_mod_self_left]

private lemma cube_blocks (n:N) (f:N → N)
   (hf: ∀ a b,a%2^(2*n)=b%2^(2*n) → f a=f b):
   4*cube (2*n) f=fiber n 0 f+fiber n 1 f+fiber n 2 f+fiber n 3 f:=by
 have ht: cube (2*n+1+1) f=4*cube (2*n) f:=cube_scale _ 2 f hf
 rw [←ht,cube_split (2*n+1),cube_split (2*n),cube_split (2*n)]
 unfold fiber
 simp only [mul_add,←mul_assoc,Nat.reduceMul,mul_one,add_assoc,
   Nat.reduceAdd,add_zero]
 ac_rfl

private lemma wt_bound (n:N):
   6^n*cube (2*n) (wt n)≤12*41^n:=by
 let f:=wt n
 let k:=2*n
 have ha: 4*cube k f=moment n 0+moment n 1+moment n 2+moment n 3:=
   cube_blocks n f (fun _ _ => wt_mod le_rfl)
 have h:=mom_le n
 have h₀:=h.1
 have h₁:=h.2 1 byD byD
 have h₂:=h.2 2 byD byD
 have h₃:=h.2 3 byD byD
 change 6^n*cube k f≤12*41^n
 have he:=congrArg (fun x => 6^n*x) ha
 nlinarith only [he,h₀,h₁,h₂,h₃,nat0_le (41^n)]

private def localDeficit (t v:N):=4*t+1-σ (22*t) v

private lemma deficit_sq (m:N): (m+1)^2≤3*2^m:=by
 induction m with
 | zero => decide
 | succ m ih =>
   by_cases h: m<2
   · interval_cases m <;> decide
   rw [pow_succ' 2 m]
   nlinarith [show 2≤m by om]

private lemma deficit_weight (t v:N):
   2^(18*t)*(localDeficit t v)^2≤3*wt (22*t) v:=by
 let c:=σ (22*t) v
 by_cases h: c≤4*t
 · have hd: localDeficit t v=4*t-c+1:=by unfold localDeficit; dsimp [c] at *; om
   rw [hd,wt]
   change _≤3*2^(22*t-c)
   rw [show 22*t-c=18*t+(4*t-c) by om,pow_add,mul_left_comm 3]
   exact mul_le_left _ (deficit_sq _)
 · have hd: localDeficit t v=0:=by unfold localDeficit; dsimp [c] at *; om
   rw [hd]; simp

/-- Second moment on the finite cube. -/
theorem deficit_square_sum (t:N):
   (∑ v ∈ range (2^(44*t)),(localDeficit t v)^2)≤36*2^(43*t):=by
 let n:=22*t
 let A:=(6:N)^n*2^(18*t)
 let S:=∑ v ∈ range (2^(44*t)),(localDeficit t v)^2
 have hb: A*S≤36*41^n:=by
   have hi: 2^(18*t)*S≤3*cube (2*n) (wt n):=by
     dsimp only [S,cube]
     rw [show 2*n=44*t by dsimp [n]; om,mul_sum,mul_sum]
     apply sum_le_sum
     intro v _
     exact deficit_weight t v
   calc
     A*S=6^n*(2^(18*t)*S):=by rw [←mul_assoc]
     _≤6^n*(3*cube (2*n) (wt n)):=mul_le_left _ hi
     _=3*(6^n*cube (2*n) (wt n)):=by ring
     _≤3*(12*41^n):=mul_le_left _ (wt_bound n)
     _=36*41^n:=by ring
 have num: (41:N)^22≤6^22*2^18*2^43:=byK
 have hh:=pow_le_pow_left num t
 rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at hh
 change 41^n≤A*2^(43*t) at hh
 apply cancel_mul _ (show 0<A by dsimp [A]; positivity)
 exact hb.trans ((mul_le_left 36 hh).trans_eq (by ring))

private lemma total_deficit (t N:ℕ)
   (h: 2^(43*t+8)*lowCollisions (44*t) N≤N^2):
   8*(∑ j ∈ range N,localDeficit t (β j))≤3*N:=by
 have hf (v:ℕ): localDeficit t (v%2^(44*t))=localDeficit t v:=by
   unfold localDeficit
   rw [shorts_mod (k:=44*t) (by om: 2*(22*t)≤44*t) (mod_mod ..)]
 rw [←hist_eq (44*t) N _ hf]
 have hc:=sum_mul_sq_le_sq_mul_sq (range (2^(44*t)))
   (lowVisits (44*t) N) (localDeficit t)
 have hh:=hc.trans (mul_le_left _ (deficit_square_sum t))
 let z:=∑ a ∈ range (2^(44*t)),lowVisits (44*t) N a*localDeficit t a
 change z^2≤lowCollisions (44*t) N*(36*2^(43*t)) at hh
 rw [pow_add] at h
 apply Nat.mul_self_le_mul_self_iff.mp
 change (8*z)*(8*z)≤3*N*(3*N)
 nlinarith only [h,hh]

/-- Overlapping windows cost at most m² at the boundary. -/
private lemma sliding (m i:N):
   (∑ j ∈ range i,σ m (β j))≤m*(F i+m):=by
 have hsum: (∑ j ∈ range i,σ m (β j)) +
     (∑ j ∈ range i,F j)=∑ j ∈ range i,F (j+m):=by
   rw [←sum_add_distrib]; simp_rw [shorts_from_71]
 have h₁:=sum_range_add F i m
 have h₂:=sum_range_add F m i
 rw [add_comm m i] at h₂
 simp_rw [add_comm m] at h₂
 have htop: (∑ j ∈ range m,F (i+j))≤m*(F i+m):=by
   calc
     _≤∑ _j ∈ range m,(F i+m):=by
       apply sum_le_sum
       intro j hj
       have:=mem_range.mp hj
       have:=F_lip i j
       om
     _=_:=by simp
 om

theorem lowCollisions_pairs (w N:ℕ):
   lowCollisions w N=∑ i ∈ range N,
     ((range N).filter fun j => β j%2^w=β i%2^w).card:=by
 let f:=fun v => lowVisits w N (v%2^w)
 have he:=hist_eq w N f (fun v => by simp [f])
 change _=∑ j ∈ range N,f (β j)
 rw [←he]
 apply sum_congr rfl
 intro a ha
 dsimp only [f]
 rw [mod_eq_of_lt (mem_range.mp ha),sq]

private lemma collisions_anti {a b:ℕ} (hab: a≤b) (N:ℕ):
   lowCollisions b N≤lowCollisions a N:=by
 rw [lowCollisions_pairs,lowCollisions_pairs]
 apply sum_le_sum
 intro i _
 apply card_le_card
 intro j hj
 obtain ⟨hj,h⟩:=mem_filter.mp hj
 exact mem_filter.mpr ⟨hj,ModEq.of_dvd (pow_dvd 2 hab) h⟩

theorem fastCount_of_few_collisions (t N i:ℕ) (ht: 0<t)
   (hlo: N≤2*i) (hhi: i≤N) (hsize: 4*((22*t)^2+6*t) ≤ i)
   (hc: 2^(43*t+8)*lowCollisions (44*t) N≤N^2):
   2*i+3≤11*F i:=by
 have hd:=total_deficit t N hc
 have hl: (∑ j ∈ range i,localDeficit t (β j)) ≤
     ∑ j ∈ range N,localDeficit t (β j):=
   sum_le_sum_of_subset_of_nonneg (range_mono hhi) (by intros; om)
 have htally: i*(4*t+1)≤(∑ j ∈ range i,localDeficit t (β j)) +
     ∑ j ∈ range i,σ (22*t) (β j):=by
   rw [←sum_add_distrib]
   calc
     _=∑ _j ∈ range i,(4*t+1):=by simp
     _≤_:=by
       apply sum_le_sum
       intro j _
       unfold localDeficit
       om
 have hsl:=sliding (22*t) i
 have hbudget: 4*(i*(4*t+1))≤3*i+4*(22*t*(F i+22*t)):=byO
 apply cancel_mul _ ht
 nlinarith only [hbudget,hsize]

/-- One fixed width suffices at all large scales. -/
theorem density_of_fixed_collisions
   (h: ∃ t E:N,0<t ∧ ∀ e≥E,
     2^(43*t+8)*lowCollisions (44*t) (2^e)≤(2^e)^2): S0102:=by
 obtain ⟨t,E,ht,hE⟩:=h
 apply by_margin
 refine ⟨2^E+4*((22*t)^2+6*t),fun i hi => ?_⟩
 obtain ⟨e,hge,hlo,hhi⟩:=dyad (show 2^E≤ i by om)
 have:=pow2_pos E
 have he:=hge.trans (Nat.le_succ e)
 exact fastCount_of_few_collisions t (2^(e+1)) i ht (by rw [pow_succ']; om)
   hhi.le byO (hE _ he)

private lemma quadratic_fits (e:N) (he: 32≤e):
   8*((22*e)^2+6*e)≤2^e:=by
 induction e,he using Nat.le_induction with
 | base => decide
 | succ e he ih =>
   rw [pow_succ' 2 e]
   nlinarith [show 32≤e from he]

/-- Quasi-linear collision counts suffice. -/
theorem density_of_low_collisions
   (h: ∃ B E:N,∀ e≥E,lowCollisions e (2^e)≤2^(e+e/45+B)): S0102:=by
 obtain ⟨B,E,hE⟩:=h
 let M:=max E (2000*(B+51))
 apply by_margin
 refine ⟨2^M,fun i hi => ?_⟩
 obtain ⟨d,hd,hlo,hhi⟩:=dyad hi
 let e:=d+1
 have he: M≤e:=hd.trans (Nat.le_succ d)
 have hlarge:=(le_max_right E (2000*(B+51))).trans he
 have hhalf: 2^e≤2*i:=by dsimp only [e]; rw [pow_succ']; om
 let t:=(e+43)/44
 have ht: 0<t ∧ e≤44*t ∧ t≤e ∧ 43*t+8+(e+e/45+B)≤e*2:=by dsimp only [t]; om
 have hsize: 4*((22*t)^2+6*t) ≤ i:=by
   have hh:=quadratic_fits e byO
   have:=pow_le_pow_left (show 22*t≤22*e by om) 2
   om
 refine fastCount_of_few_collisions t (2^e) i ht.1 hhalf hhi.le hsize ?_
 have hc:=(collisions_anti ht.2.1 (2^e)).trans (hE e ((le_max_left ..).trans he))
 apply (mul_le_left (2^(43*t+8)) hc).trans
 rw [←pow_add,←pow_mul]
 exact pow2_le ht.2.2.2

theorem many_low_collisions_of_failure (h: ¬ S0102) (B E:N):
   ∃ e≥E,2^(e+e/45+B)<lowCollisions e (2^e):=by
 by_contra! hs
 exact h (density_of_low_collisions ⟨B,E,hs⟩)

private lemma many_visits (e B:N)
   (h: 2^(e+e/45+B)<lowCollisions e (2^e)):
   ∃ a<2^e,2^(e/45+B)<lowVisits e (2^e) a:=by
 by_contra! hs
 apply (not_le.mpr h)
 rw [lowCollisions_pairs]
 calc
   _≤∑ _i ∈ range (2^e),2^(e/45+B):=by
     apply sum_le_sum
     intro i _
     exact hs _ (mod_lt _ byP)
   _=_:=by rw [sum_const,card_range,smul_eq_mul,←pow_add,add_assoc]

private lemma copy_at {e i j:N} (hp: β i%2^e=β j%2^e)
   (d:N) (hd: d<e/2): β (i+d)%4=β (j+d)%4:=by
 have hc:=cost_eq d (β i)
 have hm:=(digit_prefix_iff d (β i) (β j)).mpr
   (ModEq.of_dvd (pow_dvd 2 (by om: μ d (β i)+2≤e)) hp)
 have hstep (x:N): β (x+d)=δ^[d] (β x):=by
   rw [orbit4,orbit4,add_comm,iter_add]
 rw [hstep,hstep]
 exact hm d le_rfl

/-- Overlapping copies with equal low bits. -/
theorem repeated_string_of_failure (h: ¬ S0102) (B E:N):
   ∃ e≥E,∃ A: Finset N,A ⊆ range (2^e) ∧ 2^(e/45+B)<A.card ∧
     ∀ i ∈ A,∀ j ∈ A,β i%2^e=β j%2^e ∧
       ∀ d<e/2,β (i+d)%4=β (j+d)%4:=by
 obtain ⟨e,he,hc⟩:=many_low_collisions_of_failure h B E
 obtain ⟨a,_,ha⟩:=many_visits e B hc
 let A:=(range (2^e)).filter fun j => β j%2^e=a
 refine ⟨e,he,A,filter_subset _ _,ha,?_⟩
 intro i hi j hj
 have hp: β i%2^e=β j%2^e:=
   (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
 exact ⟨hp,copy_at hp⟩

private def sqSum (n d:N):=fiber n d (fun v => σ n v^2)

private lemma ss_zero (n:N):
   sqSum (n+1) 0=2*(sqSum n 0+sqSum n 2) +
     4*(totalS n 0+totalS n 2)+4^(n+1):=by
 have hs: ∀ a b:N,a%2^(2*n)=b%2^(2*n) →
     σ n a^2=σ n b^2:=
   fun _ _ h => congrArg (·^2) (shorts_mod le_rfl h)
 unfold sqSum totalS
 rw [←sum_short n _ hs,show 4*(fiber n 0 (σ n)+fiber n 2 (σ n)) =
   2*(2*(fiber n 0 (σ n)+fiber n 2 (σ n))) by ring,
   ←sum_short n (σ n) (fun _ _ => shorts_mod le_rfl)]
 have he: 4^(n+1)=∑ _i ∈ range (2^(2*(n+1))),(1:N):=by
   rw [pow_mul]; simp
 unfold fiber cube
 rw [he,mul_sum,←sum_add_distrib,←sum_add_distrib]
 apply sum_congr rfl
 intro a _
 simp only [digitShorts,add_zero,Nat.mul_mod_right,↓reduceIte]
 ring

private lemma ss_long (n d:N) (hd: 0<d) (hf: d<4):
   sqSum (n+1) d=sqSum n 0+sqSum n 1+
     sqSum n 2+sqSum n 3:=by
 unfold sqSum
 rw [←sum_long n d hd hf _ (fun _ _ h => congrArg (·^2) (shorts_mod le_rfl h))]
 unfold fiber
 apply congrArg (cube _)
 funext a
 change σ (n+1) (4*a+d)^2=σ n (δ (4*a+d))^2
 rw [digitShorts,ite_eq_right (by om: (4*a+d)%4≠0),zero_add]

private lemma sqSum_exact (n:N):
   81*sqSum n 0+96*n+24=(9*n^2+78*n+24)*4^n ∧
   ∀ d,0<d → d<4 →
     81*sqSum n d+36*4^n=(9*n^2+6*n)*4^n+48*n+36:=by
 induction n with
 | zero => simp [sqSum,fiber,cube,digitShorts]
 | succ n ih =>
   have h₀:=ih.1
   have h₁:=ih.2 1 byD byD
   have h₂:=ih.2 2 byD byD
   have h₃:=ih.2 3 byD byD
   constructor
   · rw [ss_zero,pow_succ' 4 n]
     nlinarith only [h₀,h₂,(totalS_eq n).1,(totalS_eq n).2 2 byD byD]
   · intro d hd hf
     rw [ss_long n d hd hf,pow_succ' 4 n]
     nlinarith only [h₀,h₁,h₂,h₃]

private def deviation (m v:N):=(m-3*σ m v)+(3*σ m v-m)

private lemma dev_eq (n v:N):
   deviation n v^2+6*n*σ n v=n^2+9*σ n v^2:=by
 let c:=σ n v
 change (n-3*c+(3*c-n))^2+6*n*c=n^2+9*c^2
 rcases le_total n (3*c) with h|h
 · rw [Nat.sub_eq_zero_of_le h,zero_add]
   have he: 3*c-n+n=3*c:=byO
   nlinarith [congrArg (·^2) he,congrArg (fun z => z*n) he]
 · rw [Nat.sub_eq_zero_of_le h,add_zero]
   have he: n-3*c+3*c=n:=byO
   nlinarith [congrArg (·^2) he,congrArg (fun z => z*c) he]

/-- Exact mean square of the centered short count. -/
theorem exact_square_deviation (n:N):
   9*(∑ v ∈ range (2^(2*n)),deviation n v^2)+21*4^n =
     30*n*4^n+6*n+21:=by
 have hm:=cube_blocks n (σ n) (fun _ _ => shorts_mod le_rfl)
 have hq:=cube_blocks n (fun v => σ n v^2)
   (fun _ _ h => congrArg (·^2) (shorts_mod le_rfl h))
 change _=totalS n 0+totalS n 1+totalS n 2+totalS n 3 at hm
 change _=sqSum n 0+sqSum n 1+sqSum n 2+sqSum n 3 at hq
 have hm': 36*cube (2*n) (σ n)+4*4^n=12*n*4^n+4:=by
   obtain ⟨h₀,h⟩:=totalS_eq n
   nlinarith only [hm,h₀,h 1 byD byD,h 2 byD byD,
     h 3 byD byD]
 have hq': 324*cube (2*n) (fun v => σ n v^2)+84*4^n =
     (36*n^2+96*n)*4^n+48*n+84:=by
   obtain ⟨h₀,h⟩:=sqSum_exact n
   nlinarith only [hq,h₀,h 1 byD byD,h 2 byD byD,
     h 3 byD byD]
 have hh:=sum_congr (s₁:=range (2^(2*n))) rfl
   (fun v _ => dev_eq n v)
 rw [sum_add_distrib,sum_add_distrib,←mul_sum,
   ←mul_sum,sum_const,card_range,smul_eq_mul,
   show (2:N)^(2*n)=4^n by rw [pow_mul]; rfl] at hh
 simp only [cube,show (2:N)^(2*n)=4^n by rw [pow_mul]; rfl] at hm' hq' ⊢
 nlinarith only [hh,hq',congrArg (fun z => z*n) hm']

private lemma dev_bound (n w:N) (hw: 2*n≤w):
   cube w (fun v => deviation n v^2)≤4*n*2^w:=by
 induction w,hw using Nat.le_induction with
 | base =>
   have h:=exact_square_deviation n
   have le: n<4^n:=Nat.lt_of_lt_of_le lt_two_pow_self
     (pow_le_pow_left (by decide: 2≤4) n)
   unfold cube
   simp only [show (2:N)^(2*n)=4^n by rw [pow_mul]; rfl] at h ⊢
   nlinarith only [h,le,show 0<(4:N)^n by positivity,nat0_le (n*4^n)]
 | succ w hw ih =>
   have hr (a:N): deviation n (2^w+a)^2=deviation n a^2:=by
     have hm: (2^w+a)%2^w=a%2^w:=by rw [Nat.add_mod,Nat.mod_self,zero_add,mod_mod]
     unfold deviation
     rw [shorts_mod hw hm]
   rw [cube_repeat w _ hr,pow_succ' 2 w]
   nlinarith only [ih]

/-- Distinct low residues. -/
def lowWords (w i:N): Finset N:=
 (range i).image (fun j => β j%2^w)

private lemma lowWords_subset (w i:N): lowWords w i ⊆ range (2^w):=by
 intro a ha
 obtain ⟨j,_,rfl⟩:=mem_image.mp ha
 exact mem_range.mpr (mod_lt _ byP)

private lemma rep_sum (w i n:N) (hw: 2*n≤w):
   (∑ a ∈ lowWords w i,σ n a)≤n*(F i+n):=by
 have hf (v:N): σ n (v%2^w)=σ n v:=shorts_mod hw (mod_mod ..)
 apply le_trans _ (sliding n i)
 rw [←hist_eq w i _ hf]
 apply le_trans _ (sum_le_sum_of_subset (lowWords_subset w i))
 apply sum_le_sum
 intro a ha
 obtain ⟨j,hj,h⟩:=mem_image.mp ha
 have ho: 0<lowVisits w i a:=card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
 exact Nat.le_mul_of_pos_left _ ho

theorem support_inequality (w i n:N) (hw: 2*n≤w):
   (n*(lowWords w i).card-3*(n*(F i+n)))^2 ≤ i*(4*n*2^w):=by
 let A:=lowWords w i
 have hA: A.card ≤ i:=(card_image_le (s:=range i)
   (f:=fun j => β j%2^w)).trans_eq (card_range i)
 have hh: n*A.card≤(∑ a ∈ A,deviation n a)+3*(∑ a ∈ A,σ n a):=by
   rw [mul_sum,←sum_add_distrib]
   calc
     _=∑ _a ∈ A,n:=by simp [mul_comm]
     _≤_:=sum_le_sum (fun a _ => by unfold deviation; om)
 have hc:=sum_mul_sq_le_sq_mul_sq A (fun _ => (1:N)) (deviation n)
 simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hc
 have ht:=rep_sum w i n hw
 change (∑ a ∈ A,σ n a)≤_ at ht
 change (n*A.card-3*(n*(F i+n)))^2≤_
 apply (pow_le_pow_left (show n*A.card-3*(n*(F i+n)) ≤
     ∑ a ∈ A,deviation n a by om) 2).trans
 exact hc.trans (Nat.mul_le_mul hA
   ((sum_le_sum_of_subset (lowWords_subset w i)).trans (dev_bound n w hw)))

private lemma margin (w i n:N) (hw: 2*n≤w)
   (hn: 0<n) (hi: 8192*n ≤ i) (hscale: 262144*2^w≤n*i)
   (h: 11*i≤20*(lowWords w i).card): 2*i+3≤11*F i:=by
 let z:=n*(lowWords w i).card-3*(n*(F i+n))
 have hh: z^2 ≤ i*(4*n*2^w):=support_inequality w i n hw
 have hs: (256*z)^2≤(n*i)^2:=by
   calc
     _≤256^2*(i*(4*n*2^w)):=by rw [mul_pow]; exact mul_le_left _ hh
     _=n*i*(262144*2^w):=by ring
     _≤n*i*(n*i):=mul_le_left _ hscale
     _=_:=by ring
 rw [sq,sq,Nat.mul_self_le_mul_self_iff] at hs
 have hlin: 256*(lowWords w i).card≤768*(F i+n)+i:=by
   apply cancel_mul _ (by om: 0<n)
   have hh': n*(lowWords w i).card≤z+3*(n*(F i+n)):=by dsimp [z]; om
   nlinarith only [hs,hh']
 om

private lemma grow {w v:N} (i:N) (hv: w≤v):
   (lowWords w i).card≤(lowWords v i).card:=by
 have he: (lowWords v i).image (·%2^w)=lowWords w i:=by
   simp only [lowWords,image_image,comp_def,
     mod_dvd _ (pow_dvd 2 hv)]
 rw [←he]
 exact card_image_le

private lemma support_lip (w i j:N) (h: i≤j):
   (lowWords w i).card≤(lowWords w j).card ∧
   (lowWords w j).card≤(lowWords w i).card+(j-i):=by
 refine ⟨card_le_card (image_mono _ (range_mono h)),?_⟩
 have hu: range j=range i ∪ (range (j-i)).map (addLeftEmbedding i):=
   (congrArg range (Nat.add_sub_of_le h)).symm.trans (range_add_eq_union ..)
 unfold lowWords
 rw [hu,image_union]
 apply (card_union_le ..).trans
 apply Nat.add_le_add_left
 exact (card_image_le.trans_eq (card_map _)).trans_eq (card_range _)

/-- Allow order N log N labels. -/
def sampleWidth (e:N):=e+1+(log 2 e-22)

/-- 71% distinct labels suffice, even with the rest concentrated. -/
theorem density_of_distinct_words
   (h: ∃ E:N,∀ e≥E,71*2^e≤100*(lowWords (sampleWidth e) (2^e)).card):
   S0102:=by
 obtain ⟨E,hE⟩:=h
 let M:=max E (2^22)
 apply by_margin
 refine ⟨2^M,fun i hi => ?_⟩
 obtain ⟨e,he,hlo,hhi⟩:=dyad hi
 have hlarge: 2^22≤e:=(le_max_right ..).trans he
 let w:=sampleWidth (e+1)
 have hg: sampleWidth e≤w:=by
   have hlog: log 2 e≤log 2 (e+1):=Nat.log_mono_right (Nat.le_succ e)
   dsimp only [w,sampleWidth]; om
 have h₁:=hE e ((le_max_left ..).trans he)
 have h₂:=hE (e+1) (by have:=(le_max_left E (2^22)).trans he; om)
 have h₃:=grow (2^e) hg
 have h₄:=(support_lip w _ _ hlo).1
 have h₅:=(support_lip w _ _ hhi.le).2
 have hs: 11*i≤20*(lowWords w i).card:=by
   change 71*2^(e+1)≤100*(lowWords w (2^(e+1))).card at h₂
   rw [pow_succ' 2 e] at h₂ h₅ hhi
   om
 let d:=log 2 (e+1)-22
 let n:=2^(20+d)
 have hn: 4*n≤e+1:=by
   have hl: 22≤log 2 (e+1):=(le_log_iff_pow_le byD byO).mpr byO
   calc
     _=2^(2+(20+d)):=by rw [pow_add]; rfl
     _=2^log 2 (e+1):=by congr 1; dsimp only [d]; om
     _≤_:=pow_log_le_self _ byO
 have heq: w=e+(2+d):=by dsimp only [w,sampleWidth,d]; om
 apply margin w i n byO (by dsimp only [n]; positivity) _ _ hs
 · have hh:=quadratic_fits e byO
   nlinarith only [hh,hlo,hn,hlarge]
 · rw [heq,pow_add,pow_add 2 2 d]
   dsimp only [n]
   rw [pow_add 2 20 d]
   calc
     _=(2^20*2^d)*2^e:=by ring
     _≤_:=mul_le_left _ hlo

theorem density_of_fixed_extra_bits (c:N)
   (h: ∃ E:N,∀ e≥E,71*2^e≤100*(lowWords (e+c) (2^e)).card):
   S0102:=by
 obtain ⟨E,hE⟩:=h
 apply density_of_distinct_words
 refine ⟨max E (2^(c+22)),fun e he => ?_⟩
 have ht: 2^(c+22)≤e:=(le_max_right ..).trans he
 have hl: c+22≤log 2 e:=(le_log_iff_pow_le byD
   (Nat.ne_of_gt (lt_of_lt_of_le byP ht))).mpr ht
 exact (hE _ ((le_max_left ..).trans he)).trans (mul_le_left _
   (grow _ (by unfold sampleWidth; om)))

/-- Positions in classes of size above K. -/
def crowded (w N K:ℕ): Finset ℕ:=
 (range N).filter fun j => K<lowVisits w N (β j%2^w)

private def thinFlag (t a:N):N:=if σ (44*t) a<9*t then 1 else 0

private lemma thinFlag_mod (t v:N): thinFlag t (v%2^(88*t))=thinFlag t v:=by
 unfold thinFlag
 rw [shorts_mod (k:=88*t) (by om: 2*(44*t)≤88*t) (mod_mod ..)]

private lemma thinFlag_sum (t:N):
   cube (88*t) (thinFlag t)≤12*2^(87*t):=by
 let n:=44*t
 have hs: 2^(35*t)*cube (88*t) (thinFlag t)≤cube (2*n) (wt n):=by
   unfold cube
   rw [mul_sum,show 2*n=88*t by dsimp [n]; om]
   apply sum_le_sum
   intro a _
   unfold thinFlag wt
   split
   · rw [mul_one]
     exact pow2_le (by dsimp [n]; om)
   · rw [mul_zero]; exact nat0_le _
 have num: (41:N)^44≤6^44*2^35*2^87:=byK
 have hb:=pow_le_pow_left num t
 rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at hb
 change 41^n≤6^n*2^(35*t)*2^(87*t) at hb
 apply cancel_mul _ (show 0<6^n*2^(35*t) by positivity)
 rw [mul_assoc (6^n)]
 exact (mul_le_left _ hs).trans ((wt_bound n).trans
   ((mul_le_left 12 hb).trans_eq (by ring)))

private lemma visits_refine {w e:ℕ} (he: e≤w) (N v:ℕ):
   lowVisits w N (v%2^w)≤lowVisits e N (v%2^e):=by
 apply card_le_card
 intro j hj
 obtain ⟨hj,h⟩:=mem_filter.mp hj
 exact mem_filter.mpr ⟨hj,ModEq.of_dvd (pow_dvd 2 he) h⟩

private lemma thin_le (e N K t:ℕ) (he: e≤88*t):
   (∑ j ∈ range N,thinFlag t (β j)) ≤
     (crowded e N K).card+K*(12*2^(87*t)):=by
 let w:=88*t
 let f:=fun a => if lowVisits w N (a%2^w)≤K then thinFlag t a else 0
 have hf (a:ℕ): f (a%2^w)=f a:=by
   simp only [f,w,mod_mod,thinFlag_mod]
 have small: (∑ j ∈ range N,f (β j))≤K*(12*2^(87*t)):=by
   rw [←hist_eq w N _ hf]
   apply le_trans _ (mul_le_left K (thinFlag_sum t))
   unfold cube
   rw [mul_sum]
   apply sum_le_sum
   intro a ha
   have hw: a<2^w:=mem_range.mp ha
   dsimp only [f]
   rw [mod_eq_of_lt hw]
   split
   · exact mul_le_right _ ‹_›
   · rw [mul_zero]; om
 apply le_trans _ (Nat.add_le_add_left small _)
 unfold crowded
 rw [card_filter,←sum_add_distrib]
 apply sum_le_sum
 intro j _
 split
 · unfold thinFlag; split <;> om
 · rename_i hn
   have hl:=(visits_refine he N (β j)).trans (not_lt.mp hn)
   dsimp only [f]
   rw [ite_eq_left hl,zero_add]

private lemma thin_cost (i t:N) (ht: 0<t):
   9*i≤9*(∑ j ∈ range i,thinFlag t (β j))+44*(F i+44*t):=by
 have hs: 9*t*i≤9*t*(∑ j ∈ range i,thinFlag t (β j)) +
     ∑ j ∈ range i,σ (44*t) (β j):=by
   rw [mul_sum,←sum_add_distrib]
   calc
     _=∑ _j ∈ range i,9*t:=by simp [mul_comm]
     _≤_:=by
       apply sum_le_sum
       intro j _
       unfold thinFlag
       split <;> simp only [mul_one,mul_zero] <;> om
 have hh:=sliding (44*t) i
 apply cancel_mul _ ht
 nlinarith only [hs,hh]

/-- Allow arbitrary multiplicities on 1/19 of the positions. -/
theorem fastCount_of_few_crowded (e i:N) (he: 100000≤e)
   (h₁: 2^e≤2*i) (h₂: i≤2^e)
   (hc: 19*(crowded e (2^e) (2^(e/100))).card≤2^e):
   2*i+3≤11*F i:=by
 let t:=(e+87)/88
 have htop: 0<t ∧ e≤88*t ∧ t≤e ∧ 14+e/100+87*t≤e:=by dsimp only [t]; om
 have hbound: 1024*(2^(e/100)*(12*2^(87*t)))≤2^e:=by
   calc
     _=(1024*12)*(2^(e/100)*2^(87*t)):=by ring
     _≤2^14*(2^(e/100)*2^(87*t)):=mul_le_right _ byD
     _=2^(14+e/100+87*t):=by rw [pow_add,pow_add]; ring
     _≤_:=pow2_le htop.2.2.2
 have hu:=thin_le e (2^e) (2^(e/100)) t htop.2.1
 have hl: (∑ j ∈ range i,thinFlag t (β j)) ≤
     ∑ j ∈ range (2^e),thinFlag t (β j):=
   sum_le_sum_of_subset (range_mono h₂)
 have hsize: 100000*(t+1) ≤ i:=by
   have hh:=quadratic_fits e byO
   have ht:=htop.2.2.1
   nlinarith only [h₁,hh,ht,he]
 have:=thin_cost i t htop.1
 om

theorem crowded_mass_of_failure (h: ¬ S0102) (E:N):
   ∃ e≥E,2^e<19*(crowded e (2^e) (2^(e/100))).card:=by
 by_contra! hs
 apply h
 let M:=max E 100000
 apply by_margin
 refine ⟨2^M,fun i hi => ?_⟩
 obtain ⟨d,hd,hl,hu⟩:=dyad hi
 have he:=hd.trans (Nat.le_succ d)
 exact fastCount_of_few_crowded (d+1) i ((le_max_right ..).trans he)
   (by rw [pow_succ']; om) hu.le (hs _ ((le_max_left ..).trans he))

/-- Ignore the most recent D positions. -/
def distantRepeats (w N K D:ℕ): Finset ℕ:=
 (range N).filter fun j => K<lowVisits w (j-D) (β j%2^w)

private lemma entries (A: Finset N) (K D:N)
   (h: ∀ i ∈ A,(A.filter fun j => j < i-D).card≤K):
   A.card≤K+D+1:=by
 by_cases ha: A.Nonempty
 · let b:=A.max' ha
   have hu: A ⊆ (A.filter fun j => j<b-D) ∪ Icc (b-D) b:=by
     intro j hj
     by_cases hl: j<b-D
     · exact mem_union_left _ (mem_filter.mpr ⟨hj,hl⟩)
     · exact mem_union_right _ (mem_Icc.mpr ⟨not_lt.mp hl,le_max' A j hj⟩)
   have:=(card_le_card hu).trans (card_union_le ..)
   rw [Nat.card_Icc] at this
   have:=h b (max'_mem A ha)
   om
 · simp [not_nonempty_iff_eq_empty.mp ha]

private lemma charge {w N H L:ℕ} {A: Finset ℕ}
   (ha: A ⊆ crowded w N H)
   (hl: ∀ a,(A.filter fun j => β j%2^w=a).card≤L):
   H*A.card≤N*L:=by
 calc
   _=∑ _j ∈ A,H:=by simp [mul_comm]
   _≤∑ j ∈ A,lowVisits w N (β j%2^w):=by
     apply sum_le_sum
     intro j hj
     exact (mem_filter.mp (ha hj)).2.le
   _=∑ i ∈ range N,(A.filter fun j => β j%2^w=β i%2^w).card:=by
     simp only [lowVisits,card_filter]
     rw [sum_comm]
     simp only [eq_comm]
   _≤∑ _i ∈ range N,L:=sum_le_sum fun i _ => hl _
   _=_:=by simp

/-- At most K+D+1 exceptions per class. -/
theorem distant_exception_bound (w N H K D:ℕ):
   H*((crowded w N H) \ (distantRepeats w N K D)).card≤N*(K+D+1):=by
 apply charge sdiff_subset
 intro a
 apply entries
 intro i hi
 obtain ⟨hi,he⟩:=mem_filter.mp hi
 obtain ⟨hh,hn⟩:=mem_sdiff.mp hi
 have hl: lowVisits w (i-D) a≤K:=by
   by_contra! h
   exact hn (mem_filter.mpr ⟨(mem_filter.mp hh).1,by rwa [he]⟩)
 apply le_trans _ hl
 apply card_le_card
 intro j hj
 obtain ⟨hj,lt⟩:=mem_filter.mp hj
 exact mem_filter.mpr ⟨mem_range.mpr lt,(mem_filter.mp hj).2⟩

theorem distant_repeats_of_failure (h: ¬ S0102) (E:N):
   ∃ e≥E, let K:=2^(e/100-10)
          2^e<20*(distantRepeats e (2^e) K K).card:=by
 obtain ⟨e,he,hc⟩:=crowded_mass_of_failure h (max E 1100)
 refine ⟨e,(le_max_left ..).trans he,?_⟩
 have he': 1100≤e:=(le_max_right ..).trans he
 let K:=2^(e/100-10)
 let A:=crowded e (2^e) (2^(e/100))
 let B:=distantRepeats e (2^e) K K
 have hs: 400*(K+K+1)≤2^(e/100):=by
   have hk: 2≤K:=Nat.le_self_pow (by om: e/100-10≠0) 2
   have hh: 2^(e/100)=1024*K:=by
     rw [show e/100=10+(e/100-10) by om,pow_add]
     rfl
   om
 have hx: 400*(A \ B).card≤2^e:=by
   apply cancel_mul _ (by om: 0<K+K+1)
   calc
     _=400*(K+K+1)*(A \ B).card:=by ring
     _≤2^(e/100)*(A \ B).card:=mul_le_right _ hs
     _≤_:=(distant_exception_bound ..).trans_eq (mul_comm ..)
 have hu: A.card≤(A \ B).card+B.card:=by
   calc
     _≤((A \ B) ∪ B).card:=card_le_card fun j hj =>
       mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨hj,hn⟩)
     _≤_:=card_union_le ..
 change 2^e<19*A.card at hc
 change 2^e<20*B.card
 om

theorem disjoint_copies_of_failure (h: ¬ S0102) (E:N):
   ∃ e≥E,∃ A: Finset N,A ⊆ range (2^e) ∧ 2^e<20*A.card ∧
     ∀ i ∈ A,∃ T: Finset N,2^(e/100-10)/e<T.card ∧
       (∀ j ∈ T,j+e < i ∧ β j%2^e=β i%2^e ∧
         ∀ d<e/2,β (j+d)%4=β (i+d)%4) ∧
       ∀ j ∈ T,∀ k ∈ T,j<k → j+e≤k:=by
 obtain ⟨e,he,hc⟩:=distant_repeats_of_failure h (max E 4200)
 have he': 4200≤e:=(le_max_right ..).trans he
 let K:=2^(e/100-10)
 have hk: e≤K:=by
   have hf:=quadratic_fits (e/100-10) byO
   have hh: e≤100*(e/100-10)+1100:=byO
   have hz: 32≤e/100-10:=byO
   unfold K
   generalize e/100-10=z at hf hh hz ⊢
   nlinarith only [hf,hh,hz]
 refine ⟨e,(le_max_left ..).trans he,distantRepeats e (2^e) K K,filter_subset _ _,hc,?_⟩
 intro i hi
 let S:=(range (i-K)).filter fun j => β j%2^e=β i%2^e
 have hS: K<S.card:=(mem_filter.mp hi).2
 obtain ⟨r,_,hr⟩:=exists_lt_card_fiber_of_mul_lt_card_of_maps_to
   (s:=S) (t:=range e) (f:=fun j => j%e) (n:=K/e)
   (fun _ _ => mem_range.mpr (mod_lt _ byO))
   (by rw [card_range]; exact lt_of_le_of_lt (Nat.mul_div_le K e) hS)
 refine ⟨_,hr,?_,?_⟩
 · intro j hj
   obtain ⟨hj,hp⟩:=mem_filter.mp (mem_filter.mp hj).1
   have:=mem_range.mp hj
   exact ⟨byO,hp,copy_at hp⟩
 · intro j hj k hk' hjk
   have hm: j ≡ k [MOD e]:=
     (mem_filter.mp hj).2.trans (mem_filter.mp hk').2.symm
   have:=Nat.le_of_dvd (by om: 0<k-j) ((Nat.modEq_iff_dvd' hjk.le).mp hm)
   om

/-- Discard the first K occurrences per color and word after the cutoff R. -/
theorem colored_recurrence {α: Type} [DecidableEq α] (C: Finset α) (f:ℕ → α)
   (w N H K R:ℕ) (hf: ∀ i<N,f i ∈ C) (hh: 400*(C.card*(K+R+1))≤H)
   (hc: N<19*(crowded w N H).card):
   ∃ A ⊆ range N,N<20*A.card ∧
     ∀ i ∈ A,∃ T: Finset ℕ,K<T.card ∧ ∀ j ∈ T,R≤j ∧ j < i ∧ f j=f i ∧
       β j%2^w=β i%2^w:=by
 let S:=crowded w N H
 let past:=fun i => (Ico R i).filter fun j =>
   f j=f i ∧ β j%2^w=β i%2^w
 let A:=S.filter fun i => K<(past i).card
 let B:=S \ A
 have hb: H*B.card≤N*(C.card*(K+R+1)):=by
   apply charge (show B⊆S from sdiff_subset)
   intro a
   let U:=B.filter fun j => β j%2^w=a
   have hm: Set.MapsTo f (↑U) (↑C):=fun j hj =>
     hf j (mem_range.mp (mem_filter.mp
       (mem_sdiff.mp (mem_filter.mp hj).1).1).1)
   change U.card≤_
   rw [card_eq_sum_card_fiberwise hm]
   apply le_trans (sum_le_sum (g:=fun _ => K+R+1) ?_) (by simp)
   intro c _
   apply entries _ (K+R) 0
   intro i hi
   obtain ⟨hi,hi'⟩:=mem_filter.mp hi
   obtain ⟨hi,he⟩:=mem_filter.mp hi
   have hsmall: (past i).card≤K:=by
     by_contra! hn
     exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hn⟩)
   let V:=(U.filter fun j => f j=c).filter fun j => j < i
   have sub: V ⊆ range R ∪ past i:=by
     intro j hj
     obtain ⟨hj,hl⟩:=mem_filter.mp hj
     obtain ⟨hj,hf'⟩:=mem_filter.mp hj
     by_cases ht: j<R
     · exact mem_union_left _ (mem_range.mpr ht)
     · exact mem_union_right _ (mem_filter.mpr
         ⟨mem_Ico.mpr ⟨byO,byO⟩,hf'.trans hi'.symm,
           (mem_filter.mp hj).2.trans he.symm⟩)
   have hs:=(card_le_card sub).trans (card_union_le ..)
   rw [card_range] at hs
   change V.card≤_
   om
 have hl: 400*B.card≤N:=by
   by_cases hp: C.card*(K+R+1)=0
   · have hN: N≠0:=by intro hn; subst N; simp [crowded] at hc
     have:=card_pos.mpr (show C.Nonempty from ⟨_,hf 0 byO⟩)
     exact ((Nat.ne_of_gt (Nat.mul_pos this byO)) hp).elim
   apply cancel_mul _ (Nat.pos_of_ne_zero hp)
   calc
     _=400*(C.card*(K+R+1))*B.card:=by ring
     _≤H*B.card:=mul_le_right _ hh
     _≤_:=hb.trans_eq (mul_comm ..)
 have hs: B.card+A.card=S.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
 change N<19*S.card at hc
 refine ⟨A,fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1,byO,?_⟩
 intro i hi
 refine ⟨past i,(mem_filter.mp hi).2,?_⟩
 intro j hj
 obtain ⟨hj,he⟩:=mem_filter.mp hj
 exact ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2,he⟩

/-- Align at the leading one. -/
def leading (w i:N):=U7 i >>> (F i+2-w)

private lemma leading_width {w i:N} (hw: 0<w) (hi: w≤F i+2):
   2^(w-1)≤leading w i ∧ leading w i<2^w:=by
 have hl: 2≤U7 i >>> F i:=by
   have hs:=prefix_transport 0 i
   rw [zero_add,show F 0=0 by rfl,Nat.sub_zero,show U7 0=3 by decide] at hs
   have h: Λ^[i] 3=2 ∨ Λ^[i] 3=3:=by
     clear hi hs
     induction i with
     | zero => exact Or.inr rfl
     | succ i ih =>
       rw [iter_succ']
       rcases ih with h|h <;> rw [h] <;> decide
   om
 rw [shr_div,Nat.le_div_iff_mul_le byP] at hl
 unfold leading
 rw [shr_div,Nat.le_div_iff_mul_le byP,
   Nat.div_lt_iff_lt_mul byP,←pow_add,←pow_add,
   show w-1+(F i+2-w)=F i+1 by om,
   show w+(F i+2-w)=F i+2 by om,pow_succ' 2 (F i)]
 exact ⟨hl,xor_lt_two_pow (word_width i) (Nat.one_lt_two_pow byO)⟩

/-- The top w bits have exact period the least power of two≥w. -/
theorem leading_eq_iff {w b i j:N} (h₁: 2^b<w) (h₂: w≤2^(b+1))
   (hj: w≤F j+2) (hji: j ≤ i):
   leading w i=leading w j ↔ 2^(b+1) ∣ i-j:=by
 have ht:=prefix_transport j (i-j)
 rw [Nat.add_sub_of_le hji] at ht
 have he: leading w i=Λ^[i-j] (leading w j):=by
   have:=F_mono hji
   unfold leading
   rw [show F i+2-w=F i-F j+(F j+2-w) by om,
     shiftRight_add,ht,iter_shr]
 obtain ⟨hl,hu⟩:=leading_width byO hj
 have hper: IsPeriodicPt Λ (2^(b+1)) (leading w j):=
   linear_period (hu.trans_le (pow2_le h₂))
 obtain ⟨k,hk,hm⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hper.minimalPeriod_dvd
 have hk': k=b+1:=by
   by_contra! hn
   have hd: IsPeriodicPt Λ (2^b) (leading w j):=
     isPeriodicPt_iff_minimalPeriod_dvd.mpr (hm ▸ pow_dvd 2 (by om: k≤b))
   exact (not_lt.mpr ((pow2_le
     (by om: 2^b≤w-1)).trans hl)) ((linear_period_iff b _).mp hd)
 rw [he]
 change IsPeriodicPt Λ (i-j) (leading w j) ↔ _
 rw [isPeriodicPt_iff_minimalPeriod_dvd,hm,hk']

/-- Equal high and low parts cannot cover a flat word. -/
theorem flat_gap_bound {w b i j:N} (hji: j < i) (hf: F i=F j)
   (hd: 2^b ∣ i-j) (hw: β j%2^w=β i%2^w):
   w+2^b<F j+2:=by
 by_contra! hn
 have hu: U7 j >>> w<2^(2^b):=by
   rw [shr_div,Nat.div_lt_iff_lt_mul byP,←pow_add,add_comm]
   exact (xor_lt_two_pow (word_width j) (Nat.one_lt_two_pow byO)).trans_le
     (pow2_le hn)
 have ht:=prefix_transport j (i-j)
 rw [Nat.add_sub_of_le hji.le,hf,Nat.sub_self,Nat.shiftRight_zero] at ht
 obtain ⟨d,hd⟩:=hd
 have he: U7 j >>> w=U7 i >>> w:=by
   rw [ht,iter_shr,hd,iterate_mul,iterate_fixed (linear_period hu)]
 rw [shr_div,shr_div] at he
 have hl: U7 j%2^w=U7 i%2^w:=by
   simp only [U7,xor_mod,(low_iff w _ _).mp hw]
 have hh:=Nat.mod_add_div (U7 j) (2^w)
 rw [hl,he,Nat.mod_add_div] at hh
 unfold U7 at hh
 rw [xor_comm7 _ 1,xor_comm7 (W j) 1] at hh
 exact hji.ne (W_inj (xor_cancel_left hh)).symm

/-- Simultaneous returns at both ends for over 5% of positions. -/
theorem aligned_returns_of_failure (h: ¬ S0102) (E:N):
   ∃ e≥E, let q:=2^(e/600)
          ∃ A ⊆ range (2^e),2^e<20*A.card ∧
            ∀ i ∈ A,∃ T: Finset N,q^2<T.card ∧ ∀ j ∈ T,
              q^2≤j ∧ j < i ∧ q*(i-j)<2^e ∧ q ∣ i-j ∧ q ∣ F i-F j ∧
              leading q j=leading q i ∧ β j%2^e=β i%2^e:=by
 obtain ⟨e,he,hc⟩:=crowded_mass_of_failure h (max E 6600)
 have he': 6600≤e:=(le_max_right ..).trans he
 let m:=e/600
 let q:=2^m
 let L:=2^(e-m)
 have hm: 11≤m ∧ 6*m≤e/100 ∧ m≤e:=by dsimp [m]; om
 have hq: 2048≤q:=pow2_le hm.1
 have hp: 0<q:=byO
 have hl: 0<L:=by dsimp [L]; positivity
 have hn: q*L=2^e:=by dsimp [q,L]; rw [←pow_add,Nat.add_sub_of_le hm.2.2]
 let C:=range q ×ˢ (range q ×ˢ range q)
 let f:=fun i => (i/L,i%q,F i%q)
 have hf: ∀ i<2^e,f i ∈ C:=by
   intro i hi
   simp only [f,C,mem_product,mem_range,Nat.div_lt_iff_lt_mul hl,hn]
   exact ⟨hi,mod_lt _ hp,mod_lt _ hp⟩
 have hb: 400*(C.card*(q^2+q^2+1))≤2^(e/100):=by
   simp only [C,card_product,card_range]
   calc
     _≤1200*q^5:=by
       have ht: q^2+q^2+1≤3*q^2:=by nlinarith
       nlinarith only [mul_le_left (q^3) ht]
     _≤q*q^5:=mul_le_right _ byO
     _=2^(6*m):=by rw [mul_comm 6,pow_mul]; dsimp [q]; ring
     _≤_:=pow2_le hm.2.1
 obtain ⟨A,ha,ht,hs⟩:=colored_recurrence C f e (2^e) _ (q^2) (q^2) hf hb hc
 refine ⟨e,(le_max_left ..).trans he,A,ha,ht,?_⟩
 intro i hi
 obtain ⟨T,ht',hu⟩:=hs i hi
 refine ⟨T,ht',?_⟩
 intro j hj
 obtain ⟨hj',hji,heq,hw⟩:=hu j hj
 simp only [f,Prod.mk.injEq] at heq
 have hd:=(Nat.modEq_iff_dvd' hji.le).mp (show j ≡ i [MOD q] from heq.2.1)
 have hg:=(Nat.modEq_iff_dvd' (F_mono hji.le)).mp
   (show F j ≡ F i [MOD q] from heq.2.2)
 have hgap: i-j<L:=by
   have h₁:=Nat.div_add_mod j L
   rw [heq.1] at h₁
   have:=Nat.div_add_mod i L
   have:=mod_lt i hl
   om
 have hwidth: q≤F j+2:=by
   have hh:=fastCount_dyadic_quadratic j
   by_contra! hlt
   have:=pow_le_pow_left hlt.le 2
   om
 have hpow: 2^(m-1+1)=q:=by rw [Nat.sub_add_cancel (by om: 1≤m)]
 have hhalf: 2^(m-1)<q:=Nat.pow_lt_pow_right byD (by om: m-1<m)
 exact ⟨hj',hji,(Nat.mul_lt_mul_of_pos_left hgap hp).trans_eq hn,hd,hg,
   ((leading_eq_iff hhalf hpow.ge hwidth hji.le).mpr (by rwa [hpow])).symm,hw⟩

/-- Repetition costs short blocks, with a penalty on flat intervals. -/
theorem repeat_cost {i j n b:N} (hij: i<j) (hd: 2^b ∣ j-i)
   (h: ∀ d≤n,β (i+d)%4=β (j+d)%4):
   2*n+1+(if F i=F j then 2^b else 0)≤F (j+n):=by
 let w:=μ n (β j)+2
 have hw: β i%2^w=β j%2^w:=by
   symm
   apply (digit_prefix_iff n _ _).mp
   intro d he
   have ht (x:N): β (x+d)=δ^[d] (β x):=by
     rw [orbit4,orbit4,add_comm,iter_add]
   rw [←ht,←ht,h d he]
 have hb:=cost_at n j
 split
 · rename_i he
   have:=flat_gap_bound hij he.symm hd hw
   dsimp [w] at this; om
 · have hlt: w<F j+2:=by
     by_contra! hn
     have hu:=(low_iff w _ _).mp hw
     have hs (x:N) (hx: x≤j): W x<2^w:=
       (word_width x).trans_le (pow2_le (by have:=F_mono hx; om))
     rw [mod_eq_of_lt (hs i hij.le),mod_eq_of_lt (hs j le_rfl)] at hu
     exact hij.ne (W_inj hu)
   dsimp [w] at hlt; om

theorem repeat_cost_sharp :
   (∀ d≤1,β (0+d)%4=β (5+d)%4) ∧ F 6=3 ∧
   (∀ d≤1,β (12+d)%4=β (13+d)%4) ∧
   F 12=F 13 ∧ F 14=4:=by
 refine ⟨?_,byK,?_,byK,byK⟩ <;>
   intro d hd <;> interval_cases d <;> decide +kernel

/-- Positions with the same low word exactly d blocks later. -/
def lagMatches (w N d:ℕ): Finset ℕ:=
 (range N).filter fun i => i+d<N ∧ β i%2^w=β (i+d)%2^w

private def translated (w N a s:ℕ):=
 ((range N).filter fun i => β i%2^w=a).image (·+s)

private lemma overlap_bound (w N s t:ℕ) (hst: s≤t):
   (∑ a ∈ range (2^w),(translated w N a s ∩ translated w N a t).card) ≤
     (lagMatches w N (t-s)).card:=by
 let f:=fun i => β i%2^w
 have hm: Set.MapsTo f (↑(lagMatches w N (t-s))) (↑(range (2^w))):=
   fun _ _ => mem_range.mpr (mod_lt _ byP)
 rw [card_eq_sum_card_fiberwise hm]
 apply sum_le_sum
 intro a _
 apply le_trans _ (card_image_le (f:=fun i => i+t))
 apply card_le_card
 intro x hx
 obtain ⟨hs,ht⟩:=mem_inter.mp hx
 obtain ⟨i,hi,rfl⟩:=mem_image.mp ht
 obtain ⟨j,hj,he⟩:=mem_image.mp hs
 obtain ⟨hi,ha⟩:=mem_filter.mp hi
 obtain ⟨hj,hb⟩:=mem_filter.mp hj
 refine mem_image.mpr ⟨i,mem_filter.mpr ⟨?_,ha⟩,rfl⟩
 apply mem_filter.mpr
 rw [show i+(t-s)=j by om]
 exact ⟨hi,mem_range.mp hj,ha.trans hb.symm⟩

private lemma spread_word (w N a:ℕ) (S: Finset ℕ) (hs: S ⊆ range N):
   S.card^2*lowVisits w N a^2 ≤
     2*N*(∑ s ∈ S,∑ t ∈ S,(translated w N a s ∩ translated w N a t).card):=by
 let I:=range (2*N)
 let U:=translated w N a
 let f:=fun x s => if x ∈ U s then (1:ℕ) else 0
 have hu (s:ℕ) (h: s ∈ S): U s ⊆ I:=by
   intro x hx
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
   have:=mem_range.mp (mem_filter.mp hi).1
   have:=mem_range.mp (hs h)
   exact mem_range.mpr byO
 have he (s:ℕ) (h: s ∈ S): ∑ x ∈ I,f x s=lowVisits w N a:=by
   have hh: (I.filter fun x => x ∈ U s)=U s:=by
     ext x; simp; exact fun hx => hu s h hx
   unfold f
   rw [←card_filter,hh]
   exact card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
 have hc:=sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℕ)) (fun x => ∑ s ∈ S,f x s)
 simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hc
 rw [sum_comm,sum_congr rfl he,sum_const,smul_eq_mul,mul_pow] at hc
 apply hc.trans
 rw [show I.card=2*N by simp [I]]
 apply mul_le_left
 simp_rw [sq,sum_mul_sum]
 rw [sum_comm]
 apply sum_le_sum
 intro s h
 rw [sum_comm]
 apply sum_le_sum
 intro t _
 have hh: (I.filter fun x => x ∈ U s ∧ x ∈ U t)=U s ∩ U t:=by
   ext x
   simp only [mem_filter,mem_inter]
   exact and_iff_right_of_imp fun hx => hu s h hx.1
 change _≤(U s ∩ U t).card
 rw [←hh,card_filter]
 apply sum_le_sum
 intro x _
 unfold f
 by_cases h₁: x ∈ U s <;> by_cases h₂: x ∈ U t <;> simp [h₁,h₂]

/-- Only the total overlap over shifts from each offset matters. -/
theorem lag_sieve {w N K:ℕ} {S: Finset ℕ} (hs: S ⊆ range N)
   (h: ∀ s ∈ S,(∑ t ∈ S with s≤t,(lagMatches w N (t-s)).card)≤K):
   S.card^2*lowCollisions w N≤4*N*(S.card*K):=by
 let g:=fun s t => ∑ a ∈ range (2^w),
   (translated w N a s ∩ translated w N a t).card
 let f:=fun s t => if s≤t then (lagMatches w N (t-s)).card else 0
 have hu: (∑ s ∈ S,∑ t ∈ S,f s t)≤S.card*K:=by
   rw [←smul_eq_mul,←sum_const]
   apply sum_le_sum
   intro s ha
   simpa only [sum_filter,f] using h s ha
 unfold lowCollisions
 rw [mul_sum]
 apply le_trans (sum_le_sum fun a _ => spread_word w N a S hs)
 rw [←mul_sum,sum_comm,show 4*N*(S.card*K)=2*N*(S.card*K+S.card*K) by ring]
 apply mul_le_left
 calc
   _≤∑ s ∈ S,∑ t ∈ S,(f s t+f t s):=by
     apply sum_le_sum
     intro s _
     rw [sum_comm]
     apply sum_le_sum
     intro t _
     change g s t≤_
     unfold f
     rcases le_total s t with hl|hl
     · rw [ite_eq_left hl]; exact (overlap_bound w N s t hl).trans (Nat.le_add_right ..)
     · have he: g s t=g t s:=by unfold g; simp_rw [inter_comm _ (translated w N _ t)]
       rw [he,ite_eq_left hl]; exact (overlap_bound w N t s hl).trans (Nat.le_add_left ..)
   _≤_:=by
     simp_rw [sum_add_distrib]
     exact Nat.add_le_add hu ((sum_comm ..).le.trans hu)

/-- Failure forces large overlap sums for every offset set. -/
theorem lag_mass_of_failure (h: ¬ S0102) (B E:N):
   ∃ e≥E,∀ S ⊆ range (2^e),0<S.card → ∃ s ∈ S,
     S.card*2^(e/45+B)<∑ t ∈ S with s≤t,(lagMatches e (2^e) (t-s)).card:=by
 obtain ⟨e,he,hc⟩:=many_low_collisions_of_failure h (B+2) E
 refine ⟨e,he,?_⟩
 intro S hs hp
 by_contra! hb
 apply (not_lt.mpr (lag_sieve hs hb))
 rw [show e+e/45+(B+2)=e+(e/45+B)+2 by om,pow_add,pow_add 2 e] at hc
 apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_left hc (by positivity: 0<S.card^2))
 ring

/-- Linear total matches on one progression per scale suffice. -/
theorem density_of_lag_progressions
   (h: ∃ B E:N,∀ e≥E,∃ p:N,0<p ∧ p≤2^(e/45) ∧
     (∑ d ∈ range (2^(e-e/45)),(lagMatches e (2^e) (d*p)).card)≤2^(e+B)):
   S0102:=by
 obtain ⟨B,E,hE⟩:=h
 by_contra hn
 obtain ⟨e,he,hl⟩:=lag_mass_of_failure hn B E
 obtain ⟨p,hp,hu,hs⟩:=hE e he
 let L:=2^(e-e/45)
 have hx: L*2^(e/45)=2^e:=by unfold L; rw [←pow_add,Nat.sub_add_cancel byO]
 let S:=(range L).image (·*p)
 have hi: S ⊆ range (2^e):=by
   intro s h
   obtain ⟨i,hi,rfl⟩:=mem_image.mp h
   exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hp).trans_le
     ((mul_le_left L hu).trans_eq hx))
 have hc: S.card=L:=by
   unfold S
   rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp h),
     card_range]
 obtain ⟨s,hs',ha⟩:=hl S hi (by rw [hc]; unfold L; positivity)
 obtain ⟨i,hi,rfl⟩:=mem_image.mp hs'
 rw [hc,pow_add 2 (e/45),←mul_assoc,hx,←pow_add] at ha
 apply (not_lt.mpr hs)
 apply ha.trans_le
 unfold S
 rw [sum_filter,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h),
   ←sum_filter]
 apply sum_le_sum_of_injOn (·-i)
 · intro j hj k hk he
   have:=Nat.le_of_mul_le_mul_right (mem_filter.mp hj).2 hp
   have:=Nat.le_of_mul_le_mul_right (mem_filter.mp hk).2 hp
   dsimp at he; om
 · intro d hd
   obtain ⟨j,hj,rfl⟩:=mem_image.mp hd
   exact mem_range.mpr ((Nat.sub_le ..).trans_lt (mem_range.mp (mem_filter.mp hj).1))
 · intro j _; simp only [Nat.sub_mul,le_refl]
 · intros; om

/-! Each rank has a forbidden phase interval before its next mark.
Two overlapping triples of quiet columns, displaced by four, force an
alternating strip. A small total saving across eight windows forces a whole
progression of alternating strips, contradicting the leading bit. -/

private def strip (v:N): Prop:=
 v%8≠0 ∧ ∀ d<3,(v >>> d)%4≠3

private def stripe (a:N): Prop:=a=1 ∨ a=2 ∨ a=4 ∨ a=5 ∨ a=9 ∨ a=10

private lemma stripe_of_strip {v:N} (h: strip v): stripe (v%16):=by
 obtain ⟨hn,h⟩:=h
 have:=h 0 byD
 have:=h 1 byD
 have:=h 2 byD
 unfold stripe
 simp only [shr_div,Nat.reducePow] at *
 om

private def both (v:N): Prop:=strip v ∧ strip (v >>> 4)

private lemma alternating (v:N) (h: ∀ i<4,both (Λ^[i] v)):
   v%64=21 ∨ v%64=42:=by
 let A:=fun x:N => x=21 ∨ x=26 ∨ x=33 ∨ x=42
 let B:=fun x:N => x=21 ∨ x=26 ∨ x=42
 let C:=fun x:N => x=21 ∨ x=42
 have step (x:N) (hx: both x):
     (both (Λ x) → A (x%64)) ∧ (A (Λ x%64) → B (x%64)) ∧
     (B (Λ x%64) → C (x%64)):=by
   have key: ∀ z:Fin 256,stripe (z.val%16) → stripe (z.val/16) →
       (stripe (Λ z.val%16) → Λ z.val/16%4≠3 → A (z.val%64)) ∧
       (A (Λ z.val%64) → B (z.val%64)) ∧ (B (Λ z.val%64) → C (z.val%64)):=by
     unfold stripe A B C
     decide +kernel
   have ht:=stripe_of_strip hx.2
   rw [shr_div] at ht
   have hz:=key ⟨x%256,byO⟩ (by dsimp; rw [show x%256%16=x%16 by om]; exact stripe_of_strip hx.1)
     (by dsimp; change stripe (x/16%16) at ht; rwa [show x%256/16=x/16%16 by om])
   have he: Λ (x%256)%64=Λ x%64:=by
     simp only [linear,jump,shr_div,show 64=2^6 by decide,xor_mod]
     rw [show x%256%2^6=x%2^6 by om,show x%256/2^1%2^6=x/2^1%2^6 by om,
       show x%256/2^(1+1)%2^6=x/2^(1+1)%2^6 by om]
   dsimp only at hz
   rw [show x%256%64=x%64 by om,he] at hz
   refine ⟨fun hs => hz.1 ?_ ?_,hz.2⟩
   · rw [show Λ (x%256)%16=Λ x%16 by om]; exact stripe_of_strip hs.1
   · have:=hs.2.2 0 byD
     simp only [shr_div,Nat.reducePow] at this
     om
 exact (step v (h 0 byD)).2.2 ((step _ (h 1 byD)).2.1
   ((step _ (h 2 byD)).1 (h 3 byD)))

private noncomputable def loss (r e j:N):=
 j*2^e+τ r-τ (r+j)

private noncomputable def wave (r e t:N):=
 Λ^[t+loss r e 11] (H7 (r+11)).val

private lemma strip_wave {r e j k t:N} (hw: r+13≤2^e) (hj: j≤8)
   (ha: k*2^e<t+loss r e j) (hb: t+loss r e (j+3)<(k+1)*2^e):
   strip (wave r e t >>> (8-j)):=by
 let q:=(2:N)^e
 let a:=r+j
 let z:=t+loss r e j-k*q
 have hz: 0<z:=Nat.sub_pos_of_lt ha
 have h₁:=wait_le r j e byO
 have h₂:=wait_le r (j+3) e byO
 have h₃:=wait_le r 11 e hw
 have h₄:=wait_le a 3 e (by dsimp [a]; om)
 have ht:=hit_lt.monotone (show a+3≤r+11 by dsimp [a]; om)
 have hl: 2*2^e+z<τ (a+3)-τ a:=by
   dsimp only [z,q,a,loss] at *
   rw [add_mul j 3] at h₂ hb
   rw [Nat.succ_mul k] at hb
   rw [←add_assoc r j 3] at h₂ hb
   om
 have hp:=prefix_transport (τ (a+3)) (τ (r+11)-τ (a+3))
 rw [Nat.add_sub_of_le ht,(hit_exact _).1,(hit_exact _).1,(hit_exact _).2,(hit_exact _).2,
   show r+11-(a+3)=8-j by dsimp [a]; om] at hp
 have hv:=((deep_mark_iff (a+3) _).mp rfl).1.trans_le (Nat.pow_le_pow_right
   (by decide: 0<2) (show a+3+2≤2^e by dsimp [a]; om))
 unfold wave
 rw [iter_shr,hp,←iter_add,
   show t+loss r e 11+(τ (r+11)-τ (a+3)) =
     (8-j+k)*2^e+(3*2^e+τ a-τ (a+3)+z) by
       rw [add_mul,Nat.sub_mul]
       have:=mul_le_right (2^e) hj
       dsimp only [z,q,a,loss] at *
       om,wait_add hv]
 have hw': a+5≤2^e:=by dsimp [a]; om
 refine ⟨strip3 a e z hw' hl,fun d hd => ?_⟩
 exact failed_phase a e 2 (2-d) d z byO hw' hz hl

private lemma row_xor (j a b:N):
   Λ^[j] (a ^^^ b)=Λ^[j] a ^^^ Λ^[j] b:=by
 induction j with
 | zero => rfl
 | succ j ih => simp only [iter_succ',ih,lin_xor]

/-- Each bisection strips half a period of bits from the word. -/
private lemma trace_drop (e d n v c:N) (hn: 2*n≤2^e) (hc: d=0 → c=0)
   (hl: 2^(2^(e+d)-2^e)≤v) (hu: v<2^(2^(e+d)-2^e+2*n))
   (h: ∀ i<n,∀ j<2^d,(Λ^[i+j*2^e] v)%4=c): False:=by
 induction d generalizing v c with
 | zero =>
   simp only [add_zero,Nat.sub_self,zero_add,pow_zero] at hl hu
   have hd:=(linear_zero_trace_iff n v).mp (fun i hi => by
     simpa [hc rfl] using h i hi 0 byD)
   have:=Nat.eq_zero_of_dvd_of_lt hd hu
   om
 | succ d ih =>
   let p:=(2:N)^(e+d)
   have he: p=2^d*2^e:=by unfold p; rw [add_comm,pow_add]
   have hs: 2^e≤p:=pow2_le byO
   rw [←add_assoc,pow_succ' 2 (e+d)] at hl hu
   change 2^(2*p-2^e)≤v at hl
   change v<2^(2*p-2^e+2*n) at hu
   have hp: Λ^[p] v=v ^^^ (v >>> p):=by
     have hz: v >>> (p+p)=0:=by
       rw [shr_div]
       exact Nat.div_eq_of_lt (hu.trans_le (pow2_le byO))
     rw [linear_pow,jump,hz,xor_zero]
   apply ih (v >>> p) 0 (by simp)
   · rw [shr_div,Nat.le_div_iff_mul_le byP,←pow_add]
     exact (pow2_le (by unfold p at *; om)).trans hl
   · rw [shr_div,Nat.div_lt_iff_lt_mul byP,←pow_add]
     exact hu.trans_le (pow2_le (by unfold p at *; om))
   intro i hi j hj
   have hb:=h i hi (j+2^d) (by rw [pow_succ']; om)
   rw [add_mul,←he,←add_assoc,iter_add,hp,row_xor,
     show 4=2^2 by decide,xor_mod] at hb
   have ha:=h i hi j (by rw [pow_succ']; om)
   rw [show 4=2^2 by decide] at ha
   rw [ha] at hb
   exact xor_cancel_left (hb.trans (xor_zero _).symm)

private lemma free_slot (D:N → N) (q s n:N)
   (h₀: D 0=0) (h₄: ∀ j≤7,D j+q≤D (j+4)+2)
   (hs: D 8+D 9+D 10+D 11+4*n+30<D 0+D 1+D 2+D 3+8*q+s):
   ∃ t:N,∀ k,(k+1)*s≤q → ∃ j<4,
     2*q+3≤t+k*s+D (j+1) ∧ t+k*s+D (j+8)+n+4<4*q:=by
 let bad:=fun j => Ico (4*q-(D (j+8)+n+4)) (2*q+3+2*(1-j)-D j)
 let gaps:=(range 4).biUnion bad
 have bound (j:N) (hj: j<4):
     (bad j).card+D j+2*q≤D (j+8)+n+7+2*(1-j):=by
   have h:=h₄ j byO
   have hh:=h₄ (j+4) byO
   rw [show j+4+4=j+8 by om] at hh
   unfold bad; rw [Nat.card_Ico]; om
 have hg: gaps.card<s:=by
   have h: gaps.card≤∑ j ∈ range 4,(bad j).card:=card_biUnion_le
   have:=bound 0 byD
   have:=bound 1 byD
   have:=bound 2 byD
   have:=bound 3 byD
   simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at *
   om
 let f:=fun x => (x-(q+5))%s
 have hn: ¬ range s ⊆ gaps.image f:=by
   intro h
   have:=(card_le_card h).trans card_image_le
   rw [card_range] at this; om
 obtain ⟨b,hb,hn⟩:=not_subset.mp hn
 have hbs:=mem_range.mp hb
 refine ⟨q+5+b,fun k hk => ?_⟩
 rw [Nat.succ_mul] at hk
 let t:=q+5+b+k*s
 have avoid (j:N) (hj: j<4) (hl: t+D j≤2*q+2+2*(1-j)):
     t+D (j+8)+n+4<4*q:=by
   by_contra! h
   have ht: t ∈ gaps:=mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_Ico.mpr ⟨byO,byO⟩⟩
   apply hn
   apply mem_image.mpr
   refine ⟨t,ht,?_⟩
   dsimp [f,t]; rw [show q+5+b+k*s-(q+5)=b+k*s by om,
     Nat.add_mul_mod_self_right,mod_eq_of_lt hbs]
 have:=h₄ 0 byD
 simp only [zero_add,h₀] at this
 by_cases h₁: 2*q+3≤t+D 1
 · exact ⟨0,byD,h₁,avoid 0 byD (by dsimp [t]; om)⟩
 by_cases h₂: 2*q+3≤t+D 2
 · exact ⟨1,byD,h₂,avoid 1 byD byO⟩
 by_cases h₃: 2*q+3≤t+D 3
 · exact ⟨2,byD,h₃,avoid 2 byD byO⟩
 exact ⟨3,byD,by change _≤t+D 4; dsimp [t]; om,avoid 3 byD byO⟩

private lemma surface {r e n t j:N} (hw: r+13≤2^e) (hj: j<4)
   (h: ∀ b≤7,loss r e b+2^e≤loss r e (b+4)+2)
   (ha: 2*2^e+3≤t+loss r e (j+1)) (hb: t+loss r e (j+8)+n+4<4*2^e):
   ∀ i<n,((wave r e (t+i)) >>> 3)%8=2 ∨ ((wave r e (t+i)) >>> 3)%8=5:=by
 intro i hi
 let v:=wave r e (t+i) >>> (3-j)
 have hv (x:N) (hx: x<4): both (Λ^[x] v):=by
   have h₂:=h (j+1) byO
   have h₃:=h (j+4) byO
   rw [show j+1+4=j+5 by om] at h₂
   rw [show j+4+4=j+8 by om] at h₃
   have he: Λ^[x] v=wave r e (t+i+x) >>> (3-j):=by
     unfold v wave
     rw [←iter_shr,←iter_add,show
       x+(t+i+loss r e 11)=t+i+x+loss r e 11 by om]
   rw [he]
   constructor
   · rw [show 3-j=8-(j+5) by om]
     apply strip_wave (k:=3) hw byO
     · om
     · rw [show j+5+3=j+8 by om]; om
   · rw [←shiftRight_add,show 3-j+4=8-(j+1) by om]
     apply strip_wave (k:=2) hw byO
     · om
     · rw [show j+1+3=j+4 by om]; om
 have hd:=alternating v hv
 have he: wave r e (t+i) >>> 3=v >>> j:=by
   unfold v; rw [←shiftRight_add,Nat.sub_add_cancel byO]
 rw [he,shr_div]
 interval_cases j <;> om

noncomputable def clockSum (r:N):=
 τ r+τ (r+1)+τ (r+2)+τ (r+3)

/-- Sum the savings across all eight four-wait windows. The comparison
uses every phase in a progression of length 2^d. -/
theorem dyadic_wait_mass (r e d n:N) (hd: 0<d) (hn: 2*n≤2^e)
   (hw: r+13≤2^(e+d)) (hl: 2^(e+d)-2^e≤r+9)
   (hu: r+10≤2^(e+d)-2^e+2*n):
   clockSum (r+8)+2^e≤clockSum r+24*2^(e+d)+4*n+30:=by
 let E:=e+d
 let q:=(2:N)^E
 let D:=loss r E
 change r+13≤q at hw
 have he (j:N) (hj: j≤11): D j+τ (r+j)=j*q+τ r:=
   Nat.sub_add_cancel ((wait_le r j E (by change _≤q; om)).trans_eq (add_comm ..))
 have h₄ (j:N) (hj: j≤7): D j+q≤D (j+4)+2:=by
   have hh:=four_wait_three_periods (r+j) E (by change _≤q; om)
   have h:=he j byO
   have h':=he (j+4) byO
   rw [add_mul,←add_assoc r j 4] at h'
   change _≤_+3*q+2 at hh
   om
 by_contra! h
 have hm: D 8+D 9+D 10+D 11+4*n+30<D 0+D 1+D 2+D 3+8*q+2^e:=by
   change clockSum r+24*q+4*n+30<clockSum (r+8)+2^e at h
   unfold clockSum at h
   have:=he 0 byD
   have:=he 1 byD
   have:=he 2 byD
   have:=he 3 byD
   have:=he 8 byD
   have:=he 9 byD
   have:=he 10 byD
   have:=he 11 byD
   simp only [add_assoc,add_zero,Nat.reduceAdd] at *
   om
 obtain ⟨t,ht⟩:=free_slot D q (2^e) n (by simp [D,loss]) h₄ hm
 let v:=wave r E t >>> 3
 have hv: 2^(r+9)≤v ∧ v<2^(r+10):=by
   have hc:=(hit_exact (r+11)).2
   have hh:=leading_width (w:=r+10) (i:=τ (r+11)) byO byO
   unfold leading at hh
   rw [hc,(hit_exact _).1,show r+11+2-(r+10)=3 by om,show r+10-1=r+9 by om] at hh
   unfold v wave
   rw [iter_shr,←not_lt,iter_lt,iter_lt]
   om
 have hval:=xor_band hv.1 hv.2 (show v >>> 1<2^(r+9) by
   rw [shr_div,Nat.div_lt_iff_lt_mul byD,←pow_add]; exact hv.2)
 apply trace_drop e d n (v ^^^ (v >>> 1)) 3 hn byO
   ((pow2_le hl).trans hval.1) (hval.2.trans_le (pow2_le hu))
 intro i hi k hk
 have hk': (k+1)*2^e≤q:=by
   unfold q E; rw [add_comm e d,pow_add]; exact mul_le_right _ hk
 obtain ⟨j,hj,ha,hb⟩:=ht k hk'
 have hh:=surface (r:=r) (e:=E) (t:=t+k*2^e) (n:=n) hw hj h₄ ha hb i hi
 have hv': Λ^[i+k*2^e] v=wave r E (t+k*2^e+i) >>> 3:=by
   unfold v wave
   rw [←iter_shr,←iter_add,show
     i+k*2^e+(t+loss r E 11)=t+k*2^e+i+loss r E 11 by om]
 rw [←hv'] at hh
 rw [row_xor,←iter_shr _ v 1,show 4=2^2 by decide,xor_mod,
   shr_div _ 1]
 generalize Λ^[i+k*2^e] v=x at *
 rcases hh with hx|hx
 · rw [show x%2^2=2 by om,show x/2^1%2^2=1 by om]; decide
 · rw [show x%2^2=1 by om,show x/2^1%2^2=2 by om]; decide

/-- In the lower part of every dyadic band, some four consecutive
waits out of eleven beat three periods by a linear margin. -/
theorem eleven_wait_saving (r e a:N) (hl: 4*2^e≤r+9)
   (hu: r+26+4*a≤6*2^e):
   ∃ j≤7,τ (r+j+4)+a<τ (r+j)+3*2^(e+3):=by
 have hv:=dyadic_wait_mass r (e+2) 1 (2^e-2*a-8) byD
   (by rw [pow_add]; om)
   (by rw [show e+2+1=e+3 by om,pow_add]; om)
   (by rw [show e+2+1=e+3 by om,pow_add,pow_add]; om)
   (by rw [show e+2+1=e+3 by om,pow_add,pow_add]; om)
 by_contra! h
 have hf (j:N) (hj: j≤3): τ (r+j)+6*2^(e+3)≤τ (r+8+j)+2*a:=by
   have h₁:=h j byO
   have h₂:=h (j+4) byO
   rw [←add_assoc r j 4,show r+j+4+4=r+8+j by om] at h₂
   om
 have:=hf 0 byD
 have:=hf 1 byD
 have:=hf 2 byD
 have:=hf 3 byD
 unfold clockSum at hv
 simp only [add_zero,show e+2+1=e+3 by om,pow_add 2 e] at *
 om

private lemma rows (e d i:N) (hd: 0<d) (hi: i≤2^e):
   let m:=(2:N)^e
   let q:=(2:N)^(e+4+d)
   let r:=q-16*m-2
   clockSum (r+8*i)+16*m*i≤clockSum r+24*q*i+8*i^2+38*i:=by
 let m:=(2:N)^e
 let q:=(2:N)^(e+4+d)
 let r:=q-16*m-2
 have hs: 2^(e+4)=16*m:=by unfold m; rw [pow_add]; ring
 have hp: 32*m≤q:=by
   have:=pow2_le (show e+4+1≤e+4+d by om)
   rw [pow_succ',hs] at this; change 2*(16*m)≤q at this; om
 change i≤m at hi
 change clockSum (r+8*i)+16*m*i≤clockSum r+24*q*i+8*i^2+38*i
 induction i with
 | zero => simp
 | succ i ih =>
   have hh:=dyadic_wait_mass (r+8*i) (e+4) d (4*i+4) hd byO
     (by change _≤q; unfold r; om)
     (by change q-2^(e+4)≤_; unfold r; om)
     (by change _≤q-2^(e+4)+_; unfold r; om)
   rw [hs] at hh
   rw [Nat.mul_succ 8,←add_assoc r (8*i) 8]
   change clockSum (r+8*i+8)+16*m≤clockSum (r+8*i)+24*q+4*(4*i+4)+30 at hh
   nlinarith only [hh,ih byO]

private lemma clock_floor (r:N): 4*τ r≤clockSum r:=by
 have h (j:N):=hit_lt.monotone (Nat.le_add_right r j)
 have:=h 1
 have:=h 2
 have:=h 3
 unfold clockSum; om

/-- Halving the distance to the band endpoint uses twice as many phases. -/
private lemma tail_sum (e d:N) (hd: 0<d):
   let m:=(2:N)^e
   let q:=(2:N)^(e+4+d)
   12*τ (q-2)+32*m^2≤3*clockSum (q-16*m-2)+144*q*m+228*m:=by
 induction e generalizing d with
 | zero =>
   let q:=(2:N)^(0+4+d)
   let r:=q-16-2
   have hp: 32≤q:=pow2_le (by om: 5≤0+4+d)
   have h:=grouped_returns r (0+4+d) 4 (by change _≤q; unfold r; om)
   rw [show r+4*4=q-2 by unfold r; om] at h
   change τ (q-2)≤τ r+(3*q+2)*4 at h
   change 12*τ (q-2)+32≤3*clockSum r+144*q*1+228
   have:=clock_floor r
   om
 | succ e ih =>
   let m:=(2:N)^e
   let q:=(2:N)^(e+1+4+d)
   have hp: 64*m≤q:=by
     have:=pow2_le (show e+6≤e+1+4+d by om)
     rw [pow_add,mul_comm] at this; exact this
   have hh:=rows (e+1) d (2^(e+1)) hd le_rfl
   have ht:=ih (d+1) byO
   dsimp only at hh ht ⊢
   rw [show e+4+(d+1)=e+1+4+d by om] at ht
   rw [pow_succ' 2 e] at hh ⊢
   rw [show q-16*(2*m)-2+8*(2*m)=q-16*m-2 by om] at hh
   nlinarith only [hh,ht]

private lemma clock_top (r e:N) (hw: r+5≤2^e):
   clockSum r≤4*τ r+6*2^e:=by
 have h (j:N) (hj: j≤3):=wait_le r j e byO
 have:=h 1 byD
 have:=h 2 byD
 have:=h 3 byD
 unfold clockSum; om

theorem dyadic_ceiling (e:N) (he: 2≤e):
   let q:=(2:N)^e
   288*τ (q-2)≤143*q^2+1206*q:=by
 have small (j:N) (hj: 2≤j) (hk: j≤4):
     288*τ (2^j-2)≤143*(2^j)^2+1206*2^j:=by
   have:=propagate_dyadic_clock 2 10 byD (by
     change 2*τ 2+10≤20; rw [time_two]) j hj
   have h: 2^j≤16:=pow2_le hk
   have:=pow_le_pow_left h 2
   om
 induction e,he using Nat.le_induction with
 | base => exact small 2 le_rfl byD
 | succ e he ih =>
   by_cases hl: e<4
   · exact small _ byO byO
   let m:=(2:N)^(e-4)
   let p:=(2:N)^e
   have hp: 16*m=p:=by
     change 2^4*2^(e-4)=2^e
     rw [←pow_add,Nat.add_sub_of_le byO]
   have hq: 2^(e+1)=2*p:=pow_succ' ..
   have hm: 16≤p:=pow2_le (by om: 4≤e)
   have h:=tail_sum (e-4) 1 byD
   dsimp only at h ih ⊢
   rw [show e-4+4+1=e+1 by om,hq,hp,show 2*p-p=p by om] at h
   have hu:=clock_top (p-2) (e+1) (by rw [hq]; om)
   rw [hq] at hu ⊢
   change 288*τ (p-2)≤143*p^2+1206*p at ih
   change 12*τ (2*p-2)+32*m^2≤3*clockSum (p-2)+144*(2*p)*m+228*m at h
   rw [←hp] at h ih hu ⊢
   nlinarith only [h,ih,hu]

private lemma strip_at (i r e:N) (hi: i≤τ r)
   (he: 4≤e) (hl: 2^e≤r+2) (hu: r+2<2*2^e):
   312192*i≤173781*(r+2)^2+2780460*(r+2):=by
 let q:=(2:N)^e
 let m:=(2:N)^(e-4)
 let j:=r+2-q
 let b:=min (j/8) m
 have hm: 16*m=q:=by
   change 2^4*2^(e-4)=2^e
   rw [←pow_add,Nat.add_sub_of_le he]
 change q≤r+2 at hl
 change r+2<2*q at hu
 have hq: 16≤q:=pow2_le he
 have hj: r+2=q+j:=by unfold j; om
 have hb: 8*b≤j ∧ (j≤8*b+7 ∨ 16*b=q):=by unfold b; om
 have ht:=dyadic_ceiling e byO
 change 288*τ (q-2)≤143*q^2+1206*q at ht
 have hp: 2^(e+1)=2*q:=pow_succ' ..
 have hs:=rows (e-4) 1 b byD (min_le_right ..)
 dsimp only at hs
 rw [show e-4+4+1=e+1 by om,hp,hm,show 2*q-q=q by om] at hs
 have h₀:=clock_top (q-2) (e+1) (by rw [hp]; om)
 rw [hp] at h₀
 have h₁:=clock_floor (q-2+8*b)
 have h₂:=improved_band (q-2+8*b) (e+1) (j-8*b) (by rw [hp]; om)
 rw [hp,show q-2+8*b+(j-8*b)=r by om] at h₂
 have h₃: (8*b)^2+q*j≤j^2+q*(8*b)+7*q:=by
   rcases hb.2 with h|h
   · nlinarith [mul_le_right q h,pow_le_pow_left hb.1 2]
   · rw [←h]; zify; nlinarith [sq_nonneg ((j:ℤ)-8*b)]
 have ha: j-8*b+8*b=j:=Nat.sub_add_cancel hb.1
 have hc: 288*i+271*q^2≤405*q*(r+2)+9*(r+2)^2+2565*(r+2):=by
   rw [hj]
   nlinarith only [hi,ht,hs,h₀,h₁,h₂,h₃,ha,congrArg (q*·) ha,hb.1,nat0_le j]
 zify at hc ⊢
 nlinarith only [hc,sq_nonneg (542*(q:ℤ)-405*((r:ℤ)+2))]

/-- A bound without a constant offset. The starting index is sharp. -/
theorem surplus_from_110 {k:N} (hk: 110≤k):
   359*k≤100*(2*O k-k)^2:=by
 by_cases hf: k<202
 · have h: ∀ a:Fin 92, let j:=a.val+110
       359*j≤100*(2*O j-j)^2:=byK
   simpa only [Nat.sub_add_cancel hk] using h ⟨k-110,byO⟩
 by_cases hl: k≤1302540
 · have:=sharp_finite_density.2 k byO hl
   have hh: 2*k≤15*(2*O k-k):=byO
   nlinarith only [pow_le_pow_left hh 2,mul_le_right k (not_lt.mp hf)]
 obtain ⟨i,hi,ho⟩:=last_short (by om: 3≤k)
 obtain ⟨r,hr,hr'⟩:=next_hit i
 rw [hr'] at hi ho
 have hm: 16≤r+2:=by
   by_contra! h
   have:=hit_lt.monotone (show r≤14 by om)
   have hh:=three_period_prefix_clock (τ 14)
   rw [(hit_exact 14).2] at hh
   om
 obtain ⟨e,he,hw₁,hu⟩:=dyad (E:=4) hm
 have hw:=strip_at i r e hr he hw₁ (by rwa [pow_succ'] at hu)
 have hs: 173667≤2*O k-k:=by
   have:=raw_surplus_drawdown (by decide: 3≤1302540) (not_le.mp hl).le
   have:=sharp_finite_density.2 1302540 byD le_rfl
   om
 have hh: 4*(r+2)≤2*O k-k+8:=byO
 generalize 2*O k-k=z at hs hh ⊢
 nlinarith only [hw,hs,hh,hi,pow_le_pow_left hh 2,mul_le_right z hs,nat0_le r]

theorem surplus_cutoff: 100*(2*O 109-109)^2<359*109:=byK

theorem surplus_peaks (H:N): ∃ k≥H,
   145*k≤36*(2*O k-k)^2:=by
 let e:=H+20
 let q:=(2:N)^e
 let r:=q-2
 let i:=τ r
 have hm: 1048576≤q:=pow2_le (show 20≤e by unfold e; om)
 have hH: H<q:=(show H≤e by unfold e; om).trans_lt lt_two_pow_self
 have h:=dyadic_ceiling e (by unfold e; om)
 change 288*i≤143*q^2+1206*q at h
 have ht:=fast_time i
 rw [(hit_exact r).2] at ht
 have ho:=odd_identity i
 have hi: r ≤ i:=hit_lt.id_le r
 have hr: r+2=q:=by unfold r; om
 refine ⟨T7 i,byO,?_⟩
 have hs: 4*q≤2*O (T7 i)-T7 i+7:=byO
 have hk: 36*T7 i≤143*q^2+1062*q+396:=byO
 generalize 2*O (T7 i)-T7 i=z at hs ⊢
 zify at hs hm hk ⊢
 nlinarith only [hs,hm,hk,mul_nonneg (sub_nonneg.mpr hs)
   (show (0:ℤ)≤z+4*(q:ℤ)-7 by om),mul_nonneg (sub_nonneg.mpr hm)
   (show (0:ℤ)≤(q:ℤ) by om)]

theorem strip_clock (e:N):
   let m:=(2:N)^e
   τ (64*m-2)≤2047*m^2+226*m:=by
 by_cases h: e<3
 · have hh:=propagate_dyadic_clock 2 10 byD (by
     change 2*τ 2+10≤20; rw [time_two]) (e+6) byO
   rw [pow_add,mul_comm (2^e),show (2:N)^6=64 by decide] at hh
   dsimp only
   have hm: 2^e≤4:=pow2_le (by om: e≤2)
   nlinarith only [hh,mul_le_right (2^e) hm,nat0_le (2^e)]
 have hs:=dyadic_ceiling (e+6) byO
 dsimp only at hs ⊢
 rw [pow_add,mul_comm (2^e),show (2:N)^6=64 by decide] at hs
 have hm: 8≤2^e:=pow2_le (by om: 3≤e)
 nlinarith only [hs,mul_le_right (2^e) hm]

theorem strip_surplus (H:N): ∃ k≥H,
   2049*k≤512*(2*O k-k)^2:=by
 obtain ⟨k,hk,h⟩:=surplus_peaks H
 exact ⟨k,hk,byO⟩

theorem strip_uniform {k:N} (hk: 3≤k):
   4097*k≤1152*(2*O k-k+32)^2:=by
 by_cases h: 110≤k
 · have:=surplus_from_110 h
   generalize 2*O k-k=z at *
   nlinarith [nat0_le z]
 exact (show 4097*k≤1152*32^2 by om).trans
   (mul_le_left _ (pow_le_pow_left byO 2))

/-! Earlier surplus estimates follow from the same clock. -/

theorem quadratic_surplus {k:N} (hk: 3≤k):
   let e:=2*O k+6-k
   2*k<(e+4)*(e+8)+20:=by
 obtain ⟨i,ht,hc⟩:=last_short hk
 have hh:=fastCount_quadratic i
 dsimp only
 have hs: 4*F i≤2*O k+6-k:=byO
 generalize 2*O k+6-k=z at *
 nlinarith only [ht,hh,hs,pow_le_pow_left hs 2,nat0_le (F i)]

theorem paired_prefix_surplus {k:N} (hk: 3≤k):
   let s:=2*O k-k
   8*k≤3*(s+4)^2+112:=by
 obtain ⟨i,ht,hc⟩:=last_short hk
 dsimp only
 have hs: 4*F i≤2*O k-k:=byO
 generalize 2*O k-k=z at *
 nlinarith only [ht,paired_prefix_clock i,hs,pow_le_pow_left hs 2]

theorem quadratic_surplus_dyadic {k:N} (hk: 3≤k):
   let e:=2*O k+6-k
   8*k<3*(e+8)^2+80:=by
 have hh:=paired_prefix_surplus hk
 dsimp only at hh ⊢
 have h: 2*O k-k+4+4≤2*O k+6-k+8:=byO
 have:=pow_le_pow_left h 2
 generalize 2*O k-k+4=z at *
 nlinarith only [this,hh,nat0_le z]

theorem three_period_prefix_surplus {k:N} (hk: 3≤k):
   32*k+976≤9*(2*O k-k+12)^2:=by
 obtain ⟨i,ht,hc⟩:=last_short hk
 have hs: 4*F i≤2*O k-k:=byO
 generalize 2*O k-k=z at *
 nlinarith only [ht,three_period_prefix_clock i,hs,pow_le_pow_left hs 2]

theorem four_prefix_surplus {k:N} (hk: 3≤k):
   16*k≤5*(2*O k-k+15)^2:=by
 have h:=three_period_prefix_surplus hk
 generalize 2*O k-k=z at *
 nlinarith only [h,nat0_le z,nat0_le (z^2)]

theorem three_period_surplus_arbitrarily_late (H:N): ∃ k≥H,
   4*k+4293132260≤(2*O k-k+3)^2:=by
 obtain ⟨k,hk,h⟩:=surplus_peaks (H+36*4293132260)
 refine ⟨k,byO,?_⟩
 generalize 2*O k-k=z at *
 nlinarith only [hk,h,nat0_le z,nat0_le H]

theorem paired_surplus_arbitrarily_late (H:N): ∃ k≥H,
   3*k+3≤(2*O k-k-1)^2:=by
 obtain ⟨k,hk,h⟩:=three_period_surplus_arbitrarily_late H
 refine ⟨k,hk,?_⟩
 generalize 2*O k-k=z at *
 have hz: z+3≤z-1+4:=byO
 have:=pow_le_pow_left hz 2
 generalize z-1=y at *
 zify at h this ⊢
 nlinarith [sq_nonneg ((y:ℤ)-12)]

theorem surplus_at_arbitrarily_late_stages (H:N): ∃ k≥H,
   3*k+7≤(2*O k+3-k)^2:=by
 obtain ⟨k,hk,h⟩:=three_period_surplus_arbitrarily_late H
 have hp: k≤2*O k:=by
   by_contra! hn
   rw [Nat.sub_eq_zero_of_le hn.le] at h
   om
 exact ⟨k,hk,by rw [show 2*O k+3-k=2*O k-k+3 by om]; om⟩

theorem four_surplus_arbitrarily_late (H:N): ∃ k≥H,
   32*k+1056≤9*(2*O k-k+3)^2:=by
 obtain ⟨k,hk,h⟩:=three_period_surplus_arbitrarily_late H
 exact ⟨k,hk,byO⟩

/-! Sparse return tests. At scale e, each test uses at most 33 pairs of
bits, even though the last test is 8*2^e steps from the launch. -/

def probes:N → Finset N
 | 0 => Icc 1 8
 | e+1 => probes e ∪ (Icc 9 16).image (·*2^e)

theorem probes_spec (e:N):
   probes e ⊆ Icc 1 (8*2^e) ∧ (probes e).card=8+8*e:=by
 induction e with
 | zero => simp [probes]
 | succ e ih =>
   let T:=(Icc 9 16).image (·*2^e)
   have hb (t) (ht: t∈T): 8*2^e<t ∧ t≤8*2^(e+1):=by
     obtain ⟨j,hj,rfl⟩:=mem_image.mp ht
     rw [mem_Icc] at hj
     have:=mul_le_right (2^e) hj.1
     have:=mul_le_right (2^e) hj.2
     have:=pow2_pos e
     rw [pow_succ'] at *
     om
   have hd: Disjoint (probes e) T:=disjoint_left.mpr fun t ht hu =>
     not_lt.mpr (mem_Icc.mp (ih.1 ht)).2 (hb t hu).1
   rw [probes,card_union_of_disjoint hd,ih.2,card_image_of_injective _
     (fun _ _ h => Nat.eq_of_mul_eq_mul_right byP h),Nat.card_Icc]
   constructor
   · intro t ht
     rcases mem_union.mp ht with h|h
     · have:=mem_Icc.mp (ih.1 h); rw [mem_Icc,pow_succ']; om
     · have:=hb _ h; rw [mem_Icc]; om
   · om

theorem sampled_jump (e j v:N):
   Λ^[j*2^e] v=(jump (2^e))^[j] v:=by
 rw [mul_comm,iterate_mul,show Λ^[2^e]=jump (2^e) from funext (linear_pow e)]

theorem return_of_pair {u: Mark} {e:N}
   (h: ((2*u.val+1) >>> 2^e)%4=((2*u.val+1) >>> (2^e+2^e))%4):
   markGap u≤2^e:=by
 by_contra! hn
 apply pre_mark (pow2_pos e) hn
 have:=u.property
 rw [linear_pow,jump]
 generalize hv: 2*u.val+1=v at h ⊢
 rw [show 4=2^2 by decide,xor_mod,xor_mod,
   h,xor_assoc,xor_self7,xor_zero]
 om

noncomputable def missed (n e:N):=
 ((range n).filter fun r => ∀ t∈probes e,
   (Λ^[t] (2*(H7 r).val+1))%4≠3).card

noncomputable def capped (n e:N):=
 ∑ r ∈ range n,min (8*2^e) (markGap (H7 r))

private lemma cap_step (n e b:N):
   capped n b≤capped n e+(8*2^b-8*2^e)*missed n e:=by
 unfold capped missed
 rw [card_eq_sum_ones,mul_sum,sum_filter,←sum_add_distrib]
 apply sum_le_sum
 intro r _
 split
 · om
 · rename_i h
   push Not at h
   obtain ⟨t,ht,hh⟩:=h
   have:=mem_Icc.mp ((probes_spec e).1 ht)
   have hg: markGap (H7 r)≤t:=le_of_not_gt fun hm => pre_mark this.1 hm hh
   om

private lemma cap_full {n e:N} (h: n+2≤8*2^e): capped n e=τ n:=by
 induction n with
 | zero => simp [capped,hitTime]
 | succ n ih =>
   have ht:=wait_le n 1 (3+e) (by rw [pow_add]; om)
   rw [pow_add,hitTime] at ht
   rw [capped,sum_range_succ,←capped,ih byO,hitTime,min_eq_right byO]

/-- A single test depth per square scale suffices for a 2/3 power. -/
theorem clock_of_sparse_probes (e:N) (h: missed (4^e) e≤2^e):
   τ (4^e)≤12*(2^e)^3:=by
 have hq (d:N): (4:N)^d=(2^d)^2:=by rw [←pow_mul,mul_comm,pow_mul]; rfl
 have hb: capped (4^e) e≤4^e*(8*2^e):=by
   unfold capped
   simpa using (sum_le_card_nsmul (range (4^e)) (fun r => min (8*2^e) (markGap (H7 r)))
     (8*2^e) (fun _ _ => min_le_left ..))
 cases e with
 | zero => rw [←cap_full (e:=0) byD]; om
 | succ e =>
   have hh:=cap_step (4^(e+1)) (e+1) (e+e+1)
   have hx: 8*2^(e+e+1)=4*4^(e+1):=by rw [hq,pow_succ 2 (e+e),pow_add,pow_succ]; ring
   have ht: 0<(4:N)^(e+1):=byP
   rw [cap_full (by rw [hx]; om),hx] at hh
   rw [hq] at hb hh h ⊢
   nlinarith only [hb,hh,Nat.mul_le_mul (Nat.sub_le (4*(2^(e+1))^2) (8*2^(e+1))) h]

theorem surplus_two_thirds (h: ∃ E,∀ e≥E,missed (4^e) e≤2^e):
   ∃ K,∀ k≥K,k^2≤9216*(2*O k-k)^3:=by
 obtain ⟨E,hE⟩:=h
 refine ⟨8*τ (4^E+3)+11,fun k hk => ?_⟩
 obtain ⟨i,hi,ho⟩:=last_short (by om: 3≤k)
 obtain ⟨r,hr,hr'⟩:=next_hit i
 rw [hr'] at hi ho
 have hl: 4^E+3<r:=hit_lt.lt_iff_lt.mp byO
 have hn: 3<r:=(Nat.le_add_left ..).trans_lt hl
 let e:=log 4 r
 have he: E≤e:=(le_log_iff_pow_le byD byO).mpr byO
 have hq: 4^(e+1)≤4*r:=by rw [pow_succ']; exact mul_le_left _ (pow_log_le_self _ byO)
 have ht:=(hit_lt.monotone (lt_pow_log (by decide: 1<4) r).le).trans
   (clock_of_sparse_probes (e+1) (hE _ byO))
 change τ r≤12*(2^(e+1))^3 at ht
 have hs: k≤8*(12*(2^(e+1))^3):=byO
 have hp: (2^(e+1))^2≤2*O k-k:=by
   rw [←pow_mul,mul_comm,pow_mul,show 2^2=4 by rfl]; om
 exact (pow_le_pow_left hs 2).trans (by
   rw [show (8*(12*(2^(e+1))^3))^2=9216*((2^(e+1))^2)^3 by ring]
   exact mul_le_left _ (pow_le_pow_left hp 3))

theorem linear_clock_of_probes {n:N} (hn: 0<n) (h: capped n 0≤3*n)
   (hm: ∀ e,12*8^e*missed n e≤n): τ n<4*n:=by
 have hs (e:N): 4^e*capped n e+n≤4^e*(4*n):=by
   induction e with
   | zero => simp; om
   | succ e ih =>
     have hc:=cap_step n e (e+1)
     rw [pow_succ',show 8*(2*2^e)-8*2^e=8*2^e by om] at hc
     have hd:=hm e
     rw [show 8^e=4^e*2^e by rw [←mul_pow]; rfl] at hd
     rw [pow_succ']
     nlinarith only [ih,hd,mul_le_left (4*4^e) hc,hn]
 have hh:=hs (n+2)
 rw [cap_full (by have:=lt_two_pow_self (n:=n+2); om)] at hh
 exact Nat.lt_of_mul_lt_mul_left (show 4^(n+2)*τ n<4^(n+2)*(4*n) by om)

private lemma hit_step {r m:N} (h: r≤m): τ r+m≤τ m+r:=by
 induction m,h using Nat.le_induction with
 | base => exact le_rfl
 | succ m _ ih => have: τ m<τ (m+1):=hit_lt (Nat.lt_succ_self m); om

theorem density_of_probes (h: ∃ E,∀ e≥E,∀ a:N,2≤a → a≤3 →
   let n:=a*2^e
   capped n 0≤3*n ∧ ∀ b,12*8^b*missed n b≤n): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply density_iff_hit_deadlines.mpr
 refine ⟨2^(E+1),fun r hr => ?_⟩
 obtain ⟨_|e,he,hlo,hhi⟩:=dyad hr
 · om
 rw [pow_succ'] at hlo
 rw [pow_succ',pow_succ'] at hhi
 obtain ⟨n,hs,hu,hh⟩: ∃ n,r≤n ∧ 2*n≤3*r ∧ τ n<4*n:=by
   by_cases hl: r≤3*2^e
   · obtain ⟨hc,hm⟩:=hE e byO 3 byD le_rfl
     exact ⟨_,hl,byO,linear_clock_of_probes byP hc hm⟩
   · obtain ⟨hc,hm⟩:=hE (e+1) byO 2 le_rfl byD
     refine ⟨2*2^(e+1),by rw [pow_succ']; om,by rw [pow_succ']; om,
       linear_clock_of_probes byP hc hm⟩
 have:=hit_step hs
 split <;> om

/-- Charge only the part of each wait beyond the first 16 steps. -/
noncomputable def tailCost (n m:N):=∑ b ∈ range m,2^b*missed n (b+1)

theorem tail_clock (n m:N) (hn: n+2≤16*2^m):
   τ n≤capped n 1+16*tailCost n m:=by
 have aux (b:N): capped n (b+1)≤capped n 1+16*tailCost n b:=by
   induction b with
   | zero => simp [tailCost]
   | succ b ih =>
     have hc:=cap_step n (b+1) (b+1+1)
     rw [pow_succ' 2 (b+1),pow_succ' 2 b,show
       8*(2*(2*2^b))-8*(2*2^b)=16*2^b by om,mul_assoc 16 (2^b)] at hc
     rw [tailCost,sum_range_succ,←tailCost]
     om
 rw [←cap_full (n:=n) (e:=m+1) (by rw [pow_succ']; om)]
 exact aux m

theorem density_of_tail_cost (h: ∃ E,∀ e≥E, let n:=(2:N)^e
   4*capped n 1+64*tailCost n (e-3)≤13*n): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply density_iff_hit_deadlines.mpr
 refine ⟨2^(E+3)+1,fun r hr => ?_⟩
 obtain ⟨d,he,hl,hs⟩:=dyad (show 2^(E+3)≤r-1 by om)
 let e:=d+1
 change r-1<2^e at hs
 have:=pow2_pos (E+3)
 have hu: 2^e≤2*(r-1):=by rw [pow_succ']; om
 have hx: 2^(e-3)*8=2^e:=by
   rw [show 8=2^3 by rfl,←pow_add,Nat.sub_add_cancel (by unfold e; om)]
 have hh:=tail_clock (2^e) (e-3) byO
 have hc:=hE e (by unfold e; om)
 have:=hit_step (show r≤2^e by om)
 dsimp only at hc
 split <;> om

theorem tail_series (n m:N) (h: ∀ b<m,64*(b+1)*(b+2)*2^b*missed n (b+1)≤n):
   64*(m+1)*tailCost n m≤m*n:=by
 induction m with
 | zero => simp [tailCost]
 | succ m ih =>
   have hi:=ih (fun b hb => h _ byO)
   have hh:=h m byO
   rw [tailCost,sum_range_succ,←tailCost]
   apply cancel_mul _ (show 0<m+1 by om)
   nlinarith only [mul_le_left (m+2) hi,hh]

theorem density_of_summable_misses (h: ∃ E,∀ e≥E, let n:=(2:N)^e
   capped n 1≤3*n ∧ ∀ b<e-3,64*(b+1)*(b+2)*2^b*missed n (b+1)≤n):
   S0102:=by
 obtain ⟨E,hE⟩:=h
 apply density_of_tail_cost
 refine ⟨E,fun e he => ?_⟩
 obtain ⟨hc,hm⟩:=hE e he
 have ht:=tail_series _ _ hm
 dsimp only
 have: 64*tailCost (2^e) (e-3)≤2^e:=by
   apply cancel_mul _ (show 0<e-3+1 by om)
   nlinarith only [ht,nat0_le (2^e)]
 om

/-- All pairs read at successive phases are independent over a full word. -/
theorem pair_trace_bijective (n:N):
   Bijective (fun (v:Fin (4^n)) (t:Fin n) =>
     (⟨(Λ^[t.val] v.val)%4,byO⟩:Fin 4)):=by
 apply (Fintype.bijective_iff_injective_and_card _).mpr
 refine ⟨?_,by simp⟩
 intro a b h
 have hx: 2^(2*n) ∣ a.val ^^^ b.val:=by
   apply (linear_zero_trace_iff ..).mp
   intro j hj
   have ht: (Λ^[j] a.val)%4=(Λ^[j] b.val)%4:=
     congrArg Fin.val (congrFun h ⟨j,hj⟩)
   rw [row_xor]
   exact dvd_mod.mp ((low_eq 2 _ _).mpr ht)
 rw [low_eq,pow_mul,show 2^2=4 by rfl,mod_eq_of_lt a.isLt,mod_eq_of_lt b.isLt] at hx
 exact Fin.ext hx

/-- Count all launches ending in 111 that miss every sparse test. -/
theorem probe_mass (e n:N) (hn: 8*2^e<n):
   (univ.filter fun v:Fin (4^n) => v.val%8=7 ∧
     ∀ t∈probes e,(Λ^[t] v.val)%4≠3).card=3^(7+8*e)*4^(n-(9+8*e)):=by
 let S:=probes e
 have h₁: 1∈S:=by
   unfold S
   clear hn
   induction e with
   | zero => decide
   | succ e ih => rw [probes]; exact mem_union_left _ ih
 have hb (t) (ht: t∈S): 1≤t ∧ t<n:=by
   have:=mem_Icc.mp ((probes_spec e).1 ht); om
 have h₀: 0∉S:=fun h => (by have:=hb 0 h; om)
 have hn':=(hb 1 h₁).2
 let A:=fun t:N => if t=0 then ({3}: Finset (Fin 4)) else
   if t=1 then {1} else if t∈S then univ.erase 3 else univ
 let f:=Equiv.ofBijective _ (pair_trace_bijective n)
 trans (Fintype.piFinset (fun i:Fin n => A i.val)).card
 · apply card_equiv f
   intro v
   rw [mem_filter,Fintype.mem_piFinset]
   have hl: v.val%8=7 ∧ Λ v.val%4≠3 ↔ v.val%4=3 ∧ Λ v.val%4=1:=by
     rw [linear_low_pair,show v.val%8=v.val%16%8 by om,show v.val%4=v.val%16%4 by om]
     exact (show ∀ z:Fin 16,z.val%8=7 ∧ Λ z.val%4≠3 ↔
       z.val%4=3 ∧ Λ z.val%4=1 by decide +kernel) ⟨_,byO⟩
   have he (i:Fin n): (f v i).val=(Λ^[i.val] v.val)%4:=rfl
   constructor
   · rintro ⟨_,ha,h⟩ i
     have hx:=hl.mp ⟨ha,h 1 h₁⟩
     simp only [A]
     split
     · rename_i hi; rw [mem_singleton]; apply Fin.ext; rw [he,hi]; exact hx.1
     split
     · rename_i hi; rw [mem_singleton]; apply Fin.ext; rw [he,hi]; exact hx.2
     split
     · rename_i hi; exact mem_erase.mpr ⟨fun hv => h _ hi ((he i).symm.trans
         (congrArg Fin.val hv)),mem_univ _⟩
     exact mem_univ _
   · intro h
     have h0: f v ⟨0,byO⟩=3:=by simpa [A] using h ⟨0,byO⟩
     have h1: f v ⟨1,hn'⟩=1:=by simpa [A] using h ⟨1,hn'⟩
     have hx:=hl.mpr ⟨congrArg Fin.val h0,congrArg Fin.val h1⟩
     refine ⟨mem_univ _,hx.1,fun t ht => ?_⟩
     by_cases h1: t=1
     · subst t; exact hx.2
     change t∈S at ht
     have hu:=hb _ ht
     have hv:=h ⟨t,hu.2⟩
     simp only [A,show t≠0 by om,h1,ht,↓reduceIte,mem_erase] at hv
     exact fun heq => hv.1 (Fin.ext heq)
 rw [Fintype.card_piFinset,Fin.prod_univ_eq_prod_range (fun i => (A i).card)]
 have hh: insert 0 S ⊆ range n:=by
   intro t ht; rw [mem_insert] at ht
   exact mem_range.mpr (ht.elim (by rintro rfl; om) (fun h => (hb _ h).2))
 rw [←prod_sdiff hh,prod_insert h₀,←mul_prod_erase S _ h₁]
 have hS: S.card=8+8*e:=(probes_spec e).2
 have ha: ∏ t ∈ S.erase 1,(A t).card=∏ _t ∈ S.erase 1,3:=by
   apply prod_congr rfl
   intro t ht
   obtain ⟨h,h'⟩:=mem_erase.mp ht
   have:=hb _ h'
   simp [A,show t≠0 by om,h,h',card_erase_of_mem]
 have hb': ∏ t ∈ range n \ insert 0 S,(A t).card=∏ _t ∈ range n \ insert 0 S,4:=by
   apply prod_congr rfl
   intro t ht
   have hx:=(mem_sdiff.mp ht).2
   simp only [mem_insert,not_or] at hx
   simp [A,hx.1,show t≠1 by rintro rfl; exact hx.2 h₁,hx.2]
 rw [ha,hb',prod_const,prod_const,card_erase_of_mem h₁,card_sdiff_of_subset hh,card_range,
   card_insert_of_notMem h₀,hS,show 8+8*e-1=7+8*e by om,show 8+8*e+1=9+8*e by om]
 simp [A,mul_comm]

/-- Read one bit at each power-of-two offset from the leading one. -/
def phaseBits (b i:N) (j:Fin b):Fin 2:=
 ⟨leading (2^j.val+1) i%2,byO⟩

theorem phaseBits_dvd {b i j:N} (hj: 2^b≤2*(F j+1)) (hji: j ≤ i)
   (h: phaseBits b i=phaseBits b j): 2^b ∣ i-j:=by
 induction b with
 | zero => simp
 | succ b ih =>
   rw [pow_succ'] at hj
   have hd:=ih byO (funext fun k => congrFun h k.castSucc)
   have hw: ∀ a,j≤a → leading (2^b+1) a/2=leading (2^b) a:=by
     intro a ha
     have:=F_mono ha
     unfold leading
     rw [show F a+2-2^b=F a+2-(2^b+1)+1 by om,shiftRight_add,
       shr_div _ 1,pow_one]
   have hu: leading (2^b) i=leading (2^b) j:=by
     cases b with
     | zero =>
       have:=leading_width (w:=1) (i:=i) byD byO
       have:=leading_width (w:=1) (i:=j) byD byO
       simp only [pow_zero]; om
     | succ b => exact (leading_eq_iff (b:=b) (by rw [pow_succ']; have:=pow2_pos b; om)
         le_rfl byO hji).mpr hd
   have hl: leading (2^b+1) i%2=leading (2^b+1) j%2:=
     congrArg Fin.val (congrFun h ⟨b,byO⟩)
   apply (leading_eq_iff (Nat.lt_succ_self (2^b)) (by
     rw [pow_succ']; have:=pow2_pos b; om) byO hji).mp
   change leading (2^b+1) i=leading (2^b+1) j
   have:=hw i hji
   have:=hw j le_rfl
   om

theorem phaseBits_bijective (b t:N) (ht: 2^b≤2*(F t+1)):
   Bijective (fun i:Fin (2^b) => phaseBits b (t+i.val)):=by
 apply (Fintype.bijective_iff_injective_and_card _).mpr
 refine ⟨?_,by simp⟩
 suffices ∀ i j:Fin (2^b),j ≤ i → phaseBits b (t+i.val)=phaseBits b (t+j.val) → i=j by
   intro i j h
   rcases le_total j i with h'|h'
   · exact this _ _ h' h
   · exact (this _ _ h' h.symm).symm
 intro i j hji h
 have:=F_mono (Nat.le_add_right t j.val)
 have hd:=phaseBits_dvd byO byO h
 have:=Nat.eq_zero_of_dvd_of_lt hd byO
 exact Fin.ext byO

theorem phaseBits_iff {b i j:N} (hj: 2^b≤2*(F j+1)) (hji: j ≤ i):
   phaseBits b i=phaseBits b j ↔ 2^b ∣ i-j:=by
 refine ⟨phaseBits_dvd hj hji,fun h => ?_⟩
 obtain ⟨a,ha⟩:=(phaseBits_bijective b i (by have:=F_mono hji; om)).2
   (phaseBits b j)
 have hd:=phaseBits_dvd hj byO ha
 rw [show i+a.val-j=i-j+a.val by om,←Nat.dvd_add_iff_right h] at hd
 simpa [Nat.eq_zero_of_dvd_of_lt hd a.isLt] using ha

theorem phase_zero {i:N} (hi: 89 ≤ i): phaseBits 6 i=0 ↔ i%64=3:=by
 have ha: phaseBits 6 131=0:=by funext j; fin_cases j <;> decide +kernel
 have ht: 31≤F 89:=byK
 rw [←ha]
 rcases le_total 131 i with h|h
 · rw [phaseBits_iff (by have:=F_mono (by decide: 89≤131); om) h]; om
 · rw [eq_comm,phaseBits_iff (by have:=F_mono hi; om) h]; om

theorem weak_iff {a b:N} (h: a%2^115=b%2^115): σ 64 a<14 ↔ σ 64 b<14:=by
 constructor <;> intro ha <;> by_contra! hb
 · have:=shorts_stable (n:=64) (.inr byO) h.symm; om
 · have:=shorts_stable (n:=64) (.inr byO) h; om

theorem weak_sharp: σ 64 86=13 ∧ σ 64 (86+2^114)=14:=byK

/-- One 115-bit test at the chosen phase of each 64-block window. -/
def weakWindows (n:N) (z:Fin 6 → Fin 2):=
 ((range n).filter fun i => phaseBits 6 i=z ∧ σ 64 (β i%2^115)<14).card

private lemma weak_mono {m n:N} (h: m≤n) (z:Fin 6 → Fin 2):
   weakWindows m z≤weakWindows n z:=
 card_le_card (filter_subset_filter _ (range_mono h))

theorem phase_floor (t m:N) (ht: 31≤F t) (z:Fin 6 → Fin 2) (hz: phaseBits 6 t=z):
   14*m≤F (t+64*m)+14*weakWindows (t+64*m) z:=by
 have hp (j:N): phaseBits 6 (t+64*j)=z:=by
   rw [←hz,phaseBits_iff byO byO]
   om
 induction m with
 | zero => simp
 | succ m ih =>
   rw [Nat.mul_succ 64,←add_assoc]
   let i:=t+64*m
   have hh:=shorts_from_71 64 i
   have hl:=weak_mono (show i ≤ i+64 by om) z
   by_cases h: σ 64 (β i%2^115)<14
   · have hs: weakWindows (i+1) z=weakWindows i z+1:=by
       have he: phaseBits 6 i=z:=hp m
       unfold weakWindows
       rw [range_add_one,filter_insert,ite_eq_left (And.intro he h),card_insert_of_notMem (by simp)]
     have:=weak_mono (show i+1 ≤ i+64 by om) z
     unfold i at *; om
   · rw [weak_iff (a:=β i%2^115) (b:=β i) (mod_mod ..)] at h
     unfold i at *; om

/-- At each large scale one phase suffices. Its choice may vary with e. -/
theorem density_of_one_phase
   (h: ∃ E,∀ e≥E,∃ z,768*weakWindows (2^e) z≤2^e): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply by_margin
 refine ⟨2^E+200000,fun i hi => ?_⟩
 obtain ⟨d,he,hl,hs⟩:=dyad (show 2^E≤ i by om)
 let e:=d+1
 change i<2^e at hs
 have:=pow2_pos E
 have hu: 2^e≤2*i:=by rw [pow_succ']; om
 obtain ⟨z,hz⟩:=hE e (by unfold e; om)
 have ht: 31≤F 89:=byK
 obtain ⟨a,ha⟩:=(phaseBits_bijective 6 89 byO).2 z
 let t:=89+a.val
 let m:=(i-t)/64
 have h₁: t+64*m ≤ i:=by unfold m t; om
 have h₂:=phase_floor t m (ht.trans (F_mono (Nat.le_add_right ..))) z ha
 have:=F_mono h₁
 have:=weak_mono (h₁.trans hs.le) z
 unfold m t at *
 om

/-- Indicator for the two-state counting recurrence. -/
private def few (n k v:N):=if σ n v<k then 1 else 0

private def counts:N → N → N × N
 | 0,k => (if k=0 then 0 else 1,if k=0 then 0 else 1)
 | n+1,k =>
   let a:=counts n (k-1)
   let b:=counts n k
   (2*(a.1+a.2),b.1+3*b.2)

private lemma counts_eq (n k:N):
   fiber n 0 (few n k)=(counts n k).1 ∧
   ∀ d,0<d → d<4 → fiber n d (few n k)=(counts n k).2:=by
 have h (n k a b:N) (hm: a%2^(2*n)=b%2^(2*n)): few n k a=few n k b:=by
   unfold few; rw [shorts_mod le_rfl hm]
 induction n generalizing k with
 | zero => cases k <;> simp [counts,fiber,cube,few,digitShorts]
 | succ n ih =>
   constructor
   · have he (a:N): few (n+1) k (4*a+0)=few n (k-1) (δ (4*a+0)):=by
       simp only [few,digitShorts,Nat.mul_mod_right,add_zero,↓reduceIte]
       split_ifs <;> om
     rw [counts,←(ih (k-1)).1,←(ih (k-1)).2 2 byD byD,
       ←sum_short _ _ (h n (k-1))]
     unfold fiber; simp_rw [he]
   · intro d hd hf
     have he (a:N): few (n+1) k (4*a+d)=few n k (δ (4*a+d)):=by
       simp only [few,digitShorts,ite_eq_right (by om: (4*a+d)%4≠0),zero_add]
     have hi:=(ih k).2
     trans fiber (n+1) d (fun v => few n k (δ v))
     · unfold fiber; simp_rw [he]
     rw [sum_long n d hd hf _ (h n k),(ih k).1,hi 1 byD byD,
       hi 2 byD byD,hi 3 byD byD,counts]
     dsimp only; om

theorem weak_window_mass :
   ((range (2^115)).filter fun v => σ 64 v<14).card=2092611599256123509713851299723973:=by
 have hm:=cube_blocks 64 (few 64 14) (fun a b h => by unfold few; rw [shorts_mod le_rfl h])
 obtain ⟨ha,hb⟩:=counts_eq 64 14
 rw [ha,hb 1 byD byD,hb 2 byD byD,hb 3 byD byD,
   show counts 64 14=(10174208045597360558350422639575334912,19465496279609098202651018916593270784)
     by decide +kernel] at hm
 rw [card_eq_sum_ones,sum_filter]
 change cube 115 (few 64 14)=_
 have hs:=cube_scale 115 13 (few 64 14) (fun a b h => by simp only [few,weak_iff h])
 change cube (2*64) (few 64 14)=_ at hs
 rw [hs] at hm
 dsimp only at hm
 om

/-- A start fails if no nonempty prefix through m reaches one third. -/
def stalled (m v:N): Prop:=∀ j ∈ Icc 1 m,3*σ j v<j

instance (m v:N): Decidable (stalled m v):=by unfold stalled; infer_instance

theorem stalled_orbit (m i:N):
   stalled m (β i) ↔ ∀ j ∈ Icc 1 m,3*F (i+j)<3*F i+j:=by
 unfold stalled
 exact forall_congr' fun j => forall_congr' fun _ => by
   have:=shorts_from_71 j i
   om

def stalls (g:N → N) (n:N):=((range n).filter fun i => stalled (g i) (β i)).card

private lemma stalls_mono (g:N → N) {a b:N} (h: a≤b): stalls g a≤stalls g b:=
 card_le_card (filter_subset_filter _ (range_mono h))

/-- A successful jump may overshoot the endpoint. Charge only the uncovered part. -/
theorem recovery_cut (g:N → N) {s n:N} (hs: s≤n):
   let a:=3*F s+stalls g s
   ∃ i≤n,i+a≤s+3*F n+stalls g i ∧ 3*n+a≤s+3*F n+stalls g i+2*(i+g i):=by
 dsimp only
 let P:=fun i => i+3*F s+stalls g s≤s+3*F i+stalls g i
 let i:=Nat.findGreatest P n
 have hi: i≤n:=Nat.findGreatest_le n
 have hp: P i:=Nat.findGreatest_spec hs le_rfl
 unfold P at hp
 have:=F_mono hi
 refine ⟨i,hi,byO,?_⟩
 by_cases he: i=n
 · om
 have hn: ¬stalled (g i) (β i):=by
   intro hfail
   have hc: stalls g (i+1)=stalls g i+1:=by
     unfold stalls
     rw [range_add_one,filter_insert,ite_eq_left hfail,card_insert_of_notMem (by simp)]
   have:=F_mono (Nat.le_add_right i 1)
   have hu: i+1≤n:=byO
   exact Nat.findGreatest_is_greatest (show i < i+1 by om) hu (by unfold P; om)
 rw [stalled_orbit] at hn
 push Not at hn
 obtain ⟨j,hj,h⟩:=hn
 rw [mem_Icc] at hj
 have hh: n < i+j:=by
   by_contra! hle
   have:=stalls_mono g (Nat.le_add_right i j)
   exact Nat.findGreatest_is_greatest (show i < i+j by om) hle (by unfold P; om)
 have hl:=F_lip n (i+j-n)
 rw [Nat.add_sub_of_le hh.le] at hl
 om

/-- At each start i, allow a recovery anywhere up to 2i. -/
theorem density_of_doubling_recovery
   (h: ∃ E,∀ e≥E,22*stalls id (2^e)+14≤2^e): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply by_margin
 refine ⟨3*2^E+10,fun n hn => ?_⟩
 obtain ⟨i,_,ha,hb⟩:=recovery_cut id (nat0_le n)
 rw [id] at hb
 obtain ⟨e,he,hl,hu⟩:=dyad (le_max_left (2^E) i)
 have hs:=hE (e+1) byO
 have hm:=stalls_mono id ((le_max_right ..).trans hu.le)
 rw [pow_succ'] at hs hm
 om

theorem stalled_six (v:N): stalled 6 v ↔ σ 3 v=0 ∧ σ 6 v<2:=by
 constructor
 · intro h
   have:=h 3 byD
   have:=h 6 byD
   om
 rintro ⟨ha,hb⟩ j hj
 rw [mem_Icc] at hj
 have le (k) (hk: j≤k): σ j v≤σ k v:=by
   simpa only [Nat.add_sub_of_le hk] using shorts_mono j (k-j) v
 by_cases h: j≤3
 · have:=le 3 h; om
 have:=le 6 hj.2
 om

theorem stalled_bits {v w:N} (h: v%2048=w%2048): stalled 6 v ↔ stalled 6 w:=by
 change v%2^11=w%2^11 at h
 rw [stalled_six,stalled_six,shorts_mod (n:=3) byD h]
 apply and_congr_right
 intro _
 constructor <;> intro hv <;> by_contra! hw
 · have:=shorts_stable (n:=6) (.inr byO) h.symm; om
 · have:=shorts_stable (n:=6) (.inr byO) h; om

theorem stalled_sharp: stalled 6 9 ∧ ¬stalled 6 (9+2^10):=by
 rw [stalled_six,stalled_six]; decide +kernel

/-- Test just the last eleven bits at each start. -/
theorem density_of_six
   (h: ∃ E,∀ e≥E, let B:=stalls (fun _ => 6)
     5*B (2^e)+6*B (2^(e+1))+53≤5*2^e): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply by_margin
 refine ⟨2^E,fun n hn => ?_⟩
 obtain ⟨e,he,hl,hu⟩:=dyad hn
 have ha:=hE e he
 dsimp only at ha
 have:=F_mono hl
 have:=stalls_mono (fun _ => 6) hu.le
 have hc (i:N): i≤3*F i+stalls (fun _ => 6) i+4:=by
   obtain ⟨j,hj,ha,hb⟩:=recovery_cut (fun _ => 6) (nat0_le i)
   have:=stalls_mono (fun _ => 6) hj
   om
 have:=hc (2^e)
 have:=hc n
 om

/-- For N = 2^e, choose a horizon m for [N,2N). Each failure costs six.
The term 4m pays for the last jump crossing the target prefix. -/
theorem density_of_band_recovery
   (h: ∃ E,∀ e≥E,∃ m, let B:=stalls (fun _ => m)
     6*2^e+6*B (2^(e+1))+4*m+9≤33*F (2^e)+6*B (2^e)): S0102:=by
 obtain ⟨E,hE⟩:=h
 apply by_margin
 refine ⟨2^E,fun n hn => ?_⟩
 obtain ⟨e,he,hl,hu⟩:=dyad hn
 obtain ⟨m,hm⟩:=hE e he
 dsimp only at hm
 obtain ⟨j,hj,ha,hb⟩:=recovery_cut (fun _ => m) hl
 have:=stalls_mono (fun _ => m) (hj.trans hu.le)
 have:=F_mono hl
 om

open scoped Classical in
private noncomputable def stay (n x v:N):=
 if ∀ j ∈ Icc 1 n,3*σ j v<x+j then 1 else 0

private lemma stay_mod (n x a b:N) (h: a%2^(2*n)=b%2^(2*n)):
   stay n x a=stay n x b:=by
 have he (j) (hj: j ∈ Icc 1 n): σ j a=σ j b:=
   shorts_mod (by rw [mem_Icc] at hj; om) h
 unfold stay
 congr 1
 exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [he j hj])

private lemma stay_step (n x v:N):
   stay (n+1) x v=if 3*(if v%4=0 then 1 else 0)≤x then
     stay n (x+1-3*(if v%4=0 then 1 else 0)) (δ v) else 0:=by
 classical
 unfold stay
 simp only [mem_Icc]
 by_cases hx: 3*(if v%4=0 then 1 else 0)≤x
 · rw [ite_eq_left hx]
   congr 1
   apply propext
   constructor
   · intro h j hj
     have:=h (j+1) byO
     rw [digitShorts] at this; om
   · intro h j hj
     cases j with
     | zero => om
     | succ j =>
       rw [digitShorts]
       by_cases hz: j=0
       · subst j; rw [digitShorts]; om
       have:=h j byO
       om
 · rw [ite_eq_right hx]
   apply ite_eq_right
   intro h
   have:=h 1 byO
   rw [digitShorts,digitShorts] at this
   om

private lemma stay_le (n x d:N): fiber n d (stay n x)≤4^n:=by
 unfold fiber cube
 calc
   _ ≤ ∑ _a ∈ range (2^(2*n)),1:=sum_le_sum (by intros; unfold stay; split <;> om)
   _ = _:=by simp [pow_mul]

private lemma stay_zero (n x:N) (h: x<3):
   fiber (n+1) 0 (stay (n+1) x)=0:=by
 unfold fiber cube
 apply sum_eq_zero
 intro a _
 rw [stay_step,ite_eq_right (by simp; om)]

private lemma stay_split (n a d:N) (hd: d<4):
   fiber (n+1) d (stay (n+1) (if d=0 then a+3 else a)) =
   if d=0 then 2*(fiber n 0 (stay n (a+1))+fiber n 2 (stay n (a+1)))
   else fiber n 0 (stay n (a+1))+fiber n 1 (stay n (a+1))+
     fiber n 2 (stay n (a+1))+fiber n 3 (stay n (a+1)):=by
 trans fiber (n+1) d (fun v => stay n (a+1) (δ v))
 · unfold fiber cube
   apply sum_congr rfl
   intro b _
   dsimp only
   rw [stay_step,show (4*b+d)%4=d by om]
   split_ifs <;> first | om | congr 1
 split
 · subst d; exact sum_short _ _ (stay_mod _ _)
 exact sum_long _ d byO hd _ (stay_mod _ _)

-- The mean of y is unchanged. Its variance per step is 4 or 3.
private lemma stay_bound (L n:N) (hn: 3*n+1≤L^2) (x d:N) (hd: d<4):
   let y:=if d=0 then x-1 else x+3
   y≤L+1 → 3*n*fiber (n+1) d (stay (n+1) x)+y^2*4^(n+1)≤2*L*y*4^(n+1):=by
 induction n generalizing x d with
 | zero =>
   intro y hy
   have: y≤2*L:=by
     by_cases h: L=0
     · subst L; norm_num at hn
     om
   simp only [mul_zero,zero_mul,zero_add,sq]
   exact mul_le_right _ (mul_le_right y this)
 | succ n ih =>
   intro y hy
   have hu:=stay_le (n+1+1) x d
   by_cases hb: L≤y
   · have h: 3*(n+1)+y^2≤2*L*y:=by
       rcases (show y=L ∨ y=L+1 by om) with h|h <;> rw [h] <;> nlinarith only [hn]
     nlinarith only [mul_le_right (4^(n+1+1)) h,mul_le_left (3*(n+1)) hu]
   by_cases hf: d=0 ∧ x<3
   · obtain ⟨rfl,hx⟩:=hf
     rw [stay_zero _ _ hx]
     nlinarith only [mul_le_right (4^(n+1+1)) (mul_le_right y (show y≤2*L by om))]
   obtain ⟨a,ha,hx⟩: ∃ a,x=(if d=0 then a+3 else a) ∧ y=(if d=0 then a+2 else a+3):=by
     unfold y; split <;> [exact ⟨x-3,byO,byO⟩; exact ⟨x,rfl,rfl⟩]
   have hi:=ih byO (a+1)
   have ha': a+4≤L+1:=by split at hx <;> om
   have h₀:=hi 0 byD (show a≤L+1 by om)
   have h₁:=hi 1 byD ha'
   have h₂:=hi 2 byD ha'
   have h₃:=hi 3 byD ha'
   norm_num at h₀ h₁ h₂ h₃
   rw [ha,stay_split _ _ d hd,pow_succ' 4 (n+1)] at hu
   rw [ha,stay_split _ _ d hd,pow_succ' 4 (n+1),hx]
   split_ifs at hu ⊢
   · nlinarith only [h₀,h₂,hu,nat0_le (4^(n+1))]
   · nlinarith only [h₀,h₁,h₂,h₃,hu]

/-- Uniform inputs. Take L near the square root of 3n+1. -/
theorem stalled_mass (n L:N) (hl: 2≤L) (hn: 3*n+1≤L^2):
   4*n*((range (4^(n+1))).filter (stalled (n+1))).card+9*4^(n+1)≤6*L*4^(n+1):=by
 have hm:=cube_blocks (n+1) (stay (n+1) 0) (stay_mod _ _)
 rw [stay_zero _ _ byD] at hm
 have h:=stay_bound L n hn 0
 have h₁:=h 1 byD (show 3≤L+1 by om)
 have h₂:=h 2 byD (show 3≤L+1 by om)
 have h₃:=h 3 byD (show 3≤L+1 by om)
 norm_num at h₁ h₂ h₃
 have he: ((range (4^(n+1))).filter (stalled (n+1))).card=
     cube (2*(n+1)) (stay (n+1) 0):=by
   rw [card_eq_sum_ones,sum_filter,cube,pow_mul]
   apply sum_congr rfl
   intro v _
   simp [stay,stalled]
 rw [he]
 nlinarith only [h₁,h₂,h₃,congrArg (n*·) hm]

/-- If the target fails, a whole range of horizons must all stall often. -/
theorem stalled_excess (h: ¬S0102) (N:ℕ):
   ∃ n≥N,∀ r:ℕ,0<r → let m:=48*r^2+1
     10*m+9≤n →
     8*r*((range (4^m)).filter (stalled m)).card≤3*4^m ∧
     3*n<8*stalls (fun _ => m) n:=by
 have hh: ¬∀ n≥N,2*n+3≤11*F n:=
   fun hn => h (by_margin ⟨N,hn⟩)
 push Not at hh
 obtain ⟨n,hn,hf⟩:=hh
 refine ⟨n,hn,?_⟩
 intro r hr m hm
 have hs: 3*n<8*stalls (fun _ => m) n:=by
   obtain ⟨j,hj,ha,hb⟩:=recovery_cut (fun _ => m) (nat0_le n)
   have:=stalls_mono (fun _ => m) hj
   om
 refine ⟨?_,hs⟩
 have he:=stalled_mass (48*r^2) (12*r+1) byO (by nlinarith)
 unfold m
 apply cancel_mul _ (show 0<24*r by om)
 nlinarith only [he,nat0_le (4^(48*r^2+1))]

/-- A step crossing a level of i-3F(i) exactly once on the prefix. -/
def cuts (n:N):=(range n).filter fun i =>
 (∀ j ∈ range n,j≤ i → j+3*F i≤ i+3*F j) ∧
 ∀ j ∈ Ioc i n,i+3*F j< j+3*F i

private def fence (G:N → N) (n:N):=(range n).filter fun i =>
 (∀ j ∈ range n,j≤ i → 5*j+G i<5*i+5+G j) ∧
 ∀ j ∈ Ioc i n,5*i+G j<5*j+G i

/-- Charge each long step for up to five levels, first and last crossings separately. -/
private lemma fence_bound (G:N → N) (n:N)
   (hg: ∀ i,F (i+1)=F i ∧ G (i+1)=G i ∨ G i+5≤G (i+1)):
   5*n+5*F n≤2*G n+5*(fence G n).card:=by
 let L:=(range n).filter fun i => F (i+1)=F i
 let A:=L.filter fun i => ∀ j ∈ range n,j≤ i → 5*j+G i<5*i+5+G j
 let B:=L.filter fun i => ∀ j ∈ Ioc i n,5*i+G j<5*j+G i
 let f:=fun p:N × N => 5*p.1+p.2-G p.1
 have hit (S:Finset N) (i k:N) (hl: 5*i≤k+G i) (hu: k+G (i+1)<5*(i+1))
     (hs: F (i+1)=F i → G (i+1)=G i → i ∈ S): k ∈ (S ×ˢ range 5).image f:=by
   have:=hg i
   exact mem_image.mpr ⟨(i,k+G i-5*i),mem_product.mpr
     ⟨hs byO byO,mem_range.mpr (by dsimp; om)⟩,by dsimp [f]; om⟩
 have hl: L.card+F n=n:=by
   unfold L
   induction n with
   | zero => simp [fastCount]
   | succ n ih =>
     rw [range_add_one,filter_insert]
     have ht: n∉(range n).filter fun i => F (i+1)=F i:=by simp
     rw [fastCount]
     split_ifs <;> simp_all only [card_insert_of_notMem ht] <;> om
 have ha: range (5*n-G n) ⊆ (A ×ˢ range 5).image f:=by
   intro k hk
   rw [mem_range] at hk
   have h: ∃ j,k+G j<5*j:=⟨n,byO⟩
   have hu:=Nat.find_min' h (show k+G n<5*n by om)
   have hv: k+G (Nat.find h)<5*Nat.find h:=Nat.find_spec h
   obtain ⟨i,hi⟩:=succ_of_ne (show Nat.find h≠0 by om)
   rw [hi,Nat.succ_eq_add_one] at hv hu
   have hp (j) (hj: j< i+1): 5*j≤k+G j:=
     not_lt.mp (Nat.find_min h (hi.symm ▸ hj: j<Nat.find h))
   apply hit A i k (hp i (Nat.lt_succ_self i)) hv
   intro he he'
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr byO,he⟩,
     fun j _ hj => by have:=hp j byO; om⟩
 have hb: range (5*n-G n) ⊆ (B ×ˢ range 5).image f:=by
   intro k hk
   rw [mem_range] at hk
   let P:=fun j => 5*j≤k+G j
   let i:=Nat.findGreatest P n
   have hi: i≤n:=Nat.findGreatest_le _
   have hv: 5*i≤k+G i:=Nat.findGreatest_spec (nat0_le n) (show P 0 by simp [P])
   have hn: i<n:=by by_contra! h; rw [show i=n by om] at hv; om
   have hp (j) (hj: i<j) (h': j≤n): k+G j<5*j:=
     not_le.mp (Nat.findGreatest_is_greatest (P:=P) (n:=n) hj h')
   apply hit B i k hv (hp (i+1) (Nat.lt_succ_self i) hn)
   intro he he'
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hn,he⟩,
     fun j hj => by obtain ⟨h,h'⟩:=mem_Ioc.mp hj; have:=hp j h h'; om⟩
 have hu: A ∪ B ⊆ L:=union_subset (filter_subset ..) (filter_subset ..)
 have hi: A ∩ B ⊆ fence G n:=by
   intro i h
   obtain ⟨ha,hb⟩:=mem_inter.mp h
   obtain ⟨hl,h⟩:=mem_filter.mp ha
   exact mem_filter.mpr ⟨(mem_filter.mp hl).1,h,(mem_filter.mp hb).2⟩
 have h₁:=(card_le_card ha).trans card_image_le
 have h₂:=(card_le_card hb).trans card_image_le
 simp only [card_range,card_product] at h₁ h₂
 have:=card_union_add_card_inter A B
 have:=card_le_card hu
 have:=card_le_card hi
 om

/-- The first and last upcrossings each cover n-3F levels among n-F long steps. -/
theorem cut_count (n:N): n≤5*F n+(cuts n).card:=by
 have h:=fence_bound (fun i => 15*F i) n (by
   intro i; have : F i≤F (i+1):=F_mono (Nat.le_succ i); om)
 have hs: fence (fun i => 15*F i) n ⊆ cuts n:=by
   intro i hi
   obtain ⟨hi,ha,hb⟩:=mem_filter.mp hi
   dsimp only at ha hb
   exact mem_filter.mpr ⟨hi,fun j hj h => by have:=ha j hj h; om,
     fun j hj => by have:=hb j hj; om⟩
 have:=card_le_card hs
 om

private def tape:N → N → List Bool
 | 0,_ => []
 | n+1,v => decide (v%4=0)::tape n (δ v)

private lemma tape_len (n v:N): (tape n v).length=n:=by
 induction n generalizing v <;> simp_all [tape]

private lemma tape_split (n k v:N):
   tape (n+k) v=tape n v++tape k (δ^[n] v):=by
 induction n generalizing v with
 | zero => simp [tape]
 | succ n ih => rw [Nat.succ_add,tape,ih,tape,List.cons_append,iter_succ]

private lemma tape_count {j n:N} (h: j≤n) (v:N):
   ((tape n v).take j).count true=σ j v:=by
 induction j generalizing n v with
 | zero => simp [digitShorts]
 | succ j ih =>
   cases n with
   | zero => om
   | succ n =>
     rw [tape,List.take_succ_cons,List.count_cons,ih byO,digitShorts]
     simp [add_comm]

private def wordsOf (l:List Bool):=(range (4^l.length)).filter fun v => tape l.length v=l

private lemma words_mass (l:List Bool): (wordsOf l).card=flagMass false l:=by
 have hp (a:List Bool) (v:N): matchesFlags a v=true ↔ tape a.length v=a:=by
   induction a generalizing v with
   | nil => simp [matchesFlags,tape]
   | cons b a ih => simp [matchesFlags,tape,ih]
 have he: (wordsOf l).card=cube (2*l.length) (flagValue l):=by
   simp only [wordsOf,card_filter,cube,flagValue,hp,pow_mul,show 2^2=4 by decide]
 rw [he]
 cases l with
 | nil => simp [cube,flagValue,matchesFlags,flagMass]
 | cons b l =>
   have h:=cube_blocks _ _ (flags_mod (b::l))
   rw [flagSum _ _ 0 byD,flagSum _ _ 1 byD,
     flagSum _ _ 2 byD,flagSum _ _ 3 byD] at h
   cases b <;> norm_num [flagMass] at h ⊢ <;> om

-- Detailed balance for the two flags, with stationary weights 2 and 1.
private lemma mirror_mass (a b:List Bool):
   flagMass false (a.reverse++false::b)≤3*flagMass false a*flagMass false b:=by
 let w:=fun c:Bool => if c then 1 else 2
 have h (x y:Bool) (l r:List Bool):
     w x*flagMass x (l.reverse++y::r)=w y*flagMass y (l++[x])*flagMass y r:=by
   induction l generalizing y r with
   | nil => cases x <;> cases y <;> simp [flagMass,w]; ring
   | cons c l ih =>
     rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,List.cons_append]
     cases y <;> cases c <;> simp only [flagMass,w,Bool.false_eq_true,↓reduceIte] <;> ring
 have he (l:List Bool) (c:Bool): flagMass c (l++[false])≤3*flagMass c l:=by
   induction l generalizing c with
   | nil => cases c <;> decide
   | cons d l ih =>
     rw [List.cons_append,flagMass]
     conv_rhs => rw [flagMass,mul_left_comm 3]
     exact Nat.mul_le_mul_left _ (ih d)
 have hh:=h false false a b
 simp only [w,Bool.false_eq_true,↓reduceIte,mul_assoc] at hh
 rw [Nat.eq_of_mul_eq_mul_left (by decide: 0<2) hh]
 exact Nat.mul_le_mul_right _ (he a false)


private def wings (m:N):=
 (univ.image (List.ofFn (n:=m) (α:=Bool))).filter fun l =>
   ∀ j ∈ range (m+1),3*(l.take j).count true≤j

private lemma wing_mem {m:N} {l:List Bool}:
   l ∈ wings m ↔ l.length=m ∧ ∀ j ∈ range (m+1),3*(l.take j).count true≤j:=by
 rw [wings,mem_filter,mem_image]
 refine and_congr_left' ⟨?_,?_⟩
 · rintro ⟨f,_,rfl⟩; rw [List.length_ofFn]
 · rintro rfl; exact ⟨l.get,mem_univ _,List.ofFn_get l⟩

private lemma wing_mass (m:N):
   3*(∑ a ∈ wings m,flagMass false a)≤((range (4^(m+1))).filter (stalled (m+1))).card:=by
 let s:=fun a => wordsOf (false::a)
 have hd: (↑(wings m): Set _).PairwiseDisjoint s:=by
   intro a ha b hb h
   apply Finset.disjoint_left.mpr
   intro v hv hw
   have h₁:=(mem_filter.mp hv).2
   have h₂:=(mem_filter.mp hw).2
   rw [List.length_cons,(wing_mem.mp ha).1] at h₁
   rw [List.length_cons,(wing_mem.mp hb).1] at h₂
   exact h (List.cons.inj (h₁.symm.trans h₂)).2
 have he: 3*(∑ a ∈ wings m,flagMass false a)=((wings m).biUnion s).card:=by
   rw [card_biUnion hd,mul_sum]
   exact sum_congr rfl fun a _ => (words_mass (false::a)).symm
 rw [he]
 apply card_le_card
 intro v hv
 obtain ⟨a,ha,hv⟩:=mem_biUnion.mp hv
 obtain ⟨hl,hp⟩:=wing_mem.mp ha
 obtain ⟨hr,ht⟩:=mem_filter.mp hv
 rw [List.length_cons,hl] at hr ht
 refine mem_filter.mpr ⟨hr,?_⟩
 rintro (_|j) hj
 · simp at hj
 rw [mem_Icc] at hj
 have h:=hp j (mem_range.mpr byO)
 rw [←tape_count (n:=m+1) byO v,ht,List.take_succ_cons,List.count_cons_of_ne (by decide: false≠true)]
 om

/-- Both directions start at the shared centre and extend by up to m blocks. -/
def pivot (m v:N): Prop:=
 (∀ j ∈ range (m+1),3*σ m v≤j+3*σ (m-j) v) ∧ stalled (m+1) (δ^[m] v)

instance (m v:N): Decidable (pivot m v):=by unfold pivot; infer_instance

private lemma pivot_words {m v:N} (h: pivot m v):
   ∃ a ∈ wings m,∃ b ∈ wings m,tape (m+(m+1)) v=a.reverse++false::b:=by
 let z:=δ^[m] v
 have hz: z%4≠0:=by
   have hh: 3*σ 1 z<1:=h.2 1 (by simp)
   intro he; simp [digitShorts,he] at hh
 refine ⟨(tape m v).reverse,wing_mem.mpr ⟨by simp [tape_len],?_⟩,
   tape m (δ z),wing_mem.mpr ⟨tape_len ..,?_⟩,?_⟩
 · intro j hj
   rw [List.take_reverse,List.count_reverse,tape_len]
   have hc:=congrArg (List.count true) (List.take_append_drop (m-j) (tape m v))
   have ht:=tape_count (le_refl m) v
   rw [List.take_of_length_le (tape_len ..).le] at ht
   rw [List.count_append,tape_count (Nat.sub_le ..),ht] at hc
   have:=h.1 j hj
   om
 · intro j hj
   have hj':=mem_range.mp hj
   have hh: 3*σ (j+1) z<j+1:=h.2 _ (mem_Icc.mpr byO)
   rw [digitShorts,ite_eq_right hz] at hh
   rw [tape_count byO]
   om
 · rw [tape_split,List.reverse_reverse,tape]
   simp [show δ^[m] v%4≠0 from hz,z]


/-- A shared centre costs at most a factor 4/3 over two independent stalls. -/
theorem pivot_mass (m:N):
   3*((range (4^(m+(m+1)))).filter (pivot m)).card≤
     ((range (4^(m+1))).filter (stalled (m+1))).card^2:=by
 let A:=wings m
 let s:=fun p:List Bool × List Bool => wordsOf (p.1.reverse++false::p.2)
 have hs: (range (4^(m+(m+1)))).filter (pivot m) ⊆ (A ×ˢ A).biUnion s:=by
   intro v hv
   obtain ⟨hr,h⟩:=mem_filter.mp hv
   obtain ⟨a,ha,b,hb,he⟩:=pivot_words h
   refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
   simp only [s,wordsOf,List.length_append,List.length_reverse,List.length_cons,
     (wing_mem.mp ha).1,(wing_mem.mp hb).1,mem_filter]
   exact ⟨hr,he⟩
 apply (Nat.mul_le_mul_left 3 ((card_le_card hs).trans card_biUnion_le)).trans
 apply le_trans _ (Nat.pow_le_pow_left (wing_mass m) 2)
 rw [sum_product]
 have hu (a:List Bool) (_: a ∈ A):
     (∑ b ∈ A,(s (a,b)).card)≤3*flagMass false a*(∑ b ∈ A,flagMass false b):=by
   rw [mul_sum]
   exact sum_le_sum fun b _ => (words_mass _).trans_le (mirror_mass a b)
 apply (Nat.mul_le_mul_left _ (sum_le_sum hu)).trans
 rw [←sum_mul,←mul_sum]
 unfold A
 exact le_of_eq (by ring)

def pivots (m n:N):=((range n).filter fun i => pivot m (β i)).card

private lemma shift_bound {n:N} (m:N) (P Q:N → Prop) [DecidablePred P] [DecidablePred Q]
   (h: ∀ i,m≤ i → i+m<n → P i → Q (i-m)):
   ((range n).filter P).card≤((range n).filter Q).card+2*m:=by
 let S:=(range n).filter Q
 have hs: (range n).filter P ⊆ range m ∪ S.image (·+m) ∪ Ico (n-m) n:=by
   intro i hi
   obtain ⟨hi,hp⟩:=mem_filter.mp hi
   rw [mem_range] at hi
   rw [mem_union,mem_union,mem_range,mem_Ico]
   by_cases hl: i<m
   · exact .inl (.inl hl)
   by_cases hr: n≤ i+m
   · exact .inr ⟨byO,hi⟩
   exact .inl (.inr (mem_image.mpr ⟨i-m,mem_filter.mpr ⟨mem_range.mpr byO,
     h i byO byO hp⟩,byO⟩))
 have:=card_le_card hs
 have:=card_union_le (range m ∪ S.image (·+m)) (Ico (n-m) n)
 have:=card_union_le (range m) (S.image (·+m))
 have he: (S.image (·+m)).card≤S.card:=card_image_le
 change _≤S.card+2*m
 simp only [card_range,Nat.card_Ico] at *
 om

theorem pivot_budget (m n:N): n≤5*F n+pivots m n+2*m:=by
 have hs: (cuts n).card≤pivots m n+2*m:=by
   unfold cuts pivots
   apply shift_bound
   intro i h h' ⟨ha,hb⟩
   constructor
   · intro j hj
     rw [mem_range] at hj
     have h₁:=shorts_from_71 m (i-m)
     have h₂:=shorts_from_71 (m-j) (i-m)
     rw [Nat.sub_add_cancel byO] at h₁
     rw [show i-m+(m-j)=i-j by om] at h₂
     have:=ha (i-j) (mem_range.mpr byO) byO
     om
   · rw [orbit4,←iter_add,show m+(i-m)=i by om,←orbit4,stalled_orbit]
     intro j hj
     rw [mem_Icc] at hj
     have:=hb (i+j) (mem_Ioc.mpr byO)
     om
 have:=cut_count n
 om

theorem pivots_of_failure (h: ¬S0102) (N:ℕ):
   ∃ n≥N,∀ m,n<11*pivots m n+22*m+11:=by
 by_contra! hh
 apply h
 apply by_margin
 refine ⟨N,fun n hn => ?_⟩
 obtain ⟨m,hm⟩:=hh n hn
 have:=pivot_budget m n
 om

/-- The middle state only matters modulo P^m x^(2m+2-floor(m/3)). -/
theorem pivot_residue {m v w a:N}
   (h: δ^[m] v ^^^ δ^[m] w=(P7)^[m] (2^(2*m+2-m/3)*a)):
   pivot m v ↔ pivot m w:=by
 have hp:=(past_digits_iff m v w).mpr ⟨_,h⟩
 have he (j) (hj: j≤m): σ j v=σ j w:=
   hist_count _ _ _ fun i hi => hp i (hi.trans_le hj)
 have hr: 2^(2*m+2-m/3) ∣ (δ^[m] v ^^^ δ^[m] w):=by
   rw [h,Pn_shift]; exact dvd_mul_right ..
 have hl:=(low_eq ..).mp hr
 unfold pivot
 simp only [he m le_rfl,he _ (Nat.sub_le m _)]
 apply and_congr_right
 intro _
 unfold stalled
 refine forall_congr' fun j => forall_congr' fun hj => ?_
 rw [mem_Icc] at hj
 constructor <;> intro ht <;> by_contra! hh
 · have:=shorts_stable (n:=j) (.inr byO) hl.symm; om
 · have:=shorts_stable (n:=j) (.inr byO) hl; om

/-- At each large n a single radius with at most 9% two-sided stalls suffices. -/
theorem density_of_few_pivots
   (h: ∃ N,∀ n≥N,∃ m,2200*m+1100≤n ∧ 100*pivots m n≤9*n): S0102:=by
 obtain ⟨N,hN⟩:=h
 by_contra bad
 obtain ⟨n,hn,hp⟩:=pivots_of_failure bad N
 obtain ⟨m,hm,hc⟩:=hN n hn
 have:=hp m
 om

/-- A stricter two-sided test. Include the common long centre in both lengths. -/
def saddle (m v:N): Prop:=
 (∀ j ∈ range (m+1),16*σ m v<5*(j+1)+16*σ (m-j) v) ∧
 ∀ j ∈ Icc 1 (m+1),16*σ j (δ^[m] v)<5*j

instance (m v:N): Decidable (saddle m v):=by unfold saddle; infer_instance

def saddles (m n:N):=((range n).filter fun i => saddle m (β i)).card

private lemma atCentre {i m n:N} (h: i ∈ fence (fun j => 16*F j) n)
   (hl: m≤ i) (hr: i+m<n) {v:N} (hv: β (i-m)%2^(4*m+2)=v%2^(4*m+2)):
   saddle m v:=by
 obtain ⟨_,ha,hb⟩:=mem_filter.mp h
 dsimp only at ha hb
 have he (d:N) (hd: d≤2*m+1): σ d v+F (i-m)=F (i-m+d):=by
   rw [←shorts_mod byO hv,shorts_from_71]
 have hh:=he m byO
 rw [Nat.sub_add_cancel hl] at hh
 constructor
 · intro j hj
   rw [mem_range] at hj
   have hh':=he (m-j) byO
   rw [show i-m+(m-j)=i-j by om] at hh'
   have:=ha (i-j) (mem_range.mpr byO) byO
   om
 · intro j hj
   rw [mem_Icc] at hj
   have hh':=he (m+j) byO
   rw [shorts_add,←add_assoc,Nat.sub_add_cancel hl] at hh'
   have:=hb (i+j) (mem_Ioc.mpr byO)
   om

theorem saddle_budget (m n:N): 5*n≤27*F n+5*saddles m n+10*m:=by
 have hs: (fence (fun i => 16*F i) n).card≤saddles m n+2*m:=by
   unfold fence saddles
   apply shift_bound
   intro i h h' hi
   exact atCentre (mem_filter.mpr ⟨mem_range.mpr byO,hi⟩) h h' rfl
 have:=fence_bound (fun i => 16*F i) n (by
   intro i; have : F i≤F (i+1):=F_mono (Nat.le_succ i); om)
 om

theorem saddles_of_failure (h: ¬S0102) (N:ℕ):
   ∃ n≥N,∀ m,n≤55*saddles m n+110*m+54:=by
 by_contra! hh
 apply h
 apply by_margin
 refine ⟨N,fun n hn => ?_⟩
 obtain ⟨m,hm⟩:=hh n hn
 have:=saddle_budget m n
 om

theorem density_of_few_saddles
   (h: ∃ N,∀ n≥N,∃ m,11000*m+5400<n ∧ 500*saddles m n≤9*n): S0102:=by
 obtain ⟨N,hN⟩:=h
 by_contra bad
 obtain ⟨n,hn,hp⟩:=saddles_of_failure bad N
 obtain ⟨m,hm,hc⟩:=hN n hn
 have:=hp m
 om

private def tilt (n v:N):=756^(n-σ n v)*715^σ n v

private lemma tilt_le (n:N): 13*cube (2*n) (tilt n)≤14*2970^n:=by
 have hs (j v:N): tilt (j+1) v=(if v%4=0 then 715 else 756)*tilt j (δ v):=by
   unfold tilt; rw [digitShorts]
   have:=shorts_le j (δ v)
   split
   · rw [add_comm 1,Nat.add_sub_add_right,pow_succ' 715,mul_left_comm]
   · rw [zero_add,show j+1-σ j (δ v)=j-σ j (δ v)+1 by om,pow_succ',mul_assoc]
 have hm (j a b:N) (h: a%2^(2*j)=b%2^(2*j)): tilt j a=tilt j b:=by
   unfold tilt; rw [shorts_mod le_rfl h]
 have h:=mgf tilt 756 715 13 14 2970 1 13 n (by simp [tilt,digitShorts])
   hs hm byD byD byD byD
 simp only [one_pow,mul_one] at h
 have:=cube_blocks n _ (hm n)
 have:=h.1
 have:=h.2 1 byD byD
 have:=h.2 2 byD byD
 have:=h.2 3 byD byD
 om

/-- On the uniform cube, the upper bound halves every 584 extra blocks per side. -/
theorem saddle_mass (t:N):
   13*2^t*((range (4^(1168*t+1))).filter (saddle (584*t))).card≤14*4^(1168*t+1):=by
 let n:=1168*t+1
 let S:=(range (4^n)).filter (saddle (584*t))
 let w:=756^(803*t+1)*715^(365*t)
 have hs: w*S.card≤cube (2*n) (tilt n):=by
   unfold cube
   rw [pow_mul,show 2^2=4 by decide]
   apply le_trans _ (sum_le_sum_of_subset (filter_subset ..) : (∑ v ∈ S,tilt n v)≤_)
   rw [card_eq_sum_ones,mul_sum]
   apply sum_le_sum
   intro v hv
   have h:=(mem_filter.mp hv).2
   have hl:=h.1 (584*t) (mem_range.mpr byO)
   rw [Nat.sub_self,digitShorts] at hl
   have hr:=h.2 (584*t+1) (mem_Icc.mpr byO)
   have hx: σ n v≤365*t:=by
     rw [show n=584*t+(584*t+1) by unfold n; om,shorts_add]
     om
   unfold w tilt
   rw [mul_one,show n-σ n v=803*t+1+(365*t-σ n v) by unfold n at *; om,
     pow_add 756 (803*t+1),mul_assoc]
   conv_lhs => rw [←Nat.sub_add_cancel hx,pow_add 715]
   exact mul_le_left _ (mul_le_right _ (pow_le_pow_left (by decide: 715≤756) _))
 have num: 2*2970^1168≤4^1168*(756^803*715^365):=byK
 have hp:=pow_le_pow_left num t
 rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at hp
 have hw: 2^t*2970^n≤4^n*w:=by
   unfold n w
   rw [pow_succ,pow_succ,pow_succ]
   rw [←mul_assoc]
   exact (Nat.mul_le_mul hp (by decide: 2970≤4*756)).trans_eq (by ac_rfl)
 change 13*2^t*S.card≤14*4^n
 apply cancel_mul _ (show 0<w by unfold w; positivity)
 calc
   _=2^t*(13*(w*S.card)):=by ac_rfl
   _≤2^t*(14*2970^n):=mul_le_left _ ((mul_le_left _ hs).trans (tilt_le n))
   _=14*(2^t*2970^n):=by ac_rfl
   _≤14*(4^n*w):=mul_le_left _ hw
   _=w*(14*4^n):=by ac_rfl

/-- Failure forces a positive frequency even as the uniform bound tends to zero. -/
theorem saddle_excess (h: ¬S0102) (T:N):
   ∃ t≥T,1600*t<saddles (584*t) (160000*t) ∧
     13*2^t*((range (4^(1168*t+1))).filter (saddle (584*t))).card≤14*4^(1168*t+1):=by
 obtain ⟨n,hn,hp⟩:=saddles_of_failure h (160000*T+3200000)
 let t:=n/160000+1
 refine ⟨t,by unfold t; om,?_,saddle_mass t⟩
 have hm: saddles (584*t) n≤saddles (584*t) (160000*t):=
   card_le_card (filter_subset_filter _ (range_mono (by unfold t; om)))
 have:=hp (584*t)
 unfold t at *
 om

theorem density_of_saddle_ray
   (h: ∃ T,∀ t≥T,saddles (584*t) (160000*t)≤1600*t): S0102:=by
 obtain ⟨T,hT⟩:=h
 by_contra hn
 obtain ⟨t,ht,ha,_⟩:=saddle_excess hn T
 exact ha.not_ge (hT t ht)

/-- Earlier copies with time and short count synchronized modulo 2^k. -/
def returnsAt (k i:N): Prop:=
 let m:=2920*k
 let q:=2^k
 2*m<q ∧ m≤ i ∧ saddle m (β (i-m)) ∧ ∃ T:Finset N,q≤T.card ∧ ∀ j ∈ T,
   m≤j ∧ j< i ∧ i-j<2^(11679*k+2) ∧ q ∣ i-j ∧ q ∣ F i-F j ∧
   16*(F i-F j)<5*(i-j) ∧ β (j-m)%2^(4*m+2)=β (i-m)%2^(4*m+2)

private lemma missing_returns {n k:N} {S:Finset N} (hS: S ⊆ fence (fun i => 16*F i) n)
   (hk: 17≤k) (hs: ∀ i ∈ S,2920*k≤ i ∧ i+2920*k<n) (hn: 2^(11679*k+2)≤n)
   [DecidablePred (returnsAt k)]:
   2^k*(S.filter fun i => ¬returnsAt k i).card≤3*n:=by
 let m:=2920*k
 let q:=2^k
 let L:=2^(11679*k+2)
 let B:=S.filter fun i => ¬returnsAt k i
 let D:=(range (2^(4*m+2))).filter (saddle m)
 let C:=range (n/L+1) ×ˢ range q ×ˢ range q ×ˢ D
 let f:=fun i => (i/L,i%q,F i%q,β (i-m)%2^(4*m+2))
 have hl: 0<L:=pow2_pos _
 have hq: 0<q:=pow2_pos _
 have hf (i) (hi: i ∈ B): f i ∈ C:=by
   have h:=(mem_filter.mp hi).1
   obtain ⟨ha,hb⟩:=hs i h
   exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right byO)),
     mem_product.mpr ⟨mem_range.mpr (mod_lt _ hq),mem_product.mpr ⟨mem_range.mpr (mod_lt _ hq),
       mem_filter.mpr ⟨mem_range.mpr (mod_lt _ (pow2_pos _)),
         atCentre (hS h) ha hb (mod_mod ..).symm⟩⟩⟩⟩
 -- At most q missing returns for each label.
 have hb: B.card≤C.card*q:=by
   by_contra! h
   obtain ⟨c,_,hc⟩:=exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf h
   let A:=B.filter fun i => f i=c
   change q<A.card at hc
   let i:=A.max' (card_pos.mp (hq.trans hc))
   obtain ⟨hi,he⟩:=mem_filter.mp (show i ∈ A from max'_mem ..)
   obtain ⟨hi,hno⟩:=mem_filter.mp hi
   obtain ⟨ha,hb⟩:=hs i hi
   apply hno
   have hsep: 2*m<q:=by
     unfold m q
     clear * - hk
     induction k,hk using Nat.le_induction with
     | base => decide
     | succ k hk ih => rw [pow_succ']; om
   refine ⟨hsep,ha,atCentre (hS hi) ha hb rfl,A.erase i,by rw [card_erase_of_mem (max'_mem ..)]; om,?_⟩
   intro j hj
   obtain ⟨hne,hj⟩:=mem_erase.mp hj
   have lt: j< i:=lt_of_le_of_ne (le_max' _ _ hj) hne
   obtain ⟨hj,hf⟩:=mem_filter.mp hj
   have e:=hf.trans he.symm
   simp only [f,Prod.mk.injEq] at e
   have hg: i-j<L:=by
     have hu:=Nat.div_add_mod j L
     rw [e.1] at hu
     have:=Nat.div_add_mod i L
     have:=mod_lt i hl
     om
   have hj':=(mem_filter.mp hj).1
   have ht:=(mem_filter.mp (hS hj')).2.2 i (mem_Ioc.mpr ⟨lt,byO⟩)
   dsimp only at ht
   exact ⟨(hs j hj').1,lt,hg,(Nat.modEq_iff_dvd' lt.le).mp e.2.1,
     (Nat.modEq_iff_dvd' (F_mono lt.le)).mp e.2.2.1,byO,e.2.2.2⟩
 have hd: 13*q^4*D.card≤14*L:=by
   have hh:=saddle_mass (5*k)
   rw [show 584*(5*k)=m by unfold m; om,
     show 4^(1168*(5*k)+1)=2^(4*m+2) by
       rw [show 4=2^2 by decide,←pow_mul]; congr 1; unfold m; om] at hh
   change 13*2^(5*k)*D.card≤14*2^(4*m+2) at hh
   rw [show 4*m+2=k+(11679*k+2) by unfold m; om,pow_add,
     show 5*k=k*4+k by om,pow_add,pow_mul] at hh
   change 13*(q^4*q)*D.card≤14*(q*L) at hh
   apply cancel_mul _ hq
   exact (le_of_eq (by ac_rfl)).trans (hh.trans_eq (by ac_rfl))
 simp only [C,card_product,card_range] at hb
 have hw: (n/L+1)*L≤2*n:=by
   rw [Nat.succ_mul,mul_comm (n/L)]
   have:=Nat.mul_div_le n L
   change L≤n at hn
   om
 have hu: 13*(q*B.card)≤14*(2*n):=calc
   _≤13*(q*((n/L+1)*(q*(q*D.card))*q)):=mul_le_left _ (mul_le_left _ hb)
   _=(n/L+1)*(13*q^4*D.card):=by ring
   _≤(n/L+1)*(14*L):=mul_le_left _ hd
   _≤_:=by rw [mul_left_comm]; exact mul_le_left _ hw
 change q*B.card≤3*n
 om

/-- The very same centres work at every scale that fits the prefix. -/
theorem simultaneous_returns_of_failure (h: ¬S0102) (N:ℕ):
   ∃ n≥N,∃ A ⊆ range n,181*n<10000*A.card ∧
     ∀ i ∈ A,∀ k≥17,2^(11679*k+2)≤n → returnsAt k i:=by
 classical
 have bad: ∃ n≥N+1000000,11*F n<2*n+3:=by
   by_contra! hn
   exact h (by_margin ⟨_,hn⟩)
 obtain ⟨n,hn,hf⟩:=bad
 let D:=fence (fun i => 16*F i) n
 let r:=n/100000
 let S:=D.filter fun i => r≤ i ∧ i+r<n
 have hs: S ⊆ D:=filter_subset ..
 have hd: D.card≤S.card+2*r:=by
   have hu: D ⊆ S ∪ range r ∪ Ico (n-r) n:=by
     intro i hi
     have:=mem_range.mp (mem_filter.mp hi).1
     simp only [S,mem_union,mem_filter,hi,mem_range,mem_Ico,true_and]
     om
   have:=card_le_card hu
   have:=card_union_le (S ∪ range r) (Ico (n-r) n)
   have:=card_union_le S (range r)
   simp only [Nat.card_Ico,card_range] at *
   om
 let B:=fun k => S.filter fun i => ¬returnsAt k i
 have hb (k) (hk: 17≤k) (hl: 2^(11679*k+2)≤n): 2^k*(B k).card≤3*n:=by
   have hm: 2920*k≤r:=by
     have hh:=(quadratic_fits (11679*k+2) byO).trans hl
     unfold r
     rw [Nat.le_div_iff_mul_le byD]
     nlinarith only [hh,hk]
   exact missing_returns hs hk (fun i hi => by have:=(mem_filter.mp hi).2; om) hl
 -- Sum the losses over all admissible scales by descending induction.
 have all (a:ℕ) (ha: 17≤a) (hu: a≤n):
     ∃ U:Finset ℕ,2^a*U.card≤6*n ∧
       ∀ k≥a,2^(11679*k+2)≤n → B k ⊆ U:=by
   induction hu using Nat.decreasingInduction with
   | self =>
     refine ⟨∅,by simp,fun k hk hl => ?_⟩
     have:=lt_two_pow_self (n:=11679*k+2)
     om
   | of_succ a ha' ih =>
     obtain ⟨U,hU,hu⟩:=ih byO
     by_cases hl: 2^(11679*a+2)≤n
     · refine ⟨B a ∪ U,?_,?_⟩
       · rw [pow_succ',mul_assoc] at hU
         have:=mul_le_left (2^a) (card_union_le (B a) U)
         rw [mul_add] at this
         have:=hb a ha hl
         om
       · intro k hk h
         rcases hk.eq_or_lt with rfl|ht
         · exact subset_union_left
         · exact (hu k ht h).trans subset_union_right
     · exact ⟨∅,by simp,fun k hk h => (hl ((pow2_le byO).trans h)).elim⟩
 obtain ⟨U,hU,hu⟩:=all 17 le_rfl byO
 refine ⟨n,byO,S \ U,fun i hi => (mem_filter.mp (hs (mem_sdiff.mp hi).1)).1,?_,?_⟩
 · have hh:=fence_bound (fun i => 16*F i) n (by
     intro i; have : F i≤F (i+1):=F_mono (Nat.le_succ i); om)
   change 5*n+5*F n≤2*(16*F n)+5*D.card at hh
   have:=card_le_card (show S ⊆ S \ U ∪ U from fun i hi => by
     by_cases ht: i ∈ U
     · exact mem_union_right _ ht
     · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩))
   have:=card_union_le (S \ U) U
   unfold r at hd
   om
 · intro i hi k hk hl
   by_contra hh
   exact (mem_sdiff.mp hi).2 (hu k hk hl (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hh⟩))

/-- A repeated window imposes both low zeros and a polynomial factor at the centre. -/
theorem return_factor {m a b:N} (h: β a%2^(4*m+2)=β b%2^(4*m+2)):
   (∀ d≤2*m,β (a+d)%4=β (b+d)%4) ∧
   ∃ c,β (a+m) ^^^ β (b+m)=2^(2*m+2+σ m (β a))*(P7)^[m] c:=by
 obtain ⟨c,hc⟩:=(low_eq ..).mpr h
 refine ⟨fun d hd => copy_at h d byO,c,?_⟩
 have he:=move_tail m (β a) (2*m+2+σ m (β a)) c byO
 rw [show μ m (β a)+(2*m+2+σ m (β a))=4*m+2 by have:=cost_eq m (β a); om,
   ←hc,←xor_assoc,xor_self7,zero_xor] at he
 have step (x): β (x+m)=δ^[m] (β x):=by rw [orbit4,orbit4,add_comm,iter_add]
 rw [step,step,he,←xor_assoc,xor_self7,zero_xor]

theorem return_spacing {i a b m q:N} (hm: 2*m<q)
   (ha: q ∣ i-a) (hb: q ∣ i-b) (h: a<b) (hi: b≤ i): a+2*m<b:=by
 have hd:=Nat.dvd_sub ha hb
 rw [show i-a-(i-b)=b-a by om] at hd
 have:=Nat.le_of_dvd byO hd
 om

/-- Equal ranks force the entire span, even of overlapping copies, to be long. -/
theorem flat_span {x y m:N} (h: m≤x) (lt: x<y) (hr: F x=F y)
   (he: β (x-m)%2^(4*m+2)=β (y-m)%2^(4*m+2)):
   F (x-m)=F (y+m+1):=by
 have same (t) (ht: t≤2*m+1): σ t (β (x-m))=σ t (β (y-m)):=
   shorts_stable (.inl byO) he
 have ha:=shorts_from_71 m (x-m)
 have hb:=shorts_from_71 m (y-m)
 rw [Nat.sub_add_cancel h,same m byO] at ha
 rw [Nat.sub_add_cancel byO] at hb
 have flat (t) (ht: t≤2*m+1): F (x-m)=F (y-m+t):=by
   induction t with
   | zero => rw [add_zero]; om
   | succ t ih =>
     have:=ih byO
     have a:=F_mono (show x-m+(t+1)≤y-m+t by om)
     have b:=F_mono (Nat.le_add_right (x-m) (t+1))
     have c:=shorts_from_71 (t+1) (x-m)
     rw [same _ ht] at c
     have:=shorts_from_71 (t+1) (y-m)
     om
 rw [←show y-m+(2*m+1)=y+m+1 by om,flat _ le_rfl]

/-- More than R times 2^b copies in R rank classes require a long flat span. -/
theorem copy_limit {i m k b R:N} {A:Finset N} (hc: R*2^b<A.card)
   (ha: ∀ j ∈ A,m≤j ∧ j≤ i ∧ 2^k ∣ i-j ∧ 2^k ∣ F i-F j ∧
     F i-F j<R*2^k ∧ β (j-m)%2^(4*m+2)=β (i-m)%2^(4*m+2)):
   σ (2*m+1) (β (i-m))=0 ∧ ∃ x ∈ A,∃ y ∈ A,x<y ∧ 2^(k+b) ∣ y-x ∧
     F (x-m)=F (y+m+1) ∧ 4*m+2+2^(k+b)<F (x-m)+2:=by
 let q:=2^k
 let f:=fun j => ((F i-F j)/q,(i-j)/q%2^b)
 have hu: Set.MapsTo f ↑A ↑(range R ×ˢ range (2^b)):=by
   intro j hj
   exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow2_pos k)).mpr
     (ha j hj).2.2.2.2.1),mem_range.mpr (mod_lt _ (pow2_pos b))⟩
 obtain ⟨x,hx,y,hy,hne,e⟩:=exists_ne_map_eq_of_card_lt_of_maps_to
   (by rw [card_product,card_range,card_range]; exact hc) hu
 wlog h: x<y generalizing x y
 · exact this y hy x hx hne.symm e.symm byO
 obtain ⟨ax,bx,dx,rx,_,ex⟩:=ha x hx
 obtain ⟨ay,by',dy,ry,_,ey⟩:=ha y hy
 have eq:=congrArg (q*·) (congrArg Prod.fst e)
 change 2^k*((F i-F x)/2^k)=2^k*((F i-F y)/2^k) at eq
 rw [Nat.mul_div_cancel' rx,Nat.mul_div_cancel' ry] at eq
 have ht:=Nat.ModEq.mul_left' q (show (i-y)/q ≡ (i-x)/q [MOD 2^b] from congrArg Prod.snd e.symm)
 unfold q at ht
 rw [Nat.mul_div_cancel' dy,Nat.mul_div_cancel' dx,←pow_add] at ht
 have hd:=(Nat.modEq_iff_dvd' (show i-y≤ i-x by om)).mp ht
 rw [show i-x-(i-y)=y-x by om] at hd
 have he:=ex.trans ey.symm
 have:=F_mono bx
 have:=F_mono by'
 have hf:=flat_span ax h (show F x=F y by om) he
 have hg:=F_mono (show x-m≤y-m by om)
 have hh:=F_mono (show y-m≤y+m+1 by om)
 refine ⟨?_,x,hx,y,hy,h,hd,hf,flat_gap_bound (b:=k+b) (show x-m<y-m by om) byO
   (by rwa [show y-m-(x-m)=y-x by om]) he⟩
 have hw:=shorts_from_71 (2*m+1) (y-m)
 rw [shorts_stable (.inl byO) ey,show y-m+(2*m+1)=y+m+1 by om] at hw
 om

/-- Trade rank growth against an uninterrupted run of long blocks. -/
theorem return_tradeoff {k i:N} (h: returnsAt k i) (b:N) (hb: b≤k):
   let m:=2920*k
   let L:=2^(11679*k+2)
   (∃ j< i,i-j<L ∧ 2^(k-b+k)≤F i-F j ∧ 16*2^(k-b+k)<5*(i-j) ∧
     2^k ∣ i-j ∧ β (j-m)%2^(4*m+2)=β (i-m)%2^(4*m+2)) ∨
   (σ (2*m+1) (β (i-m))=0 ∧ ∃ x, i<x+L ∧ m≤x ∧ x+2^(k+b)≤ i ∧
     F (x-m)=F (x+2^(k+b)+m+1) ∧ 4*m+2+2^(k+b)<F (x-m)+2):=by
 obtain ⟨_,hi,_,T,ht,hs⟩:=h
 dsimp only
 by_cases he: ∃ j ∈ T,2^(k-b+k)≤F i-F j
 · obtain ⟨j,hj,hr⟩:=he
   obtain ⟨_,lt,hl,hd,_,hg,hw⟩:=hs j hj
   exact .inl ⟨j,lt,hl,hr,byO,hd,hw⟩
 push Not at he
 have ha: i ∉ T:=fun hi => (lt_irrefl i) (hs i hi).2.1
 have hc: 2^(k-b)*2^b<(insert i T).card:=by
   rw [←pow_add,Nat.sub_add_cancel hb,card_insert_of_notMem ha]; om
 obtain ⟨hz,x,hx,y,hy,hxy,hd,hf,hr⟩:=copy_limit (i:=i) (m:=2920*k) (k:=k) hc (by
   intro j hj
   rw [←pow_add]
   rcases mem_insert.mp hj with rfl|h
   · exact ⟨hi,le_rfl,by simp,by simp,by rw [Nat.sub_self]; exact pow2_pos _,rfl⟩
   obtain ⟨a,c,_,d,e,_,f⟩:=hs j h
   exact ⟨a,c.le,d,e,he j h,f⟩)
 have hy': y≤ i:=(mem_insert.mp hy).elim (fun e => e.le) (fun h => (hs y h).2.1.le)
 obtain ⟨hm,_,hl,_⟩:=hs x ((mem_insert.mp hx).resolve_left byO)
 have:=Nat.le_of_dvd (by om: 0<y-x) hd
 refine .inr ⟨hz,x,byO,hm,byO,?_,hr⟩
 exact le_antisymm (F_mono byO) ((F_mono (show x+2^(k+b)+2920*k+1≤y+2920*k+1 by om)).trans hf.ge)

theorem return_floor {k i:N} (h: returnsAt k i): 2^(k+k/2)≤F i:=by
 rcases return_tradeoff h (k/2) byO with ⟨j,_,_,hr,_⟩|⟨_,x,_,_,hx,_,hr⟩
 · exact (pow2_le byO).trans (hr.trans (Nat.sub_le ..))
 · have:=F_mono ((Nat.sub_le x (2920*k)).trans ((Nat.le_add_right ..).trans hx))
   om

end Collatz.P.S0102Aux
