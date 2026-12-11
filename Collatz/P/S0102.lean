import Collatz.S.S0102
import Collatz.P.S0018

/-! Partial results toward S0102 for the fixed seed 71. The packed block orbit
gives a square-root surplus of odd terms, sparse checkpoint criteria for the
full density bound, and a linear-orbit description of short block times.
The density bound itself is checked for every prefix from 3 through 109900. -/

namespace Collatz.P.S0102Aux

open Collatz
open Collatz.D.CarryLessFamily Collatz.P.S0018Aux

def pack (x : Bool × ℕ) : ℕ := (if x.1 then 1 else 0) ^^^ (2 * x.2)

private theorem pack_eq (b : Bool) (a : ℕ) :
    pack (b, a) = (if b then 1 else 0) + 2 * a := by
  cases b
  · simp [pack]
  · exact one_xor_two_mul a

private theorem pack_injective : Function.Injective pack := by
  rintro ⟨b, a⟩ ⟨c, d⟩ h
  rw [pack_eq, pack_eq] at h
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h <;>
    first | exact Prod.ext rfl (by omega) | omega

def jump (q u : ℕ) : ℕ := u ^^^ (u >>> q) ^^^ (u >>> (q + q))

def linear (u : ℕ) : ℕ := jump 1 u

def wordStep (u : ℕ) : ℕ :=
  if u % 4 = 2 then (2 * linear u) ^^^ 2 else linear u

private theorem linear_eq_divs (u : ℕ) :
    linear u = u ^^^ (u / 2) ^^^ (u / 4) := by
  simp [linear, jump, Nat.shiftRight_eq_div_pow]

private theorem linear_xor (a b : ℕ) :
    linear (a ^^^ b) = linear a ^^^ linear b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [linear, jump, Nat.testBit_xor, Nat.testBit_shiftRight]
  have shuffle (a b c d e f : Bool) :
      ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  exact shuffle _ _ _ _ _ _

private theorem linear_eight (a : ℕ) :
    linear (8 * a) = 2 * clMul 7 a := by
  rw [linear, jump, clMul_seven, two_mul_xor, two_mul_xor]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceAdd]
  rw [show 8*a/2 = 2*(2*a) by omega, show 8*a/4 = 2*a by omega]
  rw [show 8*a = 2*(4*a) by ring]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor]
  cases (2 * (4 * a)).testBit j <;> cases (2 * (2 * a)).testBit j <;>
    cases (2 * a).testBit j <;> decide

private theorem packed_split (b : Bool) (r a : ℕ) (hr : r < 4) :
    pack (b, r + 4*a) = pack (b, r) ^^^ (8*a) := by
  rw [← xor_eq_add_of_lt_four hr a]
  simp only [pack, two_mul_xor, S0018Aux.xor_assoc]
  rw [show 2 * (4 * a) = 8 * a by ring]

private theorem linear_packed (b : Bool) (r a : ℕ) (hr : r < 4) :
    linear (pack (b, r + 4*a)) = linear (pack (b, r)) ^^^ (2 * clMul 7 a) := by
  rw [packed_split b r a hr, linear_xor, linear_eight]

private theorem pack_clMul (b : Bool) (r a : ℕ) :
    pack (b, clMul 7 a ^^^ r) = pack (b, r) ^^^ (2 * clMul 7 a) := by
  simp only [pack, two_mul_xor]
  rw [S0018Aux.xor_comm (2 * clMul 7 a) (2*r), ← S0018Aux.xor_assoc]

private theorem twice_xor_low (b a r : ℕ) :
    (2 * (b ^^^ (2 * a))) ^^^ r = (2 * b ^^^ r) ^^^ (4 * a) := by
  rw [two_mul_xor, S0018Aux.xor_right_comm, show 2 * (2 * a) = 4 * a by ring]

private theorem pack_mod_four (b : Bool) (r a : ℕ) :
    pack (b, r + 4*a) % 4 = pack (b, r) % 4 := by
  rw [pack_eq, pack_eq]
  omega

/-- The seven branches of the two-state model reduce to a linear map and
one exceptional residue class. -/
theorem pack_step (x : Bool × ℕ) : pack (step2 x) = wordStep (pack x) := by
  rcases x with ⟨b, a⟩
  obtain ⟨r, u, hr, rfl⟩ : ∃ r u : ℕ, r < 4 ∧ a = r + 4*u :=
    ⟨a % 4, a / 4, Nat.mod_lt _ (by decide), by omega⟩
  have h2 : (r + 4*u) % 2 = r % 2 := by omega
  have h4 : (r + 4*u) % 4 = r := by omega
  have hd : (r + 4*u) / 4 = u := by omega
  have hd' : (r + 4*u) / 2 = r / 2 + 2*u := by omega
  have hu0 : 4 * u % 2 = 0 := by omega
  have hu4 : 4 * u % 4 = 0 := by omega
  have hud : 4 * u / 4 = u := by omega
  unfold wordStep
  rw [pack_mod_four, linear_packed _ _ _ hr]
  interval_cases r <;> cases b <;>
    simp only [step2, h2, h4, hd, hd', hu0, hu4, hud, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff,
      ↓reduceIte, zero_add]
  · conv_lhs => rw [← xor_zero (clMul 7 u), pack_clMul]
    rfl
  · conv_lhs => rw [← xor_zero (clMul 7 u), pack_clMul]
    rfl
  · rw [pack_clMul, clMul_two_mul_right]
    change 4 ^^^ (2 * (2 * clMul 7 u)) =
      (2 * (3 ^^^ (2 * clMul 7 u))) ^^^ 2
    rw [twice_xor_low, show 2 * (2 * clMul 7 u) = 4 * clMul 7 u by ring]
    rfl
  · rw [pack_clMul]
    rfl
  · rw [pack_clMul]
    rfl
  · rw [pack_clMul]
    rfl
  · rw [← one_xor_two_mul, clMul_xor_right, clMul_one_right,
      S0018Aux.xor_right_comm, S0018Aux.xor_comm (7 ^^^ 2), pack_clMul, clMul_two_mul_right]
    change 10 ^^^ (2 * (2 * clMul 7 u)) =
      (2 * (4 ^^^ (2 * clMul 7 u))) ^^^ 2
    rw [twice_xor_low, show 2 * (2 * clMul 7 u) = 4 * clMul 7 u by ring]
    rfl
  · rw [pack_clMul]
    rfl

private theorem jump_double (q u : ℕ) :
    jump q (jump q u) = jump (q + q) u := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [jump, Nat.testBit_xor, Nat.testBit_shiftRight]
  simp only [Nat.add_left_comm, Nat.add_comm]
  have cancel (a b c d e : Bool) :
      ((a ^^ b ^^ c) ^^ (b ^^ c ^^ d) ^^ (c ^^ d ^^ e)) = (a ^^ c ^^ e) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  exact cancel (u.testBit j) (u.testBit (q + j)) (u.testBit (q + (q + j)))
    (u.testBit (q + (q + (q + j)))) (u.testBit (q + (q + (q + (q + j)))))

theorem linear_pow (e u : ℕ) : linear^[2^e] u = jump (2^e) u := by
  induction e generalizing u with
  | zero => rfl
  | succ e ih =>
    rw [show 2^(e+1) = 2^e + 2^e by rw [pow_succ]; omega,
      Function.iterate_add_apply, ih, ih, jump_double]

theorem linear_period {e u : ℕ} (h : u < 2 ^ (2 ^ e)) : linear^[2 ^ e] u = u := by
  rw [linear_pow, jump, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt h, Nat.div_eq_of_lt (h.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))), xor_zero, xor_zero]

theorem linear_period_iff (e u : ℕ) :
    linear^[2 ^ e] u = u ↔ u < 2 ^ (2 ^ e) := by
  constructor
  · intro h
    let q := (2 : ℕ) ^ e
    rw [linear_pow, jump, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      S0018Aux.xor_assoc] at h
    conv_rhs at h => rw [← S0018Aux.xor_zero u]
    change u ^^^ (u / 2 ^ q ^^^ u / 2 ^ (q + q)) = u ^^^ 0 at h
    have hdiv := xor_eq_zero_iff.mp (xor_cancel_left h)
    by_contra! hu
    change 2 ^ q ≤ u at hu
    have hpos : 0 < u / 2 ^ q := Nat.div_pos hu (by positivity)
    have hql : 1 < (2 : ℕ) ^ q := Nat.one_lt_two_pow (by dsimp [q]; positivity)
    have hlt : u / 2 ^ (q + q) < u / 2 ^ q := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      exact Nat.div_lt_self hpos hql
    omega
  · exact linear_period

def wordAt (i : ℕ) : ℕ := pack (step2^[i] (false, 1))

private theorem wordAt_succ (i : ℕ) : wordAt (i + 1) = wordStep (wordAt i) := by
  rw [wordAt, Function.iterate_succ_apply', pack_step]
  rfl

private theorem wordAt_injective : Function.Injective wordAt :=
  pack_injective.comp step2_iter_injective

/-! At a fast step, insert a low bit before applying the same linear rule.
This identifies the next fast step with a first return in a single linear orbit. -/

theorem fast_as_linear {u : ℕ} (h : u % 4 = 2) :
    wordStep u = linear (2 * (u + 1)) := by
  let v := u + 1
  have hu : u = 2 * (u / 2) := by omega
  have huv : v = 1 ^^^ u := by
    calc
      v = 1 + 2 * (u / 2) := by dsimp [v]; omega
      _ = 1 ^^^ (2 * (u / 2)) := (one_xor_two_mul _).symm
      _ = 1 ^^^ u := by rw [← hu]
  have hv₁ : v = 1 ^^^ (2 * (v / 2)) := by
    rw [one_xor_two_mul]
    dsimp [v]
    omega
  have hv₂ : v / 2 = 1 ^^^ (2 * (v / 4)) := by
    rw [one_xor_two_mul]
    dsimp [v]
    omega
  have hp : v ^^^ (v / 2) = 2 * (v / 2) ^^^ 2 * (v / 4) := by
    calc
      _ = (1 ^^^ 2 * (v / 2)) ^^^ (1 ^^^ 2 * (v / 4)) :=
        congrArg₂ Nat.xor hv₁ hv₂
      _ = _ := by rw [xor_four, S0018Aux.xor_self, zero_xor]
  have hh : linear (2 * v) = 2 * linear v := by
    rw [linear_eq_divs, show 2*v/2 = v by omega, show 2*v/4 = v/2 by omega,
      S0018Aux.xor_assoc, hp, linear_eq_divs v, two_mul_xor, two_mul_xor,
      S0018Aux.xor_assoc]
  rw [wordStep, ite_eq_left h]
  change _ = linear (2*v)
  rw [hh, huv, linear_xor, two_mul_xor, S0018Aux.xor_comm (2 * linear 1)]
  rfl

private theorem follow_linear (i k u : ℕ) (h₀ : wordAt i = u)
    (h : ∀ j < k, (linear^[j] u) % 4 ≠ 2) :
    wordAt (i+k) = linear^[k] u := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    have heq := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k)))
    rw [Nat.add_succ, wordAt_succ, heq, wordStep,
      ite_eq_right (h k (Nat.lt_succ_self k)), Function.iterate_succ_apply']

theorem wordAt_fast_return {i r : ℕ} (hi : wordAt i % 4 = 2) (hr : 0 < r)
    (h : ∀ j : ℕ, 0 < j → j < r →
      (linear^[j] (2 * (wordAt i + 1))) % 4 ≠ 2) :
    wordAt (i+r) = linear^[r] (2 * (wordAt i + 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let u := 2 * (wordAt i + 1)
  have hs : wordAt (i+1) = linear u := by rw [wordAt_succ]; exact fast_as_linear hi
  have h' : ∀ j < t, (linear^[j] (linear u)) % 4 ≠ 2 := by
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact h (j+1) (by omega) (by omega)
  rw [show i + (t+1) = (i+1)+t by omega]
  exact (follow_linear (i+1) t (linear u) hs h').trans
    (Function.iterate_succ_apply linear t u).symm

private def trailWord : ℕ → ℕ
  | 0 => 0
  | n + 1 => 6 + 8 * trailWord n

private theorem eight_mul_xor (a b : ℕ) : 8 * (a ^^^ b) = 8*a ^^^ 8*b := by
  rw [show 8*(a ^^^ b) = 2*(4*(a ^^^ b)) by ring, four_mul_xor, two_mul_xor]
  congr 1 <;> ring

private theorem low_xor_eight (r a : ℕ) (hr : r < 4) :
    (2*r) ^^^ (8*a) = 2*r + 8*a := by
  rw [show 8*a = 2*(4*a) by ring, ← two_mul_xor, xor_eq_add_of_lt_four hr]
  ring

private theorem linear_eight_of_two (a : ℕ) (ha : a % 4 = 2) :
    linear (8*a) = 4 ^^^ (8 * linear a) := by
  have h₁ : 8*a/2 = 8*(a/2) := by omega
  have h₂ : 8*a/4 = 4+8*(a/4) := by omega
  rw [linear_eq_divs, linear_eq_divs a, h₁, h₂, ← low_xor_eight 2 (a/4) (by decide),
    eight_mul_xor, eight_mul_xor]
  rw [S0018Aux.xor_comm 4 (8 * (a / 4)), ← S0018Aux.xor_assoc,
    S0018Aux.xor_comm 4]

private theorem linear_trailWord (n : ℕ) :
    linear (trailWord (n+1)) = 4 * 8^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [trailWord, ← low_xor_eight 3 (trailWord (n+1)) (by decide), linear_xor,
      show linear 6 = 4 by decide,
      linear_eight_of_two _ (by rw [trailWord]; omega),
      ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor, ih, pow_succ]
    ring

private theorem linear_four (a : ℕ) : linear (4*a) = clMul 7 a := by
  rw [linear_eq_divs, clMul_seven, show 4*a/2 = 2*a by omega, show 4*a/4 = a by omega,
    S0018Aux.xor_right_comm (4*a), S0018Aux.xor_comm (4*a)]
  exact S0018Aux.xor_right_comm _ _ _

private theorem clMul_pow_two (t a : ℕ) : clMul 7 (2^t*a) = 2^t * clMul 7 a := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', mul_assoc, clMul_two_mul_right, ih, mul_assoc]

private theorem linear_factored (t r a : ℕ) :
    linear^[t] (2^(2*t+r)*a) = 2^r * (clMul 7)^[t] a := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 2*(t+1)+r = (2*t+r)+2 by omega, pow_add]
    rw [show 2^(2*t+r)*2^2*a = 4*(2^(2*t+r)*a) by ring,
      linear_four, clMul_pow_two, ih]

private theorem clMul_iter_odd (t : ℕ) : ((clMul 7)^[t] 1) % 2 = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    let a := (clMul 7)^[t] 1
    rw [Function.iterate_succ_apply', clMul_seven, mod_two_xor, mod_two_xor]
    change (if (if a%2 = (2*a)%2 then 0 else 1) = (4*a)%2 then 0 else 1) = 1
    have ha : a % 2 = 1 := ih
    simp [ha, show (2*a)%2 = 0 by omega, show (4*a)%2 = 0 by omega]

/-- Arbitrarily long waits can occur even immediately after a fast step
from a different seed. Thus a uniform bound on individual gaps is unavailable. -/
theorem long_first_return_family (n : ℕ) :
    ∃ u : ℕ, u % 4 = 2 ∧
      (∀ j, 0 < j → j < 3*n+3 → (linear^[j] (2*(u+1))) % 4 ≠ 2) ∧
      (linear^[3*n+3] (2*(u+1))) % 4 = 2 := by
  let u := 2 + 4*trailWord (2*n+1)
  have hu : u % 4 = 2 := by dsimp [u]; omega
  have ht : 2*(u+1) = trailWord (2*n+2) := by
    dsimp [u]
    conv_rhs => rw [show 2*n+2 = (2*n+1)+1 by omega, trailWord]
    ring
  have hw : linear (2*(u+1)) = 2^(6*n+5) := by
    rw [ht, linear_trailWord, show (4 : ℕ) = 2^2 by decide, show (8 : ℕ) = 2^3 by decide,
      ← pow_mul, ← pow_add]
    congr 1; omega
  refine ⟨u, hu, ?_, ?_⟩
  · intro j hj hl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hl' : 2*t+3 ≤ 6*n+5 := by omega
    let r := (6*n+5) - 2*t
    have he : 6*n+5 = 2*t+r := by dsimp [r]; omega
    have hr : 2 ≤ r := by dsimp [r]; omega
    rw [Function.iterate_succ_apply, hw, he, ← mul_one (2^(2*t+r)), linear_factored]
    rw [show r = (r-2)+2 by omega, pow_add,
      show (2 : ℕ)^2 = 4 by decide, mul_comm (2^(r-2)) 4, mul_assoc]
    omega
  · rw [show 3*n+3 = (3*n+2)+1 by omega, Function.iterate_succ_apply, hw,
      show 6*n+5 = 2*(3*n+2)+1 by omega, ← mul_one (2^(2*(3*n+2)+1)), linear_factored]
    have hb := clMul_iter_odd (3*n+2)
    change (2 * ((clMul 7)^[3*n+2] 1)) % 4 = 2
    omega

private theorem linear_segment (i k : ℕ)
    (h : ∀ j < k, wordAt (i+j) % 4 ≠ 2) :
    wordAt (i+k) = linear^[k] (wordAt i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, wordAt_succ, wordStep,
      ite_eq_right (h k (Nat.lt_succ_self k)), Function.iterate_succ_apply']
    exact congrArg linear (ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k))))

/-- A fast step must occur before the period of the linear map at this width. -/
theorem fast_within_period {i e : ℕ} (h : wordAt i < 2 ^ (2 ^ e)) :
    ∃ j < 2 ^ e, wordAt (i+j) % 4 = 2 := by
  by_contra! hslow
  have hp := linear_segment i (2 ^ e) hslow
  rw [linear_period h] at hp
  have hi := wordAt_injective hp
  have he : 0 < (2 : ℕ) ^ e := by positivity
  omega

def fastCount : ℕ → ℕ
  | 0 => 0
  | i + 1 => fastCount i + if wordAt i % 4 = 2 then 1 else 0

theorem fastCount_mono : Monotone fastCount := by
  apply monotone_nat_of_le_succ
  intro i
  rw [fastCount]
  exact Nat.le_add_right _ _

private theorem xor_shift_right (a b s : ℕ) :
    (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight]

private theorem linear_shift_right (u s : ℕ) :
    linear u >>> s = linear (u >>> s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [linear, jump, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.add_assoc, Nat.add_comm]

private theorem twice_shift_succ (a s : ℕ) :
    (2*a) >>> (s+1) = a >>> s := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight]
  rw [show (s+1)+j = (s+j)+1 by omega, testBit_two_mul_succ]

def topFour (i : ℕ) : ℕ := wordAt i >>> (fastCount i - 2)

private theorem topFour_succ {i : ℕ} (hi : 3 ≤ fastCount i) :
    topFour (i+1) = linear (topFour i) := by
  unfold topFour
  rw [wordAt_succ, wordStep, fastCount]
  split <;> rename_i h
  · have hs : fastCount i + 1 - 2 = (fastCount i - 2)+1 := by omega
    have hz : (2 : ℕ) >>> ((fastCount i - 2)+1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : (2 : ℕ) < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hs, xor_shift_right, twice_shift_succ, hz, xor_zero, linear_shift_right]
  · rw [Nat.add_zero, linear_shift_right]

/-- The four high bits of the actual orbit stay on this one four-cycle.
This supplies an invariant specific to the seed 71. -/
theorem topFour_class {i : ℕ} (hi : 6 ≤ i) :
    topFour i = 12 ∨ topFour i = 9 ∨ topFour i = 15 ∨ topFour i = 11 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have hc : 3 ≤ fastCount (6+j) := (by decide +kernel : 3 ≤ fastCount 6).trans
      (fastCount_mono (by omega))
    rw [Nat.add_succ, topFour_succ hc]
    rcases ih (by omega) with h | h | h | h <;> (rw [h]; decide)

private theorem trail_input_top (n : ℕ) :
    (2+4*trailWord (n+1)) >>> (3*n+1) = 13 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let v := 2+4*trailWord (n+1)
    let k := 3*n
    have h₁ : (2+4*trailWord (n+1+1)) / 8 = v+1 := by
      rw [trailWord]
      dsimp [v]
      omega
    have h₂ : (v+1)/2 = v/2 := by dsimp [v]; omega
    rw [Nat.shiftRight_eq_div_pow] at ih ⊢
    change v / 2^(k+1) = 13 at ih
    rw [show 3*(n+1)+1 = 3+(k+1) by dsimp [k]; omega, pow_add,
      ← Nat.div_div_eq_div_mul, show (2:ℕ)^3 = 8 by decide, h₁,
      pow_succ', ← Nat.div_div_eq_div_mul, h₂,
      Nat.div_div_eq_div_mul, ← pow_succ']
    exact ih

private theorem top_shift_unique {u a b : ℕ}
    (ha : 8 ≤ u >>> a ∧ u >>> a < 16)
    (hb : 8 ≤ u >>> b ∧ u >>> b < 16) : a = b := by
  wlog h : a ≤ b generalizing a b
  · exact (this hb ha (by omega)).symm
  by_contra! hn
  rw [Nat.shiftRight_eq_div_pow] at ha hb
  have hlo : 8 * 2^b ≤ u := (Nat.le_div_iff_mul_le (by positivity)).mp hb.1
  have hhi : u < 16 * 2^a := (Nat.div_lt_iff_lt_mul (by positivity)).mp ha.2
  have hp : 2 * 2^a ≤ (2 : ℕ)^b := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The particular family of long-return witnesses above does not occur
as a fast-step input on the orbit of 71 after its initial six macrosteps. -/
theorem excludes_trail_inputs {i : ℕ} (hi : 6 ≤ i) (n : ℕ) :
    wordAt i ≠ 2+4*trailWord (n+1) := by
  intro h
  have ht := trail_input_top n
  rw [← h] at ht
  have hc := topFour_class hi
  have h₀ : 8 ≤ wordAt i >>> (fastCount i - 2) ∧ wordAt i >>> (fastCount i - 2) < 16 := by
    change 8 ≤ topFour i ∧ topFour i < 16
    omega
  have h₁ : 8 ≤ wordAt i >>> (3*n+1) ∧ wordAt i >>> (3*n+1) < 16 := by
    rw [ht]
    decide
  have he := top_shift_unique h₀ h₁
  have he' : topFour i = 13 := by rw [topFour, he, ht]
  omega

private theorem linear_lt_pow {u e : ℕ} (h : u < 2 ^ e) : linear u < 2 ^ e := by
  have hr (k : ℕ) : u >>> k < 2 ^ e := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt h
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h (hr 1)) (hr (1 + 1))

theorem word_width (i : ℕ) : wordAt i < 2 ^ (fastCount i + 2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [wordAt_succ, wordStep, fastCount]
    have hl := linear_lt_pow ih
    split <;> rename_i h
    · have hshift : 2 * linear (wordAt i) < 2 ^ (fastCount i + 1 + 2) := by
        rw [show fastCount i + 1 + 2 = fastCount i + 2 + 1 by omega, pow_succ]
        omega
      exact Nat.xor_lt_two_pow hshift
        (lt_of_lt_of_le (by decide : (2 : ℕ) < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · simpa [h] using hl

/-- At most twice one plus the current fast-step count until the next fast step. -/
theorem next_fast (i : ℕ) : ∃ j < 2 * (fastCount i + 1), wordAt (i+j) % 4 = 2 := by
  let e := Nat.log 2 (fastCount i + 1) + 1
  have hlow : fastCount i + 1 < 2 ^ e :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hhigh : 2 ^ e ≤ 2 * (fastCount i + 1) := by
    dsimp [e]
    rw [pow_succ]
    have h := Nat.pow_log_le_self 2 (by omega : fastCount i + 1 ≠ 0)
    omega
  obtain ⟨j, hj, hfast⟩ := fast_within_period
    ((word_width i).trans_le (Nat.pow_le_pow_right (by decide) (by omega :
      fastCount i + 2 ≤ 2 ^ e)))
  exact ⟨j, hj.trans_le hhigh, hfast⟩

private theorem fastCount_add_one (i : ℕ) :
    fastCount i + 1 ≤ fastCount (i + 2 * (fastCount i + 1)) := by
  obtain ⟨j, hj, hfast⟩ := next_fast i
  have hh : fastCount (i + j + 1) = fastCount (i + j) + 1 := by
    rw [fastCount, ite_eq_left hfast]
  calc
    fastCount i + 1 ≤ fastCount (i + j) + 1 := Nat.add_le_add_right (fastCount_mono (by omega)) _
    _ = fastCount (i + j + 1) := hh.symm
    _ ≤ _ := fastCount_mono (by omega)

theorem fastCount_at_quadratic_time (n : ℕ) : n ≤ fastCount (n * (n + 1)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let i := n * (n + 1)
    have htime : i + 2 * (n+1) = (n+1)*(n+1+1) := by dsimp [i]; ring
    change n + 1 ≤ fastCount ((n+1)*(n+1+1))
    rw [← htime]
    by_cases h : n + 1 ≤ fastCount i
    · exact h.trans (fastCount_mono (by omega))
    · change n ≤ fastCount i at ih
      have he : fastCount i = n := by omega
      simpa [he] using fastCount_add_one i

/-- Every prefix beats a quadratic ceiling in its number of fast steps. -/
theorem fastCount_quadratic (i : ℕ) :
    i < (fastCount i + 1) * (fastCount i + 2) := by
  by_contra! hi
  have h := fastCount_at_quadratic_time (fastCount i + 1)
  have h' := fastCount_mono (show (fastCount i + 1) * (fastCount i + 1 + 1) ≤ i by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hi)
  omega

/-! The phase counts below use the public Lean derivation at
https://github.com/collatzgraph/collatzgraph/issues/202#issuecomment-7511301536. -/

private theorem count_succ (f : ℕ → ℕ) (n : ℕ) (k : ℕ) :
    oddCount f n (k + 1) = n % 2 + oddCount f (f n) k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount, Function.iterate_succ_apply] at ih ⊢
    omega

private def symCount : ℕ → ℕ × ℕ → ℕ
  | 0, _ => 0
  | k+1, p => p.1 % 2 + symCount k (symStep p)

private theorem affine_count (k : ℕ) (p : ℕ × ℕ) (u : ℕ)
    (hv : symValid k p = true) :
    oddCount CL7 (p.1 ^^^ clMul p.2 u) k = symCount k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a,b⟩
    simp only [symValid, Bool.and_eq_true, beq_iff_eq] at hv
    have hpar : (a ^^^ clMul b u) % 2 = a % 2 := by
      rw [mod_two_xor, clMul_even_mod_two b u hv.1]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    rw [count_succ]
    rw [hpar, CL7_affine a b u hv.1, ih _ hv.2]
    rfl

private theorem class_count (c m r k b : ℕ) (hr : r < 4)
    (hv : symValid k (c ^^^ clMul m (expand4 r), 256*m) = true) :
    oddCount CL7 (c ^^^ clMul m (expand4 (r + 4*b))) k =
      symCount k (c ^^^ clMul m (expand4 r), 256*m) := by
  rw [← xor_eq_add_of_lt_four hr, expand4_xor, expand4_four_mul, clMul_xor_right,
      clMul_256_mul_right, ← xor_assoc]
  exact affine_count k _ _ hv

def stateOffset : State → ℕ
  | .s0 => 0
  | _ => 1

/-- Every block has four odd steps, up to a telescoping state correction. -/
theorem block_count (x : State × ℕ) :
    oddCount CL7 (lift x) (step3Steps x) + stateOffset x.1 =
      4 + stateOffset (step3 x).1 := by
  rcases x with ⟨s,a⟩
  rw [show a = a % 4 + 4*(a/4) by omega]
  generalize a/4 = b
  generalize hr : a % 4 = r
  have hr' : r < 4 := by omega
  have h2 : (r+4*b)%2 = r%2 := by omega
  have h4 : (r+4*b)%4 = r := by omega
  interval_cases r <;> cases s <;>
    simp only [step3Steps, step3, lift, h2, h4, stateOffset,
      Nat.reduceMod, Nat.reduceEqDiff, ite_true, ite_false] <;>
    rw [class_count _ _ _ _ b (by decide) (by decide +kernel)] <;> decide +kernel

def blockState (i : ℕ) : State × ℕ := step3^[i] (.s0, 1)

def shortCount : ℕ → ℕ
  | 0 => 0
  | i+1 => shortCount i + if step3Steps (blockState i) = 4 then 1 else 0

def blockTime : ℕ → ℕ
  | 0 => 3
  | i+1 => blockTime i + step3Steps (blockState i)

private theorem step_length (x : State × ℕ) : step3Steps x = 4 ∨ step3Steps x = 8 := by
  rcases x with ⟨s,a⟩
  cases s with
  | s0 =>
    by_cases ha : a % 2 = 1
    · exact Or.inl (by simp [step3Steps, ha])
    · exact Or.inr (by simp [step3Steps, ha])
  | s1 => exact Or.inr rfl
  | s2 => exact Or.inr rfl

theorem time_identity (i : ℕ) : blockTime i + 4*shortCount i = 3+8*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [blockTime, shortCount]
    rcases step_length (blockState i) with h | h <;> (simp [h]; omega)

theorem reaches_block (i : ℕ) : CL7^[blockTime i] 71 = lift (blockState i) := by
  induction i with
  | zero =>
    change CL7^[3] 71 = 10 ^^^ clMul 175 (expand4 1)
    rw [clMul_expand4_1]
    decide
  | succ i ih =>
    rw [blockTime, Nat.add_comm, Function.iterate_add_apply, ih, lift_step3]
    change lift (step3 (step3^[i] (.s0, 1))) = lift (step3^[i+1] (.s0, 1))
    rw [Function.iterate_succ_apply']

private theorem count_add (n t k : ℕ) :
    oddCount CL7 n (t+k) = oddCount CL7 n t + oddCount CL7 (CL7^[t] n) k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Nat.add_succ, oddCount, ih, oddCount, Nat.add_comm t k, Function.iterate_add_apply]
    omega

theorem odd_identity (i : ℕ) :
    oddCount CL7 71 (blockTime i) = 2 + 4*i + stateOffset (blockState i).1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [blockTime, count_add, reaches_block, ih]
    have h := block_count (blockState i)
    have hs : blockState (i+1) = step3 (blockState i) := Function.iterate_succ_apply' ..
    rw [hs]
    omega

private theorem fast_test_proj (x : State × ℕ) :
    pack (proj x) % 4 = 2 ↔ step3Steps x = 4 := by
  rcases x with ⟨s, a⟩
  cases s <;> simp only [proj, pack_eq, step3Steps, Bool.false_eq_true,
    ↓reduceIte, zero_add] <;> (try split_ifs) <;> omega

private theorem fast_test (i : ℕ) :
    wordAt i % 4 = 2 ↔ step3Steps (blockState i) = 4 := by
  have h := fast_test_proj (blockState i)
  rw [blockState, proj_step3_iter] at h
  simpa only [wordAt, proj, blockState] using h

theorem fastCount_eq_shortCount (i : ℕ) : fastCount i = shortCount i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [fastCount, shortCount, ih, fast_test]

private theorem locate_block {k : ℕ} (hk : 3 ≤ k) :
    ∃ i, blockTime i ≤ k ∧ k < blockTime (i+1) := by
  have hlow (i : ℕ) : i ≤ blockTime i := by
    induction i with
    | zero => simp [blockTime]
    | succ i ih =>
      rcases step_length (blockState i) with h | h <;> rw [blockTime,h] <;> omega
  have hex : ∃ j, k < blockTime (j+1) := ⟨k, by have := hlow (k+1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => exact hk
  | succ n =>
    exact not_lt.mp (Nat.find_min hex (show n < Nat.find hex by omega))

/-- An effective square-root surplus of odd steps on the actual orbit of 71. -/
theorem quadratic_surplus {k : ℕ} (hk : 3 ≤ k) :
    let e := 2 * oddCount CL7 71 k + 6 - k
    2 * k < (e + 4) * (e + 8) + 20 := by
  obtain ⟨i, hi, hnext⟩ := locate_block hk
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have ho := odd_identity i
  have hlen := step_length (blockState i)
  rw [blockTime] at hnext
  have hc := count_add 71 (blockTime i) (k-blockTime i)
  rw [show blockTime i + (k-blockTime i) = k by omega] at hc
  let e := 2 * oddCount CL7 71 k + 6 - k
  change 2 * k < (e + 4) * (e + 8) + 20
  have he : 4 * fastCount i ≤ e := by dsimp [e]; omega
  have htime : 2 * k ≤ 16 * i + 20 := by omega
  have hquad := fastCount_quadratic i
  calc
    2 * k ≤ 16 * i + 20 := htime
    _ < 16 * ((fastCount i + 1) * (fastCount i + 2)) + 20 := by omega
    _ = (4 * fastCount i + 4) * (4 * fastCount i + 8) + 20 := by ring
    _ ≤ (e + 4) * (e + 8) + 20 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

private theorem blockTime_mono : Monotone blockTime := by
  apply monotone_nat_of_le_succ
  intro t
  rw [blockTime]
  exact Nat.le_add_right _ _

private theorem density_inside_block {k i : ℕ} (hi : blockTime i ≤ k)
    (hj : k < blockTime (i+1)) (hs : 2*i + 21 ≤ 11*fastCount i) :
    11*k ≤ 20*oddCount CL7 71 k := by
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have ho := odd_identity i
  have hlen := step_length (blockState i)
  rw [blockTime] at hj
  have hc := count_add 71 (blockTime i) (k-blockTime i)
  rw [show blockTime i + (k-blockTime i) = k by omega] at hc
  omega

/-- The remaining linear estimate for the packed orbit would imply S0102. -/
theorem density_of_eventual_fastCount
    (h : ∃ I : ℕ, ∀ i ≥ I, 2*i + 21 ≤ 11*fastCount i) : Collatz.S.S0102 := by
  obtain ⟨I, hI⟩ := h
  refine ⟨blockTime I, fun k hk => ?_⟩
  have hthree : 3 ≤ k := le_trans (blockTime_mono (Nat.zero_le I)) hk
  obtain ⟨i, hi, hj⟩ := locate_block hthree
  have hii : I ≤ i := by
    by_contra! hlt
    exact (Nat.not_le_of_lt hj) ((blockTime_mono (Nat.succ_le_of_lt hlt)).trans hk)
  exact density_inside_block hi hj (hI i hii)

private theorem fastCount_lipschitz (i j : ℕ) :
    fastCount (i+j) ≤ fastCount i + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, fastCount]
    split <;> omega

/-- Endpoint counts suffice for all block indices between them. -/
theorem interpolate_fastCount {a i b : ℕ} (hi : a ≤ i) (hj : i ≤ b)
    (h : 2*b + 21 ≤ 9*fastCount a + 2*fastCount b) :
    2*i + 21 ≤ 11*fastCount i := by
  have hleft := fastCount_mono hi
  have hright := fastCount_lipschitz i (b-i)
  rw [show i+(b-i) = b by omega] at hright
  omega

/-- Only dyadic checkpoints are required. A fast fraction strictly above 4/13
at these checkpoints eventually provides the additive margin 25. -/
theorem density_of_dyadic_fastCount
    (h : ∃ E : ℕ, ∀ e ≥ E, 4*2^e + 25 ≤ 13*fastCount (2^e)) : Collatz.S.S0102 := by
  obtain ⟨E, hE⟩ := h
  refine density_of_eventual_fastCount ⟨2^E, fun i hi => ?_⟩
  let e := Nat.log 2 i
  have hpos : 0 < i := (by positivity : 0 < (2:ℕ)^E).trans_le hi
  have hlo : 2^e ≤ i := Nat.pow_log_le_self _ hpos.ne'
  have hhi : i < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hge : E ≤ e := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ E by omega)
    omega
  have ha := hE e hge
  have hb := hE (e+1) (by omega)
  rw [pow_succ'] at hb hhi
  apply interpolate_fastCount hlo (Nat.le_of_lt hhi)
  omega

/-- With one extra checkpoint per doubling interval, a quarter of the blocks
being short (plus a fixed margin) at the checkpoints already suffices. -/
theorem density_of_quarter_checkpoints
    (h : ∃ E : ℕ, ∀ e ≥ E, let n := 2^e
      2*n+8 ≤ 4*fastCount (2*n) ∧ 3*n+8 ≤ 4*fastCount (3*n)) : Collatz.S.S0102 := by
  obtain ⟨E, hE⟩ := h
  refine density_of_eventual_fastCount ⟨2^(E+1), fun i hi => ?_⟩
  let d := Nat.log 2 i
  have hpos : 0 < i := (by positivity : 0 < (2:ℕ)^(E+1)).trans_le hi
  have hlo : 2^d ≤ i := Nat.pow_log_le_self 2 hpos.ne'
  have hhi : i < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hd : E+1 ≤ d := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ E+1 by omega)
    omega
  let n := (2 : ℕ)^(d-1)
  have hd' : 2^d = 2*n := by
    change 2^d = 2*2^(d-1)
    conv_lhs => rw [show d = (d-1)+1 by omega, pow_succ']
  obtain ⟨ha, hb⟩ := hE (d-1) (by omega)
  have hc := (hE d (by omega)).1
  change 2*n+8 ≤ 4*fastCount (2*n) at ha
  change 3*n+8 ≤ 4*fastCount (3*n) at hb
  rw [pow_succ', hd'] at hhi
  rw [hd'] at hlo hc
  by_cases hmid : i ≤ 3*n
  · exact interpolate_fastCount hlo hmid (by omega)
  · exact interpolate_fastCount (show 3*n ≤ i by omega) (Nat.le_of_lt hhi) (by omega)

/-- Toggle the last bit. In this coordinate a fast step appends a one before
the linear map, so every older bit can be recovered by shifting the result. -/
def prefixWord (i : ℕ) : ℕ := wordAt i ^^^ 1

private theorem prefixWord_step (i : ℕ) :
    prefixWord (i+1) >>> (fastCount (i+1) - fastCount i) = linear (prefixWord i) := by
  unfold prefixWord
  rw [wordAt_succ, fastCount]
  by_cases h : wordAt i % 4 = 2
  · rw [ite_eq_left h, fast_as_linear h]
    have hxor : wordAt i ^^^ 1 = wordAt i + 1 := by
      have he : wordAt i = 2 * (wordAt i / 2) := by omega
      conv_lhs => rw [he, S0018Aux.xor_comm, one_xor_two_mul]
      omega
    rw [hxor, xor_shift_right, linear_shift_right]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [wordStep, ite_eq_right h, ite_eq_right h, linear_xor]
    simp [show linear 1 = 1 by decide]

/-- Remove exactly the bits acquired during an interval. The entire old word
has followed the linear evolution, regardless of the intervening branches. -/
theorem prefix_transport (i j : ℕ) :
    prefixWord (i+j) >>> (fastCount (i+j) - fastCount i) = linear^[j] (prefixWord i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := fastCount_mono (show i ≤ i+j by omega)
    have h₂ := fastCount_mono (show i+j ≤ i+j+1 by omega)
    rw [Nat.add_succ, show fastCount (i+j+1) - fastCount i =
      (fastCount (i+j+1) - fastCount (i+j)) + (fastCount (i+j) - fastCount i) by omega]
    rw [Nat.shiftRight_add, prefixWord_step, linear_shift_right, ih,
      Function.iterate_succ_apply']

private theorem dyadic_width (e : ℕ) (he : 2 ≤ e) (i : ℕ) (hi : i ≤ 2^e) :
    prefixWord i < 2^(2^e) := by
  let n := (2 : ℕ)^e
  have hn : 4 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hf := fastCount_lipschitz 4 (n-4)
  rw [show 4+(n-4) = n by omega, show fastCount 4 = 1 by decide +kernel] at hf
  have hm : fastCount i ≤ fastCount n := fastCount_mono hi
  have hw : wordAt i < 2^n := (word_width i).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.xor_lt_two_pow hw (Nat.one_lt_two_pow (by omega))

/-- The words at successive dyadic times are nested binary prefixes from time four on. -/
theorem dyadic_word_prefix (e : ℕ) (he : 2 ≤ e) :
    prefixWord (2^(e+1)) >>> (fastCount (2^(e+1)) - fastCount (2^e)) = prefixWord (2^e) := by
  let n := (2 : ℕ)^e
  rw [show (2:ℕ)^(e+1) = n+n by dsimp [n]; rw [pow_succ]; omega, prefix_transport]
  exact linear_period (dyadic_width e he n le_rfl)

private theorem iterate_shift_right (i v d : ℕ) :
    (linear^[i] v) >>> d = linear^[i] (v >>> d) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', linear_shift_right, ih,
      Function.iterate_succ_apply']

/-- One word, taken at a dyadic endpoint, reconstructs every previous word
by linear evolution and removal of a suffix. -/
theorem read_dyadic_word {e i : ℕ} (he : 2 ≤ e) (hi : i ≤ 2^e) :
    (linear^[i] (prefixWord (2^e))) >>> (fastCount (2^e) - fastCount i) = prefixWord i := by
  have hn : i + (2^e-i) = 2^e := by omega
  have ht := prefix_transport i (2^e-i)
  rw [hn] at ht
  rw [iterate_shift_right, ht, ← Function.iterate_add_apply, hn]
  exact linear_period (dyadic_width e he i hi)

private theorem prefix_fast_test (i : ℕ) : wordAt i % 4 = 2 ↔ prefixWord i % 4 = 3 := by
  unfold prefixWord
  rw [show 4 = 2^2 by decide, Nat.xor_mod_two_pow]
  generalize hr : wordAt i % 2^2 = r
  have hlt : r < 4 := hr ▸ Nat.mod_lt _ (by decide)
  interval_cases r <;> decide

/-- A short block occurs exactly at a binary 11 in the fixed endpoint word
after its linear evolution to the specified time. -/
theorem fast_test_dyadic_word {i e : ℕ} (he : 2 ≤ e) (hi : i ≤ 2^e) :
    step3Steps (blockState i) = 4 ↔
      ((linear^[i] (prefixWord (2^e))) >>> (fastCount (2^e) - fastCount i)) % 4 = 3 := by
  rw [read_dyadic_word he hi, ← fast_test, prefix_fast_test]

/-- Retain the prefix through rank m of a word at a dyadic time. Once rank
m has been reached, later doublings preserve these same bits. -/
def rankWord (e m : ℕ) : ℕ :=
  prefixWord (2^e) >>> (fastCount (2^e) - m)

theorem rankWord_stable {e m : ℕ} (he : 2 ≤ e) (hm : m ≤ fastCount (2^e)) :
    rankWord (e+1) m = rankWord e m := by
  have hf : fastCount (2^e) ≤ fastCount (2^(e+1)) :=
    fastCount_mono (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ e))
  unfold rankWord
  rw [show fastCount (2^(e+1)) - m =
    (fastCount (2^(e+1)) - fastCount (2^e)) + (fastCount (2^e) - m) by omega,
    Nat.shiftRight_add, dyadic_word_prefix e he]

/-- A schedule of marked pairs in one linear orbit certifies a deadline for m
short blocks. The schedule can wait past the first eligible time at any rank. -/
theorem rank_of_linear_schedule {e m : ℕ} (he : 2 ≤ e) (hm : m ≤ fastCount (2^e))
    (t : ℕ → ℕ) (ht : StrictMono t)
    (marks : ∀ r < m, ((linear^[t r] (rankWord e m)) >>> (m-r)) % 4 = 3) :
    m ≤ fastCount (t m) := by
  by_cases hend : 2^e ≤ t m
  · exact hm.trans (fastCount_mono hend)
  have reach (r : ℕ) (hr : r ≤ m) : r ≤ fastCount (t r) := by
    induction r with
    | zero => omega
    | succ r ih =>
      have hlt : r < m := hr
      have hnow := ih hlt.le
      have hstep : t r + 1 ≤ t (r+1) := ht (Nat.lt_succ_self r)
      have hafter := fastCount_mono hstep
      by_cases heq : fastCount (t r) = r
      · have hmark := marks r hlt
        have htime : t r ≤ 2^e := (ht.monotone hlt.le).trans (by omega)
        rw [rankWord, ← iterate_shift_right, ← Nat.shiftRight_add,
          show fastCount (2^e) - m + (m-r) = fastCount (2^e) - fastCount (t r) by omega,
          read_dyadic_word he htime] at hmark
        have hfast := (prefix_fast_test (t r)).mpr hmark
        rw [fastCount, ite_eq_left hfast] at hafter
        omega
      · exact (show r+1 ≤ fastCount (t r) by omega).trans
          (fastCount_mono (ht.monotone (Nat.le_succ r)))
  exact reach m le_rfl

/-- To prove the bias, it suffices to certify the next rank before this
linear deadline, for every sufficiently large number of short blocks. -/
theorem density_of_rank_deadlines
    (h : ∃ M : ℕ, ∀ m ≥ M, ∃ t, m+1 ≤ fastCount t ∧ 2*t+19 ≤ 11*m) :
    Collatz.S.S0102 := by
  obtain ⟨M, hM⟩ := h
  refine density_of_eventual_fastCount ⟨M*(M+1), fun i hi => ?_⟩
  have hm := (fastCount_at_quadratic_time M).trans (fastCount_mono hi)
  obtain ⟨t, hr, htime⟩ := hM (fastCount i) hm
  have hlt : i < t := by
    by_contra! hle
    have := fastCount_mono hle
    omega
  omega

private def countedStep (x : ℕ × ℕ) : ℕ × ℕ :=
  (wordStep x.1, x.2 + if x.1 % 4 = 2 then 1 else 0)

private def runBlocks : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, x => x
  | n+1, x => runBlocks n (countedStep x)

private theorem runBlocks_spec (n i : ℕ) :
    runBlocks n (wordAt i, fastCount i) = (wordAt (i+n), fastCount (i+n)) := by
  induction n generalizing i with
  | zero => simp [runBlocks]
  | succ n ih =>
    have hs : countedStep (wordAt i, fastCount i) = (wordAt (i+1), fastCount (i+1)) := by
      rw [wordAt_succ, fastCount]; rfl
    rw [runBlocks, hs, ih, Nat.add_right_comm i 1 n]
    rfl

private theorem count_at (n : ℕ) : (runBlocks n (2, 0)).2 = fastCount n := by
  simpa only [Nat.zero_add, show wordAt 0 = 2 by decide, show fastCount 0 = 0 by rfl]
    using congrArg Prod.snd (runBlocks_spec n 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem initial_checkpoints (e : ℕ) (hlo : 5 ≤ e) (hhi : e ≤ 13) :
    4*2^e + 25 ≤ 13*fastCount (2^e) := by
  rw [← count_at]
  interval_cases e <;> decide +kernel

private def checkRaw : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | len+1, n, k, c =>
      decide (11*k ≤ 20*c) && checkRaw len (CL7 n) (k+1) (c + n%2)

private theorem checkRaw_sound (len k : ℕ)
    (h : checkRaw len (CL7^[k] 71) k (oddCount CL7 71 k) = true) :
    ∀ j, k ≤ j → j < k+len → 11*j ≤ 20*oddCount CL7 71 j := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    simp only [checkRaw, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hlo hhi
    by_cases he : j = k
    · simpa [he] using h.1
    · apply ih (k+1) _ j (by omega) (by omega)
      simpa only [Function.iterate_succ_apply', oddCount] using h.2

/-- The bias accumulated by block n pays for all raw prefixes through
`40 * fastCount n - 60`, even if every subsequent block is long. -/
theorem density_from_accumulated_count {n k : ℕ} (hstart : blockTime n ≤ k)
    (hbudget : k+60 ≤ 40*fastCount n) : 11*k ≤ 20*oddCount CL7 71 k := by
  obtain ⟨i, hi, hj⟩ := locate_block ((blockTime_mono (Nat.zero_le n)).trans hstart)
  have hni : n ≤ i := by
    by_contra! hlt
    exact (Nat.not_le_of_lt hj) ((blockTime_mono (Nat.succ_le_of_lt hlt)).trans hstart)
  have hf := fastCount_mono hni
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have ho := odd_identity i
  have hlen := step_length (blockState i)
  rw [blockTime] at hj
  have hc := count_add 71 (blockTime i) (k-blockTime i)
  rw [show blockTime i + (k-blockTime i) = k by omega] at hc
  omega

/-- A finite instance on the actual seed. The early raw steps are checked once.
Nine checkpoints cover the middle; the last count covers the remaining tail. -/
theorem initial_density {k : ℕ} (hk : 3 ≤ k) (hmax : k ≤ 109900) :
    11*k ≤ 20*oddCount CL7 71 k := by
  by_cases hearly : k < 207
  · exact checkRaw_sound 204 3 (by decide +kernel) k hk (by omega)
  obtain ⟨i, h₁, h₂⟩ := locate_block hk
  have baseTime (n : ℕ) : blockTime n + 4 * fastCount n = 3+8*n := by
    rw [fastCount_eq_shortCount, time_identity]
  have hc₁ : fastCount 32 = 13 := by rw [← count_at]; decide +kernel
  have ht₁ := baseTime 32
  have hlo : 32 ≤ i := by
    by_contra! h
    have := blockTime_mono (show i+1 ≤ 32 by omega)
    omega
  have hc₂ : fastCount 8192 = 2749 := by
    rw [← count_at]
    set_option maxRecDepth 32768 in decide +kernel
  by_cases hend : 8192 ≤ i
  · exact density_from_accumulated_count ((blockTime_mono hend).trans h₁) (by omega)
  let e := Nat.log 2 i
  have hpow : 2^e ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hnext : i < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he₁ : 5 ≤ e := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ 5 by omega)
    omega
  have he₂ : e+1 ≤ 13 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ e by omega)
    omega
  have ha := initial_checkpoints e he₁ (by omega)
  have hb := initial_checkpoints (e+1) (by omega) he₂
  rw [pow_succ'] at hb hnext
  exact density_inside_block h₁ h₂ (interpolate_fastCount hpow (Nat.le_of_lt hnext) (by omega))

end Collatz.P.S0102Aux
