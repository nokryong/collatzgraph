import Collatz.S.S0102
import Collatz.P.S0018

/-! Partial results toward S0102 for the fixed seed 71. The packed block orbit
gives a square-root surplus of odd terms, sparse checkpoint criteria for the
full density bound, and a linear-orbit description of short block times.
The density bound itself is checked for every prefix from 3 through 109900.
In digit coordinates, growth from sparse two-bit seeds tests the checkpoint
bounds. Other unbounded CL7 orbits can shadow 71 and later fall below 11/20.
Summing the actual dyadic waiting times sharpens the unconditional surplus
both uniformly and along an unbounded sequence of prefixes. -/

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

/-! In the polynomial representation, the boundary word is (1+x)u+x.
On short blocks it trades one factor of x for P = 1+x+x². A long block
leaves a nonzero residue modulo P. -/

private def adjacent (u : ℕ) : ℕ := u ^^^ (2*u)

def boundaryWord (u : ℕ) : ℕ := adjacent u ^^^ 2

private theorem adjacent_xor (a b : ℕ) :
    adjacent (a ^^^ b) = adjacent a ^^^ adjacent b := by
  unfold adjacent
  rw [two_mul_xor, xor_four]

private theorem adjacent_double (u : ℕ) : adjacent (2*u) = 2*adjacent u := by
  simp only [adjacent, two_mul_xor]

private theorem boundary_xor (a b : ℕ) :
    boundaryWord (a ^^^ b) = boundaryWord a ^^^ adjacent b := by
  rw [boundaryWord, adjacent_xor, S0018Aux.xor_right_comm]
  rfl

private theorem adjacent_mul_seven (u : ℕ) : adjacent (clMul 7 u) = clMul 7 (adjacent u) := by
  simp only [adjacent, clMul_xor_right, clMul_two_mul_right]

private theorem adjacent_four (u : ℕ) : adjacent (4*u) = 4*adjacent u := by
  rw [show 4*u = 2*(2*u) by omega, adjacent_double, adjacent_double]
  omega

private theorem seven_four (u : ℕ) : clMul 7 (4*u) = 4*clMul 7 u := by
  rw [show 4*u = 2*(2*u) by omega, clMul_two_mul_right, clMul_two_mul_right]
  omega

private theorem wordStep_split (r a : ℕ) (hr : r < 4) :
    wordStep (r+4*a) = wordStep r ^^^
      (if r = 2 then 2*clMul 7 a else clMul 7 a) := by
  have hm : (r+4*a)%4 = r := by omega
  unfold wordStep
  rw [hm, Nat.mod_eq_of_lt hr, ← xor_eq_add_of_lt_four hr, linear_xor, linear_four]
  by_cases h : r = 2
  · simp only [h, ↓reduceIte, two_mul_xor, S0018Aux.xor_right_comm (2*linear 2)]
  · simp [h]

/-- Split off the two low bits d. Replace the factor x² on the high
part by P; a zero digit also introduces one factor of x. -/
def digitStep (v : ℕ) : ℕ :=
  if v%4 = 0 then 2*clMul 7 (v/4) else clMul 7 (v/4) ^^^ (v%4)

private theorem digitStep_split (b a : ℕ) :
    digitStep (b ^^^ (4*a)) = digitStep b ^^^
      (if b%4 = 0 then 2*clMul 7 a else clMul 7 a) := by
  have hm : (b ^^^ (4*a)) % 4 = b%4 := by
    rw [show 4 = 2^2 by decide, Nat.xor_mod_two_pow, Nat.mul_mod_right, xor_zero]
  have hd : (b ^^^ (4*a)) / 4 = b/4 ^^^ a := by
    have hs := xor_shift_right b (4*a) 2
    simpa [Nat.shiftRight_eq_div_pow] using hs
  simp only [digitStep, hm, hd, clMul_xor_right]
  split
  · exact two_mul_xor _ _
  · exact S0018Aux.xor_right_comm _ _ _

theorem boundary_step (u : ℕ) : boundaryWord (wordStep u) = digitStep (boundaryWord u) := by
  obtain ⟨r,a,hr,rfl⟩ : ∃ r a : ℕ, r < 4 ∧ u = r+4*a :=
    ⟨u%4,u/4,Nat.mod_lt _ (by decide),by omega⟩
  have hs : boundaryWord (r+4*a) = boundaryWord r ^^^ (4*adjacent a) := by
    rw [← xor_eq_add_of_lt_four hr, boundary_xor, adjacent_four]
  rw [wordStep_split _ _ hr, boundary_xor, hs, digitStep_split]
  have hb : boundaryWord r % 4 = 0 ↔ r=2 := by interval_cases r <;> decide +kernel
  simp only [hb]
  have hl : boundaryWord (wordStep r) = digitStep (boundaryWord r) := by
    interval_cases r <;> decide +kernel
  rw [hl]
  split <;> simp only [adjacent_double, adjacent_mul_seven]

private theorem boundary_fast_iff (u : ℕ) : 4 ∣ boundaryWord u ↔ u%4 = 2 := by
  obtain ⟨r,a,hr,rfl⟩ : ∃ r a : ℕ, r < 4 ∧ u = r+4*a :=
    ⟨u%4,u/4,Nat.mod_lt _ (by decide),by omega⟩
  have hm : (r+4*a)%4 = r := by omega
  rw [hm, ← xor_eq_add_of_lt_four hr, boundary_xor, adjacent_four, Nat.dvd_iff_mod_eq_zero,
    show 4 = 2^2 by decide, Nat.xor_mod_two_pow]
  simp only [show 2^2 = 4 by decide, Nat.mul_mod_right, xor_zero]
  interval_cases r <;> decide

private theorem seven_same_parity (a : ℕ) : clMul 7 a % 2 = a%2 := by
  rw [clMul_seven, mod_two_xor, mod_two_xor]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    simp [h, show 2*a%2 = 0 by omega, show 4*a%2 = 0 by omega]

private theorem pow_two_dvd_map (f : ℕ → ℕ) (double : ∀ a, f (2*a) = 2*f a)
    (parity : ∀ a, f a%2 = a%2) (r a : ℕ) : 2^r ∣ f a ↔ 2^r ∣ a := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    by_cases h : 2 ∣ a
    · obtain ⟨b,rfl⟩ := h
      rw [pow_succ', double]
      simpa only [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] using ih b
    · have hs : ¬ 2 ∣ f a := by simpa [Nat.dvd_iff_mod_eq_zero, parity] using h
      have hd : 2 ∣ 2^(r+1) := dvd_pow_self _ (by omega)
      exact ⟨fun h' => (hs (hd.trans h')).elim, fun h' => (h (hd.trans h')).elim⟩

private theorem pow_two_dvd_seven (r a : ℕ) : 2^r ∣ clMul 7 a ↔ 2^r ∣ a :=
  pow_two_dvd_map (clMul 7) (clMul_two_mul_right 7) seven_same_parity r a

def boundaryAt (i : ℕ) : ℕ := boundaryWord (wordAt i)

private theorem boundary_short (i : ℕ) (h : wordAt i % 4 = 2) :
    2*boundaryAt (i+1) = clMul 7 (boundaryAt i) := by
  obtain ⟨a, ha⟩ := (boundary_fast_iff (wordAt i)).mpr h
  unfold boundaryAt
  rw [wordAt_succ, boundary_step, ha, digitStep]
  simp [seven_four, show 2*(2*clMul 7 a) = 4*clMul 7 a by omega]

private theorem all_short_iff (i r : ℕ) : fastCount (i+r) = fastCount i + r ↔
    ∀ j < r, wordAt (i+j) % 4 = 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb := fastCount_lipschitz i r
    rw [Nat.add_succ, fastCount]
    by_cases h : wordAt (i+r)%4 = 2
    · simp only [h, ↓reduceIte]
      constructor
      · intro hh j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
        · exact ih.mp (by omega) j hl
        · exact h
      · intro hh
        have := ih.mpr (fun j hj => hh j (by omega))
        omega
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ⟨fun hh => by omega, fun hh => (h (hh r (by omega))).elim⟩

/-- The next r+1 blocks are all short exactly when the boundary polynomial
has at least r+2 trailing zero bits. This tests a whole run from one word. -/
theorem short_run_iff (i r : ℕ) :
    fastCount (i+(r+1)) = fastCount i + (r+1) ↔ 2^(r+2) ∣ boundaryAt i := by
  rw [all_short_iff]
  induction r generalizing i with
  | zero => simpa [boundaryAt, Nat.lt_one_iff] using (boundary_fast_iff (wordAt i)).symm
  | succ r ih =>
    have hsplit : (∀ j < r+1+1, wordAt (i+j)%4 = 2) ↔
        wordAt i%4 = 2 ∧ ∀ j < r+1, wordAt (i+1+j)%4 = 2 := by
      constructor
      · intro h
        exact ⟨by simpa using h 0 (by omega), fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j+1) (by omega)⟩
      · rintro ⟨h₀,h⟩ (_ | j) hj
        · exact h₀
        · simpa [Nat.add_assoc, Nat.add_comm 1 j] using h j (by omega)
    rw [hsplit, ih]
    have hsmall : 4 ∣ 2^(r+1+2) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ r+1+2)
    by_cases h : wordAt i % 4 = 2
    · simp only [h, true_and]
      have hs := boundary_short i h
      have hp := pow_two_dvd_seven (r+1+2) (boundaryAt i)
      rw [← hs, show r+1+2 = (r+2)+1 by omega, pow_succ'] at hp
      rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hp
      simpa only [show r+1+2 = (r+2)+1 by omega, pow_succ'] using hp
    · have hn : ¬ 4 ∣ boundaryAt i := fun hh => h ((boundary_fast_iff _).mp hh)
      exact ⟨fun hh => (h hh.1).elim, fun hh => (hn (hsmall.trans hh)).elim⟩

theorem boundary_orbit (i : ℕ) : boundaryAt i = digitStep^[i] 4 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact (congrArg boundaryWord (wordAt_succ i)).trans (boundary_step _)

/-- The low digit that leaves the input can be recovered from the output
as its remainder modulo P, including on the zero branch. -/
theorem digit_remainder (v : ℕ) : modP (digitStep v) = modP (v%4) := by
  unfold digitStep
  split <;> rename_i h
  · rw [modP_two_mul, modP_clMul_seven, h, modP_zero]
    rfl
  · exact modP_clMul7_xor _ _

private def sevenPowerDivides (r v : ℕ) : Prop := ∃ a, v = (clMul 7)^[r] a

private theorem seven_iter_double (r a : ℕ) :
    (clMul 7)^[r] (2*a) = 2*((clMul 7)^[r] a) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, clMul_two_mul_right,
      Function.iterate_succ_apply']

private theorem seven_iter_parity (r a : ℕ) : ((clMul 7)^[r] a)%2 = a%2 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', seven_same_parity, ih]

private theorem sevenPowerDivides_double (r v : ℕ) :
    sevenPowerDivides r (2*v) ↔ sevenPowerDivides r v := by
  constructor
  · rintro ⟨a,ha⟩
    have hp := seven_iter_parity r a
    have he : a = 2*(a/2) := by omega
    rw [he, seven_iter_double] at ha
    exact ⟨a/2, by omega⟩
  · rintro ⟨a,rfl⟩
    exact ⟨2*a, (seven_iter_double r a).symm⟩

private theorem sevenPowerDivides_seven (r v : ℕ) :
    sevenPowerDivides (r+1) (clMul 7 v) ↔ sevenPowerDivides r v := by
  constructor
  · rintro ⟨a,ha⟩
    rw [Function.iterate_succ_apply'] at ha
    exact ⟨a,clMul_injective_of_odd (by decide : 7%2=1) ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [Function.iterate_succ_apply', ← ha]⟩

private theorem sevenPowerDivides_step (r v : ℕ) :
    sevenPowerDivides (r+1) (digitStep v) ↔ v%4 = 0 ∧ sevenPowerDivides r v := by
  by_cases h : v%4 = 0
  · have hv : v = 4*(v/4) := by omega
    simp only [digitStep, h, ↓reduceIte, true_and]
    rw [sevenPowerDivides_double]
    conv_rhs => rw [hv, show 4*(v/4) = 2*(2*(v/4)) by omega,
      sevenPowerDivides_double, sevenPowerDivides_double]
    exact sevenPowerDivides_seven r _
  · suffices hno : ¬ sevenPowerDivides (r+1) (digitStep v) by simp [h,hno]
    rintro ⟨a,ha⟩
    have hp := digit_remainder v
    rw [ha, Function.iterate_succ_apply', modP_clMul_seven] at hp
    generalize hh : v%4 = d at h hp
    have hl : d < 4 := hh ▸ Nat.mod_lt _ (by decide)
    interval_cases d <;> first | contradiction | revert hp; decide +kernel

/-- The last r blocks were all short exactly when the *current* boundary
polynomial is a multiple of P^r. Here the iterate denotes carry-less
multiplication by P repeated r times. -/
theorem past_short_run_iff (i r : ℕ) :
    fastCount (i+r) = fastCount i + r ↔ ∃ a, boundaryAt (i+r) = (clMul 7)^[r] a := by
  change _ ↔ sevenPowerDivides r (boundaryAt (i+r))
  induction r with
  | zero => simp [sevenPowerDivides]
  | succ r ih =>
    have hstep : boundaryAt (i+r+1) = digitStep (boundaryAt (i+r)) := by
      rw [boundary_orbit, boundary_orbit, Function.iterate_succ_apply']
    rw [Nat.add_succ, hstep, sevenPowerDivides_step, ← ih, fastCount]
    have hfast : boundaryAt (i+r)%4 = 0 ↔ wordAt (i+r)%4 = 2 := by
      simpa [Nat.dvd_iff_mod_eq_zero, boundaryAt] using boundary_fast_iff (wordAt (i+r))
    have hb := fastCount_lipschitz i r
    by_cases h : wordAt (i+r)%4 = 2 <;> simp [hfast,h] <;> omega

private theorem low_bits_eq (h a b : ℕ) :
    2^h ∣ (a ^^^ b) ↔ a % 2^h = b % 2^h := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.xor_mod_two_pow, xor_eq_zero_iff]

private theorem difference_split {a b : ℕ} (h : a%4 = b%4) :
    a ^^^ b = 4*(a/4 ^^^ b/4) := by
  have hs (v : ℕ) : v%4 ^^^ (4*(v/4)) = v := by
    rw [xor_eq_add_of_lt_four (Nat.mod_lt _ (by decide))]
    omega
  conv_lhs => rw [← hs a, ← hs b, h, xor_four, S0018Aux.xor_self, zero_xor, ← four_mul_xor]

private theorem digit_difference {a b : ℕ} (h : a%4 = b%4) :
    digitStep a ^^^ digitStep b =
      (if a%4 = 0 then 2 else 1) * clMul 7 (a/4 ^^^ b/4) := by
  simp only [digitStep, ← h, clMul_xor_right]
  split
  · exact (two_mul_xor _ _).symm
  · rw [xor_four, S0018Aux.xor_self, xor_zero, one_mul]

private theorem shift_divisibility (m s v : ℕ) :
    2^(s+m) ∣ 2^s*v ↔ 2^m ∣ v := by
  rw [pow_add, Nat.mul_dvd_mul_iff_left (by positivity)]

private theorem digit_agreement_step {a b : ℕ} (h : a%4 = b%4) (k : ℕ) :
    2^(k+2) ∣ (digitStep a ^^^ digitStep b) ↔
      2^((if a%4 = 0 then 1 else 2)+k+2) ∣ (a ^^^ b) := by
  rw [digit_difference h, difference_split h]
  by_cases hz : a%4 = 0
  · simp only [hz, ↓reduceIte]
    rw [show k+2 = 1+(k+1) by omega, show 1+k+2 = 2+(k+1) by omega]
    exact (shift_divisibility (k+1) 1 _).trans
      ((pow_two_dvd_seven (k+1) _).trans (shift_divisibility (k+1) 2 _).symm)
  · simp only [hz, ↓reduceIte, one_mul]
    rw [show 2+k+2 = 2+(k+2) by omega]
    exact (pow_two_dvd_seven (k+2) _).trans (shift_divisibility (k+2) 2 _).symm

/-- A zero digit consumes one original bit; every other digit consumes two. -/
def bitsUsed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => (if v%4 = 0 then 1 else 2) + bitsUsed n (digitStep v)

/-- The complete set of initial values with the same first n+1 digits is
one residue class. The modulus is exact even when the perturbed bit is
the highest or lowest bit of a two-bit digit. -/
theorem digit_prefix_iff (n a b : ℕ) :
    (∀ j ≤ n, (digitStep^[j] a)%4 = (digitStep^[j] b)%4) ↔
      a % 2^(bitsUsed n a+2) = b % 2^(bitsUsed n a+2) := by
  rw [← low_bits_eq]
  induction n generalizing a b with
  | zero => simpa [bitsUsed] using (low_bits_eq 2 a b).symm
  | succ n ih =>
    have splitPrefix : (∀ j ≤ n+1, (digitStep^[j] a)%4 = (digitStep^[j] b)%4) ↔
        a%4 = b%4 ∧ ∀ j ≤ n, (digitStep^[j] (digitStep a))%4 =
          (digitStep^[j] (digitStep b))%4 := by
      constructor
      · intro hall
        refine ⟨hall 0 (by omega), ?_⟩
        intro j hj
        simpa only [Function.iterate_succ_apply] using hall (j+1) (by omega)
      · rintro ⟨h₀,ht⟩ (_ | j) hj
        · exact h₀
        · simpa only [Function.iterate_succ_apply] using ht j (by omega)
    rw [splitPrefix, ih, bitsUsed]
    by_cases heq : a%4 = b%4
    · rw [and_iff_right heq]
      exact digit_agreement_step heq _
    · have hd : 4 ∣ 2^((if a%4 = 0 then 1 else 2) + bitsUsed n (digitStep a) + 2) :=
        Nat.pow_dvd_pow 2 (by omega : 2 ≤ (if a%4 = 0 then 1 else 2) + bitsUsed n (digitStep a) + 2)
      exact ⟨fun hh => (heq hh.1).elim, fun hh =>
        (heq ((low_bits_eq 2 a b).mp (hd.trans hh))).elim⟩

private theorem bitsUsed_orbit (n i : ℕ) :
    bitsUsed n (boundaryAt i) + fastCount (i+n) = 2*n + fastCount i := by
  induction n generalizing i with
  | zero => simp [bitsUsed]
  | succ n ih =>
    have hs : digitStep (boundaryAt i) = boundaryAt (i+1) :=
      ((congrArg boundaryWord (wordAt_succ i)).trans (boundary_step _)).symm
    have hfast : boundaryAt i % 4 = 0 ↔ wordAt i % 4 = 2 := by
      simpa [Nat.dvd_iff_mod_eq_zero, boundaryAt] using boundary_fast_iff (wordAt i)
    have h := ih (i+1)
    rw [show i+1+n = i+(n+1) by omega, fastCount] at h
    rw [bitsUsed, hs]
    by_cases hf : wordAt i % 4 = 2 <;> simp [hfast,hf] at h ⊢ <;> omega

/-- Exact propagation time of one flipped input bit, for the orbit of 71.
It agrees through block n precisely while that bit is beyond all the
input bits needed to read the low digit at n. -/
theorem bit_visibility (n p : ℕ) :
    (∀ j ≤ n, (digitStep^[j] 4)%4 = (digitStep^[j] (4 ^^^ 2^p))%4) ↔
      2*n+2 ≤ p+fastCount n := by
  rw [digit_prefix_iff, ← low_bits_eq, ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor]
  have hc := bitsUsed_orbit n 0
  change bitsUsed n 4 + fastCount (0+n) = 2*n+0 at hc
  rw [Nat.zero_add, Nat.add_zero] at hc
  constructor
  · intro h
    have hle := Nat.le_of_dvd (by positivity) h
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    omega
  · exact fun h => Nat.pow_dvd_pow 2 (by omega)

private theorem one_tail (v s a : ℕ) (hs : 1 ≤ s) :
    digitStep (v ^^^ (2^((if v%4 = 0 then 1 else 2)+s)*a)) =
      digitStep v ^^^ (2^s * clMul 7 a) := by
  by_cases hz : v%4 = 0
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hh : (2:ℕ)^(1+(t+1))*a = 4*(2^t*a) := by
      rw [show 1+(t+1) = 2+t by omega, pow_add]
      ring
    rw [ite_eq_left hz, hh, digitStep_split, ite_eq_left hz, clMul_pow_two, pow_succ']
    congr 1
    ring
  · rw [ite_eq_right hz, pow_add, show (2:ℕ)^2 = 4 by decide, mul_assoc, digitStep_split,
      ite_eq_right hz, clMul_pow_two]

/-- Up to the point where a perturbation reaches the read digit, its
evolution is exactly linear, with one factor of P per block. -/
theorem digit_tail_transport (n v s a : ℕ) (hs : 1 ≤ s) :
    digitStep^[n] (v ^^^ (2^(bitsUsed n v+s)*a)) =
      digitStep^[n] v ^^^ (2^s * (clMul 7)^[n] a) := by
  induction n generalizing v a with
  | zero => simp [bitsUsed]
  | succ n ih =>
    rw [Function.iterate_succ_apply, bitsUsed, Nat.add_assoc, one_tail _ _ _ (by omega),
      ih, Function.iterate_succ_apply, Function.iterate_succ_apply]

private theorem bit_residue_surjective (f : ℕ → ℕ)
    (hx : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hd : ∀ a, f (2*a) = 2*f a)
    (hp : ∀ a, f a%2 = a%2) (k y : ℕ) : ∃ a, f a % 2^k = y % 2^k := by
  let perm (a : Fin (2^k)) : Fin (2^k) := ⟨f a.val % 2^k, Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective perm := by
    intro a b h
    have he := congrArg Fin.val h
    change f a.val % 2^k = f b.val % 2^k at he
    rw [← low_bits_eq, ← hx, pow_two_dvd_map f hd hp, low_bits_eq,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at he
    exact Fin.ext he
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hinj ⟨y%2^k,Nat.mod_lt _ (by positivity)⟩
  exact ⟨a.val, congrArg Fin.val ha⟩

private theorem seven_iter_xor (n a b : ℕ) :
    (clMul 7)^[n] (a ^^^ b) = (clMul 7)^[n] a ^^^ (clMul 7)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, clMul_xor_right]

private theorem adjacent_parity (a : ℕ) : adjacent a%2 = a%2 := by
  rw [adjacent, mod_two_xor]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, show 2*a%2 = 0 by omega]

private theorem xor_scaled_low (k a b c : ℕ) (h : b%2^k = c%2^k) :
    (a ^^^ (2*b))%2^k = (a ^^^ (2*c))%2^k := by
  rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mul_mod, h, ← Nat.mul_mod]

private theorem bitsUsed_strict (v : ℕ) : StrictMono (fun n => bitsUsed n v) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n generalizing v with
  | zero => simp [bitsUsed]; split <;> decide
  | succ n ih =>
    simpa only [bitsUsed] using Nat.add_lt_add_left (ih (digitStep v))
      (if v%4 = 0 then 1 else 2)

private theorem digitStep_injective : Function.Injective digitStep := by
  intro a b h
  have hd : a%4 = b%4 := by
    have hb := digit_remainder b
    rw [← h, digit_remainder] at hb
    generalize ha : a%4 = r at hb ⊢
    generalize hc : b%4 = s at hb ⊢
    have hr : r < 4 := ha ▸ Nat.mod_lt _ (by decide)
    have hs : s < 4 := hc ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> interval_cases s <;> first | rfl | revert hb; decide +kernel
  have hq : clMul 7 (a/4) = clMul 7 (b/4) := by
    by_cases hz : a%4=0
    · simp only [digitStep, ← hd, hz, ↓reduceIte] at h
      omega
    · simp only [digitStep, ← hd, hz, ↓reduceIte] at h
      rw [S0018Aux.xor_comm _ (a%4), S0018Aux.xor_comm (clMul 7 (b/4))] at h
      exact xor_cancel_left h
  have := clMul_injective_of_odd (by decide : 7%2 = 1) hq
  omega

private theorem past_difference (r a b : ℕ) :
    sevenPowerDivides (r+1) (digitStep a ^^^ digitStep b) ↔
      a%4 = b%4 ∧ sevenPowerDivides r (a ^^^ b) := by
  by_cases heq : a%4 = b%4
  · rw [and_iff_right heq, digit_difference heq, difference_split heq]
    rw [show 4*(a/4 ^^^ b/4) = 2*(2*(a/4 ^^^ b/4)) by omega,
      sevenPowerDivides_double, sevenPowerDivides_double]
    split <;> simp only [one_mul, sevenPowerDivides_double, sevenPowerDivides_seven]
  · rw [iff_false_intro heq, false_and, iff_false]
    rintro ⟨w,hw⟩
    rw [Function.iterate_succ_apply'] at hw
    have hd : digitStep a = clMul 7 ((clMul 7)^[r] w) ^^^ digitStep b := by
      rw [← hw, S0018Aux.xor_assoc, S0018Aux.xor_self, xor_zero]
    have hh := congrArg modP hd
    rw [modP_clMul7_xor, digit_remainder, digit_remainder] at hh
    generalize ha : a%4 = d at heq hh
    generalize hb : b%4 = f at heq hh
    have h₁ : d < 4 := ha ▸ Nat.mod_lt _ (by decide)
    have h₂ : f < 4 := hb ▸ Nat.mod_lt _ (by decide)
    interval_cases d <;> interval_cases f <;> first | exact heq rfl | revert hh; decide +kernel

/-- The preceding n digits also occupy a single residue class, in the
polynomial base P. Endpoint divisibility recovers the entire history. -/
theorem past_digits_iff (n a b : ℕ) :
    (∀ j < n, (digitStep^[j] a)%4 = (digitStep^[j] b)%4) ↔
      ∃ c, digitStep^[n] a ^^^ digitStep^[n] b = (clMul 7)^[n] c := by
  change _ ↔ sevenPowerDivides n _
  induction n with
  | zero => simp [sevenPowerDivides]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', past_difference, ← ih]
    constructor
    · intro h
      exact ⟨h n (by omega),fun j hj => h j (by omega)⟩
    · rintro ⟨hl,h⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
      · exact h j h'
      · exact hl

private theorem seven_iter_shift (n s a : ℕ) :
    (clMul 7)^[n] (2^s*a) = 2^s * (clMul 7)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, clMul_pow_two]

/-- A single endpoint comparison tests the quarter-count condition. The
second input has one extra bit. No intermediate digits occur on the right. -/
theorem quarter_iff_endpoint (n : ℕ) :
    n+8 ≤ 4*fastCount n ↔ ∃ s : ℕ, 2 ≤ s ∧
      digitStep^[n] 4 ^^^ digitStep^[n] (4 ^^^ 2^(7*n/4)) = 2^s * (clMul 7)^[n] 1 := by
  let p := 7*n/4
  let b := 4 ^^^ 2^p
  have hc := bitsUsed_orbit n 0
  change bitsUsed n 4 + fastCount (0+n) = 2*n+0 at hc
  rw [Nat.zero_add, Nat.add_zero] at hc
  constructor
  · intro h
    let s := p - bitsUsed n 4
    have hs : 2 ≤ s := by dsimp [s,p]; omega
    have he : bitsUsed n 4 + s = p := by dsimp [s,p] at *; omega
    have ht := digit_tail_transport n 4 s 1 (by omega)
    rw [he, Nat.mul_one] at ht
    exact ⟨s,hs,by rw [ht, ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor]⟩
  · rintro ⟨s,hs,hdelta⟩
    change digitStep^[n] 4 ^^^ digitStep^[n] b = _ at hdelta
    have hp := (past_digits_iff n 4 b).mpr
      ⟨2^s*1, hdelta.trans (seven_iter_shift n s 1).symm⟩
    have hlast : (digitStep^[n] 4)%4 = (digitStep^[n] b)%4 := by
      apply (low_bits_eq 2 _ _).mp
      rw [hdelta]
      exact (Nat.pow_dvd_pow 2 hs).trans (dvd_mul_right ..)
    have hagree : ∀ j ≤ n, (digitStep^[j] 4)%4 = (digitStep^[j] b)%4 := by
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact hp j h
      · exact hlast
    have := (bit_visibility n p).mp hagree
    dsimp [p] at this
    omega

private theorem xor_band {v a d : ℕ} (hlo : 2^d ≤ v) (hhi : v < 2^(d+1)) (ha : a < 2^d) :
    2^d ≤ v ^^^ a ∧ v ^^^ a < 2^(d+1) := by
  have hq := xor_shift_right v a d
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha, xor_zero] at hq
  have hp : 0 < (2:ℕ)^d := by positivity
  have hv : v/2^d < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ'] using hhi)
  have hl : 1 ≤ v/2^d := Nat.div_pos hlo hp
  have hh : 1*2^d ≤ v ^^^ a := (Nat.le_div_iff_mul_le hp).mp (by rwa [hq])
  refine ⟨by simpa using hh, ?_⟩
  rw [pow_succ', ← Nat.div_lt_iff_lt_mul hp, hq]
  exact hv

private theorem digit_height_step {v : ℕ} (hv : 0 < v) :
    0 < digitStep v ∧ Nat.log 2 (digitStep v) =
      Nat.log 2 v + (if v%4=0 then 1 else 0) := by
  let d := Nat.log 2 v
  let q := v/4
  have hlo : 2^d ≤ v := Nat.pow_log_le_self 2 hv.ne'
  have hhi : v < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hq : 2*q < 2^d := by dsimp [q]; rw [pow_succ'] at hhi; omega
  have hadj : adjacent q < 2^d := Nat.xor_lt_two_pow (by omega) hq
  obtain ⟨hl,hh⟩ := xor_band hlo hhi hadj
  have hlin : clMul 7 q ^^^ (v%4) = v ^^^ adjacent q := by
    have hr : v = v%4 ^^^ (4*q) := by
      rw [xor_eq_add_of_lt_four (Nat.mod_lt _ (by decide))]
      dsimp [q]; omega
    conv_rhs => lhs; rw [hr]
    rw [S0018Aux.xor_comm (v%4 ^^^ 4*q) (adjacent q),
      S0018Aux.xor_comm (v%4) (4*q), ← S0018Aux.xor_assoc, clMul_seven]
    rfl
  have hp : 0 < v ^^^ adjacent q := (by positivity : 0 < (2:ℕ)^d).trans_le hl
  have hlog : Nat.log 2 (v ^^^ adjacent q) = d := Nat.log_eq_of_pow_le_of_lt_pow hl hh
  by_cases hz : v%4=0
  · rw [hz, xor_zero] at hlin
    simp only [digitStep,hz,↓reduceIte]
    change 0 < 2*clMul 7 q ∧ Nat.log 2 (2*clMul 7 q) = d+1
    rw [hlin, mul_comm, Nat.log_mul_base (by decide) hp.ne', hlog]
    omega
  · simp only [digitStep, hz, ↓reduceIte, Nat.add_zero]
    change 0 < clMul 7 q ^^^ (v%4) ∧ Nat.log 2 (clMul 7 q ^^^ (v%4)) = d
    rw [hlin]
    exact ⟨hp,hlog⟩

private theorem height_and_cost (n v : ℕ) (hv : 0 < v) :
    0 < digitStep^[n] v ∧ Nat.log 2 (digitStep^[n] v) + bitsUsed n v = Nat.log 2 v + 2*n := by
  induction n generalizing v with
  | zero => simpa only [Function.iterate_zero_apply,bitsUsed,Nat.mul_zero,Nat.add_zero,and_true] using hv
  | succ n ih =>
    obtain ⟨hp,hh⟩ := digit_height_step hv
    obtain ⟨ht,hi⟩ := ih _ hp
    rw [Function.iterate_succ_apply,bitsUsed]
    refine ⟨ht,?_⟩
    by_cases hz : v%4=0 <;> simp [hz] at hh ⊢ <;> omega

private theorem bit_budget_iff (n v p : ℕ) :
    (∀ j ≤ n, (digitStep^[j] v)%4 = (digitStep^[j] (v ^^^ 2^p))%4) ↔ bitsUsed n v+2 ≤ p := by
  rw [digit_prefix_iff, ← low_bits_eq, ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor]
  exact ⟨fun h => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (by positivity) h), Nat.pow_dvd_pow 2⟩

/-- Visibility of one high bit on the orbit of 4 is detected by the degree
of the perturbed orbit alone. -/
theorem budget_iff_sparse_degree (n p : ℕ) (hp : 3 ≤ p) :
    2*n+2 ≤ p+fastCount n ↔ 2^(2*n+2) ≤ digitStep^[n] (4 ^^^ 2^p) := by
  let b := 4 ^^^ 2^p
  have hclear : b ^^^ 2^p = 4 := by
    dsimp only [b]; rw [S0018Aux.xor_assoc, S0018Aux.xor_self, xor_zero]
  have hsmall : 4 < 2^p := (by decide : 4 < 2^3).trans_le
    (Nat.pow_le_pow_right (by decide) hp)
  have hb := xor_band (v := 2^p) le_rfl
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self p)) hsmall
  rw [S0018Aux.xor_comm (2^p) 4] at hb
  have hbpos : 0 < b := (by positivity : 0 < (2:ℕ)^p).trans_le hb.1
  have hh := height_and_cost n b hbpos
  rw [show Nat.log 2 b = p from Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2] at hh
  have hbgt := bit_budget_iff n b p
  rw [hclear] at hbgt
  have hsym : (∀ j ≤ n, (digitStep^[j] b)%4 = (digitStep^[j] 4)%4) ↔
      (∀ j ≤ n, (digitStep^[j] 4)%4 = (digitStep^[j] b)%4) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  rw [hsym] at hbgt
  have hv := (bit_visibility n p).symm.trans hbgt
  change _ ↔ 2^(2*n+2) ≤ digitStep^[n] b
  rw [← Nat.le_log_iff_pow_le (by decide) hh.1.ne']
  omega

/-- The quarter count for 71 can be tested without evaluating its orbit:
start instead at x² + x^floor(7n/4), take n digit steps, and test a single
degree threshold. No block counts appear on the right. -/
theorem quarter_iff_sparse_degree {n : ℕ} (hn : 4 ≤ n) :
    n+8 ≤ 4*fastCount n ↔
      2^(2*n+2) ≤ digitStep^[n] (4 ^^^ 2^(7*n/4)) := by
  rw [← budget_iff_sparse_degree n _ (by omega)]
  omega

/-- At dyadic and triple-dyadic checkpoints a size bound on the auxiliary
two-bit seeds suffices for the eventual density statement on CL7 from 71. -/
theorem density_of_sparse_degree
    (h : ∃ E : ℕ, ∀ e ≥ E, let q := (2:ℕ)^e
      2^(2*q+2) ≤ digitStep^[q] (4 ^^^ 2^(7*q/4)) ∧
      2^(2*(3*q)+2) ≤ digitStep^[3*q] (4 ^^^ 2^(7*(3*q)/4))) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  refine density_of_quarter_checkpoints ⟨max E 2, fun e he => ?_⟩
  have heE : E ≤ e := (le_max_left ..).trans he
  have he2 : 2 ≤ e := (le_max_right ..).trans he
  have hq : 4 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0 < 2) he2
  constructor
  · apply (quarter_iff_sparse_degree (n := 2*2^e) (by omega)).mpr
    simpa only [pow_succ' 2 e] using (hE (e+1) (by omega)).1
  · exact (quarter_iff_sparse_degree (n := 3*2^e) (by omega)).mpr (hE e heE).2

private theorem seven_iter_pow_two (e v : ℕ) :
    (clMul 7)^[2^e] v = v ^^^ 2^(2^e)*v ^^^ 2^(2*2^e)*v := by
  let q := (2:ℕ)^e
  have hf := linear_factored q 0 v
  simp only [Nat.add_zero,pow_zero,one_mul] at hf
  rw [← hf, linear_pow, jump, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change 2^(2*q)*v ^^^ (2^(2*q)*v / 2^q) ^^^ (2^(2*q)*v / 2^(q+q)) = _
  rw [← two_mul q, Nat.mul_div_cancel_left _ (by positivity)]
  have hd : 2^(2*q)*v / 2^q = 2^q*v := by
    rw [two_mul, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hd, S0018Aux.xor_comm (2^(2*q)*v) (2^q*v), S0018Aux.xor_right_comm,
    S0018Aux.xor_comm (2^q*v) v]

private theorem pow_mul_xor (s a b : ℕ) : 2^s*(a ^^^ b) = 2^s*a ^^^ 2^s*b := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', mul_assoc, ih, two_mul_xor, ← mul_assoc, ← mul_assoc]

private theorem seven_iter_three_pow_two (e : ℕ) :
    let q := (2:ℕ)^e
    (clMul 7)^[3*q] 1 = 1 ^^^ 2^q ^^^ 2^(3*q) ^^^ 2^(5*q) ^^^ 2^(6*q) := by
  let q := (2:ℕ)^e
  change (clMul 7)^[3*q] 1 = _
  have hd : 2^(e+1) = 2*q := pow_succ' ..
  conv_lhs =>
    rw [show 3*q = 2^(e+1) + 2^e by rw [hd]; dsimp [q]; omega,
      Function.iterate_add_apply, seven_iter_pow_two e 1, seven_iter_pow_two (e+1), hd]
  simp only [Nat.mul_one, pow_mul_xor, ← pow_add]
  change (1 ^^^ 2^q ^^^ 2^(2*q)) ^^^ (2^(2*q) ^^^ 2^(2*q+q) ^^^ 2^(2*q+2*q)) ^^^
    (2^(2*(2*q)) ^^^ 2^(2*(2*q)+q) ^^^ 2^(2*(2*q)+2*q)) = _
  rw [show 2*q+q = 3*q by omega, show 2*q+2*q = 4*q by omega,
    show 2*(2*q) = 4*q by omega, show 4*q+q = 5*q by omega,
    show 4*q+2*q = 6*q by omega]
  have cancel (a b c d u f g : ℕ) :
      (a ^^^ b ^^^ c) ^^^ (c ^^^ d ^^^ u) ^^^ (u ^^^ f ^^^ g) = a ^^^ b ^^^ d ^^^ f ^^^ g := by
    simp only [S0018Aux.xor_assoc, ← S0018Aux.xor_assoc c c, S0018Aux.xor_self, zero_xor,
      ← S0018Aux.xor_assoc u u]
  exact cancel ..

/-- At each of two checkpoints the endpoint difference must be the indicated
three- or five-bit mask with at least two trailing zeroes. Checking these
shapes at all sufficiently large scales implies S0102. -/
theorem density_of_sparse_pairs
    (h : ∃ E : ℕ, ∀ e ≥ E, let q := (2:ℕ)^e
      (∃ s ≥ 2, digitStep^[q] 4 ^^^ digitStep^[q] (4 ^^^ 2^(7*q/4)) =
        2^s * (1 ^^^ 2^q ^^^ 2^(2*q))) ∧
      (∃ s ≥ 2, digitStep^[3*q] 4 ^^^ digitStep^[3*q] (4 ^^^ 2^(7*(3*q)/4)) =
        2^s * (1 ^^^ 2^q ^^^ 2^(3*q) ^^^ 2^(5*q) ^^^ 2^(6*q)))) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  refine density_of_quarter_checkpoints ⟨E, fun e he => ?_⟩
  constructor
  · have hh := (hE (e+1) (by omega)).1
    rw [← pow_succ', quarter_iff_endpoint, seven_iter_pow_two]
    simpa only [Nat.mul_one] using hh
  · rw [quarter_iff_endpoint, seven_iter_three_pow_two]
    exact (hE e he).2

private theorem no_parent_orbit {v : ℕ} (hv : modP v = (false,false)) (ho : v%2 = 1) :
    Function.Injective (fun i : ℕ => digitStep^[i] v) := by
  have root (b : ℕ) : digitStep b ≠ v := by
    intro hb
    have hh := digit_remainder b
    rw [hb, hv] at hh
    have hz : b%4 = 0 := by
      generalize he : b%4 = d at hh ⊢
      have hlt : d < 4 := he ▸ Nat.mod_lt _ (by decide)
      interval_cases d <;> first | rfl | revert hh; decide +kernel
    rw [digitStep, ite_eq_left hz] at hb
    omega
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (by omega)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  change digitStep^[i] v = digitStep^[i+d] v at hij
  rw [Function.iterate_add_apply] at hij
  have he := (digitStep_injective.iterate i) hij
  cases d with
  | zero => rfl
  | succ d =>
    rw [Function.iterate_succ_apply'] at he
    exact (root _ he.symm).elim

private theorem adjacent_shift (s a : ℕ) : adjacent (2^s*a) = 2^s*adjacent a := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', mul_assoc, adjacent_double, ih, mul_assoc]

/-- Any finite block-digit history of 71 is also the initial history of
an injective packed orbit followed immediately by any requested number of
long blocks. The proof perturbs a high bit tail at the parent of the seed. -/
theorem divergent_shadow (N L : ℕ) : ∃ u : ℕ,
    (∃ s a : ℕ, N ≤ s ∧ 0 < a ∧ u = 2 ^^^ (2*(2^s * clMul 7 (clMul 7 a)))) ∧
    Function.Injective (fun t : ℕ => digitStep^[t] (boundaryWord u)) ∧
    (∀ j ≤ N, (digitStep^[j] (boundaryWord u))%4 = (digitStep^[j] 4)%4) ∧
    (∀ j ≤ L, (digitStep^[N+1+j] (boundaryWord u))%4 ≠ 0) := by
  let n := N+2
  let K := bitsUsed n 7 + 1
  let v := digitStep^[n] 7
  let c := if v%2 = 0 then 2 else 1
  have hc : c = 1 ∨ c = 2 := by dsimp [c]; split <;> simp
  have hpar : v%2 = c%2 := by dsimp [c]; split <;> omega
  have hdiff : v ^^^ c = 2*((v ^^^ c)/2) := by
    have := (low_bits_eq 1 v c).mpr hpar
    omega
  let k := bitsUsed L c+2
  let g := fun a => (clMul 7)^[n+1] (adjacent a)
  let y := (v ^^^ c)/2
  obtain ⟨a,hres⟩ := bit_residue_surjective g
    (fun a b => by simp only [g, adjacent_xor, seven_iter_xor])
    (fun a => by simp only [g, adjacent_double, seven_iter_double])
    (fun a => by simp only [g, seven_iter_parity, adjacent_parity]) (k+1) (2^k + y%2^k)
  have hy := Nat.mod_lt y (by positivity : 0 < 2^k)
  have hcap : 2^k + y%2^k < 2^(k+1) := by rw [pow_succ 2 k]; omega
  rw [Nat.mod_eq_of_lt hcap] at hres
  have ha : g a % 2^k = y%2^k := by
    have hh := congrArg (fun z => z%2^k) hres
    simpa only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ k)),
      Nat.add_mod_left, Nat.mod_mod] using hh
  have ha_pos : 0 < a := by
    by_contra! hn
    have gh : g a = 0 := by
      have h₀ : a = 0 := by omega
      simpa only [g,h₀,show adjacent 0 = 0 by decide] using
        Function.iterate_fixed (clMul_zero_right 7) (n+1)
    rw [gh, Nat.zero_mod] at hres
    have : 0 < (2:ℕ)^k := by positivity
    omega
  let parent := 3 ^^^ (2^K * clMul 7 a)
  let u := wordStep parent
  let z := boundaryWord parent
  have hz : z = 7 ^^^ (2^K * clMul 7 (adjacent a)) := by
    dsimp only [z,parent]
    rw [boundary_xor, adjacent_shift, adjacent_mul_seven]
    rfl
  have hroot : modP z = (false,false) := by
    have hmul : z = clMul 7 (1 ^^^ (2^K * adjacent a)) := by
      rw [hz, clMul_xor_right, clMul_pow_two, show clMul 7 1 = 7 by decide +kernel]
    rw [hmul, modP_clMul_seven]
  have hodd : z%2 = 1 := by
    rw [hz, mod_two_xor]
    have h2 : 2^K * clMul 7 (adjacent a) % 2 = 0 := by
      dsimp only [K]; rw [pow_succ', mul_assoc]; omega
    rw [h2]
    decide
  have hzu : boundaryWord u = digitStep z := boundary_step parent
  have hinj := no_parent_orbit hroot hodd
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · let s := K-3
    have hbits : n ≤ bitsUsed n 7 := (bitsUsed_strict 7).id_le n
    have hbound : N ≤ s := by dsimp [s,K,n] at *; omega
    have hK : K = (s+1)+2 := by dsimp [s,K,n] at *; omega
    have htail : 2^K * clMul 7 a = 4*(2^(s+1)*clMul 7 a) := by rw [hK,pow_add]; ring
    have hparent : parent = 3+4*(2^(s+1)*clMul 7 a) := by
      dsimp only [parent]
      rw [htail, xor_eq_add_of_lt_four (by decide)]
    refine ⟨s,a,hbound,ha_pos,?_⟩
    dsimp only [u]
    rw [hparent, wordStep_split _ _ (by decide), ite_eq_right (by decide : 3 ≠ 2),
      show wordStep 3 = 2 by decide, clMul_pow_two, pow_succ', mul_assoc]
  · intro i j heq
    change digitStep^[i] (boundaryWord u) = digitStep^[j] (boundaryWord u) at heq
    rw [hzu, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at heq
    exact Nat.succ.inj (hinj heq)
  · have hs := bitsUsed_strict 7 (Nat.lt_succ_self (N+1))
    have hK : bitsUsed (N+1) 7+2 ≤ K := by
      change bitsUsed (N+1) 7 < bitsUsed (N+2) 7 at hs
      dsimp [K,n]; omega
    have hmod : 7 % 2^(bitsUsed (N+1) 7+2) = z % 2^(bitsUsed (N+1) 7+2) := by
      rw [← low_bits_eq, hz, ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor]
      exact (Nat.pow_dvd_pow 2 hK).trans (dvd_mul_right ..)
    intro j hj
    have := (digit_prefix_iff (N+1) 7 z).mpr hmod (j+1) (by omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show digitStep 7 = 4 by decide +kernel, ← hzu] at this
    exact this.symm
  · have hend : digitStep^[n] z = v ^^^ (2*g a) := by
      rw [hz, digit_tail_transport n 7 1 _ (by decide)]
      rfl
    have hmod : (digitStep^[n] z)%2^k = c%2^k := by
      rw [hend, xor_scaled_low k v (g a) ((v ^^^ c)/2) ha, ← hdiff,
        ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor]
    have hfix : digitStep c = c := by rcases hc with h | h <;> rw [h] <;> decide +kernel
    have hnz : c%4 ≠ 0 := by omega
    intro j hj
    have hh := (digit_prefix_iff L c (digitStep^[n] z)).mpr hmod.symm j hj
    have hfixiter : digitStep^[j] c = c := Function.iterate_fixed hfix j
    rw [hfixiter] at hh
    rw [hzu, ← Function.iterate_succ_apply, show (N+1+j).succ = j+n by dsimp [n]; omega,
      Function.iterate_add_apply, ← hh]
    exact hnz

private def elapsed (x : State × ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => elapsed x i + step3Steps (step3^[i] x)

private theorem lift_elapsed (x : State × ℕ) (i : ℕ) :
    CL7^[elapsed x i] (lift x) = lift (step3^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [elapsed, Nat.add_comm, Function.iterate_add_apply, ih, lift_step3,
      Function.iterate_succ_apply']

private theorem odds_elapsed (x : State × ℕ) (i : ℕ) :
    oddCount CL7 (lift x) (elapsed x i) + stateOffset x.1 =
      4*i + stateOffset (step3^[i] x).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [elapsed, count_add, lift_elapsed, Function.iterate_succ_apply']
    have h := block_count (step3^[i] x)
    omega

private theorem elapsed_bounds (x : State × ℕ) (i : ℕ) :
    4*i ≤ elapsed x i ∧ elapsed x i ≤ 8*i := by
  induction i with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    have := step_length (step3^[i] x)
    rw [elapsed]; omega

private theorem elapsed_long_tail (x : State × ℕ) (n l : ℕ)
    (h : ∀ j < l, step3Steps (step3^[n+j] x) = 8) :
    elapsed x (n+l) = elapsed x n + 8*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ, elapsed, ih (fun j hj => h j (by omega)), h l (by omega)]
    omega

private theorem lift_boundary (x : State × ℕ) (i : ℕ) :
    boundaryWord (pack (proj (step3^[i] x))) = digitStep^[i] (boundaryWord (pack (proj x))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', proj_step3, pack_step, boundary_step, ih,
      Function.iterate_succ_apply']

private theorem lift_unbounded (x : State × ℕ)
    (h : Function.Injective (fun i : ℕ => digitStep^[i] (boundaryWord (pack (proj x))))) :
    ∀ B : ℕ, ∃ t, B < CL7^[t] (lift x) := by
  intro B
  by_contra! hb
  have hm : ∀ i ∈ Finset.range (B+2), lift (step3^[i] x) ∈ Finset.range (B+1) := by
    intro i _
    rw [Finset.mem_range, ← lift_elapsed]
    exact Nat.lt_succ_of_le (hb _)
  obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (Finset.range (B+1)).card < (Finset.range (B+2)).card) hm
  apply hne
  apply h
  change digitStep^[i] _ = digitStep^[j] _
  rw [← lift_boundary, ← lift_boundary, lift_injective he]

private theorem expand4_shift (s a : ℕ) : expand4 (2^s*a) = 2^(4*s)*expand4 a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, expand4_two_mul, ih, show 4*(s+1) = 4+4*s by omega, pow_add]
    ring

private theorem clMul_shift (c s a : ℕ) : clMul c (2^s*a) = 2^s*clMul c a := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', mul_assoc, clMul_two_mul_right, ih, mul_assoc]

private theorem raw_parity_prefix (n a b : ℕ) (h : a%2^n = b%2^n) :
    ∀ j < n, (CL7^[j] a)%2 = (CL7^[j] b)%2 := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    have hpar : a%2 = b%2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) h
    have hd (v : ℕ) : (v/2)%2^n = (v%2^(n+1))/2 := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hm (c : ℕ) : (c*a)%2^(n+1) = (c*b)%2^(n+1) := by
      rw [Nat.mul_mod, h, ← Nat.mul_mod]
    have hs : (CL7 a)%2^n = (CL7 b)%2^n := by
      unfold CL7
      rw [hpar]
      split <;> simp only [hd, Nat.xor_mod_two_pow, h, hm]
    intro j hj
    cases j with
    | zero => exact hpar
    | succ j => simpa only [Function.iterate_succ_apply] using ih _ _ hs j (by omega)

private theorem lift_low_byte (s : State) (a : ℕ) :
    (lift (s,a)) % 2^8 = (lift (s,a%4)) % 2^8 := by
  have ha : a = a%4 ^^^ (4*(a/4)) := by
    rw [xor_eq_add_of_lt_four (Nat.mod_lt _ (by decide))]; omega
  have hm (c m : ℕ) : (c ^^^ clMul m (expand4 a)) % 2^8 =
      (c ^^^ clMul m (expand4 (a%4))) % 2^8 := by
    have hscale : clMul m (256*expand4 (a/4)) = 256*clMul m (expand4 (a/4)) :=
      clMul_shift m 8 (expand4 (a/4))
    conv_lhs => rw [ha, expand4_xor, expand4_four_mul, clMul_xor_right,
      hscale, ← S0018Aux.xor_assoc, Nat.xor_mod_two_pow]
    rw [show (2:ℕ)^8 = 256 by decide, Nat.mul_mod_right, xor_zero]
  cases s <;> apply hm

private theorem lift_local_count (s : State) (a r : ℕ) (hr : r ≤ 8) :
    oddCount CL7 (lift (s,a)) r = oddCount CL7 (lift (s,a%4)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [oddCount, oddCount, ih (by omega),
      raw_parity_prefix 8 _ _ (lift_low_byte s a) r (by omega)]

/-- Correction for the least favorable prefix of one block. Each row is
indexed by the low two bits of its starting state parameter. -/
def phaseFee : State → Fin 4 → ℕ
  | .s0, a => if a.val%2 = 0 then 6 else 4
  | .s1, a => match a.val with | 0 => 2 | 1 => 8 | 2 => 3 | _ => 0
  | .s2, a => match a.val with | 0 => 0 | 1 => 8 | 2 => 8 | _ => 5

private theorem phase_certificate (s : State) (a : Fin 4) :
    (∀ r : Fin 8, r.val < step3Steps (s,a.val) →
      11*r.val+20 ≤ 4*phaseFee s a + 20*stateOffset s + 20*oddCount CL7 (lift (s,a.val)) r.val + 7) ∧
    (∃ r : Fin 8, r.val < step3Steps (s,a.val) ∧
      4*phaseFee s a + 20*stateOffset s + 20*oddCount CL7 (lift (s,a.val)) r.val + 7 < 11*r.val+24) := by
  cases s <;> revert a <;> decide +kernel

def blockFee (i : ℕ) : ℕ :=
  phaseFee (blockState i).1 ⟨(blockState i).2 % 4, Nat.mod_lt _ (by decide)⟩

private theorem blockFee_le (i : ℕ) : blockFee i ≤ 8 := by
  have hf (s : State) (a : Fin 4) : phaseFee s a ≤ 8 := by
    cases s <;> revert a <;> decide
  apply hf

private theorem entire_block_iff (i : ℕ) :
    (∀ r < step3Steps (blockState i),
      11*(blockTime i+r) ≤ 20*oddCount CL7 71 (blockTime i+r)) ↔
    2*i + blockFee i ≤ 11*fastCount i + 5 := by
  let s := (blockState i).1
  let a := (blockState i).2
  let d : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  have hs : blockState i = (s,a) := rfl
  have hl : step3Steps (blockState i) = step3Steps (s,d.val) := by
    rw [hs]; dsimp only [d]; cases s <;> simp [step3Steps, Nat.mod_mod_of_dvd]
  have hlen := step_length (blockState i)
  obtain ⟨hc,⟨r,hr,hw⟩⟩ := phase_certificate s d
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have hp (j : ℕ) (hj : j ≤ 8) : oddCount CL7 71 (blockTime i+j) =
      2+4*i+stateOffset s+oddCount CL7 (lift (s,d.val)) j := by
    rw [count_add, odd_identity, reaches_block, hs, lift_local_count s a j hj]
  change _ ↔ 2*i+phaseFee s d ≤ 11*fastCount i+5
  constructor
  · intro hh
    specialize hh r.val (hl ▸ hr)
    rw [hp r.val (by omega)] at hh
    omega
  · intro hh j hj
    have hj8 : j < 8 := by omega
    have hb := hc ⟨j,hj8⟩ (hl ▸ hj)
    dsimp only at hb
    rw [hp j hj8.le]
    omega

/-- An exact eventual criterion for S0102: the fee is in [0,8] and
depends only on the current state and its two lowest parameter bits. -/
theorem density_iff_phase_budget :
    Collatz.S.S0102 ↔ ∃ I : ℕ, ∀ i ≥ I, 2*i + blockFee i ≤ 11*fastCount i + 5 := by
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,fun i hi => (entire_block_iff i).mp (fun r _ => hK _ ?_)⟩
    have ht := time_identity i
    have hc : shortCount i ≤ i := by
      rw [← fastCount_eq_shortCount]
      simpa [fastCount] using fastCount_lipschitz 0 i
    omega
  · rintro ⟨I,hI⟩
    refine ⟨blockTime I,fun k hk => ?_⟩
    obtain ⟨i,hi,hj⟩ := locate_block ((blockTime_mono (Nat.zero_le I)).trans hk)
    have hii : I ≤ i := by
      by_contra! hlt
      exact (not_lt.mpr ((blockTime_mono (Nat.succ_le_of_lt hlt)).trans hk)) hj
    rw [blockTime] at hj
    have hh := (entire_block_iff i).mpr (hI i hii) (k-blockTime i) (by omega)
    rwa [show blockTime i + (k-blockTime i) = k by omega] at hh

/-- The full conjecture is equivalent to an eventual size test. The exponent
of the high bit differs by at most one across the twelve possible phases. -/
theorem density_iff_phase_degree :
    Collatz.S.S0102 ↔ ∃ I : ℕ, ∀ i ≥ I,
      2^(2*i+2) ≤ digitStep^[i] (4 ^^^ 2^((20*i+27-blockFee i)/11)) := by
  have heq (i : ℕ) (hi : 2 ≤ i) :
      (2*i+blockFee i ≤ 11*fastCount i+5) ↔
      2^(2*i+2) ≤ digitStep^[i] (4 ^^^ 2^((20*i+27-blockFee i)/11)) := by
    have hh := blockFee_le i
    rw [← budget_iff_sparse_degree i _ (by omega)]
    omega
  rw [density_iff_phase_budget]
  constructor <;> rintro ⟨I,hI⟩ <;> refine ⟨max I 2, fun i hi => ?_⟩
  · exact (heq i ((le_max_right ..).trans hi)).mp (hI _ ((le_max_left ..).trans hi))
  · exact (heq i ((le_max_right ..).trans hi)).mpr (hI _ ((le_max_left ..).trans hi))

/-- Counting short blocks with the worst phase correction costs three
units of slack, in place of the coarse interior estimate of 21. -/
theorem density_of_fastCount_margin_three
    (h : ∃ I : ℕ, ∀ i ≥ I, 2*i+3 ≤ 11*fastCount i) : Collatz.S.S0102 := by
  obtain ⟨I,hI⟩ := h
  refine density_iff_phase_budget.mpr ⟨I,fun i hi => ?_⟩
  have := blockFee_le i
  have := hI i hi
  omega

/-- The whole interval from 8N+11 through any prescribed horizon can have
odd count within a fixed additive distance of half its length, along one
unbounded natural orbit whose initial N parity bits match those of 71. -/
theorem unbounded_near_half_interval (N H : ℕ) : ∃ seed : ℕ,
    seed ≠ 71 ∧ seed % 2^N = 71 % 2^N ∧
    (∀ j < N, (CL7^[j] seed)%2 = (CL7^[j] 71)%2) ∧
    (∀ B : ℕ, ∃ t, B < CL7^[t] seed) ∧
    ∀ k, 8*N+11 ≤ k → k ≤ H →
      k ≤ 2*oddCount CL7 seed k + 6 ∧ 2*oddCount CL7 seed k ≤ k+4*N+14 := by
  let l := H+1
  obtain ⟨u,⟨s,a,hs,ha,hu⟩,hinj,_,hlong⟩ := divergent_shadow N l
  let b := 2^s * clMul 7 a
  let x : State × ℕ := (.s0, 1 ^^^ clMul 7 b)
  have hx : pack (proj x) = u := by
    rw [hu]
    change (if false then 1 else 0) ^^^ (2*(1 ^^^ clMul 7 b)) = _
    rw [clMul_pow_two (a := clMul 7 a), two_mul_xor]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_xor, Nat.mul_one]
  let seed := 71 ^^^ clMul 18200 (expand4 b)
  have hstart : CL7^[3] seed = lift x := by
    have h := CL7_iter_affine 3 (71,18200) (expand4 b) (by decide +kernel)
    change CL7^[3] seed = _ at h
    rw [h]
    change (symStep^[3] (71,18200)).1 ^^^ clMul (symStep^[3] (71,18200)).2 (expand4 b) =
      10 ^^^ clMul 175 (expand4 (1 ^^^ clMul 7 b))
    rw [expand4_xor, clMul_xor_right, clMul_expand4_1, clMul_expand4_clMul7,
      ← S0018Aux.xor_assoc, show (symStep^[3] (71,18200)) = (165,42335) by decide +kernel]
    rfl
  have ht : ∀ j < l, step3Steps (step3^[N+1+j] x) = 8 := by
    intro j hj
    rcases step_length (step3^[N+1+j] x) with hh | hh
    · have hf := (fast_test_proj _).mpr hh
      have hd := (boundary_fast_iff _).mpr hf
      rw [Nat.dvd_iff_mod_eq_zero, lift_boundary, hx] at hd
      exact (hlong j hj.le hd).elim
    · exact hh
  have hseed : seed % 2^N = 71 % 2^N := by
    change (71 ^^^ clMul 18200 (expand4 (2^s*clMul 7 a))) % 2^N = _
    rw [expand4_shift, clMul_shift, Nat.xor_mod_two_pow]
    have hd : 2^N ∣ 2^(4*s)*clMul 18200 (expand4 (clMul 7 a)) :=
      (Nat.pow_dvd_pow 2 (by omega : N ≤ 4*s)).trans (dvd_mul_right ..)
    rw [Nat.mod_eq_zero_of_dvd hd, xor_zero]
  refine ⟨seed,?_,hseed,raw_parity_prefix N seed 71 hseed,?_,?_⟩
  · intro he
    rw [he, show CL7^[3] 71 = lift (.s0,1) by decide +kernel] at hstart
    have hval := congrArg Prod.snd (lift_injective hstart)
    change 1 = 1 ^^^ clMul 7 b at hval
    have hzero : clMul 7 b = 0 := xor_cancel_left
      (hval.symm.trans (S0018Aux.xor_zero 1).symm)
    have hb := clMul_injective_of_odd (by decide : 7%2=1)
      (hzero.trans (clMul_zero_right 7).symm)
    have hprod : 2^s*clMul 7 a = 0 := hb
    have hpa : clMul 7 a = 0 := (Nat.mul_eq_zero.mp hprod).resolve_left (by positivity)
    have := clMul_injective_of_odd (by decide : 7%2=1) (hpa.trans (clMul_zero_right 7).symm)
    omega
  · intro B
    obtain ⟨t,hh⟩ := lift_unbounded x (hx ▸ hinj) B
    exact ⟨t+3, by rwa [Function.iterate_add_apply, hstart]⟩
  · intro k hk hH
    let t := 3+elapsed x (N+1)
    let j := (k-t)/8
    let r := (k-t)%8
    have hb := elapsed_bounds x (N+1)
    have hj : j ≤ l := by dsimp [j,l]; omega
    have htime := elapsed_long_tail x (N+1) j (fun a ha => ht a (by omega))
    have hk' : 3+elapsed x (N+1+j)+r = k := by dsimp [r,j,t] at *; omega
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    have hthree : oddCount CL7 seed 3 = 2 :=
      (affine_count 3 (71,18200) (expand4 b) (by decide +kernel)).trans (by decide +kernel)
    have ho := odds_elapsed x (N+1+j)
    have hz : stateOffset x.1 = 0 := rfl
    have hoff : stateOffset (step3^[N+1+j] x).1 ≤ 1 := by
      cases (step3^[N+1+j] x).1 <;> decide
    have htail (v s : ℕ) : oddCount CL7 v s ≤ s := by
      induction s with
      | zero => rfl
      | succ s ih => rw [oddCount]; omega
    rw [← hk', count_add, count_add, hstart, hthree]
    have := htail (CL7^[3+elapsed x (N+1+j)] seed) r
    omega

/-- Every binary neighborhood of 71 contains an unbounded CL7 orbit with
a prefix below 11/20 at a time later than any specified horizon. -/
theorem unbounded_low_density_neighbors (N H : ℕ) : ∃ seed k : ℕ,
    seed ≠ 71 ∧ seed % 2^N = 71 % 2^N ∧ H ≤ k ∧
    (∀ j < N, (CL7^[j] seed)%2 = (CL7^[j] 71)%2) ∧
    (∀ B : ℕ, ∃ t, B < CL7^[t] seed) ∧ 20*oddCount CL7 seed k < 11*k := by
  let k := H+40*N+141
  obtain ⟨seed,hne,hm,hp,hu,hi⟩ := unbounded_near_half_interval N k
  have hh := (hi k (by dsimp [k]; omega) le_rfl).2
  exact ⟨seed,k,hne,hm,by dsimp [k]; omega,hp,hu,by dsimp [k] at *; omega⟩

/-! Summing the actual dyadic periods also improves the unconditional
square-root bound for the fixed seed. -/

private def stageTime : ℕ → ℕ
  | 0 => 0
  | e+1 => stageTime e + 2*(2^e)^2

private theorem stageTime_formula (e : ℕ) : 3*stageTime e + 2 = 2*(2^e)^2 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [stageTime, pow_succ' 2 e]; nlinarith

private theorem stage_progress (e i r : ℕ) (hr : r ≤ 2^e)
    (hi : 2^e-1 ≤ fastCount i) :
    2^e-1+r ≤ fastCount (i+2*2^e*r) := by
  have hpos : 0 < (2:ℕ)^e := by positivity
  induction r with
  | zero => simpa using hi
  | succ r ih =>
    let t := i+2*2^e*r
    have hprev : 2^e-1+r ≤ fastCount t := ih (by omega)
    rw [show i+2*2^e*(r+1) = t+2*2^e by dsimp [t]; ring]
    by_cases h : 2^e-1+(r+1) ≤ fastCount t
    · exact h.trans (fastCount_mono (Nat.le_add_right ..))
    · have hwidth : fastCount t + 2 ≤ 2^(e+1) := by rw [pow_succ' 2 e]; omega
      obtain ⟨j,hj,hf⟩ := fast_within_period ((word_width t).trans_le
        (Nat.pow_le_pow_right (by decide) hwidth))
      rw [pow_succ' 2 e] at hj
      have hh : fastCount (t+j+1) = fastCount (t+j)+1 := by rw [fastCount, ite_eq_left hf]
      have hleft := fastCount_mono (Nat.le_add_right t j)
      have hright := fastCount_mono (show t+j+1 ≤ t+2*2^e by omega)
      omega

private theorem count_at_stage (e : ℕ) : 2^e-1 ≤ fastCount (stageTime e) := by
  induction e with
  | zero => decide
  | succ e ih =>
    have h := stage_progress e (stageTime e) (2^e) le_rfl ih
    rw [stageTime, pow_succ' 2 e]
    have hpos : 0 < (2:ℕ)^e := by positivity
    rw [show 2*(2^e)^2 = 2*2^e*2^e by ring]
    omega

private theorem stage_ceiling (q r t : ℕ) (h : 3*t+2 = 2*q^2) :
    4*(t+2*q*r) ≤ 3*(q+r)^2 := by
  zify at h ⊢
  nlinarith [sq_nonneg ((q:ℤ)-3*r)]

/-- The exact dyadic waiting times give a leading constant 3/4 in the
quadratic time ceiling for reaching a given short-block count. -/
theorem fastCount_dyadic_quadratic (i : ℕ) : 4*i < 3*(fastCount i+2)^2 := by
  let m := fastCount i+2
  let e := Nat.log 2 m
  let q := (2:ℕ)^e
  have hlo : q ≤ m := Nat.pow_log_le_self 2 (by dsimp [m]; omega)
  have hhi : m < 2*q := by
    simpa only [q, e, pow_succ' 2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hpos : 0 < q := by dsimp [q]; positivity
  have hh := stage_progress e (stageTime e) (m-q) (by change m-q ≤ q; omega) (count_at_stage e)
  change q-1+(m-q) ≤ fastCount (stageTime e+2*q*(m-q)) at hh
  have htime : i < stageTime e+2*q*(m-q) := by
    by_contra! h
    have hmono := fastCount_mono h
    dsimp only [m] at *
    omega
  have hb := stage_ceiling q (m-q) (stageTime e) (stageTime_formula e)
  rw [show q+(m-q) = m by omega] at hb
  exact (Nat.mul_lt_mul_of_pos_left htime (by decide : 0 < 4)).trans_le hb

/-- For e = 2*odds + 6 - k, summing the dyadic periods raises the leading
lower bound for e from sqrt(2k) to sqrt(8k/3). -/
theorem quadratic_surplus_dyadic {k : ℕ} (hk : 3 ≤ k) :
    let e := 2*oddCount CL7 71 k+6-k
    8*k < 3*(e+8)^2+80 := by
  obtain ⟨i,hi,hj⟩ := locate_block hk
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have ho := odd_identity i
  have hlen := step_length (blockState i)
  rw [blockTime] at hj
  have hc := count_add 71 (blockTime i) (k-blockTime i)
  rw [show blockTime i+(k-blockTime i) = k by omega] at hc
  let e := 2*oddCount CL7 71 k+6-k
  change 8*k < 3*(e+8)^2+80
  have he : 4*(fastCount i+2) ≤ e+8 := by dsimp [e]; omega
  have htime : 8*k ≤ 64*i+80 := by omega
  have hquad := fastCount_dyadic_quadratic i
  calc
    8*k ≤ 64*i+80 := htime
    _ < 48*(fastCount i+2)^2+80 := by omega
    _ = 3*(4*(fastCount i+2))^2+80 := by ring
    _ ≤ 3*(e+8)^2+80 := by gcongr

/-- At the ends of whole dyadic stages, arbitrarily late prefixes have an
even stronger lower bound for the excess of odd over even entries. -/
theorem surplus_at_arbitrarily_late_stages (H : ℕ) : ∃ k ≥ H,
    3*k+7 ≤ (2*oddCount CL7 71 k+3-k)^2 := by
  have hg (e : ℕ) : e ≤ stageTime e := by
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [stageTime]
      have hp : 0 < ((2:ℕ)^e)^2 := by positivity
      omega
  let i := stageTime H
  let q := (2:ℕ)^H
  have hi : 3*i+2 = 2*q^2 := stageTime_formula H
  have hf : q-1 ≤ fastCount i := count_at_stage H
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have ho := odd_identity i
  have hc : fastCount i ≤ i := by simpa [fastCount] using fastCount_lipschitz 0 i
  have hl : H ≤ i := hg H
  refine ⟨blockTime i,by omega,?_⟩
  have he : 4*q ≤ 2*oddCount CL7 71 (blockTime i)+3-blockTime i := by omega
  calc
    3*blockTime i+7 ≤ 16*q^2 := by omega
    _ = (4*q)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left he 2

end Collatz.P.S0102Aux
