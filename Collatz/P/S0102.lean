import Collatz.S.S0102
import Collatz.P.S0018
import Mathlib.Combinatorics.Pigeonhole

/-! Partial results for S0102 at seed 71.
All prefixes of lengths 3 through 1736720 reach 11/20. The sharp minimum
through 1302540 is 17/30 at length 30. The short-block clock gives
unconditional square-root bounds, and the raw surplus can drop at most
five on any interval after time three. Sparse checkpoint, cancellation,
and collision criteria suffice for the full bound. In particular 71%
distinct low words at large doublings suffice. The leading bits form
an exact periodic clock. Failure would force simultaneous returns at
both ends of the growing word at more than 5% of positions. -/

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

/-! A fast step inserts a bit before the linear update. -/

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

/-- Other seeds can have arbitrarily long waits immediately after a fast step. -/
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

/-- After six steps, 71 avoids this family of long waits. -/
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

/-- Dyadic fast fractions above 4/13 suffice with margin 25. -/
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

/-- One extra checkpoint per doubling lowers the required fraction to 1/4. -/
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

/-- Toggle the last bit so a fast step appends a one before the linear map. -/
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

/-- Shifting away new bits recovers the linear evolution of all old bits. -/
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

/-- Later doublings preserve the prefix through any attained rank. -/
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

/-- A schedule of marked pairs may skip earlier visits. -/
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

/-- Linear deadlines for reaching successive ranks suffice. -/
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

/-- The short count at n pays for all prefixes through `40 * fastCount n - 60`. -/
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

private theorem fast_count_8192 : fastCount 8192 = 2749 := by
  rw [← count_at]
  set_option maxRecDepth 32768 in decide +kernel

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

/-- The next r+1 blocks are short iff the boundary has r+2 trailing zeros. -/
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

/-- P^r divides the current boundary iff the last r blocks were short. -/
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

/-- The first n+1 digits determine exactly one binary residue class. -/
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

/-- Exact time at which a flipped input bit becomes visible. -/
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

/-- One residue modulo P^n recovers the preceding n digits. -/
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

/-- Test the quarter bound at two endpoints differing by one input bit. -/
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

/-- Two sparse degree tests per dyadic scale suffice. -/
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

/-- An injective orbit can copy any finite history of 71, then run long for any prescribed time. -/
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

/-- The exact fee in [0,8] uses the state and two low parameter bits. -/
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

/-- The exponent varies by at most one across twelve phases. -/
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

/-- A natural unbounded orbit can shadow N bits of 71 and stay near half until any finite horizon. -/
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

/-- Every binary neighborhood of 71 admits arbitrarily late dips below 11/20. -/
theorem unbounded_low_density_neighbors (N H : ℕ) : ∃ seed k : ℕ,
    seed ≠ 71 ∧ seed % 2^N = 71 % 2^N ∧ H ≤ k ∧
    (∀ j < N, (CL7^[j] seed)%2 = (CL7^[j] 71)%2) ∧
    (∀ B : ℕ, ∃ t, B < CL7^[t] seed) ∧ 20*oddCount CL7 seed k < 11*k := by
  let k := H+40*N+141
  obtain ⟨seed,hne,hm,hp,hu,hi⟩ := unbounded_near_half_interval N k
  have hh := (hi k (by dsimp [k]; omega) le_rfl).2
  exact ⟨seed,k,hne,hm,by dsimp [k]; omega,hp,hu,by dsimp [k] at *; omega⟩

/-! The clock of successive short blocks can be constructed from the
initial word 3 using only returns of the linear map. -/

private theorem prefix_transition (i : ℕ) :
    prefixWord (i+1) = if prefixWord i % 4 = 3 then
      linear (2*prefixWord i+1) else linear (prefixWord i) := by
  by_cases h : wordAt i%4 = 2
  · rw [ite_eq_left ((prefix_fast_test i).mp h)]
    have he : wordAt i = 2*(wordAt i/2) := by omega
    have hx : prefixWord i = wordAt i+1 := by
      unfold prefixWord
      conv_lhs => rw [he, S0018Aux.xor_comm, one_xor_two_mul]
      omega
    rw [hx, prefixWord, wordAt_succ, fast_as_linear h,
      show 2*(wordAt i+1)+1 = 1 ^^^ (2*(wordAt i+1)) by rw [one_xor_two_mul]; omega,
      linear_xor, S0018Aux.xor_comm (linear 1)]
    rfl
  · rw [ite_eq_right (fun hp => h ((prefix_fast_test i).mpr hp)), prefixWord,
      wordAt_succ, wordStep, ite_eq_right h, prefixWord, linear_xor]
    rfl

abbrev MarkedWord := {u : ℕ // u%4 = 3}

private theorem next_mark_exists (u : MarkedWord) :
    ∃ k : ℕ, (linear^[k+1] (2*u.val+1))%4 = 3 := by
  let w := 2*u.val+1
  have hlt : w < 2^(2^w) := (Nat.lt_two_pow_self).trans (Nat.lt_two_pow_self)
  have hp := linear_period (e := w) hlt
  have hq : 0 < (2:ℕ)^w := by positivity
  refine ⟨2^w-1,?_⟩
  change (linear^[(2^w-1)+1] w)%4 = 3
  rw [show (2^w-1)+1 = 2^w by omega,hp]
  have := u.property
  dsimp [w]; omega

/-- Append a one and take the first positive return to a word ending in 11. -/
noncomputable def markGap (u : MarkedWord) : ℕ := Nat.find (next_mark_exists u)+1

noncomputable def nextMark (u : MarkedWord) : MarkedWord :=
  ⟨linear^[markGap u] (2*u.val+1), Nat.find_spec (next_mark_exists u)⟩

noncomputable def hitWord : ℕ → MarkedWord
  | 0 => ⟨3,rfl⟩
  | r+1 => nextMark (hitWord r)

noncomputable def hitTime : ℕ → ℕ
  | 0 => 0
  | r+1 => hitTime r + markGap (hitWord r)

private theorem before_mark {u : MarkedWord} {j : ℕ} (hj : 0 < j) (hg : j < markGap u) :
    (linear^[j] (2*u.val+1))%4 ≠ 3 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact Nat.find_min (next_mark_exists u) (by unfold markGap at hg; omega)

private theorem follow_until_mark {i : ℕ} {u : MarkedWord} (h : prefixWord i = u.val)
    (j : ℕ) (hj : j ≤ markGap u) (hp : 0 < j) :
    prefixWord (i+j) = linear^[j] (2*u.val+1) ∧ fastCount (i+j) = fastCount i+1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hm := h ▸ u.property
    change prefixWord i % 4 = 3 at hm
    by_cases hz : j=0
    · subst j
      simp only [Nat.zero_add, Function.iterate_one, prefix_transition, fastCount,
        ite_eq_left ((prefix_fast_test i).mpr hm), h, u.property, ↓reduceIte, and_self]
    · obtain ⟨hw,hc⟩ := ih (by omega) (by omega)
      have hn : prefixWord (i+j)%4 ≠ 3 := hw ▸ before_mark (by omega) (by omega : j < markGap u)
      rw [Nat.add_succ, prefix_transition, ite_eq_right hn, hw, Function.iterate_succ_apply',
        fastCount, ite_eq_right (fun hh => hn ((prefix_fast_test _).mp hh)), Nat.add_zero,hc]
      trivial

theorem hit_exact (r : ℕ) :
    prefixWord (hitTime r) = (hitWord r).val ∧ fastCount (hitTime r) = r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have hg : 0 < markGap (hitWord r) := Nat.zero_lt_succ _
    obtain ⟨hw,hc⟩ := follow_until_mark ih.1 _ le_rfl hg
    exact ⟨hw,hc.trans (by rw [ih.2])⟩

private theorem hitTime_strict : StrictMono hitTime := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [hitTime,markGap]; omega

private theorem marked_fee (i : ℕ) (h : prefixWord i%4=3) : blockFee i = 4 := by
  have hs := (fast_test i).mp ((prefix_fast_test i).mpr h)
  have hf (s : State) (a : ℕ) (hh : step3Steps (s,a) = 4) :
      phaseFee s ⟨a%4,Nat.mod_lt _ (by decide)⟩ = 4 := by
    cases s <;> simp [step3Steps,phaseFee] at hh ⊢
    exact hh
  exact hf _ _ hs

private theorem hit_fee (r : ℕ) : blockFee (hitTime r) = 4 := by
  apply marked_fee
  rw [(hit_exact r).1]
  exact (hitWord r).property

private theorem count_between_hits (i : ℕ) :
    ∃ r, i ≤ hitTime r ∧ fastCount i = r := by
  have hex : ∃ r, i ≤ hitTime r := ⟨i, hitTime_strict.id_le i⟩
  let r := Nat.find hex
  have hi : i ≤ hitTime r := Nat.find_spec hex
  refine ⟨r,hi,?_⟩
  cases hr : r with
  | zero =>
    have he : hitTime r = 0 := by rw [hr]; rfl
    have : i = 0 := by omega
    rw [this]; rfl
  | succ p =>
    have hprev : hitTime p < i := lt_of_not_ge
      (Nat.find_min hex (show p < Nat.find hex by change p < r; omega))
    have hj : i-hitTime p ≤ markGap (hitWord p) := by rw [hr, hitTime] at hi; omega
    have hh := (follow_until_mark (hit_exact p).1 _ hj (by omega)).2
    rw [show hitTime p+(i-hitTime p) = i by omega,(hit_exact p).2] at hh
    exact hh

/-- A fee of eight just before a hit tightens its deadline by one block. -/
theorem density_iff_hit_deadlines :
    Collatz.S.S0102 ↔ ∃ R : ℕ, ∀ r ≥ R,
      2*hitTime r + (if blockFee (hitTime r-1)=8 then 2 else 0) ≤ 11*r+1 := by
  rw [density_iff_phase_budget]
  constructor
  · rintro ⟨I,hI⟩
    refine ⟨I+1,fun r hr => ?_⟩
    have htr : r ≤ hitTime r := hitTime_strict.id_le r
    have hb := hI (hitTime r) (by omega)
    rw [hit_fee,(hit_exact r).2] at hb
    split_ifs with hf
    · have hp := hI (hitTime r-1) (by omega)
      have hh := fastCount_mono (Nat.sub_le (hitTime r) 1)
      rw [(hit_exact r).2] at hh
      omega
    · omega
  · rintro ⟨R,hR⟩
    refine ⟨hitTime R,fun i hi => ?_⟩
    obtain ⟨r,ht,hc⟩ := count_between_hits i
    have hge := fastCount_mono hi
    rw [(hit_exact R).2,hc] at hge
    have hh := hR r hge
    have hmax := blockFee_le i
    rw [hc]
    by_cases he : i=hitTime r
    · rw [he,hit_fee]; split_ifs at hh <;> omega
    by_cases ha : i+1=hitTime r
    · rw [← ha, Nat.add_sub_cancel] at hh
      by_cases hf : blockFee i = 7
      · have impossible (s : State) (a : Fin 4) : phaseFee s a ≠ 7 := by
          cases s <;> revert a <;> decide
        exact (impossible _ _ hf).elim
      · split_ifs at hh <;> omega
    · split_ifs at hh <;> omega

private theorem linear_low_pair (v : ℕ) : linear v % 4 = linear (v%16) % 4 := by
  have hd (n : ℕ) : (n/2)%4 = ((n%16)/2)%4 := by omega
  have hq (n : ℕ) : (n/4)%4 = ((n%16)/4)%4 := by omega
  simp only [linear_eq_divs, show 4 = 2^2 by decide, Nat.xor_mod_two_pow]
  change v%4 ^^^ (v/2)%4 ^^^ (v/4)%4 =
    (v%16)%4 ^^^ ((v%16)/2)%4 ^^^ ((v%16)/4)%4
  rw [hd v,hq v,show (v%16)%4 = v%4 by omega]

/-- A return is immediate exactly when the marked word already ends in 111. -/
theorem markGap_one_iff (u : MarkedWord) : markGap u = 1 ↔ u.val%8 = 7 := by
  have ht : (linear (2*u.val+1))%4 = 3 ↔ u.val%8 = 7 := by
    rw [linear_low_pair]
    have hp := u.property
    rcases (show u.val%8=3 ∨ u.val%8=7 by omega) with h | h
    · rw [show (2*u.val+1)%16 = 7 by omega,h]; decide
    · rw [show (2*u.val+1)%16 = 15 by omega,h]; decide
  constructor
  · intro h
    have hw := (nextMark u).property
    change (linear^[markGap u] (2*u.val+1))%4 = 3 at hw
    rw [h,Function.iterate_one] at hw
    exact ht.mp hw
  · intro h
    have hmin := Nat.find_min' (next_mark_exists u) (m := 0) (ht.mpr h)
    unfold markGap; omega

private theorem gap_le_period (u : MarkedWord) (e : ℕ) (hw : 2*u.val+1 < 2^(2^e)) :
    markGap u ≤ 2^e := by
  have hp := linear_period hw
  have hpos : 0 < (2:ℕ)^e := by positivity
  have h := u.property
  have hm : (linear^[(2^e-1)+1] (2*u.val+1))%4 = 3 := by
    rw [show (2^e-1)+1 = 2^e by omega,hp]; omega
  have hh := Nat.find_min' (next_mark_exists u) hm
  unfold markGap; omega

/-- Near a full dyadic wait, the following wait is forced to be one.
This bounds adjacent gaps jointly along the actual rank clock. -/
theorem near_full_wait_forces_one (u : MarkedWord) (e : ℕ)
    (hw : 2*u.val+1 < 2^(2^e)) (hg : 2^e ≤ markGap u+1) :
    markGap (nextMark u) = 1 := by
  rw [markGap_one_iff]
  have hp := linear_period hw
  have hmax := gap_le_period u e hw
  have hm := u.property
  rcases (show markGap u = 2^e ∨ markGap u+1 = 2^e by omega) with h | h
  · change (linear^[markGap u] (2*u.val+1))%8 = 7
    rw [h,hp]; omega
  · let v := (nextMark u).val
    change v%8=7
    have hv : v%4=3 := (nextMark u).property
    have hl : linear v = 2*u.val+1 := by
      change linear (linear^[markGap u] (2*u.val+1)) = _
      rw [← Function.iterate_succ_apply' linear (markGap u) (2*u.val+1)]
      exact (congrArg (fun j => linear^[j] (2*u.val+1)) h).trans hp
    have hodd : (linear v%4)%2 = 1 := by rw [hl]; omega
    rw [linear_low_pair] at hodd
    by_contra! hn
    rcases (show v%16=3 ∨ v%16=11 by omega) with h | h
    · rw [h] at hodd; exact (by decide : (linear 3%4)%2 ≠ 1) hodd
    · rw [h] at hodd; exact (by decide : (linear 11%4)%2 ≠ 1) hodd

/-- Two adjacent waits save at least two slots in a common period. -/
theorem adjacent_wait_bound (u : MarkedWord) (e : ℕ) (he : 2 ≤ e)
    (hw : 2*u.val+1 < 2^(2^e)) (hv : 2*(nextMark u).val+1 < 2^(2^e)) :
    markGap u + markGap (nextMark u) + 2 ≤ 2*2^e := by
  have h₁ := gap_le_period u e hw
  have h₂ := gap_le_period (nextMark u) e hv
  have hq : 4 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  by_cases h : 2^e ≤ markGap u+1
  · have := near_full_wait_forces_one u e hw h; omega
  · omega

/-! The preceding marked phase is an extended parent iff it ends in 111. -/

private theorem linear_inj : Function.Injective linear := by
  intro a b hab
  let e := max a b
  have ha : a < 2^(2^e) := (le_max_left a b).trans_lt
    ((Nat.lt_two_pow_self (n := e)).trans Nat.lt_two_pow_self)
  have hb : b < 2^(2^e) := (le_max_right a b).trans_lt
    ((Nat.lt_two_pow_self (n := e)).trans Nat.lt_two_pow_self)
  have hp : 0 < (2:ℕ)^e := by positivity
  calc
    a = linear^[2^e] a := (linear_period ha).symm
    _ = linear^[2^e] b := by
      rw [show (2:ℕ)^e=(2^e-1)+1 by omega,Function.iterate_succ_apply,
        Function.iterate_succ_apply,hab]
    _ = b := linear_period hb

private theorem iterate_width (n k v : ℕ) :
    linear^[n] v < 2^k ↔ v < 2^k := by
  have hf (j a : ℕ) (h : a < 2^k) : linear^[j] a < 2^k := by
    induction j with
    | zero => exact h
    | succ j ih => rw [Function.iterate_succ_apply']; exact linear_lt_pow ih
  refine ⟨fun h => ?_,hf n v⟩
  let q := (2:ℕ)^(max n v)
  have hq : n ≤ q := (le_max_left n v).trans Nat.lt_two_pow_self.le
  have hp : linear^[q] v = v := linear_period <|
    (le_max_right n v).trans_lt (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)
  have hh := hf (q-n) (linear^[n] v) h
  rwa [← Function.iterate_add_apply,show q-n+n=q by omega,hp] at hh

private def linearPeriodSize (w : MarkedWord) := 2^(Nat.log 2 (Nat.log 2 w.val)+1)

private theorem linearPeriodSize_fixes (w : MarkedWord) :
    linear^[linearPeriodSize w] w.val = w.val := by
  apply linear_period
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 w.val)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w.val).trans_le
    (Nat.pow_le_pow_right (by decide) hh)

private def markedPhases (w : MarkedWord) :=
  (Finset.range (linearPeriodSize w)).filter fun j => (linear^[j] w.val)%4=3

private theorem phases_nonempty (w : MarkedWord) : (markedPhases w).Nonempty := by
  refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,w.property⟩⟩
  dsimp [linearPeriodSize]; positivity

private def lastPhase (w : MarkedWord) := (markedPhases w).max' (phases_nonempty w)

private theorem lastPhase_spec (w : MarkedWord) : lastPhase w < linearPeriodSize w ∧
    (linear^[lastPhase w] w.val)%4=3 := by
  obtain ⟨hr,hm⟩ := Finset.mem_filter.mp (Finset.max'_mem _ (phases_nonempty w))
  exact ⟨Finset.mem_range.mp hr,hm⟩

/-- Search for the previous mark at fixed width. -/
def priorMark (w : MarkedWord) : MarkedWord :=
  ⟨linear^[lastPhase w] w.val,(lastPhase_spec w).2⟩

def priorWait (w : MarkedWord) := linearPeriodSize w - lastPhase w

private theorem prior_spec (w : MarkedWord) :
    0 < priorWait w ∧ linear^[priorWait w] (priorMark w).val = w.val ∧
    ∀ j, 0 < j → j < priorWait w → (linear^[j] (priorMark w).val)%4≠3 := by
  have hl := (lastPhase_spec w).1
  refine ⟨Nat.sub_pos_of_lt hl,?_,?_⟩
  · change linear^[linearPeriodSize w-lastPhase w] (linear^[lastPhase w] w.val) = _
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hl.le,linearPeriodSize_fixes]
  · intro j hj hb he
    change (linear^[j] (linear^[lastPhase w] w.val))%4=3 at he
    rw [← Function.iterate_add_apply] at he
    have hh : j+lastPhase w ∈ markedPhases w :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold priorWait at hb; omega),he⟩
    have hmax : j+lastPhase w ≤ lastPhase w := Finset.le_max' _ _ hh
    omega

private theorem marked_intervals_unique {a b s t : ℕ} (ha : a%4=3) (hb : b%4=3)
    (hs : 0 < s) (ht : 0 < t) (he : linear^[s] a = linear^[t] b)
    (h₁ : ∀ j, 0 < j → j < s → (linear^[j] a)%4≠3)
    (h₂ : ∀ j, 0 < j → j < t → (linear^[j] b)%4≠3) : a=b ∧ s=t := by
  have avoid {u v i j : ℕ} (hu : u%4=3) (hi : 0 < i)
      (hh : linear^[i] u = linear^[j] v)
      (hn : ∀ k, 0 < k → k < j → (linear^[k] v)%4≠3) : j ≤ i := by
    by_contra! hlt
    have heq : linear^[i] u = linear^[i] (linear^[j-i] v) := by
      rwa [← Function.iterate_add_apply,show i+(j-i)=j by omega]
    have he' := (linear_inj.iterate i) heq
    exact hn _ (by omega) (by omega) (he' ▸ hu)
  have hst := le_antisymm (avoid hb ht he.symm h₁) (avoid ha hs he h₂)
  exact ⟨(linear_inj.iterate s) (hst ▸ he),hst⟩

theorem prior_of_next (u : MarkedWord) :
    (priorMark (nextMark u)).val = 2*u.val+1 ∧ priorWait (nextMark u) = markGap u := by
  obtain ⟨hp,he,hn⟩ := prior_spec (nextMark u)
  have hh := u.property
  exact marked_intervals_unique (priorMark _).property (by omega) hp (Nat.zero_lt_succ _)
    he hn (fun _ h₁ h₂ => before_mark h₁ h₂)

/-- Decode a genuine parent or recognize the root of a chain. -/
def markParent (w : MarkedWord) : Option MarkedWord :=
  let b := (priorMark w).val
  if h : b%8=7 then some ⟨b/2,by omega⟩ else none

theorem markParent_iff (w u : MarkedWord) : markParent w = some u ↔ nextMark u = w := by
  constructor
  · intro h
    dsimp only [markParent] at h
    split at h <;> rename_i hbits
    · have hv := congrArg (fun z : Option MarkedWord => z.map Subtype.val) h
      simp only [Option.map_some,Option.some.injEq] at hv
      have hp : (priorMark w).val = 2*u.val+1 := by omega
      obtain ⟨hg,he,hn⟩ := prior_spec w
      rw [hp] at he hn
      have h₁ := Nat.find_min' (next_mark_exists u) (m := priorWait w-1) (by
        rw [show priorWait w-1+1 = priorWait w by omega,he]; exact w.property)
      have h₂ : priorWait w ≤ markGap u := by
        by_contra! hlt
        exact hn _ (Nat.zero_lt_succ _) hlt (nextMark u).property
      have hlen : markGap u = priorWait w := by unfold markGap at *; omega
      apply Subtype.ext
      change linear^[markGap u] _ = _
      rwa [hlen]
    · contradiction
  · rintro rfl
    have h := (prior_of_next u).1
    unfold markParent
    simp only [h]
    have hm := u.property
    rw [dite_eq_left (by omega)]
    congr 1
    apply Subtype.ext; dsimp; omega

private theorem next_width (w : MarkedWord) (k : ℕ) :
    (nextMark w).val < 2^(k+1) ↔ w.val < 2^k := by
  change linear^[markGap w] (2*w.val+1) < 2^(k+1) ↔ _
  rw [iterate_width, pow_succ' 2 k]; omega

/-- The unique marked word of width ≤ r+2 with r parents has rank r on the orbit of 71. -/
theorem deep_mark_iff (r : ℕ) (w : MarkedWord) :
    w=hitWord r ↔ w.val < 2^(r+2) ∧ ∃ u, nextMark^[r] u = w := by
  have hwidth (j : ℕ) (v : MarkedWord) : (nextMark^[j] v).val < 2^(j+2) ↔ v.val < 4 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',show j+1+2 = (j+2)+1 by omega,next_width,ih]
  have ho (j : ℕ) : hitWord j = nextMark^[j] (hitWord 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change nextMark (hitWord j) = _
      rw [ih,Function.iterate_succ_apply']
  constructor
  · rintro rfl
    rw [ho]
    exact ⟨(hwidth ..).mpr (by decide +kernel),_,rfl⟩
  · rintro ⟨hw,u,rfl⟩
    have hu := (hwidth r u).mp hw
    have hp := u.property
    have hx : u = hitWord 0 := Subtype.ext (show u.val = 3 by omega)
    rw [hx,← ho]

/-- Reject words with missing parents or a root other than 3. -/
def recoverClock : ℕ → MarkedWord → Option ℕ
  | 0, w => if w.val=3 then some 0 else none
  | r+1, w => (markParent w).bind fun p =>
      (recoverClock r p).map fun t => t+priorWait w

theorem recoverClock_iff (r : ℕ) (w : MarkedWord) (t : ℕ) :
    recoverClock r w = some t ↔ w=hitWord r ∧ t=hitTime r := by
  induction r generalizing w t with
  | zero =>
    change (if w.val=3 then some 0 else none) = some t ↔ w=hitWord 0 ∧ t=0
    by_cases h : w.val=3
    · have hw : w=hitWord 0 := Subtype.ext h
      rw [ite_eq_left h]
      simp only [Option.some.injEq,hw,true_and]
      exact eq_comm
    · have hn : w ≠ hitWord 0 := fun he => h (congrArg Subtype.val he)
      simp [h,hn]
  | succ r ih =>
    constructor
    · intro h
      rw [recoverClock] at h
      cases hp : markParent w with
      | none => simp [hp] at h
      | some p =>
        cases ht : recoverClock r p with
        | none => simp [hp,ht] at h
        | some z =>
          obtain ⟨rfl,rfl⟩ := (ih p z).mp ht
          have he := (markParent_iff _ _).mp hp
          subst w
          simp only [hp,ht,Option.bind_some,Option.map_some,Option.some.injEq] at h
          rw [(prior_of_next _).2] at h
          exact ⟨rfl,h.symm⟩
    · rintro ⟨rfl,rfl⟩
      have hp := (markParent_iff (hitWord (r+1)) (hitWord r)).mpr rfl
      rw [recoverClock,hp,Option.bind_some,(ih ..).mpr ⟨rfl,rfl⟩,Option.map_some]
      change some (hitTime r + priorWait (nextMark (hitWord r))) = _
      rw [(prior_of_next _).2]; rfl

private theorem state_at_hit (r : ℕ) :
    blockState (hitTime r) = (.s0,(hitWord r).val/2) := by
  let i := hitTime r
  have hm : prefixWord i%4=3 := (hit_exact r).1 ▸ (hitWord r).property
  have hs := (fast_test i).mp ((prefix_fast_test i).mpr hm)
  have hw : pack (proj (blockState i)) = wordAt i := by
    rw [blockState,proj_step3_iter]; rfl
  have hh := (hit_exact r).1
  change wordAt i ^^^ 1 = (hitWord r).val at hh
  change blockState i = _
  obtain ⟨s,a,he⟩ : ∃ s a, blockState i = (s,a) :=
    ⟨(blockState i).1,(blockState i).2,rfl⟩
  rw [he] at hs hw ⊢
  cases s <;> simp only [step3Steps] at hs
  · change 0 ^^^ (2*a) = wordAt i at hw
    rw [zero_xor] at hw
    rw [← hw,S0018Aux.xor_comm,one_xor_two_mul] at hh
    congr 1; omega
  · contradiction
  · contradiction

private def stateFee (x : State × ℕ) := phaseFee x.1 ⟨x.2%4,Nat.mod_lt _ (by decide)⟩

private def decodedFee (w : MarkedWord) : ℕ :=
  match markParent w with
  | none => 4
  | some p => stateFee (step3^[priorWait w-1] (.s0,p.val/2))

private theorem decodedFee_hit (r : ℕ) : decodedFee (hitWord (r+1)) =
    blockFee (hitTime (r+1)-1) := by
  let u := hitWord r
  have hp := (markParent_iff (hitWord (r+1)) u).mpr rfl
  have hw : priorWait (hitWord (r+1)) = markGap u := (prior_of_next u).2
  have hg : 0 < markGap u := Nat.zero_lt_succ _
  have ht : hitTime (r+1)-1 = (markGap u-1)+hitTime r := by
    change hitTime r+markGap u-1 = _
    omega
  rw [decodedFee,hp]
  change stateFee (step3^[priorWait (hitWord (r+1))-1] (.s0,u.val/2)) =
    stateFee (blockState (hitTime (r+1)-1))
  rw [hw,ht,blockState,Function.iterate_add_apply,← blockState,state_at_hit]

/-- Recover the clock and phase correction by tracing parents. -/
theorem density_iff_backward_clocks :
    Collatz.S.S0102 ↔ ∃ R : ℕ, ∀ r ≥ R, ∀ (w : MarkedWord) (t : ℕ),
      recoverClock r w = some t →
        2*t + (if decodedFee w=8 then 2 else 0) ≤ 11*r+1 := by
  rw [density_iff_hit_deadlines]
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨R+1,fun r hr w t hh => ?_⟩
    obtain ⟨rfl,rfl⟩ := (recoverClock_iff ..).mp hh
    cases r with
    | zero => omega
    | succ r => rw [decodedFee_hit]; exact hR _ (by omega)
  · rintro ⟨R,hR⟩
    refine ⟨R+1,fun r hr => ?_⟩
    cases r with
    | zero => omega
    | succ r =>
      rw [← decodedFee_hit]
      exact hR _ (by omega) _ _ ((recoverClock_iff ..).mpr ⟨rfl,rfl⟩)

/-! Exact finite averages over completions of a prescribed binary prefix.
These count initial residues; a bound for a single specified completion
requires an additional argument. -/

def digitShorts : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => (if v%4=0 then 1 else 0) + digitShorts n (digitStep v)

private theorem shorts_cost (n v : ℕ) : digitShorts n v + bitsUsed n v = 2*n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [digitShorts,bitsUsed]
    have := ih (digitStep v)
    split <;> omega

theorem shorts_from_71 (n i : ℕ) :
    digitShorts n (boundaryAt i) + fastCount i = fastCount (i+n) := by
  have := shorts_cost n (boundaryAt i)
  have := bitsUsed_orbit n i
  omega

private theorem shorts_le (n v : ℕ) : digitShorts n v ≤ n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [digitShorts]
    have := ih (digitStep v)
    split <;> omega

private theorem shorts_of_history (n a b : ℕ)
    (h : ∀ j < n, (digitStep^[j] a)%4 = (digitStep^[j] b)%4) :
    digitShorts n a = digitShorts n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have hz := h 0 (by omega)
    change a%4 = b%4 at hz
    rw [digitShorts,digitShorts,hz,ih (digitStep a) (digitStep b) (fun j hj => ?_)]
    simpa only [← Function.iterate_succ_apply] using h (j+1) (by omega)

private theorem shorts_mod {n k a b : ℕ} (hk : 2*n ≤ k) (hm : a%2^k = b%2^k) :
    digitShorts n a = digitShorts n b := by
  cases n with
  | zero => rfl
  | succ n =>
    have hb := shorts_cost n a
    have hh := (digit_prefix_iff n a b).mpr
      (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : bitsUsed n a+2 ≤ k)) hm)
    exact shorts_of_history _ _ _ (fun j hj => hh j (by omega))

private def cubeSum (k : ℕ) (f : ℕ → ℕ) := ∑ a ∈ Finset.range (2^k), f a

private theorem cube_permute (k c : ℕ) (g : ℕ → ℕ)
    (gx : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (gd : ∀ a, g (2*a) = 2*g a)
    (gp : ∀ a, g a%2 = a%2) (f : ℕ → ℕ)
    (hm : ∀ a b : ℕ, a%2^k = b%2^k → f a = f b) :
    cubeSum k (fun a => f (c ^^^ g a)) = cubeSum k f := by
  let perm (a : Fin (2^k)) : Fin (2^k) :=
    ⟨(c ^^^ g a.val) % 2^k,Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective perm := by
    intro a b hab
    have he := congrArg Fin.val hab
    change (c ^^^ g a.val)%2^k = (c ^^^ g b.val)%2^k at he
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow] at he
    have he' := xor_cancel_left he
    rw [← low_bits_eq, ← gx, pow_two_dvd_map _ gd gp, low_bits_eq, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] at he'
    exact Fin.ext he'
  unfold cubeSum
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (Equiv.ofBijective perm ⟨hinj,Finite.surjective_of_injective hinj⟩)
  intro a
  apply hm
  exact (Nat.mod_mod ..).symm

private theorem cube_affine (k h c : ℕ) (f : ℕ → ℕ)
    (hm : ∀ a b : ℕ, a%2^k = b%2^k → f a = f b) :
    cubeSum k (fun a => f (c ^^^ (clMul 7)^[h] a)) = cubeSum k f :=
  cube_permute k c _ (seven_iter_xor h) (seven_iter_double h) (seven_iter_parity h) f hm

private theorem cube_split (k : ℕ) (f : ℕ → ℕ) :
    cubeSum (k+1) f = cubeSum k (fun a => f (2*a)) + cubeSum k (fun a => f (2*a+1)) := by
  have hs (m : ℕ) : (∑ a ∈ Finset.range (2*m), f a) =
      (∑ a ∈ Finset.range m, f (2*a)) + ∑ a ∈ Finset.range m, f (2*a+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = (2*m+1)+1 by omega]
      simp only [Finset.sum_range_succ,ih]; omega
  simpa only [cubeSum,pow_succ' 2 k] using hs (2^k)

private theorem cube_repeat (k : ℕ) (f : ℕ → ℕ) (h : ∀ a, f (2^k+a) = f a) :
    cubeSum (k+1) f = 2*cubeSum k f := by
  rw [cubeSum, pow_succ',two_mul,Finset.sum_range_add]
  simp only [h,cubeSum,two_mul]

private def digitWeight (n v : ℕ) : ℕ := 2^(n-digitShorts n v)

private theorem weight_succ (n v : ℕ) :
    digitWeight (n+1) v = (if v%4=0 then 1 else 2)*digitWeight n (digitStep v) := by
  unfold digitWeight
  rw [digitShorts]
  have := shorts_le n (digitStep v)
  by_cases hz : v%4=0
  · simp [hz, Nat.add_comm 1]
  · simp only [hz,↓reduceIte,Nat.zero_add]
    rw [show n+1-digitShorts n (digitStep v) = (n-digitShorts n (digitStep v))+1 by omega,
      pow_succ']

private theorem weight_mod {n k a b : ℕ} (hk : 2*n ≤ k) (hm : a%2^k = b%2^k) :
    digitWeight n a = digitWeight n b := by
  unfold digitWeight; rw [shorts_mod hk hm]

private def blockSum (n d : ℕ) (f : ℕ → ℕ) := cubeSum (2*n) (fun a => f (4*a+d))

private def moment (n d : ℕ) := blockSum n d (digitWeight n)

private theorem cube_times (k c : ℕ) (f : ℕ → ℕ) :
    cubeSum k (fun a => c*f a) = c*cubeSum k f := (Finset.mul_sum ..).symm

private theorem sum_step_zero (n : ℕ) (value : ℕ → ℕ)
    (hv : ∀ a b : ℕ, a%2^(2*n) = b%2^(2*n) → value a = value b) :
    blockSum (n+1) 0 (fun a => value (digitStep a)) =
      2*(blockSum n 0 value + blockSum n 2 value) := by
  let k := 2*n
  let f := fun a => value (2*a)
  have hm {s a b : ℕ} (hs : k ≤ s) (hab : a%2^s = b%2^s) : f a = f b := by
    apply hv
    exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hs) (Nat.ModEq.mul_left 2 hab)
  have ha := cube_affine (k+1+1) 1 0 f (fun a b h => hm (by omega) h)
  simp only [zero_xor,Function.iterate_one] at ha
  have hstep (a : ℕ) : value (digitStep (4*a+0)) = f (clMul 7 a) := by simp [f,digitStep]
  unfold blockSum
  rw [show 2*(n+1) = k+1+1 by dsimp [k]; omega]
  simp_rw [hstep]
  rw [ha,cube_repeat (k+1) f (fun a => hm (by omega : k ≤ k+1)
    (by simp)), cube_split k f]
  simp only [f,Nat.mul_add, ← Nat.mul_assoc,Nat.reduceMul,Nat.add_zero]
  rfl

private theorem sum_step_nonzero (n d : ℕ) (hd : 0 < d) (hf : d < 4) (value : ℕ → ℕ)
    (hv : ∀ a b : ℕ, a%2^(2*n) = b%2^(2*n) → value a = value b) :
    blockSum (n+1) d (fun a => value (digitStep a)) =
      blockSum n 0 value + blockSum n 1 value + blockSum n 2 value + blockSum n 3 value := by
  let k := 2*n
  have hs (a : ℕ) : value (digitStep (4*a+d)) = value (d ^^^ clMul 7 a) := by
    have hm : (4*a+d)%4 = d := by omega
    have hq : (4*a+d)/4 = a := by omega
    simp [hm,hq,hd.ne',digitStep,S0018Aux.xor_comm d]
  have ha := cube_affine (k+1+1) 1 d value
    (fun a b h => hv _ _ (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (show 2*n ≤ k+1+1 by dsimp [k]; omega)) h))
  simp only [Function.iterate_one] at ha
  unfold blockSum
  rw [show 2*(n+1) = k+1+1 by dsimp [k]; omega]
  simp_rw [hs]
  rw [ha,cube_split (k+1),cube_split k,cube_split k]
  simp only [Nat.mul_add, ← Nat.mul_assoc,Nat.reduceMul,Nat.mul_one,Nat.add_zero,Nat.add_assoc,
    Nat.reduceAdd]
  dsimp only [k]
  ac_rfl

private theorem moment_succ_zero (n : ℕ) :
    moment (n+1) 0 = 2*(moment n 0 + moment n 2) := by
  have h (a : ℕ) : digitWeight (n+1) (4*a+0) = digitWeight n (digitStep (4*a+0)) := by
    rw [weight_succ]; simp
  unfold moment
  convert sum_step_zero n (digitWeight n) (fun _ _ => weight_mod le_rfl) using 1
  unfold blockSum; simp_rw [h]

private theorem moment_succ_nonzero (n d : ℕ) (hd : 0 < d) (hf : d < 4) :
    moment (n+1) d = 2*(moment n 0 + moment n 1 + moment n 2 + moment n 3) := by
  have h (a : ℕ) : digitWeight (n+1) (4*a+d) = 2*digitWeight n (digitStep (4*a+d)) := by
    have hm : (4*a+d)%4 = d := by omega
    rw [weight_succ,hm,ite_eq_right hd.ne']
  unfold moment
  rw [← sum_step_nonzero n d hd hf (digitWeight n) (fun _ _ => weight_mod le_rfl)]
  unfold blockSum
  simp_rw [h]
  exact cube_times ..

private theorem moment_bound (n : ℕ) :
    6^n * moment n 0 ≤ 5*41^n ∧
    ∀ d, 0 < d → d < 4 → 6^n * moment n d ≤ 12*41^n := by
  induction n with
  | zero =>
    simp [moment, blockSum, cubeSum, digitWeight, digitShorts]
  | succ n ih =>
    have h₁ := ih.2 1 (by decide) (by decide)
    have h₂ := ih.2 2 (by decide) (by decide)
    have h₃ := ih.2 3 (by decide) (by decide)
    have h₀ := ih.1
    constructor
    · rw [pow_succ' 6 n,pow_succ' 41 n,moment_succ_zero]
      nlinarith only [h₀,h₂,Nat.zero_le (41^n)]
    · intro d hd hf
      rw [pow_succ' 6 n,pow_succ' 41 n,moment_succ_nonzero n d hd hf]
      nlinarith only [h₀,h₁,h₂,h₃]

private def shortSum (n d : ℕ) := blockSum n d (digitShorts n)

private theorem shortSum_zero_step (n : ℕ) :
    shortSum (n+1) 0 = 4^(n+1) + 2*(shortSum n 0+shortSum n 2) := by
  unfold shortSum
  rw [← sum_step_zero n (digitShorts n) (fun _ _ => shorts_mod le_rfl)]
  unfold blockSum cubeSum
  simp only [digitShorts, Nat.add_zero, Nat.mul_mod_right,↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one]
  rw [pow_mul]; rfl

private theorem shortSum_long_step (n d : ℕ) (hd : 0 < d) (hf : d < 4) :
    shortSum (n+1) d = shortSum n 0 + shortSum n 1 + shortSum n 2 + shortSum n 3 := by
  unfold shortSum
  rw [← sum_step_nonzero n d hd hf (digitShorts n) (fun _ _ => shorts_mod le_rfl)]
  have hs (a : ℕ) : digitShorts (n+1) (4*a+d) = digitShorts n (digitStep (4*a+d)) := by
    have hr : (4*a+d)%4 = d := by omega
    rw [digitShorts,hr,ite_eq_right hd.ne',Nat.zero_add]
  unfold blockSum; simp_rw [hs]

/-- The mean is within one of n/3 in both initial-digit cases. -/
private theorem shortSum_exact (n : ℕ) :
    9*shortSum n 0+8 = (3*n+8)*4^n ∧ ∀ d, 0 < d → d < 4 →
      9*shortSum n d+4*4^n = 3*n*4^n+4 := by
  induction n with
  | zero => simp [shortSum,blockSum,cubeSum,digitShorts]
  | succ n ih =>
    have h₀ := ih.1
    have h₁ := ih.2 1 (by decide) (by decide)
    have h₂ := ih.2 2 (by decide) (by decide)
    have h₃ := ih.2 3 (by decide) (by decide)
    constructor
    · rw [shortSum_zero_step,pow_succ' 4 n]
      nlinarith only [h₀,h₂]
    · intro d hd hf
      rw [shortSum_long_step n d hd hf,pow_succ' 4 n]
      nlinarith only [h₀,h₁,h₂,h₃]

/-- Vary the higher bits after fixing the complete digit history through m. -/
def continuation (m v a : ℕ) : ℕ := v ^^^ (2^(bitsUsed m v+2)*a)

theorem continuation_history (m v a : ℕ) :
    ∀ j ≤ m, (digitStep^[j] v)%4 = (digitStep^[j] (continuation m v a))%4 := by
  apply (digit_prefix_iff m _ _).mpr
  rw [← low_bits_eq, continuation, ← S0018Aux.xor_assoc,S0018Aux.xor_self,zero_xor]
  exact dvd_mul_right ..

private theorem continuation_sum (m n v : ℕ) (f : ℕ → ℕ)
    (hv : ∀ a b : ℕ, a%2^(2*n) = b%2^(2*n) → f a = f b) :
    cubeSum (2*n) (fun a => f (digitStep^[m] (continuation m v a))) =
      blockSum n ((digitStep^[m] v)%4) f := by
  let z := digitStep^[m] v
  have hz : z = z%4 ^^^ (4*(z/4)) := by
    rw [xor_eq_add_of_lt_four (Nat.mod_lt _ (by decide))]; omega
  have hs (a : ℕ) : digitStep^[m] (continuation m v a) =
      4*((z/4) ^^^ (clMul 7)^[m] a)+z%4 := by
    rw [continuation,digit_tail_transport m v 2 a (by decide)]
    change z ^^^ (4*(clMul 7)^[m] a) = _
    conv_lhs => lhs; rw [hz]
    rw [S0018Aux.xor_assoc, ← four_mul_xor, xor_eq_add_of_lt_four (Nat.mod_lt _ (by decide)),
      Nat.add_comm]
  simp_rw [hs]
  apply cube_affine (2*n) m (z/4) (fun a => f (4*a+z%4))
  intro a b hab
  exact hv _ _ ((Nat.ModEq.mul_left 4 hab).add_right (z%4))

theorem exact_continuation_mean (m n : ℕ) :
    let s := ∑ a ∈ Finset.range (4^n),
      digitShorts n (digitStep^[m] (continuation m 4 a))
    if (boundaryAt m)%4=0 then 9*s+8=(3*n+8)*4^n
    else 9*s+4*4^n=3*n*4^n+4 := by
  have hp : 4^n = 2^(2*n) := by rw [pow_mul]; rfl
  have hs := continuation_sum m n 4 (digitShorts n) (fun _ _ => shorts_mod le_rfl)
  rw [← boundary_orbit] at hs
  change cubeSum (2*n) _ = shortSum n ((boundaryAt m)%4) at hs
  dsimp only
  simp only [cubeSum] at hs
  rw [← hp] at hs
  rw [hs]
  split_ifs with hz
  · rw [hz]; exact (shortSum_exact n).1
  · exact (shortSum_exact n).2 _ (by omega) (Nat.mod_lt _ (by decide))

/-- Completions with few short blocks in the next 11t steps. -/
def thinCompletions (m t : ℕ) (slack : ℕ := 0) : ℕ :=
  ((Finset.range (2^(2*(11*t)))).filter fun a =>
    digitShorts (11*t) (digitStep^[m] (continuation m 4 a)) ≤ 2*t+slack).card

/-- Uniform thin fraction bound of 12·2^slack·(3/4)^t. -/
theorem thin_completion_bound (m t : ℕ) (slack : ℕ := 0) :
    4^t * thinCompletions m t slack ≤ (2^slack*12)*3^t*4^(11*t) := by
  let n := 11*t
  let d := (digitStep^[m] 4)%4
  let state := fun a => digitStep^[m] (continuation m 4 a)
  have hsum : cubeSum (2*n) (fun a => digitWeight n (state a)) = moment n d :=
    continuation_sum m n 4 _ (fun _ _ => weight_mod le_rfl)
  have hcount : 2^(9*t)*thinCompletions m t slack ≤ 2^slack*moment n d := by
    rw [← hsum]
    unfold thinCompletions cubeSum
    rw [Finset.card_eq_sum_ones,Finset.mul_sum,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    split_ifs with h
    · rw [Nat.mul_one,digitWeight,← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      change digitShorts n (state a) ≤ 2*t+slack at h
      dsimp only [n] at *; omega
    · exact Nat.zero_le _
  have hb : 6^n * moment n d ≤ 12*41^n := by
    by_cases hd : d=0
    · rw [hd]; exact (moment_bound n).1.trans (by omega)
    · exact (moment_bound n).2 d (by omega) (Nat.mod_lt _ (by decide))
  let B := (6:ℕ)^11*2^9
  let C := (41:ℕ)^11
  have hbad : B^t * thinCompletions m t slack ≤ (2^slack*12)*C^t := by
    have hh := Nat.mul_le_mul_left (6^n) hcount
    rw [Nat.mul_left_comm (6^n) (2^slack)] at hh
    have hh' := hh.trans (Nat.mul_le_mul_left (2^slack) hb)
    simpa only [B,C,mul_pow,← pow_mul,← Nat.mul_assoc,n] using hh'
  have hnum : 4*C ≤ 3*4^11*B := by decide +kernel
  have hpow := Nat.pow_le_pow_left hnum t
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (4:ℕ) 11 t] at hpow
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < B^t by dsimp [B]; positivity)
  calc
    B^t*(4^t*thinCompletions m t slack) = 4^t*(B^t*thinCompletions m t slack) := by ring
    _ ≤ 4^t*((2^slack*12)*C^t) := Nat.mul_le_mul_left _ hbad
    _ = (2^slack*12)*(4^t*C^t) := by ring
    _ ≤ (2^slack*12)*((3^t*4^(11*t))*B^t) := Nat.mul_le_mul_left _ hpow
    _ = B^t*((2^slack*12)*3^t*4^(11*t)) := by ring

/-! Realize the same finite statistics by distinct, unbounded, natural
CL7 starts near 71. The parameter zero is 71 itself. -/

private def seedTail (m a : ℕ) := 2^(bitsUsed m 4+1)*clMul 7 a

def familySeed (m a : ℕ) := 71 ^^^ clMul 18200 (expand4 (seedTail m a))

/-- The packed state reached by the perturbed natural seed after three raw steps. -/
def familyState (m a : ℕ) : State × ℕ := (.s0,1 ^^^ clMul 7 (seedTail m a))

private def mixTail (a : ℕ) := (clMul 7)^[2] (adjacent a)

@[simp] theorem familySeed_zero (m : ℕ) : familySeed m 0 = 71 := by
  simp [familySeed,seedTail,clMul_zero_right,expand4_zero]

theorem familySeed_injective (m : ℕ) : Function.Injective (familySeed m) := by
  intro a b he
  unfold familySeed at he
  have hh := xor_cancel_left he
  rw [show 18200 = 2*(2*(2*2275)) by decide] at hh
  simp only [clMul_two_mul_left, Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)] at hh
  have htail := expand4_injective (clMul_injective_of_odd (by decide : 2275%2=1) hh)
  unfold seedTail at htail
  exact clMul_injective_of_odd (by decide : 7%2=1)
    (Nat.eq_of_mul_eq_mul_left (by positivity) htail)

private theorem family_reaches (m a : ℕ) : CL7^[3] (familySeed m a) = lift (familyState m a) := by
  let b := seedTail m a
  have h := CL7_iter_affine 3 (71,18200) (expand4 b) (by decide +kernel)
  change CL7^[3] (familySeed m a) = _ at h
  rw [h]
  change (symStep^[3] (71,18200)).1 ^^^ clMul (symStep^[3] (71,18200)).2 (expand4 b) =
    10 ^^^ clMul 175 (expand4 (1 ^^^ clMul 7 b))
  rw [expand4_xor,clMul_xor_right,clMul_expand4_1,clMul_expand4_clMul7,← S0018Aux.xor_assoc,
    show (symStep^[3] (71,18200)) = (165,42335) by decide +kernel]
  rfl

private theorem family_word (m a : ℕ) :
    boundaryWord (pack (proj (familyState m a))) = continuation m 4 (mixTail a) := by
  let s := bitsUsed m 4+1
  have hpack : pack (proj (familyState m a)) = 2 ^^^ (2*clMul 7 (seedTail m a)) := by
    change (0 ^^^ (2*(1 ^^^ clMul 7 (seedTail m a)))) = _
    rw [zero_xor,two_mul_xor]
  rw [hpack,boundary_xor,adjacent_double,adjacent_mul_seven,seedTail,adjacent_shift,
    adjacent_mul_seven,clMul_pow_two]
  change 4 ^^^ (2*(2^s*clMul 7 (clMul 7 (adjacent a)))) =
    4 ^^^ (2^(s+1)*clMul 7 (clMul 7 (adjacent a)))
  rw [pow_succ' 2 s, Nat.mul_assoc]

theorem familySeed_prefix (m a : ℕ) :
    ∀ j < blockTime m, (CL7^[j] (familySeed m a))%2 = (CL7^[j] 71)%2 := by
  apply raw_parity_prefix
  have hc := bitsUsed_orbit m 0
  change bitsUsed m 4 + fastCount (0+m) = 2*m+fastCount 0 at hc
  simp only [Nat.zero_add,fastCount,Nat.add_zero] at hc
  have ht := time_identity m
  rw [← fastCount_eq_shortCount] at ht
  unfold familySeed seedTail
  rw [expand4_shift,clMul_shift,Nat.xor_mod_two_pow]
  have hd : 2^(blockTime m) ∣ 2^(4*(bitsUsed m 4+1)) * clMul 18200 (expand4 (clMul 7 a)) :=
    (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right ..)
  rw [Nat.mod_eq_zero_of_dvd hd,xor_zero]

theorem familySeed_unbounded (m a B : ℕ) : ∃ t, B < CL7^[t] (familySeed m a) := by
  let p := bitsUsed m 4+2
  let z := 7 ^^^ (2^(p+2)*clMul 7 (adjacent a))
  have hz : modP z = (false,false) := by
    have he : z = clMul 7 (1 ^^^ (2^(p+2)*adjacent a)) := by
      rw [clMul_xor_right,clMul_pow_two,show clMul 7 1=7 by decide +kernel]
    rw [he,modP_clMul_seven]
  have ho : z%2=1 := by
    dsimp only [z]
    rw [mod_two_xor,pow_succ',Nat.mul_assoc,show 2*(2^(p+1)*clMul 7 (adjacent a))%2=0 by omega]
    decide
  have hnext : digitStep z = continuation m 4 (mixTail a) := by
    have he : 2^(p+2)*clMul 7 (adjacent a) = 4*(2^p*clMul 7 (adjacent a)) := by
      rw [pow_add]; ring
    dsimp only [z]
    rw [he,digitStep_split,ite_eq_right (by decide : 7%4≠0), clMul_pow_two]
    rw [show digitStep 7=4 by decide +kernel]
    rfl
  have hinj := no_parent_orbit hz ho
  have hi : Function.Injective (fun j : ℕ => digitStep^[j] (boundaryWord (pack (proj (familyState m a))))) := by
    intro i j he
    change digitStep^[i] _ = digitStep^[j] _ at he
    rw [family_word,← hnext,← Function.iterate_succ_apply,← Function.iterate_succ_apply] at he
    exact Nat.succ.inj (hinj he)
  obtain ⟨t,ht⟩ := lift_unbounded (familyState m a) hi B
  exact ⟨t+3,by rwa [Function.iterate_add_apply,family_reaches]⟩

private theorem elapsed_shorts (x : State × ℕ) (i : ℕ) :
    elapsed x i + 4*digitShorts i (boundaryWord (pack (proj x))) = 8*i := by
  have hsplit (n v : ℕ) : digitShorts (n+1) v =
      digitShorts n v + if (digitStep^[n] v)%4=0 then 1 else 0 := by
    induction n generalizing v with
    | zero => simp [digitShorts]; rfl
    | succ n ih =>
      rw [digitShorts,ih,digitShorts,Function.iterate_succ_apply]
      omega
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [elapsed,hsplit,← lift_boundary]
    have he := (boundary_fast_iff (pack (proj (step3^[i] x)))).trans (fast_test_proj _)
    rw [Nat.dvd_iff_mod_eq_zero] at he
    rcases step_length (step3^[i] x) with hh | hh
    · rw [ite_eq_left (he.mpr hh)]; omega
    · rw [ite_eq_right (fun hz => by have := he.mp hz; omega)]; omega

private theorem family_at_prefix (m a : ℕ) :
    CL7^[blockTime m] (familySeed m a) = lift (step3^[m] (familyState m a)) := by
  have he := elapsed_shorts (familyState m a) m
  rw [family_word] at he
  have hhist := continuation_history m 4 (mixTail a)
  have hs := shorts_of_history m _ _ (fun j hj => hhist j hj.le)
  have hcount := shorts_from_71 m 0
  change digitShorts m 4 + 0 = _ at hcount
  simp only [Nat.add_zero,Nat.zero_add] at hcount
  have ht := time_identity m
  rw [← fastCount_eq_shortCount] at ht
  rw [show blockTime m = elapsed (familyState m a) m + 3 by omega,
    Function.iterate_add_apply,family_reaches,lift_elapsed]

/-- Length in raw CL7 steps of the next 11t blocks after the common
prefix ending at block m. -/
def familyWindow (m t a : ℕ) := elapsed (step3^[m] (familyState m a)) (11*t)

private def windowShorts (m t a : ℕ) :=
  digitShorts (11*t) (digitStep^[m] (continuation m 4 (mixTail a)))

private theorem low_raw_window {m t a : ℕ}
    (h : 20*oddCount CL7 (CL7^[blockTime m] (familySeed m a)) (familyWindow m t a) <
      11*familyWindow m t a) : windowShorts m t a ≤ 2*t := by
  rw [family_at_prefix] at h
  let x := step3^[m] (familyState m a)
  have ht := elapsed_shorts x (11*t)
  change elapsed x (11*t) + 4*digitShorts (11*t)
    (boundaryWord (pack (proj (step3^[m] (familyState m a))))) = _ at ht
  rw [lift_boundary,family_word] at ht
  have ho := odds_elapsed x (11*t)
  have hoff : stateOffset x.1 ≤ 1 := by cases x.1 <;> decide
  change 20*oddCount CL7 (lift x) (elapsed x (11*t)) < 11*elapsed x (11*t) at h
  unfold windowShorts; omega

private theorem family_reindex (m n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ a b : ℕ, a%2^(2*n) = b%2^(2*n) → f a = f b) :
    cubeSum (2*n) (fun a => f (digitStep^[m] (continuation m 4 (mixTail a)))) =
    cubeSum (2*n) (fun a => f (digitStep^[m] (continuation m 4 a))) := by
  let k := 2*n
  let score := fun a => f (digitStep^[m] (continuation m 4 a))
  have hcomp (a b : ℕ) (hab : a%2^k=b%2^k) : score a = score b := by
    have he : ((clMul 7)^[m] a)%2^k = ((clMul 7)^[m] b)%2^k := by
      rw [← low_bits_eq,← seven_iter_xor]
      exact (pow_two_dvd_map _ (seven_iter_double m) (seven_iter_parity m) k _).mpr
        ((low_bits_eq k _ _).mpr hab)
    apply hf
    unfold continuation
    rw [digit_tail_transport m 4 2 a (by decide),digit_tail_transport m 4 2 b (by decide),
      Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,Nat.ModEq.mul_left (2^2) he]
  have hs := cube_permute k 0 mixTail
    (fun a b => by simp only [mixTail,adjacent_xor,seven_iter_xor])
    (fun a => by simp only [mixTail,adjacent_double,seven_iter_double])
    (fun a => by simp only [mixTail,seven_iter_parity,adjacent_parity]) score hcomp
  simp only [zero_xor] at hs
  exact hs

private theorem family_tail_bound (m t slack : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a, P a → windowShorts m t a ≤ 2*t+slack) :
    4^t * ((Finset.range (2^(2*(11*t)))).filter P).card ≤
      (2^slack*12)*3^t*4^(11*t) := by
  let n := 11*t
  let k := 2*n
  let score := fun a => if digitShorts n (digitStep^[m] (continuation m 4 a)) ≤ 2*t+slack then 1 else 0
  have hs : cubeSum k (fun a => score (mixTail a)) = cubeSum k score := by
    apply family_reindex m n (fun v => if digitShorts n v ≤ 2*t+slack then 1 else 0)
    intro a b hab
    rw [shorts_mod le_rfl hab]
  have hcard : cubeSum k score = thinCompletions m t slack := by
    unfold cubeSum thinCompletions
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  refine (Nat.mul_le_mul_left (4^t) ?_).trans (thin_completion_bound m t slack)
  rw [← hcard,← hs,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a _
  dsimp only [score]
  split_ifs with h hs' hs' <;> first | omega | exact (hs' (hP a h)).elim

/-- The same bound for distinct unbounded starts sharing the prefix of 71. -/
theorem family_low_density_bound (m t : ℕ) :
    let bad := (Finset.range (2^(2*(11*t)))).filter fun a =>
      20*oddCount CL7 (CL7^[blockTime m] (familySeed m a)) (familyWindow m t a) <
        11*familyWindow m t a
    4^t * bad.card ≤ 12*3^t*4^(11*t) := by
  exact family_tail_bound m t 0 _ (fun _ h => low_raw_window h)

/-- Test every prefix in eleven blocks. Parameter zero gives 71. -/
def badGroup (t a : ℕ) : Prop :=
  ∃ j : Fin 11, ∃ r : Fin 8,
    let i := 11*t+j.val
    let x := familyState 0 a
    let k := 3+elapsed x i+r.val
    r.val < step3Steps (step3^[i] x) ∧ 20*oddCount CL7 (familySeed 0 a) k < 11*k

private instance (t a : ℕ) : Decidable (badGroup t a) := by unfold badGroup; infer_instance

private theorem digitShorts_mono (n j v : ℕ) : digitShorts n v ≤ digitShorts (n+j) v := by
  induction n generalizing v with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_add,digitShorts,digitShorts]
    exact Nat.add_le_add_left (ih _) _

private theorem partial_surplus (s : State) (a j : ℕ) (hj : j < step3Steps (s,a)) :
    j ≤ 1+2*stateOffset s+2*oddCount CL7 (lift (s,a)) j := by
  have hj8 : j<8 := by have := step_length (s,a); omega
  rw [lift_local_count s a j hj8.le]
  let d : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  have hl : step3Steps (s,a) = step3Steps (s,d.val) := by
    dsimp only [d]; cases s <;> simp [step3Steps, Nat.mod_mod_of_dvd]
  have hc (u : State) (b : Fin 4) : ∀ t : Fin 8, t.val < step3Steps (u,b.val) →
      t.val ≤ 1+2*stateOffset u+2*oddCount CL7 (lift (u,b.val)) t.val := by
    cases u <;> revert b <;> decide +kernel
  exact hc s d ⟨j,hj8⟩ (hl ▸ hj)

private theorem bad_group_implies_thin {t a : ℕ} (h : badGroup t a) :
    windowShorts 0 t a ≤ 2*t+2 := by
  obtain ⟨j,r,hrange,hh⟩ := h
  let x := familyState 0 a
  let i := 11*t+j.val
  let v := boundaryWord (pack (proj x))
  change 20*oddCount CL7 (familySeed 0 a) (3+elapsed x i+r.val) < 11*(3+elapsed x i+r.val) at hh
  rw [count_add,count_add,family_reaches] at hh
  have hthree : oddCount CL7 (familySeed 0 a) 3=2 :=
    (affine_count 3 (71,18200) (expand4 (seedTail 0 a)) (by decide +kernel)).trans (by decide +kernel)
  have ht : elapsed x i + 4*digitShorts i v = 8*i := elapsed_shorts x i
  have ho := odds_elapsed x i
  have hz : stateOffset x.1=0 := rfl
  have hmono : digitShorts (11*t) v ≤ digitShorts i v := digitShorts_mono _ j.val _
  have hv : v = continuation 0 4 (mixTail a) := family_word 0 a
  change digitShorts (11*t) (continuation 0 4 (mixTail a)) ≤ _
  rw [← hv]
  have hj := j.isLt
  have hr := r.isLt
  have hstart : CL7^[3+elapsed x i] (familySeed 0 a) = lift (step3^[i] x) := by
    rw [Nat.add_comm,Function.iterate_add_apply,family_reaches]
    exact lift_elapsed x i
  have hphase := partial_surplus (step3^[i] x).1 (step3^[i] x).2 r.val hrange
  change r.val ≤ 1+2*stateOffset (step3^[i] x).1 + 2*oddCount CL7 (lift (step3^[i] x)) r.val at hphase
  rw [hstart] at hh
  change 20*(oddCount CL7 (familySeed 0 a) 3 + oddCount CL7 (lift x) (elapsed x i) + _) < _ at hh
  dsimp only [i] at *; omega

/-- The fraction of parameters witnessing *any* raw 55% failure inside
group t is at most 48*(3/4)^t. -/
theorem bad_group_bound (t : ℕ) :
    4^t*((Finset.range (4^(11*t))).filter (badGroup t)).card ≤ 48*3^t*4^(11*t) := by
  conv_lhs => rw [show (4:ℕ)^(11*t) = 2^(2*(11*t)) by rw [pow_mul (2:ℕ) 2 (11*t)]; rfl]
  exact family_tail_bound 0 t 2 _ (fun _ h => bad_group_implies_thin h)

/-- S0102 asks whether the distinguished parameter 0 eventually avoids
the exponentially small sets in bad_group_bound. -/
theorem density_iff_zero_avoids_bad_groups :
    Collatz.S.S0102 ↔ ∃ T : ℕ, ∀ t ≥ T, ¬ badGroup t 0 := by
  have hx : familyState 0 0 = (.s0,1) := by
    simp [familyState,seedTail,clMul_zero_right]
  have ht (i : ℕ) : 3+elapsed (.s0,1) i = blockTime i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [elapsed,blockTime,← Nat.add_assoc,ih]; rfl
  have hl (i : ℕ) : i ≤ blockTime i := by
    have h := elapsed_bounds (.s0,1) i
    rw [← ht]; omega
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,fun t hT hh => ?_⟩
    obtain ⟨j,r,_,h⟩ := hh
    simp only [hx,ht,familySeed_zero] at h
    have hb := hl (11*t+j.val)
    exact (not_lt.mpr (hK _ (by omega))) h
  · rintro ⟨T,hT⟩
    refine ⟨blockTime (11*T),fun k hk => ?_⟩
    obtain ⟨i,hi,hj⟩ := locate_block ((blockTime_mono (Nat.zero_le _)).trans hk)
    have hge : 11*T ≤ i := by
      by_contra! hp
      exact (not_lt.mpr ((blockTime_mono (Nat.succ_le_of_lt hp)).trans hk)) hj
    rw [blockTime] at hj
    have hs := step_length (blockState i)
    by_contra! hfail
    apply hT (i/11) (by omega)
    refine ⟨⟨i%11,by omega⟩,⟨k-blockTime i,by omega⟩,?_⟩
    simp only [hx,ht,familySeed_zero,show 11*(i/11)+i%11=i by omega]
    change k-blockTime i < step3Steps (blockState i) ∧ _
    rw [show blockTime i+(k-blockTime i)=k by omega]
    exact ⟨by omega,hfail⟩

/-! Exact joint law of waiting times in the finite cylinders. -/

/-- Test a prescribed list of short and long blocks, starting at a boundary word. -/
def matchesFlags : List Bool → ℕ → Bool
  | [], _ => true
  | b::l, v => (decide (v%4=0) == b) && matchesFlags l (digitStep v)

/-- Indicator of a finite block pattern. -/
def flagValue (l : List Bool) (v : ℕ) : ℕ := if matchesFlags l v then 1 else 0

private theorem flags_mod (l : List Bool) (a b : ℕ)
    (hm : a%2^(2*l.length) = b%2^(2*l.length)) : flagValue l a = flagValue l b := by
  have hist (l : List Bool) (u v : ℕ)
      (h : ∀ j < l.length, (digitStep^[j] u)%4 = (digitStep^[j] v)%4) :
      matchesFlags l u = matchesFlags l v := by
    induction l generalizing u v with
    | nil => rfl
    | cons c l ih =>
      have h₀ := h 0 (by simp)
      change u%4=v%4 at h₀
      simp only [matchesFlags,h₀]
      rw [ih (digitStep u) (digitStep v) (fun j hj => ?_)]
      simpa only [← Function.iterate_succ_apply] using h (j+1) (by simpa using hj)
  cases l with
  | nil => rfl
  | cons c l =>
    have hb := shorts_cost l.length a
    have hp := (digit_prefix_iff l.length a b).mpr (Nat.ModEq.of_dvd
      (Nat.pow_dvd_pow 2 (by simp only [List.length_cons]; omega :
        bitsUsed l.length a + 2 ≤ 2*(c::l).length)) hm)
    unfold flagValue
    rw [hist _ _ _ (fun j hj => hp j (by simpa using hj))]

private def flagMass : Bool → List Bool → ℕ
  | _, [] => 1
  | b, c::l => (if b then 2 else if c then 1 else 3) * flagMass c l

private theorem flagSum (b : Bool) (l : List Bool) (d : ℕ) (hd : d < 4) :
    blockSum (b::l).length d (flagValue (b::l)) =
      if decide (d%4=0) = b then 4*flagMass b l else 0 := by
  have hstep (a : ℕ) : flagValue (b::l) (4*a+d) =
      if decide (d%4=0) = b then flagValue l (digitStep (4*a+d)) else 0 := by
    have hm : (4*a+d)%4=d%4 := by omega
    simp only [flagValue,matchesFlags,hm]
    by_cases h : decide (d%4=0) = b <;> simp [h]
  by_cases h : decide (d%4=0) = b
  · rw [ite_eq_left h]
    have he : blockSum (b::l).length d (flagValue (b::l)) =
        blockSum (l.length+1) d (fun v => flagValue l (digitStep v)) := by
      unfold blockSum
      simp_rw [hstep,ite_eq_left h]; rfl
    rw [he]; clear hstep he
    induction l generalizing b d with
    | nil => simp [blockSum,cubeSum,flagValue,matchesFlags,flagMass]
    | cons c l ih =>
      have hrec (j : ℕ) (hj : j < 4) : blockSum (c::l).length j (flagValue (c::l)) =
          if decide (j%4=0) = c then 4*flagMass c l else 0 := by
        by_cases hc : decide (j%4=0) = c
        · rw [ite_eq_left hc,← ih c j hj hc]
          unfold blockSum
          apply congrArg (cubeSum _)
          funext a
          have hm : (4*a+j)%4 = j%4 := by omega
          simp [flagValue,matchesFlags,hm,hc]
        · rw [ite_eq_right hc]
          unfold blockSum cubeSum
          apply Finset.sum_eq_zero
          intro a _
          have hm : (4*a+j)%4 = j%4 := by omega
          simp [flagValue,matchesFlags,hm,hc]
      by_cases hz : d=0
      · subst d
        rw [sum_step_zero _ _ (flags_mod _),hrec 0 (by decide),hrec 2 (by decide)]
        cases b <;> cases c <;> simp_all [flagMass] <;> omega
      · rw [sum_step_nonzero _ d (by omega) hd _ (flags_mod _),hrec 0 (by decide),
          hrec 1 (by decide),hrec 2 (by decide),hrec 3 (by decide)]
        have hd' : d%4 ≠ 0 := by omega
        cases b <;> cases c <;> simp_all [flagMass]
        omega
  · rw [ite_eq_right h]
    unfold blockSum cubeSum
    apply Finset.sum_eq_zero
    intro a _
    rw [hstep,ite_eq_right h]

/-- Encode each waiting time as the number of long blocks before the next short one. -/
def gapFlags : List ℕ → List Bool
  | [] => []
  | k::ks => List.replicate k false ++ true :: gapFlags ks

private theorem gapMass (ks : List ℕ) :
    flagMass true (gapFlags ks) = (ks.map fun k => 2*3^(k-1)).prod := by
  have hl (k : ℕ) (l : List Bool) :
      flagMass false (List.replicate k false ++ true::l) = 3^k * flagMass true l := by
    induction k with
    | zero => simp [flagMass]
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append,flagMass,ih,pow_succ']; simp [Nat.mul_assoc]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | zero => simp [gapFlags,flagMass,ih]
    | succ k =>
      simp only [gapFlags,List.replicate_succ,List.cons_append,flagMass,↓reduceIte,
        hl,ih,List.map_cons,List.prod_cons,Nat.add_sub_cancel]
      ring

/-- After any known short block of 71, prescribe k long blocks before
each successive short block. Over the finite completions the probabilities
factor, with a factor 2*3^(k-1)/4^(k+1) per wait (natural subtraction). -/
theorem return_pattern_mass (r : ℕ) (ks : List ℕ) :
    let m := hitTime r
    let l := true :: gapFlags ks
    (∑ a ∈ Finset.range (4^l.length), flagValue l
      (digitStep^[m] (continuation m 4 a))) = 4*(ks.map fun k => 2*3^(k-1)).prod := by
  let m := hitTime r
  let l := true :: gapFlags ks
  have hh := (hit_exact r).1
  have hfast := (prefix_fast_test m).mpr (hh ▸ (hitWord r).property)
  have hz := (boundary_fast_iff _).mpr hfast
  change 4 ∣ boundaryAt m at hz
  rw [Nat.dvd_iff_mod_eq_zero,boundary_orbit] at hz
  have ha := continuation_sum m l.length 4 (flagValue l) (flags_mod l)
  rw [hz] at ha
  change (∑ a ∈ Finset.range (4^l.length), flagValue l (digitStep^[m] (continuation m 4 a))) = _
  rw [show (4:ℕ)^l.length = 2^(2*l.length) by rw [pow_mul]; rfl]
  change cubeSum (2*l.length) _ = 4*(ks.map fun k => 2*3^(k-1)).prod
  rw [ha,flagSum true (gapFlags ks) 0 (by decide),ite_eq_left (by decide),gapMass]

/-- The same product counts actual natural starts shadowing 71 through this hit. -/
theorem family_return_pattern_mass (r : ℕ) (ks : List ℕ) :
    let m := hitTime r
    let l := true :: gapFlags ks
    (∑ a ∈ Finset.range (4^l.length), flagValue l
      (boundaryWord (pack (proj (step3^[m] (familyState m a)))))) =
      4*(ks.map fun k => 2*3^(k-1)).prod := by
  let m := hitTime r
  let l := true :: gapFlags ks
  have hp : (4:ℕ)^l.length = 2^(2*l.length) := by rw [pow_mul (2:ℕ) 2 l.length]; rfl
  have h := return_pattern_mass r ks
  change (∑ a ∈ Finset.range (4^l.length), flagValue l (digitStep^[m] (continuation m 4 a))) = _ at h
  change (∑ a ∈ Finset.range (4^l.length), flagValue l
    (boundaryWord (pack (proj (step3^[m] (familyState m a)))))) = _
  simp_rw [lift_boundary,family_word]
  rw [hp] at h ⊢
  exact (family_reindex m l.length (flagValue l) (flags_mod l)).trans h

private theorem bitsUsed_add (m n v : ℕ) :
    bitsUsed (m+n) v = bitsUsed m v + bitsUsed n (digitStep^[m] v) := by
  induction m generalizing v with
  | zero => simp [bitsUsed]
  | succ m ih =>
    rw [Nat.succ_add, bitsUsed, bitsUsed, ih, Function.iterate_succ_apply, Nat.add_assoc]

/-- Exactly which natural parameters continue to copy the fixed word for another n blocks. -/
theorem family_history_iff (m n a : ℕ) :
    (∀ j ≤ m+n, (digitStep^[j] 4)%4 =
      (digitStep^[j] (boundaryWord (pack (proj (familyState m a)))))%4) ↔
    2^(bitsUsed n (boundaryAt m)) ∣ a := by
  rw [family_word, digit_prefix_iff, ← low_bits_eq, continuation,
    ← S0018Aux.xor_assoc, S0018Aux.xor_self, zero_xor, bitsUsed_add, boundary_orbit,
    show bitsUsed m 4 + bitsUsed n (digitStep^[m] 4) + 2 =
      (bitsUsed m 4 + 2) + bitsUsed n (digitStep^[m] 4) by omega,
    pow_add, Nat.mul_dvd_mul_iff_left (by positivity)]
  exact pow_two_dvd_map mixTail
    (fun a => by simp only [mixTail, adjacent_double, seven_iter_double])
    (fun a => by simp only [mixTail, seven_iter_parity, adjacent_parity]) _ _

private theorem count_multiples (h s : ℕ) :
    ((Finset.range (2^h*2^s)).filter (fun a => 2^h ∣ a)).card = 2^s := by
  have he : (Finset.range (2^h*2^s)).filter (fun a => 2^h ∣ a) =
      (Finset.range (2^s)).image (fun a => 2^h*a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, k, rfl⟩
      exact ⟨k, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hk (by positivity), dvd_mul_right ..⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
    Finset.card_range]

/-- Each short block in the actual continuation doubles the number of exact
copies among the 4^n distinct natural starts. -/
theorem family_history_count (m n : ℕ) :
    ((Finset.range (4^n)).filter (fun a => ∀ j : Fin (m+n+1), (digitStep^[j.val] 4)%4 =
      (digitStep^[j.val] (boundaryWord (pack (proj (familyState m a)))))%4)).card =
    2^(digitShorts n (boundaryAt m)) := by
  have hf : ((Finset.range (4^n)).filter (fun a => ∀ j : Fin (m+n+1), (digitStep^[j.val] 4)%4 =
      (digitStep^[j.val] (boundaryWord (pack (proj (familyState m a)))))%4)) =
      (Finset.range (4^n)).filter (fun a => 2^(bitsUsed n (boundaryAt m)) ∣ a) := by
    apply Finset.filter_congr
    intro a _
    rw [← family_history_iff]
    exact ⟨fun h j hj => h ⟨j,by omega⟩, fun h j => h j.val (by have := j.isLt; omega)⟩
  have h := shorts_cost n (boundaryAt m)
  have he : (4:ℕ)^n = 2^(bitsUsed n (boundaryAt m)) * 2^(digitShorts n (boundaryAt m)) := by
    rw [← pow_add, show bitsUsed n (boundaryAt m) + digitShorts n (boundaryAt m) = 2*n by omega,
      pow_mul]
    rfl
  rw [hf,he,count_multiples]

/-- Even inside a block, each completed short contributes four to the surplus. -/
theorem prefix_surplus_ge_four_shorts (i j : ℕ) (hj : j < step3Steps (blockState i)) :
    blockTime i+j+4*fastCount i ≤ 2*oddCount CL7 71 (blockTime i+j) := by
  have hp := partial_surplus (blockState i).1 (blockState i).2 j hj
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  rw [count_add,odd_identity,reaches_block]
  change j ≤ 1+2*stateOffset (blockState i).1 + 2*oddCount CL7 (lift (blockState i)) j at hp
  omega

/-! Linear traces and common phases for neighboring rank waits. -/

/-- Observing two zero bits for n consecutive linear steps determines exactly
the lowest 2n bits of the original word. -/
theorem linear_zero_trace_iff (n w : ℕ) :
    (∀ j < n, (linear^[j] w)%4 = 0) ↔ 2^(2*n) ∣ w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hs : (∀ j < n+1, (linear^[j] w)%4=0) ↔
        w%4=0 ∧ ∀ j < n, (linear^[j] (linear w))%4=0 := by
      constructor
      · intro h
        exact ⟨h 0 (by omega),fun j hj => Function.iterate_succ_apply linear j w ▸ h (j+1) (by omega)⟩
      · rintro ⟨h,k⟩ (_|j) hj
        · exact h
        · rw [Function.iterate_succ_apply]; exact k j (by omega)
    rw [hs,ih,show 2*(n+1)=2+2*n by omega,pow_add]
    by_cases h : w%4=0
    · obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero h
      rw [linear_four, pow_two_dvd_map (clMul 7) (clMul_two_mul_right 7) seven_same_parity,
        show (2:ℕ)^2=4 by decide, Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
      simp
    · exact iff_of_false (fun hh => h hh.1) (fun hh =>
        h (Nat.mod_eq_zero_of_dvd ((dvd_mul_right (2^2) _).trans hh)))

private def fourQuiet (w : ℕ) : Prop := ∀ d < 4, (w >>> d)%4 ≠ 3

private theorem low_shift_five (w d : ℕ) (hd : d≤3) :
    ((w%32) >>> d)%4 = (w >>> d)%4 := by
  interval_cases d <;> simp [Nat.shiftRight_eq_div_pow] <;> omega

private theorem low_linear_five (w : ℕ) : linear (w%32)%8 = linear w%8 := by
  have hs (d : ℕ) (hd : d≤2) : ((w%32) >>> d)%8 = (w >>> d)%8 := by
    interval_cases d <;> simp [Nat.shiftRight_eq_div_pow] <;> omega
  simp only [linear,jump,show (8:ℕ)=2^3 by decide,Nat.xor_mod_two_pow]
  simp only [Nat.reducePow,Nat.reduceAdd]
  rw [hs 1 (by decide),hs 2 (by decide),show w%32%8=w%8 by omega]

/-- In a five-bit window free of adjacent ones in two consecutive rows,
a one in the fourth position forces alternation. Once entered, either
alternating phase forces the other on the following row. -/
private theorem four_local (w : ℕ) (ha : fourQuiet w) (hb : fourQuiet (linear w))
    (entry : (w >>> 3)%2=1 ∨ w%8=2 ∨ w%8=5) : w%32=10 ∨ w%32=21 := by
  have hcert : ∀ a : Fin 32,
      (∀ d : Fin 4, (a.val >>> d.val)%4 ≠ 3) →
      (∀ d : Fin 2, (linear a.val >>> d.val)%4 ≠ 3) →
      ((a.val >>> 3)%2=1 ∨ a.val%8=2 ∨ a.val%8=5) → a.val=10 ∨ a.val=21 := by
    decide +kernel
  apply hcert ⟨w%32,Nat.mod_lt _ (by decide)⟩
  · intro d; dsimp only; rw [low_shift_five w _ (by have := d.isLt; omega)]; exact ha _ d.isLt
  · intro d
    have he := low_linear_five w
    have h := hb d.val (by have := d.isLt; omega)
    have hd : d.val=0 ∨ d.val=1 := by have := d.isLt; omega
    rcases hd with hd|hd <;> simp only [hd,Nat.shiftRight_eq_div_pow,Nat.reducePow] at * <;> omega
  · dsimp only
    simp only [Nat.shiftRight_eq_div_pow,Nat.reducePow] at entry ⊢
    omega

private theorem rank_period_budget (r j e : ℕ) (hw : r+j+2 ≤ 2^e) :
    hitTime (r+j) ≤ hitTime r+j*2^e := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ha := ((deep_mark_iff (r+j) _).mp rfl).1
    have hb : 2*(hitWord (r+j)).val+1 < 2^((r+j+2)+1) := by
      rw [pow_succ']; omega
    have hg := gap_le_period (hitWord (r+j)) e
      (hb.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r+j+2+1 ≤ 2^e)))
    have hi := ih (by omega)
    rw [Nat.add_succ,hitTime,Nat.succ_mul]; omega

private theorem project_hit (k d : ℕ) :
    (hitWord (k+1+d)).val >>> d =
    linear^[hitTime (k+1+d)-hitTime k] (2*(hitWord k).val+1) := by
  let n := k+1+d
  have hm : hitTime (k+1) ≤ hitTime n := hitTime_strict.monotone (by dsimp only [n]; omega)
  have ht := prefix_transport (hitTime (k+1)) (hitTime n-hitTime (k+1))
  rw [show hitTime (k+1)+(hitTime n-hitTime (k+1))=hitTime n by omega,
    (hit_exact n).1,(hit_exact n).2,(hit_exact (k+1)).1,(hit_exact (k+1)).2,
    show n-(k+1)=d by dsimp only [n]; omega] at ht
  change (hitWord n).val >>> d =
    linear^[hitTime n-hitTime (k+1)] (linear^[markGap (hitWord k)] (2*(hitWord k).val+1)) at ht
  rw [← Function.iterate_add_apply] at ht
  have hs : hitTime (k+1)=hitTime k+markGap (hitWord k) := rfl
  rwa [show hitTime n-hitTime (k+1)+markGap (hitWord k)=hitTime n-hitTime k by omega] at ht

private theorem period_mul_add {v e : ℕ} (hw : v<2^(2^e)) (k m : ℕ) :
    linear^[k*2^e+m] v = linear^[m] v := by
  have hh (a : ℕ) : linear^[a*2^e] v=v := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul,Function.iterate_add_apply,linear_period hw,ih]
  rw [Nat.add_comm,Function.iterate_add_apply,hh]

/-! The parity polynomial tests a whole raw word modulo x^length. -/

/-- Number of odd entries in a proposed word, in chronological order. -/
def parityWeight : List Bool → ℕ
  | [] => 0
  | b::l => parityWeight l + b.toNat

/-- The polynomial sum of x^i P^(number of later odd positions), over
the prescribed odd positions i, for P=1+x+x². -/
def parityTaps : List Bool → ℕ
  | [] => 0
  | false::l => 2*parityTaps l
  | true::l => (clMul 7)^[parityWeight l] 1 ^^^ (2*parityTaps l)

def rawWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, v => decide (v%2=1) :: rawWord n (CL7 v)

private theorem rawWord_length (n v : ℕ) : (rawWord n v).length=n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [rawWord,ih]

theorem rawWord_weight (n v : ℕ) : parityWeight (rawWord n v)=oddCount CL7 v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [rawWord,parityWeight,ih,show n+1=1+n by omega,count_add]
    have hp := Nat.mod_two_eq_zero_or_one v
    rcases hp with hp|hp <;> simp [hp,oddCount,Nat.add_comm]

private def parityStep (b : Bool) (v : ℕ) := if b then clMul 7 v ^^^ 1 else v

private theorem step_even_iff (b : Bool) (v : ℕ) :
    2 ∣ parityStep b v ↔ b=decide (v%2=1) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hp := Nat.mod_two_eq_zero_or_one v
  cases b <;> rcases hp with h|h <;> simp [parityStep,mod_two_xor,seven_same_parity,h]

private theorem step_halve (v : ℕ) :
    parityStep (decide (v%2=1)) v / 2 = CL7 v := by
  rcases Nat.mod_two_eq_zero_or_one v with h|h <;> simp [parityStep,CL7,h,clMul_seven]

private theorem taps_cons (b : Bool) (l : List Bool) (v : ℕ) :
    (clMul 7)^[parityWeight (b::l)] v ^^^ parityTaps (b::l) =
    (clMul 7)^[parityWeight l] (parityStep b v) ^^^ (2*parityTaps l) := by
  cases b
  · rfl
  · simp only [parityWeight,Bool.toNat_true,Function.iterate_succ_apply,
      parityTaps,parityStep,↓reduceIte,seven_iter_xor,S0018Aux.xor_assoc]

private theorem taps_parity (b : Bool) (l : List Bool) (v : ℕ) :
    2 ∣ ((clMul 7)^[parityWeight (b::l)] v ^^^ parityTaps (b::l)) ↔ b=decide (v%2=1) := by
  rw [taps_cons,← step_even_iff,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,
    mod_two_xor,seven_iter_parity]
  have := Nat.mod_two_eq_zero_or_one (parityStep b v)
  rcases this with h|h <;> simp [h]

/-- A proposed raw word is exactly the parity history from v iff its
polynomial agrees with P^weight v modulo x^length. -/
theorem parity_certificate_iff (l : List Bool) (v : ℕ) :
    l = rawWord l.length v ↔
    (clMul 7)^[parityWeight l] v % 2^l.length = parityTaps l % 2^l.length := by
  rw [← low_bits_eq]
  induction l generalizing v with
  | nil => simp [rawWord]
  | cons b l ih =>
    simp only [List.length_cons,rawWord,List.cons.injEq,pow_succ' 2 l.length]
    by_cases hb : b=decide (v%2=1)
    · obtain ⟨a,ha⟩ := (step_even_iff b v).mpr hb
      have hv : CL7 v=a := by rw [← step_halve,← hb,ha]; omega
      rw [taps_cons,ha,seven_iter_double,← two_mul_xor,
        Nat.mul_dvd_mul_iff_left (by decide : 0<2),hv,ih]
      simp [hb]
    · refine iff_of_false (fun h => hb h.1) (fun h => hb ((taps_parity b l v).mp ?_))
      exact (dvd_mul_right 2 _).trans h

private theorem parityWeight_append (a b : List Bool) :
    parityWeight (a++b) = parityWeight a + parityWeight b := by
  induction a with
  | nil => simp [parityWeight]
  | cons c a ih => simp only [List.cons_append,parityWeight,ih]; omega

/-- Compose two certificates by shifting the second polynomial. -/
theorem parityTaps_append (a b : List Bool) :
    parityTaps (a++b) =
    (clMul 7)^[parityWeight b] (parityTaps a) ^^^ (2^a.length*parityTaps b) := by
  induction a with
  | nil =>
    have hz : ∀ j, (clMul 7)^[j] 0=0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih,clMul_zero_right]
    simp [parityTaps,hz]
  | cons c a ih =>
    cases c
    · simp only [List.cons_append,parityTaps,ih,List.length_cons,pow_succ',
        seven_iter_double,two_mul_xor,Nat.mul_assoc]
    · simp only [List.cons_append,parityTaps,ih,List.length_cons,pow_succ',
        seven_iter_xor,seven_iter_double,two_mul_xor,Nat.mul_assoc,S0018Aux.xor_assoc]
      rw [parityWeight_append,Nat.add_comm (parityWeight a),Function.iterate_add_apply]

theorem density_iff_no_bad_certificate :
    Collatz.S.S0102 ↔ ∃ K : ℕ, ∀ l : List Bool, K ≤ l.length →
      20*parityWeight l < 11*l.length →
      (clMul 7)^[parityWeight l] 71 % 2^l.length ≠ parityTaps l % 2^l.length := by
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,fun l hlen hbad heq => ?_⟩
    have hw := congrArg parityWeight ((parity_certificate_iff l 71).mpr heq)
    rw [rawWord_weight] at hw
    have := hK l.length hlen; omega
  · rintro ⟨K,hK⟩
    refine ⟨K,fun k hk => ?_⟩
    by_contra! h
    let l := rawWord k 71
    have hl : l.length=k := rawWord_length k 71
    apply hK l (by omega) (by rw [hl]; exact (rawWord_weight k 71) ▸ h)
    apply (parity_certificate_iff l 71).mp; rw [hl]

private theorem upper_phase (s : State) (a j : ℕ) (hj : j < step3Steps (s,a)) :
    2*stateOffset s+2*oddCount CL7 (lift (s,a)) j ≤ j+4 := by
  have hj8 : j<8 := by have := step_length (s,a); omega
  rw [lift_local_count s a j hj8.le]
  let d : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  have hl : step3Steps (s,a) = step3Steps (s,d.val) := by
    dsimp only [d]; cases s <;> simp [step3Steps,Nat.mod_mod_of_dvd]
  have hc (u : State) (b : Fin 4) : ∀ t : Fin 8, t.val < step3Steps (u,b.val) →
      2*stateOffset u+2*oddCount CL7 (lift (u,b.val)) t.val ≤ t.val+4 := by
    cases u <;> revert b <;> decide +kernel
  exact hc s d ⟨j,hj8⟩ (hl ▸ hj)

private theorem surplus_at_block (i k : ℕ) (hi : blockTime i ≤ k) (hj : k<blockTime (i+1)) :
    k+4*fastCount i ≤ 2*oddCount CL7 71 k ∧
    2*oddCount CL7 71 k ≤ k+4*fastCount i+5 := by
  rw [blockTime] at hj
  let j := k-blockTime i
  have hstep : j<step3Steps (blockState i) := by dsimp [j]; omega
  have htime : blockTime i+j=k := by dsimp [j]; omega
  have hl := prefix_surplus_ge_four_shorts i j hstep
  rw [htime] at hl
  refine ⟨hl,?_⟩
  have hp := upper_phase (blockState i).1 (blockState i).2 j hstep
  change 2*stateOffset (blockState i).1+2*oddCount CL7 (lift (blockState i)) j ≤ j+4 at hp
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  rw [← htime,count_add,odd_identity,reaches_block]
  omega

/-- Over any interval beginning after the initial three steps, the number
of evens exceeds the number of odds by at most five. -/
theorem raw_surplus_drawdown {j k : ℕ} (hj : 3≤j) (hjk : j≤k) :
    2*oddCount CL7 71 j+k ≤ 2*oddCount CL7 71 k+j+5 := by
  obtain ⟨a,ha,hb⟩ := locate_block hj
  obtain ⟨b,hc,hd⟩ := locate_block (hj.trans hjk)
  have hle : a ≤ b := by
    by_contra! h
    have : blockTime (b+1) ≤ blockTime a := blockTime_mono (Nat.succ_le_of_lt h)
    omega
  have := (surplus_at_block a j ha hb).2
  have := (surplus_at_block b k hc hd).1
  have := fastCount_mono hle
  omega

/-- The bound five is attained between prefix lengths 21 and 30. -/
theorem raw_surplus_drawdown_sharp :
    2*oddCount CL7 71 21+30 = 2*oddCount CL7 71 30+21+5 := by decide +kernel

/-- A short certificate covers odd counts from m to 3m/2. -/
private theorem cover_by_certificate {l : List Bool} {m k : ℕ}
    (hm : parityWeight l=m) (hshort : 11*l.length+55 ≤ 19*m)
    (hcert : (clMul 7)^[m] 71 % 2^l.length = parityTaps l % 2^l.length)
    (hl : m ≤ oddCount CL7 71 k) (hh : 2*oddCount CL7 71 k ≤ 3*m) :
    11*k ≤ 20*oddCount CL7 71 k := by
  have heq := (parity_certificate_iff l 71).mpr (hm ▸ hcert)
  have ho := congrArg parityWeight heq
  rw [rawWord_weight,hm] at ho
  by_cases h : k ≤ l.length
  · omega
  have hinit : 3 ≤ l.length := by
    have hb (j : ℕ) : oddCount CL7 71 j ≤ j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [oddCount]; have := Nat.mod_lt (CL7^[j] 71) (by decide : 0<2); omega
    have := hb l.length; omega
  have := raw_surplus_drawdown hinit (by omega : l.length ≤ k)
  omega

private def seedTaps (v : ℕ) := v ^^^ (2^1*v) ^^^ (2^2*v) ^^^ (2^6*v)

private theorem seedTaps_iter (m : ℕ) :
    (clMul 7)^[m] 71 = seedTaps ((clMul 7)^[m] 1) := by
  conv_lhs => rw [show (71:ℕ)=seedTaps 1 by decide]
  simp only [seedTaps,seven_iter_xor,seven_iter_shift]

private theorem seedTaps_xor (u v : ℕ) :
    seedTaps (u ^^^ v) = seedTaps u ^^^ seedTaps v := by
  simp only [seedTaps,pow_mul_xor]
  ac_rfl

private theorem seedTaps_shift (t : ℕ) : seedTaps (2^t) = 2^t*71 := by
  conv_rhs => rw [show (71:ℕ)=seedTaps 1 by decide]
  simp only [seedTaps,pow_mul_xor,Nat.mul_one]
  ac_rfl

private theorem discard_high {h s a b : ℕ} (hs : h ≤ s) :
    (a ^^^ (2^s*b))%2^h = a%2^h := by
  rw [Nat.xor_mod_two_pow, Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hs).trans
    (dvd_mul_right ..)),xor_zero]

/-- Two finite certificates per scale suffice, using two and four shifted copies of 71. -/
theorem density_of_sparse_parity_certificates
    (h : ∃ E : ℕ, ∀ e ≥ E, let q := (2:ℕ)^e
      (∃ l : List Bool, parityWeight l=2*q ∧ 11*l.length+55 ≤ 19*(2*q) ∧
        parityTaps l % 2^l.length = (71 ^^^ (2^(2*q)*71)) % 2^l.length) ∧
      (∃ l : List Bool, parityWeight l=3*q ∧ 11*l.length+55 ≤ 19*(3*q) ∧
        parityTaps l % 2^l.length =
          (71 ^^^ (2^q*71) ^^^ (2^(3*q)*71) ^^^ (2^(5*q)*71)) % 2^l.length)) :
    Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  refine ⟨4*2^E+3,fun k hk => ?_⟩
  let m := oddCount CL7 71 k
  obtain ⟨i,hi,hj⟩ := locate_block (by omega : 3≤k)
  have hl := (surplus_at_block i k hi hj).1
  change k+4*fastCount i ≤ 2*m at hl
  let e := Nat.log 2 m-1
  let q := (2:ℕ)^e
  have hm : 2^(E+1) ≤ m := by rw [pow_succ']; omega
  have hlog := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : m ≠ 0)).mpr hm
  have he : E ≤ e := by dsimp [e]; omega
  have eqlog : Nat.log 2 m=e+1 := by dsimp [e]; omega
  have hp : 2^(e+1)=2*q := pow_succ' 2 e
  have hlow := Nat.pow_log_le_self 2 (by omega : m≠0)
  have hhigh := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  rw [eqlog,hp] at hlow
  rw [eqlog,pow_succ' 2 (e+1),hp] at hhigh
  obtain ⟨hw₂,hw₃⟩ := hE e he
  by_cases hcase : m<3*q
  · obtain ⟨l,hwt,hlen,hw⟩ := hw₂
    apply cover_by_certificate hwt hlen _ hlow (by change 2*m≤_; omega)
    rw [← hp,seven_iter_pow_two,hp,discard_high (by omega : l.length≤2*(2*q))]
    exact hw.symm
  · obtain ⟨l,hwt,hlen,hw⟩ := hw₃
    apply cover_by_certificate hwt hlen _ (by change _≤m; omega) (by change 2*m≤_; omega)
    rw [seedTaps_iter,seven_iter_three_pow_two]
    simp only [seedTaps_xor,seedTaps_shift,show seedTaps 1=71 by decide]
    rw [discard_high (by omega : l.length≤6*q)]
    exact hw.symm

/-! Cancel the lowest monomial after every multiplication by P. Its
position records the time of the next odd raw entry exactly. -/

/-- Index of the lowest nonzero bit (zero by convention for the zero word). -/
def lowIndex (v : ℕ) : ℕ :=
  if h : v=0 ∨ v%2=1 then 0 else lowIndex (v/2)+1
termination_by v
decreasing_by apply Nat.div_lt_self <;> omega

private theorem lowIndex_shift (s v : ℕ) (hv : v ≠ 0) :
    lowIndex (2^s*v)=s+lowIndex v := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',Nat.mul_assoc,lowIndex,
      dite_eq_right (show ¬(2*(2^s*v)=0 ∨ 2*(2^s*v)%2=1) by
        have : 0<2^s*v := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hv); omega),
      show 2*(2^s*v)/2=2^s*v by omega,ih]
    omega

/-- Multiply by 1+x+x² and cancel the single lowest monomial. -/
def cancelLowest (v : ℕ) := clMul 7 v ^^^ 2^(lowIndex v)

private theorem nonzero_raw (k : ℕ) : CL7^[k] 71 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let v := CL7^[k] 71
    change CL7 v ≠ 0
    change v ≠ 0 at ih
    unfold CL7
    split <;> rename_i h
    · omega
    · rw [← clMul_seven]
      have hn : clMul 7 v ^^^ 1 ≠ 0 := by
        intro hz
        have hm := modP_clMul_seven v
        rw [xor_eq_zero_iff.mp hz] at hm
        rw [modP_one] at hm; contradiction
      have hp := seven_same_parity v
      have he : (clMul 7 v ^^^ 1)%2=0 := by rw [mod_two_xor]; split_ifs <;> omega
      omega

/-- Even steps leave the residual polynomial unchanged. -/
theorem cancellation_orbit (k : ℕ) :
    cancelLowest^[oddCount CL7 71 k] 71 = 2^k*CL7^[k] 71 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let v := CL7^[k] 71
    have hv := nonzero_raw k
    change cancelLowest^[oddCount CL7 71 k] 71=2^k*v at ih
    rw [oddCount,Function.iterate_succ_apply' CL7,pow_succ]
    change cancelLowest^[oddCount CL7 71 k+v%2] 71 = 2^k*2*CL7 v
    rcases Nat.mod_two_eq_zero_or_one v with he|ho
    · rw [he,Nat.add_zero,ih,CL7,ite_eq_left he,Nat.mul_assoc,
        show 2*(v/2)=v by omega]
    · have hlo : lowIndex v=0 := by rw [lowIndex,dite_eq_left (Or.inr ho)]
      have hp : (clMul 7 v ^^^ 1)%2=0 := by rw [mod_two_xor,seven_same_parity,ho]; decide
      rw [ho,Function.iterate_succ_apply',ih,cancelLowest,clMul_pow_two,
        lowIndex_shift k v hv,hlo,Nat.add_zero,CL7,ite_eq_right (by omega),← clMul_seven,Nat.mul_assoc,
        show 2*((clMul 7 v ^^^ 1)/2)=clMul 7 v ^^^ 1 by omega,pow_mul_xor,Nat.mul_one]

private theorem odd_rank_exists (m : ℕ) :
    ∃ k ≥ m, oddCount CL7 71 k=m ∧ (CL7^[k] 71)%2=1 := by
  let n := 2*m+4
  obtain ⟨i,hi,hj⟩ := locate_block (show 3≤n by dsimp [n]; omega)
  have hb := (surplus_at_block i n hi hj).1
  have hex : ∃ k, m<oddCount CL7 71 (k+1) := ⟨n-1,by
    have hn : 0<n := by dsimp only [n]; omega
    rw [show n-1+1=n by omega]
    have he : n=2*m+4 := rfl
    omega⟩
  let k := Nat.find hex
  have h₁ : m<oddCount CL7 71 k+(CL7^[k] 71)%2 := Nat.find_spec hex
  have h₂ : oddCount CL7 71 k≤m := by
    by_cases hz : k=0
    · rw [hz]; exact Nat.zero_le _
    · have hh := Nat.find_min hex (show k-1<Nat.find hex by change k-1<k; omega)
      rwa [show k-1+1=k by omega,not_lt] at hh
  have h₃ (j : ℕ) : oddCount CL7 71 j≤j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [oddCount]; have := Nat.mod_lt (CL7^[j] 71) (by decide : 0<2); omega
  have h₄ := h₃ k
  have := Nat.mod_two_eq_zero_or_one (CL7^[k] 71)
  exact ⟨k,by omega,by omega,by omega⟩

/-- The index of the lowest remaining bit is the precise location of the
odd entry with zero-based index m. -/
theorem lowest_is_odd_time (m : ℕ) :
    let k := lowIndex (cancelLowest^[m] 71)
    m≤k ∧ oddCount CL7 71 k=m ∧ (CL7^[k] 71)%2=1 := by
  obtain ⟨k,hk,ho,hb⟩ := odd_rank_exists m
  have h := cancellation_orbit k
  rw [ho] at h
  have hz : lowIndex (CL7^[k] 71)=0 := by rw [lowIndex,dite_eq_left (Or.inr hb)]
  dsimp only
  rw [h,lowIndex_shift k _ (nonzero_raw k),hz,Nat.add_zero]
  exact ⟨hk,ho,hb⟩

/-- Exact density criterion via polynomial cancellation alone. -/
theorem density_iff_lowest_bit :
    Collatz.S.S0102 ↔ ∃ M : ℕ, ∀ m ≥ M, 11*lowIndex (cancelLowest^[m] 71) ≤ 20*m := by
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,fun m hm => ?_⟩
    obtain ⟨hk,ho,_⟩ := lowest_is_odd_time m
    simpa only [ho] using hK _ (hm.trans hk)
  · rintro ⟨M,hM⟩
    refine ⟨2*M+3,fun k hk => ?_⟩
    obtain ⟨i,hi,hj⟩ := locate_block (show 3≤k by omega)
    have h := (surplus_at_block i k hi hj).1
    have hclock := hM (oddCount CL7 71 k) (by omega)
    rw [cancellation_orbit,lowIndex_shift k _ (nonzero_raw k)] at hclock
    omega

/-- Use the lowest surviving bit at two sparse odd ranks. -/
theorem density_of_sparse_low_bits
    (h : ∃ E : ℕ, ∀ e ≥ E, let q := (2:ℕ)^e
      11*lowIndex (cancelLowest^[2*q] 71)+55 ≤ 19*(2*q) ∧
      11*lowIndex (cancelLowest^[3*q] 71)+55 ≤ 19*(3*q)) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  apply density_of_sparse_parity_certificates
  refine ⟨E,fun e he => ?_⟩
  let q := (2:ℕ)^e
  have make (m : ℕ) (ht : 11*lowIndex (cancelLowest^[m] 71)+55 ≤ 19*m) :
      ∃ l : List Bool, parityWeight l=m ∧ 11*l.length+55 ≤ 19*m ∧
      parityTaps l % 2^l.length = (clMul 7)^[m] 71 % 2^l.length := by
    let k := lowIndex (cancelLowest^[m] 71)
    let l := rawWord k 71
    have hl : l.length=k := rawWord_length k 71
    have ho : parityWeight l=m := (rawWord_weight k 71).trans (lowest_is_odd_time m).2.1
    refine ⟨l,ho,by rwa [hl],?_⟩
    rw [← ho]
    exact ((parity_certificate_iff l 71).mp (by rw [hl])).symm
  obtain ⟨h₂,h₃⟩ := hE e he
  constructor
  · obtain ⟨l,hm,hl,hmask⟩ := make (2*q) h₂
    refine ⟨l,hm,hl,?_⟩
    have hp : 2^(e+1)=2*q := pow_succ' 2 e
    rw [← hp,seven_iter_pow_two,hp,discard_high (by omega : l.length ≤ 2*(2*q))] at hmask
    exact hmask
  · obtain ⟨l,hm,hl,hmask⟩ := make (3*q) h₃
    refine ⟨l,hm,hl,?_⟩
    rw [seedTaps_iter,seven_iter_three_pow_two] at hmask
    simp only [seedTaps_xor,seedTaps_shift,show seedTaps 1=71 by decide] at hmask
    rwa [discard_high (by omega : l.length≤6*q)] at hmask

private theorem raw_count_interval {a b : ℕ} (hab : a≤b) :
    oddCount CL7 71 a ≤ oddCount CL7 71 b ∧
    oddCount CL7 71 b+a ≤ oddCount CL7 71 a+b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,oddCount]
    have := Nat.mod_lt (CL7^[a+d] 71) (by decide : 0<2)
    omega

/-- One checkpoint per doubling controls drawdown and the remaining odd counts. -/
theorem density_of_dyadic_prefixes
    (h : ∃ E : ℕ, ∀ e ≥ E, ∃ j : ℕ, oddCount CL7 71 j=2^e ∧
      13*j+65 ≤ 22*2^e) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  refine ⟨2*2^E+3,fun k hk => ?_⟩
  let m := oddCount CL7 71 k
  obtain ⟨i,hi,hj⟩ := locate_block (show 3≤k by omega)
  have hl := (surplus_at_block i k hi hj).1
  change k+4*fastCount i ≤ 2*m at hl
  have hm : 2^E ≤ m := by omega
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^E) hm)
  let e := Nat.log 2 m
  let q := (2:ℕ)^e
  have he : E≤e := (Nat.le_log_iff_pow_le (by decide : 1<2) hm0).mpr hm
  have hlo : q≤m := Nat.pow_log_le_self 2 hm0
  have hp : 2^(e+1) = 2*q := pow_succ' 2 e
  have hhi : m<2*q := hp ▸ Nat.lt_pow_succ_log_self (by decide : 1<2) m
  obtain ⟨a,ha,hfast⟩ := hE e he
  obtain ⟨b,hb,hnext⟩ := hE (e+1) (by omega)
  change oddCount CL7 71 a=q at ha
  change 13*a+65≤22*q at hfast
  rw [hp] at hb hnext
  have hkb : k≤b := by
    by_contra! hlt
    have hh := (raw_count_interval hlt.le).1
    change oddCount CL7 71 b ≤ m at hh
    omega
  have hr := (raw_count_interval hkb).2
  change oddCount CL7 71 b+k ≤ m+b at hr
  change 11*k ≤ 20*m
  by_cases hak : a≤k
  · have hh := (raw_count_interval (Nat.zero_le a)).2
    change oddCount CL7 71 a+0 ≤ 0+a at hh
    have hd := raw_surplus_drawdown (by omega : 3≤a) hak
    change 2*oddCount CL7 71 a+k ≤ 2*m+a+5 at hd
    by_cases hcut : 13*m≤22*q <;> omega
  · omega

/-- At a power-of-two odd rank q, the only target monomials below
the required width come from 71 and its q-bit shift. -/
theorem density_of_dyadic_certificates
    (h : ∃ E : ℕ, ∀ e ≥ E, let q := (2:ℕ)^e
      ∃ l : List Bool, parityWeight l=q ∧ 13*l.length+65 ≤ 22*q ∧
      parityTaps l % 2^l.length = (71 ^^^ (2^q*71)) % 2^l.length) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  apply density_of_dyadic_prefixes
  refine ⟨E,fun e he => ?_⟩
  obtain ⟨l,hw,hs,hmask⟩ := hE e he
  have hc := (parity_certificate_iff l 71).mpr (by
    rw [hw,seven_iter_pow_two,discard_high (by omega : l.length≤2*2^e)]
    exact hmask.symm)
  exact ⟨l.length, (rawWord_weight l.length 71).symm.trans ((congrArg parityWeight hc).symm.trans hw), hs⟩

/-- The same dyadic criterion with the prefix supplied by the
lowest-bit clock itself, with no existential choice of a parity word. -/
theorem density_of_dyadic_low_bits
    (h : ∃ E : ℕ, ∀ e ≥ E, let q := (2:ℕ)^e
      13*lowIndex (cancelLowest^[q] 71)+65 ≤ 22*q) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  exact density_of_dyadic_prefixes ⟨E,fun e he =>
    ⟨_,(lowest_is_odd_time (2^e)).2.1,hE e he⟩⟩

/-- The elapsed raw time at odd rank 4n is at least two steps short of
the nth completed block. -/
theorem low_bit_block_time (n : ℕ) :
    lowIndex (cancelLowest^[4*n] 71)+4*fastCount n ≤ 8*n+1 := by
  let t := lowIndex (cancelLowest^[4*n] 71)
  have ho : oddCount CL7 71 t=4*n := (lowest_is_odd_time (4*n)).2.1
  have hb := odd_identity n
  have hle : t ≤ blockTime n := by
    by_contra! h
    have := (raw_count_interval h.le).1
    omega
  have hr := (raw_count_interval hle).2
  have ht := time_identity n
  rw [← fastCount_eq_shortCount] at ht
  change t+4*fastCount n ≤ 8*n+1
  omega

theorem low_bit_from_short_count (n : ℕ) (hf : 4*n+20 ≤ 13*fastCount n) :
    13*lowIndex (cancelLowest^[4*n] 71)+65 ≤ 22*(4*n) := by
  have := low_bit_block_time n
  omega

/-- Certified block counts give the clock test for dyadic ranks 128 through 32768. -/
theorem initial_dyadic_low_bits (e : ℕ) (hl : 7≤e) (hu : e≤15) :
    13*lowIndex (cancelLowest^[2^e] 71)+65 ≤ 22*2^e := by
  let n := (2:ℕ)^(e-2)
  have hq : (2:ℕ)^e=4*n := by
    dsimp only [n]
    conv_lhs => rw [show e=2+(e-2) by omega,pow_add]
    rfl
  have hf := initial_checkpoints (e-2) (by omega) (by omega)
  change 4*n+25 ≤ 13*fastCount n at hf
  rw [hq]
  exact low_bit_from_short_count n (by omega)

/-- Zero-based time of the odd symbol with index 2^e. -/
def dyadicOddTime (e : ℕ) := lowIndex (cancelLowest^[2^e] 71)

/-- A sublinear allowance for the positive error in doubling the odd
clock suffices. In the three doublings starting at q=32768*8^b the
common allowance is 512*4^b. The initial reserve comes from block 8192. -/
theorem density_of_dyadic_drift
    (h : ∀ b r : ℕ, r<3 → let e := 15+3*b+r
      dyadicOddTime (e+1) ≤ 2*dyadicOddTime e+512*4^b) : Collatz.S.S0102 := by
  have reserve (b : ℕ) : let e := 15+3*b
      13*dyadicOddTime e+23*(512*4^b)+65 ≤ 22*2^e := by
    induction b with
    | zero =>
      have ht := low_bit_block_time 8192
      simp only [fast_count_8192] at ht
      have arithmetic (z : ℕ) (hz : z+4*2749 ≤ 8*8192+1) :
          13*z+23*512+65 ≤ 22*(4*8192) := by omega
      dsimp only
      simp only [Nat.mul_zero,Nat.add_zero,pow_zero,Nat.mul_one,dyadicOddTime,
        show (2:ℕ)^15=4*8192 by decide]
      exact arithmetic _ ht
    | succ b ih =>
      let e := 15+3*b
      have h₀ := h b 0 (by decide)
      have h₁ := h b 1 (by decide)
      have h₂ := h b 2 (by decide)
      change dyadicOddTime (e+1) ≤ 2*dyadicOddTime e+512*4^b at h₀
      change dyadicOddTime (e+2) ≤ 2*dyadicOddTime (e+1)+512*4^b at h₁
      change dyadicOddTime (e+3) ≤ 2*dyadicOddTime (e+2)+512*4^b at h₂
      change 13*dyadicOddTime e+23*(512*4^b)+65 ≤ 22*2^e at ih
      dsimp only
      rw [show 15+3*(b+1)=e+3 by dsimp [e]; omega,pow_succ' 4 b,pow_add 2 e 3]
      omega
  apply density_of_dyadic_low_bits
  refine ⟨15,fun e he => ?_⟩
  let b := (e-15)/3
  let a := 15+3*b
  have hh := reserve b
  change 13*dyadicOddTime a+23*(512*4^b)+65 ≤ 22*2^a at hh
  have h₀ := h b 0 (by decide)
  have h₁ := h b 1 (by decide)
  change dyadicOddTime (a+1) ≤ 2*dyadicOddTime a+512*4^b at h₀
  change dyadicOddTime (a+2) ≤ 2*dyadicOddTime (a+1)+512*4^b at h₁
  change 13*dyadicOddTime e+65 ≤ 22*2^e
  rcases (show e=a ∨ e=a+1 ∨ e=a+2 by dsimp [a,b]; omega) with h|h|h
  · rw [h]; omega
  · rw [h,pow_succ' 2 a]; omega
  · rw [h,pow_add 2 a 2]; omega

/-- Two starts have the same first n parity symbols precisely when their
lowest n binary digits agree. -/
theorem rawWord_eq_iff_mod (n a b : ℕ) :
    rawWord n a = rawWord n b ↔ a % 2^n = b % 2^n := by
  let l := rawWord n a
  have hl : l.length=n := rawWord_length n a
  have cert (v : ℕ) : l = rawWord n v ↔
      (clMul 7)^[parityWeight l] v % 2^n = parityTaps l % 2^n := by
    simpa only [hl] using parity_certificate_iff l v
  have ha := (cert a).mp rfl
  change l=rawWord n b ↔ _
  rw [cert,← ha,← low_bits_eq,← seven_iter_xor,
    pow_two_dvd_map _ (seven_iter_double _) (seven_iter_parity _),low_bits_eq]
  exact eq_comm

private theorem raw_step_width {v n : ℕ} (hv : v<2^n) : CL7 v<2^(n+1) := by
  have hq : (2:ℕ)^(n+2)=4*2^n := by rw [pow_add]; ring
  have hx : v ^^^ (2*v) ^^^ (4*v) ^^^ 1 < 2^(n+2) := by
    apply Nat.xor_lt_two_pow
    · apply Nat.xor_lt_two_pow
      · apply Nat.xor_lt_two_pow <;> rw [hq] <;> omega
      · rw [hq]; omega
    · exact Nat.one_lt_two_pow (by omega)
  rw [hq] at hx
  rw [CL7,pow_succ']
  split <;> omega

private theorem no_raw_return (p : ℕ) (hp : 0<p) : CL7^[p] 71 ≠ 71 := by
  intro hc
  let B := (Finset.range p).sup (fun j => CL7^[j] 71)
  have bounded (k : ℕ) : CL7^[k] 71 ≤ B := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k<p
      · exact Finset.le_sup (s := Finset.range p) (f := fun j => CL7^[j] 71)
          (Finset.mem_range.mpr hk)
      · have he : CL7^[k-p] (CL7^[p] 71) = CL7^[k] 71 := by
          rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
        rw [← he,hc]
        exact ih (k-p) (by omega)
  obtain ⟨k,hk⟩ := Collatz.P.S0018 B
  exact (Nat.not_lt_of_ge (bounded k)) hk

/-- No nonempty raw parity prefix repeats immediately. -/
theorem no_doubled_raw_prefix (p : ℕ) (hp : 0<p) :
    rawWord p 71 ≠ rawWord p (CL7^[p] 71) := by
  by_cases hs : p<15
  · have hsmall : ∀ j : Fin 15, 0<j.val →
        rawWord j.val 71 ≠ rawWord j.val (CL7^[j.val] 71) := by decide +kernel
    exact hsmall ⟨p,hs⟩ hp
  · have hw (j : ℕ) : CL7^[15+j] 71 < 2^(15+j) := by
      induction j with
      | zero => decide +kernel
      | succ j ih =>
        rw [← Nat.add_assoc,Function.iterate_succ_apply']
        exact raw_step_width ih
    have ha : 71<2^p := lt_of_lt_of_le (by decide : 71<2^7)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤p))
    have hb := hw (p-15)
    rw [show 15+(p-15)=p by omega] at hb
    intro he
    have := (rawWord_eq_iff_mod p 71 _).mp he
    rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at this
    exact no_raw_return p hp this.symm

/-- Multiplication by (1+x²)(1+x⁴) after replacing x by x⁴. This is
the seed transformation for repeating each raw symbol four times. -/
def quadrupleSeed (v : ℕ) := clMul 85 (expand4 v)

private theorem quadruple_even (b : ℕ) : quadrupleSeed (2*b) = 16*quadrupleSeed b := by
  rw [quadrupleSeed,expand4_two_mul,show (16:ℕ)=2^4 by decide,clMul_shift]
  rfl

private theorem quadruple_odd (b : ℕ) : quadrupleSeed (1+2*b) = 85 ^^^ (16*quadrupleSeed b) := by
  rw [← one_xor_two_mul,quadrupleSeed,expand4_xor,clMul_xor_right,
    clMul_expand4_1,← quadrupleSeed,quadruple_even]

private theorem quadruple_step (v : ℕ) :
    CL7^[4] (quadrupleSeed v) = quadrupleSeed (CL7 v) := by
  let b := v/2
  have dbl (u : ℕ) : CL7 (2*u)=u := by rw [CL7,ite_eq_left (by omega)]; omega
  rcases Nat.mod_two_eq_zero_or_one v with h|h
  · rw [show v=2*b by dsimp [b]; omega,quadruple_even,dbl,
      show 16*quadrupleSeed b=2*(2*(2*(2*quadrupleSeed b))) by ring]
    simp [Function.iterate_succ_apply,dbl]
  · have hc : CL7 (1+2*b)=clMul 7 b ^^^ 3 := by
      rw [CL7,ite_eq_right (by omega),← clMul_seven,← one_xor_two_mul,clMul_xor_right,
        clMul_one_right,clMul_two_mul_right,S0018Aux.xor_right_comm,div_two_xor,
        show (7 ^^^ 1)/2=3 by decide,show 2*clMul 7 b/2=clMul 7 b by omega,
        S0018Aux.xor_comm]
    rw [show v=1+2*b by dsimp [b]; omega,hc]
    simpa only [quadrupleSeed,zero_xor] using
      transition_mod2 0 85 4 0 85 3 85 1360 1285 20485 b
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide)

/-- The parity at each of the four positions of group i is precisely
the parity at time i for the original seed. -/
theorem quadruple_parity (v i r : ℕ) (hr : r<4) :
    (CL7^[4*i+r] (quadrupleSeed v))%2 = (CL7^[i] v)%2 := by
  have atGroup (t : ℕ) : CL7^[4*t] (quadrupleSeed v) = quadrupleSeed (CL7^[t] v) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 4*(t+1)=4+4*t by omega,Function.iterate_add_apply,ih,quadruple_step,
        Function.iterate_succ_apply']
  rw [Nat.add_comm,Function.iterate_add_apply,atGroup]
  let u := CL7^[i] v
  change (CL7^[r] (quadrupleSeed u))%2 = u%2
  rcases Nat.mod_two_eq_zero_or_one u with h|h
  · have hmod : quadrupleSeed u%2^4=0%2^4 := by
      rw [show u=2*(u/2) by omega,quadruple_even]; omega
    rw [raw_parity_prefix 4 _ 0 hmod r hr,h]
    interval_cases r <;> decide
  · have hmod : quadrupleSeed u%2^4=85%2^4 := by
      conv_lhs => rw [show u=1+2*(u/2) by omega,quadruple_odd,Nat.xor_mod_two_pow,
        show (16*quadrupleSeed (u/2))%2^4=0 by omega,xor_zero]
    rw [raw_parity_prefix 4 _ 85 hmod r hr,h]
    interval_cases r <;> decide

/-- Eight evens in the fourfold expansion violate the sharp drawdown bound. -/
theorem quadruple_prefix_absent (j : ℕ) :
    rawWord 90 (CL7^[j] 71) ≠ rawWord 90 (quadrupleSeed 71) := by
  intro he
  have hmod := (rawWord_eq_iff_mod 90 _ _).mp he
  have heven (r : ℕ) (hr : r<6) : (CL7^[j+84+r] 71)%2=0 := by
    have hh : (CL7^[21+r/4] 71)%2=0 := by
      rcases (show r/4=0 ∨ r/4=1 by omega) with h|h <;> rw [h] <;> decide +kernel
    have ht : 4*(21+r/4)+r%4<90 := by omega
    rw [show j+84+r=(4*(21+r/4)+r%4)+j by omega,Function.iterate_add_apply,
      raw_parity_prefix 90 _ _ hmod _ ht,
      quadruple_parity 71 _ _ (Nat.mod_lt _ (by decide)),hh]
  have hc (r : ℕ) (hr : r≤6) : oddCount CL7 71 (j+84+r)=oddCount CL7 71 (j+84) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc,oddCount,heven r (by omega),Nat.add_zero,ih (by omega)]
  have hd := raw_surplus_drawdown (by omega : 3≤j+84) (by omega : j+84≤j+84+6)
  rw [hc 6 (by decide)] at hd
  omega

/-! Dyadic block transport. The first 2q+1 low bits determine all q
branch choices. Carry the remaining polynomial through a whole power-of-two
window with two shifts, regardless of the branch history. -/

private theorem split_low_bits (v h : ℕ) :
    v%2^h ^^^ (2^h*(v/2^h)) = v := by
  let z := v%2^h ^^^ (2^h*(v/2^h))
  have hp : 0<(2:ℕ)^h := by positivity
  have lo : z%2^h = v%2^h := by
    rw [show z=v%2^h ^^^ (2^h*(v/2^h)) by rfl,Nat.xor_mod_two_pow,
      Nat.mod_mod,Nat.mul_mod_right,xor_zero]
  have hi : z/2^h = v/2^h := by
    have hh := xor_shift_right (v%2^h) (2^h*(v/2^h)) h
    simpa only [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.mod_lt v hp),
      Nat.mul_div_cancel_left _ hp,zero_xor] using hh
  change z=v
  calc
    z = z%2^h+2^h*(z/2^h) := (Nat.mod_add_div ..).symm
    _ = v := by rw [lo,hi,Nat.mod_add_div]

private def widenChunk (q v : ℕ) (run : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let width := 2*q+1
  let (low,shorts) := run (v%2^width)
  let high := v >>> width
  let folded := high ^^^ (high <<< q) ^^^ (high <<< (2*q))
  (low ^^^ (folded <<< (shorts+1)), shorts)

private theorem widenChunk_spec (e v : ℕ) (run : ℕ → ℕ × ℕ)
    (hrun : ∀ a, run a = (digitStep^[2^e] a, digitShorts (2^e) a)) :
    widenChunk (2^e) v run = (digitStep^[2^e] v, digitShorts (2^e) v) := by
  let q := (2:ℕ)^e
  let width := 2*q+1
  let a := v%2^width
  let u := v/2^width
  let s := digitShorts q a+1
  have hc := shorts_cost q a
  have he : bitsUsed q a+s=width := by dsimp [s,width]; omega
  have ht := digit_tail_transport q a s u (by dsimp [s]; omega)
  have hv : a ^^^ (2^width*u)=v := split_low_bits v width
  rw [he,hv,seven_iter_pow_two] at ht
  have hs : digitShorts q a=digitShorts q v :=
    shorts_mod (k := width) (by dsimp [width]; omega) (Nat.mod_mod ..)
  simp only [widenChunk,hrun,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  apply Prod.ext
  · simpa only [q,a,width,u,s,Nat.mul_comm] using ht.symm
  · exact hs

private def smallChunk : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,v,c => (v,c)
  | n+1,v,c =>
    let d := v%4
    let a := v >>> 2
    let p := a ^^^ (a <<< 1) ^^^ (a <<< 2)
    if d=0 then smallChunk n (p <<< 1) (c+1)
    else smallChunk n (p ^^^ d) c

private theorem smallChunk_spec (n v c : ℕ) :
    smallChunk n v c = (digitStep^[n] v,c+digitShorts n v) := by
  induction n generalizing v c with
  | zero => simp [smallChunk,digitShorts]
  | succ n ih =>
    simp only [smallChunk,digitShorts,Function.iterate_succ_apply,digitStep,
      clMul_seven,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
      show (2:ℕ)^2=4 by decide,show (2:ℕ)^1=2 by decide]
    split <;> simp only [ih,Nat.mul_comm _ 2,Nat.mul_comm _ 4,Nat.zero_add]
    congr 1
    omega

/-- Evaluate 2^e consecutive digit blocks and count the short ones. -/
def dyadicBlocks : ℕ → ℕ → ℕ × ℕ
  | 0, v => (digitStep v, if v%4=0 then 1 else 0)
  | e+1, v =>
    if e<4 then smallChunk (2^(e+1)) v 0
    else
      let half := fun a => widenChunk (2^e) a (dyadicBlocks e)
      let (middle,left) := half v
      let (last,right) := half middle
      (last,left+right)

theorem dyadicBlocks_spec (e v : ℕ) :
    dyadicBlocks e v = (digitStep^[2^e] v, digitShorts (2^e) v) := by
  induction e generalizing v with
  | zero => simp [dyadicBlocks,digitShorts]
  | succ e ih =>
    let q := (2:ℕ)^e
    have h (a : ℕ) := widenChunk_spec e a _ ih
    by_cases he : e<4
    · simp only [dyadicBlocks,he,↓reduceIte,smallChunk_spec,Nat.zero_add]
    simp only [dyadicBlocks,he,↓reduceIte,h]
    have hp : (2:ℕ)^(e+1) = q+q := by dsimp [q]; rw [pow_succ']; omega
    rw [hp,Function.iterate_add_apply]
    have h₁ := shorts_cost q v
    have h₂ := shorts_cost q (digitStep^[q] v)
    have h₃ := shorts_cost (q+q) v
    rw [bitsUsed_add] at h₃
    refine Prod.ext rfl ?_
    change digitShorts q v+digitShorts q (digitStep^[q] v)=digitShorts (q+q) v
    omega

private theorem digitShorts_add (m n v : ℕ) :
    digitShorts (m+n) v=digitShorts m v+digitShorts n (digitStep^[m] v) := by
  have h₁ := shorts_cost m v
  have h₂ := shorts_cost n (digitStep^[m] v)
  have h₃ := shorts_cost (m+n) v
  rw [bitsUsed_add] at h₃
  omega

/-- Stop eight blocks before a dyadic endpoint, leaving a short raw
window in which to locate the exact odd symbol. -/
private def beforeEight : ℕ → ℕ → ℕ × ℕ
  | 0,v => (v,0)
  | e+1,v =>
    let (middle,left) := dyadicBlocks (e+3) v
    let (last,right) := beforeEight e middle
    (last,left+right)

private theorem beforeEight_spec (e v : ℕ) :
    let m := (2:ℕ)^(e+3)-8
    beforeEight e v = (digitStep^[m] v,digitShorts m v) := by
  induction e generalizing v with
  | zero => rfl
  | succ e ih =>
    let q := (2:ℕ)^(e+3)
    have hq : 8≤q := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤e+3 by omega)
    have hs : 2^(e+1+3)-8=q+(q-8) := by
      rw [show e+1+3=(e+3)+1 by omega,pow_succ']; change 2*q-8=_; omega
    dsimp only
    simp only [beforeEight,dyadicBlocks_spec,ih]
    rw [hs,digitShorts_add]
    rw [Nat.add_comm q (q-8),Function.iterate_add_apply]

private def snapshot (e : ℕ) : ℕ × ℕ :=
  let (v,f) := beforeEight e 4
  (v%131072,f)

private theorem snapshot_spec (e : ℕ) : let m := (2:ℕ)^(e+3)-8
    snapshot e=(boundaryAt m%131072,fastCount m) := by
  simp only [snapshot,beforeEight_spec,boundary_orbit]
  have hc := shorts_from_71 ((2:ℕ)^(e+3)-8) 0
  simpa only [show boundaryAt 0=4 by decide,show fastCount 0=0 by rfl,
    Nat.zero_add,Nat.add_zero] using congrArg (fun t => ((digitStep^[(2:ℕ)^(e+3)-8] 4)%131072,t)) hc

set_option maxRecDepth 2048 in
private theorem snapshot_10 : snapshot 10=(53288,2746) := by decide +kernel
set_option maxRecDepth 2048 in
private theorem snapshot_11 : snapshot 11=(115428,5445) := by decide +kernel
set_option maxRecDepth 2048 in
private theorem snapshot_12 : snapshot 12=(2640,10857) := by decide +kernel
set_option maxRecDepth 2048 in
private theorem snapshot_13 : snapshot 13=(88484,21778) := by decide +kernel

private theorem sampled_shorts (e m d f c : ℕ)
    (hm : (2:ℕ)^(e+3)-8=m) (hs : snapshot e=(d,f)) (hc : digitShorts 8 d=c) :
    fastCount (m+8)=f+c := by
  have he := snapshot_spec e
  dsimp only at he
  rw [hm,hs,Prod.mk.injEq] at he
  have hw : digitShorts 8 d = digitShorts 8 (boundaryAt m) := by
    apply shorts_mod (k := 17) (by decide)
    change d%131072=boundaryAt m%131072
    rw [he.1,Nat.mod_mod]
  have hh := shorts_from_71 8 m
  omega

private theorem checkpoint_14 : fastCount 16384=5449 :=
  sampled_shorts 11 16376 _ _ 4 (by decide) snapshot_11 (by decide +kernel)

private theorem checkpoint_15 : fastCount 32768=10860 :=
  sampled_shorts 12 32760 _ _ 3 (by decide) snapshot_12 (by decide +kernel)

private theorem checkpoint_16 : fastCount 65536=21779 :=
  sampled_shorts 13 65528 _ _ 1 (by decide) snapshot_13 (by decide +kernel)

private theorem boundary_low_iff (k u w : ℕ) :
    boundaryWord u%2^k=boundaryWord w%2^k ↔ u%2^k=w%2^k := by
  rw [← low_bits_eq,← low_bits_eq]
  have he : boundaryWord u ^^^ boundaryWord w=adjacent (u ^^^ w) := by
    rw [boundaryWord,boundaryWord,xor_four,S0018Aux.xor_self,xor_zero,adjacent_xor]
  rw [he,pow_two_dvd_map _ adjacent_double adjacent_parity]

private theorem sampled_state {m b : ℕ}
    (hs : boundaryAt m%131072=boundaryWord (2*b)%131072) :
    (blockState m).1=.s0 ∧ (blockState m).2%65536=b%65536 := by
  have hpack : pack (proj (blockState m))=wordAt m := by
    rw [blockState,proj_step3_iter]; rfl
  have hw := (boundary_low_iff 17 _ _).mp hs
  rw [← hpack] at hw
  obtain ⟨s,a,hsa⟩ : ∃ s a, blockState m=(s,a) := ⟨_,_,rfl⟩
  rw [hsa] at hw ⊢
  cases s <;> simp only [proj,pack_eq,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at hw ⊢
  · change (2*a)%(2*65536)=(2*b)%(2*65536) at hw
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hw
    exact ⟨True.intro,by omega⟩
  all_goals change (1+2*a)%131072=2*b%131072 at hw
  all_goals omega

private theorem lift_s0_low {a b : ℕ} (h : a%65536=b%65536) :
    lift (.s0,a)%2^64=lift (.s0,b)%2^64 := by
  obtain ⟨t,ht⟩ := (low_bits_eq 16 a b).mpr h
  apply (low_bits_eq 64 _ _).mp
  rw [lift,lift,xor_four,S0018Aux.xor_self,zero_xor,← clMul_xor_right,
    ← expand4_xor,ht,expand4_shift,clMul_shift]
  exact dvd_mul_right ..

private theorem sampled_time (e m d f b r : ℕ)
    (hm : (2:ℕ)^(e+3)-8=m) (hs : snapshot e=(d,f))
    (hd : boundaryWord (2*b)%131072=d) (hr : r<64)
    (hc : oddCount CL7 (lift (.s0,b)) r=30) (ho : (CL7^[r] (lift (.s0,b)))%2=1) :
    lowIndex (cancelLowest^[4*(m+8)] 71)+4*f=3+8*m+r := by
  have he := snapshot_spec e
  dsimp only at he
  rw [hm,hs,Prod.mk.injEq] at he
  obtain ⟨hstate,hpar⟩ := sampled_state (he.1.symm.trans hd.symm)
  obtain ⟨s,a,hx⟩ : ∃ s a, blockState m=(s,a) := ⟨_,_,rfl⟩
  rw [hx] at hstate hpar
  change s=.s0 at hstate
  subst s
  have hl := lift_s0_low hpar
  have hraw := (rawWord_eq_iff_mod r _ _).mpr
    (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hr.le) hl)
  have hcnt := congrArg parityWeight hraw
  rw [rawWord_weight,rawWord_weight,hc] at hcnt
  have hp := raw_parity_prefix 64 _ _ hl r hr
  rw [ho] at hp
  let k := blockTime m+r
  have hcount : oddCount CL7 71 k=4*(m+8) := by
    rw [show k=blockTime m+r by rfl,count_add,odd_identity,reaches_block]
    simp only [hx,stateOffset,hcnt,Nat.add_zero]
    omega
  have hodd : (CL7^[k] 71)%2=1 := by
    rw [show k=r+blockTime m by dsimp [k]; omega,Function.iterate_add_apply,reaches_block]
    rw [hx]; exact hp
  have hrun := cancellation_orbit k
  rw [hcount] at hrun
  have hz : lowIndex (CL7^[k] 71)=0 := by rw [lowIndex,dite_eq_left (Or.inr hodd)]
  rw [hrun,lowIndex_shift k _ (nonzero_raw k),hz,Nat.add_zero]
  have htime := time_identity m
  rw [← fastCount_eq_shortCount,← he.2] at htime
  dsimp only [k]; omega

private theorem sampled_checkpoint (e m d f b r v : ℕ)
    (hm : (2:ℕ)^(e+3)-8=m) (hs : snapshot e=(d,f))
    (hd : boundaryWord (2*b)%131072=d) (hr : r<64)
    (hc : oddCount CL7 (lift (.s0,b)) r=30) (ho : (CL7^[r] (lift (.s0,b)))%2=1)
    (hv : v+4*f=3+8*m+r) : dyadicOddTime (e+5)=v := by
  have ht := sampled_time e m d f b r hm hs hd hr hc ho
  have hq : 8≤(2:ℕ)^(e+3) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤e+3 by omega)
  have hpow : (2:ℕ)^(e+5)=4*(m+8) := by
    rw [show e+5=(e+3)+2 by omega,pow_add]; omega
  unfold dyadicOddTime
  rw [hpow]
  exact Nat.add_right_cancel (ht.trans hv.symm)

/-- Exact zero-based raw positions at four consecutive dyadic odd ranks. -/
theorem exact_odd_checkpoints :
    dyadicOddTime 15=54537 ∧ dyadicOddTime 16=109277 ∧
    dyadicOddTime 17=218701 ∧ dyadicOddTime 18=437168 := by
  exact ⟨sampled_checkpoint 10 8184 53288 2746 10227 46 54537 (by decide) snapshot_10
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide),
    sampled_checkpoint 11 16376 115428 5445 41169 46 109277 (by decide) snapshot_11
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide),
    sampled_checkpoint 12 32760 2640 10857 64743 46 218701 (by decide) snapshot_12
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide),
    sampled_checkpoint 13 65528 88484 21778 39857 53 437168 (by decide) snapshot_13
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide)⟩

/-- Offset inside block n of the odd raw entry with index 4(n+1). -/
def rankOffset (s : State) (a : ℕ) : ℕ :=
  match s with
  | .s0 => if a%2=1 then 2 else 3
  | .s1 => 2
  | .s2 => if a%4=1 then 5 else if a%4=3 then 4 else 1

private theorem offset_local (s : State) (a : ℕ) :
    let j := rankOffset s a
    stateOffset s + oddCount CL7 (lift (s,a)) j = 2 ∧
    (CL7^[j] (lift (s,a)))%2=1 ∧
    j+2 ≤ step3Steps (s,a) ∧ step3Steps (s,a) ≤ j+7 := by
  let d : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  have hc (u : State) (b : Fin 4) : let j := rankOffset u b.val
      stateOffset u+oddCount CL7 (lift (u,b.val)) j=2 ∧
      (CL7^[j] (lift (u,b.val)))%2=1 ∧ j<8 ∧
      j+2≤step3Steps (u,b.val) ∧ step3Steps (u,b.val)≤j+7 := by
    cases u <;> revert b <;> decide +kernel
  have hj : rankOffset s a = rankOffset s d.val := by
    dsimp only [d]; cases s <;> simp [rankOffset,Nat.mod_mod_of_dvd]
  have hl : step3Steps (s,a)=step3Steps (s,d.val) := by
    dsimp only [d]; cases s <;> simp [step3Steps,Nat.mod_mod_of_dvd]
  obtain ⟨hw,ho,hu,hs,ht⟩ := hc s d
  dsimp only
  rw [hj,hl,lift_local_count s a _ hu.le,raw_parity_prefix 8 _ _ (lift_low_byte s a) _ hu]
  exact ⟨hw,ho,hs,ht⟩

/-- Recover the exact raw odd clock from the block time and two low parameter bits. -/
theorem odd_time_from_block (n : ℕ) :
    lowIndex (cancelLowest^[4*(n+1)] 71) =
      blockTime n+rankOffset (blockState n).1 (blockState n).2 := by
  let j := rankOffset (blockState n).1 (blockState n).2
  let k := blockTime n+j
  obtain ⟨hc,ho,_,_⟩ := offset_local (blockState n).1 (blockState n).2
  have hcnt : oddCount CL7 71 k=4*(n+1) := by
    dsimp only [k]
    rw [count_add,odd_identity,reaches_block]
    change stateOffset (blockState n).1+oddCount CL7 (lift (blockState n)) j=2 at hc
    omega
  have hodd : (CL7^[k] 71)%2=1 := by
    dsimp only [k]; rw [Nat.add_comm,Function.iterate_add_apply,reaches_block]; exact ho
  have hz : lowIndex (CL7^[k] 71)=0 := by rw [lowIndex,dite_eq_left (Or.inr hodd)]
  have horb := cancellation_orbit k
  rw [hcnt] at horb
  rw [horb,lowIndex_shift k _ (nonzero_raw k),hz,Nat.add_zero]

/-- For positive n the odd clock trails block n by between two and seven
raw steps. This bound is independent of n. -/
theorem odd_time_window (n : ℕ) (hn : 0<n) :
    let t := lowIndex (cancelLowest^[4*n] 71)
    t+2 ≤ blockTime n ∧ blockTime n ≤ t+7 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨_,_,hl,hu⟩ := offset_local (blockState j).1 (blockState j).2
  change rankOffset (blockState j).1 (blockState j).2+2 ≤ step3Steps (blockState j) at hl
  change step3Steps (blockState j) ≤ rankOffset (blockState j).1 (blockState j).2+7 at hu
  dsimp only
  rw [odd_time_from_block,blockTime]
  omega

/-- The short-count deficit determines the doubling error up to a bounded correction. -/
theorem doubled_time_discrepancy (n : ℕ) (hn : 0<n) :
    let t := lowIndex (cancelLowest^[4*n] 71)
    let u := lowIndex (cancelLowest^[4*(2*n)] 71)
    let first := fastCount n
    let second := digitShorts n (boundaryAt n)
    u+4*second ≤ 2*t+4*first+9 ∧ 2*t+4*first ≤ u+4*second+6 := by
  obtain ⟨h₁,h₂⟩ := odd_time_window n hn
  obtain ⟨h₃,h₄⟩ := odd_time_window (2*n) (by omega)
  have hn₁ := time_identity n
  have hn₂ := time_identity (2*n)
  rw [← fastCount_eq_shortCount] at hn₁ hn₂
  have hc := shorts_from_71 n n
  rw [show n+n=2*n by omega] at hc
  dsimp only
  omega

/-- A direct block-count test for the dyadic odd-clock error. -/
theorem dyadic_discrepancy (e : ℕ) :
    let n := (2:ℕ)^e
    let second := digitShorts n (boundaryAt n)
    dyadicOddTime (e+3)+4*second ≤ 2*dyadicOddTime (e+2)+4*fastCount n+9 ∧
    2*dyadicOddTime (e+2)+4*fastCount n ≤ dyadicOddTime (e+3)+4*second+6 := by
  have h := doubled_time_discrepancy (2^e) (by positivity)
  unfold dyadicOddTime
  rw [show (2:ℕ)^(e+2)=4*2^e by rw [pow_add]; ring,
    show (2:ℕ)^(e+3)=4*(2*2^e) by rw [pow_add]; ring]
  exact h

/-- The first three signed doubling errors are exactly 203, 147, -234. -/
theorem exact_first_drifts :
    dyadicOddTime 16=2*dyadicOddTime 15+203 ∧ dyadicOddTime 17=2*dyadicOddTime 16+147 ∧
    dyadicOddTime 18+234=2*dyadicOddTime 17 := by
  obtain ⟨a,b,c,d⟩ := exact_odd_checkpoints
  omega

private theorem combine_drift_groups (t : ℕ → ℕ)
    (initial : t 16=2*t 15+203 ∧ t 17=2*t 16+147 ∧ t 18+234=2*t 17)
    (later : ∀ b r : ℕ, 1≤b → r<3 → let e := 13+3*b+r
      t (e+3)≤2*t (e+2)+512*4^b) :
    ∀ b r : ℕ, r<3 → let e := 15+3*b+r
      t (e+1)≤2*t e+512*4^b := by
  intro b r hr
  by_cases hb : b=0
  · subst b
    obtain ⟨hx,hy,hz⟩ := initial
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with h₀|h₁|h₂
    · subst r; change t 16≤2*t 15+512; omega
    · subst r; change t 17≤2*t 16+512; omega
    · subst r; change t 18≤2*t 17+512; omega
  · let e := 13+3*b+r
    dsimp only
    rw [show 15+3*b+r=e+2 by dsimp [e]; omega,show e+2+1=e+3 by omega]
    exact later b r (by omega) hr

/-- After the first group only second-half deficits need control. -/
theorem density_of_half_deficits
    (h : ∀ b r : ℕ, 1≤b → r<3 → let n := (2:ℕ)^(13+3*b+r)
      4*fastCount n+9 ≤ 4*digitShorts n (boundaryAt n)+512*4^b) : Collatz.S.S0102 := by
  apply density_of_dyadic_drift
  apply combine_drift_groups dyadicOddTime exact_first_drifts
  intro b r hb hr
  let e := 13+3*b+r
  let n := (2:ℕ)^e
  have combine (u t f s z : ℕ) (ha : u+4*s ≤ 2*t+4*f+9) (hb : 4*f+9 ≤ 4*s+z) :
      u ≤ 2*t+z := by omega
  exact combine (dyadicOddTime (e+3)) (dyadicOddTime (e+2)) (fastCount n)
    (digitShorts n (boundaryAt n)) (512*4^b) (dyadic_discrepancy e).1 (h b r hb hr)

/-! Sparse tests for uniform discrepancy estimates. -/

private theorem short_train (n a : ℕ) :
    digitStep^[n] (2^(n+1)*a) = 2*(clMul 7)^[n] a ∧
    digitShorts n (2^(n+1)*a)=n := by
  induction n generalizing a with
  | zero => simp [digitShorts]
  | succ n ih =>
    have hshift : (2:ℕ)^(n+1+1)*a=4*(2^n*a) := by ring
    have hstep : digitStep (4*(2^n*a))=2^(n+1)*clMul 7 a := by
      rw [digitStep,ite_eq_left (by omega),show 4*(2^n*a)/4=2^n*a by omega,
        clMul_pow_two,pow_succ',Nat.mul_assoc]
    rw [hshift,Function.iterate_succ_apply,digitShorts,hstep,ite_eq_left (by omega),
      (ih (clMul 7 a)).1,(ih (clMul 7 a)).2,Function.iterate_succ_apply]
    omega

private theorem long_shadow_two (n a : ℕ) :
    let z := 2 ^^^ (2^(2*n+1)*a)
    digitShorts n z=0 ∧ digitStep^[n] z=2 ^^^ (2*(clMul 7)^[n] a) := by
  have ht (m : ℕ) : digitStep^[m] 2=2 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih]; decide +kernel
  have hc (m : ℕ) : digitShorts m 2=0 := by
    induction m with
    | zero => rfl
    | succ m ih => simpa only [digitShorts,show (2:ℕ)%4 ≠ 0 by decide,
        ↓reduceIte,Nat.zero_add,show digitStep 2=2 by decide +kernel] using ih
  have hbits := shorts_cost n 2
  rw [hc,Nat.zero_add] at hbits
  have he := digit_tail_transport n 2 1 a (by decide)
  rw [hbits,ht] at he
  exact ⟨(shorts_mod (k := 2*n) le_rfl
    (discard_high (a := 2) (b := a) (by omega : 2*n≤2*n+1))).trans (hc n),he⟩

/-- A three-monomial digit word forces the maximal possible deficit:
all q blocks of the first half are short, none of the next q is short,
and the following block is short. This holds at every dyadic scale. -/
theorem three_bit_extremal (e : ℕ) :
    let q := (2:ℕ)^e
    let z := 2^(q+1)*(1 ^^^ 2^q ^^^ 2^(2*q))
    digitShorts q z=q ∧ digitShorts q (digitStep^[q] z)=0 ∧
    (digitStep^[2*q] z)%4=0 := by
  let q := (2:ℕ)^e
  let a := (clMul 7)^[q] 1
  have hq : 0<q := by dsimp [q]; positivity
  have ha : a=1 ^^^ 2^q ^^^ 2^(2*q) := by simp only [a,q,seven_iter_pow_two,Nat.mul_one]
  dsimp only
  rw [← show (clMul 7)^[2^e] 1=1 ^^^ 2^(2^e) ^^^ 2^(2*2^e) by exact ha]
  obtain ⟨ht,hc⟩ := short_train q a
  let b := 1 ^^^ 2^(2*q)
  have hp : 2^(e+1)=2*q := pow_succ' 2 e
  have he : 2*(clMul 7)^[q] a=2 ^^^ (2^(2*q+1)*b) := by
    dsimp only [a,b]
    rw [← Function.iterate_add_apply,show q+q=2^(e+1) by omega,seven_iter_pow_two,hp]
    rw [pow_mul_xor (2*q+1) 1 (2^(2*q))]
    simp only [Nat.mul_one,two_mul_xor,pow_succ' 2 (2*q)]
    rw [show 2*(2*q)=2*q+2*q by omega,pow_add]; ac_rfl
  have hlong := long_shadow_two q b
  have hb : b%2=1 := by
    dsimp only [b]
    have hp' := pow_succ' 2 (2*q-1)
    rw [show 2*q-1+1=2*q by omega] at hp'
    rw [mod_two_xor,hp',ite_eq_right (by omega)]
  have hpar := seven_iter_parity q b
  have hlast : (2 ^^^ (2*(clMul 7)^[q] b))%4=0 := by
    rw [show (4:ℕ)=2^2 by decide,Nat.xor_mod_two_pow]
    have hh : 2*(clMul 7)^[q] b%2^2=2 := by omega
    rw [hh]; decide
  change digitShorts q (2^(q+1)*a)=q ∧ _
  refine ⟨hc,?_,?_⟩
  · change digitShorts q (digitStep^[q] (2^(q+1)*a))=0
    rw [ht,he]; exact hlong.1
  · change (digitStep^[2*q] (2^(q+1)*a))%4=0
    rw [show 2*q=q+q by omega,Function.iterate_add_apply,ht,he,hlong.2]; exact hlast

/-! A finite test on two monomials for each dyadic scale. -/

/-- Run the one-bit input at position q+2 through its first q short blocks. -/
def paddedWord (q : ℕ) := digitStep^[q] (2^(q+2))

private theorem paddedWord_pow (e : ℕ) : let q := (2:ℕ)^e
    paddedWord q = 4 ^^^ 2^(q+2) ^^^ 2^(2*q+2) := by
  let q := (2:ℕ)^e
  have ht := (short_train q 2).1
  rw [← pow_succ] at ht
  have h (k : ℕ) : 2*(2^k*2)=2^(k+2) := by rw [pow_add]; ring
  rw [show (clMul 7)^[q] 2 = 2 ^^^ 2^q*2 ^^^ 2^(2*q)*2 by exact seven_iter_pow_two e 2,
    two_mul_xor,two_mul_xor,h,h] at ht
  exact ht

private theorem two_bit_trace {n a b p t : ℕ} (ht : 0<t) (hd : a ^^^ b=2^p ^^^ 2^(p+t)) :
    (∀ j≤n, (digitStep^[j] a)%4=(digitStep^[j] b)%4) ↔ bitsUsed n a+2≤p := by
  let k := bitsUsed n a+2
  rw [digit_prefix_iff,← low_bits_eq,hd]
  change (2^k ∣ (2^p ^^^ 2^(p+t))) ↔ k≤p
  constructor
  · intro hh
    by_contra! hlt
    have hc := (Nat.pow_dvd_pow 2 (show p+1≤k by omega)).trans hh
    rw [Nat.dvd_iff_mod_eq_zero,Nat.xor_mod_two_pow,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show p+1≤p+t by omega)),xor_zero,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self p))] at hc
    exact (Nat.ne_of_gt (by positivity)) hc
  · intro hk
    rw [Nat.dvd_iff_mod_eq_zero,Nat.xor_mod_two_pow,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk),
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show k≤p+t by omega)),xor_zero]

/-- Warmup lengths q and 2q test consumption of at most q bits. -/
theorem paired_monomial_trace (e n : ℕ) : let q := (2:ℕ)^e
    (∀ j≤n, (digitStep^[j] (paddedWord q))%4=(digitStep^[j] (paddedWord (2*q)))%4) ↔
    2*n≤q+fastCount n := by
  let q := (2:ℕ)^e
  have hq : 0<q := by dsimp [q]; positivity
  let u := paddedWord q
  let v := paddedWord (2*q)
  have hu : u=4 ^^^ 2^(q+2) ^^^ 2^(2*q+2) := paddedWord_pow e
  have hv := paddedWord_pow (e+1)
  change paddedWord (2^(e+1))=_ at hv
  simp only [pow_succ' 2 e] at hv
  have hv' : v=4 ^^^ 2^(2*q+2) ^^^ 2^(4*q+2) := by
    convert hv using 1
    dsimp only [v,q]
    congr 2
    omega
  have du : 4 ^^^ u=2^(q+2) ^^^ 2^(q+2+q) := by
    rw [hu,S0018Aux.xor_assoc,← S0018Aux.xor_assoc 4 4,S0018Aux.xor_self,zero_xor,
      show 2*q+2=q+2+q by omega]
  have dv : 4 ^^^ v=2^(2*q+2) ^^^ 2^(2*q+2+2*q) := by
    rw [hv',S0018Aux.xor_assoc,← S0018Aux.xor_assoc 4 4,S0018Aux.xor_self,zero_xor,
      show 4*q+2=2*q+2+2*q by omega]
  have dvu : v ^^^ u=2^(q+2) ^^^ 2^(q+2+3*q) := by
    rw [hu,hv',show q+2+3*q=4*q+2 by omega]
    calc
      _ = ((4 ^^^ 4) ^^^ (2^(2*q+2) ^^^ 2^(2*q+2))) ^^^ (2^(q+2) ^^^ 2^(4*q+2)) := by ac_rfl
      _ = _ := by simp only [S0018Aux.xor_self,zero_xor]
  have a := two_bit_trace (n := n) hq du
  have b := two_bit_trace (n := n) (by omega : 0<2*q) dv
  have c := two_bit_trace (n := n) (by omega : 0<3*q) dvu
  have d := two_bit_trace (n := n) (by omega : 0<2*q)
    (show v ^^^ 4=2^(2*q+2) ^^^ 2^(2*q+2+2*q) by rw [S0018Aux.xor_comm v 4]; exact dv)
  have hc := bitsUsed_orbit n 0
  change bitsUsed n 4+fastCount (0+n)=2*n+0 at hc
  rw [Nat.zero_add,Nat.add_zero] at hc
  change (∀ j≤n, (digitStep^[j] u)%4=(digitStep^[j] v)%4) ↔ _
  constructor
  · intro h
    have hvu := c.mp (fun j hj => (h j hj).symm)
    have hvfour := d.mpr (by omega)
    have hfouru := a.mp (fun j hj => (hvfour j hj).symm.trans (h j hj).symm)
    omega
  · intro h
    change 2*n≤q+fastCount n at h
    have hfouru := a.mpr (by omega)
    have hfourv := b.mpr (by omega)
    exact fun j hj => (hfouru j hj).symm.trans (hfourv j hj)

/-- Agreement for 19t+1 digits after warmups of 32t and 64t suffices. -/
theorem density_of_paired_monomials
    (h : ∃ E : ℕ, ∀ e≥E, let t := (2:ℕ)^e
      ∀ j≤19*t, (digitStep^[j] (paddedWord (32*t)))%4 =
        (digitStep^[j] (paddedWord (64*t)))%4) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  have checkpoint (e : ℕ) (he : E≤e) : 6*2^e≤fastCount (19*2^e) := by
    let t := (2:ℕ)^e
    have hs := paired_monomial_trace (e+5) (19*t)
    dsimp only at hs
    rw [show (2:ℕ)^(e+5)=32*t by dsimp only [t]; rw [pow_add]; ring,
      show 2*(32*t)=64*t by omega] at hs
    have hh := hs.mp (hE e he)
    change 6*t≤fastCount (19*t)
    omega
  let M := max E 4
  refine density_of_eventual_fastCount ⟨19*2^M,fun i hi => ?_⟩
  let e := Nat.log 2 (i/19)
  have ha : 0<(2:ℕ)^M := by positivity
  have lo : 2^e ≤ i/19 := Nat.pow_log_le_self _ (by omega)
  have up : i/19<2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hge : M≤e := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤M by omega)
    omega
  have h₁ := checkpoint e ((le_max_left E 4).trans hge)
  have h₂ := checkpoint (e+1) (by have := le_max_left E 4; omega)
  have h₃ : 16≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) ((le_max_right E 4).trans hge)
  rw [pow_succ'] at up h₂
  exact interpolate_fastCount (show 19*2^e ≤ i by omega) (show i≤19*(2*2^e) by omega) (by omega)

private def nineteenCount (e : ℕ) : ℕ :=
  let (v,x) := dyadicBlocks (e+4) 4
  let (w,y) := dyadicBlocks (e+1) v
  x+y+(dyadicBlocks e w).2

private theorem nineteenCount_spec (e : ℕ) : nineteenCount e=fastCount (19*2^e) := by
  let t := (2:ℕ)^e
  have hs (m : ℕ) : digitShorts m 4=fastCount m := by
    have h := shorts_from_71 m 0
    simpa only [show boundaryAt 0=4 by decide,show fastCount 0=0 by rfl,
      Nat.zero_add,Nat.add_zero] using h
  rw [← hs]
  simp only [nineteenCount,dyadicBlocks_spec]
  rw [show (2:ℕ)^(e+4)=16*t by dsimp [t]; rw [pow_add]; ring,
    show (2:ℕ)^(e+1)=2*t by exact pow_succ' 2 e]
  rw [show 19*2^e=(16*t+2*t)+t by dsimp [t]; ring,digitShorts_add,digitShorts_add]
  rw [Nat.add_comm (16*t) (2*t),Function.iterate_add_apply]

set_option maxRecDepth 2048 in
private theorem early_nineteen : ∀ e : Fin 12, 6*2^e.val≤nineteenCount e.val := by decide +kernel

set_option maxRecDepth 2048 in
private theorem nineteen_twelve : nineteenCount 12=25750 := by decide +kernel

/-- The required agreement of both one-bit inputs holds at each of the first 13 scales. -/
theorem initial_monomial_agreements (e : ℕ) (he : e≤12) : let t := (2:ℕ)^e
    ∀ j≤19*t, (digitStep^[j] (paddedWord (32*t)))%4=(digitStep^[j] (paddedWord (64*t)))%4 := by
  let t := (2:ℕ)^e
  have hn : 6*2^e≤nineteenCount e := by
    rcases Nat.lt_or_eq_of_le he with h|rfl
    · exact early_nineteen ⟨e,h⟩
    · rw [nineteen_twelve]; decide
  rw [nineteenCount_spec] at hn
  have hs := paired_monomial_trace (e+5) (19*t)
  dsimp only at hs
  rw [show (2:ℕ)^(e+5)=32*t by dsimp only [t]; rw [pow_add]; ring,
    show 2*(32*t)=64*t by omega] at hs
  exact hs.mpr (by change 6*t≤fastCount (19*t) at hn; omega)

private theorem padded_height (q : ℕ) :
    0<paddedWord q ∧ Nat.log 2 (paddedWord q)=2*q+2 := by
  let z := (2:ℕ)^(q+2)
  have hs := (short_train q 2).2
  rw [← pow_succ] at hs
  change digitShorts q z=q at hs
  have cost := shorts_cost q z
  have hstart := height_and_cost q z (by dsimp [z]; positivity)
  change 0<paddedWord q ∧ Nat.log 2 (paddedWord q)+bitsUsed q z=Nat.log 2 z+2*q at hstart
  have hz : Nat.log 2 z=q+2 := Nat.log_eq_of_pow_le_of_lt_pow le_rfl
    (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))
  exact ⟨hstart.1,by omega⟩

/-- The count test can be read from a single monomial at a single time.
Its degree at the end of the warmup is exactly 2q+2. -/
theorem monomial_endpoint (e n : ℕ) : let q := (2:ℕ)^e
    2*n≤q+fastCount n ↔ 2^(2*n+q+2)≤digitStep^[q+n] (2^(q+2)) := by
  let q := (2:ℕ)^e
  let z := (2:ℕ)^(q+2)
  let u := paddedWord q
  have hq : 0<q := by dsimp [q]; positivity
  have hu := paddedWord_pow e
  change u=4 ^^^ 2^(q+2) ^^^ 2^(2*q+2) at hu
  have hd : 4 ^^^ u=2^(q+2) ^^^ 2^(q+2+q) := by
    rw [hu,S0018Aux.xor_assoc,← S0018Aux.xor_assoc 4 4,S0018Aux.xor_self,zero_xor,
      show 2*q+2=q+2+q by omega]
  have h₄ := two_bit_trace (n := n) hq hd
  have hu₄ := two_bit_trace (n := n) hq
    (show u ^^^ 4=2^(q+2) ^^^ 2^(q+2+q) by rw [S0018Aux.xor_comm u 4]; exact hd)
  obtain ⟨hpos,hdeg⟩ := padded_height q
  change Nat.log 2 u=2*q+2 at hdeg
  have hfinish := height_and_cost n u hpos
  have hc := bitsUsed_orbit n 0
  change bitsUsed n 4+fastCount (0+n)=2*n+0 at hc
  rw [Nat.zero_add,Nat.add_zero] at hc
  change 2*n≤q+fastCount n ↔ 2^(2*n+q+2)≤digitStep^[q+n] z
  rw [Nat.add_comm q n,Function.iterate_add_apply]
  change _ ↔ 2^(2*n+q+2)≤digitStep^[n] u
  rw [← Nat.le_log_iff_pow_le (by decide) hfinish.1.ne']
  constructor
  · intro hh
    have ha := h₄.mpr (by omega)
    have := hu₄.mp (fun j hj => (ha j hj).symm)
    omega
  · intro hh
    have ha := hu₄.mpr (by omega)
    have := h₄.mp (fun j hj => (ha j hj).symm)
    omega

private theorem monomial_at_scale (e : ℕ) : let t := (2:ℕ)^e
    (∀ j≤19*t, (digitStep^[j] (paddedWord (32*t)))%4=(digitStep^[j] (paddedWord (64*t)))%4) ↔
      2^(70*t+2)≤digitStep^[51*t] (2^(32*t+2)) := by
  let t := (2:ℕ)^e
  have ha := paired_monomial_trace (e+5) (19*t)
  have hb := monomial_endpoint (e+5) (19*t)
  dsimp only at ha hb
  have hq : (2:ℕ)^(e+5)=32*t := by dsimp [t]; rw [pow_add]; ring
  rw [hq,show 2*(32*t)=64*t by omega] at ha
  rw [hq,show 2*(19*t)+32*t+2=70*t+2 by omega,show 32*t+19*t=51*t by omega] at hb
  exact ha.trans hb

/-- A single high bit, one endpoint, no history or count in the hypothesis. -/
theorem density_of_monomial_endpoints
    (h : ∃ E : ℕ, ∀ e≥E, let t := (2:ℕ)^e
      2^(70*t+2)≤digitStep^[51*t] (2^(32*t+2))) : Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  exact density_of_paired_monomials ⟨E,fun e he => (monomial_at_scale e).mpr (hE e he)⟩

/-- The endpoint bound already holds at the first thirteen scales. -/
theorem initial_monomial_endpoints (e : ℕ) (he : e≤12) : let t := (2:ℕ)^e
    2^(70*t+2)≤digitStep^[51*t] (2^(32*t+2)) :=
  (monomial_at_scale e).mp (initial_monomial_agreements e he)

/-- Double padding makes the excess degree equal the short count. -/
def monomialHeight (n : ℕ) := Nat.log 2 (digitStep^[3*n] (2^(2*n+2)))

theorem monomialHeight_eq (e : ℕ) : let n := (2:ℕ)^e
    monomialHeight n=4*n+2+fastCount n := by
  let n := (2:ℕ)^e
  let u := paddedWord (2*n)
  have hu := paddedWord_pow (e+1)
  dsimp only at hu
  rw [show (2:ℕ)^(e+1)=2*n by exact pow_succ' 2 e] at hu
  have hc := shorts_cost n 4
  have hd : 4 ^^^ u = 2^(2*n+2) ^^^ 2^(2*n+2+2*n) := by
    dsimp only [u]
    rw [hu,S0018Aux.xor_assoc,← S0018Aux.xor_assoc 4 4,S0018Aux.xor_self,zero_xor,
      show 2*(2*n)+2=2*n+2+2*n by omega]
  have hist := (two_bit_trace (n := n) (by dsimp [n]; positivity : 0<2*n) hd).mpr (by omega)
  have hs := shorts_of_history n 4 u (fun j hj => hist j hj.le)
  have h₀ := shorts_from_71 n 0
  change digitShorts n 4+0=fastCount (0+n) at h₀
  rw [Nat.add_zero,Nat.zero_add] at h₀
  obtain ⟨hp,hdegree⟩ := padded_height (2*n)
  change Nat.log 2 u=2*(2*n)+2 at hdegree
  have hh := (height_and_cost n u hp).2
  have hcost := shorts_cost n u
  change monomialHeight n=_
  rw [monomialHeight,show 3*n=n+2*n by omega,Function.iterate_add_apply]
  change Nat.log 2 (digitStep^[n] u)=4*n+2+fastCount n
  omega

/-- A monomial height bound at scale doublings suffices. -/
theorem density_of_monomial_doublings
    (h : ∀ b r : ℕ, 1≤b → r<3 → let n := (2:ℕ)^(13+3*b+r)
      8*monomialHeight n+1≤4*monomialHeight (2*n)+512*4^b) : Collatz.S.S0102 := by
  apply density_of_half_deficits
  intro b r hb hr
  let e := 13+3*b+r
  let n := (2:ℕ)^e
  have ha := monomialHeight_eq e
  have hc := monomialHeight_eq (e+1)
  dsimp only at hc
  rw [show (2:ℕ)^(e+1)=2*n by exact pow_succ' 2 e] at hc
  have hs := shorts_from_71 n n
  rw [show n+n=2*n by omega] at hs
  have hd := h b r hb hr
  change monomialHeight n=4*n+2+fastCount n at ha
  change 8*monomialHeight n+1≤4*monomialHeight (2*n)+512*4^b at hd
  change 4*fastCount n+9≤4*digitShorts n (boundaryAt n)+512*4^b
  omega

/-- The excess degree starts at 6, 14, 27, ruling out exact doubling. -/
theorem first_monomial_heights :
    Nat.log 2 (digitStep^[51] (2^34))=72 ∧ Nat.log 2 (digitStep^[102] (2^66))=144 ∧
    Nat.log 2 (digitStep^[204] (2^130))=285 := by decide +kernel

/-- Squaring a binary polynomial inserts a zero between consecutive bit positions. -/
def squareBits (v : ℕ) : ℕ :=
  if v=0 then 0 else v%2 ^^^ (4*squareBits (v/2))
termination_by v
decreasing_by omega

private theorem squareBits_eq (v : ℕ) : squareBits v=v%2 ^^^ (4*squareBits (v/2)) := by
  by_cases hv : v=0
  · subst v; simp [squareBits]
  · conv_lhs => unfold squareBits
    rw [ite_eq_right hv]

private theorem squareBits_xor (a b : ℕ) : squareBits (a ^^^ b)=squareBits a ^^^ squareBits b := by
  induction s : a+b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    by_cases h : a=0 ∧ b=0
    · obtain ⟨rfl,rfl⟩ := h; decide +kernel
    rw [squareBits_eq (a ^^^ b), squareBits_eq a, squareBits_eq b,div_two_xor,
      ih (a/2+b/2) (by omega) (a/2) (b/2) rfl,four_mul_xor]
    rw [show (a ^^^ b)%2=a%2 ^^^ (b%2) by change (a ^^^ b)%2^1=a%2^1 ^^^ (b%2^1); exact Nat.xor_mod_two_pow,xor_four]

private theorem squareBits_shift (k v : ℕ) : squareBits (2^k*v)=2^(2*k)*squareBits v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' 2 k,Nat.mul_assoc,squareBits_eq (2*(2^k*v)),show 2*(2^k*v)%2=0 by omega,
      show 2*(2^k*v)/2=2^k*v by omega,zero_xor,ih,show 2*(k+1)=2+2*k by omega,pow_add]
    ring

private theorem squareBits_seven (v : ℕ) : squareBits (clMul 7 v)=(clMul 7)^[2] (squareBits v) := by
  rw [clMul_seven,squareBits_xor,squareBits_xor,
    show (clMul 7)^[2] (squareBits v)=squareBits v ^^^ 4*squareBits v ^^^ 16*squareBits v from seven_iter_pow_two 1 _,
    show squareBits (2*v)=4*squareBits v from squareBits_shift 1 v,
    show squareBits (4*v)=16*squareBits v from squareBits_shift 2 v]

private def squareCorrection (r z : ℕ) := if r%4=2 then 2*z ^^^ 3 else z

private theorem squareCorrection_tail (r z k a : ℕ) :
    squareCorrection r (z ^^^ (2^k*a))=squareCorrection r z ^^^
      (2^(k+(if r%4=2 then 1 else 0))*a) := by
  by_cases h : r%4=2
  · simp only [squareCorrection,h,↓reduceIte,two_mul_xor,pow_succ',Nat.mul_assoc]
    ac_rfl
  · simp [squareCorrection,h]

/-- Two fine steps commute with Frobenius squaring on three low digits.
On the exceptional digit 2 they append one bit and XOR the low mask 3. -/
theorem squareBits_two_steps (v : ℕ) : digitStep^[2] (squareBits v)=
    if v%4=2 then 2*squareBits (digitStep v) ^^^ 3 else squareBits (digitStep v) := by
  let r := v%8
  let a := v/8
  have hv : r ^^^ (2^3*a)=v := split_low_bits v 3
  have localCase : ∀ d : Fin 8, digitStep^[2] (squareBits d.val)=
        squareCorrection d.val (squareBits (digitStep d.val)) ∧ bitsUsed 1 d.val≤2 ∧
        bitsUsed 2 (squareBits d.val)+(2*(3-bitsUsed 1 d.val)+(if d.val%4=2 then 1 else 0))=6 := by
    decide +kernel
  obtain ⟨hl,hb,hw⟩ := localCase ⟨r,Nat.mod_lt v (by decide)⟩
  let k := 3-bitsUsed 1 r
  let s := 2*k+(if r%4=2 then 1 else 0)
  change bitsUsed 1 r≤2 at hb
  change bitsUsed 2 (squareBits r)+s=6 at hw
  change digitStep^[2] (squareBits r)=squareCorrection r (squareBits (digitStep r)) at hl
  have hk : bitsUsed 1 r+k=3 := by dsimp [k]; omega
  have hs := digit_tail_transport 1 r k a (by dsimp [k]; omega)
  rw [hk,hv] at hs
  change digitStep v=digitStep r ^^^ (2^k*clMul 7 a) at hs
  have hu : squareBits r ^^^ (2^6*squareBits a)=squareBits v := by
    conv_rhs => rw [← hv,squareBits_xor,squareBits_shift]
  have ht := digit_tail_transport 2 (squareBits r) s (squareBits a)
    (by dsimp [s,k]; split <;> omega)
  rw [hw,hu,hl] at ht
  have hr : v%4=r%4 := by dsimp [r]; omega
  change digitStep^[2] (squareBits v)=squareCorrection v (squareBits (digitStep v))
  rw [show squareCorrection v=squareCorrection r by funext z; simp only [squareCorrection,hr],
    hs,squareBits_xor,squareBits_shift,squareBits_seven,squareCorrection_tail]
  exact ht

/-! Three quiet columns propagate a nonzero low triple. If the sum of
four gaps exceeds three periods by at least three, the first two common
quiet rows force the preceding triple to be zero. Looking back only as
far as the second insertion rules that out, independently of the width. -/

private theorem quiet_preserves_triple (v : ℕ) (hn : v%8 ≠ 0)
    (h : ∀ d < 3, (v >>> d)%4 ≠ 3) : linear v%8 ≠ 0 := by
  have localRule : ∀ a : Fin 32, a.val%8 ≠ 0 →
      (∀ d : Fin 3, (a.val >>> d.val)%4 ≠ 3) → linear a.val%8 ≠ 0 := by
    decide +kernel
  rw [← low_linear_five]
  apply localRule ⟨v%32,Nat.mod_lt _ (by decide)⟩ (by dsimp only; omega)
  intro d
  dsimp only
  rw [low_shift_five _ _ (by have := d.isLt; omega)]
  exact h _ d.isLt

private theorem triple_at_entry (v : ℕ) (h : (v >>> 2)%8=7) :
    v%8 ≠ 0 ∧ linear v%8 ≠ 0 := by
  have localRule : ∀ a : Fin 32, (a.val >>> 2)%8=7 →
      a.val%8 ≠ 0 ∧ linear a.val%8 ≠ 0 := by decide +kernel
  rw [← low_linear_five,show v%8=v%32%8 by omega]
  apply localRule ⟨v%32,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.shiftRight_eq_div_pow,Nat.reducePow] at h ⊢
  omega

private theorem phase_projection (k d e : ℕ) (hw : k+1+d+2≤2^e) :
    (linear^[(d+1)*2^e+hitTime k-hitTime (k+1+d)] (hitWord (k+1+d)).val) >>> d =
      2*(hitWord k).val+1 := by
  have hb := rank_period_budget k (d+1) e (by omega)
  rw [show k+(d+1)=k+1+d by omega] at hb
  have hl := hitTime_strict.monotone (show k≤k+1+d by omega)
  have ha := ((deep_mark_iff k _).mp rfl).1
  have hsmall : 2*(hitWord k).val+1 < 2^((k+2)+1) := by rw [pow_succ']; omega
  have hp := hsmall.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show k+2+1 ≤ 2^e by omega))
  rw [iterate_shift_right,project_hit,← Function.iterate_add_apply,
    show (d+1)*2^e+hitTime k-hitTime (k+1+d)+(hitTime (k+1+d)-hitTime k) =
      (d+1)*2^e+0 by omega,period_mul_add hp]
  rfl

private theorem failed_phase (s e n p d j : ℕ) (hpd : p+d=n) (hw : s+(n+1)+2≤2^e)
    (hj : 0<j) (hlen : n*2^e+j < hitTime (s+(n+1))-hitTime s) :
    ((linear^[(n+1)*2^e+hitTime s-hitTime (s+(n+1))+j] (hitWord (s+(n+1))).val) >>> d)%4 ≠ 3 := by
  let q := (2:ℕ)^e
  let k := s+p
  have hstart := rank_period_budget s p e (by omega)
  have hend := rank_period_budget (k+1) d e (by dsimp only [k]; omega)
  have hall := rank_period_budget s (n+1) e (by omega)
  have hind : k+1+d=s+(n+1) := by dsimp only [k]; omega
  rw [hind] at hend
  have hkg : hitTime (k+1) = hitTime k+markGap (hitWord k) := rfl
  have hpq : p*q+d*q=n*q := by rw [← Nat.add_mul,hpd]
  change hitTime k ≤ hitTime s+p*q at hstart
  change hitTime (s+(n+1)) ≤ hitTime (k+1)+d*q at hend
  change hitTime (s+(n+1)) ≤ hitTime s+(n+1)*q at hall
  rw [Nat.succ_mul n q] at hall
  change n*q+j < _ at hlen
  let phase := hitTime s+p*q-hitTime k+j
  have ph : 0<phase ∧ phase<markGap (hitWord k) := by dsimp only [phase]; omega
  have proj := phase_projection k d e (by omega)
  rw [hind] at proj
  have hb := rank_period_budget k (d+1) e (by omega)
  rw [show k+(d+1)=s+(n+1) by omega,Nat.succ_mul] at hb
  change hitTime (s+(n+1)) ≤ hitTime k+(d*q+q) at hb
  change ((linear^[(n+1)*q+hitTime s-hitTime (s+(n+1))+j] _ ) >>> d)%4 ≠ 3
  rw [show (n+1)*q+hitTime s-hitTime (s+(n+1))+j =
      phase+((d+1)*2^e+hitTime k-hitTime (s+(n+1))) by
        change _=phase+((d+1)*q+hitTime k-hitTime (s+(n+1)))
        rw [Nat.succ_mul d q,Nat.succ_mul n q]; dsimp only [phase]; omega,
    Function.iterate_add_apply,iterate_shift_right,proj]
  exact before_mark ph.1 ph.2

/-- The three right-hand columns cannot have a vanished low triple
inside their common quiet interval, even at its initial insertion. -/
private theorem nonzero_three_strip (s e j : ℕ) (hw : s+5≤2^e)
    (hlen : 2*2^e+j < hitTime (s+3)-hitTime s) :
    (linear^[3*2^e+hitTime s-hitTime (s+3)+j] (hitWord (s+3)).val)%8 ≠ 0 := by
  let u := linear^[3*2^e+hitTime s-hitTime (s+3)] (hitWord (s+3)).val
  have hp : u >>> 2 = 2*(hitWord s).val+1 := phase_projection s 2 e hw
  have he := triple_at_entry u (by rw [hp]; have := (hitWord s).property; omega)
  induction j with
  | zero => exact he.1
  | succ j ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
    rcases j with _ | j
    · exact he.2
    · apply quiet_preserves_triple _ (ih (by omega))
      intro d hd
      exact failed_phase s e 2 (2-d) d (j+1) (by omega) hw (by omega)
        (by change 2*2^e+(j+1) < hitTime (s+3)-hitTime s; omega)

/-- Four returns take at most three periods plus two. -/
theorem four_wait_three_periods (r e : ℕ) (hw : r+6 ≤ 2^e) :
    hitTime (r+4) ≤ hitTime r+3*2^e+2 := by
  by_contra! h
  let q := (2:ℕ)^e
  let a := q+hitTime r-hitTime (r+1)
  let v := linear^[4*q+hitTime r-hitTime (r+4)] (hitWord (r+4)).val
  have h₁ := rank_period_budget r 1 e (by omega)
  have h₃ := rank_period_budget (r+1) 3 e (by omega)
  change hitTime (r+1) ≤ hitTime r+1*q at h₁
  change hitTime (r+4) ≤ hitTime (r+1)+3*q at h₃
  change hitTime r+3*q+2 < hitTime (r+4) at h
  have hv : v%8 ≠ 0 := by
    have ha : 2*q+a < hitTime (r+4)-hitTime (r+1) := by dsimp [a]; omega
    have hn := nonzero_three_strip (r+1) e a hw ha
    change (linear^[3*q+hitTime (r+1)-hitTime (r+4)+a] (hitWord (r+4)).val)%8 ≠ 0 at hn
    rw [show 3*q+hitTime (r+1)-hitTime (r+4)+a=4*q+hitTime r-hitTime (r+4) by
      dsimp [a]; omega] at hn
    exact hn
  have hquiet (j : ℕ) (hj : j≤1) : fourQuiet (linear^[j] (linear v)) := by
    intro d hd
    dsimp only [v]
    rw [← Function.iterate_succ_apply' linear (4*q+hitTime r-hitTime (r+4)),
      ← Function.iterate_add_apply,Nat.add_comm j]
    rw [Nat.add_assoc _ 1 j]
    exact failed_phase r e 3 (3-d) d (1+j) (by omega) hw (by omega)
      (by change 3*q+(1+j) < hitTime (r+4)-hitTime r; omega)
  have hp : v >>> 3=2*(hitWord r).val+1 := phase_projection r 3 e hw
  have hent : (linear v >>> 3)%2=1 := by
    rw [linear_shift_right,hp,linear_eq_divs,mod_two_xor,mod_two_xor]
    have := (hitWord r).property
    split_ifs <;> omega
  have halt := four_local (linear v) (hquiet 0 (by decide)) (hquiet 1 (by decide)) (Or.inl hent)
  have hs : linear v%8=2 := by
    rw [Nat.shiftRight_eq_div_pow] at hent
    rcases halt with h|h <;> omega
  have hh : (v >>> 3)%4=3 := by rw [hp]; have := (hitWord r).property; omega
  have test : ∀ b : Fin 32, (b.val >>> 3)%4=3 → linear b.val%8=2 → b.val%8=0 := by
    decide +kernel
  have hz := test ⟨v%32,Nat.mod_lt _ (by decide)⟩ (by
    dsimp only; rw [low_shift_five _ _ (by decide)]; exact hh) ((low_linear_five v).trans hs)
  dsimp only at hz
  omega

private theorem grouped_returns (r e m : ℕ) (hw : r+4*m+2 ≤ 2^e) :
    hitTime (r+4*m) ≤ hitTime r+(3*2^e+2)*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (by omega)
    have hf := four_wait_three_periods (r+4*m) e (by omega)
    rw [show r+4*(m+1)=r+4*m+4 by omega,Nat.mul_succ]
    omega

/-- The new leading clock coefficient at rank q−2 is one half. The
constant term can keep all the savings at any chosen initial rank. -/
theorem propagate_dyadic_clock (b C : ℕ) (hb : 2≤b)
    (hbase : 2*hitTime (2^b-2)+C ≤ (2^b)^2+2^b)
    (e : ℕ) (he : b≤e) :
    2*hitTime (2^e-2)+C ≤ (2^e)^2+2^e := by
  induction e, he using Nat.le_induction with
  | base => exact hbase
  | succ e he ih =>
    let q := (2:ℕ)^e
    have hq : 4≤q := Nat.pow_le_pow_right (by decide : 0<2) (hb.trans he)
    have hd : 4 ∣ q := Nat.pow_dvd_pow 2 (hb.trans he)
    have heq := Nat.mul_div_cancel' hd
    have hp : 2^(e+1)=2*q := pow_succ' 2 e
    have hg := grouped_returns (q-2) (e+1) (q/4) (by rw [heq,hp]; omega)
    rw [heq,hp,show q-2+q=2*q-2 by omega] at hg
    change 2*hitTime (q-2)+C ≤ q^2+q at ih
    rw [hp]
    have hstep : 2*((3*(2*q)+2)*(q/4))=(3*q+1)*q := by
      calc
        _ = (3*q+1)*(4*(q/4)) := by ring
        _ = _ := by rw [heq]
    nlinarith only [ih,hg,hstep]

private theorem time_two : hitTime 2=5 := by
  have h₁ : fastCount 5=2 := by rw [← count_at]; decide +kernel
  have h₂ : (wordAt 5)%4=2 := by decide +kernel
  obtain ⟨r,hr,hc⟩ := count_between_hits 5
  rw [h₁] at hc
  subst r
  by_contra! h
  have hf := fastCount_mono (show 6 ≤ hitTime 2 by omega)
  rw [(hit_exact 2).2,fastCount,ite_eq_left h₂,h₁] at hf
  omega

private theorem improved_band (r e j : ℕ) (hw : r+j+2 ≤ 2^e) :
    4*hitTime (r+j)+6 ≤ 4*hitTime r+(3*2^e+2)*j+3*2^e := by
  let m := j/4
  let a := j%4
  let q := (2:ℕ)^e
  have ha : a≤3 ∧ j=4*m+a := by dsimp [m,a]; omega
  have h := grouped_returns r e m (by omega)
  have hu := rank_period_budget (r+4*m) a e (by omega)
  rw [show r+4*m+a=r+j by omega] at hu
  have hq : 2≤q := by dsimp [q]; omega
  have ht : 4*(a*q)+6≤(3*q+2)*a+3*q := by
    nlinarith only [Nat.mul_le_mul_right (q-2) ha.1,
      show q=q-2+2 by omega,congrArg (fun x => a*x) (show q=q-2+2 by omega)]
  have heq : (3*q+2)*j = 4*((3*q+2)*m)+(3*q+2)*a := by rw [ha.2]; ring
  change hitTime (r+4*m)≤hitTime r+(3*q+2)*m at h
  change hitTime (r+j)≤hitTime (r+4*m)+a*q at hu
  change 4*hitTime (r+j)+6 ≤ 4*hitTime r+(3*q+2)*j+3*q
  omega

/-- The three-period estimate reduces the uniform leading clock
coefficient from 5/8 to 9/16, including the partial final group. -/
theorem three_period_prefix_clock (i : ℕ) :
    16*i+88 ≤ 9*(fastCount i+2)^2+26*(fastCount i+2) := by
  obtain ⟨r,hi,hr⟩ := count_between_hits i
  rw [hr]
  by_cases hsmall : r<2
  · have h : hitTime 1 < hitTime 2 := hitTime_strict (by decide)
    rw [time_two] at h
    interval_cases r
    · rw [show hitTime 0=0 by rfl] at hi; omega
    · omega
  let e := Nat.log 2 (r+2)
  let q := (2:ℕ)^e
  have hlo : q ≤ r+2 := Nat.pow_log_le_self 2 (by omega)
  have hhi : r+2 < 2*q := by
    simpa only [q,e,pow_succ' 2] using Nat.lt_pow_succ_log_self (by decide : 1<2) (r+2)
  have he : 2≤e := by
    by_contra! hh
    have h : q≤2^1 := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    omega
  have hq : 4≤q := Nat.pow_le_pow_right (by decide : 0<2) he
  let j := r+2-q
  have hj : r+2=q+j := by dsimp [j]; omega
  have hp : 2^(e+1)=2*q := pow_succ' 2 e
  have hs := propagate_dyadic_clock 2 10 (by decide) (by
    change 2*hitTime 2+10≤20; rw [time_two]) e he
  change 2*hitTime (q-2)+10≤q^2+q at hs
  have hb := improved_band (q-2) (e+1) j (by rw [hp]; omega)
  rw [hp,show q-2+j=r by omega] at hb
  have hsq : 8*(q^2+3*q*j)+32*q+8*j ≤ 9*(q+j)^2+26*(q+j)+9 := by
    zify
    nlinarith [sq_nonneg ((q:ℤ)-3*j-3)]
  rw [hj]
  nlinarith only [hi,hb,hs,hsq]

/-- Unconditional square-root bound for every raw prefix after time three. -/
theorem three_period_prefix_surplus {k : ℕ} (hk : 3 ≤ k) :
    32*k+976 ≤ 9*(2*oddCount CL7 71 k-k+12)^2 := by
  obtain ⟨i,hi,hj⟩ := locate_block hk
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have hlen := step_length (blockState i)
  rw [blockTime] at hj
  have hc := prefix_surplus_ge_four_shorts i (k-blockTime i) (by omega)
  rw [show blockTime i+(k-blockTime i)=k by omega] at hc
  have hs : 4*fastCount i+12 ≤ 2*oddCount CL7 71 k-k+12 := by omega
  have hb := three_period_prefix_clock i
  have htime : k+4*fastCount i ≤ 8*i+10 := by omega
  exact (show 32*k+976 ≤ 9*(4*fastCount i+12)^2 by nlinarith only [hb,htime]).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2))

/-- Retain the reserve from 65,536 blocks at dyadic ranks. -/
theorem three_period_surplus_arbitrarily_late (H : ℕ) : ∃ k ≥ H,
    4*k+4293132260 ≤ (2*oddCount CL7 71 k-k+3)^2 := by
  let e := H+14
  let q := (2:ℕ)^e
  let r := q-2
  let i := hitTime r
  let k := blockTime (i+1)
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤e by dsimp [e]; omega)
  have hr : H ≤ r := by
    have h : e < q := Nat.lt_two_pow_self
    dsimp only [e] at h; dsimp only [r]; omega
  have hbase : hitTime 16382 < 65536 := by
    by_contra! h
    have hh := fastCount_mono h
    rw [checkpoint_16,(hit_exact 16382).2] at hh
    omega
  have hclock := propagate_dyadic_clock 14 268320770 (by decide) (by
    rw [show (2:ℕ)^14-2=16382 by decide,show ((2:ℕ)^14)^2+2^14=268451840 by decide]
    exact (show ∀ z : ℕ, z<65536 → 2*z+268320770≤268451840 by omega) _ hbase)
    e (by dsimp [e]; omega)
  change 2*i+268320770 ≤ q^2+q at hclock
  have hh := (fast_test i).mp ((prefix_fast_test i).mpr ((hit_exact r).1 ▸ (hitWord r).property))
  have ht := time_identity i
  rw [← fastCount_eq_shortCount,(hit_exact r).2] at ht
  have hk : k=blockTime i+4 := by dsimp only [k]; rw [blockTime,hh]
  have ho := odd_identity (i+1)
  change oddCount CL7 71 k = _ at ho
  have hi : r ≤ i := hitTime_strict.id_le r
  have hqr : r+2=q := by dsimp only [r]; omega
  refine ⟨k,by omega,?_⟩
  have hs : 4*q ≤ 2*oddCount CL7 71 k-k+3 := by omega
  have htime : k+4*q=8*i+15 := by omega
  exact (show 4*k+4293132260 ≤ (4*q)^2 by nlinarith only [hclock,htime]).trans
    (Nat.pow_le_pow_left hs 2)

/-- Earlier clock estimates recovered from the three-period bound. -/
theorem paired_dyadic_clock (e : ℕ) (he : 1 ≤ e) :
    let q := (2:ℕ)^e
    3*hitTime (q-2)+3*q+2 ≤ 2*q^2 := by
  rcases Nat.eq_or_lt_of_le he with h | h
  · subst e; decide +kernel
  have ht := propagate_dyadic_clock 2 10 (by decide) (by
    change 2*hitTime 2+10≤20; rw [time_two]) e h
  dsimp only at ht ⊢
  generalize (2:ℕ)^e=q at ht ⊢
  zify at ht ⊢
  nlinarith [sq_nonneg (2*(q:ℤ)-9)]

theorem paired_prefix_clock (i : ℕ) :
    4*(i+fastCount i+2) ≤ 3*(fastCount i+2)^2+1 := by
  by_cases h : i<64
  · exact (show ∀ j : Fin 64, 4*(j.val+fastCount j.val+2) ≤
      3*(fastCount j.val+2)^2+1 by decide +kernel) ⟨i,h⟩
  have hf : 10≤fastCount i :=
    (show 10≤fastCount 64 by decide +kernel).trans (fastCount_mono (not_lt.mp h))
  nlinarith [three_period_prefix_clock i]

/-- A uniform raw-prefix consequence of the paired clock on the orbit from 71. -/
theorem paired_prefix_surplus {k : ℕ} (hk : 3 ≤ k) :
    let s := 2*oddCount CL7 71 k-k
    8*k ≤ 3*(s+4)^2+112 := by
  obtain ⟨i,hi,hj⟩ := locate_block hk
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have hlen := step_length (blockState i)
  rw [blockTime] at hj
  have hc := prefix_surplus_ge_four_shorts i (k-blockTime i) (by omega)
  rw [show blockTime i+(k-blockTime i) = k by omega] at hc
  let s := 2*oddCount CL7 71 k-k
  change 8*k ≤ 3*(s+4)^2+112
  have hsur : 4*(fastCount i+1) ≤ s+4 := by dsimp [s]; omega
  have hpair := paired_prefix_clock i
  have hh : 8*k+96*(fastCount i)+32 ≤ 48*(fastCount i+2)^2 := by omega
  have hid : 48*(fastCount i+2)^2 = 3*(4*(fastCount i+1))^2+96*(fastCount i)+144 := by ring
  have hbound := Nat.pow_le_pow_left hsur 2
  omega

theorem paired_surplus_arbitrarily_late (H : ℕ) : ∃ k ≥ H,
    3*k+3 ≤ (2*oddCount CL7 71 k-k-1)^2 := by
  obtain ⟨k,hk,h⟩ := three_period_surplus_arbitrarily_late H
  refine ⟨k,hk,?_⟩
  generalize 2*oddCount CL7 71 k-k=z at *
  have hz : z+3≤z-1+4 := by omega
  have := Nat.pow_le_pow_left hz 2
  generalize z-1=y at *
  zify at h this ⊢
  nlinarith [sq_nonneg ((y:ℤ)-12)]

theorem fastCount_dyadic_quadratic (i : ℕ) : 4*i < 3*(fastCount i+2)^2 := by
  have := paired_prefix_clock i
  omega

theorem quadratic_surplus_dyadic {k : ℕ} (hk : 3 ≤ k) :
    let e := 2*oddCount CL7 71 k+6-k
    8*k < 3*(e+8)^2+80 := by
  have hh := paired_prefix_surplus hk
  dsimp only at hh ⊢
  have h : 2*oddCount CL7 71 k-k+4+4 ≤ 2*oddCount CL7 71 k+6-k+8 := by omega
  have := Nat.pow_le_pow_left h 2
  generalize 2*oddCount CL7 71 k-k+4=z at *
  nlinarith only [this,hh,Nat.zero_le z]

theorem surplus_at_arbitrarily_late_stages (H : ℕ) : ∃ k ≥ H,
    3*k+7 ≤ (2*oddCount CL7 71 k+3-k)^2 := by
  obtain ⟨k,hk,h⟩ := three_period_surplus_arbitrarily_late H
  have hp : k ≤ 2*oddCount CL7 71 k := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le] at h
    omega
  exact ⟨k,hk,by rw [show 2*oddCount CL7 71 k+3-k=2*oddCount CL7 71 k-k+3 by omega]; omega⟩

/-! Earlier bounds as corollaries of the three-period estimate. -/

theorem four_wait_bound (r e : ℕ) (hw : r+6 ≤ 2^e) :
    2*(hitTime (r+4)-hitTime r) ≤ 6*2^e+r+8 := by
  have := four_wait_three_periods r e hw
  omega

theorem four_wait_defect (r e : ℕ) (hw : r+6 ≤ 2^e) :
    let a := linear (2*(hitWord r).val+1)
    2*(hitTime (r+4)-hitTime r) ≤ 6*2^e+6+lowIndex (a ^^^ (a >>> 2)) := by
  have := four_wait_three_periods r e hw
  dsimp only
  omega

theorem four_dyadic_clock (e : ℕ) (he : 2 ≤ e) :
    let q := (2:ℕ)^e
    16*hitTime (q-2)+96 ≤ 9*q^2+8*q := by
  have h := propagate_dyadic_clock 2 10 (by decide) (by
    change 2*hitTime 2+10≤20; rw [time_two]) e he
  have hq : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  dsimp only
  nlinarith

theorem four_prefix_clock (i : ℕ) :
    8*i ≤ 5*(fastCount i+2)^2+16*(fastCount i+2) := by
  nlinarith [three_period_prefix_clock i]

theorem four_prefix_surplus {k : ℕ} (hk : 3 ≤ k) :
    16*k ≤ 5*(2*oddCount CL7 71 k-k+15)^2 := by
  have h := three_period_prefix_surplus hk
  generalize 2*oddCount CL7 71 k-k=z at *
  nlinarith only [h,Nat.zero_le z,Nat.zero_le (z^2)]

theorem four_surplus_arbitrarily_late (H : ℕ) : ∃ k ≥ H,
    32*k+1056 ≤ 9*(2*oddCount CL7 71 k-k+3)^2 := by
  obtain ⟨k,hk,h⟩ := three_period_surplus_arbitrarily_late H
  exact ⟨k,hk,by omega⟩

/-- Unconditional square-root excess degree at the monomial checkpoint. -/
theorem monomial_endpoint_uniform (e : ℕ) : let t := (2:ℕ)^e
    let d := Nat.log 2 (digitStep^[51*t] (2^(32*t+2)))
    64*t+2≤d ∧ 128*t≤5*(d+2-64*t)^2 := by
  let t := (2:ℕ)^e
  let z := (2:ℕ)^(32*t+2)
  let v := digitStep^[48*t] z
  let d := Nat.log 2 (digitStep^[51*t] z)
  have ht := monomialHeight_eq (e+4)
  dsimp only at ht
  rw [show (2:ℕ)^(e+4)=16*t by dsimp [t]; rw [pow_add]; ring, monomialHeight,
    show 3*(16*t)=48*t by omega,show 2*(16*t)=32*t by omega,
    show 4*(16*t)=64*t by omega] at ht
  change Nat.log 2 v=64*t+2+fastCount (16*t) at ht
  have hv : 0<v := (height_and_cost (48*t) z (by dsimp [z]; positivity)).1
  have tail := (height_and_cost (3*t) v hv).2
  have cost := shorts_cost (3*t) v
  have hd : d=Nat.log 2 (digitStep^[3*t] v) := by
    dsimp only [d,v]; rw [← Function.iterate_add_apply,show 3*t+48*t=51*t by omega]
  have hs := four_prefix_clock (16*t)
  have hlo : 64*t+2+fastCount (16*t)≤d := by omega
  have hsq := Nat.pow_le_pow_left (show fastCount (16*t)+4≤d+2-64*t by omega) 2
  change 64*t+2≤d ∧ 128*t≤5*(d+2-64*t)^2
  refine ⟨by omega,?_⟩
  nlinarith only [hs,hsq,Nat.zero_le (fastCount (16*t))]

/-- Verify only two interpolating intervals per doubling, carrying the
endpoint into the next band. A successful sweep also returns its last
short count, which pays for further prefixes without any more evaluation. -/
private def bandSweep : ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0,_,_,c => (c,true)
  | m+1,e,v,c =>
    let q := 2^e
    let (mid,x) := dyadicBlocks e v
    let (last,y) := dyadicBlocks e mid
    let (total,ok) := bandSweep m (e+1) last (c+x+y)
    (total, decide (12*q+6 ≤ 13*c+4*(c+x)) &&
      decide (16*q+6 ≤ 13*(c+x)+4*(c+x+y)) && ok)

private theorem interpolate_seventeen {a i b : ℕ} (hi : a ≤ i) (hj : i ≤ b)
    (h : 4*b+6 ≤ 13*fastCount a+4*fastCount b) :
    4*i+6 ≤ 17*fastCount i := by
  have hleft := fastCount_mono hi
  have hright := fastCount_lipschitz i (b-i)
  rw [show i+(b-i) = b by omega] at hright
  omega

private theorem bandSweep_sound (m e c : ℕ)
    (h : bandSweep m e (boundaryAt (2*2^e)) (fastCount (2*2^e))=(c,true)) :
    fastCount (2*2^(e+m))=c ∧
    ∀ i, 2*2^e ≤ i → i < 2*2^(e+m) → 4*i+6 ≤ 17*fastCount i := by
  induction m generalizing e with
  | zero => exact ⟨(Prod.mk.inj h).1,fun i ha hb => by rw [Nat.add_zero] at hb; omega⟩
  | succ m ih =>
    let q := (2:ℕ)^e
    have hval (j : ℕ) : dyadicBlocks e (boundaryAt j) =
        (boundaryAt (j+q),digitShorts q (boundaryAt j)) := by
      rw [dyadicBlocks_spec,boundary_orbit,boundary_orbit,Nat.add_comm j q,
        Function.iterate_add_apply]
    have hs (j : ℕ) : fastCount j+digitShorts q (boundaryAt j)=fastCount (j+q) := by
      rw [Nat.add_comm]; exact shorts_from_71 q j
    have h₂ : 2*2^e+q = 3*q := by change 2*q+q=3*q; omega
    have h₃ : 3*q+q = 2*2^(e+1) := by rw [pow_succ' 2 e]; dsimp [q]; omega
    simp only [bandSweep,hval,hs,h₂,h₃] at h
    generalize hnext : bandSweep m (e+1) (boundaryAt (2*2^(e+1)))
      (fastCount (2*2^(e+1))) = z at h
    obtain ⟨z,ok⟩ := z
    simp only [Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hz,⟨ha,hb⟩,hok⟩ := h
    subst z ok
    obtain ⟨hc,ht⟩ := ih (e+1) hnext
    rw [show e+m.succ=e+1+m by omega]
    refine ⟨hc,fun i hlo hhi => ?_⟩
    by_cases hm : i≤3*q
    · apply interpolate_seventeen hlo hm
      change 12*q+6 ≤ _ at ha
      omega
    by_cases hu : i≤2*2^(e+1)
    · apply interpolate_seventeen (show 3*q ≤ i by omega) hu
      change 16*q+6 ≤ _ at hb
      omega
    exact ht i (by omega) hhi

private def runSweep (m e : ℕ) : ℕ × Bool :=
  let (v,c) := dyadicBlocks (e+1) 4
  bandSweep m e v c

private theorem runSweep_eq (m e : ℕ) :
    runSweep m e = bandSweep m e (boundaryAt (2*2^e)) (fastCount (2*2^e)) := by
  have h := shorts_from_71 (2*2^e) 0
  simp only [show boundaryAt 0=4 by decide,show fastCount 0=0 by rfl,Nat.zero_add,Nat.add_zero] at h
  simp only [runSweep,dyadicBlocks_spec,pow_succ' 2 e,boundary_orbit,h]

set_option maxRecDepth 2048 in
private theorem sweep_certificate : runSweep 11 5=(43418,true) := by decide +kernel

private theorem sweep_result :
    fastCount 131072=43418 ∧ ∀ i, 64 ≤ i → i<131072 → 4*i+6≤17*fastCount i :=
  bandSweep_sound 11 5 43418 ((runSweep_eq 11 5).symm.trans sweep_certificate)

private def firstSeventeen : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | len+1, n, k, c =>
      decide (17*k ≤ 30*c) && firstSeventeen len (CL7 n) (k+1) (c + n%2)

private theorem firstSeventeen_sound (len k : ℕ)
    (h : firstSeventeen len (CL7^[k] 71) k (oddCount CL7 71 k) = true) :
    ∀ j, k ≤ j → j < k+len → 17*j ≤ 30*oddCount CL7 71 j := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    simp only [firstSeventeen, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hlo hhi
    by_cases he : j = k
    · simpa [he] using h.1
    · apply ih (k+1) _ j (by omega) (by omega)
      simpa only [Function.iterate_succ_apply', oddCount] using h.2

set_option maxRecDepth 2048 in
private theorem early_seventeen {k : ℕ} (hk : 3≤k) (hu : k<522) :
    17*k≤30*oddCount CL7 71 k :=
  firstSeventeen_sound 519 3 (by decide +kernel) k hk hu

/-- A uniform lower bound including the partial last block. -/
private theorem latest_short_budget {k : ℕ} (hk : 3≤k) :
    ∃ i, k+4*fastCount i ≤ 8*i+10 ∧ k+4*fastCount i ≤ 2*oddCount CL7 71 k := by
  obtain ⟨i,hi,hj⟩ := locate_block hk
  have ht := time_identity i
  rw [← fastCount_eq_shortCount] at ht
  have hlen := step_length (blockState i)
  rw [blockTime] at hj
  have hc := prefix_surplus_ge_four_shorts i (k-blockTime i) (by omega)
  rw [show blockTime i+(k-blockTime i)=k by omega] at hc
  exact ⟨i,by omega,hc⟩

/-- The minimum odd fraction from length 3 through 1,302,540 is exactly
17/30. The prefix of length 30 attains it. -/
theorem sharp_finite_density :
    oddCount CL7 71 30=17 ∧
    ∀ k, 3≤k → k≤1302540 → 17*k≤30*oddCount CL7 71 k := by
  refine ⟨by decide +kernel,fun k hk hu => ?_⟩
  by_cases he : k<522
  · exact early_seventeen hk he
  obtain ⟨i,ht,hc⟩ := latest_short_budget hk
  by_cases hi : i<131072
  · have := sweep_result.2 i (by omega) hi; omega
  · have hm := fastCount_mono (show 131072 ≤ i by omega)
    rw [sweep_result.1] at hm
    omega

/-- Continue with the requested 11/20 fraction using only the saved
short blocks, even if no further short block is credited. -/
theorem density_through_1736720 {k : ℕ} (hk : 3≤k) (hu : k≤1736720) :
    11*k≤20*oddCount CL7 71 k := by
  by_cases he : k≤1302540
  · have := sharp_finite_density.2 k hk he; omega
  obtain ⟨i,ht,hc⟩ := latest_short_budget hk
  have hm := fastCount_mono (show 131072 ≤ i by omega)
  rw [sweep_result.1] at hm
  omega

/-- Earlier horizons are consequences of the single band certificate. -/
theorem initial_density {k : ℕ} (hk : 3 ≤ k) (hmax : k ≤ 109900) :
    11*k ≤ 20*oddCount CL7 71 k := density_through_1736720 hk (by omega)

theorem density_through_871100 {k : ℕ} (hk : 3≤k) (hend : k≤871100) :
    11*k ≤ 20*oddCount CL7 71 k := density_through_1736720 hk (by omega)

theorem density_through_1029940 {k : ℕ} (hk : 3≤k) (hend : k≤1029940) :
    11*k≤20*oddCount CL7 71 k := density_through_1736720 hk (by omega)

/-! Low-bit collisions on the orbit of 71. A short-block deficit raises the second moment at every fixed width 44t. -/

/-- Number of occurrences of a low-bit word among the first N block states. -/
def lowVisits (w N a : ℕ) : ℕ :=
  ((Finset.range N).filter fun j => boundaryAt j % 2^w = a).card

/-- Number of ordered pairs (including the diagonal) with equal low w bits. -/
def lowCollisions (w N : ℕ) : ℕ := ∑ a ∈ Finset.range (2^w), (lowVisits w N a)^2

private theorem low_histogram (w N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ v, f (v%2^w)=f v) :
    (∑ a ∈ Finset.range (2^w), lowVisits w N a*f a) =
      ∑ j ∈ Finset.range N, f (boundaryAt j) := by
  simp only [lowVisits,Finset.card_filter,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))),hf]

private theorem cube_blocks (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ a b, a%2^(2*n)=b%2^(2*n) → f a=f b) :
    4*cubeSum (2*n) f=blockSum n 0 f+blockSum n 1 f+blockSum n 2 f+blockSum n 3 f := by
  have hr (m : ℕ) (hm : 2*n≤m) : cubeSum (m+1) f=2*cubeSum m f := by
    apply cube_repeat
    intro a
    apply hf
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hm),Nat.zero_add,Nat.mod_mod]
  have ht : cubeSum (2*n+1+1) f=4*cubeSum (2*n) f := by
    rw [hr (2*n+1) (by omega),hr _ le_rfl]; ring
  rw [← ht,cube_split (2*n+1),cube_split (2*n),cube_split (2*n)]
  unfold blockSum
  simp only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.mul_one,Nat.add_assoc,
    Nat.reduceAdd,Nat.add_zero]
  ac_rfl

private theorem uniform_weight_bound (n : ℕ) :
    6^n*cubeSum (2*n) (digitWeight n) ≤ 12*41^n := by
  let f := digitWeight n
  let k := 2*n
  have ha : 4*cubeSum k f=moment n 0+moment n 1+moment n 2+moment n 3 :=
    cube_blocks n f (fun _ _ => weight_mod le_rfl)
  have h := moment_bound n
  have h₀ := h.1
  have h₁ := h.2 1 (by decide) (by decide)
  have h₂ := h.2 2 (by decide) (by decide)
  have h₃ := h.2 3 (by decide) (by decide)
  change 6^n*cubeSum k f ≤ 12*41^n
  have he := congrArg (fun x => 6^n*x) ha
  nlinarith only [he,h₀,h₁,h₂,h₃,Nat.zero_le (41^n)]

private def localDeficit (t v : ℕ) := 4*t+1-digitShorts (22*t) v

private theorem deficit_sq_bound (m : ℕ) : (m+1)^2 ≤ 3*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m<2
    · interval_cases m <;> decide
    rw [pow_succ' 2 m]
    nlinarith [show 2≤m by omega]

private theorem deficit_weight (t v : ℕ) :
    2^(18*t)*(localDeficit t v)^2 ≤ 3*digitWeight (22*t) v := by
  let c := digitShorts (22*t) v
  by_cases h : c≤4*t
  · have hd : localDeficit t v=4*t-c+1 := by unfold localDeficit; dsimp [c] at *; omega
    rw [hd,digitWeight]
    change _ ≤ 3*2^(22*t-c)
    rw [show 22*t-c=18*t+(4*t-c) by omega,pow_add,Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (deficit_sq_bound _)
  · have hd : localDeficit t v=0 := by unfold localDeficit; dsimp [c] at *; omega
    rw [hd]; simp

/-- A uniform second moment on the finite binary cube. This is a
counting inequality, with no randomness assumption on the orbit. -/
theorem deficit_square_sum (t : ℕ) :
    (∑ v ∈ Finset.range (2^(44*t)), (localDeficit t v)^2) ≤ 36*2^(43*t) := by
  let n := 22*t
  let A := (6:ℕ)^n*2^(18*t)
  let S := ∑ v ∈ Finset.range (2^(44*t)), (localDeficit t v)^2
  have hb : A*S ≤ 36*41^n := by
    have hi : 2^(18*t)*S ≤ 3*cubeSum (2*n) (digitWeight n) := by
      dsimp only [S,cubeSum]
      rw [show 2*n=44*t by dsimp [n]; omega,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      exact deficit_weight t v
    calc
      A*S = 6^n*(2^(18*t)*S) := by rw [← Nat.mul_assoc]
      _ ≤ 6^n*(3*cubeSum (2*n) (digitWeight n)) := Nat.mul_le_mul_left _ hi
      _ = 3*(6^n*cubeSum (2*n) (digitWeight n)) := by ring
      _ ≤ 3*(12*41^n) := Nat.mul_le_mul_left _ (uniform_weight_bound n)
      _ = 36*41^n := by ring
  have num : (41:ℕ)^22 ≤ 6^22*2^18*2^43 := by decide +kernel
  have hh := Nat.pow_le_pow_left num t
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at hh
  change 41^n ≤ A*2^(43*t) at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0<A by dsimp [A]; positivity)
  exact hb.trans ((Nat.mul_le_mul_left 36 hh).trans_eq (by ring))

private theorem total_deficit (t N : ℕ)
    (h : 2^(43*t+8)*lowCollisions (44*t) N ≤ N^2) :
    8*(∑ j ∈ Finset.range N, localDeficit t (boundaryAt j)) ≤ 3*N := by
  have hf (v : ℕ) : localDeficit t (v%2^(44*t))=localDeficit t v := by
    unfold localDeficit
    rw [shorts_mod (k:=44*t) (by omega : 2*(22*t)≤44*t) (Nat.mod_mod ..)]
  rw [← low_histogram (44*t) N _ hf]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2^(44*t)))
    (lowVisits (44*t) N) (localDeficit t)
  have hh := hc.trans (Nat.mul_le_mul_left _ (deficit_square_sum t))
  let z := ∑ a ∈ Finset.range (2^(44*t)), lowVisits (44*t) N a*localDeficit t a
  change z^2 ≤ lowCollisions (44*t) N * (36*2^(43*t)) at hh
  rw [pow_add] at h
  apply Nat.mul_self_le_mul_self_iff.mp
  change (8*z)*(8*z)≤3*N*(3*N)
  nlinarith only [h,hh]

/-- Sliding the observation window over every starting block costs only
a boundary term of at most m², even for overlapping windows. -/
private theorem sliding_short_sum (m i : ℕ) :
    (∑ j ∈ Finset.range i, digitShorts m (boundaryAt j)) ≤ m*(fastCount i+m) := by
  have hsum : (∑ j ∈ Finset.range i, digitShorts m (boundaryAt j)) +
      (∑ j ∈ Finset.range i, fastCount j) = ∑ j ∈ Finset.range i, fastCount (j+m) := by
    rw [← Finset.sum_add_distrib]; simp_rw [shorts_from_71]
  have h₁ := Finset.sum_range_add fastCount i m
  have h₂ := Finset.sum_range_add fastCount m i
  rw [Nat.add_comm m i] at h₂
  simp_rw [Nat.add_comm m] at h₂
  have htop : (∑ j ∈ Finset.range m, fastCount (i+j)) ≤ m*(fastCount i+m) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range m, (fastCount i+m) := by
        apply Finset.sum_le_sum
        intro j hj
        have := Finset.mem_range.mp hj
        have := fastCount_lipschitz i j
        omega
      _ = _ := by simp
  omega

/-- Count the same pairs by their first index. The second index can be
any of the N indices, not necessarily a later one. -/
theorem lowCollisions_pairs (w N : ℕ) :
    lowCollisions w N = ∑ i ∈ Finset.range N,
      ((Finset.range N).filter fun j => boundaryAt j%2^w = boundaryAt i%2^w).card := by
  let f := fun v => lowVisits w N (v%2^w)
  have he := low_histogram w N f (fun v => by simp [f])
  change _ = ∑ j ∈ Finset.range N, f (boundaryAt j)
  rw [← he]
  apply Finset.sum_congr rfl
  intro a ha
  dsimp only [f]
  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha),sq]

private theorem collisions_anti {a b : ℕ} (hab : a≤b) (N : ℕ) :
    lowCollisions b N ≤ lowCollisions a N := by
  rw [lowCollisions_pairs,lowCollisions_pairs]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hab) h⟩

/-- One collision estimate controls a dyadic band. -/
theorem fastCount_of_few_collisions (t N i : ℕ) (ht : 0<t)
    (hlo : N≤2*i) (hhi : i≤N) (hsize : 4*((22*t)^2+6*t) ≤ i)
    (hc : 2^(43*t+8)*lowCollisions (44*t) N ≤ N^2) :
    2*i+3 ≤ 11*fastCount i := by
  have hd := total_deficit t N hc
  have hl : (∑ j ∈ Finset.range i, localDeficit t (boundaryAt j)) ≤
      ∑ j ∈ Finset.range N, localDeficit t (boundaryAt j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hhi) (by intros; omega)
  have htally : i*(4*t+1) ≤ (∑ j ∈ Finset.range i, localDeficit t (boundaryAt j)) +
      ∑ j ∈ Finset.range i, digitShorts (22*t) (boundaryAt j) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range i, (4*t+1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        unfold localDeficit
        omega
  have hsl := sliding_short_sum (22*t) i
  have hbudget : 4*(i*(4*t+1)) ≤ 3*i+4*(22*t*(fastCount i+22*t)) := by omega
  apply Nat.le_of_mul_le_mul_left _ ht
  nlinarith only [hbudget,hsize]

/-- It even suffices to find one *fixed* width 44t with collision
probability ≤ 2^(-43t-8) in all sufficiently late dyadic samples. -/
theorem density_of_fixed_collisions
    (h : ∃ t E : ℕ, 0<t ∧ ∀ e≥E,
      2^(43*t+8)*lowCollisions (44*t) (2^e) ≤ (2^e)^2) : Collatz.S.S0102 := by
  obtain ⟨t,E,ht,hE⟩ := h
  apply density_of_fastCount_margin_three
  refine ⟨2^E+4*((22*t)^2+6*t),fun i hi => ?_⟩
  have hp : 0<(2:ℕ)^E := by positivity
  let e := Nat.log 2 i
  have hlo : 2^e ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hhi : i < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) i
  have he : E≤e+1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) hh.le
    omega
  exact fastCount_of_few_collisions t (2^(e+1)) i ht (by rw [pow_succ']; omega)
    hhi.le (by omega) (hE _ he)

private theorem quadratic_fits (e : ℕ) (he : 32≤e) :
    8*((22*e)^2+6*e) ≤ 2^e := by
  induction e,he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ' 2 e]
    nlinarith [show 32≤e from he]

/-- Quasi-linear ordered-pair counts on the bottom e bits at length 2^e suffice. -/
theorem density_of_low_collisions
    (h : ∃ B E : ℕ, ∀ e≥E, lowCollisions e (2^e) ≤ 2^(e+e/45+B)) : Collatz.S.S0102 := by
  obtain ⟨B,E,hE⟩ := h
  let M := max E (2000*(B+51))
  apply density_of_fastCount_margin_three
  refine ⟨2^M,fun i hi => ?_⟩
  have hp : 0<(2:ℕ)^M := by positivity
  let d := Nat.log 2 i
  let e := d+1
  have hlo : 2^d ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hhi : i < 2^e := Nat.lt_pow_succ_log_self (by decide) i
  have he : M≤e := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) hh.le
    omega
  have hlarge := (le_max_right E (2000*(B+51))).trans he
  have hhalf : 2^e≤2*i := by dsimp only [e]; rw [pow_succ']; omega
  let t := (e+43)/44
  have ht : 0<t ∧ e≤44*t ∧ t≤e ∧ 43*t+8+(e+e/45+B)≤e*2 := by dsimp only [t]; omega
  have hsize : 4*((22*t)^2+6*t) ≤ i := by
    have hh := quadratic_fits e (by omega)
    have := Nat.pow_le_pow_left (show 22*t≤22*e by omega) 2
    omega
  refine fastCount_of_few_collisions t (2^e) i ht.1 hhalf hhi.le hsize ?_
  have hc := (collisions_anti ht.2.1 (2^e)).trans (hE e ((le_max_left ..).trans he))
  apply (Nat.mul_le_mul_left (2^(43*t+8)) hc).trans
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0<2) ht.2.2.2

/-- Consequently, any genuine counterexample forces superlinear
collision counts at unbounded scales, on this same single orbit. -/
theorem many_low_collisions_of_failure (h : ¬ Collatz.S.S0102) (B E : ℕ) :
    ∃ e≥E, 2^(e+e/45+B) < lowCollisions e (2^e) := by
  by_contra! hs
  exact h (density_of_low_collisions ⟨B,E,hs⟩)

private theorem abundant_low_word (e B : ℕ)
    (h : 2^(e+e/45+B) < lowCollisions e (2^e)) :
    ∃ a < 2^e, 2^(e/45+B) < lowVisits e (2^e) a := by
  by_contra! hs
  apply (not_le.mpr h)
  rw [lowCollisions_pairs]
  calc
    _ ≤ ∑ _i ∈ Finset.range (2^e), 2^(e/45+B) := by
      apply Finset.sum_le_sum
      intro i _
      exact hs _ (Nat.mod_lt _ (by positivity))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul,← pow_add,Nat.add_assoc]

private theorem digit_copy {e i j : ℕ} (hp : boundaryAt i%2^e=boundaryAt j%2^e)
    (d : ℕ) (hd : d < e/2) : boundaryAt (i+d)%4 = boundaryAt (j+d)%4 := by
  have hc := shorts_cost d (boundaryAt i)
  have hm := (digit_prefix_iff d (boundaryAt i) (boundaryAt j)).mpr
    (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : bitsUsed d (boundaryAt i)+2 ≤ e)) hp)
  have hstep (x : ℕ) : boundaryAt (x+d)=digitStep^[d] (boundaryAt x) := by
    rw [boundary_orbit,boundary_orbit,Nat.add_comm,Function.iterate_add_apply]
  rw [hstep,hstep]
  exact hm d le_rfl

/-- Failure would force the very same length-⌊e/2⌋ digit string to
start at more than 2^(⌊e/45⌋+B) positions before 2^e. Those positions
also share the same low e bits, a stronger requirement than agreement
of their digits alone. Positions may overlap. -/
theorem repeated_string_of_failure (h : ¬ Collatz.S.S0102) (B E : ℕ) :
    ∃ e≥E, ∃ A : Finset ℕ, A ⊆ Finset.range (2^e) ∧ 2^(e/45+B) < A.card ∧
      ∀ i ∈ A, ∀ j ∈ A, boundaryAt i%2^e = boundaryAt j%2^e ∧
        ∀ d < e/2, boundaryAt (i+d)%4 = boundaryAt (j+d)%4 := by
  obtain ⟨e,he,hc⟩ := many_low_collisions_of_failure h B E
  obtain ⟨a,_,ha⟩ := abundant_low_word e B hc
  let A := (Finset.range (2^e)).filter fun j => boundaryAt j%2^e = a
  refine ⟨e,he,A,Finset.filter_subset _ _,ha,?_⟩
  intro i hi j hj
  have hp : boundaryAt i%2^e=boundaryAt j%2^e :=
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  exact ⟨hp,digit_copy hp⟩

/-! An exact second moment controls atypical representatives without counting duplicates. -/

private def shortSquares (n d : ℕ) := blockSum n d (fun v => digitShorts n v ^ 2)

private theorem ss_zero (n : ℕ) :
    shortSquares (n+1) 0 = 2*(shortSquares n 0+shortSquares n 2) +
      4*(shortSum n 0+shortSum n 2)+4^(n+1) := by
  have hs : ∀ a b : ℕ, a%2^(2*n)=b%2^(2*n) →
      digitShorts n a ^ 2=digitShorts n b ^ 2 :=
    fun _ _ h => congrArg (· ^ 2) (shorts_mod le_rfl h)
  unfold shortSquares shortSum
  rw [← sum_step_zero n _ hs,show 4*(blockSum n 0 (digitShorts n)+blockSum n 2 (digitShorts n)) =
    2*(2*(blockSum n 0 (digitShorts n)+blockSum n 2 (digitShorts n))) by ring,
    ← sum_step_zero n (digitShorts n) (fun _ _ => shorts_mod le_rfl)]
  have he : 4^(n+1) = ∑ _i ∈ Finset.range (2^(2*(n+1))), (1:ℕ) := by
    rw [pow_mul]; simp
  unfold blockSum cubeSum
  rw [he,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [digitShorts,Nat.add_zero,Nat.mul_mod_right,↓reduceIte]
  ring

private theorem ss_long (n d : ℕ) (hd : 0<d) (hf : d<4) :
    shortSquares (n+1) d = shortSquares n 0+shortSquares n 1+
      shortSquares n 2+shortSquares n 3 := by
  unfold shortSquares
  rw [← sum_step_nonzero n d hd hf _ (fun _ _ h => congrArg (· ^ 2) (shorts_mod le_rfl h))]
  unfold blockSum
  apply congrArg (cubeSum _)
  funext a
  change digitShorts (n+1) (4*a+d)^2=digitShorts n (digitStep (4*a+d))^2
  rw [digitShorts,ite_eq_right (by omega : (4*a+d)%4≠0),Nat.zero_add]

private theorem shortSquares_exact (n : ℕ) :
    81*shortSquares n 0+96*n+24 = (9*n^2+78*n+24)*4^n ∧
    ∀ d, 0<d → d<4 →
      81*shortSquares n d+36*4^n = (9*n^2+6*n)*4^n+48*n+36 := by
  induction n with
  | zero => simp [shortSquares,blockSum,cubeSum,digitShorts]
  | succ n ih =>
    have h₀ := ih.1
    have h₁ := ih.2 1 (by decide) (by decide)
    have h₂ := ih.2 2 (by decide) (by decide)
    have h₃ := ih.2 3 (by decide) (by decide)
    constructor
    · rw [ss_zero,pow_succ' 4 n]
      nlinarith only [h₀,h₂,(shortSum_exact n).1,(shortSum_exact n).2 2 (by decide) (by decide)]
    · intro d hd hf
      rw [ss_long n d hd hf,pow_succ' 4 n]
      nlinarith only [h₀,h₁,h₂,h₃]

private def deviation (m v : ℕ) := (m-3*digitShorts m v)+(3*digitShorts m v-m)

private theorem deviation_id (n v : ℕ) :
    deviation n v^2+6*n*digitShorts n v = n^2+9*digitShorts n v^2 := by
  let c := digitShorts n v
  change (n-3*c+(3*c-n))^2+6*n*c = n^2+9*c^2
  rcases le_total n (3*c) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add]
    have he : 3*c-n+n=3*c := by omega
    nlinarith [congrArg (· ^ 2) he,congrArg (fun z => z*n) he]
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero]
    have he : n-3*c+3*c=n := by omega
    nlinarith [congrArg (· ^ 2) he,congrArg (fun z => z*c) he]

/-- Over every binary word of width 2n, the mean square of the
deviation 3·shorts−n is exactly (30n−21+(6n+21)/4^n)/9. -/
theorem exact_square_deviation (n : ℕ) :
    9*(∑ v ∈ Finset.range (2^(2*n)), deviation n v^2) + 21*4^n =
      30*n*4^n+6*n+21 := by
  have hm := cube_blocks n (digitShorts n) (fun _ _ => shorts_mod le_rfl)
  have hq := cube_blocks n (fun v => digitShorts n v ^ 2)
    (fun _ _ h => congrArg (· ^ 2) (shorts_mod le_rfl h))
  change _ = shortSum n 0+shortSum n 1+shortSum n 2+shortSum n 3 at hm
  change _ = shortSquares n 0+shortSquares n 1+shortSquares n 2+shortSquares n 3 at hq
  have hm' : 36*cubeSum (2*n) (digitShorts n)+4*4^n=12*n*4^n+4 := by
    obtain ⟨h₀,h⟩ := shortSum_exact n
    nlinarith only [hm,h₀,h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide)]
  have hq' : 324*cubeSum (2*n) (fun v => digitShorts n v^2)+84*4^n =
      (36*n^2+96*n)*4^n+48*n+84 := by
    obtain ⟨h₀,h⟩ := shortSquares_exact n
    nlinarith only [hq,h₀,h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide)]
  have hh := Finset.sum_congr (s₁:=Finset.range (2^(2*n))) rfl
    (fun v _ => deviation_id n v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul,
    show (2:ℕ)^(2*n)=4^n by rw [pow_mul]; rfl] at hh
  simp only [cubeSum,show (2:ℕ)^(2*n)=4^n by rw [pow_mul]; rfl] at hm' hq' ⊢
  nlinarith only [hh,hq',congrArg (fun z => z*n) hm']

private theorem square_deviation_bound (n w : ℕ) (hw : 2*n≤w) :
    cubeSum w (fun v => deviation n v^2) ≤ 4*n*2^w := by
  induction w,hw using Nat.le_induction with
  | base =>
    have h := exact_square_deviation n
    have le : n < 4^n := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide : 2≤4) n)
    unfold cubeSum
    simp only [show (2:ℕ)^(2*n)=4^n by rw [pow_mul]; rfl] at h ⊢
    nlinarith only [h,le,show 0<(4:ℕ)^n by positivity,Nat.zero_le (n*4^n)]
  | succ w hw ih =>
    have hr (a : ℕ) : deviation n (2^w+a)^2=deviation n a^2 := by
      have hm : (2^w+a)%2^w=a%2^w := by rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
      unfold deviation
      rw [shorts_mod hw hm]
    rw [cube_repeat w _ hr,pow_succ' 2 w]
    nlinarith only [ih]

/-- Only the support of the low-bit histogram. Each observed residue
contributes once, regardless of its number of occurrences. -/
def lowWords (w i : ℕ) : Finset ℕ :=
  (Finset.range i).image (fun j => boundaryAt j % 2^w)

private theorem lowWords_subset (w i : ℕ) : lowWords w i ⊆ Finset.range (2^w) := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))

private theorem representative_sum (w i n : ℕ) (hw : 2*n≤w) :
    (∑ a ∈ lowWords w i, digitShorts n a) ≤ n*(fastCount i+n) := by
  have hf (v : ℕ) : digitShorts n (v%2^w)=digitShorts n v := shorts_mod hw (Nat.mod_mod ..)
  apply le_trans _ (sliding_short_sum n i)
  rw [← low_histogram w i _ hf]
  apply le_trans _ (Finset.sum_le_sum_of_subset (lowWords_subset w i))
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨j,hj,h⟩ := Finset.mem_image.mp ha
  have ho : 0<lowVisits w i a := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
  exact Nat.le_mul_of_pos_left _ ho

/-- Distinct low words bound the short count, up to sliding error. -/
theorem support_inequality (w i n : ℕ) (hw : 2*n≤w) :
    (n*(lowWords w i).card - 3*(n*(fastCount i+n)))^2 ≤ i*(4*n*2^w) := by
  let A := lowWords w i
  have hA : A.card ≤ i := (Finset.card_image_le (s:=Finset.range i)
    (f:=fun j => boundaryAt j % 2^w)).trans_eq (Finset.card_range i)
  have hh : n*A.card ≤ (∑ a ∈ A, deviation n a)+3*(∑ a ∈ A, digitShorts n a) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _a ∈ A, n := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun a _ => by unfold deviation; omega)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (deviation n)
  simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at hc
  have ht := representative_sum w i n hw
  change (∑ a ∈ A, digitShorts n a) ≤ _ at ht
  change (n*A.card - 3*(n*(fastCount i+n)))^2 ≤ _
  apply (Nat.pow_le_pow_left (show n*A.card - 3*(n*(fastCount i+n)) ≤
      ∑ a ∈ A, deviation n a by omega) 2).trans
  exact hc.trans (Nat.mul_le_mul hA
    ((Finset.sum_le_sum_of_subset (lowWords_subset w i)).trans (square_deviation_bound n w hw)))

private theorem support_margin (w i n : ℕ) (hw : 2*n≤w)
    (hn : 0<n) (hi : 8192*n ≤ i) (hscale : 262144*2^w ≤ n*i)
    (h : 11*i ≤ 20*(lowWords w i).card) : 2*i+3 ≤ 11*fastCount i := by
  let z := n*(lowWords w i).card - 3*(n*(fastCount i+n))
  have hh : z^2 ≤ i*(4*n*2^w) := support_inequality w i n hw
  have hs : (256*z)^2 ≤ (n*i)^2 := by
    calc
      _ ≤ 256^2*(i*(4*n*2^w)) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hh
      _ = n*i*(262144*2^w) := by ring
      _ ≤ n*i*(n*i) := Nat.mul_le_mul_left _ hscale
      _ = _ := by ring
  rw [sq,sq,Nat.mul_self_le_mul_self_iff] at hs
  have hlin : 256*(lowWords w i).card ≤ 768*(fastCount i+n)+i := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n)
    have hh' : n*(lowWords w i).card ≤ z+3*(n*(fastCount i+n)) := by dsimp [z]; omega
    nlinarith only [hs,hh']
  omega

private theorem support_grow {w v : ℕ} (i : ℕ) (hv : w≤v) :
    (lowWords w i).card ≤ (lowWords v i).card := by
  have he : (lowWords v i).image (· % 2^w) = lowWords w i := by
    simp only [lowWords,Finset.image_image,Function.comp_def,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)]
  rw [← he]
  exact Finset.card_image_le

private theorem support_lipschitz (w i j : ℕ) (h : i≤j) :
    (lowWords w i).card ≤ (lowWords w j).card ∧
    (lowWords w j).card ≤ (lowWords w i).card+(j-i) := by
  refine ⟨Finset.card_le_card (Finset.image_mono _ (Finset.range_mono h)),?_⟩
  have hu : Finset.range j=Finset.range i ∪ (Finset.range (j-i)).map (addLeftEmbedding i) :=
    (congrArg Finset.range (Nat.add_sub_of_le h)).symm.trans (Finset.range_add_eq_union ..)
  unfold lowWords
  rw [hu,Finset.image_union]
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add_left
  exact (Finset.card_image_le.trans_eq (Finset.card_map _)).trans_eq (Finset.card_range _)

/-- The extra bits can tend to infinity. At the scale N = 2^e the
number of available labels can grow on the order of N log N. -/
def sampleWidth (e : ℕ) := e+1+(Nat.log 2 e-22)

/-- 71% distinct labels suffice, even with the rest concentrated. -/
theorem density_of_distinct_words
    (h : ∃ E : ℕ, ∀ e≥E, 71*2^e ≤ 100*(lowWords (sampleWidth e) (2^e)).card) :
    Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  let M := max E (2^22)
  apply density_of_fastCount_margin_three
  refine ⟨2^M,fun i hi => ?_⟩
  let e := Nat.log 2 i
  have hp : 0<(2:ℕ)^M := by positivity
  have hlo : 2^e ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hhi : i < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) i
  have he : M≤e := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤M by omega)
    omega
  have hlarge : 2^22≤e := (le_max_right ..).trans he
  let w := sampleWidth (e+1)
  have hg : sampleWidth e ≤ w := by
    have hlog : Nat.log 2 e ≤ Nat.log 2 (e+1) := Nat.log_mono_right (Nat.le_succ e)
    dsimp only [w,sampleWidth]; omega
  have h₁ := hE e ((le_max_left ..).trans he)
  have h₂ := hE (e+1) (by have := (le_max_left E (2^22)).trans he; omega)
  have h₃ := support_grow (2^e) hg
  have h₄ := (support_lipschitz w _ _ hlo).1
  have h₅ := (support_lipschitz w _ _ hhi.le).2
  have hs : 11*i ≤ 20*(lowWords w i).card := by
    change 71*2^(e+1) ≤ 100*(lowWords w (2^(e+1))).card at h₂
    rw [pow_succ' 2 e] at h₂ h₅ hhi
    omega
  let d := Nat.log 2 (e+1)-22
  let n := 2^(20+d)
  have hn : 4*n ≤ e+1 := by
    have hl : 22 ≤ Nat.log 2 (e+1) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    calc
      _ = 2^(2+(20+d)) := by rw [pow_add]; rfl
      _ = 2^Nat.log 2 (e+1) := by congr 1; dsimp only [d]; omega
      _ ≤ _ := Nat.pow_log_le_self _ (by omega)
  have heq : w=e+(2+d) := by dsimp only [w,sampleWidth,d]; omega
  apply support_margin w i n (by omega) (by dsimp only [n]; positivity) _ _ hs
  · have hh := quadratic_fits e (by omega)
    nlinarith only [hh,hlo,hn,hlarge]
  · rw [heq,pow_add,pow_add 2 2 d]
    dsimp only [n]
    rw [pow_add 2 20 d]
    calc
      _ = (2^20*2^d)*2^e := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlo

/-- In particular one may use *any* fixed number of extra low bits. -/
theorem density_of_fixed_extra_bits (c : ℕ)
    (h : ∃ E : ℕ, ∀ e≥E, 71*2^e ≤ 100*(lowWords (e+c) (2^e)).card) :
    Collatz.S.S0102 := by
  obtain ⟨E,hE⟩ := h
  apply density_of_distinct_words
  refine ⟨max E (2^(c+22)),fun e he => ?_⟩
  have ht : 2^(c+22) ≤ e := (le_max_right ..).trans he
  have hl : c+22 ≤ Nat.log 2 e := (Nat.le_log_iff_pow_le (by decide)
    (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) ht))).mpr ht
  exact (hE _ ((le_max_left ..).trans he)).trans (Nat.mul_le_mul_left _
    (support_grow _ (by unfold sampleWidth; omega)))

/-! Count positions in frequent classes to exclude isolated high multiplicities. -/

/-- Positions (not classes) whose bottom w bits occur more than K times
among the N observations. -/
def crowded (w N K : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun j => K < lowVisits w N (boundaryAt j % 2^w)

private def thinFlag (t a : ℕ) : ℕ := if digitShorts (44*t) a < 9*t then 1 else 0

private theorem thinFlag_mod (t v : ℕ) : thinFlag t (v%2^(88*t))=thinFlag t v := by
  unfold thinFlag
  rw [shorts_mod (k:=88*t) (by omega : 2*(44*t)≤88*t) (Nat.mod_mod ..)]

/-- Fewer than 9t shorts in 44t steps occurs on a fraction at most
12 / 2^t of all 88t-bit words. -/
private theorem thinFlag_sum (t : ℕ) :
    cubeSum (88*t) (thinFlag t) ≤ 12*2^(87*t) := by
  let n := 44*t
  have hs : 2^(35*t)*cubeSum (88*t) (thinFlag t) ≤ cubeSum (2*n) (digitWeight n) := by
    unfold cubeSum
    rw [Finset.mul_sum,show 2*n=88*t by dsimp [n]; omega]
    apply Finset.sum_le_sum
    intro a _
    unfold thinFlag digitWeight
    split
    · rw [Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
    · rw [Nat.mul_zero]; exact Nat.zero_le _
  have num : (41:ℕ)^44 ≤ 6^44*2^35*2^87 := by decide +kernel
  have hb := Nat.pow_le_pow_left num t
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at hb
  change 41^n ≤ 6^n*2^(35*t)*2^(87*t) at hb
  apply Nat.le_of_mul_le_mul_left _ (show 0<6^n*2^(35*t) by positivity)
  rw [Nat.mul_assoc (6^n)]
  exact (Nat.mul_le_mul_left _ hs).trans ((uniform_weight_bound n).trans
    ((Nat.mul_le_mul_left 12 hb).trans_eq (by ring)))

private theorem visits_refine {w e : ℕ} (he : e≤w) (N v : ℕ) :
    lowVisits w N (v%2^w) ≤ lowVisits e N (v%2^e) := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 he) h⟩

/-- Charge each eligible long word at most K times. -/
private theorem thin_position_bound (e N K t : ℕ) (he : e≤88*t) :
    (∑ j ∈ Finset.range N, thinFlag t (boundaryAt j)) ≤
      (crowded e N K).card + K*(12*2^(87*t)) := by
  let w := 88*t
  let f := fun a => if lowVisits w N (a%2^w) ≤ K then thinFlag t a else 0
  have hf (a : ℕ) : f (a%2^w) = f a := by
    simp only [f,w,Nat.mod_mod,thinFlag_mod]
  have small : (∑ j ∈ Finset.range N, f (boundaryAt j)) ≤ K*(12*2^(87*t)) := by
    rw [← low_histogram w N _ hf]
    apply le_trans _ (Nat.mul_le_mul_left K (thinFlag_sum t))
    unfold cubeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have hw : a<2^w := Finset.mem_range.mp ha
    dsimp only [f]
    rw [Nat.mod_eq_of_lt hw]
    split
    · exact Nat.mul_le_mul_right _ ‹_›
    · rw [Nat.mul_zero]; omega
  apply le_trans _ (Nat.add_le_add_left small _)
  unfold crowded
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split
  · unfold thinFlag; split <;> omega
  · rename_i hn
    have hl := (visits_refine he N (boundaryAt j)).trans (not_lt.mp hn)
    dsimp only [f]
    rw [ite_eq_left hl,Nat.zero_add]

private theorem thin_short_budget (i t : ℕ) (ht : 0<t) :
    9*i ≤ 9*(∑ j ∈ Finset.range i, thinFlag t (boundaryAt j)) + 44*(fastCount i+44*t) := by
  have hs : 9*t*i ≤ 9*t*(∑ j ∈ Finset.range i, thinFlag t (boundaryAt j)) +
      ∑ j ∈ Finset.range i, digitShorts (44*t) (boundaryAt j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range i, 9*t := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        unfold thinFlag
        split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
  have hh := sliding_short_sum (44*t) i
  apply Nat.le_of_mul_le_mul_left _ ht
  nlinarith only [hs,hh]

/-- Allow arbitrary multiplicities on 1/19 of the positions. -/
theorem fastCount_of_few_crowded (e i : ℕ) (he : 100000≤e)
    (h₁ : 2^e≤2*i) (h₂ : i≤2^e)
    (hc : 19*(crowded e (2^e) (2^(e/100))).card ≤ 2^e) :
    2*i+3 ≤ 11*fastCount i := by
  let t := (e+87)/88
  have htop : 0<t ∧ e≤88*t ∧ t≤e ∧ 14+e/100+87*t≤e := by dsimp only [t]; omega
  have hbound : 1024*(2^(e/100)*(12*2^(87*t))) ≤ 2^e := by
    calc
      _ = (1024*12)*(2^(e/100)*2^(87*t)) := by ring
      _ ≤ 2^14*(2^(e/100)*2^(87*t)) := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(14+e/100+87*t) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) htop.2.2.2
  have hu := thin_position_bound e (2^e) (2^(e/100)) t htop.2.1
  have hl : (∑ j ∈ Finset.range i, thinFlag t (boundaryAt j)) ≤
      ∑ j ∈ Finset.range (2^e), thinFlag t (boundaryAt j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h₂)
  have hsize : 100000*(t+1) ≤ i := by
    have hh := quadratic_fits e (by omega)
    have ht := htop.2.2.1
    nlinarith only [h₁,hh,ht,he]
  have := thin_short_budget i t htop.1
  omega

/-- Failure forces over 1/19 of positions into large classes at unbounded scales. -/
theorem crowded_mass_of_failure (h : ¬ Collatz.S.S0102) (E : ℕ) :
    ∃ e≥E, 2^e < 19*(crowded e (2^e) (2^(e/100))).card := by
  by_contra! hs
  apply h
  let M := max E 100000
  apply density_of_fastCount_margin_three
  refine ⟨2^M,fun i hi => ?_⟩
  have hp : 0<(2:ℕ)^M := by positivity
  let d := Nat.log 2 i
  have hl : 2^d ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hu : i < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) i
  have he : M≤d+1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) hh.le
    omega
  exact fastCount_of_few_crowded (d+1) i ((le_max_right ..).trans he)
    (by rw [pow_succ']; omega) hu.le (hs _ ((le_max_left ..).trans he))

/-- More than K earlier occurrences of the same w-bit pattern, ignoring
the D most recent positions. -/
def distantRepeats (w N K D : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun j => K < lowVisits w (j-D) (boundaryAt j % 2^w)

/-- An ordered class with at most K earlier members outside the most
recent D positions contains at most K+D+1 members. -/
private theorem first_entries (A : Finset ℕ) (K D : ℕ)
    (h : ∀ i ∈ A, (A.filter fun j => j < i-D).card ≤ K) :
    A.card ≤ K+D+1 := by
  by_cases ha : A.Nonempty
  · let b := A.max' ha
    have hu : A ⊆ (A.filter fun j => j < b-D) ∪ Finset.Icc (b-D) b := by
      intro j hj
      by_cases hl : j < b-D
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨not_lt.mp hl,Finset.le_max' A j hj⟩)
    have := (Finset.card_le_card hu).trans (Finset.card_union_le ..)
    rw [Nat.card_Icc] at this
    have := h b (Finset.max'_mem A ha)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

private theorem charge_crowd {w N H L : ℕ} {A : Finset ℕ}
    (ha : A ⊆ crowded w N H)
    (hl : ∀ a, (A.filter fun j => boundaryAt j % 2^w = a).card ≤ L) :
    H*A.card ≤ N*L := by
  calc
    _ = ∑ _j ∈ A, H := by simp [mul_comm]
    _ ≤ ∑ j ∈ A, lowVisits w N (boundaryAt j % 2^w) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.mem_filter.mp (ha hj)).2.le
    _ = ∑ i ∈ Finset.range N, (A.filter fun j => boundaryAt j % 2^w = boundaryAt i % 2^w).card := by
      simp only [lowVisits,Finset.card_filter]
      rw [Finset.sum_comm]
      simp only [eq_comm]
    _ ≤ ∑ _i ∈ Finset.range N, L := Finset.sum_le_sum fun i _ => hl _
    _ = _ := by simp

/-- Even after ignoring the last D positions, at most K+D+1 members
of a frequent class can fail the earlier-copy test. -/
theorem distant_exception_bound (w N H K D : ℕ) :
    H*((crowded w N H) \ (distantRepeats w N K D)).card ≤ N*(K+D+1) := by
  apply charge_crowd Finset.sdiff_subset
  intro a
  apply first_entries
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hi
  have hl : lowVisits w (i-D) a ≤ K := by
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,by rwa [he]⟩)
  apply le_trans _ hl
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,lt⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,(Finset.mem_filter.mp hj).2⟩

/-- Over 5% of positions must have more than K earlier matches beyond distance K. -/
theorem distant_repeats_of_failure (h : ¬ Collatz.S.S0102) (E : ℕ) :
    ∃ e≥E, let K := 2^(e/100-10)
           2^e < 20*(distantRepeats e (2^e) K K).card := by
  obtain ⟨e,he,hc⟩ := crowded_mass_of_failure h (max E 1100)
  refine ⟨e,(le_max_left ..).trans he,?_⟩
  have he' : 1100 ≤ e := (le_max_right ..).trans he
  let K := 2^(e/100-10)
  let A := crowded e (2^e) (2^(e/100))
  let B := distantRepeats e (2^e) K K
  have hs : 400*(K+K+1) ≤ 2^(e/100) := by
    have hk : 2 ≤ K := Nat.le_self_pow (by omega : e/100-10 ≠ 0) 2
    have hh : 2^(e/100) = 1024*K := by
      rw [show e/100 = 10+(e/100-10) by omega,pow_add]
      rfl
    omega
  have hx : 400*(A \ B).card ≤ 2^e := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<K+K+1)
    calc
      _ = 400*(K+K+1)*(A \ B).card := by ring
      _ ≤ 2^(e/100)*(A \ B).card := Nat.mul_le_mul_right _ hs
      _ ≤ _ := (distant_exception_bound ..).trans_eq (Nat.mul_comm ..)
  have hu : A.card ≤ (A \ B).card+B.card := by
    calc
      _ ≤ ((A \ B) ∪ B).card := Finset.card_le_card fun j hj =>
        Finset.mem_union.mpr (or_iff_not_imp_right.mpr fun hn => Finset.mem_sdiff.mpr ⟨hj,hn⟩)
      _ ≤ _ := Finset.card_union_le ..
  change 2^e < 19*A.card at hc
  change 2^e < 20*B.card
  omega

/-- Past copies of the next ⌊e/2⌋ digits with starting points at least e apart. -/
theorem disjoint_copies_of_failure (h : ¬ Collatz.S.S0102) (E : ℕ) :
    ∃ e≥E, ∃ A : Finset ℕ, A ⊆ Finset.range (2^e) ∧ 2^e < 20*A.card ∧
      ∀ i ∈ A, ∃ T : Finset ℕ, 2^(e/100-10)/e < T.card ∧
        (∀ j ∈ T, j+e < i ∧ boundaryAt j%2^e = boundaryAt i%2^e ∧
          ∀ d < e/2, boundaryAt (j+d)%4 = boundaryAt (i+d)%4) ∧
        ∀ j ∈ T, ∀ k ∈ T, j<k → j+e≤k := by
  obtain ⟨e,he,hc⟩ := distant_repeats_of_failure h (max E 4200)
  have he' : 4200 ≤ e := (le_max_right ..).trans he
  let K := 2^(e/100-10)
  have hk : e ≤ K := by
    have hf := quadratic_fits (e/100-10) (by omega)
    have hh : e ≤ 100*(e/100-10)+1100 := by omega
    have hz : 32≤e/100-10 := by omega
    unfold K
    generalize e/100-10=z at hf hh hz ⊢
    nlinarith only [hf,hh,hz]
  refine ⟨e,(le_max_left ..).trans he,distantRepeats e (2^e) K K,Finset.filter_subset _ _,hc,?_⟩
  intro i hi
  let S := (Finset.range (i-K)).filter fun j => boundaryAt j%2^e = boundaryAt i%2^e
  have hS : K < S.card := (Finset.mem_filter.mp hi).2
  obtain ⟨r,_,hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=S) (t:=Finset.range e) (f:=fun j => j%e) (n:=K/e)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (by rw [Finset.card_range]; exact lt_of_le_of_lt (Nat.mul_div_le K e) hS)
  refine ⟨_,hr,?_,?_⟩
  · intro j hj
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
    have := Finset.mem_range.mp hj
    exact ⟨by omega,hp,digit_copy hp⟩
  · intro j hj k hk' hjk
    have hm : j ≡ k [MOD e] :=
      (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk').2.symm
    have := Nat.le_of_dvd (by omega : 0<k-j) ((Nat.modEq_iff_dvd' hjk.le).mp hm)
    omega

/-- Discard the first K occurrences per color and word after the cutoff R. -/
theorem colored_recurrence {α : Type} [DecidableEq α] (C : Finset α) (f : ℕ → α)
    (w N H K R : ℕ) (hf : ∀ i < N, f i ∈ C) (hh : 400*(C.card*(K+R+1)) ≤ H)
    (hc : N < 19*(crowded w N H).card) :
    ∃ A ⊆ Finset.range N, N < 20*A.card ∧
      ∀ i ∈ A, ∃ T : Finset ℕ, K < T.card ∧ ∀ j ∈ T, R≤j ∧ j < i ∧ f j=f i ∧
        boundaryAt j%2^w = boundaryAt i%2^w := by
  let S := crowded w N H
  let past := fun i => (Finset.Ico R i).filter fun j =>
    f j=f i ∧ boundaryAt j%2^w = boundaryAt i%2^w
  let A := S.filter fun i => K<(past i).card
  let B := S \ A
  have hb : H*B.card ≤ N*(C.card*(K+R+1)) := by
    apply charge_crowd (show B⊆S from Finset.sdiff_subset)
    intro a
    let U := B.filter fun j => boundaryAt j%2^w=a
    have hm : Set.MapsTo f (↑U) (↑C) := fun j hj =>
      hf j (Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1).1)
    change U.card ≤ _
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply le_trans (Finset.sum_le_sum (g:=fun _ => K+R+1) ?_) (by simp)
    intro c _
    apply first_entries _ (K+R) 0
    intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    have hsmall : (past i).card ≤ K := by
      by_contra! hn
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hn⟩)
    let V := (U.filter fun j => f j=c).filter fun j => j < i
    have sub : V ⊆ Finset.range R ∪ past i := by
      intro j hj
      obtain ⟨hj,hl⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj,hf'⟩ := Finset.mem_filter.mp hj
      by_cases ht : j<R
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr ht)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hf'.trans hi'.symm,
            (Finset.mem_filter.mp hj).2.trans he.symm⟩)
    have hs := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    rw [Finset.card_range] at hs
    change V.card ≤ _
    omega
  have hl : 400*B.card ≤ N := by
    by_cases hp : C.card*(K+R+1)=0
    · have hN : N ≠ 0 := by intro hn; subst N; simp [crowded] at hc
      have := Finset.card_pos.mpr (show C.Nonempty from ⟨_,hf 0 (by omega)⟩)
      exact ((Nat.ne_of_gt (Nat.mul_pos this (by omega))) hp).elim
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hp)
    calc
      _ = 400*(C.card*(K+R+1))*B.card := by ring
      _ ≤ H*B.card := Nat.mul_le_mul_right _ hh
      _ ≤ _ := hb.trans_eq (Nat.mul_comm ..)
  have hs : B.card+A.card=S.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change N < 19*S.card at hc
  refine ⟨A,fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,by omega,?_⟩
  intro i hi
  refine ⟨past i,(Finset.mem_filter.mp hi).2,?_⟩
  intro j hj
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
  exact ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2,he⟩

/-- Most significant bits of the growing word, aligned at its leading one. -/
def leading (w i : ℕ) := prefixWord i >>> (fastCount i+2-w)

private theorem leading_width {w i : ℕ} (hw : 0<w) (hi : w≤fastCount i+2) :
    2^(w-1) ≤ leading w i ∧ leading w i < 2^w := by
  have hl : 2 ≤ prefixWord i >>> fastCount i := by
    have hs := prefix_transport 0 i
    rw [Nat.zero_add,show fastCount 0=0 by rfl,Nat.sub_zero,show prefixWord 0=3 by decide] at hs
    have h : linear^[i] 3=2 ∨ linear^[i] 3=3 := by
      clear hi hs
      induction i with
      | zero => exact Or.inr rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h|h <;> rw [h] <;> decide
    omega
  rw [Nat.shiftRight_eq_div_pow,Nat.le_div_iff_mul_le (by positivity)] at hl
  unfold leading
  rw [Nat.shiftRight_eq_div_pow,Nat.le_div_iff_mul_le (by positivity),
    Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← pow_add,
    show w-1+(fastCount i+2-w)=fastCount i+1 by omega,
    show w+(fastCount i+2-w)=fastCount i+2 by omega,pow_succ' 2 (fastCount i)]
  exact ⟨hl,Nat.xor_lt_two_pow (word_width i) (Nat.one_lt_two_pow (by omega))⟩

/-- The top w bits have exact period the least power of two ≥ w. -/
theorem leading_eq_iff {w b i j : ℕ} (h₁ : 2^b < w) (h₂ : w≤2^(b+1))
    (hj : w≤fastCount j+2) (hji : j ≤ i) :
    leading w i = leading w j ↔ 2^(b+1) ∣ i-j := by
  have ht := prefix_transport j (i-j)
  rw [Nat.add_sub_of_le hji] at ht
  have he : leading w i = linear^[i-j] (leading w j) := by
    have := fastCount_mono hji
    unfold leading
    rw [show fastCount i+2-w=fastCount i-fastCount j+(fastCount j+2-w) by omega,
      Nat.shiftRight_add,ht,iterate_shift_right]
  obtain ⟨hl,hu⟩ := leading_width (by omega) hj
  have hper : Function.IsPeriodicPt linear (2^(b+1)) (leading w j) :=
    linear_period (hu.trans_le (Nat.pow_le_pow_right (by decide) h₂))
  obtain ⟨k,hk,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hper.minimalPeriod_dvd
  have hk' : k=b+1 := by
    by_contra! hn
    have hd : Function.IsPeriodicPt linear (2^b) (leading w j) :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (hm ▸ Nat.pow_dvd_pow 2 (by omega : k≤b))
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 2^b≤w-1)).trans hl)) ((linear_period_iff b _).mp hd)
  rw [he]
  change Function.IsPeriodicPt linear (i-j) (leading w j) ↔ _
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd,hm,hk']

/-- On a flat interval, the low match and the periodic high bits cannot cover the word. -/
theorem flat_gap_bound {w b i j : ℕ} (hji : j < i) (hf : fastCount i=fastCount j)
    (hd : 2^b ∣ i-j) (hw : boundaryAt j%2^w=boundaryAt i%2^w) :
    w+2^b < fastCount j+2 := by
  by_contra! hn
  have hu : prefixWord j >>> w < 2^(2^b) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,add_comm]
    exact (Nat.xor_lt_two_pow (word_width j) (Nat.one_lt_two_pow (by omega))).trans_le
      (Nat.pow_le_pow_right (by decide) hn)
  have ht := prefix_transport j (i-j)
  rw [Nat.add_sub_of_le hji.le,hf,Nat.sub_self,Nat.shiftRight_zero] at ht
  obtain ⟨d,hd⟩ := hd
  have he : prefixWord j >>> w=prefixWord i >>> w := by
    rw [ht,iterate_shift_right,hd,Function.iterate_mul,Function.iterate_fixed (linear_period hu)]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at he
  have hl : prefixWord j%2^w=prefixWord i%2^w := by
    simp only [prefixWord,Nat.xor_mod_two_pow,(boundary_low_iff w _ _).mp hw]
  have hh := Nat.mod_add_div (prefixWord j) (2^w)
  rw [hl,he,Nat.mod_add_div] at hh
  unfold prefixWord at hh
  rw [S0018Aux.xor_comm _ 1,S0018Aux.xor_comm (wordAt j) 1] at hh
  exact hji.ne (wordAt_injective (xor_cancel_left hh)).symm

/-- Failure forces many returns with a simultaneous match at both ends.
At N = 2^e and q = 2^⌊e/600⌋, the time gap is below N/q, both clocks
advance by multiples of q, and every one of the selected positions
has over q² earlier matches. -/
theorem aligned_returns_of_failure (h : ¬ Collatz.S.S0102) (E : ℕ) :
    ∃ e≥E, let q := 2^(e/600)
           ∃ A ⊆ Finset.range (2^e), 2^e < 20*A.card ∧
             ∀ i ∈ A, ∃ T : Finset ℕ, q^2 < T.card ∧ ∀ j ∈ T,
               q^2≤j ∧ j < i ∧ q*(i-j)<2^e ∧ q ∣ i-j ∧ q ∣ fastCount i-fastCount j ∧
               leading q j=leading q i ∧ boundaryAt j%2^e=boundaryAt i%2^e := by
  obtain ⟨e,he,hc⟩ := crowded_mass_of_failure h (max E 6600)
  have he' : 6600≤e := (le_max_right ..).trans he
  let m := e/600
  let q := 2^m
  let L := 2^(e-m)
  have hm : 11≤m ∧ 6*m≤e/100 ∧ m≤e := by dsimp [m]; omega
  have hq : 2048≤q := Nat.pow_le_pow_right (by decide : 0<2) hm.1
  have hp : 0<q := by omega
  have hl : 0<L := by dsimp [L]; positivity
  have hn : q*L=2^e := by dsimp [q,L]; rw [← pow_add,Nat.add_sub_of_le hm.2.2]
  let C := Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)
  let f := fun i => (i/L,i%q,fastCount i%q)
  have hf : ∀ i<2^e, f i ∈ C := by
    intro i hi
    simp only [f,C,Finset.mem_product,Finset.mem_range,Nat.div_lt_iff_lt_mul hl,hn]
    exact ⟨hi,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
  have hb : 400*(C.card*(q^2+q^2+1)) ≤ 2^(e/100) := by
    simp only [C,Finset.card_product,Finset.card_range]
    calc
      _ ≤ 1200*q^5 := by
        have ht : q^2+q^2+1≤3*q^2 := by nlinarith
        nlinarith only [Nat.mul_le_mul_left (q^3) ht]
      _ ≤ q*q^5 := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(6*m) := by rw [Nat.mul_comm 6,pow_mul]; dsimp [q]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hm.2.1
  obtain ⟨A,ha,ht,hs⟩ := colored_recurrence C f e (2^e) _ (q^2) (q^2) hf hb hc
  refine ⟨e,(le_max_left ..).trans he,A,ha,ht,?_⟩
  intro i hi
  obtain ⟨T,ht',hu⟩ := hs i hi
  refine ⟨T,ht',?_⟩
  intro j hj
  obtain ⟨hj',hji,heq,hw⟩ := hu j hj
  simp only [f,Prod.mk.injEq] at heq
  have hd := (Nat.modEq_iff_dvd' hji.le).mp (show j ≡ i [MOD q] from heq.2.1)
  have hg := (Nat.modEq_iff_dvd' (fastCount_mono hji.le)).mp
    (show fastCount j ≡ fastCount i [MOD q] from heq.2.2)
  have hgap : i-j<L := by
    have h₁ := Nat.div_add_mod j L
    rw [heq.1] at h₁
    have := Nat.div_add_mod i L
    have := Nat.mod_lt i hl
    omega
  have hwidth : q≤fastCount j+2 := by
    have hh := fastCount_dyadic_quadratic j
    by_contra! hlt
    have := Nat.pow_le_pow_left hlt.le 2
    omega
  have hpow : 2^(m-1+1)=q := by rw [Nat.sub_add_cancel (by omega : 1≤m)]
  have hhalf : 2^(m-1)<q := Nat.pow_lt_pow_right (by decide) (by omega : m-1<m)
  exact ⟨hj',hji,(Nat.mul_lt_mul_of_pos_left hgap hp).trans_eq hn,hd,hg,
    ((leading_eq_iff hhalf hpow.ge hwidth hji.le).mpr (by rwa [hpow])).symm,hw⟩

/-- A repeated string of n+1 digits costs at least 2n+1 short
blocks by its last index, with an extra penalty on a flat interval. -/
theorem repeat_cost {i j n b : ℕ} (hij : i < j) (hd : 2^b ∣ j-i)
    (h : ∀ d≤n, boundaryAt (i+d)%4=boundaryAt (j+d)%4) :
    2*n+1+(if fastCount i=fastCount j then 2^b else 0) ≤ fastCount (j+n) := by
  let w := bitsUsed n (boundaryAt j)+2
  have hw : boundaryAt i%2^w=boundaryAt j%2^w := by
    symm
    apply (digit_prefix_iff n _ _).mp
    intro d he
    have ht (x : ℕ) : boundaryAt (x+d)=digitStep^[d] (boundaryAt x) := by
      rw [boundary_orbit,boundary_orbit,Nat.add_comm,Function.iterate_add_apply]
    rw [← ht,← ht,h d he]
  have hb := bitsUsed_orbit n j
  split
  · rename_i he
    have := flat_gap_bound hij he.symm hd hw
    dsimp [w] at this; omega
  · have hlt : w < fastCount j+2 := by
      by_contra! hn
      have hu := (boundary_low_iff w _ _).mp hw
      have hs (x : ℕ) (hx : x≤j) : wordAt x < 2^w :=
        (word_width x).trans_le (Nat.pow_le_pow_right (by decide) (by have := fastCount_mono hx; omega))
      rw [Nat.mod_eq_of_lt (hs i hij.le),Nat.mod_eq_of_lt (hs j le_rfl)] at hu
      exact hij.ne (wordAt_injective hu)
    dsimp [w] at hlt; omega

theorem repeat_cost_sharp :
    (∀ d≤1, boundaryAt (0+d)%4=boundaryAt (5+d)%4) ∧ fastCount 6=3 ∧
    (∀ d≤1, boundaryAt (12+d)%4=boundaryAt (13+d)%4) ∧
    fastCount 12=fastCount 13 ∧ fastCount 14=4 := by
  refine ⟨?_,by decide +kernel,?_,by decide +kernel,by decide +kernel⟩ <;>
    intro d hd <;> interval_cases d <;> decide +kernel

/-- Positions with the same low word exactly d blocks later. -/
def lagMatches (w N d : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => i+d<N ∧ boundaryAt i%2^w=boundaryAt (i+d)%2^w

private def translated (w N a s : ℕ) :=
  ((Finset.range N).filter fun i => boundaryAt i%2^w=a).image (·+s)

private theorem overlap_bound (w N s t : ℕ) (hst : s≤t) :
    (∑ a ∈ Finset.range (2^w), (translated w N a s ∩ translated w N a t).card) ≤
      (lagMatches w N (t-s)).card := by
  let f := fun i => boundaryAt i%2^w
  have hm : Set.MapsTo f (↑(lagMatches w N (t-s))) (↑(Finset.range (2^w))) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_le_sum
  intro a _
  apply le_trans _ (Finset.card_image_le (f:=fun i => i+t))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hs
  obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨?_,ha⟩,rfl⟩
  apply Finset.mem_filter.mpr
  rw [show i+(t-s)=j by omega]
  exact ⟨hi,Finset.mem_range.mp hj,ha.trans hb.symm⟩

private theorem spread_word (w N a : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.range N) :
    S.card^2*lowVisits w N a^2 ≤
      2*N*(∑ s ∈ S, ∑ t ∈ S, (translated w N a s ∩ translated w N a t).card) := by
  let I := Finset.range (2*N)
  let U := translated w N a
  let f := fun x s => if x ∈ U s then (1:ℕ) else 0
  have hu (s : ℕ) (h : s ∈ S) : U s ⊆ I := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have := Finset.mem_range.mp (hs h)
    exact Finset.mem_range.mpr (by omega)
  have he (s : ℕ) (h : s ∈ S) : ∑ x ∈ I, f x s = lowVisits w N a := by
    have hh : (I.filter fun x => x ∈ U s) = U s := by
      ext x; simp; exact fun hx => hu s h hx
    unfold f
    rw [← Finset.card_filter,hh]
    exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℕ)) (fun x => ∑ s ∈ S, f x s)
  simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at hc
  rw [Finset.sum_comm,Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul,mul_pow] at hc
  apply hc.trans
  rw [show I.card=2*N by simp [I]]
  apply Nat.mul_le_mul_left
  simp_rw [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s h
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  have hh : (I.filter fun x => x ∈ U s ∧ x ∈ U t) = U s ∩ U t := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact and_iff_right_of_imp fun hx => hu s h hx.1
  change _ ≤ (U s ∩ U t).card
  rw [← hh,Finset.card_filter]
  apply Finset.sum_le_sum
  intro x _
  unfold f
  by_cases h₁ : x ∈ U s <;> by_cases h₂ : x ∈ U t <;> simp [h₁,h₂]

/-- Only the total overlap over shifts from each offset matters. -/
theorem lag_sieve {w N K : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.range N)
    (h : ∀ s ∈ S, (∑ t ∈ S with s≤t, (lagMatches w N (t-s)).card) ≤ K) :
    S.card^2*lowCollisions w N ≤ 4*N*(S.card*K) := by
  let g := fun s t => ∑ a ∈ Finset.range (2^w),
    (translated w N a s ∩ translated w N a t).card
  let f := fun s t => if s≤t then (lagMatches w N (t-s)).card else 0
  have hu : (∑ s ∈ S, ∑ t ∈ S, f s t) ≤ S.card*K := by
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s ha
    simpa only [Finset.sum_filter,f] using h s ha
  unfold lowCollisions
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun a _ => spread_word w N a S hs)
  rw [← Finset.mul_sum,Finset.sum_comm,show 4*N*(S.card*K)=2*N*(S.card*K+S.card*K) by ring]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, (f s t+f t s) := by
      apply Finset.sum_le_sum
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro t _
      change g s t ≤ _
      unfold f
      rcases le_total s t with hl|hl
      · rw [ite_eq_left hl]; exact (overlap_bound w N s t hl).trans (Nat.le_add_right ..)
      · have he : g s t=g t s := by unfold g; simp_rw [Finset.inter_comm _ (translated w N _ t)]
        rw [he,ite_eq_left hl]; exact (overlap_bound w N t s hl).trans (Nat.le_add_left ..)
    _ ≤ _ := by
      simp_rw [Finset.sum_add_distrib]
      exact Nat.add_le_add hu ((Finset.sum_comm ..).le.trans hu)

/-- Failure forces a large sum of matches along differences from a
single member of every nonempty offset set, even counting zero once. -/
theorem lag_mass_of_failure (h : ¬ Collatz.S.S0102) (B E : ℕ) :
    ∃ e≥E, ∀ S ⊆ Finset.range (2^e), 0<S.card → ∃ s ∈ S,
      S.card*2^(e/45+B) < ∑ t ∈ S with s≤t, (lagMatches e (2^e) (t-s)).card := by
  obtain ⟨e,he,hc⟩ := many_low_collisions_of_failure h (B+2) E
  refine ⟨e,he,?_⟩
  intro S hs hp
  by_contra! hb
  apply (not_lt.mpr (lag_sieve hs hb))
  rw [show e+e/45+(B+2)=e+(e/45+B)+2 by omega,pow_add,pow_add 2 e] at hc
  apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_left hc (by positivity : 0<S.card^2))
  ring

/-- One progression per scale suffices. Its total match count, including
lag zero, need only be linear in the sample length. -/
theorem density_of_lag_progressions
    (h : ∃ B E : ℕ, ∀ e≥E, ∃ p : ℕ, 0<p ∧ p≤2^(e/45) ∧
      (∑ d ∈ Finset.range (2^(e-e/45)), (lagMatches e (2^e) (d*p)).card) ≤ 2^(e+B)) :
    Collatz.S.S0102 := by
  obtain ⟨B,E,hE⟩ := h
  by_contra hn
  obtain ⟨e,he,hl⟩ := lag_mass_of_failure hn B E
  obtain ⟨p,hp,hu,hs⟩ := hE e he
  let L := 2^(e-e/45)
  have hx : L*2^(e/45)=2^e := by unfold L; rw [← pow_add,Nat.sub_add_cancel (by omega)]
  let S := (Finset.range L).image (·*p)
  have hi : S ⊆ Finset.range (2^e) := by
    intro s h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr ((Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hi) hp).trans_le
      ((Nat.mul_le_mul_left L hu).trans_eq hx))
  have hc : S.card=L := by
    unfold S
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp h),
      Finset.card_range]
  obtain ⟨s,hs',ha⟩ := hl S hi (by rw [hc]; unfold L; positivity)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs'
  rw [hc,pow_add 2 (e/45),← mul_assoc,hx,← pow_add] at ha
  apply (not_lt.mpr hs)
  apply ha.trans_le
  unfold S
  rw [Finset.sum_filter,Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h),
    ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (·-i)
  · intro j hj k hk he
    have := Nat.le_of_mul_le_mul_right (Finset.mem_filter.mp hj).2 hp
    have := Nat.le_of_mul_le_mul_right (Finset.mem_filter.mp hk).2 hp
    dsimp at he; omega
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_range.mpr ((Nat.sub_le ..).trans_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  · intro j _; simp only [Nat.sub_mul,le_refl]
  · intros; omega

end Collatz.P.S0102Aux
