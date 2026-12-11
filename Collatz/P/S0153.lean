import Collatz.S.S0153
import Collatz.P.S0021

namespace Collatz.P.S0153Aux

open Collatz Collatz.P.S0021Aux

private theorem potentialBound (r : ℕ) : psi4 r ≤ 86 := by
  have branchBound (c a b : ℕ) (ha : a ≤ 86) (hb : b ≤ 86) : I c r a b ≤ 86 := by
    unfold I
    split <;> assumption
  unfold psi4
  repeat' first | apply branchBound | decide

private theorem backwardPath (m : ℕ) (hm : 3 ≤ m) (hmMod : m % 3 ≠ 0) (K : ℕ) :
    ∃ n k : ℕ, K ≤ k ∧ 3 ≤ n ∧ n % 3 ≠ 0 ∧ T^[k] n = m ∧
      14 * k + psi4 (n % 81) ≤ psi4 (m % 81) + 29 * oddCount T n k := by
  induction K with
  | zero =>
    exact ⟨m, 0, le_rfl, hm, hmMod, by simp, by simp [oddCount]⟩
  | succ K ih =>
    obtain ⟨n, k, hk, hn, hnMod, hReach, hBudget⟩ := ih
    obtain ⟨y, dk, dl, hPos, hy, hyMod, hStep, hOdds, _, hStepBudget⟩ :=
      hasStep_all n hn hnMod
    refine ⟨y, dk + k, by omega, hy, hyMod, ?_, ?_⟩
    · rw [Nat.add_comm dk k, Function.iterate_add_apply, hStep, hReach]
    · rw [ocAdd, hStep, hOdds]
      omega

end Collatz.P.S0153Aux

open Collatz.P.S0153Aux Collatz.P.S0021Aux in
theorem Collatz.P.S0153 : Collatz.S.S0153 := by
  intro m hm hmMod K
  obtain ⟨n, k, hk, _, _, hReach, hBudget⟩ := backwardPath m hm hmMod K
  have hBound := potentialBound (m % 81)
  exact ⟨n, k, hk, hReach, by omega⟩
