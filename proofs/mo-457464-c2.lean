import OMAStatements.S_mo_457464_c2
import Mathlib

namespace X3_457464

theorem key (B : ℕ) (hB : 0 < B) : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ i < m, f i < B) →
    (∑ i ∈ Finset.range m, f i * B ^ i) < B ^ m ∧
    ∀ i < m, (∑ j ∈ Finset.range m, f j * B ^ j) / B ^ i % B = f i := by
  intro m
  induction m with
  | zero => intro f _; simp
  | succ m ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
    have h0 : f 0 < B := hf 0 (by omega)
    have hs : (∑ i ∈ Finset.range (m + 1), f i * B ^ i) =
        f 0 + B * ∑ i ∈ Finset.range m, f (i + 1) * B ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    set S := ∑ i ∈ Finset.range m, f (i + 1) * B ^ i
    rw [hs]
    refine ⟨?_, ?_⟩
    · have : S + 1 ≤ B ^ m := h1
      calc f 0 + B * S < B + B * S := by omega
        _ = B * (S + 1) := by ring
        _ ≤ B * B ^ m := Nat.mul_le_mul_left B this
        _ = B ^ (m + 1) := by ring
    · intro i hi
      rcases i with _ | j
      · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      · have hd : (f 0 + B * S) / B = S := by
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hd]
        exact h2 j (by omega)

end X3_457464

theorem OMA.solution : type_of% @OMA.S_mo_457464_c2.main := by
  intro n m x y hx hy
  have hB : 0 < 2 ^ (2 * n) := by positivity
  have hsq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  have hle : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · have := (X3_457464.key _ hB m y (fun i hi => lt_of_lt_of_le (hy i hi) hle)).1
    rwa [← pow_mul] at this
  · intro i hi
    have hf : ∀ j < m, x * y j < 2 ^ (2 * n) := fun j hj => by
      rw [← hsq]; exact Nat.mul_lt_mul'' hx (hy j hj)
    have hmul : x * (∑ j ∈ Finset.range m, y j * (2 ^ (2 * n)) ^ j) =
        ∑ j ∈ Finset.range m, (x * y j) * (2 ^ (2 * n)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul]
    exact (X3_457464.key _ hB m (fun j => x * y j) hf).2 i hi
