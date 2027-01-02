import OMAReductions.R_oeis_a065713_c2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A065713 (M. F. Hasler)
-- For @kumagi's even-exponent block estimate, use an upper bound
-- on aligned word counts with slack. No independence assumption.

namespace OMA.R_oeis_a065713_c2_R1_H2_R1_H1_R1
open Filter Finset
open scoped Classical

/-- The uniform word has independent scores of mean zero and variance six. -/
def H1 : Prop :=
  let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
  ∀ m : ℕ, (∑ v : Fin m → Fin 10, (∑ j, w (v j).val) ^ 2) =
    (10:ℝ) ^ m * (6 * m)

/-- Group full blocks by their words. At most one nonempty block is
short, and each of its digits has absolute score at most three. -/
def H2 : Prop :=
  let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
  ∀ n m : ℕ, 0 < m →
    let L := (Nat.digits 10 (4^n)).map w
    let count := fun (v : Fin m → Fin 10) =>
      ((range (n/m+1)).filter fun i =>
        ((Nat.digits 10 (4^n)).drop (i*m)).take m =
          List.ofFn (fun j => (v j).val)).card
    (∑ i ∈ range (n/m+1), ((L.drop (i*m)).take m).sum ^ 2) ≤
      (∑ v : Fin m → Fin 10, (count v : ℝ) * (∑ j, w (v j).val) ^ 2) + 9 * (m:ℝ)^2

/-- On arbitrarily large fixed scales, bound the maximum aligned word
frequency. The threshold 5/6 exceeds the digit growth rate log₁₀ 4. -/
def H3 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M < m ∧ ∀ᶠ n : ℕ in atTop,
    let count := fun (v : Fin m → Fin 10) =>
      ((range (n/m+1)).filter fun i =>
        ((Nat.digits 10 (4^n)).drop (i*m)).take m =
          List.ofFn (fun j => (v j).val)).card
    ∀ v, (count v : ℝ) * ((10:ℝ) ^ m * (6 * m)) ≤ 5 * n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a065713_c2_R1_H2_R1.H1 := by
  intro moments group freq
  intro M
  let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
  obtain ⟨m, hm, good⟩ := freq M
  refine ⟨m, hm, ?_⟩
  filter_upwards [good, eventually_ge_atTop (9 * m^2)] with n hn hn'
  let count := fun (v : Fin m → Fin 10) =>
      ((range (n/m+1)).filter fun i =>
        ((Nat.digits 10 (4^n)).drop (i*m)).take m =
          List.ofFn (fun j => (v j).val)).card
  let score := fun v : Fin m → Fin 10 => (∑ j, w (v j).val) ^ 2
  let D := (10:ℝ) ^ m * (6 * m)
  have hm0 : 0 < m := by omega
  have hD : 0 < D := by unfold D; positivity
  have hsum : ∑ v, score v = D := moments m
  have hbound : (∑ v, (count v : ℝ) * score v) ≤ 5 * n := by
    apply le_of_mul_le_mul_right _ hD
    rw [sum_mul]
    calc
      _ ≤ ∑ v, 5 * (n:ℝ) * score v := by
        refine sum_le_sum fun v _ => ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (show (count v : ℝ) * D ≤ 5 * n from hn v)
          (sq_nonneg _)
      _ = _ := by rw [← mul_sum, hsum]
  have hrem : 9 * (m:ℝ)^2 ≤ n := by exact_mod_cast hn'
  exact (group n m hm0).trans ((add_le_add hbound hrem).trans (by linarith))

end OMA.R_oeis_a065713_c2_R1_H2_R1_H1_R1
