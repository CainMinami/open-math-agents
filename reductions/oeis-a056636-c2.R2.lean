import OMAStatements.S_oeis_a056636_c2
import Mathlib

open OMA.S_oeis_a056636_c2 Finset ArithmeticFunction Filter

/-!
# A056636 by a lower bound for a Mangoldt convolution

The open estimate H1 concerns prime powers. H2 separates its prime
pairs, counting the diagonal only once. H3 bounds the remaining
weight for any injective choice of indices, so it can be used for
the left and the right entries independently.
-/

namespace OMA.R_oeis_a056636_c2_R2

def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, Even m →
    5 * Real.sqrt m * (Real.log m)^2 <
      ∑ p ∈ Icc 1 (m/2), vonMangoldt p * vonMangoldt (m-p)

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∑ p ∈ Icc 1 (m/2), vonMangoldt p * vonMangoldt (m-p)) ≤
      (r m : ℝ) * (Real.log m)^2 +
      ((∑ p ∈ Icc 1 (m/2), if p.Prime then 0 else vonMangoldt p) +
       (∑ p ∈ Icc 1 (m/2), if (m-p).Prime then 0 else vonMangoldt (m-p))) * Real.log m

def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (s : Finset ℕ) (f : ℕ → ℕ),
    Set.InjOn f s → (∀ p ∈ s, 1 ≤ f p ∧ f p ≤ m) →
    (∑ p ∈ s, if (f p).Prime then 0 else vonMangoldt (f p)) ≤
      2 * Real.sqrt m * Real.log m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a056636_c2.main := by
  intro lower pairs err n
  obtain ⟨N,hN⟩ := eventually_atTop.1 lower
  apply (Set.finite_Iic (N + 2 + n^2)).subset
  rintro m ⟨he,small⟩
  change m ≤ _
  by_contra! big
  have hm : 2 ≤ m := by omega
  have t := (hN m (by omega) he).trans_le (pairs m hm)
  have left := err m hm (Icc 1 (m/2)) id (Set.injOn_id _) (by
    intro i hi
    obtain ⟨lo,hi⟩ := mem_Icc.mp hi
    exact ⟨lo,by change i ≤ m; omega⟩)
  have right := err m hm (Icc 1 (m/2)) (fun i => m-i) (by
    intro i hi j hj eq
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    change m - i = m - j at eq
    omega) (by
    intro i hi
    have hi' := mem_Icc.mp hi
    exact ⟨by omega,by omega⟩)
  have mp : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have l := Real.log_pos mp
  have root : (r m : ℝ) < Real.sqrt m := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast (show r m ^ 2 < m by
      have := Nat.pow_le_pow_left small 2
      omega)
  have both := mul_le_mul_of_nonneg_right (add_le_add left right) l.le
  simp only [id_eq] at both
  linarith only [t,both,mul_lt_mul_of_pos_right root (pow_pos l 2)]

end OMA.R_oeis_a056636_c2_R2
