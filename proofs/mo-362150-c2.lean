import OMAStatements.S_mo_362150_c2
import Mathlib

open MeasureTheory OMA.S_mo_362150_c2 Matrix

namespace VolSymW3g

theorem upper {n : ℕ} (v : Sym2 (Fin n) → ℝ) (hv : v ∈ H n) (p : Sym2 (Fin n)) :
    -1 ≤ v p ∧ v p ≤ 1 := by
  induction p using Sym2.ind with
  | _ i j =>
    have h := hv (Pi.single j 1)
    rw [mulVec_single_one] at h
    have h1 : (Pi.single j (1 : ℝ)) ⬝ᵥ Pi.single j 1 = 1 := by simp
    rw [h1] at h
    have h2 : v s(i, j) ^ 2 ≤ (sym v).col j ⬝ᵥ (sym v).col j := by
      unfold dotProduct
      have := Finset.single_le_sum (f := fun k => (sym v).col j k * (sym v).col j k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [sym, Matrix.col, sq] using this
    have h3 : v s(i, j) ^ 2 ≤ 1 := le_trans h2 h
    constructor <;> nlinarith [sq_nonneg (v s(i, j) - 1), sq_nonneg (v s(i, j) + 1)]

theorem lower {n : ℕ} (hn : 0 < n) (v : Sym2 (Fin n) → ℝ)
    (hv : ∀ p, -(1 / n : ℝ) ≤ v p ∧ v p ≤ 1 / n) : v ∈ H n := by
  intro x
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hent : ∀ i j, (sym v i j) ^ 2 ≤ (1 / n : ℝ) ^ 2 := by
    intro i j
    obtain ⟨a, b⟩ := hv s(i, j)
    have : (0 : ℝ) ≤ 1 / n := by positivity
    show v s(i, j) ^ 2 ≤ _
    nlinarith
  have hrow : ∀ i, ((sym v).mulVec x i) ^ 2 ≤ (1 / n : ℝ) * (x ⬝ᵥ x) := by
    intro i
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => sym v i j) x
    have hsum : ∑ j, (sym v i j) ^ 2 ≤ (1 / n : ℝ) := by
      calc ∑ j, (sym v i j) ^ 2 ≤ ∑ _j : Fin n, (1 / n : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hent i j
        _ = 1 / n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
    have hxx : x ⬝ᵥ x = ∑ j, x j ^ 2 := by simp [dotProduct, sq]
    have hmv : (sym v).mulVec x i = ∑ j, sym v i j * x j := rfl
    rw [hmv, hxx]
    have hx0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc (∑ j, sym v i j * x j) ^ 2 ≤ (∑ j, (sym v i j) ^ 2) * ∑ j, x j ^ 2 := cs
      _ ≤ (1 / n) * ∑ j, x j ^ 2 := mul_le_mul_of_nonneg_right hsum hx0
  have : (sym v).mulVec x ⬝ᵥ (sym v).mulVec x = ∑ i, ((sym v).mulVec x i) ^ 2 := by
    simp [dotProduct, sq]
  rw [this]
  calc ∑ i, ((sym v).mulVec x i) ^ 2 ≤ ∑ _i : Fin n, (1 / n : ℝ) * (x ⬝ᵥ x) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = x ⬝ᵥ x := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end VolSymW3g

open VolSymW3g in
theorem OMA.solution : type_of% @OMA.S_mo_362150_c2.main := by
  intro n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (Sym2 (Fin n)) = Nat.choose (n + 1) 2 := by
    rw [Sym2.card, Fintype.card_fin]
  constructor
  · have hsub : Set.Icc (fun _ => -(1 / n : ℝ)) (fun _ => 1 / n) ⊆ H n := by
      intro v hv
      exact lower hn v fun p => ⟨hv.1 p, hv.2 p⟩
    refine le_trans ?_ (measure_mono hsub)
    have he : (1 / (n : ℝ) - -(1 / n)) = 2 / n := by ring
    rw [Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, hcard, he,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 / n)]
  · have hsub : H n ⊆ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
      intro v hv
      exact ⟨fun p => (upper v hv p).1, fun p => (upper v hv p).2⟩
    refine le_trans (measure_mono hsub) ?_
    rw [Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, hcard]
    apply le_of_eq
    congr 1
    norm_num
