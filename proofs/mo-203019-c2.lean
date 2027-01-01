import OMAStatements.S_mo_203019_c2
import Mathlib

namespace F2P203019
open OMA.S_mo_203019_c2

/-- If no summand has slope above the average, all twists agree. -/
lemma all_eq (n : ℕ) (b : Fin n → ℤ) (hs : ∀ i, b i * n ≤ ∑ k, b k) : ∀ i j, b i = b j := by
  have hsum : ∑ i, ((∑ k, b k) - b i * n) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hs i))).mp hsum
  intro i j
  have hi := hz i (Finset.mem_univ i)
  have hj := hz j (Finset.mem_univ j)
  have hn : (0 : ℤ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  have : b i * n = b j * n := by linarith
  exact mul_right_cancel₀ hn.ne' this

/-- The test with `r = 1` and a constant form in one coordinate. -/
lemma forward (m n : ℕ) (b : Fin n → ℤ) (h : SplitSS m b) : ∀ i j, b i = b j := by
  classical
  rcases Nat.lt_or_ge 1 n with hn | hn
  · apply all_eq
    intro i
    have := h 1 one_pos hn (b i) (fun I => if I.1 = {i} then 1 else 0) (by
      intro I
      by_cases hI : I.1 = {i}
      · right
        refine ⟨0, by simp [hI], ?_⟩
        simp only [hI, if_true]
        exact MvPolynomial.isHomogeneous_one _ _
      · left; simp [hI]) ⟨⟨{i}, Finset.card_singleton i⟩, by simp⟩
    simpa using this
  · intro i j
    have : i = j := Fin.ext (by omega)
    rw [this]

/-- A nonzero component has nonnegative degree, so `a ≤ ∑ i ∈ I, b i`. -/
lemma backward (m n : ℕ) (b : Fin n → ℤ) (h : ∀ i j, b i = b j) : SplitSS m b := by
  intro r hr hrn a f hf ⟨I, hI⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  rcases hf I with h0 | ⟨d, hd, -⟩
  · exact absurd h0 hI
  have e1 : ∑ i ∈ I.1, b i = r * b i₀ := by
    rw [Finset.sum_congr rfl fun i _ => h i i₀, Finset.sum_const, I.2, nsmul_eq_mul]
  have e2 : ∑ i, b i = n * b i₀ := by
    rw [Finset.sum_congr rfl fun i _ => h i i₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have ha : a ≤ r * b i₀ := by
    have : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    linarith
  rw [e2]
  calc a * (n : ℤ) ≤ (r * b i₀) * n := mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)
    _ = n * b i₀ * r := by ring

end F2P203019

theorem OMA.solution : type_of% @OMA.S_mo_203019_c2.main := by
  intro d n _ b
  refine ⟨⟨F2P203019.forward _ n b, F2P203019.backward _ n b⟩,
    ⟨F2P203019.forward _ n b, F2P203019.backward _ n b⟩, fun hne => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hne (F2P203019.all_eq n b hcon)
