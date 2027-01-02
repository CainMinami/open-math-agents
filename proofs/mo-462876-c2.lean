import OMAStatements.S_mo_462876_c2

open Polynomial
namespace OMA.S_mo_462876_c2
variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)

private lemma cardRoots : A.charpoly.roots.card = N := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma detEval (p : ℂ[X]) :
    (aeval A p).det = (A.charpoly.roots.map fun z => p.eval z).prod := by
  have hp := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | one => simp
  | mul x y _ _ hx hy =>
    simp only [map_mul, Matrix.det_mul, hx, hy, eval_mul, Multiset.prod_map_mul]
  | mem q h =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := h
    · simp only [aeval_C, eval_C, Multiset.map_const', Multiset.prod_replicate, cardRoots]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul]
      simp
    · have he := (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic
        A.charpoly_monic (-a)
      rw [Matrix.eval_charpoly] at he
      have hm : A + algebraMap ℂ _ a = -(Matrix.scalar (Fin N) (-a) - A) := by
        rw [map_neg, neg_sub, sub_neg_eq_add]
        rfl
      simp only [map_add, aeval_X, aeval_C, eval_add, eval_X, eval_C]
      rw [hm, Matrix.det_neg, he, Fintype.card_fin]
      have e := (A.charpoly.roots.map fun z => -a - z).prod_map_neg
      rw [Multiset.card_map, cardRoots, Multiset.map_map] at e
      simpa [Function.comp_def, add_comm] using e.symm

private lemma walks (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map fun z => z ^ k).sum := by
  have h : (A ^ k).charpoly =
      ((A.charpoly.roots.map fun z => z ^ k).map fun z => X - C z).prod := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, eval_multiset_prod]
    have he := detEval A (C t - X ^ k)
    rw [map_sub, aeval_C, map_pow, aeval_X] at he
    simp only [eval_sub, eval_C, eval_pow, eval_X] at he
    simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    exact he
  rw [Matrix.trace_eq_sum_roots_charpoly, h, roots_multiset_prod_X_sub_C]


private lemma isolate (s : Multiset ℂ) (x : ℂ) (t : Finset ℂ) (hx : x ∉ t)
    (B : ℝ) (h : ∀ k : ℕ, ‖(s.map fun z => z ^ k).sum‖ ≤ B) :
    ∃ (w : ℂ → ℂ) (D : ℝ), w x ≠ 0 ∧ (∀ y ∈ t, w y = 0) ∧
      ∀ k : ℕ, ‖(s.map fun z => w z * z ^ k).sum‖ ≤ D := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, B, one_ne_zero, by simp, by simpa using h⟩
  | @insert a t _ ih =>
    simp only [Finset.mem_insert, not_or] at hx
    obtain ⟨w,D,hw,hzero,hD⟩ := ih hx.2
    refine ⟨fun z => (z - a) * w z, D + ‖a‖ * D,
      mul_ne_zero (sub_ne_zero.mpr hx.1) hw, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · simp [hzero y hy]
    · intro k
      have e : (fun z : ℂ => (z - a) * w z * z ^ k) =
          fun z => w z * z ^ (k+1) - a * (w z * z ^ k) := by
        funext z
        ring
      rw [e, Multiset.sum_map_sub, Multiset.sum_map_mul_left]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (hD _) (mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))

private lemma disk (s : Multiset ℂ) :
    (∀ z ∈ s, ‖z‖ ≤ 1) ↔
    ∀ k : ℕ, ‖(s.map fun z => z ^ k).sum‖ ≤ (s.card : ℝ) := by
  constructor
  · intro h k
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ)]
      apply (norm_add_le _ _).trans
      rw [norm_pow]
      exact add_le_add (pow_le_one₀ (norm_nonneg _) (h a (by simp)))
        (ih fun z hz => h z (by simp [hz]))
  · intro h x hx
    obtain ⟨w,D,hw,hzero,hD⟩ := isolate s x (s.toFinset.erase x) (by simp) _ h
    have hc : (s.count x : ℂ) ≠ 0 := by
      exact_mod_cast (Multiset.count_pos.mpr hx).ne'
    have hp := norm_pos_iff.mpr (mul_ne_zero hc hw)
    by_contra! hgt
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D / ‖(s.count x : ℂ) * w x‖) hgt
    specialize hD k
    rw [Multiset.sum_map_eq_nsmul_single x, nsmul_eq_mul, ← mul_assoc,
      norm_mul, norm_pow] at hD
    · exact (not_lt.mpr hD) ((div_lt_iff₀' hp).mp hk)
    · intro y hy hys
      simp [hzero y (Finset.mem_erase.mpr ⟨hy, Multiset.mem_toFinset.mpr hys⟩)]

end OMA.S_mo_462876_c2

open OMA.S_mo_462876_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_462876_c2.main := by
  intro N A _ _ r _ simple _
  let s := A.charpoly.roots.erase (r : ℂ)
  have e : (r : ℂ) ::ₘ s = A.charpoly.roots :=
    Multiset.cons_erase (Multiset.count_pos.mp (by rw [simple]; decide))
  have hc : (s.card : ℝ) = (N : ℝ) - 1 := by
    have h := congrArg Multiset.card e
    rw [Multiset.card_cons, cardRoots] at h
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast h
  have hm (z : ℂ) : z ∈ s ↔ z ∈ A.charpoly.roots ∧ z ≠ (r : ℂ) := by
    by_cases hz : z = (r : ℂ)
    · subst z
      simp [s, ← Multiset.count_pos, Multiset.count_erase_self, simple]
    · simp [s, Multiset.mem_erase_of_ne hz, hz]
  have hd := disk s
  simp only [hm, and_imp, hc] at hd
  simpa only [walks, ← e, Multiset.map_cons, Multiset.sum_cons, add_sub_cancel_left] using hd
