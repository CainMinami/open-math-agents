import OMAStatements.S_mo_159779_c2

open Matrix hiding J
open Polynomial OMA.S_mo_159779_c2

namespace Separation
variable {n : ℕ} {a : Fin n → ℝ} {B : Mat n}

private theorem herm (h : B.IsSymm) : (J a B).IsHermitian := by
  have ha : (A a).IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    ext i
    simp
  apply ha.fromBlocks _ ha
  ext i j
  simp [h.apply i j]

private theorem schur (z : ℂ) (hz : (Matrix.scalar (Fin n) z - A a).det ≠ 0) :
    (J a B).charpoly.eval z =
      (Matrix.scalar (Fin n) z - A a).det *
      (Matrix.scalar (Fin n) z - A a - B.map star *
        (Matrix.scalar (Fin n) z - A a)⁻¹ * B).det := by
  let D := Matrix.scalar (Fin n) z - A a
  let : Invertible D := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hz)
  have e : Matrix.scalar _ z - J a B = fromBlocks D (-B) (-(B.map star)) D := by
    ext i j
    cases i <;> cases j <;> simp [D, J, Matrix.scalar_apply, diagonal_apply]
  rw [eval_charpoly, e, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem factor {f : Fin (n+n) → ℝ} (hf : separates a B f) :
    (J a B).charpoly = (upper f).charpoly * (lower f).charpoly := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Polynomial.finite_setOfPred_isRoot (A a).charpoly_monic.ne_zero).infinite_compl.mono
  intro z hz
  change (A a).charpoly.eval z ≠ 0 at hz
  rw [eval_charpoly] at hz
  exact (schur (B := B) z hz).trans (hf.2 z hz).symm

private theorem productForm (f : Fin (n+n) → ℝ) :
    (upper f).charpoly * (lower f).charpoly = ∏ i, (X - C (f i : ℂ)) := by
  rw [Fin.prod_univ_add]
  simp only [upper, lower, charpoly_diagonal]

private theorem ordered {f : Fin (n+n) → ℝ} (hf : separates a B f) :
    spectrumList a B = List.ofFn f := by
  have hr : (J a B).charpoly.roots =
      Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
    rw [factor hf, productForm, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  unfold spectrumList
  simp_rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    Function.comp_def, Complex.ofReal_re, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hf.1.sortedGE_ofFn

private theorem existsRoots {m : ℕ} (h : (J a B).IsHermitian)
    (e : Fintype.card (Fin n ⊕ Fin n) = m) :
    ∃ f : Fin m → ℝ, Antitone f ∧ (J a B).charpoly = ∏ i, (X - C (f i : ℂ)) := by
  subst m
  refine ⟨h.eigenvalues₀, h.eigenvalues₀_antitone, ?_⟩
  rw [h.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
    (fun _ => rfl)

private theorem counts (u v : List ℝ) (hu : u.length = n) (hv : v.length = n)
    (h : ∀ x ∈ u, ∀ y ∈ v, y ≤ x) :
    ((u ++ v).filter (fun x => decide (0 < x))).length = n ∧
    ((u ++ v).filter (fun x => decide (x < 0))).length = n ↔
    (∀ x ∈ u, 0 < x) ∧ (∀ y ∈ v, y < 0) := by
  let p := fun x : ℝ => decide (0 < x)
  let q := fun x : ℝ => decide (x < 0)
  simp only [List.filter_append, List.length_append]
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · by_cases hy : ∃ y ∈ v, 0 < y
      · obtain ⟨y, hy, hy'⟩ := hy
        exact fun x hx => hy'.trans_le (h x hx y hy)
      have he : v.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa [p] using hy)
      have ht : (u.filter p).length = u.length := by
        rw [hu]
        simpa only [he, List.length_nil, Nat.add_zero] using
          (show (u.filter p).length + (v.filter p).length = n from hp)
      simpa [p] using List.length_filter_eq_length_iff.mp ht
    · by_cases hx : ∃ x ∈ u, x < 0
      · obtain ⟨x, hx, hx'⟩ := hx
        exact fun y hy => (h x hx y hy).trans_lt hx'
      have he : u.filter q = [] := List.filter_eq_nil_iff.mpr (by simpa [q] using hx)
      have ht : (v.filter q).length = v.length := by
        rw [hv]
        simpa only [he, List.length_nil, Nat.zero_add] using
          (show (u.filter q).length + (v.filter q).length = n from hq)
      simpa [q] using List.length_filter_eq_length_iff.mp ht
  · rintro ⟨hp, hq⟩
    have up : u.filter p = u := List.filter_eq_self.mpr (by simpa [p] using hp)
    have vq : v.filter q = v := List.filter_eq_self.mpr (by simpa [q] using hq)
    have uq : u.filter q = [] := List.filter_eq_nil_iff.mpr fun x hx =>
      by simpa [q] using (hp x hx).le
    have vp : v.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy =>
      by simpa [p] using (hq y hy).le
    simp only [p, q] at up vq uq vp
    simp [up, vq, uq, vp, hu, hv]

end Separation

open Separation

theorem OMA.solution : type_of% @OMA.S_mo_159779_c2.main := by
  intro n a B hB
  constructor
  · obtain ⟨f, hf, he⟩ := existsRoots (m := n+n) (herm (a := a) hB) (by simp)
    have hs : separates a B f := by
      refine ⟨hf, ?_⟩
      intro z D hz
      rw [productForm, ← he]
      exact schur z hz
    exact ⟨f, hs, fun g hg => List.ofFn_inj.mp ((ordered hg).symm.trans (ordered hs))⟩
  intro f hf
  refine ⟨factor hf, ordered hf, ?_⟩
  rw [ordered hf, List.ofFn_add]
  let u := List.ofFn fun i : Fin n => f (Fin.castAdd n i)
  let v := List.ofFn fun i : Fin n => f (Fin.natAdd n i)
  have h : ∀ x ∈ u, ∀ y ∈ v, y ≤ x := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    apply hf.1
    simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  apply (counts (n := n) u v (by simp [u]) (by simp [v]) h).trans
  simp [u, v, List.mem_ofFn, upper, lower]

