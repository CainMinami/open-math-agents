import OMAStatements.S_mo_121105_c2
import Mathlib

namespace W121105

open MvPolynomial OMA.S_mo_121105_c2

variable {k : Type} [Field k]

abbrev V := Fin 2 × Fin 3

/-- No monomials of degree below 2. -/
def Low (h : MvPolynomial V k) : Prop := ∀ m : V →₀ ℕ, m.degree < 2 → coeff m h = 0

lemma low_mul (a h : MvPolynomial V k) (hh : Low h) : Low (a * h) := by
  intro m hm
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.2.degree < 2 := by
    have := congrArg Finsupp.degree hx
    rw [map_add] at this
    omega
  rw [hh _ this, mul_zero]

lemma low_add (a b : MvPolynomial V k) (ha : Low a) (hb : Low b) : Low (a + b) := by
  intro m hm; rw [coeff_add, ha m hm, hb m hm, add_zero]

lemma minor_homog (a b : Fin 3) : (minor k a b).IsHomogeneous 2 := by
  unfold minor
  exact ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub
    ((isHomogeneous_X k _).mul (isHomogeneous_X k _))

lemma low_of_homog (h : MvPolynomial V k) (hh : h.IsHomogeneous 2) : Low h := by
  intro m hm
  by_contra hne
  have : m.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hh hne
  omega

lemma low_of_mem (h : MvPolynomial V k) (hm : h ∈ minorIdeal k) : Low h := by
  unfold minorIdeal at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact low_of_homog _ (minor_homog _ _)
  | zero => intro m _; simp
  | add x y _ _ hx hy => exact low_add _ _ hx hy
  | smul a x _ hx => exact low_mul a x hx

lemma comp2_mul (a h : MvPolynomial V k) (hh : Low h) :
    homogeneousComponent 2 (a * h) = constantCoeff a • homogeneousComponent 2 h := by
  ext m
  rw [coeff_smul, coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with hm
  · rw [coeff_mul, Finset.sum_eq_single ((0 : V →₀ ℕ), m)]
    · rw [smul_eq_mul]; rfl
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ 0 := by
        intro h0
        apply hne
        rw [h0, zero_add] at hx
        exact Prod.ext h0 hx
      have h2 : x.1.degree ≠ 0 := fun e => h1 ((Finsupp.degree_eq_zero_iff _).mp e)
      have : x.2.degree < 2 := by
        have := congrArg Finsupp.degree hx
        rw [map_add] at this
        omega
      rw [hh _ this, mul_zero]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) hn
  · rw [smul_zero]

lemma minor_eval (a b : Fin 3) (v : V → k) :
    eval v (minor k a b) = v (0, a) * v (1, b) - v (0, b) * v (1, a) := by
  simp [minor]

/-- A point of the matrix space: first row `e_a`, second row `e_b`. -/
def pt (a b : Fin 3) : V → k := fun p => if p = (0, a) ∨ p = (1, b) then 1 else 0

lemma minors_li : LinearIndependent k ![minor k 0 1, minor k 0 2, minor k 1 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e := fun v : V → k => congrArg (eval v) hc
  have e1 := e (pt 0 1)
  have e2 := e (pt 0 2)
  have e3 := e (pt 1 2)
  simp [Fin.sum_univ_three, minor, pt] at e1 e2 e3
  intro i
  fin_cases i
  · simpa using e1
  · simpa using e2
  · simpa using e3

end W121105

open MvPolynomial W121105 OMA.S_mo_121105_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_121105_c2.main := by
  intro k _ f g hfg
  have hf : Low f := low_of_mem f (hfg ▸ Ideal.subset_span (by simp))
  have hg : Low g := low_of_mem g (hfg ▸ Ideal.subset_span (by simp))
  let W : Submodule k (MvPolynomial V k) :=
    Submodule.span k (Set.range ![homogeneousComponent 2 f, homogeneousComponent 2 g])
  have hmem : ∀ a b : Fin 3, minor k a b ∈ minorIdeal k → minor k a b ∈ W := by
    intro a b hab
    rw [← hfg, Ideal.mem_span_pair] at hab
    obtain ⟨u, v, huv⟩ := hab
    have h2 := congrArg (homogeneousComponent 2) huv
    rw [map_add, comp2_mul u f hf, comp2_mul v g hg,
      homogeneousComponent_eq_self (minor_homog a b)] at h2
    rw [← h2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have m01 := hmem 0 1 (Ideal.subset_span (by simp))
  have m02 := hmem 0 2 (Ideal.subset_span (by simp))
  have m12 := hmem 1 2 (Ideal.subset_span (by simp))
  let fam : Fin 3 → W := ![⟨_, m01⟩, ⟨_, m02⟩, ⟨_, m12⟩]
  have hli : LinearIndependent k fam := by
    apply LinearIndependent.of_comp W.subtype
    convert (minors_li (k := k)) using 1
    ext i
    fin_cases i <;> rfl
  have : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range _)
  have hcard := hli.fintype_card_le_finrank
  have hW : Module.finrank k W ≤ 2 := by
    have := finrank_range_le_card (R := k) ![homogeneousComponent 2 f, homogeneousComponent 2 g]
    exact this.trans (by simp)
  simp at hcard
  omega
