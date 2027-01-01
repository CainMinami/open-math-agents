import OMAStatements.S_arxiv_2111_04705_c2
import Mathlib

namespace P2111
open OMA.S_arxiv_2111_04705_c2 MeasureTheory

section gen
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

lemma cost (g x : Fin n → E) (s : Equiv.Perm (Fin n)) :
    ∑ i, ‖x i - g (s i)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 + ∑ i, ‖g i‖ ^ 2 - 2 * ∑ i, inner ℝ (x i) (g (s i)) := by
  rw [← Equiv.sum_comp s (fun i => ‖g i‖ ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_sq_real]; ring

lemma opt_iff (g x : Fin n → E) (s : Equiv.Perm (Fin n)) :
    IsOpt g x s ↔ ∀ t : Equiv.Perm (Fin n), ∑ i, inner ℝ (x i) (g (t i)) ≤ ∑ i, inner ℝ (x i) (g (s i)) := by
  unfold IsOpt
  refine forall_congr' fun t => ?_
  rw [cost, cost]; constructor <;> intro h <;> linarith

lemma exists_opt (g x : Fin n → E) : ∃ s, IsOpt g x s :=
  Finite.exists_min fun s : Equiv.Perm (Fin n) => ∑ i, ‖x i - g (s i)‖ ^ 2

lemma opt_comp (g x : Fin n → E) (s t : Equiv.Perm (Fin n)) :
    IsOpt g (fun i => x (t i)) s ↔ IsOpt g x (s * t⁻¹) := by
  have h : ∀ u : Equiv.Perm (Fin n), ∑ i, ‖x (t i) - g (u i)‖ ^ 2 = ∑ i, ‖x i - g ((u * t⁻¹) i)‖ ^ 2 := by
    intro u
    rw [← Equiv.sum_comp t (fun i => ‖x i - g ((u * t⁻¹) i)‖ ^ 2)]
    simp
  unfold IsOpt
  constructor
  · intro H u
    have := H (u * t)
    rw [h, h] at this
    simpa using this
  · intro H u
    rw [h, h]; exact H _

lemma closed_opt (g : Fin n → E) (s : Equiv.Perm (Fin n)) : IsClosed {x | IsOpt g x s} := by
  simp only [IsOpt, Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)
end gen

section one
variable {d n : ℕ}

/-- difference functional -/
noncomputable def L (g : Fin n → EuclideanSpace ℝ (Fin d)) (s t : Equiv.Perm (Fin n)) : (Fin n → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, inner ℝ (x i) (g (s i) - g (t i))
  map_add' x y := by simp [inner_add_left, Finset.sum_add_distrib]
  map_smul' c x := by simp [inner_smul_left, Finset.mul_sum]

lemma null (g : Fin n → EuclideanSpace ℝ (Fin d)) (hg : Function.Injective g) {s t : Equiv.Perm (Fin n)} (h : s ≠ t) :
    volume {x : Fin n → EuclideanSpace ℝ (Fin d) | ∑ i, inner ℝ (x i) (g (s i)) = ∑ i, inner ℝ (x i) (g (t i))} = 0 := by
  have hne : LinearMap.ker (L g s t) ≠ ⊤ := by
    intro hT
    have h1 : L g s t (fun i => g (s i) - g (t i)) = 0 := by
      rw [← LinearMap.mem_ker, hT]; trivial
    have h2 : ∑ i, ‖g (s i) - g (t i)‖ ^ 2 = 0 := by
      rw [← h1]; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h2
    apply h; ext i
    have h3 := h2 i (Finset.mem_univ i)
    rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at h3
    rw [hg h3]
  have := Measure.addHaar_submodule (volume : Measure (Fin n → EuclideanSpace ℝ (Fin d))) _ hne
  convert this using 2
  ext x
  simp [L, inner_sub_right, sub_eq_zero]

lemma uniq (g : Fin n → EuclideanSpace ℝ (Fin d)) (hg : Function.Injective g) (P : Measure (Fin n → EuclideanSpace ℝ (Fin d))) (hP : P ≪ volume) :
    ∀ᵐ x ∂P, ∀ s t, IsOpt g x s → IsOpt g x t → s = t := by
  rw [ae_all_iff]; intro s
  rw [ae_all_iff]; intro t
  by_cases h : s = t
  · simp [h]
  · have h1 := hP (null g hg h)
    have h2 : ∀ᵐ x ∂P, ¬ (∑ i, inner ℝ (x i) (g (s i)) = ∑ i, inner ℝ (x i) (g (t i))) := by
      rw [ae_iff]; simpa using h1
    filter_upwards [h2] with x hx h3 h4
    exact absurd (le_antisymm ((opt_iff g x t).1 h4 s) ((opt_iff g x s).1 h3 t)) hx

lemma prob (g : Fin n → EuclideanSpace ℝ (Fin d)) (hg : Function.Injective g) (P : Measure (Fin n → EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : P ≪ volume) (hex : ∀ t : Equiv.Perm (Fin n), P.map (fun x i => x (t i)) = P) (s : Equiv.Perm (Fin n)) :
    P {x | IsOpt g x s} = 1 / (n.factorial : ENNReal) := by
  have hm : ∀ s, MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) | IsOpt g x s} := fun s => (closed_opt g s).measurableSet
  have heq : ∀ u, P {x | IsOpt g x u} = P {x | IsOpt g x s} := by
    intro u
    have h1 := congrArg (fun m => m {x | IsOpt g x s}) (hex (u⁻¹ * s))
    rw [Measure.map_apply (by fun_prop) (hm s)] at h1
    rw [← h1]; congr 1; ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, opt_comp]
    simp
  have hU : P (⋃ u, {x | IsOpt g x u}) = ∑' u, P {x | IsOpt g x u} := by
    apply measure_iUnion₀ _ fun u => (hm u).nullMeasurableSet
    intro u v huv
    have := uniq g hg P hP
    apply measure_mono_null _ (ae_iff.1 this)
    rintro x ⟨h1, h2⟩ h3
    exact huv (h3 u v h1 h2)
  have hT : (⋃ u, {x : Fin n → EuclideanSpace ℝ (Fin d) | IsOpt g x u}) = Set.univ := by
    ext x; simpa using exists_opt g x
  rw [hT, measure_univ, tsum_fintype, Finset.sum_congr rfl (fun u _ => heq u), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hU
  rw [ENNReal.eq_div_iff (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
  exact hU.symm
end one

lemma real_case (n : ℕ) (g x : Fin n → ℝ) (hg : StrictMono g) (hx : Function.Injective x)
    (s : Equiv.Perm (Fin n)) : IsOpt g x s ↔ ∀ i j, x i < x j ↔ s i < s j := by
  rw [opt_iff]
  have e : ∀ t : Equiv.Perm (Fin n), ∑ i, inner ℝ (x i) (g (t i)) = ∑ i, x i * g (t i) :=
    fun t => Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [e]
  constructor
  · intro h
    have key : ∀ i j, x i < x j → s i < s j := by
      intro i j hij
      by_contra hs
      have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
      have hs' : s j < s i := lt_of_le_of_ne (not_lt.1 hs) fun h => hne (s.injective h).symm
      have h1 := h (s * Equiv.swap i j)
      have h2 : ∑ k, x k * (g ((s * Equiv.swap i j) k) - g (s k)) =
          x i * (g (s j) - g (s i)) + x j * (g (s i) - g (s j)) := by
        rw [Fintype.sum_eq_add i j hne]
        · simp
        · rintro k ⟨hk1, hk2⟩
          simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      simp only [mul_sub, Finset.sum_sub_distrib] at h2
      have h3 := mul_pos (sub_pos.2 hij) (sub_pos.2 (hg hs'))
      nlinarith
    intro i j
    refine ⟨key i j, fun h2 => ?_⟩
    rcases lt_trichotomy (x i) (x j) with h3 | h3 | h3
    · exact h3
    · rw [hx h3] at h2; exact absurd h2 (lt_irrefl _)
    · exact absurd (key j i h3) h2.asymm
  · intro h t
    have hm : Monovary x (g ∘ s) := by
      intro i j hij
      exact ((h i j).2 (hg.lt_iff_lt.1 hij)).le
    have := hm.sum_mul_comp_perm_le_sum_mul (σ := s⁻¹ * t)
    simpa using this

end P2111

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04705_c2.main := by
  refine ⟨?_, P2111.real_case⟩
  intro d n g hg P hP hac hex
  refine ⟨?_, P2111.prob g hg P hac hex⟩
  filter_upwards [P2111.uniq g hg P hac] with x hx
  obtain ⟨s, hs⟩ := P2111.exists_opt g x
  exact ⟨s, hs, fun t ht => hx t s ht hs⟩
