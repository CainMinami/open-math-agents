import OMAStatements.S_arxiv_2610_32694
import Mathlib

namespace OMA.R_arxiv_2610_32694_R1
open OMA.S_arxiv_2610_32694

/-- Analytic isolation of the branch points. -/
def H1 : Prop :=
  ∃ (a b : ℝ) (c₁ c₂ : ℂ), SelectedRoots a b c₁ c₂

/-- Rational linear independence for each pair of unscaled action components. -/
def H2 : Prop :=
  ∀ (a b : ℝ) (c₁ c₂ : ℂ), SelectedRoots a b c₁ c₂ →
    ∃ w₀ w₁ wd w₂ : ℝ → ℂ,
      IsLift discriminant a b w₀ ∧ IsLift discriminant c₁ (star c₁) w₁ ∧
      IsLift discriminant 10 c₁ wd ∧ IsLift discriminant c₁ c₂ w₂ ∧
      (∀ x y : ℚ, (x : ℝ) * |(integral a b w₀).re| =
        (y : ℝ) * |(integral c₁ (star c₁) w₁).re| → x = 0 ∧ y = 0) ∧
      (∀ x y : ℚ, (x : ℝ) * |(integral 10 c₁ wd).im| =
        (y : ℝ) * |(integral c₁ c₂ w₂).im| → x = 0 ∧ y = 0)

/-- Exhibit a rational relation on the minors and rule out a second
one by the vanishing of all two-row determinants of relation vectors. -/
def H3 : Prop :=
  ∀ (a b : ℝ) (c₁ c₂ : ℂ), SelectedRoots a b c₁ c₂ →
    let edges := latticeEdges a b c₁ c₂
    ∃ w : Fin 4 → ℝ → ℂ,
      (∀ i, IsLift (sextic a b c₁ c₂) (edges i).1 (edges i).2 (w i)) ∧
      let P := periodMinors (periodColumns edges w)
      ∃ z : {ij : Fin 4 × Fin 4 // ij.1 < ij.2} → ℚ,
        z ≠ 0 ∧ (∑ i, z i • P i) = 0 ∧
        ∀ q : {ij : Fin 4 × Fin 4 // ij.1 < ij.2} → ℚ, (∑ i, q i • P i) = 0 →
          ∀ i j, q i * z j = q j * z i

lemma ratios (A B : ℝ)
    (h : ∀ x y : ℚ, (x : ℝ) * A = (y : ℝ) * B → x = 0 ∧ y = 0) :
    Irrational (2 * A / (2 * B)) ∧ Irrational ((-2 * A + 2 * B) / (2 * B)) := by
  have hb : B ≠ 0 := by
    intro e
    exact one_ne_zero (h 0 1 (by simp [e])).2
  have hd : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hb
  constructor
  · rintro ⟨q, hq⟩
    have he := (eq_div_iff hd).mp hq
    exact one_ne_zero (h 1 q (by push_cast; linarith)).1
  · rintro ⟨q, hq⟩
    have he := (eq_div_iff hd).mp hq
    exact one_ne_zero (h 1 (1 - q) (by push_cast; linarith)).1

lemma rank_of_relations {ι : Type} [Fintype ι] (size : Fintype.card ι = 6)
    (P : ι → ℂ) (z : ι → ℚ) (nz : z ≠ 0) (hz : (∑ i, z i • P i) = 0)
    (det : ∀ q : ι → ℚ, (∑ i, q i • P i) = 0 → ∀ i j, q i * z j = q j * z i) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range P)) = 5 := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have ker : (Fintype.linearCombination ℚ P).ker = Submodule.span ℚ {z} := by
    apply le_antisymm
    · intro q hq
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hq
      refine Submodule.mem_span_singleton.mpr ⟨q j / z j, ?_⟩
      funext i
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj]
      exact (det q hq i j).symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
        Fintype.linearCombination_apply]
      exact hz
  have eq := (Fintype.linearCombination ℚ P).finrank_range_add_finrank_ker
  rw [ker, finrank_span_singleton nz, Fintype.range_linearCombination,
    Module.finrank_pi, size] at eq
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_32694.main := by
  rintro ⟨a, b, c₁, c₂, h⟩ actions periods
  obtain ⟨w₀, w₁, wd, w₂, l₀, l₁, ld, l₂, realPair, imagPair⟩ := actions a b c₁ c₂ h
  obtain ⟨w, hw, z, nz, hz, det⟩ := periods a b c₁ c₂ h
  refine ⟨a, b, c₁, c₂, h, ?_, ?_⟩
  · exact ⟨w₀, w₁, wd, w₂, l₀, l₁, ld, l₂, (ratios _ _ realPair).1,
      (ratios _ _ imagPair).2⟩
  · exact ⟨w, hw, rank_of_relations (by decide) _ z nz hz det⟩

end OMA.R_arxiv_2610_32694_R1
