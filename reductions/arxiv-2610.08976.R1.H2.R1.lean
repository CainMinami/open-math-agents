import OMAReductions.R_arxiv_2610_08976_R1
import Mathlib

/-!
# A good part and an integrable remainder off an exceptional set

Use a quadratic level estimate only for the good part. The remainder
is measured off the exceptional set at the output, so no global strong
integrability of the multiplier on the input space is required.
-/

namespace OMA.R_arxiv_2610_08976_R1_H2_R1

open MeasureTheory Set OMA.S_arxiv_2610_08976
open scoped ContDiff ENNReal

/-- A weak quadratic bound with the local multiplier norm. -/
def H1 : Prop :=
  ∀ R : SpectralResolution, IsEngelResolution R →
    ∀ χ : ℝ → ℂ, χ ≠ 0 → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
      ∃ A : ℝ, 0 < A ∧ ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ B : ℝ, ∀ s, ‖F s‖ ≤ B) →
        localSobolevTwo χ F < ⊤ → ∀ T : L2 →L[ℂ] L2, IsMultiplier R F T →
          ∀ (v : L2) (a : ℝ), 0 < a →
            ENNReal.ofReal a ^ 2 * volume {x : Engel | a < ‖T v x‖} ≤
              ENNReal.ofReal A * localSobolevTwo χ F ^ 2 *
                eLpNorm (v : Engel → ℂ) 2 volume ^ 2

/-- At level a choose an input v with controlled energy. Charge the
exceptional measure and the remaining integral to a single budget. -/
def H2 : Prop :=
  ∀ R : SpectralResolution, IsEngelResolution R →
    ∀ χ : ℝ → ℂ, χ ≠ 0 → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
      ∃ B : ℝ, 0 < B ∧ ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ D : ℝ, ∀ s, ‖F s‖ ≤ D) →
        localSobolevTwo χ F < ⊤ → ∀ T : L2 →L[ℂ] L2, IsMultiplier R F T →
          ∀ u : L2, MemLp (u : Engel → ℂ) 1 volume → ∀ a : ℝ, 0 < a →
            ∃ (v : L2) (E : Set Engel),
              localSobolevTwo χ F * eLpNorm (v : Engel → ℂ) 2 volume ^ 2 ≤
                ENNReal.ofReal a * eLpNorm (u : Engel → ℂ) 1 volume ∧
              ENNReal.ofReal a * volume E +
                (∫⁻ x in Eᶜ, ENNReal.ofReal ‖T u x - T v x‖) ≤
                ENNReal.ofReal B * localSobolevTwo χ F * eLpNorm (u : Engel → ℂ) 1 volume

lemma level (f g : L2) (E : Set Engel) (a : ℝ) :
    ENNReal.ofReal a * volume {x | a + a < ‖f x‖} ≤
      ENNReal.ofReal a * volume {x | a < ‖g x‖} +
      (ENNReal.ofReal a * volume E + ∫⁻ x in Eᶜ, ENNReal.ofReal ‖f x - g x‖) := by
  let D := {x : Engel | x ∈ Eᶜ ∧ a < ‖f x - g x‖}
  have sub : {x | a + a < ‖f x‖} ⊆ {x | a < ‖g x‖} ∪ (E ∪ D) := by
    intro x hx
    change a + a < ‖f x‖ at hx
    by_cases hg : a < ‖g x‖
    · exact Or.inl hg
    by_cases he : x ∈ E
    · exact Or.inr (Or.inl he)
    have h := norm_add_le (f x - g x) (g x)
    rw [sub_add_cancel] at h
    exact Or.inr (Or.inr ⟨he, by linarith⟩)
  have bound : ENNReal.ofReal a * volume D ≤ ∫⁻ x in Eᶜ, ENNReal.ofReal ‖f x - g x‖ := by
    rw [← setLIntegral_const]
    refine le_trans ?_ (lintegral_mono_set (f := fun x => ENNReal.ofReal ‖f x - g x‖)
      (show D ⊆ Eᶜ from fun _ h => h.1))
    have hm : AEMeasurable (fun x => ENNReal.ofReal ‖f x - g x‖) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable (((Lp.memLp f).1.sub (Lp.memLp g).1).norm.aemeasurable)
    apply setLIntegral_mono_ae hm.restrict
    exact Filter.Eventually.of_forall fun _ h => ENNReal.ofReal_le_ofReal h.2.le
  have h : volume {x | a + a < ‖f x‖} ≤ volume {x | a < ‖g x‖} + (volume E + volume D) :=
    (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le E D)))
  refine (mul_le_mul_right h (ENNReal.ofReal a)).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add le_rfl (add_le_add le_rfl bound)

theorem main : H1 → H2 → OMA.R_arxiv_2610_08976_R1.H2 := by
  intro quad decomp R hR χ hχ hs hc ht
  obtain ⟨A, ha, q⟩ := quad R hR χ hχ hs hc ht
  obtain ⟨B, hb, d⟩ := decomp R hR χ hχ hs hc ht
  refine ⟨(A + B) + (A + B), by positivity, ?_⟩
  intro F hm hF hf T hT u hu
  apply iSup_le
  rintro ⟨t, hpos⟩
  change ENNReal.ofReal t * volume {x : Engel | t < ‖T u x‖} ≤ _
  let a := t / 2
  have pa : 0 < a := half_pos hpos
  obtain ⟨v, E, energy, cost⟩ := d F hm hF hf T hT u hu a pa
  have good : ENNReal.ofReal a * volume {x : Engel | a < ‖T v x‖} ≤
      ENNReal.ofReal A * localSobolevTwo χ F * eLpNorm (u : Engel → ℂ) 1 volume := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pa).ne' ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc, ← pow_two]
    refine (q F hm hF hf T hT v a pa).trans ?_
    calc
      _ = ENNReal.ofReal A * localSobolevTwo χ F *
          (localSobolevTwo χ F * eLpNorm (v : Engel → ℂ) 2 volume ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_right energy _).trans_eq (by ring)
  have total := (level (T u) (T v) E a).trans (add_le_add good cost)
  rw [show t = a + a from (add_halves t).symm, ENNReal.ofReal_add pa.le pa.le,
      ENNReal.ofReal_add (add_pos ha hb).le (add_pos ha hb).le, ENNReal.ofReal_add ha.le hb.le]
  simp only [add_mul]
  exact add_le_add total total

end OMA.R_arxiv_2610_08976_R1_H2_R1
