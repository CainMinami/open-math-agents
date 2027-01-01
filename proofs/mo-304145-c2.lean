import OMAStatements.S_mo_304145_c2

open MeasureTheory Filter OMA.S_mo_304145_c2
open scoped ENNReal Topology

namespace FractionalDuality

variable {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [ENNReal.HolderConjugate p q]

noncomputable def pairing (n : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] : Functions n p →L[ℝ] Functions n q →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume p q

lemma pairing_eq (f : Functions n p) (g : Functions n q) :
    pairing n p q f g = ∫ x, f x * g x := by
  unfold pairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rfl

lemma adjoint (f : Functions n p) (g : Functions n q) (h : Space n) :
    pairing n p q (lpTranslate h f) g = pairing n p q f (lpTranslate (-h) g) := by
  rw [pairing_eq, pairing_eq]
  have hf : lpTranslate h f =ᵐ[volume] (fun x => f (x + h)) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)
  have hg : lpTranslate (-h) g =ᵐ[volume] (fun x => g (x + -h)) :=
    Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume (-h))
  calc
    _ = ∫ x, f (x + h) * g x := integral_congr_ae (hf.mono fun x hx => by rw [hx])
    _ = ∫ x, f x * g (x + -h) := by
      simpa using integral_add_right_eq_self (μ := volume) (fun x => f x * g (x + -h)) h
    _ = _ := integral_congr_ae (hg.mono fun x hx => by rw [hx])

lemma symmetry (f : Functions n p) (g : Functions n q) (s : ℝ) (h : Space n) :
    pairing n p q (kernel s f h) g = pairing n p q f (kernel s g h) := by
  simp only [kernel, map_smul, map_add, map_sub, smul_apply,
    add_apply, sub_apply, adjoint f g, neg_neg]
  rw [add_comm (pairing n p q f g - pairing n p q f (lpTranslate (-h) g))]

end FractionalDuality

open FractionalDuality

theorem OMA.solution : type_of% @OMA.S_mo_304145_c2.main := by
  intro n _ s _ _ p q hp hq hpq f F g G hf hg
  refine ⟨(Lp.memLp F).integrable_mul (Lp.memLp g), (Lp.memLp G).integrable_mul (Lp.memLp f), ?_⟩
  let B := pairing n p q
  have h₁ := (B.flip g).continuous.continuousAt.tendsto.comp hf.2
  have h₂ := (B f).continuous.continuousAt.tendsto.comp hg.2
  have he : B.flip g F = B f G := by
    apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply]
    rw [← (B.flip g).integral_comp_comm (hf.1 ε hε),
        ← (B f).integral_comp_comm (hg.1 ε hε)]
    exact integral_congr_ae (Eventually.of_forall (symmetry f g s))
  change pairing n p q F g = pairing n p q f G at he
  rw [pairing_eq, pairing_eq] at he
  exact he.trans (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))
