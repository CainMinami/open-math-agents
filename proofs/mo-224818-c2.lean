import OMAStatements.S_mo_224818_c2
open MeasureTheory OMA.S_mo_224818_c2 Filter
open scoped ENNReal

/-!
The unrestricted argument adapts the diagonal/product calculation from
open-math-agents, proofs/mo-224818.lean. The common mixture lemma also
handles the graph of a transposition, with different weights.
-/

namespace SteinConstruction
variable {n : ℕ} {μ : Measure (Vec n)} [IsProbabilityMeasure μ] {g : Vec n → ℝ}

private theorem scaleAE {α : Type} [MeasurableSpace α] {ν : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂ν, P x) (c : ℝ≥0∞) : ∀ᵐ x ∂(c • ν), P x := by
  rw [ae_iff] at *
  simp [Measure.smul_apply, h]

private theorem localMeas (k : ℕ) : MeasurableSet {z : Vec n × Vec n | LocalStep k z} := by
  simp only [LocalStep, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro B
  refine MeasurableSet.inter ?_ ?_
  · by_cases h : B.card ≤ k <;> simp [h]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

omit [IsProbabilityMeasure μ] in
private theorem second {ρ : Measure (Vec n × Vec n)}
    (hf : ρ.map Prod.fst = μ) (hs : ρ.map Prod.swap = ρ) : ρ.map Prod.snd = μ := by
      calc
        ρ.map Prod.snd = (ρ.map Prod.swap).map Prod.fst := by
          rw [Measure.map_map measurable_fst measurable_swap]
          rfl
        _ = μ := by rw [hs, hf]

omit [IsProbabilityMeasure μ] in
private theorem mix (hg : Measurable g) (hgi : Integrable g μ)
    (k : ℕ) (p : Measure (Vec n × Vec n)) (a c : ℝ≥0∞) (b : ℝ)
    (hac : a + c = 1) (ha : a ≠ ∞) (hc : c ≠ ∞)
    (hb : a.toReal + c.toReal * b = 1 / 2)
    (hf : p.map Prod.fst = μ) (hsw : p.map Prod.swap = p)
    (hl : ∀ᵐ z ∂p, LocalStep k z)
    (hp : ∀ s : Set (Vec n), MeasurableSet s →
      Integrable (fun z => s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) p ∧
      (∫ z, s.indicator (fun _ => (1:ℝ)) z.1 * g z.2 ∂p) =
        b * ∫ x in s, g x ∂μ) : HasPair μ g k := by
    let d : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := μ.map (fun x => (x,x))
    have hm : Measurable (fun x : Fin n → ℝ => (x,x)) := measurable_id.prodMk measurable_id
    refine ⟨a • d + c • p, 1/2, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
      have hdm : d.map Prod.fst = μ := by
        change (μ.map (fun x => (x,x))).map Prod.fst = μ
        rw [Measure.map_map measurable_fst hm]
        exact Measure.map_id
      rw [hdm, hf, ← add_smul, hac, one_smul]
    · rw [Measure.map_add _ _ measurable_swap, Measure.map_smul, Measure.map_smul]
      have hdm : d.map Prod.swap = d := by
        change (μ.map (fun x => (x,x))).map Prod.swap = μ.map (fun x => (x,x))
        rw [Measure.map_map measurable_swap hm]
        rfl
      rw [hdm]
      rw [hsw]
    · apply ae_add_measure_iff.mpr
      refine ⟨scaleAE ?_ a, scaleAE hl c⟩
      apply (ae_map_iff hm.aemeasurable (localMeas k)).mpr
      exact Eventually.of_forall fun x => ⟨∅, by simp, fun _ _ => rfl⟩
    · intro s hs
      have hfun : (fun x => s.indicator (fun _ => (1:ℝ)) x * g x) = s.indicator g := by
        funext x
        by_cases hx : x ∈ s <;> simp [hx]
      have hfm : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) :=
        ((measurable_const.indicator hs).comp measurable_fst).mul (hg.comp measurable_snd)
      have hd : Integrable (fun z => s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) d := by
        dsimp only [d]
        rw [integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable]
        · change Integrable (fun x => s.indicator (fun _ => (1:ℝ)) x * g x) μ
          rw [hfun]
          exact hgi.indicator hs
      obtain ⟨hp', hpval⟩ := hp s hs
      rw [integral_add_measure (hd.smul_measure ha) (hp'.smul_measure hc)]
      simp only [integral_smul_measure]
      have hdval : (∫ z, s.indicator (fun _ => (1:ℝ)) z.1 * g z.2 ∂d) = ∫ x in s, g x ∂μ := by
        dsimp only [d]
        rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable]
        · change (∫ x, s.indicator (fun _ => (1:ℝ)) x * g x ∂μ) = _
          rw [hfun, integral_indicator hs]
      rw [hdval, hpval, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← add_mul, hb]
      ring

private theorem generalPair (hg : Measurable g) (hgi : Integrable g μ) :
    HasPair μ g n ↔ (∫ x, g x ∂μ) = 0 := by
  constructor
  · rintro ⟨ρ, r, hr, hr1, hf, hs, _, h⟩
    have hsecond := second hf hs
    have hi : (∫ z, g z.2 ∂ρ) = ∫ x, g x ∂μ := by
      rw [← hsecond, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    have hu := h Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, one_mul, Measure.restrict_univ] at hu
    rw [hi] at hu
    nlinarith
  · intro hz
    refine mix hg hgi n (μ.prod μ) (1/2) (1/2) 0 ?_ (by simp) (by simp)
      (by norm_num) (by simp) (by simp [Measure.prod_swap]) ?_ ?_
    · rw [one_div, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    · exact Eventually.of_forall fun z => ⟨Finset.univ, by simp, by simp⟩
    · intro s hs
      constructor
      · exact ((integrable_const (1:ℝ) : Integrable (fun _ : Vec n => (1:ℝ)) μ).indicator hs).mul_prod hgi
      · rw [integral_prod_mul, hz, mul_zero, zero_mul]

omit [IsProbabilityMeasure μ] in
private theorem swapPair (hex : Exchangeable μ) (hg : Measurable g) (hgi : Integrable g μ)
    (i j : Fin n) (hodd : ∀ x : Vec n, g (fun l => x (Equiv.swap i j l)) = -g x) :
    HasPair μ g 2 := by
  let T : Vec n → Vec n := fun x l => x (Equiv.swap i j l)
  let F : Vec n → Vec n × Vec n := fun x => (x, T x)
  have ht : Measurable T := measurable_pi_lambda _ fun l => measurable_pi_apply _
  have hm : Measurable F := measurable_id.prodMk ht
  have he : μ.map T = μ := hex _
  refine mix hg hgi 2 (μ.map F) (3/4) (1/4) (-1) ?_ (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by simp)
    (by norm_num) ?_ ?_ ?_ ?_
  · rw [ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  · rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_swap hm]
    have hcomp : Prod.swap ∘ F = F ∘ T := by
      funext x
      simp [F, T]
    rw [hcomp, ← Measure.map_map hm ht, he]
  · apply (ae_map_iff hm.aemeasurable (localMeas 2)).mpr
    refine Eventually.of_forall fun x => ⟨{i,j}, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [F, T, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]
  · intro s hs
    have hfm : Measurable (fun z : Vec n × Vec n =>
        s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) :=
      ((measurable_const.indicator hs).comp measurable_fst).mul (hg.comp measurable_snd)
    have hfun : (fun x => s.indicator (fun _ => (1:ℝ)) (F x).1 * g (F x).2) =
        fun x => -(s.indicator g x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx, F, T, hodd]
    rw [integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable,
      integral_map hm.aemeasurable hfm.aestronglyMeasurable]
    simp only [Function.comp_def, hfun, integral_neg, integral_indicator hs, neg_one_mul]
    exact ⟨(hgi.indicator hs).neg, trivial⟩

end SteinConstruction

open SteinConstruction in
theorem OMA.solution : type_of% @OMA.S_mo_224818_c2.main := by
  intro n hn
  constructor
  · intro μ hμ g hex hg hi
    exact ⟨generalPair hg hi, swapPair hex hg hi⟩
  let u : Vec n := fun _ => 1
  let v : Vec n := fun _ => -1
  let c : ℝ≥0∞ := 1 / 2
  let μ := c • Measure.dirac u + c • Measure.dirac v
  let S : Vec n → ℝ := fun x => ∑ i, x i
  have hm : Measurable S := by unfold S; fun_prop
  have hc : c ≠ ∞ := by simp [c]
  have hu : Integrable S (Measure.dirac u) := integrable_dirac (by simp)
  have hv : Integrable S (Measure.dirac v) := integrable_dirac (by simp)
  have hp : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, c, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  refine ⟨μ, hp, ?_, (hu.smul_measure hc).add_measure (hv.smul_measure hc), ?_, ?_⟩
  · intro σ
    have ht : Measurable (fun x : Vec n => fun i => x (σ i)) := by fun_prop
    unfold μ
    rw [Measure.map_add _ _ ht, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac, Measure.map_dirac]
  · change (∫ x, S x ∂μ) = 0
    unfold μ
    rw [integral_add_measure (hu.smul_measure hc) (hv.smul_measure hc)]
    simp [integral_smul_measure, S, u, v]
  · intro k hk
    rintro ⟨ρ, r, hr, _, hf, hs, hl, hreg⟩
    have hsecond := second hf hs
    have hconst : ∀ᵐ x ∂μ, ∀ i j, x i = x j := by
      apply ae_add_measure_iff.mpr
      constructor <;> apply scaleAE <;> simp [ae_dirac_eq, u, v]
    have h1 := ae_of_ae_map (μ := ρ) measurable_fst.aemeasurable (p := fun x : Vec n => ∀ i j, x i = x j)
      (by rw [hf]; exact hconst)
    have h2 := ae_of_ae_map (μ := ρ) measurable_snd.aemeasurable (p := fun x : Vec n => ∀ i j, x i = x j)
      (by rw [hsecond]; exact hconst)
    have heq : ∀ᵐ z ∂ρ, z.1 = z.2 := by
      filter_upwards [h1, h2, hl] with z h1z h2z hB
      obtain ⟨B, hcard, hstay⟩ := hB
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show B.card < (Finset.univ : Finset (Fin n)).card by simpa using hcard.trans_lt hk)
      funext j
      exact (h1z j i).trans ((hstay i hi).trans (h2z i j))
    let A : Set (Vec n) := {u}
    have hA : MeasurableSet A := measurableSet_singleton _
    have htest := hreg A hA
    have hint : (∫ z, A.indicator (fun _ => (1:ℝ)) z.1 * S z.2 ∂ρ) =
        ∫ x in A, S x ∂μ := by
      calc
        _ = ∫ z, A.indicator S z.1 ∂ρ := by
          apply integral_congr_ae
          filter_upwards [heq] with z hz
          rw [← hz]
          by_cases hx : z.1 ∈ A <;> simp [hx]
        _ = ∫ x, A.indicator S x ∂μ := by
          rw [← hf, integral_map measurable_fst.aemeasurable
            (hm.indicator hA).aestronglyMeasurable]
        _ = _ := integral_indicator hA
    change _ = (1-r) * ∫ x in A, S x ∂μ at htest
    rw [hint] at htest
    have hvu : v ≠ u := by
      intro he
      have := congrFun he (⟨0, by omega⟩ : Fin n)
      norm_num [u, v] at this
    have hpos : 0 < ∫ x in A, S x ∂μ := by
      rw [← integral_indicator hA]
      unfold μ
      rw [integral_add_measure ((hu.indicator hA).smul_measure hc)
        ((hv.indicator hA).smul_measure hc)]
      simp [integral_smul_measure, A, hvu, S, u, c]
      <;> positivity
    nlinarith [mul_pos hr hpos]
