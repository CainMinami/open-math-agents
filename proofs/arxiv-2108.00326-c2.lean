import OMAStatements.S_arxiv_2108_00326_c2

namespace OMA.P_2108_00326

open scoped BigOperators
open MeasureTheory Set


/-! ### Module S1 -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev IsVertexSet := OMA.S_arxiv_2108_00326_c2.IsVertexSet
noncomputable abbrev bound := OMA.S_arxiv_2108_00326_c2.bound
noncomputable abbrev regularBound := OMA.S_arxiv_2108_00326_c2.regularBound
noncomputable abbrev regularNGon := OMA.S_arxiv_2108_00326_c2.regularNGon

/-! ## Section 1: 2D geometry and Lebesgue measure -/

def mkE (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] lemma mkE_zero (x y : ℝ) : mkE x y 0 = x := rfl
@[simp] lemma mkE_one (x y : ℝ) : mkE x y 1 = y := rfl

lemma extE {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

def cross (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0
def dotE (u v : E2) : ℝ := u 0 * v 0 + u 1 * v 1
def triDet (a b c : E2) : ℝ := cross (b - a) (c - a)

@[simp] lemma cross_mkE (x₁ y₁ x₂ y₂ : ℝ) : cross (mkE x₁ y₁) (mkE x₂ y₂) = x₁ * y₂ - y₁ * x₂ := rfl
@[simp] lemma dotE_mkE (x₁ y₁ x₂ y₂ : ℝ) : dotE (mkE x₁ y₁) (mkE x₂ y₂) = x₁ * x₂ + y₁ * y₂ := rfl

lemma cross_self (u : E2) : cross u u = 0 := by unfold cross; ring
lemma cross_anti (u v : E2) : cross u v = -cross v u := by unfold cross; ring

lemma triDet_cyclic (a b c : E2) : triDet a b c = triDet b c a := by
  unfold triDet cross; simp only [PiLp.sub_apply]; ring

lemma triDet_swap23 (a b c : E2) : triDet a c b = -triDet a b c := by
  unfold triDet cross; simp only [PiLp.sub_apply]; ring

lemma triDet_eq_cross (a b c : E2) : triDet a b c = cross a b + cross b c + cross c a := by
  unfold triDet cross; simp only [PiLp.sub_apply]; ring

lemma triDet_add_right (a b c d : E2) (t : ℝ) :
    triDet a b (c + t • (d - c)) = (1 - t) * triDet a b c + t * triDet a b d := by
  unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma triDet_add_lin (a b c d : E2) (u v : ℝ) (huv : u + v = 1) :
    triDet a b (u • c + v • d) = u * triDet a b c + v * triDet a b d := by
  have hsm : u • c + v • d = c + v • (d - c) := by
    rw [show u = 1 - v by linarith]
    exact extE (by simp; ring) (by simp; ring)
  rw [hsm, triDet_add_right, show 1 - v = u by linarith]

lemma mem_convexHull_halfplane {a b : E2} {s : Set E2} (h : ∀ p ∈ s, 0 ≤ triDet a b p) :
    ∀ x ∈ convexHull ℝ s, 0 ≤ triDet a b x := by
  refine convexHull_min (t := {y : E2 | 0 ≤ triDet a b y}) h ?_
  intro y hy z hz u v hu hv huv
  change 0 ≤ triDet a b (u • y + v • z)
  rw [triDet_add_lin a b y z u v huv]
  exact add_nonneg (mul_nonneg hu hy) (mul_nonneg hv hz)

lemma strict_sep_not_mem_convexHull {a b p : E2} {s : Set E2}
    (hp : triDet a b p < 0) (hs : ∀ q ∈ s, 0 ≤ triDet a b q) :
    p ∉ convexHull ℝ s := fun hmem => by linarith [mem_convexHull_halfplane hs p hmem]

lemma cramer2 {u v w : E2} (h : cross u v ≠ 0) :
    w = (cross w v / cross u v) • u + (cross u w / cross u v) • v := by
  set d := cross u v
  have hd : d ≠ 0 := h
  have h1 : w 0 * d = cross w v * u 0 + cross u w * v 0 := by dsimp [d, cross]; ring
  have h2 : w 1 * d = cross w v * u 1 + cross u w * v 1 := by dsimp [d, cross]; ring
  apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · change w 0 = cross w v / d * u 0 + cross u w / d * v 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; exact h1
  · change w 1 = cross w v / d * u 1 + cross u w / d * v 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; exact h2

lemma cramer_decomp {p q r x : E2} (h : triDet p q r ≠ 0) :
    let α := triDet p x r / triDet p q r
    let β := triDet p q x / triDet p q r
    x = (1 - α - β) • p + α • q + β • r := by
  intro α β
  have hc := cramer2 (u := q - p) (v := r - p) (w := x - p) h
  have : x = p + (x - p) := by abel
  rw [this, hc]
  apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · change p 0 + (α * (q 0 - p 0) + β * (r 0 - p 0)) = (1 - α - β) * p 0 + α * q 0 + β * r 0; ring
  · change p 1 + (α * (q 1 - p 1) + β * (r 1 - p 1)) = (1 - α - β) * p 1 + α * q 1 + β * r 1; ring

lemma mem_convexHull_three_of_weights {p q r x : E2} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hx : x = α • p + β • q + γ • r) : x ∈ convexHull ℝ ({p, q, r} : Set E2) := by
  rw [hx]
  have hp : p ∈ convexHull ℝ ({p, q, r} : Set E2) := subset_convexHull ℝ _ (by simp)
  have hq : q ∈ convexHull ℝ ({p, q, r} : Set E2) := subset_convexHull ℝ _ (by simp)
  have hr : r ∈ convexHull ℝ ({p, q, r} : Set E2) := subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({p, q, r} : Set E2)
  rcases lt_or_eq_of_le (show γ ≤ 1 by linarith) with hγlt | hγ1
  · have h1γ : 0 < 1 - γ := by linarith
    have hmid : (α / (1 - γ)) • p + (β / (1 - γ)) • q ∈ convexHull ℝ ({p, q, r} : Set E2) :=
      hconv hp hq (div_nonneg hα h1γ.le) (div_nonneg hβ h1γ.le) (by field_simp [h1γ.ne']; linarith)
    convert hconv hmid hr h1γ.le hγ (by ring) using 1
    apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [h1γ.ne']
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    simpa [hα0, hβ0, hγ1] using hr

lemma mem_convexHull_triangle_iff {p q r x : E2} (h : 0 < triDet p q r) :
    x ∈ convexHull ℝ ({p, q, r} : Set E2) ↔
      0 ≤ triDet p q x ∧ 0 ≤ triDet q r x ∧ 0 ≤ triDet r p x := by
  constructor
  · intro hx
    refine ⟨mem_convexHull_halfplane ?_ x hx, mem_convexHull_halfplane ?_ x hx,
      mem_convexHull_halfplane ?_ x hx⟩
    · rintro y (rfl | rfl | rfl)
      · unfold triDet cross; simp only [PiLp.sub_apply]; linarith
      · unfold triDet cross; simp only [PiLp.sub_apply]; linarith
      · exact h.le
    · rintro y (rfl | rfl | rfl)
      · rw [← triDet_cyclic]; exact h.le
      · unfold triDet cross; simp only [PiLp.sub_apply]; linarith
      · unfold triDet cross; simp only [PiLp.sub_apply]; linarith
    · rintro y (rfl | rfl | rfl)
      · unfold triDet cross; simp only [PiLp.sub_apply]; linarith
      · rw [triDet_cyclic]; exact h.le
      · unfold triDet cross; simp only [PiLp.sub_apply]; linarith
  · rintro ⟨h1, h2, h3⟩
    have hne : triDet p q r ≠ 0 := h.ne'
    set α := triDet p x r / triDet p q r
    set β := triDet p q x / triDet p q r
    have hγ_eq : 1 - α - β = triDet q r x / triDet p q r := by
      dsimp [α, β]; field_simp [hne]; unfold triDet cross; simp only [PiLp.sub_apply]; ring
    exact mem_convexHull_three_of_weights
      (by rw [hγ_eq]; exact div_nonneg h2 h.le)
      (div_nonneg (by rwa [triDet_cyclic, triDet_cyclic]) h.le)
      (div_nonneg h1 h.le) (by ring) (cramer_decomp hne)

lemma mem_convexHull_ext {a b c : E2} {t : ℝ} (ht : 0 ≤ t)
    (hc : c = b + t • (b - a)) : b ∈ convexHull ℝ ({a, c} : Set E2) := by
  have h1 : 0 < 1 + t := by linarith
  have hb : b = (t / (1 + t)) • a + (1 / (1 + t)) • c := by
    rw [hc]; apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [h1.ne'] <;> ring
  rw [hb]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (div_nonneg ht h1.le) (div_nonneg zero_le_one h1.le) (by field_simp; ring)

/-! ### Measure of triangles and polygons -/

def toProdME : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma toProdME_apply (p : E2) : toProdME p = (p 0, p 1) := by
  simp [toProdME, MeasurableEquiv.finTwoArrow]

lemma toProdME_measurePreserving : MeasurePreserving toProdME volume volume :=
  (volume_preserving_piFinTwo (fun _ => ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

def unitSimplex : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

lemma measurableSet_unitSimplex : MeasurableSet unitSimplex :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

lemma volume_unitSimplex : volume unitSimplex = ENNReal.ofReal (1 / 2) := by
  set sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set up : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ q.1 + q.2}
  set diag : Set (ℝ × ℝ) := {q | q.1 + q.2 = 1}
  have hsq_vol : volume sq = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have hsym : up = (fun q : ℝ × ℝ => (1 - q.1, 1 - q.2)) ⁻¹' unitSimplex := by
    ext ⟨x, y⟩; simp only [up, unitSimplex, mem_ofPred_eq, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hxy⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hup_vol : volume up = volume unitSimplex := by
    rw [hsym]
    have hm1 : MeasurePreserving (fun x : ℝ => (1 : ℝ) - x) volume volume := by
      have hc := (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
      have heq : ((fun x : ℝ => (1 : ℝ) + x) ∘ Neg.neg) = (fun x : ℝ => (1 : ℝ) - x) := by
        ext x; simp [sub_eq_add_neg]
      rwa [heq] at hc
    exact (hm1.prod hm1).measure_preimage measurableSet_unitSimplex.nullMeasurableSet
  have hdiag_zero : volume diag = 0 := by
    have hm_diag : MeasurableSet diag := measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
    rw [Measure.volume_eq_prod]
    rw [Measure.measure_prod_null hm_diag]
    refine Filter.Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' diag = {(1 - x : ℝ)} := by
      ext y; simp only [mem_preimage, diag, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    dsimp only [Pi.zero_apply]; rw [this]; exact Real.volume_singleton
  have hunion : sq = unitSimplex ∪ up := by
    ext ⟨x, y⟩; simp only [sq, unitSimplex, up, mem_prod, mem_Icc, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases le_total (x + y) 1 with h | h
      · exact Or.inl ⟨hx0, hy0, h⟩
      · exact Or.inr ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h⟩
    · rintro (⟨hx0, hy0, hxy⟩ | ⟨hx, hy, _⟩)
      · exact ⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith⟩⟩
      · exact ⟨hx, hy⟩
  have hinter : unitSimplex ∩ up ⊆ diag := by
    rintro ⟨x, y⟩ ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩; exact le_antisymm h1 h2
  have hup_nm : NullMeasurableSet up volume := by
    rw [hsym]
    exact (((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
      measurableSet_unitSimplex).nullMeasurableSet
  have hsum : volume sq = volume unitSimplex + volume up := by
    rw [hunion]
    exact measure_union₀ hup_nm (measure_mono_null hinter hdiag_zero)
  rw [hsq_vol, hup_vol, ← two_mul] at hsum
  have h2 : (2 : ENNReal) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp (hsum.symm.trans h2.symm)

lemma volume_collinear_zero {a b : E2} (hab : a ≠ b) :
    volume {x : E2 | triDet a b x = 0} = 0 := by
  let S : AffineSubspace ℝ E2 := line[ℝ, a, b]
  have hsub : {x : E2 | triDet a b x = 0} ⊆ (S : Set E2) := by
    intro x hx
    have hv : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    let t : ℝ := if b 0 - a 0 ≠ 0 then (x 0 - a 0) / (b 0 - a 0) else (x 1 - a 1) / (b 1 - a 1)
    have hx_eq : x = AffineMap.lineMap a b t := by
      rw [AffineMap.lineMap_apply_module]
      by_cases h0 : b 0 - a 0 ≠ 0
      · have ht : t = (x 0 - a 0) / (b 0 - a 0) := if_pos h0
        apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ht]
        · field_simp [h0]; ring
        · change x 1 = (1 - (x 0 - a 0) / (b 0 - a 0)) * a 1 + (x 0 - a 0) / (b 0 - a 0) * b 1
          have hxr : (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0 := hx
          field_simp [h0]; linarith
      · have h0' : b 0 - a 0 = 0 := not_not.mp h0
        have hb0 : b 0 = a 0 := sub_eq_zero.mp h0'
        have h1 : b 1 - a 1 ≠ 0 := fun h1 => hv (extE (by simp [h0']) (by simp [h1]))
        have ht : t = (x 1 - a 1) / (b 1 - a 1) := if_neg h0
        apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ht]
        · change x 0 = (1 - (x 1 - a 1) / (b 1 - a 1)) * a 0 + (x 1 - a 1) / (b 1 - a 1) * b 0
          have hxr : (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0 := hx
          rw [hb0] at hxr ⊢
          have hx0 : x 0 = a 0 := by
            have : (b 1 - a 1) * (x 0 - a 0) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_left h1]
          rw [hx0]; ring
        · field_simp [h1]; ring
    rw [hx_eq]
    exact AffineMap.lineMap_mem_affineSpan_pair t a b
  have hne_top : S ≠ ⊤ := by
    intro htop
    let c : E2 := a + mkE (-(b 1 - a 1)) (b 0 - a 0)
    have hc : c ∈ (S : Set E2) := by rw [htop]; trivial
    have hdir : c -ᵥ a ∈ S.direction :=
      AffineSubspace.vsub_mem_direction hc (left_mem_affineSpan_pair ℝ a b)
    have hdir_eq : S.direction = Submodule.span ℝ {b -ᵥ a} := by
      rw [show S = line[ℝ, a, b] from rfl, direction_affineSpan, vectorSpan_pair,
        Submodule.span_singleton_eq_span_singleton]
      exact ⟨-1, by simp [vsub_eq_sub]⟩
    rw [hdir_eq] at hdir
    rcases Submodule.mem_span_singleton.mp hdir with ⟨t, ht⟩
    have hc_eq : c = (1 - t) • a + t • b := by
      have : c - a = t • (b - a) := by simpa [vsub_eq_sub] using ht.symm
      apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · have := congrArg (fun p : E2 => p 0) this; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
      · have := congrArg (fun p : E2 => p 1) this; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
    have hdet : triDet a b c = 0 := by
      rw [hc_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hsq : triDet a b c = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      dsimp [c]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, mkE_zero, mkE_one]; ring
    have h0 : b 0 - a 0 = 0 := by nlinarith
    have h1 : b 1 - a 1 = 0 := by nlinarith
    exact hab (extE (by linarith) (by linarith)).symm
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hne_top)

lemma volume_triangle (a b c : E2) :
    volume (convexHull ℝ ({a, b, c} : Set E2)) = ENNReal.ofReal (|triDet a b c| / 2) := by
  by_cases hdet : triDet a b c = 0
  · rw [hdet, abs_zero, zero_div, ENNReal.ofReal_zero]
    by_cases hab : a = b
    · rw [hab]
      by_cases hac : b = c
      · rw [hac]; simp [convexHull_singleton, measure_singleton]
      · refine measure_mono_null (convexHull_min (t := {x : E2 | triDet b c x = 0}) ?_ ?_) (volume_collinear_zero hac)
        · rintro y (hy | hy | hy) <;> rw [hy] <;>
            (change triDet b c _ = 0; unfold triDet cross; simp only [PiLp.sub_apply]; ring)
        · intro y hy z hz u v _ _ huv
          change triDet b c (u • y + v • z) = 0
          rw [triDet_add_lin b c y z u v huv, hy, hz]; ring
    · refine measure_mono_null (convexHull_min (t := {x : E2 | triDet a b x = 0}) ?_ ?_) (volume_collinear_zero hab)
      · rintro y (hy | hy | hy) <;> rw [hy]
        · change triDet a b _ = 0; unfold triDet cross; simp only [PiLp.sub_apply]; ring
        · change triDet a b _ = 0; unfold triDet cross; simp only [PiLp.sub_apply]; ring
        · exact hdet
      · intro y hy z hz u v _ _ huv
        change triDet a b (u • y + v • z) = 0
        rw [triDet_add_lin a b y z u v huv, hy, hz]; ring
  · let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun q => (q.1 * (b 0 - a 0) + q.2 * (c 0 - a 0), q.1 * (b 1 - a 1) + q.2 * (c 1 - a 1))
        map_add' := fun q r => by ext <;> simp <;> ring
        map_smul' := fun t q => by ext <;> simp <;> ring }
    have hLdet : L.det = triDet a b c := by
      let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
      have hconj : (e.symm.toLinearMap.comp (L.comp e.toLinearMap)).det = L.det :=
        LinearMap.det_conj L e.symm
      rw [← hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
      simp [LinearMap.toMatrix'_apply, e, L, triDet, cross]
      ring
    have hiff : ∀ x : E2, x ∈ convexHull ℝ ({a, b, c} : Set E2) ↔
        toProdME x ∈ (fun q : ℝ × ℝ => (a 0, a 1) + q) '' (L '' unitSimplex) := by
      intro x; constructor
      · intro hx
        have htri : 0 ≤ triDet a x c / triDet a b c ∧ 0 ≤ triDet a b x / triDet a b c ∧
            triDet a x c / triDet a b c + triDet a b x / triDet a b c ≤ 1 := by
          rcases lt_or_gt_of_ne hdet with hneg | hpos
          · have hpos' : 0 < triDet a c b := by rw [triDet_swap23]; linarith
            have hswap : ({a, b, c} : Set E2) = {a, c, b} := by ext; simp; tauto
            rw [hswap, mem_convexHull_triangle_iff hpos'] at hx
            rcases hx with ⟨h1, h2, h3⟩
            have hs : triDet a x c / triDet a b c = triDet a c x / triDet a c b := by
              rw [triDet_swap23 a x c, triDet_swap23 a b c]; ring
            have ht : triDet a b x / triDet a b c = triDet a x b / triDet a c b := by
              rw [triDet_swap23 a b x, triDet_swap23 a b c]; ring
            refine ⟨by rw [hs]; exact div_nonneg h1 hpos'.le,
              by rw [ht]; exact div_nonneg (by rw [triDet_cyclic a x b, triDet_cyclic x b a]; exact h3) hpos'.le, ?_⟩
            have : 1 - (triDet a x c / triDet a b c + triDet a b x / triDet a b c) =
                triDet c b x / triDet a c b := by
              rw [hs, ht]; field_simp [hpos'.ne']
              unfold triDet cross; simp only [PiLp.sub_apply]; ring
            have := div_nonneg h2 hpos'.le; linarith
          · rw [mem_convexHull_triangle_iff hpos] at hx
            rcases hx with ⟨h1, h2, h3⟩
            refine ⟨div_nonneg (by rwa [triDet_cyclic, triDet_cyclic]) hpos.le,
              div_nonneg h1 hpos.le, ?_⟩
            have : 1 - (triDet a x c / triDet a b c + triDet a b x / triDet a b c) =
                triDet b c x / triDet a b c := by
              field_simp [hpos.ne']; unfold triDet cross; simp only [PiLp.sub_apply]; ring
            have := div_nonneg h2 hpos.le; linarith
        set s := triDet a x c / triDet a b c
        set t := triDet a b x / triDet a b c
        refine ⟨L (s, t), ⟨(s, t), htri, rfl⟩, ?_⟩
        have hx_eq := cramer_decomp (p := a) (q := b) (r := c) (x := x) hdet
        ext <;> simp only [toProdME_apply, L, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add]
        · have := congrArg (fun p : E2 => p 0) hx_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
        · have := congrArg (fun p : E2 => p 1) hx_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
      · rintro ⟨_, ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩, hxeq⟩
        have hxeq' : (a 0 + (s * (b 0 - a 0) + t * (c 0 - a 0)), a 1 + (s * (b 1 - a 1) + t * (c 1 - a 1))) = (x 0, x 1) := by
          simpa [L, toProdME_apply] using hxeq
        have hx0 : x 0 = a 0 + (s * (b 0 - a 0) + t * (c 0 - a 0)) := (Prod.mk.inj hxeq').1.symm
        have hx1 : x 1 = a 1 + (s * (b 1 - a 1) + t * (c 1 - a 1)) := (Prod.mk.inj hxeq').2.symm
        refine mem_convexHull_three_of_weights (α := 1 - s - t) (β := s) (γ := t)
          (by linarith) hs ht (by ring) ?_
        apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hx1] <;> ring
    have hpre : convexHull ℝ ({a, b, c} : Set E2) =
        toProdME ⁻¹' ((fun q : ℝ × ℝ => (a 0, a 1) + q) '' (L '' unitSimplex)) := ext hiff
    have hms_img : MeasurableSet ((fun q : ℝ × ℝ => (a 0, a 1) + q) '' (L '' unitSimplex)) := by
      have hcompact : IsCompact unitSimplex :=
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
          ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_const continuous_snd).inter
              (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
          (fun ⟨x, y⟩ ⟨hx, hy, hxy⟩ => ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩)
      exact (((hcompact.image L.continuous_of_finiteDimensional).image
        (continuous_const.add continuous_id)).isClosed).measurableSet
    rw [hpre, toProdME_measurePreserving.measure_preimage hms_img.nullMeasurableSet,
      image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap volume L unitSimplex,
      hLdet, volume_unitSimplex, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1; ring

/-! ### Strictly CCW polygons -/

def IsCCWAll {k : ℕ} (p : Fin k → E2) : Prop :=
  ∀ a b c : Fin k, a < b → b < c → 0 < triDet (p a) (p b) (p c)

lemma isCCWAll_cyclic_tri {k : ℕ} {p : Fin k → E2} (hp : IsCCWAll p)
    (a b c : Fin k) (hcyc : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :
    0 < triDet (p a) (p b) (p c) := by
  rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hp a b c h1 h2
  · rw [triDet_cyclic]; exact hp b c a h1 h2
  · rw [triDet_cyclic, triDet_cyclic]; exact hp c a b h1 h2

private lemma fin_pred_val {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (i.val + k - 1) % k = if i.val = 0 then k - 1 else i.val - 1 := by
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma fin_succ_val {k : ℕ} (i : Fin k) :
    (i.val + 1) % k = if i.val + 1 = k then 0 else i.val + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_mod_succ {k : ℕ} (a i : ℕ) :
    (a + (i + 1) % k) % k = ((a + i) % k + 1) % k := by
  rw [Nat.add_mod a ((i + 1) % k) k, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((a + i) % k) 1 k, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma isCCWAll_injective {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2} (hp : IsCCWAll p) :
    Function.Injective p := by
  intro i j hij; by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  by_cases h1 : 0 < i.val
  · have := hp ⟨0, by omega⟩ i j (by simp only [Fin.lt_def]; omega) hlt
    rw [hij] at this; unfold triDet cross at this; simp only [PiLp.sub_apply] at this; linarith
  · by_cases h2 : j.val + 1 < k
    · have := hp i j ⟨j.val + 1, h2⟩ hlt (by simp only [Fin.lt_def]; omega)
      rw [hij] at this; unfold triDet cross at this; simp only [PiLp.sub_apply] at this; linarith
    · have := hp i ⟨1, by omega⟩ j (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      rw [hij] at this; unfold triDet cross at this; simp only [PiLp.sub_apply] at this; linarith

lemma isCCWAll_edge_pos {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2} (hp : IsCCWAll p)
    (i j : Fin k) (h1 : j ≠ i) (h2 : j.val ≠ (i.val + 1) % k) :
    0 < triDet (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (p j) := by
  set i1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  refine isCCWAll_cyclic_tri hp i i1 j ?_
  have hji : j.val ≠ i.val := fun e => h1 (Fin.ext e)
  have hji1 : j.val ≠ i1.val := fun e => h2 e
  simp only [Fin.lt_def]
  by_cases hw : i.val + 1 < k
  · have : i1.val = i.val + 1 := Nat.mod_eq_of_lt hw; omega
  · have : i1.val = 0 := by dsimp [i1]; rw [show i.val + 1 = k by omega, Nat.mod_self]
    omega

lemma isCCWAll_edge_nonneg {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2} (hp : IsCCWAll p)
    (i j : Fin k) :
    0 ≤ triDet (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (p j) := by
  by_cases h1 : j = i
  · rw [h1]; simp [triDet, cross]
  · by_cases h2 : j.val = (i.val + 1) % k
    · rw [show j = ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext h2]
      unfold triDet cross; simp only [PiLp.sub_apply]; linarith
    · exact (isCCWAll_edge_pos hk hp i j h1 h2).le

lemma isCCWAll_isVertexSet {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2} (hp : IsCCWAll p) :
    IsVertexSet k (Finset.univ.image p) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (isCCWAll_injective hk hp), Finset.card_fin], ?_⟩
  intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  set im : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  set ip : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  refine strict_sep_not_mem_convexHull (a := p im) (b := p ip) ?_ ?_
  · rw [triDet_swap23 (p im) (p i) (p ip)]
    suffices 0 < triDet (p im) (p i) (p ip) by linarith
    refine isCCWAll_cyclic_tri hp im i ip ?_
    simp only [Fin.lt_def, im, ip, fin_pred_val hk i, fin_succ_val i]
    split_ifs <;> omega
  · rintro q ⟨hqS, hqne⟩; rcases Finset.mem_image.mp hqS with ⟨j, _, rfl⟩
    have hji : j.val ≠ i.val := fun e => hqne (by simp [Fin.ext e])
    by_cases hjm : j = im
    · rw [hjm]; unfold triDet cross; simp only [PiLp.sub_apply]; linarith
    · by_cases hjp : j = ip
      · rw [hjp]; unfold triDet cross; simp only [PiLp.sub_apply]; linarith
      · have hjmv : j.val ≠ im.val := fun e => hjm (Fin.ext e)
        have hjpv : j.val ≠ ip.val := fun e => hjp (Fin.ext e)
        apply le_of_lt
        refine isCCWAll_cyclic_tri hp im ip j ?_
        dsimp only [im, ip] at hjmv hjpv ⊢
        simp only [Fin.lt_def, fin_pred_val hk i, fin_succ_val i] at hjmv hjpv ⊢
        split_ifs at hjmv hjpv ⊢ <;> omega

lemma isCCWAll_of_edges {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2}
    (he : ∀ i j : Fin k, j ≠ i → j.val ≠ (i.val + 1) % k →
      0 < triDet (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (p j)) :
    IsCCWAll p := by
  have hshift : ∀ a b c : Fin k,
      0 < (b.val + k - a.val) % k → (b.val + k - a.val) % k < (c.val + k - a.val) % k →
      0 < triDet (p a) (p b) (p c) := by
    intro a
    set q : Fin k → E2 := fun t => p ⟨(a.val + t.val) % k, Nat.mod_lt _ (by omega)⟩
    have hq_edge : ∀ i j : Fin k, j ≠ i → j.val ≠ (i.val + 1) % k →
        0 < triDet (q i) (q ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (q j) := by
      intro i j h1 h2; dsimp [q]
      have hmod : (a.val + (i.val + 1) % k) % k = ((a.val + i.val) % k + 1) % k := add_mod_succ a.val i.val
      rw [show (⟨(a.val + (i.val + 1) % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨((a.val + i.val) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod]
      refine he _ _ (fun e => h1 (Fin.ext (by
        have hv := congrArg Fin.val e; dsimp at hv
        have h1' : (a.val + j.val) % k = (a.val + i.val) % k := hv
        by_cases hj : a.val + j.val < k <;> by_cases hi : a.val + i.val < k
        · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h1'; omega
        · rw [Nat.mod_eq_of_lt hj, show a.val + i.val = (a.val + i.val - k) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'; omega
        · rw [Nat.mod_eq_of_lt hi, show a.val + j.val = (a.val + j.val - k) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'; omega
        · rw [show a.val + j.val = (a.val + j.val - k) + k by omega,
            show a.val + i.val = (a.val + i.val - k) + k by omega,
            Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'; omega)))
        (fun e => h2 (by
          dsimp at e; rw [← hmod] at e
          have h1' : (a.val + j.val) % k = (a.val + (i.val + 1) % k) % k := e
          have hi1_lt : (i.val + 1) % k < k := Nat.mod_lt _ (by omega)
          by_cases hj : a.val + j.val < k <;> by_cases hi : a.val + (i.val + 1) % k < k
          · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h1'; omega
          · rw [Nat.mod_eq_of_lt hj, show a.val + (i.val + 1) % k = (a.val + (i.val + 1) % k - k) + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'; omega
          · rw [Nat.mod_eq_of_lt hi, show a.val + j.val = (a.val + j.val - k) + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'; omega
          · rw [show a.val + j.val = (a.val + j.val - k) + k by omega,
              show a.val + (i.val + 1) % k = (a.val + (i.val + 1) % k - k) + k by omega,
              Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'; omega))
    let v : Fin k → E2 := fun t => q t - q ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let ik : Fin k := ⟨k - 1, by omega⟩
    have hD : 0 < cross (v i1) (v ik) := by
      have := hq_edge ⟨0, by omega⟩ ik
        (fun e => by have := congrArg Fin.val e; simp [ik] at this; omega)
        (by dsimp [ik]; rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < k)]; omega)
      simpa [triDet, v, i1, ik, Nat.mod_eq_of_lt (show 0 + 1 < k by omega)] using this
    let α : Fin k → ℝ := fun t => cross (v t) (v ik) / cross (v i1) (v ik)
    let β : Fin k → ℝ := fun t => cross (v i1) (v t) / cross (v i1) (v ik)
    have hα_pos : ∀ t : Fin k, 1 ≤ t.val → t.val < k - 1 → 0 < α t := by
      intro t ht1 ht2; refine div_pos ?_ hD
      by_cases ht_eq : t.val = 1
      · rw [show t = i1 from Fin.ext ht_eq]; exact hD
      · have := hq_edge ik t
          (fun e => by have := congrArg Fin.val e; simp [ik] at this; omega)
          (by simp [ik]; rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]; omega)
        rw [show (⟨(ik.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp [ik]; rw [show k - 1 + 1 = k by omega, Nat.mod_self]), triDet_cyclic] at this
        simpa [triDet, v] using this
    have hstep : ∀ t : Fin k, 1 ≤ t.val → (ht2 : t.val + 1 < k) →
        0 < cross (v t) (v ⟨t.val + 1, ht2⟩) := by
      intro t ht1 ht2
      have := hq_edge t ⟨0, by omega⟩
        (fun e => by have := congrArg Fin.val e; simp at this; omega) (by simp [Nat.mod_eq_of_lt ht2])
      rw [triDet_cyclic, triDet_cyclic] at this
      simpa [triDet, v, Nat.mod_eq_of_lt ht2] using this
    have hslope_step : ∀ t : Fin k, 1 ≤ t.val → (ht2 : t.val + 1 < k - 1) →
        β t / α t < β ⟨t.val + 1, by omega⟩ / α ⟨t.val + 1, by omega⟩ := by
      intro t ht1 ht2
      have ha1 := hα_pos t ht1 (by omega)
      have ha2 := hα_pos ⟨t.val + 1, by omega⟩ (show 1 ≤ t.val + 1 by omega) ht2
      have hcr := hstep t ht1 (by omega)
      have hdeq : cross (v t) (v ⟨t.val + 1, by omega⟩) =
          (α t * β ⟨t.val + 1, by omega⟩ - β t * α ⟨t.val + 1, by omega⟩) * cross (v i1) (v ik) := by
        conv_lhs => rw [cramer2 (w := v t) hD.ne', cramer2 (w := v ⟨t.val + 1, by omega⟩) hD.ne']
        dsimp [α, β]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [div_lt_div_iff₀ ha1 ha2]; nlinarith
    have hslope_lt : ∀ m : ℕ, ∀ t : Fin k, 1 ≤ t.val → (htm : t.val + m < k - 1) → 0 < m →
        β t / α t < β ⟨t.val + m, by omega⟩ / α ⟨t.val + m, by omega⟩ := by
      intro m; induction m with
      | zero => intro _ _ _ h; omega
      | succ m ih =>
        intro t ht1 htm _
        by_cases hm0 : m = 0
        · subst hm0; simpa using hslope_step t ht1 (by omega)
        · exact lt_trans (ih t ht1 (by omega) (by omega))
            (by simpa [Nat.add_assoc] using hslope_step ⟨t.val + m, by omega⟩ (show 1 ≤ t.val + m by omega) (by omega))
    intro b c hb hbc
    set tb : Fin k := ⟨(b.val + k - a.val) % k, Nat.mod_lt _ (by omega)⟩
    set tc : Fin k := ⟨(c.val + k - a.val) % k, Nat.mod_lt _ (by omega)⟩
    have hmod_cancel : ∀ x : Fin k, (a.val + (x.val + k - a.val) % k) % k = x.val := fun x => by
      by_cases hle : a.val ≤ x.val
      · rw [show x.val + k - a.val = (x.val - a.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show x.val - a.val < k by omega), show a.val + (x.val - a.val) = x.val by omega]
        exact Nat.mod_eq_of_lt x.isLt
      · rw [Nat.mod_eq_of_lt (show x.val + k - a.val < k by omega),
          show a.val + (x.val + k - a.val) = x.val + k by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt x.isLt
    have hqb : q tb = p b := by dsimp [q, tb]; congr 1; apply Fin.ext; exact hmod_cancel b
    have hqc : q tc = p c := by dsimp [q, tc]; congr 1; apply Fin.ext; exact hmod_cancel c
    have hq0 : q ⟨0, by omega⟩ = p a := by dsimp [q]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt
    rw [← hq0, ← hqb, ← hqc]; change 0 < cross (v tb) (v tc)
    by_cases hck : tc.val = k - 1
    · rw [show tc = ik from Fin.ext hck]
      exact (div_pos_iff_of_pos_right hD).mp (hα_pos tb (by dsimp [tb]; omega) (by have := tc.isLt; dsimp [tb, tc] at hck hbc ⊢; omega))
    · have htc_lt : tc.val < k - 1 := by have := tc.isLt; omega
      have htb_pos : 1 ≤ tb.val := by dsimp [tb]; omega
      have htb_lt : tb.val < tc.val := hbc
      have ha1 := hα_pos tb htb_pos (by omega)
      have ha2 := hα_pos tc (by omega) htc_lt
      have hsl := hslope_lt (tc.val - tb.val) tb htb_pos (by omega) (by omega)
      rw [show (⟨tb.val + (tc.val - tb.val), by omega⟩ : Fin k) = tc from Fin.ext (by dsimp; omega)] at hsl
      have hnum : 0 < α tb * β tc - β tb * α tc := by rw [div_lt_div_iff₀ ha1 ha2] at hsl; linarith
      have hdeq : cross (v tb) (v tc) = (α tb * β tc - β tb * α tc) * cross (v i1) (v ik) := by
        conv_lhs => rw [cramer2 (w := v tb) hD.ne', cramer2 (w := v tc) hD.ne']
        dsimp [α, β]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdeq]; exact mul_pos hnum hD
  intro a b c hab hbc
  have h1 : a.val < b.val := hab
  have h2 : b.val < c.val := hbc
  have h3 : c.val < k := c.isLt
  have hbm : (b.val + k - a.val) % k = b.val - a.val := by
    rw [show b.val + k - a.val = (b.val - a.val) + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hcm : (c.val + k - a.val) % k = c.val - a.val := by
    rw [show c.val + k - a.val = (c.val - a.val) + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  exact hshift a b c (by rw [hbm]; omega) (by rw [hbm, hcm]; omega)

lemma mem_convexHull_ccw_iff {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2} (hp : IsCCWAll p) (x : E2) :
    x ∈ convexHull ℝ (Set.range p) ↔
      ∀ i : Fin k, 0 ≤ triDet (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) x := by
  constructor
  · intro hx i
    refine mem_convexHull_halfplane ?_ x hx
    rintro _ ⟨j, rfl⟩; exact isCCWAll_edge_nonneg hk hp i j
  · intro hx
    have h01 : 0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) x := by
      simpa [Nat.mod_eq_of_lt (show 0 + 1 < k by omega)] using hx ⟨0, by omega⟩
    have h0last : 0 ≤ triDet (p ⟨0, by omega⟩) x (p ⟨k - 1, by omega⟩) := by
      rw [← triDet_cyclic (p ⟨k - 1, by omega⟩)]
      simpa [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]] using
        hx ⟨k - 1, by omega⟩
    have hgoal : ∀ d m : ℕ, 1 ≤ m → (hmk : m ≤ k - 2) → k - 2 - m = d →
        0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨m, by omega⟩) x →
        ∃ j : ℕ, m ≤ j ∧ ∃ hjk : j ≤ k - 2,
          0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨j, by omega⟩) x ∧
          0 ≤ triDet (p ⟨0, by omega⟩) x (p ⟨j + 1, by omega⟩) := by
      intro d; induction d with
      | zero =>
        intro m _ hmk hd hpm
        exact ⟨m, le_rfl, hmk, hpm, by simpa [show m + 1 = k - 1 by omega] using h0last⟩
      | succ d ih =>
        intro m hm1 hmk hd hpm
        by_cases hnext : 0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨m + 1, by omega⟩) x
        · rcases ih (m + 1) (by omega) (by omega) (by omega) hnext with ⟨j, hmj, hjk, hj1, hj2⟩
          exact ⟨j, by omega, hjk, hj1, hj2⟩
        · exact ⟨m, le_rfl, hmk, hpm, by rw [triDet_swap23]; linarith⟩
    rcases hgoal (k - 2 - 1) 1 le_rfl (by omega) rfl h01 with ⟨j, h1j, hjk, hj1, hj2⟩
    have htri : 0 < triDet (p ⟨0, by omega⟩) (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩) :=
      hp ⟨0, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
    refine convexHull_mono (by rintro y (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
      ((mem_convexHull_triangle_iff htri).mpr ⟨hj1,
        by simpa [Nat.mod_eq_of_lt (show j + 1 < k by omega)] using hx ⟨j, by omega⟩,
        by rwa [triDet_cyclic]⟩)

lemma shoelace_eq_fan {k : ℕ} (hk : 3 ≤ k) (p : Fin k → E2) :
    ∑ i : Fin (k - 2), triDet (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩) =
      ∑ i : Fin k, cross (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  have htel : ∀ m : ℕ, (hm : m + 2 ≤ k) →
      ∑ i ∈ Finset.range m,
        (if h : i + 2 < k then triDet (p ⟨0, by omega⟩) (p ⟨i + 1, by omega⟩) (p ⟨i + 2, h⟩) else 0) =
      cross (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) +
      (∑ i ∈ Finset.range m, if h : i + 2 < k then cross (p ⟨i + 1, by omega⟩) (p ⟨i + 2, h⟩) else 0) +
      cross (p ⟨m + 1, by omega⟩) (p ⟨0, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty, add_zero]; rw [cross_anti]; ring
    | succ m ih =>
      intro hm; rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ,
        dif_pos (by omega : m + 2 < k), dif_pos (by omega : m + 2 < k), triDet_eq_cross,
        cross_anti (p ⟨m + 1, by omega⟩) (p ⟨0, by omega⟩)]; ring
  have hfl : ∑ i : Fin (k - 2),
      triDet (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩) =
      ∑ n ∈ Finset.range (k - 2),
        (if h : n + 2 < k then triDet (p ⟨0, by omega⟩) (p ⟨n + 1, by omega⟩) (p ⟨n + 2, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos (show i.val + 2 < k by omega)]
  have hfr : ∑ i : Fin k, cross (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
      cross (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) +
      (∑ i ∈ Finset.range (k - 2),
        if h : i + 2 < k then cross (p ⟨i + 1, by omega⟩) (p ⟨i + 2, h⟩) else 0) +
      cross (p ⟨k - 1, by omega⟩) (p ⟨0, by omega⟩) := by
    have h1 : ∑ i : Fin k, cross (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
        ∑ n ∈ Finset.range k, (if h : n < k then
          cross (p ⟨n, h⟩) (p ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
    have hsplit : ∑ n ∈ Finset.range k, (if h : n < k then
          cross (p ⟨n, h⟩) (p ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) =
        (if h : 0 < k then cross (p ⟨0, h⟩) (p ⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) +
        (∑ i ∈ Finset.range (k - 2), if h : i + 1 < k then
          cross (p ⟨i + 1, h⟩) (p ⟨(i + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) +
        (if h : k - 2 + 1 < k then
          cross (p ⟨k - 2 + 1, h⟩) (p ⟨(k - 2 + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) := by
      have hr : Finset.range k = Finset.range ((k - 2 + 1) + 1) := by congr 1; omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    rw [h1, hsplit]
    have hlast : (if h : k - 2 + 1 < k then
        cross (p ⟨k - 2 + 1, h⟩) (p ⟨(k - 2 + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) =
        cross (p ⟨k - 1, by omega⟩) (p ⟨0, by omega⟩) := by
      rw [dif_pos (show k - 2 + 1 < k by omega)]
      congr 1
      · congr 1; apply Fin.ext; dsimp; omega
      · congr 1; apply Fin.ext; dsimp; rw [show k - 2 + 1 + 1 = k by omega, Nat.mod_self]
    have hfirst : (if h : 0 < k then
        cross (p ⟨0, h⟩) (p ⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) =
        cross (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) := by
      rw [dif_pos (show 0 < k by omega)]
      congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hmid : ∑ i ∈ Finset.range (k - 2), (if h : i + 1 < k then
        cross (p ⟨i + 1, h⟩) (p ⟨(i + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩) else 0) =
        ∑ i ∈ Finset.range (k - 2),
          if h : i + 2 < k then cross (p ⟨i + 1, by omega⟩) (p ⟨i + 2, h⟩) else 0 :=
      Finset.sum_congr rfl fun i hi => by
        have hik : i < k - 2 := Finset.mem_range.mp hi
        rw [dif_pos (show i + 1 < k by omega), dif_pos (show i + 2 < k by omega)]
        congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    rw [hlast, hfirst, hmid]
  have hkm : p ⟨k - 1, by omega⟩ = p ⟨(k - 2) + 1, by omega⟩ := by
    congr 1; apply Fin.ext; dsimp; omega
  rw [hfl, hfr, hkm, htel (k - 2) (by omega)]

lemma volume_ccw_polygon {k : ℕ} (hk : 3 ≤ k) {p : Fin k → E2} (hp : IsCCWAll p) :
    volume (convexHull ℝ (Set.range p)) =
      ENNReal.ofReal ((∑ i : Fin k, cross (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) / 2) := by
  let T : Fin (k - 2) → Set E2 := fun i =>
    convexHull ℝ ({p ⟨0, by omega⟩, p ⟨i.val + 1, by omega⟩, p ⟨i.val + 2, by omega⟩} : Set E2)
  have hunion : convexHull ℝ (Set.range p) = ⋃ i : Fin (k - 2), T i := by
    ext x; constructor
    · intro hx; rw [mem_convexHull_ccw_iff hk hp] at hx
      have h01 : 0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) x := by
        simpa [Nat.mod_eq_of_lt (show 0 + 1 < k by omega)] using hx ⟨0, by omega⟩
      have h0last : 0 ≤ triDet (p ⟨0, by omega⟩) x (p ⟨k - 1, by omega⟩) := by
        rw [← triDet_cyclic (p ⟨k - 1, by omega⟩)]
        simpa [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]] using
          hx ⟨k - 1, by omega⟩
      have hgoal : ∀ d m : ℕ, 1 ≤ m → (hmk : m ≤ k - 2) → k - 2 - m = d →
          0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨m, by omega⟩) x →
          ∃ j : ℕ, m ≤ j ∧ ∃ hjk : j ≤ k - 2,
            0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨j, by omega⟩) x ∧
            0 ≤ triDet (p ⟨0, by omega⟩) x (p ⟨j + 1, by omega⟩) := by
        intro d; induction d with
        | zero =>
          intro m _ hmk hd hpm
          exact ⟨m, le_rfl, hmk, hpm, by simpa [show m + 1 = k - 1 by omega] using h0last⟩
        | succ d ih =>
          intro m hm1 hmk hd hpm
          by_cases hnext : 0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨m + 1, by omega⟩) x
          · rcases ih (m + 1) (by omega) (by omega) (by omega) hnext with ⟨j, hmj, hjk, hj1, hj2⟩
            exact ⟨j, by omega, hjk, hj1, hj2⟩
          · exact ⟨m, le_rfl, hmk, hpm, by rw [triDet_swap23]; linarith⟩
      rcases hgoal (k - 2 - 1) 1 le_rfl (by omega) rfl h01 with ⟨j, h1j, hjk, hj1, hj2⟩
      refine mem_iUnion.mpr ⟨⟨j - 1, by omega⟩, ?_⟩
      have htri : 0 < triDet (p ⟨0, by omega⟩) (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩) :=
        hp ⟨0, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      dsimp [T]; simp only [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
      exact (mem_convexHull_triangle_iff htri).mpr ⟨hj1,
        by simpa [Nat.mod_eq_of_lt (show j + 1 < k by omega)] using hx ⟨j, by omega⟩,
        by rwa [triDet_cyclic]⟩
    · intro hx; rcases mem_iUnion.mp hx with ⟨i, hi⟩
      exact convexHull_mono (by rintro y (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩) hi
  have hms : ∀ i : Fin (k - 2), MeasurableSet (T i) := fun i =>
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite ({p ⟨0, by omega⟩, p ⟨i.val + 1, by omega⟩, p ⟨i.val + 2, by omega⟩} : Set E2))).isClosed.measurableSet
  have hdisj : Pairwise fun i j : Fin (k - 2) => AEDisjoint volume (T i) (T j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hsub : T i ∩ T j ⊆ {x : E2 | triDet (p ⟨0, by omega⟩) (p ⟨i.val + 2, by omega⟩) x = 0} := by
      rintro x ⟨hxi, hxj⟩
      have hti : 0 < triDet (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩) :=
        hp _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      have hle1 : triDet (p ⟨0, by omega⟩) (p ⟨i.val + 2, by omega⟩) x ≤ 0 := by
        have := ((mem_convexHull_triangle_iff hti).mp hxi).2.2
        rw [triDet_cyclic, triDet_swap23] at this; linarith
      have hge1 : 0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨i.val + 2, by omega⟩) x := by
        refine mem_convexHull_halfplane ?_ x hxj
        rintro q (rfl | rfl | rfl)
        · simp [triDet, cross]
        · by_cases heq : i.val + 2 = j.val + 1
          · rw [show (⟨j.val + 1, by omega⟩ : Fin k) = ⟨i.val + 2, by omega⟩ from Fin.ext heq.symm]
            unfold triDet cross; simp only [PiLp.sub_apply]; ring_nf; linarith
          · exact (hp _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def] at hlt ⊢; omega)).le
        · exact (hp _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def] at hlt ⊢; omega)).le
      exact le_antisymm hle1 hge1
    exact measure_mono_null hsub (volume_collinear_zero (fun e => by
      have := congrArg Fin.val (isCCWAll_injective hk hp e); dsimp at this; omega))
  rw [hunion, measure_iUnion₀ hdisj (fun i => (hms i).nullMeasurableSet), tsum_fintype]
  have hnn : ∀ i : Fin (k - 2),
      0 ≤ triDet (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩) :=
    fun i => (hp _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)).le
  rw [show ∑ i : Fin (k - 2), volume (T i) =
      ∑ i : Fin (k - 2), ENNReal.ofReal
        (triDet (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩) / 2) from
      Finset.sum_congr rfl fun i _ => by rw [volume_triangle, abs_of_nonneg (hnn i)],
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hnn i) (by norm_num)),
    ← Finset.sum_div, shoelace_eq_fan hk p]

lemma mem_convexHull_pair_of_comb {a b x : E2} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : x = (1 - t) • a + t • b) {s : Set E2} (ha : a ∈ s) (hb : b ∈ s) :
    x ∈ convexHull ℝ s := by
  rw [hx]
  exact convex_convexHull ℝ s (subset_convexHull ℝ s ha) (subset_convexHull ℝ s hb)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 t)

lemma ccw_order_of_isVertexSet {k : ℕ} (hk : 3 ≤ k) {S : Finset E2} (hS : IsVertexSet k S) :
    ∃ p : Fin k → E2, Finset.univ.image p = S ∧ IsCCWAll p := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hS.1]; omega)
  let key : E2 → ℝ ×ₗ ℝ := fun x => toLex (x 0, x 1)
  let p0 : E2 := (S.image key).min' (hne.image key) |> ofLex |> fun q => mkE q.1 q.2
  have hp0_mem : p0 ∈ S := by
    rcases Finset.mem_image.mp (Finset.min'_mem (S.image key) (hne.image key)) with ⟨x, hx, hxe⟩
    have : p0 = x := by dsimp [p0]; rw [← hxe]; exact extE rfl rfl
    rwa [this]
  have hp0_le : ∀ q ∈ S, q ≠ p0 → p0 0 < q 0 ∨ (p0 0 = q 0 ∧ p0 1 < q 1) := by
    intro q hq hne'
    have hm : key p0 ≤ key q := by
      have : key p0 = (S.image key).min' (hne.image key) := by dsimp [p0, key]; apply ofLex_inj.mp; rfl
      rw [this]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem key hq)
    rw [Prod.Lex.le_iff] at hm
    rcases hm with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne hle (fun e => hne' (extE heq.symm e.symm))⟩
  let sl : E2 → ℝ ×ₗ ℝ := fun q =>
    if q 0 = p0 0 then toLex (1, 0) else toLex (0, (q 1 - p0 1) / (q 0 - p0 0))
  have hsl_cross : ∀ q r : E2, q ∈ S.erase p0 → r ∈ S.erase p0 →
      (sl q < sl r ↔ 0 < cross (q - p0) (r - p0)) := by
    intro q r hq hr
    have hq0 := hp0_le q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    have hr0 := hp0_le r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
    dsimp [sl]
    by_cases hqe : q 0 = p0 0 <;> by_cases hre : r 0 = p0 0
    · simp only [hqe, hre, if_true, lt_self_iff_false, false_iff, not_lt]
      unfold cross; simp only [PiLp.sub_apply, hqe, hre, sub_self, zero_mul, mul_zero]; linarith
    · have hrg : 0 < r 0 - p0 0 := by rcases hr0 with h | ⟨h, _⟩ <;> [linarith; exact absurd h.symm hre]
      have hqg : 0 < q 1 - p0 1 := by rcases hq0 with h | ⟨_, h⟩ <;> [linarith; linarith]
      have hnotlt : ¬ (toLex ((1 : ℝ), (0 : ℝ)) < toLex ((0 : ℝ), (r 1 - p0 1) / (r 0 - p0 0))) := by
        rw [Prod.Lex.lt_iff]; norm_num
      simp only [hqe, hre, if_true, if_false, hnotlt, false_iff, not_lt]
      unfold cross; simp only [PiLp.sub_apply, hqe, sub_self, zero_mul, zero_sub]; nlinarith
    · have hqg : 0 < q 0 - p0 0 := by rcases hq0 with h | ⟨h, _⟩ <;> [linarith; exact absurd h.symm hqe]
      have hrg : 0 < r 1 - p0 1 := by rcases hr0 with h | ⟨_, h⟩ <;> [linarith; linarith]
      have hlt' : toLex ((0 : ℝ), (q 1 - p0 1) / (q 0 - p0 0)) < toLex ((1 : ℝ), (0 : ℝ)) := by
        rw [Prod.Lex.lt_iff]; left; norm_num
      simp only [hqe, hre, if_true, if_false, hlt', true_iff]
      unfold cross; simp only [PiLp.sub_apply, hre, sub_self, mul_zero, sub_zero]; nlinarith
    · have hqg : 0 < q 0 - p0 0 := by rcases hq0 with h | ⟨h, _⟩ <;> [linarith; exact absurd h.symm hqe]
      have hrg : 0 < r 0 - p0 0 := by rcases hr0 with h | ⟨h, _⟩ <;> [linarith; exact absurd h.symm hre]
      have hlex : toLex ((0 : ℝ), (q 1 - p0 1) / (q 0 - p0 0)) < toLex ((0 : ℝ), (r 1 - p0 1) / (r 0 - p0 0)) ↔
          (q 1 - p0 1) / (q 0 - p0 0) < (r 1 - p0 1) / (r 0 - p0 0) := by
        rw [Prod.Lex.lt_iff]; simp
      simp only [hqe, hre, if_false, hlex]
      rw [div_lt_div_iff₀ hqg hrg]; unfold cross; simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
  have hcollinear_false : ∀ q r : E2, q ∈ S.erase p0 → r ∈ S.erase p0 → q ≠ r →
      cross (q - p0) (r - p0) ≠ 0 := by
    intro q r hq hr hne' hcr
    have hq0 := hp0_le q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    have hr0 := hp0_le r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
    by_cases hqe : q 0 = p0 0
    · have hqg : 0 < q 1 - p0 1 := by rcases hq0 with h | ⟨_, h⟩ <;> [linarith; linarith]
      have hre : r 0 = p0 0 := by
        unfold cross at hcr; simp only [PiLp.sub_apply, hqe, sub_self, zero_mul, zero_sub] at hcr; nlinarith
      have hrg : 0 < r 1 - p0 1 := by rcases hr0 with h | ⟨_, h⟩ <;> [linarith; linarith]
      rcases lt_or_gt_of_ne (fun e => hne' (extE (hqe.trans hre.symm) e)) with hlt | hgt
      · refine hS.2 q (Finset.mem_of_mem_erase hq) ?_
        set t := (q 1 - p0 1) / (r 1 - p0 1)
        have hqeq : q = (1 - t) • p0 + t • r := by
          apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqe, hre, t]
          · ring
          · field_simp [hrg.ne']; ring
        exact mem_convexHull_pair_of_comb (div_nonneg hqg.le hrg.le)
          ((div_le_one hrg).mpr (by linarith)) hqeq
          ⟨hp0_mem, (Finset.ne_of_mem_erase hq).symm⟩ ⟨Finset.mem_of_mem_erase hr, hne'.symm⟩
      · refine hS.2 r (Finset.mem_of_mem_erase hr) ?_
        set t := (r 1 - p0 1) / (q 1 - p0 1)
        have hreq : r = (1 - t) • p0 + t • q := by
          apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqe, hre, t]
          · ring
          · field_simp [hqg.ne']; ring
        exact mem_convexHull_pair_of_comb (div_nonneg hrg.le hqg.le)
          ((div_le_one hqg).mpr (by linarith)) hreq
          ⟨hp0_mem, (Finset.ne_of_mem_erase hr).symm⟩ ⟨Finset.mem_of_mem_erase hq, hne'⟩
    · have hqg : 0 < q 0 - p0 0 := by rcases hq0 with h | ⟨h, _⟩ <;> [linarith; exact absurd h.symm hqe]
      have hre : r 0 ≠ p0 0 := fun hre => by
        have hrg : 0 < r 1 - p0 1 := by rcases hr0 with h | ⟨_, h⟩ <;> [linarith; linarith]
        unfold cross at hcr; simp only [PiLp.sub_apply, hre, sub_self, mul_zero, sub_zero] at hcr; nlinarith
      have hrg : 0 < r 0 - p0 0 := by rcases hr0 with h | ⟨h, _⟩ <;> [linarith; exact absurd h.symm hre]
      rcases lt_or_gt_of_ne (fun e => by
        unfold cross at hcr; simp only [PiLp.sub_apply] at hcr
        exact hne' (extE e (by
          have hzero : (q 0 - p0 0) * (r 1 - q 1) = 0 := by rw [e] at hcr ⊢; linear_combination hcr
          linarith [(mul_eq_zero.mp hzero).resolve_left hqg.ne']))) with hlt | hgt
      · refine hS.2 q (Finset.mem_of_mem_erase hq) ?_
        set t := (q 0 - p0 0) / (r 0 - p0 0)
        have hqeq : q = (1 - t) • p0 + t • r := by
          apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          · field_simp [hrg.ne']; ring
          · unfold cross at hcr; simp only [PiLp.sub_apply] at hcr; field_simp [hrg.ne']; linarith
        exact mem_convexHull_pair_of_comb (div_nonneg hqg.le hrg.le)
          ((div_le_one hrg).mpr (by linarith)) hqeq
          ⟨hp0_mem, (Finset.ne_of_mem_erase hq).symm⟩ ⟨Finset.mem_of_mem_erase hr, hne'.symm⟩
      · refine hS.2 r (Finset.mem_of_mem_erase hr) ?_
        set t := (r 0 - p0 0) / (q 0 - p0 0)
        have hreq : r = (1 - t) • p0 + t • q := by
          apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          · field_simp [hqg.ne']; ring
          · unfold cross at hcr; simp only [PiLp.sub_apply] at hcr; field_simp [hqg.ne']; linarith
        exact mem_convexHull_pair_of_comb (div_nonneg hrg.le hqg.le)
          ((div_le_one hqg).mpr (by linarith)) hreq
          ⟨hp0_mem, (Finset.ne_of_mem_erase hr).symm⟩ ⟨Finset.mem_of_mem_erase hq, hne'⟩
  have hsl_inj : Set.InjOn sl (S.erase p0 : Set E2) := by
    intro q hq r hr heq; by_contra hne'
    rcases lt_or_gt_of_ne (hcollinear_false q r hq hr hne') with hneg | hpos
    · exact lt_irrefl _ (heq ▸ (hsl_cross r q hr hq).mpr (by rw [cross_anti]; linarith))
    · exact lt_irrefl _ (heq ▸ (hsl_cross q r hq hr).mpr hpos)
  let Tsl : Finset (ℝ ×ₗ ℝ) := (S.erase p0).image sl
  have hTsl_card : Tsl.card = k - 1 := by
    rw [Finset.card_image_of_injOn hsl_inj, Finset.card_erase_of_mem hp0_mem, hS.1]
  let emb : Fin (k - 1) ↪o ℝ ×ₗ ℝ := Tsl.orderEmbOfFin hTsl_card
  have hpick : ∀ i : Fin (k - 1), ∃ q ∈ S.erase p0, sl q = emb i := fun i =>
    Finset.mem_image.mp (Tsl.orderEmbOfFin_mem hTsl_card i)
  classical
  let p : Fin k → E2 := fun i =>
    if h : i.val = 0 then p0 else (hpick ⟨i.val - 1, by omega⟩).choose
  have hp_mem : ∀ i : Fin k, p i ∈ S := fun i => by
    dsimp [p]; split_ifs with h
    · exact hp0_mem
    · exact Finset.mem_of_mem_erase (hpick ⟨i.val - 1, by omega⟩).choose_spec.1
  have hp_sl : ∀ i : Fin k, (hi : 0 < i.val) → sl (p i) = emb ⟨i.val - 1, by omega⟩ := fun i hi => by
    dsimp [p]; rw [dif_neg (by omega)]; exact (hpick ⟨i.val - 1, by omega⟩).choose_spec.2
  have hp0_cross : ∀ i j : Fin k, i < j → 0 < i.val → 0 < triDet (p ⟨0, by omega⟩) (p i) (p j) := by
    intro i j hij hi
    have hj : 0 < j.val := by simp only [Fin.lt_def] at hij; omega
    have hsl : sl (p i) < sl (p j) := by
      rw [hp_sl i hi, hp_sl j hj]; exact emb.strictMono (by simp only [Fin.lt_def] at hij ⊢; omega)
    rw [show p ⟨0, by omega⟩ = p0 by simp [p]]
    exact (hsl_cross (p i) (p j)
      (by dsimp [p]; rw [dif_neg (by omega)]; exact (hpick ⟨i.val - 1, by omega⟩).choose_spec.1)
      (by dsimp [p]; rw [dif_neg (by omega)]; exact (hpick ⟨j.val - 1, by omega⟩).choose_spec.1)).mp hsl
  have hp_inj : Function.Injective p := by
    intro i j hij; by_contra hne'
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne'))
    by_cases hi : i.val = 0
    · have hj : 0 < j.val := by simp only [Fin.lt_def] at hlt; omega
      exact Finset.ne_of_mem_erase
        (by dsimp [p]; rw [dif_neg (by omega)]; exact (hpick ⟨j.val - 1, by omega⟩).choose_spec.1)
        (hij.symm.trans (by dsimp [p]; rw [dif_pos hi]))
    · have hj : 0 < j.val := by simp only [Fin.lt_def] at hlt; omega
      have := emb.injective ((hp_sl i (by omega)).symm.trans (hij ▸ hp_sl j hj))
      have := congrArg Fin.val this; dsimp at this; omega
  have hp_img : Finset.univ.image p = S :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hp_mem i)
      (by rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin, hS.1])
  refine ⟨p, hp_img, ?_⟩
  intro a b c hab hbc
  by_cases ha : a.val = 0
  · rw [show a = ⟨0, by omega⟩ from Fin.ext ha]
    exact hp0_cross b c hbc (by simp only [Fin.lt_def] at hab; omega)
  · have h1 := hp0_cross a b hab (by omega)
    have h2 := hp0_cross b c hbc (by simp only [Fin.lt_def] at hab; omega)
    have h3 := hp0_cross a c (lt_trans hab hbc) (by omega)
    set α := triDet (p ⟨0, by omega⟩) (p b) (p c) / triDet (p ⟨0, by omega⟩) (p a) (p c)
    set β := triDet (p ⟨0, by omega⟩) (p a) (p b) / triDet (p ⟨0, by omega⟩) (p a) (p c)
    have hγ_eq : 1 - α - β = -(triDet (p a) (p b) (p c) / triDet (p ⟨0, by omega⟩) (p a) (p c)) := by
      dsimp [α, β]; field_simp [h3.ne']; unfold triDet cross; simp only [PiLp.sub_apply]; ring
    by_contra hle; push Not at hle
    have hγ : 0 ≤ 1 - α - β := by rw [hγ_eq, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hle h3.le
    refine hS.2 (p b) (hp_mem b) (convexHull_mono ?_
      (mem_convexHull_three_of_weights hγ (div_nonneg h2.le h3.le) (div_nonneg h1.le h3.le) (by ring)
        (cramer_decomp h3.ne')))
    rintro y (rfl | rfl | rfl)
    · exact ⟨hp_mem _, fun e => by have := congrArg Fin.val (hp_inj e); dsimp at this; omega⟩
    · exact ⟨hp_mem _, fun e => hab.ne (hp_inj e)⟩
    · exact ⟨hp_mem _, fun e => hbc.ne' (hp_inj e)⟩


/-! ### Module S2 -/

/-! ## Section 2: Theorem 3.1 (r(4, 5) ≤ 3 / √5) -/

lemma pentagon_upper_identity {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he : 0 ≤ 1 + a + a * b - c - d) (hf : 0 ≤ 1 + b + a * b - c - d) :
    (c + d - 1) * (a - a * d + c) / (1 + a) + (c + d - 1) * (b - b * c + d) / (1 + b) ≤
      (3 / Real.sqrt 5 - 1) * (a + b + c + d + a * b) := by
  set s5 := Real.sqrt 5
  set φ := (s5 - 1) / 2
  set e := 1 + a + a * b - c - d
  set f := 1 + b + a * b - c - d
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have h1c : 0 ≤ 1 - c := by linarith only [hc1]
  have h1d : 0 ≤ 1 - d := by linarith only [hd1]
  have h_decomp :
      2 * ((3 * s5 - 5) * (a + b + c + d + a * b) * (1 + a) * (1 + b) -
        5 * (c + d - 1) * ((a - a * d + c) * (1 + b) + (b - b * c + d) * (1 + a))) =
      (60 - 26 * s5) * (c * f + d * e) + (21 - 7 * s5) * (a * f + b * e) +
      (16 * s5 - 30) * c * d * (e + f) + (80 - 32 * s5) * a * b * (1 - c) * (1 - d) +
      (3 * s5 - 5) * (b ^ 2 * (a - φ) ^ 2 + a ^ 2 * (b - φ) ^ 2) +
      (5 - s5) * (b ^ 2 * (1 - c) ^ 2 + a ^ 2 * (1 - d) ^ 2) +
      (10 - 2 * s5) * (b ^ 2 * c * (1 - c) + a ^ 2 * d * (1 - d)) +
      10 * a * b * ((1 - c) ^ 2 + (1 - d) ^ 2) +
      (48 - 20 * s5) * (1 - c) * (1 - d) * (a * (1 - c) + b * (1 - d)) +
      (10 * s5 - 20) * (d * (1 - c) ^ 2 + c * (1 - d) ^ 2) +
      (5 - s5) * (d ^ 2 * (a - φ) ^ 2 + c ^ 2 * (b - φ) ^ 2) +
      (11 * s5 - 21) * (b * (a - φ) ^ 2 + a * (b - φ) ^ 2) +
      (6 * s5 - 10) * (b * (1 - c) ^ 2 + a * (1 - d) ^ 2) +
      (97 - 41 * s5) * (1 - c) * (1 - d) * (a * c + b * d) +
      (17 * s5 - 31) * (b * c * (1 - d) + a * d * (1 - c)) +
      (49 - 21 * s5) * (b * d ^ 2 * (1 - c) + a * c ^ 2 * (1 - d)) +
      (22 * s5 - 40) * (1 - c) * (1 - d) * (c + d) := by
    dsimp [e, f, φ]
    linear_combination ((-7 / 4) * d ^ 2 + (1 / 4) * d ^ 2 * s5 + (-7 / 4) * c ^ 2 + (1 / 4) * c ^ 2 * s5 + (43 / 4) * b + (-11 / 4) * b * s5 + (-1) * b * c ^ 2 + (11 / 4) * b ^ 2 + (-3 / 4) * b ^ 2 * s5 + (43 / 4) * a + (-11 / 4) * a * s5 + (-1) * a * d ^ 2 + (22) * a * b + (3) * a * b ^ 2 + (11 / 4) * a ^ 2 + (-3 / 4) * a ^ 2 * s5 + (3) * a ^ 2 * b) * hs5_sq
  have hg_nn : 0 ≤ (3 * s5 - 5) * (a + b + c + d + a * b) * (1 + a) * (1 + b) -
      5 * (c + d - 1) * ((a - a * d + c) * (1 + b) + (b - b * c + d) * (1 + a)) := by
    have h1 : 0 ≤ 60 - 26 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h2 : 0 ≤ 21 - 7 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h3 : 0 ≤ 16 * s5 - 30 := by nlinarith only [hs5_sq, hs5_pos]
    have h4 : 0 ≤ 80 - 32 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h5 : 0 ≤ 3 * s5 - 5 := by nlinarith only [hs5_sq, hs5_pos]
    have h6 : 0 ≤ 5 - s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h7 : 0 ≤ 10 - 2 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h8 : 0 ≤ 48 - 20 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h9 : 0 ≤ 10 * s5 - 20 := by nlinarith only [hs5_sq, hs5_pos]
    have h10 : 0 ≤ 11 * s5 - 21 := by nlinarith only [hs5_sq, hs5_pos]
    have h11 : 0 ≤ 6 * s5 - 10 := by nlinarith only [hs5_sq, hs5_pos]
    have h12 : 0 ≤ 97 - 41 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h13 : 0 ≤ 17 * s5 - 31 := by nlinarith only [hs5_sq, hs5_pos]
    have h14 : 0 ≤ 49 - 21 * s5 := by nlinarith only [hs5_sq, hs5_pos]
    have h15 : 0 ≤ 22 * s5 - 40 := by nlinarith only [hs5_sq, hs5_pos]
    have hsum_nn : 0 ≤ 2 * ((3 * s5 - 5) * (a + b + c + d + a * b) * (1 + a) * (1 + b) -
        5 * (c + d - 1) * ((a - a * d + c) * (1 + b) + (b - b * c + d) * (1 + a))) := by
      rw [h_decomp]
      have ha0 : 0 ≤ a := ha.le; have hb0 : 0 ≤ b := hb.le; have hc0 : 0 ≤ c := hc.le; have hd0 : 0 ≤ d := hd.le
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      · exact mul_nonneg h1 (add_nonneg (mul_nonneg hc0 hf) (mul_nonneg hd0 he))
      · exact mul_nonneg h2 (add_nonneg (mul_nonneg ha0 hf) (mul_nonneg hb0 he))
      · exact mul_nonneg (mul_nonneg (mul_nonneg h3 hc0) hd0) (add_nonneg he hf)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4 ha0) hb0) h1c) h1d
      · exact mul_nonneg h5 (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · exact mul_nonneg h6 (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · exact mul_nonneg h7 (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hc0) h1c) (mul_nonneg (mul_nonneg (sq_nonneg _) hd0) h1d))
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · exact mul_nonneg (mul_nonneg (mul_nonneg h8 h1c) h1d) (add_nonneg (mul_nonneg ha0 h1c) (mul_nonneg hb0 h1d))
      · exact mul_nonneg h9 (add_nonneg (mul_nonneg hd0 (sq_nonneg _)) (mul_nonneg hc0 (sq_nonneg _)))
      · exact mul_nonneg h6 (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · exact mul_nonneg h10 (add_nonneg (mul_nonneg hb0 (sq_nonneg _)) (mul_nonneg ha0 (sq_nonneg _)))
      · exact mul_nonneg h11 (add_nonneg (mul_nonneg hb0 (sq_nonneg _)) (mul_nonneg ha0 (sq_nonneg _)))
      · exact mul_nonneg (mul_nonneg (mul_nonneg h12 h1c) h1d) (add_nonneg (mul_nonneg ha0 hc0) (mul_nonneg hb0 hd0))
      · exact mul_nonneg h13 (add_nonneg (mul_nonneg (mul_nonneg hb0 hc0) h1d) (mul_nonneg (mul_nonneg ha0 hd0) h1c))
      · exact mul_nonneg h14 (add_nonneg (mul_nonneg (mul_nonneg hb0 (sq_nonneg _)) h1c) (mul_nonneg (mul_nonneg ha0 (sq_nonneg _)) h1d))
      · exact mul_nonneg (mul_nonneg (mul_nonneg h15 h1c) h1d) (add_nonneg hc0 hd0)
    linarith only [hsum_nn]
  have h1a : 0 < 1 + a := by linarith only [ha]
  have h1b : 0 < 1 + b := by linarith only [hb]
  rw [show 3 / s5 - 1 = (3 * s5 - 5) / 5 by field_simp [hs5_pos.ne']; nlinarith only [hs5_sq]]
  rw [show (c + d - 1) * (a - a * d + c) / (1 + a) + (c + d - 1) * (b - b * c + d) / (1 + b) =
      ((c + d - 1) * ((a - a * d + c) * (1 + b) + (b - b * c + d) * (1 + a))) / ((1 + a) * (1 + b))
      by field_simp [h1a.ne', h1b.ne']]
  rw [div_le_iff₀ (mul_pos h1a h1b)]
  rw [show ((3 * s5 - 5) / 5 * (a + b + c + d + a * b)) * ((1 + a) * (1 + b)) =
      (3 * s5 - 5) * (a + b + c + d + a * b) * (1 + a) * (1 + b) / 5 by ring,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
  linarith only [hg_nn]

set_option maxHeartbeats 400000 in
theorem pentagon_upper (S : Finset E2) (hS : IsVertexSet 5 S) :
    ∃ T : Finset E2, IsVertexSet 4 T ∧
      convexHull ℝ (S : Set E2) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (3 / Real.sqrt 5) * volume (convexHull ℝ (S : Set E2)) := by
  rcases ccw_order_of_isVertexSet (by norm_num) hS with ⟨p0, hp0_img, hp0_ccw⟩
  let ear : Fin 5 → ℝ := fun r =>
    triDet (p0 ⟨(r.val + 3) % 5, Nat.mod_lt _ (by norm_num)⟩)
      (p0 ⟨(r.val + 4) % 5, Nat.mod_lt _ (by norm_num)⟩) (p0 r)
  rcases Finset.exists_min_image Finset.univ ear Finset.univ_nonempty with ⟨r0, _, hr0_min⟩
  let p : Fin 5 → E2 := fun i => p0 ⟨(r0.val + i.val) % 5, Nat.mod_lt _ (by norm_num)⟩
  have hp_img : Finset.univ.image p = S := by
    rw [← hp0_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨⟨(j.val + 5 - r0.val) % 5, Nat.mod_lt _ (by norm_num)⟩,
      by rwa [show (⟨(r0.val + (j.val + 5 - r0.val) % 5) % 5, _⟩ : Fin 5) = j from Fin.ext (by dsimp; omega)]⟩⟩
  have hp_ccw : IsCCWAll p := by
    refine isCCWAll_of_edges (by norm_num) ?_
    intro i j h1 h2; dsimp [p]
    have hmod : (r0.val + (i.val + 1) % 5) % 5 = ((r0.val + i.val) % 5 + 1) % 5 := by rw [Nat.add_mod r0.val ((i.val + 1) % 5) 5, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((r0.val + i.val) % 5) 1 5, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [show (⟨(r0.val + (i.val + 1) % 5) % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) =
        ⟨((r0.val + i.val) % 5 + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ from Fin.ext hmod]
    exact isCCWAll_edge_pos (by norm_num) hp0_ccw _ _
      (fun e => h1 (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
      (fun e => h2 (by dsimp at e; rw [← hmod] at e; omega))
  set A := p 0; set B := p 1; set C := p 2; set D := p 3; set E := p 4
  have hear_min : ∀ i : Fin 5, triDet D E A ≤
      triDet (p ⟨(i.val + 3) % 5, Nat.mod_lt _ (by norm_num)⟩)
        (p ⟨(i.val + 4) % 5, Nat.mod_lt _ (by norm_num)⟩) (p i) := by
    intro i
    have hm := hr0_min ⟨(r0.val + i.val) % 5, Nat.mod_lt _ (by norm_num)⟩ (Finset.mem_univ _)
    dsimp [ear, D, E, A, p] at hm ⊢
    convert hm using 2 <;> (try rfl) <;> (congr 1; apply Fin.ext; dsimp; omega)
  have hABC : 0 < triDet A B C := hp_ccw 0 1 2 (by decide) (by decide)
  have hBCD : 0 < triDet B C D := hp_ccw 1 2 3 (by decide) (by decide)
  have hACD : 0 < triDet A C D := hp_ccw 0 2 3 (by decide) (by decide)
  have hABD : 0 < triDet A B D := hp_ccw 0 1 3 (by decide) (by decide)
  have hCDE : 0 < triDet C D E := hp_ccw 2 3 4 (by decide) (by decide)
  have hDEA : 0 < triDet D E A := by rw [triDet_cyclic, triDet_cyclic]; exact hp_ccw 0 3 4 (by decide) (by decide)
  have hEAB : 0 < triDet E A B := by rw [triDet_cyclic]; exact hp_ccw 0 1 4 (by decide) (by decide)
  set a := triDet A B C / triDet A C D
  set b := triDet B C D / triDet A B D
  have ha : 0 < a := div_pos hABC hACD
  have hb : 0 < b := div_pos hBCD hABD
  have h1a : 0 < 1 + a := by linarith only [ha]
  have h1b : 0 < 1 + b := by linarith only [hb]
  set O : E2 := (a / (1 + a)) • D + (1 / (1 + a)) • B
  have hO_eq : O = (b / (1 + b)) • A + (1 / (1 + b)) • C := by
    have h4 : triDet A B C + triDet A C D = triDet A B D + triDet B C D := by
      unfold triDet cross; simp only [PiLp.sub_apply]; ring
    have hAB_pos : 0 < triDet A B C + triDet A C D := by linarith
    have hlin : (triDet A B C) • D + (triDet A C D) • B =
        (triDet B C D) • A + (triDet A B D) • C := by
      apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        unfold triDet cross <;> simp only [PiLp.sub_apply] <;> ring
    apply extE <;> simp only [O, a, b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hACD.ne', hABD.ne', (show triDet A C D + triDet A B C ≠ 0 by linarith only [hAB_pos]),
        (show triDet A B D + triDet B C D ≠ 0 by linarith only [h4, hAB_pos])]
    · have h0 := congrArg (fun x : E2 => x 0) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      rw [show triDet A B D + triDet B C D = triDet A C D + triDet A B C by linarith only [h4]]
      linear_combination (triDet A C D + triDet A B C) * h0
    · have h1 := congrArg (fun x : E2 => x 1) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      rw [show triDet A B D + triDet B C D = triDet A C D + triDet A B C by linarith only [h4]]
      linear_combination (triDet A C D + triDet A B C) * h1
  let u : E2 := D - O
  let v : E2 := A - O
  have hB_eq : B = O - a • u := by
    dsimp [u, O]; apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [h1a.ne'] <;> ring
  have hC_eq : C = O - b • v := by
    dsimp [v]; rw [hO_eq]; apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [h1b.ne'] <;> ring
  have hD_eq : D = O + u := by dsimp [u]; abel
  have hA_eq : A = O + v := by dsimp [v]; abel
  have hΔ : 0 < cross u v := by
    have hde : triDet A B D = (1 + a) * cross u v := by
      rw [hA_eq, hB_eq, hD_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    nlinarith only [hABD, hde, h1a]
  set c := cross (E - O) v / cross u v
  set d := cross u (E - O) / cross u v
  have hE_eq : E = O + c • u + d • v := by
    have hc := cramer2 (w := E - O) hΔ.ne'
    have : E = O + (E - O) := by abel
    rw [this, hc]; abel
  have hODE : triDet O D E = d * cross u v := by
    rw [hD_eq, hE_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hOEA : triDet O E A = c * cross u v := by
    rw [hE_eq, hA_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hd : 0 < d := by
    have h1 : 0 < triDet A D E := by rw [triDet_cyclic]; exact hDEA
    have : triDet O D E = (b / (1 + b)) * triDet A D E + (1 / (1 + b)) * triDet C D E := by
      rw [triDet_cyclic O D E, triDet_cyclic A D E, triDet_cyclic C D E, hO_eq]
      exact triDet_add_lin D E A C _ _ (by field_simp [h1b.ne']; ring)
    nlinarith only [hODE, hΔ, h1, hCDE, this, div_pos hb h1b, div_pos zero_lt_one h1b]
  have hc : 0 < c := by
    have h2 : 0 < triDet B E A := by rw [triDet_cyclic]; exact hEAB
    have : triDet O E A = (a / (1 + a)) * triDet D E A + (1 / (1 + a)) * triDet B E A := by
      rw [triDet_cyclic O E A, triDet_cyclic D E A, triDet_cyclic B E A,
        show O = (a / (1 + a)) • D + (1 / (1 + a)) • B from rfl]
      exact triDet_add_lin E A D B _ _ (by field_simp [h1a.ne']; ring)
    nlinarith only [hOEA, hΔ, hDEA, h2, this, div_pos ha h1a, div_pos zero_lt_one h1a]
  have hf_pent : ∑ i : Fin 5, cross (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩) =
      (a + b + c + d + a * b) * cross u v := by
    rw [← shoelace_eq_fan (by norm_num) p]
    rw [show (∑ i : Fin (5 - 2), triDet (p ⟨0, by norm_num⟩) (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩)) =
      triDet A B C + triDet A C D + triDet A D E by rw [Fin.sum_univ_three]; rfl]
    rw [hA_eq, hB_eq, hC_eq, hD_eq, hE_eq]
    unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hf_ABC : triDet A B C = (a + a * b) * cross u v := by
    rw [hA_eq, hB_eq, hC_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hf_BCD : triDet B C D = (b + a * b) * cross u v := by
    rw [hB_eq, hC_eq, hD_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hf_CDE : triDet C D E = (b + d - b * c) * cross u v := by
    rw [hC_eq, hD_eq, hE_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hf_DEA : triDet D E A = (c + d - 1) * cross u v := by
    rw [hD_eq, hE_eq, hA_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hf_EAB : triDet E A B = (a + c - a * d) * cross u v := by
    rw [hE_eq, hA_eq, hB_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcd1 : 0 < c + d - 1 := by nlinarith only [hDEA, hf_DEA, hΔ]
  have he_nn : 0 ≤ 1 + a + a * b - c - d := by
    have h : triDet D E A ≤ triDet A B C := hear_min 2
    rw [hf_DEA, hf_ABC] at h; nlinarith only [h, hΔ]
  have hf_nn : 0 ≤ 1 + b + a * b - c - d := by
    have h : triDet D E A ≤ triDet B C D := hear_min 3
    rw [hf_DEA, hf_BCD] at h; nlinarith only [h, hΔ]
  have hc1 : c ≤ 1 := by
    have h : triDet D E A ≤ triDet C D E := hear_min 4
    rw [hf_DEA, hf_CDE] at h
    have hm : (c - 1) * (1 + b) ≤ 0 := by nlinarith only [h, hΔ]
    nlinarith only [hm, h1b]
  have hd1 : d ≤ 1 := by
    have h : triDet D E A ≤ triDet E A B := hear_min 1
    rw [hf_DEA, hf_EAB] at h
    have hm : (d - 1) * (1 + a) ≤ 0 := by nlinarith only [h, hΔ]
    nlinarith only [hm, h1a]
  set lam := (c + d - 1) / (1 + b)
  set mu := (c + d - 1) / (1 + a)
  have hlam : 0 < lam := div_pos hcd1 h1b
  have hmu : 0 < mu := div_pos hcd1 h1a
  set F : E2 := D + lam • (D - C)
  set G : E2 := A + mu • (A - B)
  let q : Fin 4 → E2 := ![B, C, F, G]
  have hq_F : F = O + ((b + c + d) / (1 + b)) • u + (b * (c + d - 1) / (1 + b)) • v := by
    dsimp [F, lam]; rw [hD_eq, hC_eq]
    apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [h1b.ne'] <;> ring
  have hq_G : G = O + (a * (c + d - 1) / (1 + a)) • u + ((a + c + d) / (1 + a)) • v := by
    dsimp [G, mu]; rw [hA_eq, hB_eq]
    apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [h1a.ne'] <;> ring
  have hpos_CDE : 0 < b + d - b * c := by nlinarith only [hCDE, hf_CDE, hΔ]
  have hpos_EAB : 0 < a + c - a * d := by nlinarith only [hEAB, hf_EAB, hΔ]
  have hq_ccw : IsCCWAll q := by
    have hBCF : 0 < triDet B C F := by
      rw [hB_eq, hC_eq, hq_F, show triDet (O - a • u) (O - b • v)
          (O + ((b + c + d) / (1 + b)) • u + (b * (c + d - 1) / (1 + b)) • v) =
          (b + a * b) * (1 + (c + d - 1) / (1 + b)) * cross u v by
        unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1b.ne']; ring]
      exact mul_pos (mul_pos (by nlinarith only [hb, ha]) (by positivity)) hΔ
    have hBCG : 0 < triDet B C G := by
      rw [hB_eq, hC_eq, hq_G, show triDet (O - a • u) (O - b • v)
          (O + (a * (c + d - 1) / (1 + a)) • u + ((a + c + d) / (1 + a)) • v) =
          a * (1 + b) * (a + c + d) / (1 + a) * cross u v by
        unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a.ne']; ring]
      exact mul_pos (div_pos (mul_pos (mul_pos ha h1b) (by linarith only [ha, hc, hd])) h1a) hΔ
    have hCFG : 0 < triDet C F G := by
      rw [hC_eq, hq_F, hq_G, show triDet (O - b • v)
          (O + ((b + c + d) / (1 + b)) • u + (b * (c + d - 1) / (1 + b)) • v)
          (O + (a * (c + d - 1) / (1 + a)) • u + ((a + c + d) / (1 + a)) • v) =
          (b + c + d) * ((b + d - b * c) / (1 + b) + (a + c - a * d) / (1 + a)) * cross u v by
        unfold triDet cross
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a.ne', h1b.ne']; ring]
      exact mul_pos (mul_pos (by linarith only [hb, hc, hd]) (add_pos (div_pos hpos_CDE h1b) (div_pos hpos_EAB h1a))) hΔ
    have hFGB : 0 < triDet F G B := by
      rw [hq_F, hq_G, hB_eq, show triDet
          (O + ((b + c + d) / (1 + b)) • u + (b * (c + d - 1) / (1 + b)) • v)
          (O + (a * (c + d - 1) / (1 + a)) • u + ((a + c + d) / (1 + a)) • v) (O - a • u) =
          (a + c + d) * ((b + d - b * c) / (1 + b) + (a + c - a * d) / (1 + a)) * cross u v by
        unfold triDet cross
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a.ne', h1b.ne']; ring]
      exact mul_pos (mul_pos (by linarith only [ha, hc, hd]) (add_pos (div_pos hpos_CDE h1b) (div_pos hpos_EAB h1a))) hΔ
    intro i j l hij hjl
    have h1 : i.val < j.val := hij
    have h2 : j.val < l.val := hjl
    have hl : l.val < 4 := l.isLt
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with h0 | h1v
    · have hei : i = 0 := Fin.ext h0; rw [hei]
      have hj : j.val = 1 ∨ j.val = 2 := by omega
      rcases hj with hj1 | hj2
      · have hej : j = 1 := Fin.ext hj1; rw [hej]
        have hlv : l.val = 2 ∨ l.val = 3 := by omega
        rcases hlv with hl2 | hl3
        · rw [show l = 2 from Fin.ext hl2]; exact hBCF
        · rw [show l = 3 from Fin.ext hl3]; exact hBCG
      · rw [show j = 2 from Fin.ext hj2, show l = 3 from Fin.ext (by omega)]
        change 0 < triDet B F G; rw [triDet_cyclic]; exact hFGB
    · rw [show i = 1 from Fin.ext h1v, show j = 2 from Fin.ext (by omega), show l = 3 from Fin.ext (by omega)]
      exact hCFG
  let T : Finset E2 := Finset.univ.image q
  refine ⟨T, isCCWAll_isVertexSet (by norm_num) hq_ccw, ?_, ?_⟩
  · rw [← hp_img]; refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hmem_T : ∀ j : Fin 4, q j ∈ convexHull ℝ (T : Set E2) := fun j =>
      subset_convexHull ℝ _ (Finset.mem_image_of_mem q (Finset.mem_univ j))
    fin_cases i
    · exact convexHull_mono (by rintro y (rfl | rfl) <;> [exact Finset.mem_image_of_mem q (Finset.mem_univ 0); exact Finset.mem_image_of_mem q (Finset.mem_univ 3)])
        (mem_convexHull_ext hmu.le rfl)
    · exact hmem_T 0
    · exact hmem_T 1
    · exact convexHull_mono (by rintro y (rfl | rfl) <;> [exact Finset.mem_image_of_mem q (Finset.mem_univ 1); exact Finset.mem_image_of_mem q (Finset.mem_univ 2)])
        (mem_convexHull_ext hlam.le rfl)
    · set t1 := (b + d - b * c) / (1 + b)
      set t2 := (a + c - a * d) / (1 + a)
      have ht1 : 0 < t1 := div_pos hpos_CDE h1b
      have ht2 : 0 < t2 := div_pos hpos_EAB h1a
      have hts : 0 < t1 + t2 := add_pos ht1 ht2
      have hE_seg : E = (t2 / (t1 + t2)) • F + (t1 / (t1 + t2)) • G := by
        rw [hE_eq, hq_F, hq_G]
        apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · change O 0 + c * u 0 + d * v 0 = t2 / (t1 + t2) * (O 0 + (b + c + d) / (1 + b) * u 0 + b * (c + d - 1) / (1 + b) * v 0) +
            t1 / (t1 + t2) * (O 0 + a * (c + d - 1) / (1 + a) * u 0 + (a + c + d) / (1 + a) * v 0)
          have hO : t2 / (t1 + t2) + t1 / (t1 + t2) = 1 := by field_simp [hts.ne']; ring
          have hU : t2 / (t1 + t2) * ((b + c + d) / (1 + b)) + t1 / (t1 + t2) * (a * (c + d - 1) / (1 + a)) = c := by
            have hn : t2 * ((b + c + d) / (1 + b)) + t1 * (a * (c + d - 1) / (1 + a)) = (t1 + t2) * c := by
              dsimp [t1, t2]; field_simp [h1a.ne', h1b.ne']; ring
            calc t2 / (t1 + t2) * ((b + c + d) / (1 + b)) + t1 / (t1 + t2) * (a * (c + d - 1) / (1 + a))
                = (t2 * ((b + c + d) / (1 + b)) + t1 * (a * (c + d - 1) / (1 + a))) / (t1 + t2) := by ring
              _ = (t1 + t2) * c / (t1 + t2) := by rw [hn]
              _ = c := mul_div_cancel_left₀ c hts.ne'
          have hV : t2 / (t1 + t2) * (b * (c + d - 1) / (1 + b)) + t1 / (t1 + t2) * ((a + c + d) / (1 + a)) = d := by
            have hn : t2 * (b * (c + d - 1) / (1 + b)) + t1 * ((a + c + d) / (1 + a)) = (t1 + t2) * d := by
              dsimp [t1, t2]; field_simp [h1a.ne', h1b.ne']; ring
            calc t2 / (t1 + t2) * (b * (c + d - 1) / (1 + b)) + t1 / (t1 + t2) * ((a + c + d) / (1 + a))
                = (t2 * (b * (c + d - 1) / (1 + b)) + t1 * ((a + c + d) / (1 + a))) / (t1 + t2) := by ring
              _ = (t1 + t2) * d / (t1 + t2) := by rw [hn]
              _ = d := mul_div_cancel_left₀ d hts.ne'
          linear_combination -O 0 * hO - u 0 * hU - v 0 * hV
        · change O 1 + c * u 1 + d * v 1 = t2 / (t1 + t2) * (O 1 + (b + c + d) / (1 + b) * u 1 + b * (c + d - 1) / (1 + b) * v 1) +
            t1 / (t1 + t2) * (O 1 + a * (c + d - 1) / (1 + a) * u 1 + (a + c + d) / (1 + a) * v 1)
          have hO : t2 / (t1 + t2) + t1 / (t1 + t2) = 1 := by field_simp [hts.ne']; ring
          have hU : t2 / (t1 + t2) * ((b + c + d) / (1 + b)) + t1 / (t1 + t2) * (a * (c + d - 1) / (1 + a)) = c := by
            have hn : t2 * ((b + c + d) / (1 + b)) + t1 * (a * (c + d - 1) / (1 + a)) = (t1 + t2) * c := by
              dsimp [t1, t2]; field_simp [h1a.ne', h1b.ne']; ring
            calc t2 / (t1 + t2) * ((b + c + d) / (1 + b)) + t1 / (t1 + t2) * (a * (c + d - 1) / (1 + a))
                = (t2 * ((b + c + d) / (1 + b)) + t1 * (a * (c + d - 1) / (1 + a))) / (t1 + t2) := by ring
              _ = (t1 + t2) * c / (t1 + t2) := by rw [hn]
              _ = c := mul_div_cancel_left₀ c hts.ne'
          have hV : t2 / (t1 + t2) * (b * (c + d - 1) / (1 + b)) + t1 / (t1 + t2) * ((a + c + d) / (1 + a)) = d := by
            have hn : t2 * (b * (c + d - 1) / (1 + b)) + t1 * ((a + c + d) / (1 + a)) = (t1 + t2) * d := by
              dsimp [t1, t2]; field_simp [h1a.ne', h1b.ne']; ring
            calc t2 / (t1 + t2) * (b * (c + d - 1) / (1 + b)) + t1 / (t1 + t2) * ((a + c + d) / (1 + a))
                = (t2 * (b * (c + d - 1) / (1 + b)) + t1 * ((a + c + d) / (1 + a))) / (t1 + t2) := by ring
              _ = (t1 + t2) * d / (t1 + t2) := by rw [hn]
              _ = d := mul_div_cancel_left₀ d hts.ne'
          linear_combination -O 1 * hO - u 1 * hU - v 1 * hV
      change E ∈ convexHull ℝ (T : Set E2)
      rw [hE_seg]
      exact convex_convexHull ℝ _ (hmem_T 2) (hmem_T 3)
        (div_nonneg ht2.le hts.le) (div_nonneg ht1.le hts.le) (by field_simp [hts.ne']; ring)
  · have hrange_S : (S : Set E2) = Set.range p := by rw [← hp_img]; simp [Finset.coe_image]
    have hrange_T : (T : Set E2) = Set.range q := by simp [T, Finset.coe_image]
    rw [hrange_S, hrange_T, volume_ccw_polygon (by norm_num) hp_ccw,
      volume_ccw_polygon (by norm_num) hq_ccw, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hf_quad : ∑ i : Fin 4, cross (q i) (q ⟨(i.val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩) =
        ((a + b + c + d + a * b) +
          (c + d - 1) * (a - a * d + c) / (1 + a) +
          (c + d - 1) * (b - b * c + d) / (1 + b)) * cross u v := by
      simp only [Fin.sum_univ_four]
      change cross B C + cross C F + cross F G + cross G B = _
      rw [hB_eq, hC_eq, hq_F, hq_G]
      unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1a.ne', h1b.ne']; ring
    have hp_val : (∑ i : Fin 5, cross (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) =
        (a + b + c + d + a * b) * cross u v := hf_pent
    have hq_val : (∑ i : Fin 4, cross (q i) (q ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)) =
        ((a + b + c + d + a * b) +
          (c + d - 1) * (a - a * d + c) / (1 + a) +
          (c + d - 1) * (b - b * c + d) / (1 + b)) * cross u v := hf_quad
    calc (∑ i : Fin 4, cross (q i) (q ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)) / 2
        = (((a + b + c + d + a * b) +
            (c + d - 1) * (a - a * d + c) / (1 + a) +
            (c + d - 1) * (b - b * c + d) / (1 + b)) * cross u v) / 2 := by rw [hq_val]
      _ ≤ 3 / Real.sqrt 5 * (((a + b + c + d + a * b) * cross u v) / 2) := by
          have hineq := pentagon_upper_identity ha hb hc hd hc1 hd1 he_nn hf_nn
          nlinarith only [hineq, hΔ]
      _ = 3 / Real.sqrt 5 * ((∑ i : Fin 5, cross (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) / 2) := by
          rw [hp_val]


/-! ### Module S3 -/

/-! ## Section 3: Theorem 4.1 (r(5, 6) ≤ 7 / 6) -/

lemma hex_poly_nonconc {a b f : ℝ} (ha : 0 < a) (hab : a ≤ b) (haf : a ≤ f) :
    6 * (a * (1 + f + b) - f * b) *
        ((b + 2 * a * b - a ^ 2) * (f * (1 + a + b)) +
          (f + 2 * a * f - a ^ 2) * ((1 + b) * (1 + a + f))) ≤
      (4 * a + b + f + 2 * a ^ 2 + 2 * a * b + 2 * a * f) *
        ((1 + b) * (1 + a + f)) * (f * (1 + a + b)) := by
  set x := b - a; set y := f - a
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hid : (4 * a + b + f + 2 * a ^ 2 + 2 * a * b + 2 * a * f) *
        ((1 + b) * (1 + a + f)) * (f * (1 + a + b)) -
      6 * (a * (1 + f + b) - f * b) *
        ((b + 2 * a * b - a ^ 2) * (f * (1 + a + b)) +
          (f + 2 * a * f - a ^ 2) * ((1 + b) * (1 + a + f))) =
      (2 * a ^ 5 + 2 * a ^ 4 + a ^ 2 + a) * y +
      (12 * a ^ 4 + 28 * a ^ 3 + 23 * a ^ 2 + 8 * a + 1) * y ^ 2 +
      (4 * a ^ 3 + 8 * a ^ 2 + 5 * a + 1) * y ^ 3 +
      (2 * a ^ 5 + 8 * a ^ 4 + 12 * a ^ 3 + 7 * a ^ 2 + a) * x +
      (42 * a ^ 4 + 84 * a ^ 3 + 58 * a ^ 2 + 16 * a + 1) * x * y +
      (70 * a ^ 3 + 125 * a ^ 2 + 66 * a + 9) * x * y ^ 2 +
      (18 * a ^ 2 + 25 * a + 8) * x * y ^ 3 +
      (12 * a ^ 4 + 20 * a ^ 3 + 11 * a ^ 2 + 2 * a) * x ^ 2 +
      (70 * a ^ 3 + 85 * a ^ 2 + 26 * a + 2) * x ^ 2 * y +
      (78 * a ^ 2 + 78 * a + 15) * x ^ 2 * y ^ 2 +
      (14 * a + 7) * x ^ 2 * y ^ 3 +
      (4 * a ^ 3 + 4 * a ^ 2 + a) * x ^ 3 +
      (18 * a ^ 2 + 11 * a + 1) * x ^ 3 * y +
      (14 * a + 7) * x ^ 3 * y ^ 2 := by
    rw [show b = a + x by linarith, show f = a + y by linarith]; ring
  linarith only [show 0 ≤ (4 * a + b + f + 2 * a ^ 2 + 2 * a * b + 2 * a * f) *
        ((1 + b) * (1 + a + f)) * (f * (1 + a + b)) -
      6 * (a * (1 + f + b) - f * b) *
        ((b + 2 * a * b - a ^ 2) * (f * (1 + a + b)) +
          (f + 2 * a * f - a ^ 2) * ((1 + b) * (1 + a + f))) by rw [hid]; positivity]

lemma hex_poly_conc {a b f : ℝ} (ha : 0 < a) (hab : a ≤ b) (haf : a ≤ f) :
    6 * (a * (f + b) - f * b) *
        ((2 * a * b - a ^ 2) * (f * (a + b)) + (2 * a * f - a ^ 2) * (b * (a + f))) ≤
      (2 * a ^ 2 + 2 * a * b + 2 * a * f) * (b * (a + f)) * (f * (a + b)) := by
  set x := b - a; set y := f - a
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hid : (2 * a ^ 2 + 2 * a * b + 2 * a * f) * (b * (a + f)) * (f * (a + b)) -
      6 * (a * (f + b) - f * b) *
        ((2 * a * b - a ^ 2) * (f * (a + b)) + (2 * a * f - a ^ 2) * (b * (a + f))) =
      2 * a ^ 5 * (x + y) + 12 * a ^ 4 * (x ^ 2 + y ^ 2) + 42 * a ^ 4 * x * y +
      4 * a ^ 3 * (x ^ 3 + y ^ 3) + 70 * a ^ 3 * (x ^ 2 * y + x * y ^ 2) +
      18 * a ^ 2 * (x ^ 3 * y + x * y ^ 3) + 78 * a ^ 2 * x ^ 2 * y ^ 2 +
      14 * a * (x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3) := by
    rw [show b = a + x by linarith, show f = a + y by linarith]; ring
  linarith only [show 0 ≤ (2 * a ^ 2 + 2 * a * b + 2 * a * f) * (b * (a + f)) * (f * (a + b)) -
      6 * (a * (f + b) - f * b) *
        ((2 * a * b - a ^ 2) * (f * (a + b)) + (2 * a * f - a ^ 2) * (b * (a + f))) by rw [hid]; positivity]

lemma cdegh_pentagon {p : Fin 6 → E2} (hp : IsCCWAll p)
    (hCDG : 0 < triDet (p 2) (p 3)
      (p 5 + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) • (p 5 - p 4)))
    (hDEH : 0 < triDet (p 3) (p 4)
      (p 1 + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) • (p 1 - p 2)))
    (hratio : triDet (p 5) (p 0) (p 1) * triDet (p 0) (p 1) (p 2) / triDet (p 5) (p 1) (p 2) +
      triDet (p 4) (p 5) (p 0) * triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1) ≤
      (∑ i : Fin 6, cross (p i) (p ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩)) / 6) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range p) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range p)) := by
  set A := p 0; set B := p 1; set C := p 2; set D := p 3; set E := p 4; set F := p 5
  have hFAB : 0 < triDet F A B := by rw [triDet_cyclic]; exact hp 0 1 5 (by decide) (by decide)
  have hABC : 0 < triDet A B C := hp 0 1 2 (by decide) (by decide)
  have hEFA : 0 < triDet E F A := by rw [triDet_cyclic, triDet_cyclic]; exact hp 0 4 5 (by decide) (by decide)
  have hFBC : 0 < triDet F B C := by rw [triDet_cyclic]; exact hp 1 2 5 (by decide) (by decide)
  have hEFB : 0 < triDet E F B := by rw [triDet_cyclic, triDet_cyclic]; exact hp 1 4 5 (by decide) (by decide)
  set lG := triDet F A B / triDet E F B
  set lH := triDet F A B / triDet F B C
  have hlG : 0 < lG := div_pos hFAB hEFB
  have hlH : 0 < lH := div_pos hFAB hFBC
  set G : E2 := F + lG • (F - E)
  set H : E2 := B + lH • (B - C)
  let q : Fin 5 → E2 := ![C, D, E, G, H]
  -- Parallel line through A in direction F - B
  have hsG_ex : ∃ sG : ℝ, 0 < sG ∧ G = A + sG • (F - B) := by
    have hdet : cross (F - B) (E - F) ≠ 0 := by
      have h : cross (F - B) (E - F) = -triDet E F B := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      linarith only [h, hEFB]
    have hA_eq := cramer2 (u := F - B) (v := E - F) (w := A - F) hdet
    set sG := -(cross (A - F) (E - F) / cross (F - B) (E - F))
    have hG_s : G = A + sG • (F - B) := by
      have hc1 : cross (F - B) (A - F) / cross (F - B) (E - F) = -lG := by
        dsimp [lG]
        have h1 : cross (F - B) (A - F) = triDet F A B := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
        have h2 : cross (F - B) (E - F) = -triDet E F B := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
        rw [h1, h2]; ring
      dsimp [G, sG]
      have h0 : A 0 - F 0 = (cross (A - F) (E - F) / cross (F - B) (E - F)) * (F 0 - B 0) + (-lG) * (E 0 - F 0) := by
        have := congrArg (fun x : E2 => x 0) hA_eq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc1] at this; exact this
      have h1 : A 1 - F 1 = (cross (A - F) (E - F) / cross (F - B) (E - F)) * (F 1 - B 1) + (-lG) * (E 1 - F 1) := by
        have := congrArg (fun x : E2 => x 1) hA_eq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc1] at this; exact this
      apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> linarith only [h0, h1]
    have hsG_pos : 0 < sG := by
      dsimp [sG]
      have hnum : cross (A - F) (E - F) = triDet E F A := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      have hden : cross (F - B) (E - F) = -triDet E F B := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      rw [hnum, hden, div_neg, neg_neg]; exact div_pos hEFA hEFB
    exact ⟨sG, hsG_pos, hG_s⟩
  have hsH_ex : ∃ sH : ℝ, 0 < sH ∧ H = A + sH • (B - F) := by
    have hdet : cross (B - F) (C - B) ≠ 0 := by
      have : cross (B - F) (C - B) = triDet F B C := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      linarith
    have hA_eq := cramer2 (u := B - F) (v := C - B) (w := A - B) hdet
    set sH := -(cross (A - B) (C - B) / cross (B - F) (C - B))
    have hH_s : H = A + sH • (B - F) := by
      have hc1 : cross (B - F) (A - B) / cross (B - F) (C - B) = -lH := by
        dsimp [lH]
        have h1 : cross (B - F) (A - B) = -triDet F A B := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
        have h2 : cross (B - F) (C - B) = triDet F B C := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
        rw [h1, h2]; ring
      dsimp [H, sH]
      have h0 : A 0 - B 0 = (cross (A - B) (C - B) / cross (B - F) (C - B)) * (B 0 - F 0) + (-lH) * (C 0 - B 0) := by
        have := congrArg (fun x : E2 => x 0) hA_eq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc1] at this; exact this
      have h1 : A 1 - B 1 = (cross (A - B) (C - B) / cross (B - F) (C - B)) * (B 1 - F 1) + (-lH) * (C 1 - B 1) := by
        have := congrArg (fun x : E2 => x 1) hA_eq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc1] at this; exact this
      apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> linarith
    have hsH_pos : 0 < sH := by
      dsimp [sH]
      have hnum : -cross (A - B) (C - B) = triDet A B C := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      have hden : cross (B - F) (C - B) = triDet F B C := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      rw [← neg_div, hnum, hden]; exact div_pos hABC hFBC
    exact ⟨sH, hsH_pos, hH_s⟩
  rcases hsG_ex with ⟨sG, hsG, hG_eq⟩
  rcases hsH_ex with ⟨sH, hsH, hH_eq⟩
  have hq_ccw : IsCCWAll q := by
    refine isCCWAll_of_edges (by norm_num) ?_
    have hCDE : 0 < triDet C D E := hp 2 3 4 (by decide) (by decide)
    have hCDH : 0 < triDet C D H := by
      rw [show triDet C D H = (1 + lH) * triDet C D B - lH * triDet C D C by
        dsimp [H]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      have : triDet C D B = triDet B C D := by rw [triDet_cyclic, triDet_cyclic]
      have : 0 < triDet B C D := hp 1 2 3 (by decide) (by decide)
      have : triDet C D C = 0 := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      nlinarith
    have hDEG : 0 < triDet D E G := by
      rw [show triDet D E G = (1 + lG) * triDet D E F - lG * triDet D E E by
        dsimp [G]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      have : 0 < triDet D E F := hp 3 4 5 (by decide) (by decide)
      have : triDet D E E = 0 := by unfold triDet cross; simp only [PiLp.sub_apply]; ring
      nlinarith
    have hDEC : 0 < triDet D E C := by rw [triDet_cyclic, triDet_cyclic]; exact hCDE
    have hEGC : 0 < triDet E G C := by
      rw [show triDet E G C = (1 + lG) * triDet E F C by
        dsimp [G]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      have : triDet E F C = triDet C E F := by rw [triDet_cyclic, triDet_cyclic]
      exact mul_pos (by linarith) (by rw [this]; exact hp 2 4 5 (by decide) (by decide))
    have hEGD : 0 < triDet E G D := by
      rw [show triDet E G D = (1 + lG) * triDet E F D by
        dsimp [G]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      have : triDet E F D = triDet D E F := by rw [triDet_cyclic, triDet_cyclic]
      exact mul_pos (by linarith) (by rw [this]; exact hp 3 4 5 (by decide) (by decide))
    have hEGH : 0 < triDet E G H := by
      rw [show triDet E G H = (1 + lG) * triDet E F H by
        dsimp [G]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      rw [show triDet E F H = triDet E F A + sH * triDet E F B by
        rw [hH_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      positivity
    have hGH_val : ∀ x : E2, triDet G H x = (sG + sH) * (triDet F B x + triDet F A B) := fun x => by
      rw [hG_eq, hH_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hGHC : 0 < triDet G H C := by rw [hGH_val]; positivity
    have hGHD : 0 < triDet G H D := by
      rw [hGH_val]; have : 0 < triDet F B D := by rw [triDet_cyclic]; exact hp 1 3 5 (by decide) (by decide)
      positivity
    have hGHE : 0 < triDet G H E := by
      rw [hGH_val]
      have hFBE : 0 < triDet F B E := by rw [triDet_cyclic, triDet_cyclic]; exact hEFB
      positivity
    have hHCD : 0 < triDet H C D := by
      rw [show triDet H C D = (1 + lH) * triDet B C D by
        dsimp [H]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      exact mul_pos (by linarith) (hp 1 2 3 (by decide) (by decide))
    have hHCE : 0 < triDet H C E := by
      rw [show triDet H C E = (1 + lH) * triDet B C E by
        dsimp [H]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      exact mul_pos (by linarith) (hp 1 2 4 (by decide) (by decide))
    have hHCG : 0 < triDet H C G := by
      rw [show triDet H C G = (1 + lH) * triDet B C G by
        dsimp [H]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      rw [show triDet B C G = triDet A B C + sG * triDet F B C by
        rw [hG_eq]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      positivity
    intro i j h1 h2
    dsimp [q]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at * <;>
      first | exact absurd rfl h1 | (exfalso; omega) | exact hCDE | exact hCDG | exact hCDH |
        exact hDEC | exact hDEG | exact hDEH | exact hEGC | exact hEGD | exact hEGH |
        exact hGHC | exact hGHD | exact hGHE | exact hHCD | exact hHCE | exact hHCG
  let T : Finset E2 := Finset.univ.image q
  refine ⟨T, isCCWAll_isVertexSet (by norm_num) hq_ccw, ?_, ?_⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x ⟨i, rfl⟩
    have hmem_T : ∀ j : Fin 5, q j ∈ convexHull ℝ (T : Set E2) := fun j =>
      subset_convexHull ℝ _ (Finset.mem_image_of_mem q (Finset.mem_univ j))
    fin_cases i
    · have hA_seg : A = (sH / (sG + sH)) • G + (sG / (sG + sH)) • H := by
        rw [hG_eq, hH_eq]; apply extE <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
          field_simp [(show sG + sH ≠ 0 by linarith)] <;> ring
      change A ∈ _; rw [hA_seg]
      exact convex_convexHull ℝ _ (hmem_T 3) (hmem_T 4)
        (div_nonneg hsH.le (by linarith)) (div_nonneg hsG.le (by linarith)) (by field_simp; ring)
    · exact convexHull_mono (by rintro y (rfl | rfl) <;> [exact Finset.mem_image_of_mem q (Finset.mem_univ 0); exact Finset.mem_image_of_mem q (Finset.mem_univ 4)])
        (mem_convexHull_ext hlH.le rfl)
    · exact hmem_T 0
    · exact hmem_T 1
    · exact hmem_T 2
    · exact convexHull_mono (by rintro y (rfl | rfl) <;> [exact Finset.mem_image_of_mem q (Finset.mem_univ 2); exact Finset.mem_image_of_mem q (Finset.mem_univ 3)])
        (mem_convexHull_ext hlG.le rfl)
  · rw [show (T : Set E2) = Set.range q by simp [T, Finset.coe_image],
      volume_ccw_polygon (by norm_num) hp, volume_ccw_polygon (by norm_num) hq_ccw,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : (∑ i : Fin 5, cross (q i) (q ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩)) -
        (∑ i : Fin 6, cross (p i) (p ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩)) =
        triDet F A B * triDet A B C / triDet F B C + triDet E F A * triDet F A B / triDet E F B := by
      simp only [Fin.sum_univ_five, Fin.sum_univ_six]
      change (cross C D + cross D E + cross E G + cross G H + cross H C) -
        (cross A B + cross B C + cross C D + cross D E + cross E F + cross F A) = _
      have hG_A : cross G H = cross G A + cross A H := by
        rw [hG_eq, hH_eq]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h1 : cross A H + cross H C - cross A B - cross B C = triDet F A B * triDet A B C / triDet F B C := by
        dsimp [H, lH]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hFBC.ne']; ring
      have h2 : cross E G + cross G A - cross E F - cross F A = triDet E F A * triDet F A B / triDet E F B := by
        dsimp [G, lG]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hEFB.ne']; ring
      linarith
    linarith

lemma cdegh_from_coords_nonconc {p : Fin 6 → E2} (hp : IsCCWAll p)
    {O u v : E2} {a b c d e f : ℝ} (hΔ : 0 < cross u v)
    (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) (hae : a ≤ e) (haf : a ≤ f)
    (hA : p 0 = O - a • u) (hB : p 1 = O - b • v)
    (hC : p 2 = O + (1 + c) • u - c • v) (hD : p 3 = O + (1 + d) • u)
    (hE : p 4 = O + (1 + e) • v) (hF : p 5 = O - f • u + (1 + f) • v) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range p) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range p)) := by
  have hFAB : triDet (p 5) (p 0) (p 1) = (a * (1 + f + b) - f * b) * cross u v := by
    rw [hF, hA, hB]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hABC : triDet (p 0) (p 1) (p 2) = (b * (1 + a + c) - a * c) * cross u v := by
    rw [hA, hB, hC]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hEFA : triDet (p 4) (p 5) (p 0) = (f * (1 + e + a) - e * a) * cross u v := by
    rw [hE, hF, hA]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hFBC : triDet (p 5) (p 1) (p 2) = (1 + b) * (1 + c + f) * cross u v := by
    rw [hF, hB, hC]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hEFB : triDet (p 4) (p 5) (p 1) = f * (1 + b + e) * cross u v := by
    rw [hE, hF, hB]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hCDF : triDet (p 2) (p 3) (p 5) = d * (1 + c + f) * cross u v := by
    rw [hC, hD, hF]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hCDE : triDet (p 2) (p 3) (p 4) = (d * (1 + c + e) - c * e) * cross u v := by
    rw [hC, hD, hE]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDEB : triDet (p 3) (p 4) (p 1) = (1 + d) * (1 + b + e) * cross u v := by
    rw [hD, hE, hB]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDEC : triDet (p 3) (p 4) (p 2) = (d * (1 + c + e) - c * e) * cross u v := by
    rw [hD, hE, hC]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hhex : ∑ i : Fin 6, cross (p i) (p ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩) =
      (1 + a + b + c + d + e + f + a * b + b * c + c * d + d * e + e * f + f * a) * cross u v := by
    simp only [Fin.sum_univ_six]
    change cross (p 0) (p 1) + cross (p 1) (p 2) + cross (p 2) (p 3) +
      cross (p 3) (p 4) + cross (p 4) (p 5) + cross (p 5) (p 0) = _
    rw [hA, hB, hC, hD, hE, hF]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hc0 : 0 < c := lt_of_lt_of_le ha hac
  have hd0 : 0 < d := lt_of_lt_of_le ha had
  have he0 : 0 < e := lt_of_lt_of_le ha hae
  have hf0 : 0 < f := lt_of_lt_of_le ha haf
  have hEFB_p : 0 < f * (1 + b + e) := mul_pos hf0 (by linarith only [hb0, he0])
  have hFBC_p : 0 < (1 + b) * (1 + c + f) := mul_pos (by linarith only [hb0]) (by linarith only [hc0, hf0])
  have hFAB_p : 0 < a * (1 + f + b) - f * b := by
    have ht : 0 < triDet (p 5) (p 0) (p 1) := by rw [triDet_cyclic]; exact hp 0 1 5 (by decide) (by decide)
    rw [hFAB] at ht; exact pos_of_mul_pos_left ht hΔ.le
  have hCDG : 0 < triDet (p 2) (p 3)
      (p 5 + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) • (p 5 - p 4)) := by
    rw [show triDet (p 2) (p 3)
        (p 5 + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) • (p 5 - p 4)) =
        triDet (p 2) (p 3) (p 5) + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) *
          (triDet (p 2) (p 3) (p 5) - triDet (p 2) (p 3) (p 4)) by
      unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    rw [hCDF, hCDE, hFAB, hEFB]
    have hmul : (a * (1 + f + b) - f * b) * cross u v / (f * (1 + b + e) * cross u v) =
        (a * (1 + f + b) - f * b) / (f * (1 + b + e)) := by field_simp [hΔ.ne']
    rw [hmul, show d * (1 + c + f) * cross u v +
        (a * (1 + f + b) - f * b) / (f * (1 + b + e)) *
          (d * (1 + c + f) * cross u v - (d * (1 + c + e) - c * e) * cross u v) =
        (f * (1 + b + e) * (d * (1 + c + f)) -
          (a * (1 + f + b) - f * b) * ((d - c) * e - d * f)) / (f * (1 + b + e)) * cross u v by
      field_simp [hEFB_p.ne']; ring]
    refine mul_pos (div_pos ?_ hEFB_p) hΔ
    have h1 : a * (1 + f + b) - f * b ≤ a * (1 + f) := by nlinarith only [hb0, ha, haf]
    have h2 : (d - c) * e - d * f ≤ d * e := by nlinarith only [hc0, he0, hd0, hf0]
    have h3 : (a * (1 + f + b) - f * b) * ((d - c) * e - d * f) ≤ f * (1 + f) * (d * e) := by
      have ha_f : a * (1 + f) ≤ f * (1 + f) := by nlinarith only [haf, hf0]
      by_cases hs : 0 ≤ (d - c) * e - d * f
      · exact le_trans (mul_le_mul h1 h2 hs (mul_nonneg ha.le (by linarith only [hf0]))) (mul_le_mul_of_nonneg_right ha_f (mul_pos hd0 he0).le)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hFAB_p.le (le_of_not_ge hs)) (mul_pos (mul_pos hf0 (by linarith only [hf0])) (mul_pos hd0 he0)).le
    have h4 : f * (1 + f) * (d * e) < f * (1 + b + e) * (d * (1 + c + f)) := by
      have p1 : f * e < f * (1 + b + e) := by nlinarith only [hf0, hb0]
      have p2 : d * (1 + f) < d * (1 + c + f) := by nlinarith only [hd0, hc0]
      have := mul_lt_mul p1 p2.le (mul_pos hd0 (by linarith only [hf0])) (mul_pos hf0 (by linarith only [hb0, he0])).le
      linarith only [this]
    linarith only [h3, h4]
  have hDEH : 0 < triDet (p 3) (p 4)
      (p 1 + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) • (p 1 - p 2)) := by
    rw [show triDet (p 3) (p 4)
        (p 1 + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) • (p 1 - p 2)) =
        triDet (p 3) (p 4) (p 1) + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) *
          (triDet (p 3) (p 4) (p 1) - triDet (p 3) (p 4) (p 2)) by
      unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    rw [hDEB, hDEC, hFAB, hFBC]
    have hmul : (a * (1 + f + b) - f * b) * cross u v / ((1 + b) * (1 + c + f) * cross u v) =
        (a * (1 + f + b) - f * b) / ((1 + b) * (1 + c + f)) := by field_simp [hΔ.ne']
    rw [hmul, show (1 + d) * (1 + b + e) * cross u v +
        (a * (1 + f + b) - f * b) / ((1 + b) * (1 + c + f)) *
          ((1 + d) * (1 + b + e) * cross u v - (d * (1 + c + e) - c * e) * cross u v) =
        ((1 + b) * (1 + c + f) * ((1 + d) * (1 + b + e)) -
          (a * (1 + f + b) - f * b) * (d * (c - b) - c * e - (1 + b + e))) / ((1 + b) * (1 + c + f)) * cross u v by
      field_simp [hFBC_p.ne']; ring]
    refine mul_pos (div_pos ?_ hFBC_p) hΔ
    have h1 : a * (1 + f + b) - f * b ≤ e * (1 + b) := by
      have : a * (1 + f + b) - f * b ≤ a * (1 + b) := by nlinarith only [hf0, ha, hab]
      nlinarith only [this, hae, hb0]
    have h2 : d * (c - b) - c * e - (1 + b + e) ≤ d * c := by nlinarith only [hb0, hc0, hd0, he0]
    have h3 : (a * (1 + f + b) - f * b) * (d * (c - b) - c * e - (1 + b + e)) ≤ (1 + b) * c * d * e := by
      by_cases hs : 0 ≤ d * (c - b) - c * e - (1 + b + e)
      · have := mul_le_mul h1 h2 hs (mul_nonneg he0.le (by linarith only [hb0]))
        linarith only [this]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hFAB_p.le (le_of_not_ge hs)) (by positivity)
    have h4 : (1 + b) * c * d * e < (1 + b) * (1 + c + f) * ((1 + d) * (1 + b + e)) := by
      have q1 : c < 1 + c + f := by linarith only [hf0]
      have q2 : d < 1 + d := by linarith
      have q3 : e < 1 + b + e := by linarith only [hb0]
      have p12 := mul_lt_mul q1 q2.le hd0 (by linarith only [hc0, hf0])
      have p123 := mul_lt_mul p12 q3.le he0 (mul_pos (by linarith only [hc0, hf0]) (by linarith only [hd0])).le
      have := mul_lt_mul_of_pos_left p123 (by linarith only [hb0] : 0 < 1 + b)
      linarith only [this]
    linarith only [h3, h4]
  refine cdegh_pentagon hp hCDG hDEH ?_
  rw [hFAB, hABC, hEFA, hFBC, hEFB, hhex]
  have h1 : (a * (1 + f + b) - f * b) * cross u v * ((b * (1 + a + c) - a * c) * cross u v) /
      ((1 + b) * (1 + c + f) * cross u v) ≤
      (a * (1 + f + b) - f * b) * (b + 2 * a * b - a ^ 2) / ((1 + b) * (1 + a + f)) * cross u v := by
    rw [show (a * (1 + f + b) - f * b) * cross u v * ((b * (1 + a + c) - a * c) * cross u v) /
        ((1 + b) * (1 + c + f) * cross u v) =
        (a * (1 + f + b) - f * b) * (b * (1 + a + c) - a * c) / ((1 + b) * (1 + c + f)) * cross u v by
      field_simp [hΔ.ne']]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    rw [div_le_div_iff₀ hFBC_p (by positivity)]
    have : (a * (1 + f + b) - f * b) * (b + 2 * a * b - a ^ 2) * ((1 + b) * (1 + c + f)) -
        (a * (1 + f + b) - f * b) * (b * (1 + a + c) - a * c) * ((1 + b) * (1 + a + f)) =
        (c - a) * (1 + b) * (a * (1 + f + b) - f * b) ^ 2 := by ring
    have hsq : 0 ≤ (a * (1 + f + b) - f * b) ^ 2 := sq_nonneg _
    have hnn : 0 ≤ (c - a) * (1 + b) * (a * (1 + f + b) - f * b) ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hac]) (by linarith only [hb0])) hsq
    linarith only [this, hnn]
  have h2 : (f * (1 + e + a) - e * a) * cross u v * ((a * (1 + f + b) - f * b) * cross u v) /
      (f * (1 + b + e) * cross u v) ≤
      (a * (1 + f + b) - f * b) * (f + 2 * a * f - a ^ 2) / (f * (1 + a + b)) * cross u v := by
    rw [show (f * (1 + e + a) - e * a) * cross u v * ((a * (1 + f + b) - f * b) * cross u v) /
        (f * (1 + b + e) * cross u v) =
        (a * (1 + f + b) - f * b) * (f * (1 + e + a) - e * a) / (f * (1 + b + e)) * cross u v by
      field_simp [hΔ.ne']]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    rw [div_le_div_iff₀ hEFB_p (by positivity)]
    have : (a * (1 + f + b) - f * b) * (f + 2 * a * f - a ^ 2) * (f * (1 + b + e)) -
        (a * (1 + f + b) - f * b) * (f * (1 + e + a) - e * a) * (f * (1 + a + b)) =
        (e - a) * f * (a * (1 + f + b) - f * b) ^ 2 := by ring
    have hsq : 0 ≤ (a * (1 + f + b) - f * b) ^ 2 := sq_nonneg _
    have hnn : 0 ≤ (e - a) * f * (a * (1 + f + b) - f * b) ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hae]) hf0.le) hsq
    linarith only [this, hnn]
  have hpoly := hex_poly_nonconc ha hab haf
  have h3 : (a * (1 + f + b) - f * b) * (b + 2 * a * b - a ^ 2) / ((1 + b) * (1 + a + f)) +
      (a * (1 + f + b) - f * b) * (f + 2 * a * f - a ^ 2) / (f * (1 + a + b)) ≤
      (4 * a + b + f + 2 * a ^ 2 + 2 * a * b + 2 * a * f) / 6 := by
    have hd1 : 0 < (1 + b) * (1 + a + f) := mul_pos (by linarith only [hb0]) (by linarith only [ha, hf0])
    have hd2 : 0 < f * (1 + a + b) := mul_pos hf0 (by linarith only [ha, hb0])
    rw [div_add_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) (by norm_num)]
    linarith only [hpoly]
  have h4 : 4 * a + b + f + 2 * a ^ 2 + 2 * a * b + 2 * a * f ≤
      1 + a + b + c + d + e + f + a * b + b * c + c * d + d * e + e * f + f * a := by
    nlinarith only [ha, hab, hac, had, hae, haf, hb0, hc0, hd0, he0, hf0]
  have h3m := mul_le_mul_of_nonneg_right h3 hΔ.le
  have h4m := mul_le_mul_of_nonneg_right h4 hΔ.le
  linarith only [h1, h2, h3m, h4m]

lemma cdegh_from_coords_conc {p : Fin 6 → E2} (hp : IsCCWAll p)
    {O u v : E2} {a b c d e f : ℝ} (hΔ : 0 < cross u v)
    (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) (hae : a ≤ e) (haf : a ≤ f)
    (hA : p 0 = O - a • u) (hB : p 1 = O - b • v)
    (hC : p 2 = O + c • u - c • v) (hD : p 3 = O + d • u)
    (hE : p 4 = O + e • v) (hF : p 5 = O - f • u + f • v) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range p) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range p)) := by
  have hFAB : triDet (p 5) (p 0) (p 1) = (a * (f + b) - f * b) * cross u v := by
    rw [hF, hA, hB]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hABC : triDet (p 0) (p 1) (p 2) = (b * (a + c) - a * c) * cross u v := by
    rw [hA, hB, hC]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hEFA : triDet (p 4) (p 5) (p 0) = (f * (e + a) - e * a) * cross u v := by
    rw [hE, hF, hA]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hFBC : triDet (p 5) (p 1) (p 2) = b * (c + f) * cross u v := by
    rw [hF, hB, hC]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hEFB : triDet (p 4) (p 5) (p 1) = f * (b + e) * cross u v := by
    rw [hE, hF, hB]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hCDF : triDet (p 2) (p 3) (p 5) = d * (c + f) * cross u v := by
    rw [hC, hD, hF]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hCDE : triDet (p 2) (p 3) (p 4) = (d * (c + e) - c * e) * cross u v := by
    rw [hC, hD, hE]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDEB : triDet (p 3) (p 4) (p 1) = d * (b + e) * cross u v := by
    rw [hD, hE, hB]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDEC : triDet (p 3) (p 4) (p 2) = (d * (c + e) - c * e) * cross u v := by
    rw [hD, hE, hC]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hhex : ∑ i : Fin 6, cross (p i) (p ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩) =
      (a * b + b * c + c * d + d * e + e * f + f * a) * cross u v := by
    simp only [Fin.sum_univ_six]
    change cross (p 0) (p 1) + cross (p 1) (p 2) + cross (p 2) (p 3) +
      cross (p 3) (p 4) + cross (p 4) (p 5) + cross (p 5) (p 0) = _
    rw [hA, hB, hC, hD, hE, hF]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hc0 : 0 < c := lt_of_lt_of_le ha hac
  have hd0 : 0 < d := lt_of_lt_of_le ha had
  have he0 : 0 < e := lt_of_lt_of_le ha hae
  have hf0 : 0 < f := lt_of_lt_of_le ha haf
  have hEFB_p : 0 < f * (b + e) := mul_pos hf0 (add_pos hb0 he0)
  have hFBC_p : 0 < b * (c + f) := mul_pos hb0 (add_pos hc0 hf0)
  have hFAB_p : 0 < a * (f + b) - f * b := by
    have ht : 0 < triDet (p 5) (p 0) (p 1) := by rw [triDet_cyclic]; exact hp 0 1 5 (by decide) (by decide)
    rw [hFAB] at ht; exact pos_of_mul_pos_left ht hΔ.le
  have hCDG : 0 < triDet (p 2) (p 3)
      (p 5 + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) • (p 5 - p 4)) := by
    rw [show triDet (p 2) (p 3)
        (p 5 + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) • (p 5 - p 4)) =
        triDet (p 2) (p 3) (p 5) + (triDet (p 5) (p 0) (p 1) / triDet (p 4) (p 5) (p 1)) *
          (triDet (p 2) (p 3) (p 5) - triDet (p 2) (p 3) (p 4)) by
      unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    rw [hCDF, hCDE, hFAB, hEFB]
    have hmul : (a * (f + b) - f * b) * cross u v / (f * (b + e) * cross u v) =
        (a * (f + b) - f * b) / (f * (b + e)) := by field_simp [hΔ.ne']
    rw [hmul, show d * (c + f) * cross u v +
        (a * (f + b) - f * b) / (f * (b + e)) *
          (d * (c + f) * cross u v - (d * (c + e) - c * e) * cross u v) =
        (f * (b + e) * (d * (c + f)) -
          (a * (f + b) - f * b) * ((d - c) * e - d * f)) / (f * (b + e)) * cross u v by
      field_simp [hEFB_p.ne']; ring]
    refine mul_pos (div_pos ?_ hEFB_p) hΔ
    have h1 : a * (f + b) - f * b ≤ a * f := by nlinarith only [hb0, ha, haf]
    have h2 : (d - c) * e - d * f ≤ d * e := by nlinarith only [hc0, he0, hd0, hf0]
    have h3 : (a * (f + b) - f * b) * ((d - c) * e - d * f) ≤ a * f * (d * e) := by
      by_cases hs : 0 ≤ (d - c) * e - d * f
      · exact mul_le_mul h1 h2 hs (mul_pos ha hf0).le
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hFAB_p.le (le_of_not_ge hs)) (mul_pos (mul_pos ha hf0) (mul_pos hd0 he0)).le
    have h4 : a * f * (d * e) < f * (b + e) * (d * (c + f)) := by
      have p1 : f * e < f * (b + e) := by nlinarith only [hf0, hb0]
      have p2 : a * d ≤ f * d := mul_le_mul_of_nonneg_right haf hd0.le
      have p3 : f * d < d * (c + f) := by nlinarith only [hd0, hc0]
      have := mul_lt_mul p1 (lt_of_le_of_lt p2 p3).le (mul_pos ha hd0) (mul_pos hf0 (add_pos hb0 he0)).le
      linarith only [this]
    linarith only [h3, h4]
  have hDEH : 0 < triDet (p 3) (p 4)
      (p 1 + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) • (p 1 - p 2)) := by
    rw [show triDet (p 3) (p 4)
        (p 1 + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) • (p 1 - p 2)) =
        triDet (p 3) (p 4) (p 1) + (triDet (p 5) (p 0) (p 1) / triDet (p 5) (p 1) (p 2)) *
          (triDet (p 3) (p 4) (p 1) - triDet (p 3) (p 4) (p 2)) by
      unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    rw [hDEB, hDEC, hFAB, hFBC]
    have hmul : (a * (f + b) - f * b) * cross u v / (b * (c + f) * cross u v) =
        (a * (f + b) - f * b) / (b * (c + f)) := by field_simp [hΔ.ne']
    rw [hmul, show d * (b + e) * cross u v +
        (a * (f + b) - f * b) / (b * (c + f)) *
          (d * (b + e) * cross u v - (d * (c + e) - c * e) * cross u v) =
        (b * (c + f) * (d * (b + e)) -
          (a * (f + b) - f * b) * (d * (c - b) - c * e)) / (b * (c + f)) * cross u v by
      field_simp [hFBC_p.ne']; ring]
    refine mul_pos (div_pos ?_ hFBC_p) hΔ
    have h1 : a * (f + b) - f * b ≤ a * b := by nlinarith only [hf0, ha, hab]
    have h2 : d * (c - b) - c * e ≤ d * c := by nlinarith only [hb0, hc0, hd0, he0]
    have h3 : (a * (f + b) - f * b) * (d * (c - b) - c * e) ≤ a * b * (d * c) := by
      by_cases hs : 0 ≤ d * (c - b) - c * e
      · exact mul_le_mul h1 h2 hs (mul_pos ha hb0).le
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hFAB_p.le (le_of_not_ge hs)) (mul_pos (mul_pos ha hb0) (mul_pos hd0 hc0)).le
    have h4 : a * b * (d * c) < b * (c + f) * (d * (b + e)) := by
      have p1 : b * c < b * (c + f) := by nlinarith only [hb0, hf0]
      have p2 : a * d ≤ e * d := mul_le_mul_of_nonneg_right hae hd0.le
      have p3 : e * d < d * (b + e) := by nlinarith only [hd0, hb0]
      have := mul_lt_mul p1 (lt_of_le_of_lt p2 p3).le (mul_pos ha hd0) (mul_pos hb0 (add_pos hc0 hf0)).le
      linarith only [this]
    linarith only [h3, h4]
  refine cdegh_pentagon hp hCDG hDEH ?_
  rw [hFAB, hABC, hEFA, hFBC, hEFB, hhex]
  have h1 : (a * (f + b) - f * b) * cross u v * ((b * (a + c) - a * c) * cross u v) /
      (b * (c + f) * cross u v) ≤
      (a * (f + b) - f * b) * (2 * a * b - a ^ 2) / (b * (a + f)) * cross u v := by
    rw [show (a * (f + b) - f * b) * cross u v * ((b * (a + c) - a * c) * cross u v) /
        (b * (c + f) * cross u v) =
        (a * (f + b) - f * b) * (b * (a + c) - a * c) / (b * (c + f)) * cross u v by
      field_simp [hΔ.ne']]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    rw [div_le_div_iff₀ hFBC_p (by positivity)]
    have : (a * (f + b) - f * b) * (2 * a * b - a ^ 2) * (b * (c + f)) -
        (a * (f + b) - f * b) * (b * (a + c) - a * c) * (b * (a + f)) =
        (c - a) * b * (a * (f + b) - f * b) ^ 2 := by ring
    have hnn : 0 ≤ (c - a) * b * (a * (f + b) - f * b) ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hac]) hb0.le) (sq_nonneg _)
    linarith only [this, hnn]
  have h2 : (f * (e + a) - e * a) * cross u v * ((a * (f + b) - f * b) * cross u v) /
      (f * (b + e) * cross u v) ≤
      (a * (f + b) - f * b) * (2 * a * f - a ^ 2) / (f * (a + b)) * cross u v := by
    rw [show (f * (e + a) - e * a) * cross u v * ((a * (f + b) - f * b) * cross u v) /
        (f * (b + e) * cross u v) =
        (a * (f + b) - f * b) * (f * (e + a) - e * a) / (f * (b + e)) * cross u v by
      field_simp [hΔ.ne']]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    rw [div_le_div_iff₀ hEFB_p (by positivity)]
    have : (a * (f + b) - f * b) * (2 * a * f - a ^ 2) * (f * (b + e)) -
        (a * (f + b) - f * b) * (f * (e + a) - e * a) * (f * (a + b)) =
        (e - a) * f * (a * (f + b) - f * b) ^ 2 := by ring
    have hnn : 0 ≤ (e - a) * f * (a * (f + b) - f * b) ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hae]) hf0.le) (sq_nonneg _)
    linarith only [this, hnn]
  have hpoly := hex_poly_conc ha hab haf
  have h3 : (a * (f + b) - f * b) * (2 * a * b - a ^ 2) / (b * (a + f)) +
      (a * (f + b) - f * b) * (2 * a * f - a ^ 2) / (f * (a + b)) ≤
      (2 * a ^ 2 + 2 * a * b + 2 * a * f) / 6 := by
    have hd1 : 0 < b * (a + f) := mul_pos hb0 (add_pos ha hf0)
    have hd2 : 0 < f * (a + b) := mul_pos hf0 (add_pos ha hb0)
    rw [div_add_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) (by norm_num)]
    linarith only [hpoly]
  have h4 : 2 * a ^ 2 + 2 * a * b + 2 * a * f ≤
      a * b + b * c + c * d + d * e + e * f + f * a := by
    nlinarith only [ha, hab, hac, had, hae, haf, hb0, hc0, hd0, he0, hf0]
  have h3m := mul_le_mul_of_nonneg_right h3 hΔ.le
  have h4m := mul_le_mul_of_nonneg_right h4 hΔ.le
  linarith only [h1, h2, h3m, h4m]

-- Symmetry helpers for Fin 6: shift by +2 and reflect (x, y) ↦ (x, -y) with reindex ![1,0,5,4,3,2]
private def rev6 : Fin 6 → Fin 6 := ![1, 0, 5, 4, 3, 2]

lemma refl_isCCWAll {p : Fin 6 → E2} (hp : IsCCWAll p) :
    IsCCWAll (fun i : Fin 6 => let q := p (rev6 i); mkE (q 0) (-(q 1))) := by
  let r : Fin 6 → E2 := fun i => let q := p (rev6 i); mkE (q 0) (-(q 1))
  have htd : ∀ a b c : E2,
      triDet (mkE (a 0) (-(a 1))) (mkE (b 0) (-(b 1))) (mkE (c 0) (-(c 1))) = -triDet a b c := fun a b c => by
    unfold triDet cross; simp only [PiLp.sub_apply, mkE_zero, mkE_one]; ring
  intro i j l hij hjl
  change 0 < triDet (r i) (r j) (r l)
  dsimp [r]; rw [htd]
  have hswap : ∀ x y z : E2, -triDet x y z = triDet x z y := fun x y z => by rw [triDet_swap23]; ring
  rw [hswap]
  have hcyc : ∀ a b c : Fin 6, a < b → b < c →
      (rev6 a < rev6 c ∧ rev6 c < rev6 b) ∨ (rev6 c < rev6 b ∧ rev6 b < rev6 a) ∨
      (rev6 b < rev6 a ∧ rev6 a < rev6 c) := by decide
  exact isCCWAll_cyclic_tri hp (rev6 i) (rev6 l) (rev6 j) (hcyc i j l hij hjl)

lemma shift2_isCCWAll {p : Fin 6 → E2} (hp : IsCCWAll p) :
    IsCCWAll (fun i : Fin 6 => p ⟨(i.val + 2) % 6, Nat.mod_lt _ (by norm_num)⟩) := by
  refine isCCWAll_of_edges (by norm_num) ?_
  intro i j h1 h2
  have hmod : ((i.val + 1) % 6 + 2) % 6 = ((i.val + 2) % 6 + 1) % 6 := by omega
  rw [show (⟨((i.val + 1) % 6 + 2) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) =
      ⟨((i.val + 2) % 6 + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ from Fin.ext hmod]
  exact isCCWAll_edge_pos (by norm_num) hp _ _
    (fun e => h1 (by fin_cases i <;> fin_cases j <;> simp_all))
    (fun e => h2 (by fin_cases i <;> fin_cases j <;> simp_all))

lemma shift3_isCCWAll {p : Fin 6 → E2} (hp : IsCCWAll p) :
    IsCCWAll (fun i : Fin 6 => p ⟨(i.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩) := by
  refine isCCWAll_of_edges (by norm_num) ?_
  intro i j h1 h2
  have hmod : ((i.val + 1) % 6 + 3) % 6 = ((i.val + 3) % 6 + 1) % 6 := by omega
  rw [show (⟨((i.val + 1) % 6 + 3) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) =
      ⟨((i.val + 3) % 6 + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ from Fin.ext hmod]
  exact isCCWAll_edge_pos (by norm_num) hp _ _
    (fun e => h1 (by fin_cases i <;> fin_cases j <;> simp_all))
    (fun e => h2 (by fin_cases i <;> fin_cases j <;> simp_all))

lemma unrefl_result {p : Fin 6 → E2} (hp : IsCCWAll p)
    (h : ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range (fun i : Fin 6 => let q := p (rev6 i); mkE (q 0) (-(q 1)))) ⊆
        convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) *
          volume (convexHull ℝ (Set.range (fun i : Fin 6 => let q := p (rev6 i); mkE (q 0) (-(q 1)))))) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range p) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range p)) := by
  let φ : E2 →ₗ[ℝ] E2 :=
    { toFun := fun x => mkE (x 0) (-(x 1))
      map_add' := fun x y => extE rfl (by simp; ring)
      map_smul' := fun t x => extE rfl (by simp) }
  have hφ_inv : ∀ x : E2, φ (φ x) = x := fun x => extE rfl (by simp [φ])
  have hφ_inj : Function.Injective φ := fun x y e => by simpa [hφ_inv] using congrArg φ e
  have hφ_det : φ.det = -1 := by
    let e : (Fin 2 → ℝ) ≃ₗ[ℝ] E2 := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm
    have hconj : (e.symm.toLinearMap.comp (φ.comp e.toLinearMap)).det = φ.det :=
      LinearMap.det_conj φ e.symm
    rw [← hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
    simp [LinearMap.toMatrix'_apply, e, φ]
  have hφ_vol : ∀ s : Set E2, volume (φ '' s) = volume s := fun s => by
    rw [Measure.addHaar_image_linearMap volume φ s, hφ_det]; norm_num
  rcases h with ⟨T', hT', hsub, hvol⟩
  let T : Finset E2 := T'.image φ
  have hφ_hull : ∀ s : Set E2, convexHull ℝ (φ '' s) = φ '' convexHull ℝ s := fun s =>
    (φ.image_convexHull s).symm
  have hrng : φ '' Set.range (fun i : Fin 6 => φ (p (rev6 i))) = Set.range p := by
    ext x; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨_, (hφ_inv _).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨φ (p j), ⟨rev6 j, by fin_cases j <;> rfl⟩, hφ_inv _⟩
  refine ⟨T, ⟨by rw [Finset.card_image_of_injective _ hφ_inj, hT'.1], ?_⟩, ?_, ?_⟩
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    intro hm
    have hset : (T : Set E2) \ {φ y} = φ '' ((T' : Set E2) \ {y}) := by
      ext z; simp only [T, Finset.coe_image, mem_sdiff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hne⟩; exact ⟨w, ⟨hw, fun e => hne (by rw [e])⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hne⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, fun e => hne (hφ_inj e)⟩
    rw [hset, hφ_hull] at hm
    rcases hm with ⟨w, hw, hwe⟩
    exact hT'.2 y hy (by rwa [hφ_inj hwe] at hw)
  · rw [← hrng, hφ_hull, show (T : Set E2) = φ '' (T' : Set E2) by simp [T, Finset.coe_image], hφ_hull]
    exact Set.image_mono hsub
  · have hvol_T : volume (convexHull ℝ (T : Set E2)) = volume (convexHull ℝ (T' : Set E2)) := by
      rw [show (T : Set E2) = φ '' (T' : Set E2) by simp [T, Finset.coe_image], hφ_hull, hφ_vol]
    have hvol_S : volume (convexHull ℝ (Set.range (fun i : Fin 6 => φ (p (rev6 i))))) =
        volume (convexHull ℝ (Set.range p)) := by
      rw [← hrng, hφ_hull, hφ_vol]
    rw [hvol_T, ← hvol_S]; exact hvol

lemma hexagon_nonconc_step {p : Fin 6 → E2} (hp : IsCCWAll p)
    {M N P : E2} {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hΔ : 0 < cross (N - M) (P - M))
    (hA : p 0 = M - a • (N - M)) (hB : p 1 = M - b • (P - M))
    (hC : p 2 = M + (1 + c) • (N - M) - c • (P - M)) (hD : p 3 = M + (1 + d) • (N - M))
    (hE : p 4 = M + (1 + e) • (P - M)) (hF : p 5 = M - f • (N - M) + (1 + f) • (P - M)) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range p) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range p)) := by
  let u := N - M; let v := P - M
  have hshift2_range : ∀ q : Fin 6 → E2,
      Set.range (fun i : Fin 6 => q ⟨(i.val + 2) % 6, Nat.mod_lt _ (by norm_num)⟩) = Set.range q := by
    intro q; ext x; simp only [mem_range]
    exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨⟨(j.val + 4) % 6, Nat.mod_lt _ (by norm_num)⟩,
      by rwa [show (⟨((j.val + 4) % 6 + 2) % 6, _⟩ : Fin 6) = j from Fin.ext (by dsimp; omega)]⟩⟩
  have hcall_even : ∀ (q : Fin 6 → E2) (O' u' v' : E2) (a' b' c' d' e' f' : ℝ),
      IsCCWAll q → 0 < cross u' v' →
      0 < a' → 0 < b' → 0 < c' → 0 < d' → 0 < e' → 0 < f' →
      min a' (min c' e') ≤ min b' (min d' f') →
      q 0 = O' - a' • u' → q 1 = O' - b' • v' →
      q 2 = O' + (1 + c') • u' - c' • v' → q 3 = O' + (1 + d') • u' →
      q 4 = O' + (1 + e') • v' → q 5 = O' - f' • u' + (1 + f') • v' →
      ∃ T : Finset E2, IsVertexSet 5 T ∧
        convexHull ℝ (Set.range q) ⊆ convexHull ℝ (T : Set E2) ∧
        volume (convexHull ℝ (T : Set E2)) ≤
          ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range q)) := by
    intro q O' u' v' a' b' c' d' e' f' hq hΔ' ha' hb' hc' hd' he' hf' hmin h0 h1 h2 h3 h4 h5
    by_cases h_a : a' ≤ c' ∧ a' ≤ e'
    · have ha_le : a' ≤ min b' (min d' f') := le_trans (le_min le_rfl (le_min h_a.1 h_a.2)) hmin
      exact cdegh_from_coords_nonconc hq hΔ' ha'
        (le_trans ha_le (min_le_left _ _)) h_a.1
        (le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))) h_a.2
        (le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))) h0 h1 h2 h3 h4 h5
    · by_cases h_c : c' ≤ e'
      · have hc_a : c' ≤ a' := by push Not at h_a; by_contra hgt; push Not at hgt; linarith only [h_c, h_a hgt.le, hgt]
        have hc_le : c' ≤ min b' (min d' f') := le_trans (le_min hc_a (le_min le_rfl h_c)) hmin
        rw [← hshift2_range q]
        exact cdegh_from_coords_nonconc (O := O' + u') (u := v' - u') (v := -u') (shift2_isCCWAll hq)
          (show 0 < cross (v' - u') (-u') by unfold cross; simp only [PiLp.sub_apply, PiLp.neg_apply]; unfold cross at hΔ'; linarith)
          hc' (le_trans hc_le (le_trans (min_le_right _ _) (min_le_left _ _))) h_c
          (le_trans hc_le (le_trans (min_le_right _ _) (min_le_right _ _))) hc_a
          (le_trans hc_le (min_le_left _ _))
          (by change q 2 = _; rw [h2]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 3 = _; rw [h3]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 4 = _; rw [h4]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 5 = _; rw [h5]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 0 = _; rw [h0]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 1 = _; rw [h1]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
      · have he_c : e' ≤ c' := le_of_not_ge h_c
        have he_a : e' ≤ a' := by push Not at h_a; by_contra hgt; push Not at hgt; linarith only [h_a (by linarith only [he_c, hgt] : a' ≤ c'), hgt]
        have he_le : e' ≤ min b' (min d' f') := le_trans (le_min he_a (le_min he_c le_rfl)) hmin
        have hrng : Set.range (fun i : Fin 6 => q ⟨((i.val + 2) % 6 + 2) % 6, Nat.mod_lt _ (by norm_num)⟩) = Set.range q := by
          rw [hshift2_range (fun i : Fin 6 => q ⟨(i.val + 2) % 6, Nat.mod_lt _ (by norm_num)⟩), hshift2_range q]
        rw [← hrng]
        exact cdegh_from_coords_nonconc (O := O' + v') (u := -v') (v := u' - v') (shift2_isCCWAll (shift2_isCCWAll hq))
          (show 0 < cross (-v') (u' - v') by unfold cross; simp only [PiLp.sub_apply, PiLp.neg_apply]; unfold cross at hΔ'; linarith)
          he' (le_trans he_le (le_trans (min_le_right _ _) (min_le_right _ _))) he_a
          (le_trans he_le (min_le_left _ _)) he_c
          (le_trans he_le (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by change q 4 = _; rw [h4]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 5 = _; rw [h5]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 0 = _; rw [h0]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 1 = _; rw [h1]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 2 = _; rw [h2]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 3 = _; rw [h3]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
  rcases le_total (min a (min c e)) (min b (min d f)) with hle | hge
  · exact hcall_even p M u v a b c d e f hp hΔ ha hb hc hd he hf hle hA hB hC hD hE hF
  · refine unrefl_result hp ?_
    let O' := mkE (M 0) (-(M 1))
    let u' := mkE (v 0) (-(v 1))
    let v' := mkE (u 0) (-(u 1))
    have hΔ' : 0 < cross u' v' := by
      change 0 < cross (mkE (v 0) (-(v 1))) (mkE (u 0) (-(u 1)))
      unfold cross; simp only [mkE_zero, mkE_one]; unfold cross at hΔ; linarith
    refine hcall_even _ O' u' v' b a f e d c (refl_isCCWAll hp) hΔ' hb ha hf he hd hc (by simpa only [min_comm d f, min_comm c e] using hge) ?_ ?_ ?_ ?_ ?_ ?_
    · change mkE ((p 1) 0) (-((p 1) 1)) = _; rw [hB]; apply extE <;> (dsimp only [O', u', v', u, v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 0) 0) (-((p 0) 1)) = _; rw [hA]; apply extE <;> (dsimp only [O', u', v', u, v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 5) 0) (-((p 5) 1)) = _; rw [hF]; apply extE <;> (dsimp only [O', u', v', u, v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 4) 0) (-((p 4) 1)) = _; rw [hE]; apply extE <;> (dsimp only [O', u', v', u, v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 3) 0) (-((p 3) 1)) = _; rw [hD]; apply extE <;> (dsimp only [O', u', v', u, v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 2) 0) (-((p 2) 1)) = _; rw [hC]; apply extE <;> (dsimp only [O', u', v', u, v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)

lemma hexagon_conc_step {p : Fin 6 → E2} (hp : IsCCWAll p)
    {O u v : E2} {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hΔ : 0 < cross u v)
    (hA : p 0 = O - a • u) (hB : p 1 = O - b • v)
    (hC : p 2 = O + c • u - c • v) (hD : p 3 = O + d • u)
    (hE : p 4 = O + e • v) (hF : p 5 = O - f • u + f • v) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (Set.range p) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range p)) := by
  have hshift2_range : ∀ q : Fin 6 → E2,
      Set.range (fun i : Fin 6 => q ⟨(i.val + 2) % 6, Nat.mod_lt _ (by norm_num)⟩) = Set.range q := by
    intro q; ext x; simp only [mem_range]
    exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨⟨(j.val + 4) % 6, Nat.mod_lt _ (by norm_num)⟩,
      by rwa [show (⟨((j.val + 4) % 6 + 2) % 6, _⟩ : Fin 6) = j from Fin.ext (by dsimp; omega)]⟩⟩
  have hcall_even : ∀ (q : Fin 6 → E2) (O' u' v' : E2) (a' b' c' d' e' f' : ℝ),
      IsCCWAll q → 0 < cross u' v' →
      0 < a' → 0 < b' → 0 < c' → 0 < d' → 0 < e' → 0 < f' →
      min a' (min c' e') ≤ min b' (min d' f') →
      q 0 = O' - a' • u' → q 1 = O' - b' • v' →
      q 2 = O' + c' • u' - c' • v' → q 3 = O' + d' • u' →
      q 4 = O' + e' • v' → q 5 = O' - f' • u' + f' • v' →
      ∃ T : Finset E2, IsVertexSet 5 T ∧
        convexHull ℝ (Set.range q) ⊆ convexHull ℝ (T : Set E2) ∧
        volume (convexHull ℝ (T : Set E2)) ≤
          ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range q)) := by
    intro q O' u' v' a' b' c' d' e' f' hq hΔ' ha' hb' hc' hd' he' hf' hmin h0 h1 h2 h3 h4 h5
    by_cases h_a : a' ≤ c' ∧ a' ≤ e'
    · have ha_le : a' ≤ min b' (min d' f') := le_trans (le_min le_rfl (le_min h_a.1 h_a.2)) hmin
      exact cdegh_from_coords_conc hq hΔ' ha'
        (le_trans ha_le (min_le_left _ _)) h_a.1
        (le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))) h_a.2
        (le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))) h0 h1 h2 h3 h4 h5
    · by_cases h_c : c' ≤ e'
      · have hc_a : c' ≤ a' := by push Not at h_a; by_contra hgt; push Not at hgt; linarith only [h_c, h_a hgt.le, hgt]
        have hc_le : c' ≤ min b' (min d' f') := le_trans (le_min hc_a (le_min le_rfl h_c)) hmin
        rw [← hshift2_range q]
        exact cdegh_from_coords_conc (O := O') (u := v' - u') (v := -u') (shift2_isCCWAll hq)
          (show 0 < cross (v' - u') (-u') by unfold cross; simp only [PiLp.sub_apply, PiLp.neg_apply]; unfold cross at hΔ'; linarith)
          hc' (le_trans hc_le (le_trans (min_le_right _ _) (min_le_left _ _))) h_c
          (le_trans hc_le (le_trans (min_le_right _ _) (min_le_right _ _))) hc_a
          (le_trans hc_le (min_le_left _ _))
          (by change q 2 = _; rw [h2]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 3 = _; rw [h3]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 4 = _; rw [h4]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 5 = _; rw [h5]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 0 = _; rw [h0]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 1 = _; rw [h1]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
      · have he_c : e' ≤ c' := le_of_not_ge h_c
        have he_a : e' ≤ a' := by push Not at h_a; by_contra hgt; push Not at hgt; linarith only [h_a (by linarith only [he_c, hgt] : a' ≤ c'), hgt]
        have he_le : e' ≤ min b' (min d' f') := le_trans (le_min he_a (le_min he_c le_rfl)) hmin
        have hrng : Set.range (fun i : Fin 6 => q ⟨((i.val + 2) % 6 + 2) % 6, Nat.mod_lt _ (by norm_num)⟩) = Set.range q := by
          rw [hshift2_range (fun i : Fin 6 => q ⟨(i.val + 2) % 6, Nat.mod_lt _ (by norm_num)⟩), hshift2_range q]
        rw [← hrng]
        exact cdegh_from_coords_conc (O := O') (u := -v') (v := u' - v') (shift2_isCCWAll (shift2_isCCWAll hq))
          (show 0 < cross (-v') (u' - v') by unfold cross; simp only [PiLp.sub_apply, PiLp.neg_apply]; unfold cross at hΔ'; linarith)
          he' (le_trans he_le (le_trans (min_le_right _ _) (min_le_right _ _))) he_a
          (le_trans he_le (min_le_left _ _)) he_c
          (le_trans he_le (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by change q 4 = _; rw [h4]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 5 = _; rw [h5]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 0 = _; rw [h0]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 1 = _; rw [h1]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 2 = _; rw [h2]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by change q 3 = _; rw [h3]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
  rcases le_total (min a (min c e)) (min b (min d f)) with hle | hge
  · exact hcall_even p O u v a b c d e f hp hΔ ha hb hc hd he hf hle hA hB hC hD hE hF
  · refine unrefl_result hp ?_
    let O' := mkE (O 0) (-(O 1))
    let u' := mkE (v 0) (-(v 1))
    let v' := mkE (u 0) (-(u 1))
    have hΔ' : 0 < cross u' v' := by
      change 0 < cross (mkE (v 0) (-(v 1))) (mkE (u 0) (-(u 1)))
      unfold cross; simp only [mkE_zero, mkE_one]; unfold cross at hΔ; linarith
    refine hcall_even _ O' u' v' b a f e d c (refl_isCCWAll hp) hΔ' hb ha hf he hd hc (by simpa only [min_comm d f, min_comm c e] using hge) ?_ ?_ ?_ ?_ ?_ ?_
    · change mkE ((p 1) 0) (-((p 1) 1)) = _; rw [hB]; apply extE <;> (dsimp only [O', u', v']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 0) 0) (-((p 0) 1)) = _; rw [hA]; apply extE <;> (dsimp only [O', u', v']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 5) 0) (-((p 5) 1)) = _; rw [hF]; apply extE <;> (dsimp only [O', u', v']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 4) 0) (-((p 4) 1)) = _; rw [hE]; apply extE <;> (dsimp only [O', u', v']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 3) 0) (-((p 3) 1)) = _; rw [hD]; apply extE <;> (dsimp only [O', u', v']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)
    · change mkE ((p 2) 0) (-((p 2) 1)) = _; rw [hC]; apply extE <;> (dsimp only [O', u', v']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]; try ring)

lemma seg_intersect_strict {a d b e : E2}
    (h1 : 0 < triDet a b d) (h2 : 0 < triDet a d e)
    (h3 : 0 < triDet a b e) (h4 : 0 < triDet b d e) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧ a + t • (d - a) = b + s • (e - b) := by
  have hden : 0 < triDet a b d + triDet a d e := by linarith
  have hsum : triDet a b d + triDet a d e = triDet a b e + triDet b d e := by
    unfold triDet cross; simp only [PiLp.sub_apply]; ring
  set t := triDet a b e / (triDet a b d + triDet a d e)
  set s := triDet a b d / (triDet a b d + triDet a d e)
  refine ⟨t, s, div_pos h3 hden, (div_lt_one hden).mpr (by linarith),
    div_pos h1 hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, t, s] <;>
    field_simp [hden.ne'] <;> unfold triDet cross <;> simp only [PiLp.sub_apply] <;> ring

set_option maxHeartbeats 400000 in
theorem hexagon_upper (S : Finset E2) (hS : IsVertexSet 6 S) :
    ∃ T : Finset E2, IsVertexSet 5 T ∧
      convexHull ℝ (S : Set E2) ⊆ convexHull ℝ (T : Set E2) ∧
      volume (convexHull ℝ (T : Set E2)) ≤
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (S : Set E2)) := by
  rcases ccw_order_of_isVertexSet (by norm_num) hS with ⟨p, hp_img, hp⟩
  have hrange_S : (S : Set E2) = Set.range p := by rw [← hp_img]; simp [Finset.coe_image]
  rw [hrange_S]
  have hrun_ordered : ∀ (q : Fin 6 → E2), IsCCWAll q →
      ∀ (tM sM tN sN : ℝ), 0 < tM → tM < 1 → 0 < sM → sM < 1 → 0 < tN → tN < 1 → 0 < sN → sN < 1 →
      tM ≤ tN → q 0 + tM • (q 3 - q 0) = q 1 + sM • (q 4 - q 1) →
      q 0 + tN • (q 3 - q 0) = q 2 + sN • (q 5 - q 2) →
      ∃ T : Finset E2, IsVertexSet 5 T ∧
        convexHull ℝ (Set.range q) ⊆ convexHull ℝ (T : Set E2) ∧
        volume (convexHull ℝ (T : Set E2)) ≤
          ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (Set.range q)) := by
    intro q hq tM sM tN sN htM0 htM1 hsM0 hsM1 htN0 htN1 hsN0 hsN1 hMN_le hM_eq hN_eq
    have hP_ex := seg_intersect_strict (a := q 1) (d := q 4) (b := q 2) (e := q 5)
      (hq 1 2 4 (by decide) (by decide)) (hq 1 4 5 (by decide) (by decide))
      (hq 1 2 5 (by decide) (by decide)) (hq 2 4 5 (by decide) (by decide))
    rcases hP_ex with ⟨tP, sP, htP0, htP1, hsP0, hsP1, hP_eq⟩
    set M := q 0 + tM • (q 3 - q 0)
    set N := q 0 + tN • (q 3 - q 0)
    set P := q 1 + tP • (q 4 - q 1)
    have hM_sM : M = q 1 + sM • (q 4 - q 1) := hM_eq
    have hN_sN : N = q 2 + sN • (q 5 - q 2) := hN_eq
    have hP_sP : P = q 2 + sP • (q 5 - q 2) := hP_eq
    have hcr01 : 0 < cross (q 3 - q 0) (q 4 - q 1) := by
      have : cross (q 3 - q 0) (q 4 - q 1) = triDet (q 0) (q 1) (q 3) + triDet (q 0) (q 3) (q 4) := by
        unfold triDet cross; simp only [PiLp.sub_apply]; ring
      rw [this]; exact add_pos (hq 0 1 3 (by decide) (by decide)) (hq 0 3 4 (by decide) (by decide))
    have hcr02 : 0 < cross (q 3 - q 0) (q 5 - q 2) := by
      have : cross (q 3 - q 0) (q 5 - q 2) = triDet (q 0) (q 2) (q 3) + triDet (q 0) (q 3) (q 5) := by
        unfold triDet cross; simp only [PiLp.sub_apply]; ring
      rw [this]; exact add_pos (hq 0 2 3 (by decide) (by decide)) (hq 0 3 5 (by decide) (by decide))
    have hcr12 : 0 < cross (q 4 - q 1) (q 5 - q 2) := by
      have : cross (q 4 - q 1) (q 5 - q 2) = triDet (q 1) (q 2) (q 4) + triDet (q 1) (q 4) (q 5) := by
        unfold triDet cross; simp only [PiLp.sub_apply]; ring
      rw [this]; exact add_pos (hq 1 2 4 (by decide) (by decide)) (hq 1 4 5 (by decide) (by decide))
    by_cases hMN_lt : tM < tN
    · -- A - M - N - D order!
      have ht_d : 0 < tN - tM := by linarith
      have hPN_cr : cross (q 3 - q 0) (P - N) = (tP - sM) * cross (q 3 - q 0) (q 4 - q 1) := by
        have h1 : P - N = (P - M) - (N - M) := by abel
        rw [h1]
        have h2 : P - M = (tP - sM) • (q 4 - q 1) := by
          rw [hM_sM]; dsimp [P]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        have h3 : N - M = (tN - tM) • (q 3 - q 0) := by
          dsimp [M, N]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [h2, h3]; unfold cross; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hPN_cr2 : cross (q 3 - q 0) (P - N) = (sP - sN) * cross (q 3 - q 0) (q 5 - q 2) := by
        have h2 : P - N = (sP - sN) • (q 5 - q 2) := by
          rw [hP_sP, hN_sN]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [h2]; unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hsM_lt_tP : sM < tP := by
        by_contra hle; push Not at hle
        have hle2 : sP ≤ sN := by nlinarith
        have hne : tP ≠ sM := fun e => by
          have hMP : M = P := by rw [hM_sM, ← e]
          have hP_N : sP = sN := by nlinarith
          have hNP : N = P := by rw [hN_sN, ← hP_N, ← hP_sP]
          have : tN = tM := by
            have h0 := hMP.trans hNP.symm
            dsimp [M, N] at h0
            have hsub : (tN - tM) • (q 3 - q 0) = 0 := by
              apply extE <;> simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
              · have := congrArg (fun x : E2 => x 0) h0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
              · have := congrArg (fun x : E2 => x 1) h0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
            have hq30 : q 3 - q 0 ≠ 0 := fun hz => by rw [hz] at hcr01; simp [cross] at hcr01
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hq30)
          linarith
        have hlt_b : 0 < sM - tP := by linarith [lt_of_le_of_ne hle hne]
        have hlt_c : 0 < sN - sP := by nlinarith
        let u := N - M; let v := P - M
        have hΔ_neg : cross u v < 0 := by
          have : cross u v = (tN - tM) * (tP - sM) * cross (q 3 - q 0) (q 4 - q 1) := by
            have h2 : P - M = (tP - sM) • (q 4 - q 1) := by
              rw [hM_sM]; dsimp [P]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
            have h3 : N - M = (tN - tM) • (q 3 - q 0) := by
              dsimp [M, N]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
            dsimp [u, v]; rw [h2, h3]; unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring
          rw [this]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht_d (by linarith only [hlt_b])) hcr01
        set α := sM / (sM - tP)
        set β := sN / (sN - sP)
        have hα : 1 < α := (one_lt_div hlt_b).mpr (by linarith)
        have hβ : 1 < β := (one_lt_div hlt_c).mpr (by linarith)
        have h1_eq : q 1 = M + α • v := by
          dsimp [α, v]; rw [hM_sM]; dsimp [P]
          apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            field_simp [hlt_b.ne'] <;> ring
        have h2_eq : q 2 = M + u + β • (v - u) := by
          dsimp [β, u, v]; rw [hN_sN, hP_sP]
          apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            field_simp [hlt_c.ne'] <;> ring
        have hbad : triDet (q 1) (q 2) N = β * (α - 1) * cross u v := by
          rw [h1_eq, h2_eq, show N = M + u by dsimp [u]; abel]
          unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hgood : 0 < triDet (q 1) (q 2) N := by
          have : triDet (q 1) (q 2) N = (1 - tN) * triDet (q 1) (q 2) (q 0) + tN * triDet (q 1) (q 2) (q 3) := by
            dsimp [N]; rw [show q 0 + tN • (q 3 - q 0) = (1 - tN) • q 0 + tN • q 3 by
              apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)]
            exact triDet_add_lin _ _ _ _ _ _ (by ring)
          rw [this]
          have h012 : 0 < triDet (q 1) (q 2) (q 0) := by rw [triDet_cyclic, triDet_cyclic]; exact hq 0 1 2 (by decide) (by decide)
          have h123 : 0 < triDet (q 1) (q 2) (q 3) := hq 1 2 3 (by decide) (by decide)
          nlinarith
        nlinarith [mul_pos (by linarith : 0 < β) (by linarith : 0 < α - 1)]
      have hsN_lt_sP : sN < sP := by nlinarith
      let u := N - M; let v := P - M
      have hu_eq : u = (tN - tM) • (q 3 - q 0) := by
        apply extE <;> (change _ = _; dsimp only [u, M, N]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hv_eq : v = (tP - sM) • (q 4 - q 1) := by
        apply extE <;> (dsimp only [v]; rw [hM_sM]; dsimp only [P]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hvu_eq : v - u = (sP - sN) • (q 5 - q 2) := by
        apply extE <;> (dsimp only [u, v]; simp only [PiLp.sub_apply]; rw [hP_sP, hN_sN]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hΔ : 0 < cross u v := by
        have hf : cross u v = (tN - tM) * (tP - sM) * cross (q 3 - q 0) (q 4 - q 1) := by
          rw [hu_eq, hv_eq]; unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        rw [hf]; exact mul_pos (mul_pos ht_d (by linarith only [hsM_lt_tP])) hcr01
      set a := tM / (tN - tM); set d := (1 - tN) / (tN - tM)
      set b := sM / (tP - sM); set e := (1 - tP) / (tP - sM)
      set c := sN / (sP - sN); set f := (1 - sP) / (sP - sN)
      have htsM_ne : tP - sM ≠ 0 := by linarith only [hsM_lt_tP]
      have hsPN_ne : sP - sN ≠ 0 := by linarith only [hsN_lt_sP]
      have hA_eq : q 0 = M - a • u := by
        rw [hu_eq, smul_smul, show a * (tN - tM) = tM from div_mul_cancel₀ _ ht_d.ne']; dsimp only [M]; abel
      have hB_eq : q 1 = M - b • v := by
        rw [hv_eq, smul_smul, show b * (tP - sM) = sM from div_mul_cancel₀ _ htsM_ne, hM_sM]; abel
      have hC_eq : q 2 = M + (1 + c) • u - c • v := by
        have hc_eq : M + (1 + c) • u - c • v = N - c • (v - u) := by
          apply extE <;> (dsimp only [u]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [hc_eq, hvu_eq, smul_smul, show c * (sP - sN) = sN from div_mul_cancel₀ _ hsPN_ne, hN_sN]; abel
      have hD_eq : q 3 = M + (1 + d) • u := by
        have hd_mul : (1 + d) * (tN - tM) = 1 - tM := by dsimp only [d]; field_simp [ht_d.ne']; ring
        rw [hu_eq, smul_smul, hd_mul, sub_smul, one_smul]; dsimp only [M]; abel
      have hE_eq : q 4 = M + (1 + e) • v := by
        have he_mul : (1 + e) * (tP - sM) = 1 - sM := by dsimp only [e]; field_simp [htsM_ne]; ring
        rw [hv_eq, smul_smul, he_mul, sub_smul, one_smul, hM_sM]; abel
      have hF_eq : q 5 = M - f • u + (1 + f) • v := by
        have hf_eq : M - f • u + (1 + f) • v = P + f • (v - u) := by
          apply extE <;> (dsimp only [v]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [hf_eq, hvu_eq, smul_smul, show f * (sP - sN) = 1 - sP from div_mul_cancel₀ _ hsPN_ne, hP_sP,
          sub_smul, one_smul]; abel
      exact hexagon_nonconc_step (M := M) (N := N) (P := P) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) hq
        (div_pos htM0 ht_d) (div_pos hsM0 (by linarith only [hsM_lt_tP])) (div_pos hsN0 (by linarith only [hsN_lt_sP]))
        (div_pos (by linarith only [htN1]) ht_d) (div_pos (by linarith only [htP1]) (by linarith only [hsM_lt_tP]))
        (div_pos (by linarith only [hsP1]) (by linarith only [hsN_lt_sP]))
        hΔ hA_eq hB_eq hC_eq hD_eq hE_eq hF_eq
    · -- tN ≤ tM: either concurrent (tN = tM) or tN < tM!
      by_cases hMN_eq : tM = tN
      · have hMN : M = N := by dsimp [M, N]; rw [hMN_eq]
        have hM_sN : M = q 2 + sN • (q 5 - q 2) := hMN.trans hN_sN
        let e0 := q 3 - M; let e1 := q 4 - M; let w0 := q 2 - M
        have he0 : e0 = (1 - tM) • (q 3 - q 0) := by dsimp [e0, M]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        have he1 : e1 = (1 - sM) • (q 4 - q 1) := by dsimp [e1]; rw [hM_sM]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        have hΔ0 : 0 < cross e0 e1 := by
          have hf : cross e0 e1 = (1 - tM) * (1 - sM) * cross (q 3 - q 0) (q 4 - q 1) := by
            rw [he0, he1]; unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring
          rw [hf]; exact mul_pos (mul_pos (by linarith only [htM1]) (by linarith only [hsM1])) hcr01
        set α := cross w0 e1 / cross e0 e1
        set β := -(cross e0 w0 / cross e0 e1)
        have hα : 0 < α := by
          refine div_pos ?_ hΔ0
          have : cross w0 e1 = (1 - sM) * triDet (q 1) (q 2) (q 4) := by
            dsimp [w0, e1]; rw [hM_sM]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this]; exact mul_pos (by linarith) (hq 1 2 4 (by decide) (by decide))
        have hβ : 0 < β := by
          dsimp [β]; rw [← neg_div]; refine div_pos ?_ hΔ0
          have : -cross e0 w0 = (1 - tM) * triDet (q 0) (q 2) (q 3) := by
            dsimp only [w0, e0, M]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this]; exact mul_pos (by linarith only [htM1]) (hq 0 2 3 (by decide) (by decide))
        let u := α • e0; let v := β • e1
        have hΔ : 0 < cross u v := by
          have hf : cross u v = α * β * cross e0 e1 := by
            dsimp only [u, v]; unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring
          rw [hf]; exact mul_pos (mul_pos hα hβ) hΔ0
        have h2_eq : q 2 = M + (1 : ℝ) • u - (1 : ℝ) • v := by
          have hc := cramer2 (w := w0) hΔ0.ne'
          dsimp only [u, v, α, β, w0] at hc ⊢
          apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          · have h0 := congrArg (fun x : E2 => x 0) hc
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0; linarith only [h0]
          · have h1 := congrArg (fun x : E2 => x 1) hc
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1; linarith only [h1]
        set f := (1 - sN) / sN
        have h5_eq : q 5 = M - f • u + f • v := by
          have hq5 : q 5 - M = -f • w0 := by
            dsimp only [f, w0]; rw [hM_sN]; apply extE <;>
              (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hsN0.ne']; ring)
          have hsub : q 5 = M + (q 5 - M) := by abel
          rw [hsub, hq5]
          have hw0 : w0 = u - v := by
            dsimp [w0]; rw [h2_eq]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          rw [hw0]; apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        exact hexagon_conc_step (O := M) (u := u) (v := v)
          (a := tM / (1 - tM) / α) (b := sM / (1 - sM) / β) (c := 1)
          (d := 1 / α) (e := 1 / β) (f := f) hq
          (div_pos (div_pos htM0 (by linarith only [htM1])) hα)
          (div_pos (div_pos hsM0 (by linarith only [hsM1])) hβ)
          zero_lt_one (div_pos zero_lt_one hα) (div_pos zero_lt_one hβ) (div_pos (by linarith only [hsN1]) hsN0)
          hΔ
          (by dsimp only [u]; rw [smul_smul, show tM / (1 - tM) / α * α = tM / (1 - tM) by field_simp [hα.ne'], he0, smul_smul,
                show tM / (1 - tM) * (1 - tM) = tM by field_simp [(show 1 - tM ≠ 0 by linarith only [htM1])]]; dsimp only [M]
              apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by dsimp only [v]; rw [smul_smul, show sM / (1 - sM) / β * β = sM / (1 - sM) by field_simp [hβ.ne'], he1, smul_smul,
                show sM / (1 - sM) * (1 - sM) = sM by field_simp [(show 1 - sM ≠ 0 by linarith only [hsM1])], hM_sM]
              apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          h2_eq
          (by dsimp only [u]; rw [smul_smul, show 1 / α * α = 1 by field_simp [hα.ne'], one_smul]; dsimp only [e0]; abel)
          (by dsimp only [v]; rw [smul_smul, show 1 / β * β = 1 by field_simp [hβ.ne'], one_smul]; dsimp only [e1]; abel)
          h5_eq
      · exact absurd (lt_of_le_of_ne hMN_le hMN_eq) hMN_lt
  have hM0 := seg_intersect_strict (a := p 0) (d := p 3) (b := p 1) (e := p 4)
    (hp 0 1 3 (by decide) (by decide)) (hp 0 3 4 (by decide) (by decide))
    (hp 0 1 4 (by decide) (by decide)) (hp 1 3 4 (by decide) (by decide))
  have hN0 := seg_intersect_strict (a := p 0) (d := p 3) (b := p 2) (e := p 5)
    (hp 0 2 3 (by decide) (by decide)) (hp 0 3 5 (by decide) (by decide))
    (hp 0 2 5 (by decide) (by decide)) (hp 2 3 5 (by decide) (by decide))
  rcases hM0 with ⟨tM, sM, htM0, htM1, hsM0, hsM1, hM_eq⟩
  rcases hN0 with ⟨tN, sN, htN0, htN1, hsN0, hsN1, hN_eq⟩
  rcases le_total tM tN with hle | hge
  · exact hrun_ordered p hp tM sM tN sN htM0 htM1 hsM0 hsM1 htN0 htN1 hsN0 hsN1 hle hM_eq hN_eq
  · have hshift3_rng : Set.range (fun i : Fin 6 => p ⟨(i.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩) = Set.range p := by
      ext x; simp only [mem_range]
      exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨⟨(j.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩,
        by rwa [show (⟨((j.val + 3) % 6 + 3) % 6, _⟩ : Fin 6) = j from Fin.ext (by dsimp; omega)]⟩⟩
    rw [← hshift3_rng]
    exact hrun_ordered _ (shift3_isCCWAll hp) (1 - tM) (1 - sM) (1 - tN) (1 - sN)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by change p 3 + (1 - tM) • (p 0 - p 3) = p 4 + (1 - sM) • (p 1 - p 4)
          have h1 : p 3 + (1 - tM) • (p 0 - p 3) = p 0 + tM • (p 3 - p 0) := by apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          have h2 : p 4 + (1 - sM) • (p 1 - p 4) = p 1 + sM • (p 4 - p 1) := by apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          rw [h1, h2, hM_eq])
      (by change p 3 + (1 - tN) • (p 0 - p 3) = p 5 + (1 - sN) • (p 2 - p 5)
          have h1 : p 3 + (1 - tN) • (p 0 - p 3) = p 0 + tN • (p 3 - p 0) := by apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          have h2 : p 5 + (1 - sN) • (p 2 - p 5) = p 2 + sN • (p 5 - p 2) := by apply extE <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          rw [h1, h2, hN_eq])


/-! ### Module S4 -/

/-! ## Section 4: Regular n-gons and refutation of Conjecture 2.2 -/

noncomputable def regV (n : ℕ) (k : Fin n) : E2 :=
  mkE (Real.cos (2 * Real.pi * (k.val : ℝ) / n)) (Real.sin (2 * Real.pi * (k.val : ℝ) / n))

lemma regularNGon_eq_image (n : ℕ) : regularNGon n = Finset.univ.image (regV n) := rfl

lemma triDet_regV (n : ℕ) (a b c : Fin n) :
    triDet (regV n a) (regV n b) (regV n c) =
      4 * Real.sin (Real.pi * ((b.val : ℝ) - a.val) / n) *
        Real.sin (Real.pi * ((c.val : ℝ) - b.val) / n) *
        Real.sin (Real.pi * ((c.val : ℝ) - a.val) / n) := by
  set α := Real.pi * (a.val : ℝ) / n
  set β := Real.pi * (b.val : ℝ) / n
  set γ := Real.pi * (c.val : ℝ) / n
  have h1 : 2 * Real.pi * (a.val : ℝ) / n = 2 * α := by dsimp [α]; ring
  have h2 : 2 * Real.pi * (b.val : ℝ) / n = 2 * β := by dsimp [β]; ring
  have h3 : 2 * Real.pi * (c.val : ℝ) / n = 2 * γ := by dsimp [γ]; ring
  have hba : Real.pi * ((b.val : ℝ) - a.val) / n = β - α := by dsimp [α, β]; ring
  have hcb : Real.pi * ((c.val : ℝ) - b.val) / n = γ - β := by dsimp [β, γ]; ring
  have hca : Real.pi * ((c.val : ℝ) - a.val) / n = γ - α := by dsimp [α, γ]; ring
  dsimp [regV]; rw [h1, h2, h3, hba, hcb, hca, triDet_eq_cross]
  simp only [cross_mkE]
  have hs1 : Real.cos (2 * α) * Real.sin (2 * β) - Real.sin (2 * α) * Real.cos (2 * β) =
      Real.sin (2 * (β - α)) := by rw [show 2 * (β - α) = 2 * β - 2 * α by ring, Real.sin_sub]; ring
  have hs2 : Real.cos (2 * β) * Real.sin (2 * γ) - Real.sin (2 * β) * Real.cos (2 * γ) =
      Real.sin (2 * (γ - β)) := by rw [show 2 * (γ - β) = 2 * γ - 2 * β by ring, Real.sin_sub]; ring
  have hs3 : Real.cos (2 * γ) * Real.sin (2 * α) - Real.sin (2 * γ) * Real.cos (2 * α) =
      -Real.sin (2 * (γ - α)) := by
    rw [show 2 * (γ - α) = 2 * γ - 2 * α by ring, Real.sin_sub]; ring
  rw [hs1, hs2, hs3]
  have hd : ∀ x : ℝ, Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul
  rw [hd (β - α), hd (γ - β), hd (γ - α),
    show γ - α = (γ - β) + (β - α) by ring, Real.sin_add, Real.cos_add]
  have hc1 := Real.sin_sq_add_cos_sq (β - α)
  have hc2 := Real.sin_sq_add_cos_sq (γ - β)
  linear_combination -2 * Real.sin (β - α) * Real.cos (β - α) * hc2 - 2 * Real.sin (γ - β) * Real.cos (γ - β) * hc1

lemma regV_isCCWAll {n : ℕ} (hn : 3 ≤ n) : IsCCWAll (regV n) := by
  intro a b c hab hbc
  rw [triDet_regV]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi := Real.pi_pos
  have hab' : (a.val : ℝ) < b.val := by exact_mod_cast hab
  have hbc' : (b.val : ℝ) < c.val := by exact_mod_cast hbc
  have hc' : (c.val : ℝ) < n := by exact_mod_cast c.isLt
  have ha' : (0 : ℝ) ≤ a.val := by exact_mod_cast Nat.zero_le _
  have hs1 : 0 < Real.sin (Real.pi * ((b.val : ℝ) - a.val) / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (by linarith)) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  have hs2 : 0 < Real.sin (Real.pi * ((c.val : ℝ) - b.val) / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (by linarith)) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  have hs3 : 0 < Real.sin (Real.pi * ((c.val : ℝ) - a.val) / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (by linarith)) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  positivity

lemma regularNGon_isVertexSet {n : ℕ} (hn : 3 ≤ n) : IsVertexSet n (regularNGon n) :=
  isCCWAll_isVertexSet hn (regV_isCCWAll hn)

lemma shoelace_regV {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin n, cross (regV n i) (regV n ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
      (n : ℝ) * Real.sin (2 * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ i : Fin n,
      cross (regV n i) (regV n ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
        Real.sin (2 * Real.pi / n) := by
    intro i; dsimp [regV]
    have hsub : Real.cos (2 * Real.pi * (i.val : ℝ) / n) *
          Real.sin (2 * Real.pi * (((i.val + 1) % n : ℕ) : ℝ) / n) -
        Real.sin (2 * Real.pi * (i.val : ℝ) / n) *
          Real.cos (2 * Real.pi * (((i.val + 1) % n : ℕ) : ℝ) / n) =
        Real.sin (2 * Real.pi * (((i.val + 1) % n : ℕ) : ℝ) / n - 2 * Real.pi * (i.val : ℝ) / n) := by
      rw [Real.sin_sub]; ring
    rw [hsub]
    by_cases hw : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hw]; congr 1; push_cast; ring
    · have hi : i.val = n - 1 := by omega
      rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, zero_sub]
      rw [show -(2 * Real.pi * (i.val : ℝ) / n) = 2 * Real.pi / n - 2 * Real.pi by
        rw [hi, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']; ring]
      exact Real.sin_sub_two_pi _
  simp [hterm]

lemma regularNGon_ext {n : ℕ} (hn : 5 ≤ n) :
    IsVertexSet n (regularNGon n) ∧
      ∃ T : Finset E2, IsVertexSet (n - 1) T ∧
        convexHull ℝ (regularNGon n : Set E2) ⊆ convexHull ℝ (T : Set E2) ∧
        volume (convexHull ℝ (T : Set E2)) =
          ENNReal.ofReal (regularBound n) * volume (convexHull ℝ (regularNGon n : Set E2)) := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi := Real.pi_pos
  have h2pn_pos : 0 < 2 * Real.pi / n := div_pos (by linarith) hn_pos
  have h2pn_lt : 2 * Real.pi / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hc2 : 0 < Real.cos (2 * Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2pn_lt⟩
  have hpn_pos : 0 < Real.pi / n := div_pos hpi hn_pos
  have hpn_lt : Real.pi / n < Real.pi / 2 := by rw [mul_div_assoc] at h2pn_lt; linarith only [hpn_pos, h2pn_lt]
  have hc1 : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpn_lt⟩
  set t := 1 / (2 * Real.cos (2 * Real.pi / n))
  have ht : 0 < t := by positivity
  set v0 := regV n ⟨0, by omega⟩
  set v1 := regV n ⟨1, by omega⟩
  set vnm1 := regV n ⟨n - 1, by omega⟩
  set vnm2 := regV n ⟨n - 2, by omega⟩
  set P : E2 := v0 + t • (v0 - v1)
  have hP_sym : P = vnm1 + t • (vnm1 - vnm2) := by
    set θ := 2 * Real.pi / n
    have hv0 : v0 = mkE 1 0 := by dsimp [v0, regV]; simp
    have hv1 : v1 = mkE (Real.cos θ) (Real.sin θ) := by
      dsimp [v1, regV, θ]; simp [Nat.cast_one]
    have hvnm1 : vnm1 = mkE (Real.cos θ) (-Real.sin θ) := by
      dsimp [vnm1, regV, θ]
      have ha : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n = 2 * Real.pi - θ := by
        dsimp [θ]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']
      rw [ha, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    have hvnm2 : vnm2 = mkE (Real.cos (2 * θ)) (-Real.sin (2 * θ)) := by
      dsimp [vnm2, regV, θ]
      have ha : 2 * Real.pi * ((n - 2 : ℕ) : ℝ) / n = 2 * Real.pi - 2 * θ := by
        dsimp [θ]; rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; field_simp [hn_pos.ne']
      rw [ha, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    have hct : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hst : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    dsimp [P, t]; rw [hv0, hv1, hvnm1, hvnm2]
    apply extE <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]
    · change 1 + 1 / (2 * Real.cos θ) * (1 - Real.cos θ) =
        Real.cos θ + 1 / (2 * Real.cos θ) * (Real.cos θ - Real.cos (2 * θ))
      rw [hct]; field_simp [hc2.ne']; ring
    · change 0 + 1 / (2 * Real.cos θ) * (0 - Real.sin θ) =
        -Real.sin θ + 1 / (2 * Real.cos θ) * (-Real.sin θ - -Real.sin (2 * θ))
      rw [hst]; field_simp [hc2.ne']; ring
  -- Order the (n - 1) vertices as ![P, v 1, v 2, ..., v (n - 2)]
  let q : Fin (n - 1) → E2 := fun i => if i.val = 0 then P else regV n ⟨i.val, by omega⟩
  have hq_ccw : IsCCWAll q := by
    refine isCCWAll_of_edges (by omega) ?_
    intro i j h1 h2
    have hne_nm1 : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ n - 2 →
        0 < triDet P (regV n ⟨1, by omega⟩) (regV n k) ∨ k.val = 1 := by
      intro k hk1 hk2
      by_cases he : k.val = 1
      · exact Or.inr he
      · refine Or.inl ?_
        have : triDet P v1 (regV n k) = (1 + t) * triDet v0 v1 (regV n k) := by
          dsimp [P]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]
        exact mul_pos (by linarith) (regV_isCCWAll hn3 ⟨0, by omega⟩ ⟨1, by omega⟩ k
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))
    by_cases hi0 : i.val = 0
    · have hj_ne0 : j.val ≠ 0 := fun e => h1 (Fin.ext (by omega))
      have hj_ne1 : j.val ≠ 1 := by
        intro e; apply h2; rw [e, hi0]; simp [Nat.mod_eq_of_lt (show 1 < n - 1 by omega)]
      have hqi : q i = P := by dsimp [q]; rw [if_pos hi0]
      have hqi1 : q ⟨(i.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ = v1 := by
        dsimp [q, v1]; rw [if_neg (by rw [hi0, Nat.mod_eq_of_lt (show 0 + 1 < n - 1 by omega)]; omega)]; congr 1; apply Fin.ext; dsimp; rw [hi0, Nat.mod_eq_of_lt (show 0 + 1 < n - 1 by omega)]
      have hqj : q j = regV n ⟨j.val, by omega⟩ := by dsimp [q]; rw [if_neg hj_ne0]
      rw [hqi, hqi1, hqj]
      have hj_lt : j.val < n - 1 := j.isLt
      have hj_pos : 1 ≤ j.val := by omega
      have hj_le : j.val ≤ n - 2 := by omega
      rcases hne_nm1 ⟨j.val, by omega⟩ hj_pos hj_le with h | h
      · exact h
      · exact absurd h hj_ne1
    · by_cases hil : i.val = n - 2
      · have hj_ne0 : j.val ≠ 0 := fun e => by
          apply h2; rw [e, hil]; rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
        have hj_nel : j.val ≠ n - 2 := fun e => h1 (Fin.ext (by omega))
        have hqi : q i = vnm2 := by dsimp [q, vnm2]; rw [if_neg hi0]; congr 1; apply Fin.ext; exact hil
        have hqi1 : q ⟨(i.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ = P := by
          dsimp [q]; rw [if_pos (by rw [hil]; rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self])]
        have hqj : q j = regV n ⟨j.val, by omega⟩ := by dsimp [q]; rw [if_neg hj_ne0]
        rw [hqi, hqi1, hqj]
        have : triDet vnm2 P (regV n ⟨j.val, by omega⟩) =
            (1 + t) * triDet vnm2 vnm1 (regV n ⟨j.val, by omega⟩) := by
          rw [hP_sym]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]
        refine mul_pos (by linarith) ?_
        rw [triDet_cyclic, triDet_cyclic]
        exact regV_isCCWAll hn3 ⟨j.val, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      · -- Interior edge i → i + 1 (1 ≤ i ≤ n - 3)
        have hi1_lt : i.val + 1 < n - 1 := by omega
        have hqi : q i = regV n ⟨i.val, by omega⟩ := by dsimp [q]; rw [if_neg hi0]
        have hqi1 : q ⟨(i.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ = regV n ⟨i.val + 1, by omega⟩ := by
          dsimp [q]; rw [if_neg (by rw [Nat.mod_eq_of_lt hi1_lt]; omega)]
          congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hi1_lt
        rw [hqi, hqi1]
        by_cases hj0 : j.val = 0
        · rw [show q j = P by dsimp [q]; rw [if_pos hj0]]
          -- Split at 2 * i ≤ n!
          set θ := 2 * Real.pi / n
          by_cases hhalf : 2 * i.val ≤ n
          · have : triDet (regV n ⟨i.val, by omega⟩) (regV n ⟨i.val + 1, by omega⟩) P =
                triDet (regV n ⟨i.val, by omega⟩) (regV n ⟨i.val + 1, by omega⟩) v0 +
                t * cross (regV n ⟨i.val + 1, by omega⟩ - regV n ⟨i.val, by omega⟩) (v0 - v1) := by
              dsimp [P]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [this]
            have hbase : 0 < triDet (regV n ⟨i.val, by omega⟩) (regV n ⟨i.val + 1, by omega⟩) v0 := by
              rw [triDet_cyclic, triDet_cyclic]
              exact regV_isCCWAll hn3 ⟨0, by omega⟩ ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
                (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
            have hcr_nn : 0 ≤ cross (regV n ⟨i.val + 1, by omega⟩ - regV n ⟨i.val, by omega⟩) (v0 - v1) := by
              have hcval : cross (regV n ⟨i.val + 1, by omega⟩ - regV n ⟨i.val, by omega⟩) (v0 - v1) =
                  (2 * Real.sin (θ / 2)) ^ 2 * Real.sin (i.val * θ) := by
                dsimp [regV, v0, v1, θ]
                unfold cross; simp only [PiLp.sub_apply, mkE_zero, mkE_one]
                have hi_a : 2 * Real.pi * (i.val : ℝ) / n = i.val * (2 * Real.pi / n) := by ring
                have hi1_a : 2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / n = (i.val + 1) * (2 * Real.pi / n) := by push_cast; ring
                have h1_a : 2 * Real.pi * ((1 : ℕ) : ℝ) / n = 2 * Real.pi / n := by simp
                have h0_a : 2 * Real.pi * ((0 : ℕ) : ℝ) / n = 0 := by simp
                rw [hi_a, hi1_a, h1_a, h0_a, Real.cos_zero, Real.sin_zero]
                have hd1 : Real.cos ((i.val + 1) * (2 * Real.pi / n)) - Real.cos (i.val * (2 * Real.pi / n)) =
                    -2 * Real.sin (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) * Real.sin ((2 * Real.pi / n) / 2) := by
                  rw [show (i.val + 1) * (2 * Real.pi / n) = (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) + (2 * Real.pi / n) / 2 by ring,
                    show i.val * (2 * Real.pi / n) = (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) - (2 * Real.pi / n) / 2 by ring,
                    Real.cos_add, Real.cos_sub]; ring
                have hd2 : Real.sin ((i.val + 1) * (2 * Real.pi / n)) - Real.sin (i.val * (2 * Real.pi / n)) =
                    2 * Real.cos (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) * Real.sin ((2 * Real.pi / n) / 2) := by
                  rw [show (i.val + 1) * (2 * Real.pi / n) = (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) + (2 * Real.pi / n) / 2 by ring,
                    show i.val * (2 * Real.pi / n) = (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) - (2 * Real.pi / n) / 2 by ring,
                    Real.sin_add, Real.sin_sub]; ring
                have hd3 : 1 - Real.cos (2 * Real.pi / n) = 2 * Real.sin ((2 * Real.pi / n) / 2) ^ 2 := by
                  have h1 := Real.cos_two_mul ((2 * Real.pi / n) / 2)
                  rw [show 2 * ((2 * Real.pi / n) / 2) = 2 * Real.pi / n by ring] at h1
                  have h2 := Real.sin_sq_add_cos_sq ((2 * Real.pi / n) / 2)
                  linarith only [h1, h2]
                have hd4 : Real.sin (2 * Real.pi / n) = 2 * Real.sin ((2 * Real.pi / n) / 2) * Real.cos ((2 * Real.pi / n) / 2) := by
                  have h := Real.sin_two_mul ((2 * Real.pi / n) / 2)
                  rwa [show 2 * ((2 * Real.pi / n) / 2) = 2 * Real.pi / n by ring] at h
                rw [hd1, hd2, hd3, hd4]
                have := Real.sin_sub (i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2) ((2 * Real.pi / n) / 2)
                rw [show i.val * (2 * Real.pi / n) + (2 * Real.pi / n) / 2 - (2 * Real.pi / n) / 2 = i.val * (2 * Real.pi / n) by ring] at this
                linear_combination 4 * Real.sin ((2 * Real.pi / n) / 2) ^ 2 * (-this)
              rw [hcval]
              refine mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
              · positivity
              · dsimp [θ]
                have h2i : (2 * i.val : ℝ) ≤ n := by exact_mod_cast hhalf
                rw [show (i.val : ℝ) * (2 * Real.pi / n) = (2 * i.val) * Real.pi / n by ring,
                  div_le_iff₀ hn_pos]; nlinarith only [h2i, hpi]
            nlinarith only [hbase, ht, hcr_nn]
          · have : triDet (regV n ⟨i.val, by omega⟩) (regV n ⟨i.val + 1, by omega⟩) P =
                triDet (regV n ⟨i.val, by omega⟩) (regV n ⟨i.val + 1, by omega⟩) vnm1 +
                t * cross (regV n ⟨i.val + 1, by omega⟩ - regV n ⟨i.val, by omega⟩) (vnm1 - vnm2) := by
              rw [hP_sym]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [this]
            have hbase : 0 < triDet (regV n ⟨i.val, by omega⟩) (regV n ⟨i.val + 1, by omega⟩) vnm1 :=
              regV_isCCWAll hn3 ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨n - 1, by omega⟩
                (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
            have hcr_nn : 0 ≤ cross (regV n ⟨i.val + 1, by omega⟩ - regV n ⟨i.val, by omega⟩) (vnm1 - vnm2) := by
              have hcval : cross (regV n ⟨i.val + 1, by omega⟩ - regV n ⟨i.val, by omega⟩) (vnm1 - vnm2) =
                  (2 * Real.sin (θ / 2)) ^ 2 * Real.sin ((n - 2 - i.val : ℕ) * θ) := by
                dsimp [regV, vnm1, vnm2, θ]
                unfold cross; simp only [PiLp.sub_apply, mkE_zero, mkE_one]
                have ha1 : 2 * Real.pi * (i.val : ℝ) / n = i.val * (2 * Real.pi / n) := by ring
                have ha2 : 2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / n = (i.val + 1) * (2 * Real.pi / n) := by push_cast; ring
                have ha3 : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n = (n - 1 : ℕ) * (2 * Real.pi / n) := by ring
                have ha4 : 2 * Real.pi * ((n - 2 : ℕ) : ℝ) / n = (n - 2 : ℕ) * (2 * Real.pi / n) := by ring
                have hdiff_cos : ∀ k : ℕ, Real.cos ((k + 1 : ℝ) * θ) - Real.cos ((k : ℝ) * θ) =
                    -2 * Real.sin ((k : ℝ) * θ + θ / 2) * Real.sin (θ / 2) := fun k => by
                  rw [show (k + 1 : ℝ) * θ = ((k : ℝ) * θ + θ / 2) + θ / 2 by ring,
                    show (k : ℝ) * θ = ((k : ℝ) * θ + θ / 2) - θ / 2 by ring,
                    Real.cos_add, Real.cos_sub]; ring
                have hdiff_sin : ∀ k : ℕ, Real.sin ((k + 1 : ℝ) * θ) - Real.sin ((k : ℝ) * θ) =
                    2 * Real.cos ((k : ℝ) * θ + θ / 2) * Real.sin (θ / 2) := fun k => by
                  rw [show (k + 1 : ℝ) * θ = ((k : ℝ) * θ + θ / 2) + θ / 2 by ring,
                    show (k : ℝ) * θ = ((k : ℝ) * θ + θ / 2) - θ / 2 by ring,
                    Real.sin_add, Real.sin_sub]; ring
                have hcast0 : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
                rw [ha1, ha2, ha3, ha4, hcast0]
                -- Fix (n-2)+1 = n-1 cast
                rw [hdiff_cos i.val, hdiff_sin i.val, hdiff_cos (n - 2), hdiff_sin (n - 2)]
                have hss := Real.sin_sub (((n - 2 : ℕ) : ℝ) * θ + θ / 2) ((i.val : ℝ) * θ + θ / 2)
                rw [show ((n - 2 : ℕ) : ℝ) * θ + θ / 2 - ((i.val : ℝ) * θ + θ / 2) =
                    ((n - 2 - i.val : ℕ) : ℝ) * θ by rw [Nat.cast_sub (by omega : i.val ≤ n - 2)]; ring] at hss
                -- Check sign! sin(B - A) = sin B cos A - cos B sin A; our expr is 4 sin²(θ/2) * (cos B sin A - sin B cos A)?
                -- Wait: we computed (v_{i+1}-v_i) x (v_{n-1}-v_{n-2}) = -2 sin A s * 2 cos B s - 2 cos A s * (-2 sin B s) = 4 s² (sin B cos A - cos B sin A) = 4 s² sin(B - A)!
                linear_combination 4 * Real.sin (θ / 2) ^ 2 * (-hss)
              rw [hcval]
              refine mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
              · positivity
              · dsimp [θ]
                have : (2 * ((n - 2 - i.val : ℕ) : ℝ)) ≤ n := by
                  have hlt : 2 * (n - 2 - i.val) ≤ n := by omega
                  exact_mod_cast hlt
                rw [show ((n - 2 - i.val : ℕ) : ℝ) * (2 * Real.pi / n) = (2 * ((n - 2 - i.val : ℕ) : ℝ)) * Real.pi / n by ring,
                  div_le_iff₀ hn_pos]; nlinarith only [this, hpi]
            nlinarith only [hbase, ht, hcr_nn]
        · rw [show q j = regV n ⟨j.val, by omega⟩ by dsimp [q]; rw [if_neg hj0]]
          have hj_ne1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ :=
            fun e => h1 (Fin.ext (by have := congrArg Fin.val e; exact this))
          have hj_ne2 : (⟨j.val, by omega⟩ : Fin n).val ≠ (i.val + 1) % n :=
            fun e => h2 (by
              have hi_lt : i.val + 1 < n := by omega
              rw [Nat.mod_eq_of_lt hi_lt] at e
              dsimp at e ⊢; exact e.trans (Nat.mod_eq_of_lt hi1_lt).symm)
          have h1_eq : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega : i.val + 1 < n)).symm
          rw [h1_eq]
          exact isCCWAll_edge_pos hn3 (regV_isCCWAll hn3) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hj_ne1 hj_ne2
  let T : Finset E2 := Finset.univ.image q
  refine ⟨regularNGon_isVertexSet hn3, T, isCCWAll_isVertexSet (by omega) hq_ccw, ?_, ?_⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    have hmem_T : ∀ j : Fin (n - 1), q j ∈ convexHull ℝ (T : Set E2) := fun j =>
      subset_convexHull ℝ _ (Finset.mem_image_of_mem q (Finset.mem_univ j))
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      exact convexHull_mono (by
        rintro y (rfl | rfl)
        · exact Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by dsimp [q, v1]⟩
        · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
        (mem_convexHull_ext ht.le rfl)
    · by_cases hkl : k.val = n - 1
      · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hkl]
        exact convexHull_mono (by
          rintro y (rfl | rfl)
          · exact Finset.mem_image.mpr ⟨⟨n - 2, by omega⟩, Finset.mem_univ _,
              by dsimp [q, vnm2]; rw [if_neg (by omega)]⟩
          · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by dsimp [q]⟩)
          (mem_convexHull_ext ht.le hP_sym)
      · have : regV n k = q ⟨k.val, by omega⟩ := by dsimp [q]; rw [if_neg hk0]
        change regV n k ∈ convexHull ℝ (T : Set E2); rw [this]; exact hmem_T _
  · rw [show (T : Set E2) = Set.range q by simp [T, Finset.coe_image],
      show (regularNGon n : Set E2) = Set.range (regV n) by simp [regularNGon_eq_image, Finset.coe_image],
      volume_ccw_polygon hn3 (regV_isCCWAll hn3), volume_ccw_polygon (by omega) hq_ccw,
      ← ENNReal.ofReal_mul (by
        dsimp [regularBound, OMA.S_arxiv_2108_00326_c2.regularBound]
        have : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hpn_pos hpn_lt
        have : 0 < Real.tan (2 * Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two h2pn_pos h2pn_lt
        positivity)]
    congr 1
    rw [shoelace_regV hn3]
    have hq_sum : ∑ i : Fin (n - 1), cross (q i) (q ⟨(i.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) =
        (n : ℝ) * Real.sin (2 * Real.pi / n) + triDet vnm1 P v0 := by
      have hreg := shoelace_regV hn3
      -- Telescoping difference: only terms replacing (v_{n-2}→v_{n-1}→v_0→v_1) with (v_{n-2}→P→v_1) change!
      have htri_eq : cross vnm2 P + cross P v1 - (cross vnm2 vnm1 + cross vnm1 v0 + cross v0 v1) =
          triDet vnm1 P v0 := by
        have h1 : cross vnm2 P = cross vnm2 vnm1 + t * cross vnm2 (vnm1 - vnm2) := by
          rw [hP_sym]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h2 : cross P v1 = cross v0 v1 + t * cross (v0 - v1) v1 := by
          dsimp [P]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h3 : cross vnm2 (vnm1 - vnm2) = cross vnm2 vnm1 := by unfold cross; simp only [PiLp.sub_apply]; ring
        have h4 : cross (v0 - v1) v1 = cross v0 v1 := by unfold cross; simp only [PiLp.sub_apply]; ring
        have h5 : triDet vnm1 P v0 = cross vnm1 P + cross P v0 + cross v0 vnm1 := triDet_eq_cross vnm1 P v0
        have h6 : cross vnm1 P = t * cross vnm1 (vnm1 - vnm2) := by
          rw [hP_sym]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h7 : cross P v0 = t * cross (v0 - v1) v0 := by
          dsimp [P]; unfold cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h8 : cross vnm1 (vnm1 - vnm2) = cross vnm2 vnm1 := by unfold cross; simp only [PiLp.sub_apply]; ring
        have h9 : cross (v0 - v1) v0 = cross v0 v1 := by unfold cross; simp only [PiLp.sub_apply]; ring
        have h10 : cross v0 vnm1 = -cross vnm1 v0 := cross_anti v0 vnm1
        rw [h3] at h1; rw [h4] at h2; rw [h8] at h6; rw [h9] at h7
        linarith only [h1, h2, h5, h6, h7, h10]
      rw [← hreg]
      have hmid_q : ∑ i : Fin (n - 1), cross (q i) (q ⟨(i.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) =
          cross P v1 + (∑ i ∈ Finset.range (n - 3),
            if h : i + 2 < n then cross (regV n ⟨i + 1, by omega⟩) (regV n ⟨i + 2, h⟩) else 0) + cross vnm2 P := by
        have hsum_r : ∑ i : Fin (n - 1), cross (q i) (q ⟨(i.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) =
            ∑ i ∈ Finset.range (n - 1), (if h : i < n - 1 then
              cross (q ⟨i, h⟩) (q ⟨(i + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
        let fq : ℕ → ℝ := fun i => if h : i < n - 1 then
          cross (q ⟨i, h⟩) (q ⟨(i + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) else 0
        have hsplit : ∑ i ∈ Finset.range (n - 1), fq i =
            fq 0 + (∑ i ∈ Finset.range (n - 3), fq (i + 1)) + fq (n - 2) := by
          have : n - 1 = (n - 3 + 1) + 1 := by omega
          conv_lhs => rw [this, Finset.sum_range_succ, Finset.sum_range_succ']
          rw [show n - 3 + 1 = n - 2 by omega]; ring
        have hlast : fq (n - 2) = cross vnm2 P := by
          dsimp only [fq]; rw [dif_pos (by omega)]; congr 1
          · dsimp [q, vnm2]; rw [if_neg (by omega)]
          · dsimp [q]; rw [if_pos (by rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self])]
        have hfirst : fq 0 = cross P v1 := by
          dsimp only [fq]; rw [dif_pos (by omega)]
          have h0 : q ⟨0, by omega⟩ = P := by dsimp [q]
          have h1 : q ⟨(0 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ = v1 := by
            have hm1 : (0 + 1) % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega)
            dsimp [q, v1]; rw [if_neg (by rw [hm1]; omega)]; congr 1; apply Fin.ext; exact hm1
          rw [h0, h1]
        have hmid : ∑ i ∈ Finset.range (n - 3), fq (i + 1) =
            ∑ i ∈ Finset.range (n - 3), (if h : i + 2 < n then cross (regV n ⟨i + 1, by omega⟩) (regV n ⟨i + 2, h⟩) else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt : i < n - 3 := Finset.mem_range.mp hi
            dsimp only [fq]; rw [dif_pos (by omega), dif_pos (by omega)]
            have h0 : q ⟨i + 1, by omega⟩ = regV n ⟨i + 1, by omega⟩ := by dsimp [q]
            have h1 : q ⟨(i + 1 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ = regV n ⟨i + 2, by omega⟩ := by
              have hm2 : (i + 1 + 1) % (n - 1) = i + 2 := Nat.mod_eq_of_lt (by omega)
              dsimp [q]; rw [if_neg (by omega)]; congr 1; apply Fin.ext; exact hm2
            rw [h0, h1]
        exact hsum_r.trans (by rw [show (∑ i ∈ Finset.range (n - 1), if h : i < n - 1 then cross (q ⟨i, h⟩) (q ⟨(i + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) else 0) = ∑ i ∈ Finset.range (n - 1), fq i from rfl, hsplit, hlast, hfirst, hmid])
      have hmid_v : ∑ i : Fin n, cross (regV n i) (regV n ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
          cross v0 v1 + (∑ i ∈ Finset.range (n - 3),
            if h : i + 2 < n then cross (regV n ⟨i + 1, by omega⟩) (regV n ⟨i + 2, h⟩) else 0) +
          cross vnm2 vnm1 + cross vnm1 v0 := by
        have hsum_r : ∑ i : Fin n, cross (regV n i) (regV n ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
            ∑ i ∈ Finset.range n, (if h : i < n then
              cross (regV n ⟨i, h⟩) (regV n ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩) else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
        let fv : ℕ → ℝ := fun i => if h : i < n then
          cross (regV n ⟨i, h⟩) (regV n ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩) else 0
        have hsplit : ∑ i ∈ Finset.range n, fv i =
            fv 0 + (∑ i ∈ Finset.range (n - 3), fv (i + 1)) + fv (n - 2) + fv (n - 1) := by
          have : n = ((n - 3 + 1) + 1) + 1 := by omega
          conv_lhs => rw [this, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
          rw [show n - 3 + 1 + 1 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega]; ring
        have hlast1 : fv (n - 1) = cross vnm1 v0 := by
          dsimp only [fv]; rw [dif_pos (by omega)]; congr 1
          · congr 1; apply Fin.ext; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        have hlast2 : fv (n - 2) = cross vnm2 vnm1 := by
          dsimp only [fv]; rw [dif_pos (by omega)]; congr 1
          · congr 1; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega : n - 2 + 1 < n)]; omega
        have hfirst : fv 0 = cross v0 v1 := by
          dsimp only [fv]; rw [dif_pos (by omega)]; congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
        have hmid : ∑ i ∈ Finset.range (n - 3), fv (i + 1) =
            ∑ i ∈ Finset.range (n - 3), (if h : i + 2 < n then cross (regV n ⟨i + 1, by omega⟩) (regV n ⟨i + 2, h⟩) else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt : i < n - 3 := Finset.mem_range.mp hi
            dsimp only [fv]; rw [dif_pos (by omega), dif_pos (by omega)]; congr 2; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
        exact hsum_r.trans (by rw [show (∑ i ∈ Finset.range n, if h : i < n then cross (regV n ⟨i, h⟩) (regV n ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩) else 0) = ∑ i ∈ Finset.range n, fv i from rfl, hsplit, hlast1, hlast2, hfirst, hmid])
      linarith
    rw [hq_sum]
    have htri_val : triDet vnm1 P v0 =
        2 * Real.sin (Real.pi / n) ^ 2 * Real.tan (2 * Real.pi / n) := by
      set θ := 2 * Real.pi / n
      have hv0 : v0 = mkE 1 0 := by dsimp [v0, regV]; simp
      have hv1 : v1 = mkE (Real.cos θ) (Real.sin θ) := by
        dsimp [v1, regV, θ]; simp [Nat.cast_one]
      have hvnm1 : vnm1 = mkE (Real.cos θ) (-Real.sin θ) := by
        dsimp [vnm1, regV, θ]
        rw [show 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n = 2 * Real.pi - θ by
          dsimp [θ]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']; try ring,
          Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      dsimp [P, t]; rw [hv0, hv1, hvnm1]
      unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]
      rw [Real.tan_eq_sin_div_cos]
      have h1c : 1 - Real.cos θ = 2 * Real.sin (Real.pi / n) ^ 2 := by
        have h1 := Real.cos_two_mul (Real.pi / n)
        rw [show 2 * (Real.pi / n) = θ by dsimp [θ]; ring] at h1
        have h2 := Real.sin_sq_add_cos_sq (Real.pi / n); linarith only [h1, h2]
      have hring : (1 + 1 / (2 * Real.cos θ) * (1 - Real.cos θ) - Real.cos θ) * (0 - -Real.sin θ) -
          (-(1 / (2 * Real.cos θ) * Real.sin θ) - -Real.sin θ) * (1 - Real.cos θ) =
          (1 - Real.cos θ) * Real.sin θ / Real.cos θ := by
        field_simp [hc2.ne']; ring
      calc _ = (1 - Real.cos θ) * Real.sin θ / Real.cos θ := by convert hring using 1; ring
        _ = 2 * Real.sin (Real.pi / n) ^ 2 * (Real.sin θ / Real.cos θ) := by rw [h1c]; ring
    rw [htri_val]; dsimp [regularBound, OMA.S_arxiv_2108_00326_c2.regularBound]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    have hsn : Real.sin (2 * Real.pi / n) = 2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) := by
      have := Real.sin_two_mul (Real.pi / n); rwa [show 2 * (Real.pi / n) = 2 * Real.pi / n by ring] at this
    rw [hsn]; field_simp [hn_pos.ne', hc1.ne', hc2.ne']

lemma regularBound_six : regularBound 6 = 7 / 6 := by
  dsimp [regularBound, OMA.S_arxiv_2108_00326_c2.regularBound]
  norm_num
  rw [show (2 : ℝ) * Real.pi / 6 = Real.pi / 3 by ring, Real.tan_pi_div_three]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3]; ring

lemma bound_six : bound 6 = 4 / 3 := by
  dsimp [bound, OMA.S_arxiv_2108_00326_c2.bound]
  norm_num
  rw [show (2 : ℝ) * Real.pi / 6 = Real.pi / 3 by ring, Real.tan_pi_div_three]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3]; ring

lemma regularBound_lt_bound {n : ℕ} (hn : 5 ≤ n) : regularBound n < bound n := by
  dsimp [regularBound, bound, OMA.S_arxiv_2108_00326_c2.regularBound, OMA.S_arxiv_2108_00326_c2.bound]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi := Real.pi_pos
  have hpn_pos : 0 < Real.pi / n := div_pos hpi hn_pos
  have h2pn_lt : 2 * Real.pi / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [h5, hpi]
  have hpn_lt : Real.pi / n < Real.pi / 2 := by rw [mul_div_assoc] at h2pn_lt; linarith only [hpn_pos, h2pn_lt]
  have hc1 : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpn_lt⟩
  have ht2 : 0 < Real.tan (2 * Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) h2pn_lt
  have hsin_lt : Real.sin (Real.pi / n) < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / n)
    nlinarith only [hsq, mul_self_pos.mpr hc1.ne', Real.sin_nonneg_of_nonneg_of_le_pi hpn_pos.le (by linarith only [hpn_lt, hpi])]
  rw [Real.tan_eq_sin_div_cos]
  have : Real.sin (Real.pi / n) / Real.cos (Real.pi / n) < 1 / Real.cos (Real.pi / n) :=
    div_lt_div_of_pos_right hsin_lt hc1
  have : Real.sin (Real.pi / n) / Real.cos (Real.pi / n) * Real.tan (2 * Real.pi / n) <
      Real.tan (2 * Real.pi / n) * (1 / Real.cos (Real.pi / n)) := by nlinarith only [this, ht2]
  linarith [div_lt_div_of_pos_right this hn_pos]


/-! ### Module S5canon -/

lemma sublist_of_pairwise_lt {l₁ l₂ : List ℕ} (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.Sublist l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.nil_sublist l₂
  | cons a t ih =>
    rcases List.pairwise_cons.mp h1 with ⟨ha_lt, ht_pw⟩
    induction l₂ with
    | nil => cases hsub a (by simp)
    | cons b u ih2 =>
      rcases List.pairwise_cons.mp h2 with ⟨hb_lt, hu_pw⟩
      have ham : a = b ∨ a ∈ u := by simpa using hsub a (by simp)
      rcases ham with rfl | hau
      · refine List.Sublist.cons₂ a (ih ht_pw hu_pw fun x hx => ?_)
        have hxu : x = a ∨ x ∈ u := by simpa using hsub x (by simp [hx])
        rcases hxu with rfl | hx'
        · exact absurd (ha_lt x hx) (lt_irrefl _)
        · exact hx'
      · refine List.Sublist.cons b (ih2 hu_pw fun x hx => ?_)
        have hxu : x = b ∨ x ∈ u := by simpa using hsub x hx
        rcases hxu with hxb | hx'
        · rcases List.mem_cons.mp hx with hxa | hxt
          · exact absurd (hxb ▸ hxa ▸ hb_lt a hau) (lt_irrefl _)
          · exact absurd (lt_trans (hb_lt a hau) (hxb ▸ ha_lt x hxt)) (lt_irrefl _)
        · exact hx'

/-! ## Section 5d: Dihedral reduction for finite label sets -/

def dActNat (n r : ℕ) (ref : Bool) (x : ℕ) : ℕ :=
  let y := (x + 2 * r) % (2 * n)
  if ref then (2 * n - y) % (2 * n) else y

def isNoAdjNat (n : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => x % 2 == 0 || (!(xs.contains ((x + 2 * n - 1) % (2 * n))) && !(xs.contains ((x + 1) % (2 * n))))

def sameSetNat (a b : List ℕ) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def canons_5_3 : List (List ℕ) := [[0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 3, 5], [0, 3, 6], [0, 3, 7], [1, 3, 5], [1, 3, 7]]
def hasCanon_5_3 (xs : List ℕ) : Bool :=
  (List.range 5).any fun r => [false, true].any fun ref =>
    canons_5_3.any fun c => sameSetNat (xs.map (dActNat 5 r ref)) c

lemma checkA_5_3 : (([2, 3, 4, 5, 6, 7, 8] : List ℕ).sublistsLen 2).all (fun t => !(isNoAdjNat 5 (0 :: t)) || hasCanon_5_3 (0 :: t)) = true := by decide
lemma checkB_5_3 : (([3, 5, 7, 9] : List ℕ).sublistsLen 2).all (fun t => hasCanon_5_3 (1 :: t)) = true := by decide

lemma canon_of_list_5_3 (xs : List ℕ) (hlen : xs.length = 3)
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 10)
    (hnoadj : isNoAdjNat 5 xs = true)
    (hzero : xs.head? = some 0 ∨ (xs.head? = some 1 ∧ ∀ x ∈ xs, x % 2 = 1)) :
    ∃ r < 5, ∃ ref : Bool, ∃ c ∈ canons_5_3, sameSetNat (xs.map (dActNat 5 r ref)) c = true := by
  have hok : hasCanon_5_3 xs = true := by
    rcases xs with _ | ⟨hd, tl⟩
    · simp at hlen
    · rcases hzero with hh | ⟨hh, hodd⟩
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 2 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 0 < x := (List.pairwise_cons.mp hsort).1
        have ht_ne1 : ∀ x ∈ tl, x ≠ 1 := fun x hx he => by
          have hna := List.all_eq_true.mp hnoadj 1 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have ht_lt : ∀ x ∈ tl, x < 9 := fun x hx => by
          have hxlt := hlt x (by simp [hx])
          by_contra hge; have he : x = 9 := by omega
          have hna := List.all_eq_true.mp hnoadj 9 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have hsub : tl.Sublist ([2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [2, 3, 4, 5, 6, 7, 8]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := ht_ne1 x hx; have h3 := ht_lt x hx; simp; omega
        have hmem : tl ∈ ([2, 3, 4, 5, 6, 7, 8] : List ℕ).sublistsLen 2 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        have hc := List.all_eq_true.mp checkA_5_3 tl hmem
        simpa [hnoadj] using hc
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 2 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 1 < x := (List.pairwise_cons.mp hsort).1
        have hsub : tl.Sublist ([3, 5, 7, 9] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [3, 5, 7, 9]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := hlt x (by simp [hx]); have h3 := hodd x (by simp [hx]); simp; omega
        have hmem : tl ∈ ([3, 5, 7, 9] : List ℕ).sublistsLen 2 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        exact List.all_eq_true.mp checkB_5_3 tl hmem
  simp only [hasCanon_5_3, List.any_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hok
  rcases hok with ⟨r, hr, ref, _, c, hc, hsame⟩
  exact ⟨r, hr, ref, c, hc, hsame⟩

def canons_5_4 : List (List ℕ) := [[0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 5, 7], [0, 3, 5, 7], [1, 3, 5, 7]]
def hasCanon_5_4 (xs : List ℕ) : Bool :=
  (List.range 5).any fun r => [false, true].any fun ref =>
    canons_5_4.any fun c => sameSetNat (xs.map (dActNat 5 r ref)) c

lemma checkA_5_4 : (([2, 3, 4, 5, 6, 7, 8] : List ℕ).sublistsLen 3).all (fun t => !(isNoAdjNat 5 (0 :: t)) || hasCanon_5_4 (0 :: t)) = true := by decide
lemma checkB_5_4 : (([3, 5, 7, 9] : List ℕ).sublistsLen 3).all (fun t => hasCanon_5_4 (1 :: t)) = true := by decide

lemma canon_of_list_5_4 (xs : List ℕ) (hlen : xs.length = 4)
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 10)
    (hnoadj : isNoAdjNat 5 xs = true)
    (hzero : xs.head? = some 0 ∨ (xs.head? = some 1 ∧ ∀ x ∈ xs, x % 2 = 1)) :
    ∃ r < 5, ∃ ref : Bool, ∃ c ∈ canons_5_4, sameSetNat (xs.map (dActNat 5 r ref)) c = true := by
  have hok : hasCanon_5_4 xs = true := by
    rcases xs with _ | ⟨hd, tl⟩
    · simp at hlen
    · rcases hzero with hh | ⟨hh, hodd⟩
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 3 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 0 < x := (List.pairwise_cons.mp hsort).1
        have ht_ne1 : ∀ x ∈ tl, x ≠ 1 := fun x hx he => by
          have hna := List.all_eq_true.mp hnoadj 1 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have ht_lt : ∀ x ∈ tl, x < 9 := fun x hx => by
          have hxlt := hlt x (by simp [hx])
          by_contra hge; have he : x = 9 := by omega
          have hna := List.all_eq_true.mp hnoadj 9 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have hsub : tl.Sublist ([2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [2, 3, 4, 5, 6, 7, 8]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := ht_ne1 x hx; have h3 := ht_lt x hx; simp; omega
        have hmem : tl ∈ ([2, 3, 4, 5, 6, 7, 8] : List ℕ).sublistsLen 3 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        have hc := List.all_eq_true.mp checkA_5_4 tl hmem
        simpa [hnoadj] using hc
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 3 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 1 < x := (List.pairwise_cons.mp hsort).1
        have hsub : tl.Sublist ([3, 5, 7, 9] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [3, 5, 7, 9]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := hlt x (by simp [hx]); have h3 := hodd x (by simp [hx]); simp; omega
        have hmem : tl ∈ ([3, 5, 7, 9] : List ℕ).sublistsLen 3 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        exact List.all_eq_true.mp checkB_5_4 tl hmem
  simp only [hasCanon_5_4, List.any_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hok
  rcases hok with ⟨r, hr, ref, _, c, hc, hsame⟩
  exact ⟨r, hr, ref, c, hc, hsame⟩

def canons_6_3 : List (List ℕ) := [[0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 3, 8], [0, 3, 9], [0, 4, 8], [0, 5, 7], [1, 3, 5], [1, 3, 7], [1, 5, 9]]
def hasCanon_6_3 (xs : List ℕ) : Bool :=
  (List.range 6).any fun r => [false, true].any fun ref =>
    canons_6_3.any fun c => sameSetNat (xs.map (dActNat 6 r ref)) c

lemma checkA_6_3 : (([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).sublistsLen 2).all (fun t => !(isNoAdjNat 6 (0 :: t)) || hasCanon_6_3 (0 :: t)) = true := by decide
lemma checkB_6_3 : (([3, 5, 7, 9, 11] : List ℕ).sublistsLen 2).all (fun t => hasCanon_6_3 (1 :: t)) = true := by decide

lemma canon_of_list_6_3 (xs : List ℕ) (hlen : xs.length = 3)
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 12)
    (hnoadj : isNoAdjNat 6 xs = true)
    (hzero : xs.head? = some 0 ∨ (xs.head? = some 1 ∧ ∀ x ∈ xs, x % 2 = 1)) :
    ∃ r < 6, ∃ ref : Bool, ∃ c ∈ canons_6_3, sameSetNat (xs.map (dActNat 6 r ref)) c = true := by
  have hok : hasCanon_6_3 xs = true := by
    rcases xs with _ | ⟨hd, tl⟩
    · simp at hlen
    · rcases hzero with hh | ⟨hh, hodd⟩
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 2 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 0 < x := (List.pairwise_cons.mp hsort).1
        have ht_ne1 : ∀ x ∈ tl, x ≠ 1 := fun x hx he => by
          have hna := List.all_eq_true.mp hnoadj 1 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have ht_lt : ∀ x ∈ tl, x < 11 := fun x hx => by
          have hxlt := hlt x (by simp [hx])
          by_contra hge; have he : x = 11 := by omega
          have hna := List.all_eq_true.mp hnoadj 11 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have hsub : tl.Sublist ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [2, 3, 4, 5, 6, 7, 8, 9, 10]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := ht_ne1 x hx; have h3 := ht_lt x hx; simp; omega
        have hmem : tl ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).sublistsLen 2 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        have hc := List.all_eq_true.mp checkA_6_3 tl hmem
        simpa [hnoadj] using hc
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 2 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 1 < x := (List.pairwise_cons.mp hsort).1
        have hsub : tl.Sublist ([3, 5, 7, 9, 11] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [3, 5, 7, 9, 11]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := hlt x (by simp [hx]); have h3 := hodd x (by simp [hx]); simp; omega
        have hmem : tl ∈ ([3, 5, 7, 9, 11] : List ℕ).sublistsLen 2 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        exact List.all_eq_true.mp checkB_6_3 tl hmem
  simp only [hasCanon_6_3, List.any_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hok
  rcases hok with ⟨r, hr, ref, _, c, hc, hsame⟩
  exact ⟨r, hr, ref, c, hc, hsame⟩

def canons_6_4 : List (List ℕ) := [[0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 4, 8], [0, 2, 5, 7], [0, 2, 5, 8], [0, 2, 5, 9], [0, 2, 6, 8], [0, 3, 5, 7], [0, 3, 5, 8], [0, 3, 5, 9], [0, 3, 6, 9], [1, 3, 5, 7], [1, 3, 5, 9], [1, 3, 7, 9]]
def hasCanon_6_4 (xs : List ℕ) : Bool :=
  (List.range 6).any fun r => [false, true].any fun ref =>
    canons_6_4.any fun c => sameSetNat (xs.map (dActNat 6 r ref)) c

lemma checkA_6_4 : (([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).sublistsLen 3).all (fun t => !(isNoAdjNat 6 (0 :: t)) || hasCanon_6_4 (0 :: t)) = true := by decide
lemma checkB_6_4 : (([3, 5, 7, 9, 11] : List ℕ).sublistsLen 3).all (fun t => hasCanon_6_4 (1 :: t)) = true := by decide

lemma canon_of_list_6_4 (xs : List ℕ) (hlen : xs.length = 4)
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 12)
    (hnoadj : isNoAdjNat 6 xs = true)
    (hzero : xs.head? = some 0 ∨ (xs.head? = some 1 ∧ ∀ x ∈ xs, x % 2 = 1)) :
    ∃ r < 6, ∃ ref : Bool, ∃ c ∈ canons_6_4, sameSetNat (xs.map (dActNat 6 r ref)) c = true := by
  have hok : hasCanon_6_4 xs = true := by
    rcases xs with _ | ⟨hd, tl⟩
    · simp at hlen
    · rcases hzero with hh | ⟨hh, hodd⟩
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 3 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 0 < x := (List.pairwise_cons.mp hsort).1
        have ht_ne1 : ∀ x ∈ tl, x ≠ 1 := fun x hx he => by
          have hna := List.all_eq_true.mp hnoadj 1 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have ht_lt : ∀ x ∈ tl, x < 11 := fun x hx => by
          have hxlt := hlt x (by simp [hx])
          by_contra hge; have he : x = 11 := by omega
          have hna := List.all_eq_true.mp hnoadj 11 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have hsub : tl.Sublist ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [2, 3, 4, 5, 6, 7, 8, 9, 10]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := ht_ne1 x hx; have h3 := ht_lt x hx; simp; omega
        have hmem : tl ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).sublistsLen 3 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        have hc := List.all_eq_true.mp checkA_6_4 tl hmem
        simpa [hnoadj] using hc
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 3 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 1 < x := (List.pairwise_cons.mp hsort).1
        have hsub : tl.Sublist ([3, 5, 7, 9, 11] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [3, 5, 7, 9, 11]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := hlt x (by simp [hx]); have h3 := hodd x (by simp [hx]); simp; omega
        have hmem : tl ∈ ([3, 5, 7, 9, 11] : List ℕ).sublistsLen 3 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        exact List.all_eq_true.mp checkB_6_4 tl hmem
  simp only [hasCanon_6_4, List.any_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hok
  rcases hok with ⟨r, hr, ref, _, c, hc, hsame⟩
  exact ⟨r, hr, ref, c, hc, hsame⟩

def canons_6_5 : List (List ℕ) := [[0, 2, 4, 6, 8], [0, 2, 4, 6, 9], [0, 2, 4, 7, 9], [0, 2, 5, 7, 9], [0, 3, 5, 7, 9], [1, 3, 5, 7, 9]]
def hasCanon_6_5 (xs : List ℕ) : Bool :=
  (List.range 6).any fun r => [false, true].any fun ref =>
    canons_6_5.any fun c => sameSetNat (xs.map (dActNat 6 r ref)) c

lemma checkA_6_5 : (([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).sublistsLen 4).all (fun t => !(isNoAdjNat 6 (0 :: t)) || hasCanon_6_5 (0 :: t)) = true := by decide
lemma checkB_6_5 : (([3, 5, 7, 9, 11] : List ℕ).sublistsLen 4).all (fun t => hasCanon_6_5 (1 :: t)) = true := by decide

lemma canon_of_list_6_5 (xs : List ℕ) (hlen : xs.length = 5)
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 12)
    (hnoadj : isNoAdjNat 6 xs = true)
    (hzero : xs.head? = some 0 ∨ (xs.head? = some 1 ∧ ∀ x ∈ xs, x % 2 = 1)) :
    ∃ r < 6, ∃ ref : Bool, ∃ c ∈ canons_6_5, sameSetNat (xs.map (dActNat 6 r ref)) c = true := by
  have hok : hasCanon_6_5 xs = true := by
    rcases xs with _ | ⟨hd, tl⟩
    · simp at hlen
    · rcases hzero with hh | ⟨hh, hodd⟩
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 4 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 0 < x := (List.pairwise_cons.mp hsort).1
        have ht_ne1 : ∀ x ∈ tl, x ≠ 1 := fun x hx he => by
          have hna := List.all_eq_true.mp hnoadj 1 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have ht_lt : ∀ x ∈ tl, x < 11 := fun x hx => by
          have hxlt := hlt x (by simp [hx])
          by_contra hge; have he : x = 11 := by omega
          have hna := List.all_eq_true.mp hnoadj 11 (by simp [← he, hx])
          simp [List.contains_iff_mem] at hna
        have hsub : tl.Sublist ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [2, 3, 4, 5, 6, 7, 8, 9, 10]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := ht_ne1 x hx; have h3 := ht_lt x hx; simp; omega
        have hmem : tl ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).sublistsLen 4 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        have hc := List.all_eq_true.mp checkA_6_5 tl hmem
        simpa [hnoadj] using hc
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have ht_len : tl.length = 4 := by simp at hlen; omega
        have ht_sort : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
        have ht_gt : ∀ x ∈ tl, 1 < x := (List.pairwise_cons.mp hsort).1
        have hsub : tl.Sublist ([3, 5, 7, 9, 11] : List ℕ) := by
          refine sublist_of_pairwise_lt (l₁ := tl) (l₂ := [3, 5, 7, 9, 11]) ht_sort (by decide) (fun x hx => ?_)
          have h1 := ht_gt x hx; have h2 := hlt x (by simp [hx]); have h3 := hodd x (by simp [hx]); simp; omega
        have hmem : tl ∈ ([3, 5, 7, 9, 11] : List ℕ).sublistsLen 4 := List.mem_sublistsLen.mpr ⟨hsub, ht_len⟩
        exact List.all_eq_true.mp checkB_6_5 tl hmem
  simp only [hasCanon_6_5, List.any_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hok
  rcases hok with ⟨r, hr, ref, _, c, hc, hsame⟩
  exact ⟨r, hr, ref, c, hc, hsame⟩


/-! ### Module S5c -/

/-! ## Section 5c: Exact scaled config proofs for P_5 (m=3,4) and H_6 (m=3,4,5) -/

def detS (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

noncomputable def regS5 (k : Fin 5) : ℝ × ℝ :=
  ![(1, 0), ((Real.sqrt 5 - 1) / 4, 1), (-(Real.sqrt 5 + 1) / 4, (Real.sqrt 5 - 1) / 2),
    (-(Real.sqrt 5 + 1) / 4, -(Real.sqrt 5 - 1) / 2), ((Real.sqrt 5 - 1) / 4, -1)] k

noncomputable def regS6 (k : Fin 6) : ℝ × ℝ :=
  ![(1, 0), (1 / 2, 1), (-1 / 2, 1), (-1, 0), (-1 / 2, -1), (1 / 2, -1)] k

def shS3 (p : Fin 3 → ℝ × ℝ) : ℝ :=
  (p 0).1 * (p 1).2 - (p 0).2 * (p 1).1 + (p 1).1 * (p 2).2 - (p 1).2 * (p 2).1 + (p 2).1 * (p 0).2 - (p 2).2 * (p 0).1

def shS4 (p : Fin 4 → ℝ × ℝ) : ℝ :=
  (p 0).1 * (p 1).2 - (p 0).2 * (p 1).1 + (p 1).1 * (p 2).2 - (p 1).2 * (p 2).1 + (p 2).1 * (p 3).2 - (p 2).2 * (p 3).1 + (p 3).1 * (p 0).2 - (p 3).2 * (p 0).1

def shS5 (p : Fin 5 → ℝ × ℝ) : ℝ :=
  (p 0).1 * (p 1).2 - (p 0).2 * (p 1).1 + (p 1).1 * (p 2).2 - (p 1).2 * (p 2).1 + (p 2).1 * (p 3).2 - (p 2).2 * (p 3).1 + (p 3).1 * (p 4).2 - (p 3).2 * (p 4).1 + (p 4).1 * (p 0).2 - (p 4).2 * (p 0).1

def matchLbl5 (k : Fin 5) (isE : Bool) (a b : ℝ × ℝ) : Prop :=
  if isE then detS (regS5 k) (regS5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) a = 0 ∧
    detS (regS5 k) (regS5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) b = 0
  else a.1 + b.1 = 2 * (regS5 k).1 ∧ a.2 + b.2 = 2 * (regS5 k).2

def matchLbl6 (k : Fin 6) (isE : Bool) (a b : ℝ × ℝ) : Prop :=
  if isE then detS (regS6 k) (regS6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) a = 0 ∧
    detS (regS6 k) (regS6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) b = 0
  else a.1 + b.1 = 2 * (regS6 k).1 ∧ a.2 + b.2 = 2 * (regS6 k).2

lemma cfg_n5_m3_V0_V1_V2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS5 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS5 1).2) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS5 2).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS5 2).2)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hx_1_0 : (p 1).1 = ((1 : ℝ) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_1_1 : (p 1).2 = (((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1
  have hx_2_0 : (p 2).1 = ((-3 : ℝ) / 2) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_2_1 : (p 2).2 = (((1 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hbad : 0 ≤ detS (p 0) (p 1) (regS5 4) := hnn 0 4
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq, show (0 + 1) % 3 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1] at hbad
  have hsq5_eq : Real.sqrt 5 = s5 := rfl
  simp only [hsq5_eq] at hbad; ring_nf at hbad; (try simp only [hs5_3] at hbad); (try simp only [hs5] at hbad); exfalso; linarith only [hbad, hs5_lb, hs5_ub]

lemma cfg_n5_m3_V0_V1_E2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS5 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS5 1).2) (heq_2_2 : detS (regS5 2) (regS5 3) (p 2) = 0) (heq_2_0 : detS (regS5 2) (regS5 3) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hbad : (0 : ℝ) = ((5 : ℝ) + (-3 : ℝ) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) + (-1 : ℝ) * s5)) * heq_0_0 + (((-1 : ℝ) + (1 : ℝ) * s5)) * heq_1_0 + ((-1 : ℝ)) * heq_2_2 + ((1 : ℝ)) * heq_2_0
  exfalso; linarith only [hbad, hs5_lb, hs5_ub]

lemma cfg_n5_m3_V0_V1_V3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS5 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS5 1).2) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS5 3).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS5 3).2)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (((-1 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hx_1_0 : (p 1).1 = ((1 : ℝ) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_1_1 : (p 1).2 = (((1 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1
  have hx_2_0 : (p 2).1 = ((-3 : ℝ) / 2) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_2_1 : (p 2).2 = (((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hsh_eq : shS3 p = ((4 : ℝ) * s5) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n5_m3_V0_E1_E2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_2 : detS (regS5 2) (regS5 3) (p 2) = 0) (heq_2_0 : detS (regS5 2) (regS5 3) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_0
  have hx_0_1 : (p 0).2 = (((3 : ℝ) / 2) + ((-3 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) + ((-3 : ℝ) / 5) * s5)) * heq_0_0 + ((1 : ℝ)) * heq_0_1 + ((((2 : ℝ) / 5) * s5)) * heq_1_1 + ((((1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_2_0
  have hx_1_0 : (p 1).1 = (((9 : ℝ) / 4) + ((1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((1 : ℝ)) * heq_0_0 + ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_2_0
  have hx_1_1 : (p 1).2 = (((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) + ((3 : ℝ) / 5) * s5)) * heq_0_0 + ((((-2 : ℝ) / 5) * s5)) * heq_1_1 + ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_2_0
  have hx_2_0 : (p 2).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-2 : ℝ) / 5) * s5)) * heq_1_2 + ((((1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_2_2
  have hbad : 0 ≤ detS (p 0) (p 1) (regS5 4) := hnn 0 4
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq, show (0 + 1) % 3 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1] at hbad
  have hsq5_eq : Real.sqrt 5 = s5 := rfl
  simp only [hsq5_eq] at hbad; ring_nf at hbad; (try simp only [hs5_3] at hbad); (try simp only [hs5] at hbad); exfalso; linarith only [hbad, hs5_lb, hs5_ub]

lemma cfg_n5_m3_V0_E1_V3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS5 3).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS5 3).2)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = (1 : ℝ) + ((((-5 : ℝ) / 4) + ((-3 : ℝ) / 4) * s5)) * (p 2).2 := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5)) * heq_1_2 + ((1 : ℝ)) * heq_2_0
  have hx_0_1 : (p 0).2 = ((1 : ℝ) + (-1 : ℝ) * s5) + ((-1 : ℝ)) * (p 2).2 := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) + ((-3 : ℝ) / 5) * s5)) * heq_0_0 + ((1 : ℝ)) * heq_0_1 + ((((2 : ℝ) / 5) * s5)) * heq_1_1 + ((((-2 : ℝ) / 5) * s5)) * heq_1_2 + (((-1 : ℝ) + ((3 : ℝ) / 5) * s5)) * heq_2_0
  have hx_1_0 : (p 1).1 = (1 : ℝ) + ((((5 : ℝ) / 4) + ((3 : ℝ) / 4) * s5)) * (p 2).2 := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((1 : ℝ)) * heq_0_0 + ((((3 : ℝ) / 2) + ((1 : ℝ) / 2) * s5)) * heq_1_2 + ((-1 : ℝ)) * heq_2_0
  have hx_1_1 : (p 1).2 = ((-1 : ℝ) + (1 : ℝ) * s5) + ((1 : ℝ)) * (p 2).2 := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) + ((3 : ℝ) / 5) * s5)) * heq_0_0 + ((((-2 : ℝ) / 5) * s5)) * heq_1_1 + ((((2 : ℝ) / 5) * s5)) * heq_1_2 + (((1 : ℝ) + ((-3 : ℝ) / 5) * s5)) * heq_2_0
  have hx_2_0 : (p 2).1 = (((-3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) + ((((5 : ℝ) / 4) + ((3 : ℝ) / 4) * s5)) * (p 2).2 := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((3 : ℝ) / 2) + ((1 : ℝ) / 2) * s5)) * heq_1_2
  have hsh_eq : shS3 p = ((4 : ℝ) * s5) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n5_m3_V0_E1_E3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_2 : detS (regS5 3) (regS5 4) (p 2) = 0) (heq_2_0 : detS (regS5 3) (regS5 4) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + ((((-5 : ℝ) / 8) + ((-3 : ℝ) / 8) * s5)) * heq_0_1 + ((((-3 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_1_1 + ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_0
  have hx_0_1 : (p 0).2 = ((1 : ℝ) + (-1 : ℝ) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 2) + ((-3 : ℝ) / 10) * s5)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((((1 : ℝ) / 5) * s5)) * heq_1_1 + ((((1 : ℝ) / 5) * s5)) * heq_2_0
  have hx_1_0 : (p 1).1 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + ((((5 : ℝ) / 8) + ((3 : ℝ) / 8) * s5)) * heq_0_1 + ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_1_1 + ((((-3 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_2_0
  have hx_1_1 : (p 1).2 = ((-1 : ℝ) + (1 : ℝ) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((3 : ℝ) / 10) * s5)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((((-1 : ℝ) / 5) * s5)) * heq_1_1 + ((((-1 : ℝ) / 5) * s5)) * heq_2_0
  have hx_2_0 : (p 2).1 = (((-3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_1_2 + ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (0 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 5) * s5)) * heq_1_2 + ((((1 : ℝ) / 5) * s5)) * heq_2_2
  have hsh_eq : shS3 p = ((4 : ℝ) * s5) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n5_m3_E0_E1_E2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : detS (regS5 0) (regS5 1) (p 0) = 0) (heq_0_1 : detS (regS5 0) (regS5 1) (p 1) = 0) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_2 : detS (regS5 2) (regS5 3) (p 2) = 0) (heq_2_0 : detS (regS5 2) (regS5 3) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_0
  have hx_0_1 : (p 0).2 = (((3 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) + ((-1 : ℝ) / 5) * s5)) * heq_0_0 + ((((-1 : ℝ) / 2) + ((-3 : ℝ) / 10) * s5)) * heq_2_0
  have hx_1_0 : (p 1).1 = (((-1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_0_1 + ((((-1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_1_1
  have hx_2_0 : (p 2).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-2 : ℝ) / 5) * s5)) * heq_1_2 + ((((1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_2_2
  have hsh_eq : shS3 p = (-s5) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    ring_nf; (try simp only [hs5]); (try ring)
  exfalso; linarith only [hsh_pos, hsh_eq, hs5_lb, hs5_ub]

lemma cfg_n5_m3_E0_E1_E3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : detS (regS5 0) (regS5 1) (p 0) = 0) (heq_0_1 : detS (regS5 0) (regS5 1) (p 1) = 0) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_2 : detS (regS5 3) (regS5 4) (p 2) = 0) (heq_2_0 : detS (regS5 3) (regS5 4) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS3 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-3 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_0_0 + ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_2_0
  have hx_0_1 : (p 0).2 = (((-1 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 5) * s5)) * heq_0_0 + ((((1 : ℝ) / 2) + ((3 : ℝ) / 10) * s5)) * heq_2_0
  have hx_1_0 : (p 1).1 = (((-1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_0_1 + ((((-1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_1_1
  have hx_2_0 : (p 2).1 = (((-3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_1_2 + ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (0 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 5) * s5)) * heq_1_2 + ((((1 : ℝ) / 5) * s5)) * heq_2_2
  have hsh_eq : shS3 p = ((5 : ℝ) + (2 : ℝ) * s5) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n5_m4_V0_V1_V2_V3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS5 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS5 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS5 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS5 2).2) (heq_3_0 : (p 3).1 + (p 0).1 = 2 * (regS5 3).1) (heq_3_1 : (p 3).2 + (p 0).2 = 2 * (regS5 3).2)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS4 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hbad : (0 : ℝ) = (((-5 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((-1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_0 + ((1 : ℝ)) * heq_3_0
  exfalso; linarith only [hbad, hs5_lb, hs5_ub]

lemma cfg_n5_m4_V0_V1_V2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS5 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS5 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS5 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS5 2).2) (heq_3_3 : detS (regS5 3) (regS5 4) (p 3) = 0) (heq_3_0 : detS (regS5 3) (regS5 4) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS4 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hbad : (0 : ℝ) = ((-10 : ℝ) + (4 : ℝ) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * s5)) * heq_0_0 + ((((-1 : ℝ) / 2) * s5)) * heq_0_1 + ((((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5)) * heq_1_0 + ((((1 : ℝ) / 2) * s5)) * heq_1_1 + ((((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * s5)) * heq_2_0 + ((((-1 : ℝ) / 2) * s5)) * heq_2_1 + ((1 : ℝ)) * heq_3_3 + ((1 : ℝ)) * heq_3_0
  exfalso; linarith only [hbad, hs5_lb, hs5_ub]

lemma cfg_n5_m4_V0_V1_E2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS5 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS5 1).2) (heq_2_2 : detS (regS5 2) (regS5 3) (p 2) = 0) (heq_2_3 : detS (regS5 2) (regS5 3) (p 3) = 0) (heq_3_3 : detS (regS5 3) (regS5 4) (p 3) = 0) (heq_3_0 : detS (regS5 3) (regS5 4) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS4 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = (((9 : ℝ) / 4) + ((-3 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((1 : ℝ)) * heq_0_0 + ((-1 : ℝ)) * heq_1_0 + ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_0_1 : (p 0).2 = (((9 : ℝ) / 2) + ((-5 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) + ((-3 : ℝ) / 5) * s5)) * heq_0_0 + (((-1 : ℝ) + ((3 : ℝ) / 5) * s5)) * heq_1_0 + ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_2_2 + ((((2 : ℝ) / 5) * s5)) * heq_3_0
  have hx_1_0 : (p 1).1 = (((-1 : ℝ) / 4) + ((3 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((1 : ℝ)) * heq_1_0 + ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_1_1 : (p 1).2 = (((-9 : ℝ) / 2) + ((5 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((-1 : ℝ) + ((3 : ℝ) / 5) * s5)) * heq_0_0 + ((1 : ℝ)) * heq_0_1 + (((1 : ℝ) + ((-3 : ℝ) / 5) * s5)) * heq_1_0 + ((((1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_2_2 + ((((-2 : ℝ) / 5) * s5)) * heq_3_0
  have hx_2_0 : (p 2).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (((13 : ℝ) / 2) + ((-5 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) + ((-3 : ℝ) / 5) * s5)) * heq_0_0 + ((-1 : ℝ)) * heq_0_1 + (((-1 : ℝ) + ((3 : ℝ) / 5) * s5)) * heq_1_0 + ((1 : ℝ)) * heq_1_1 + ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_2_2 + ((((2 : ℝ) / 5) * s5)) * heq_3_0
  have hx_3_0 : (p 3).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_3
  have hx_3_1 : (p 3).2 = (((1 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_2_3 + ((((2 : ℝ) / 5) * s5)) * heq_3_3
  have hsh_eq : shS4 p = ((-20 : ℝ) + (12 : ℝ) * s5) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n5_m4_V0_E1_E2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS5 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS5 0).2) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_2 : detS (regS5 2) (regS5 3) (p 2) = 0) (heq_2_3 : detS (regS5 2) (regS5 3) (p 3) = 0) (heq_3_3 : detS (regS5 3) (regS5 4) (p 3) = 0) (heq_3_0 : detS (regS5 3) (regS5 4) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS4 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + ((((-5 : ℝ) / 8) + ((-3 : ℝ) / 8) * s5)) * heq_0_1 + ((((-3 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_1_1 + ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_3_0
  have hx_0_1 : (p 0).2 = ((1 : ℝ) + (-1 : ℝ) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 2) + ((-3 : ℝ) / 10) * s5)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((((1 : ℝ) / 5) * s5)) * heq_1_1 + ((((1 : ℝ) / 5) * s5)) * heq_3_0
  have hx_1_0 : (p 1).1 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) (((1 : ℝ) / 2)) * heq_0_0 + ((((5 : ℝ) / 8) + ((3 : ℝ) / 8) * s5)) * heq_0_1 + ((((3 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_1_1 + ((((-3 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_3_0
  have hx_1_1 : (p 1).2 = ((-1 : ℝ) + (1 : ℝ) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((3 : ℝ) / 10) * s5)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((((-1 : ℝ) / 5) * s5)) * heq_1_1 + ((((-1 : ℝ) / 5) * s5)) * heq_3_0
  have hx_2_0 : (p 2).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-2 : ℝ) / 5) * s5)) * heq_1_2 + ((((1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_2_2
  have hx_3_0 : (p 3).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_3
  have hx_3_1 : (p 3).2 = (((1 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_2_3 + ((((2 : ℝ) / 5) * s5)) * heq_3_3
  have hsh_eq : shS4 p = ((3 : ℝ) * s5) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n5_m4_E0_E1_E2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 5, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS5 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : detS (regS5 0) (regS5 1) (p 0) = 0) (heq_0_1 : detS (regS5 0) (regS5 1) (p 1) = 0) (heq_1_1 : detS (regS5 1) (regS5 2) (p 1) = 0) (heq_1_2 : detS (regS5 1) (regS5 2) (p 2) = 0) (heq_2_2 : detS (regS5 2) (regS5 3) (p 2) = 0) (heq_2_3 : detS (regS5 2) (regS5 3) (p 3) = 0) (heq_3_3 : detS (regS5 3) (regS5 4) (p 3) = 0) (heq_3_0 : detS (regS5 3) (regS5 4) (p 0) = 0)
    : ((3 : ℝ) * Real.sqrt 5) ≤ shS4 p := by
  set s5 := Real.sqrt 5
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : s5 ^ 3 = 5 * s5 := by rw [pow_succ, hs5]
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have hs5_eq : Real.sqrt 5 = s5 := rfl
  simp only [regS5, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs5_eq] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-3 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_0_0 + ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_3_0
  have hx_0_1 : (p 0).2 = (((-1 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 5) * s5)) * heq_0_0 + ((((1 : ℝ) / 2) + ((3 : ℝ) / 10) * s5)) * heq_3_0
  have hx_1_0 : (p 1).1 = (((-1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_0_1 + ((((-1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_1_1
  have hx_2_0 : (p 2).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_2
  have hx_2_1 : (p 2).2 = (((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-2 : ℝ) / 5) * s5)) * heq_1_2 + ((((1 : ℝ) / 2) + ((-1 : ℝ) / 10) * s5)) * heq_2_2
  have hx_3_0 : (p 3).1 = (((-1 : ℝ) / 4) + ((-1 : ℝ) / 4) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((1 : ℝ) / 4) + ((1 : ℝ) / 4) * s5)) * heq_2_3
  have hx_3_1 : (p 3).2 = (((1 : ℝ) / 2) + ((-1 : ℝ) / 2) * s5) := by
    linear_combination (norm := (ring_nf; (try simp only [hs5_3]); (try simp only [hs5]); (try ring_nf); (try ring))) ((((-1 : ℝ) / 2) + ((1 : ℝ) / 10) * s5)) * heq_2_3 + ((((2 : ℝ) / 5) * s5)) * heq_3_3
  have hsh_eq : shS4 p = ((5 : ℝ) + (1 : ℝ) * s5) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    ring_nf; (try simp only [hs5]); (try ring)
  rw [hsh_eq]; try linarith only [hs5_lb, hs5_ub]

lemma cfg_n6_m3_V0_V1_V2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS6 2).2)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (0 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (0 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hx_1_0 : (p 1).1 = (2 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_1_1 : (p 1).2 = (0 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1
  have hx_2_0 : (p 2).1 = (-1 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_2_1 : (p 2).2 = (2 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hbad : 0 ≤ detS (p 0) (p 1) (regS6 4) := hnn 0 4
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 + 1) % 3 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1] at hbad
  norm_num at hbad

lemma cfg_n6_m3_V0_V1_E2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_0 : detS (regS6 2) (regS6 3) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_2 + ((1 : ℝ)) * heq_2_0
  norm_num at hbad

lemma cfg_n6_m3_V0_V1_V3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS6 3).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS6 3).2)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hx_1_0 : (p 1).1 = ((5 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1
  have hx_2_0 : (p 2).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hbad : 0 ≤ detS (p 0) (p 1) (regS6 5) := hnn 0 5
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 + 1) % 3 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1] at hbad
  norm_num at hbad

lemma cfg_n6_m3_V0_V1_E3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_2 : detS (regS6 3) (regS6 4) (p 2) = 0) (heq_2_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (0 : ℝ) + (((-1 : ℝ) / 2)) * (p 2).2 := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((-1 : ℝ)) * heq_1_0 + ((1 : ℝ)) * heq_2_2
  have hx_0_1 : (p 0).2 = (-2 : ℝ) + ((1 : ℝ)) * (p 2).2 := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1
  have hx_1_0 : (p 1).1 = (2 : ℝ) + (((1 : ℝ) / 2)) * (p 2).2 := by
    linear_combination ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_2
  have hx_1_1 : (p 1).2 = (2 : ℝ) + ((-1 : ℝ)) * (p 2).2 := by
    linear_combination ((1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = (-1 : ℝ) + (((-1 : ℝ) / 2)) * (p 2).2 := by
    linear_combination ((1 : ℝ)) * heq_2_2
  have hsh_eq : shS3 p = (8 : ℝ) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m3_V0_E1_E2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_0 : detS (regS6 2) (regS6 3) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_0 : (p 1).1 = ((7 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hbad : 0 ≤ detS (p 0) (p 1) (regS6 4) := hnn 0 4
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 + 1) % 3 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1] at hbad
  norm_num at hbad

lemma cfg_n6_m3_V0_E1_V3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS6 3).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS6 3).2)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (-2 : ℝ) + ((-1 : ℝ)) * (p 2).1 := by
    linear_combination ((1 : ℝ)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_0 : (p 1).1 = (4 : ℝ) + ((1 : ℝ)) * (p 2).1 := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((-1 : ℝ)) * heq_2_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hsh_eq : shS3 p = (8 : ℝ) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_1]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m3_V0_E1_E3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 3) (regS6 4) (p 2) = 0) (heq_2_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_0 : (p 1).1 = ((5 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hbad : 0 ≤ detS (p 0) (p 1) (regS6 5) := hnn 0 5
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 + 1) % 3 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1] at hbad
  norm_num at hbad

lemma cfg_n6_m3_V0_E1_V4 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS6 4).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_1_2 + ((1 : ℝ)) * heq_2_1
  norm_num at hbad

lemma cfg_n6_m3_V0_E1_E4 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 4) (regS6 5) (p 2) = 0) (heq_2_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  norm_num at hbad

lemma cfg_n6_m3_V0_V2_V4 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 2).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 2).2) (heq_2_0 : (p 2).1 + (p 0).1 = 2 * (regS6 4).1) (heq_2_1 : (p 2).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-2 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hx_1_0 : (p 1).1 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_1_1 : (p 1).2 = (2 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1
  have hx_2_0 : (p 2).1 = (-2 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_2_1 : (p 2).2 = (0 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1
  have hsh_eq : shS3 p = (12 : ℝ) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m3_V0_E2_E3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 2) (regS6 3) (p 1) = 0) (heq_1_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_2 : detS (regS6 3) (regS6 4) (p 2) = 0) (heq_2_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 4)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-4 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_2_0
  have hx_1_0 : (p 1).1 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 4)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_1_1 : (p 1).2 = (4 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1 + ((-1 : ℝ)) * heq_2_0
  have hx_2_0 : (p 2).1 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_1_2 + (((1 : ℝ) / 2)) * heq_2_2
  have hx_2_1 : (p 2).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hsh_eq : shS3 p = (16 : ℝ) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m3_E0_E1_E2 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_0 : detS (regS6 2) (regS6 3) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (0 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + ((-1 : ℝ)) * heq_2_0
  have hx_1_0 : (p 1).1 = ((1 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hsh_eq : shS3 p = (-1 : ℝ) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    norm_num
  exfalso; linarith only [hsh_pos, hsh_eq]

lemma cfg_n6_m3_E0_E1_E3 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 3) (regS6 4) (p 2) = 0) (heq_2_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_2_0
  norm_num at hbad

lemma cfg_n6_m3_E0_E2_E4 (p : Fin 3 → ℝ × ℝ)
    (hnn : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS3 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 2) (regS6 3) (p 1) = 0) (heq_1_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_2 : detS (regS6 4) (regS6 5) (p 2) = 0) (heq_2_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS3 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((3 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_2_0
  have hx_1_0 : (p 1).1 = (0 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-3 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_1_2 + (((1 : ℝ) / 2)) * heq_2_2
  have hx_2_1 : (p 2).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_2_2
  have hsh_eq : shS3 p = (9 : ℝ) := by
    dsimp only [shS3]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_V0_V1_V2_V3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 2).2) (heq_3_0 : (p 3).1 + (p 0).1 = 2 * (regS6 3).1) (heq_3_1 : (p 3).2 + (p 0).2 = 2 * (regS6 3).2)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_0 + ((1 : ℝ)) * heq_3_0
  norm_num at hbad

lemma cfg_n6_m4_V0_V1_V2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 2).2) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_0 + (((-1 : ℝ) / 2)) * heq_2_1 + ((1 : ℝ)) * heq_3_3 + ((1 : ℝ)) * heq_3_0
  norm_num at hbad

lemma cfg_n6_m4_V0_V1_V2_V4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 2).2) (heq_3_0 : (p 3).1 + (p 0).1 = 2 * (regS6 4).1) (heq_3_1 : (p 3).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_0 + ((1 : ℝ)) * heq_3_0
  norm_num at hbad

lemma cfg_n6_m4_V0_V1_E2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (0 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 4)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 4)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_2 + (((1 : ℝ) / 2)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-2 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_2 + ((1 : ℝ)) * heq_3_0
  have hx_1_0 : (p 1).1 = (2 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 4)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 4)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_2 + (((-1 : ℝ) / 2)) * heq_3_0
  have hx_1_1 : (p 1).2 = (2 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((-1 : ℝ)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_2 + ((-1 : ℝ)) * heq_3_0
  have hx_2_0 : (p 2).1 = (-1 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 4)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 4)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_2 + (((1 : ℝ) / 2)) * heq_3_0
  have hx_2_1 : (p 2).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_2 + ((1 : ℝ)) * heq_3_0
  have hx_3_0 : (p 3).1 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_3
  have hbad : 0 ≤ detS (p 1) (p 2) (regS6 2) := hnn 1 2
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (1 + 1) % 4 = 2 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1] at hbad
  norm_num at hbad

lemma cfg_n6_m4_V0_V1_E2_V4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_0 : (p 3).1 + (p 0).1 = 2 * (regS6 4).1) (heq_3_1 : (p 3).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (0 : ℝ) + (((-1 : ℝ) / 2)) * (p 3).2 := by
    linear_combination ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-2 : ℝ) + ((-1 : ℝ)) * (p 3).2 := by
    linear_combination ((-2 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_0_1 + ((2 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_1_1 + ((-2 : ℝ)) * heq_2_2 + ((-2 : ℝ)) * heq_2_3 + ((2 : ℝ)) * heq_3_0
  have hx_1_0 : (p 1).1 = (2 : ℝ) + (((1 : ℝ) / 2)) * (p 3).2 := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_2_3 + ((-1 : ℝ)) * heq_3_0
  have hx_1_1 : (p 1).2 = (2 : ℝ) + ((1 : ℝ)) * (p 3).2 := by
    linear_combination ((2 : ℝ)) * heq_0_0 + ((-2 : ℝ)) * heq_1_0 + ((1 : ℝ)) * heq_1_1 + ((2 : ℝ)) * heq_2_2 + ((2 : ℝ)) * heq_2_3 + ((-2 : ℝ)) * heq_3_0
  have hx_2_0 : (p 2).1 = (-1 : ℝ) + (((-1 : ℝ) / 2)) * (p 3).2 := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_0
  have hx_2_1 : (p 2).2 = (0 : ℝ) + ((-1 : ℝ)) * (p 3).2 := by
    linear_combination ((-2 : ℝ)) * heq_0_0 + ((2 : ℝ)) * heq_1_0 + ((-2 : ℝ)) * heq_2_2 + ((-2 : ℝ)) * heq_2_3 + ((2 : ℝ)) * heq_3_0
  have hx_3_0 : (p 3).1 = (-1 : ℝ) + (((1 : ℝ) / 2)) * (p 3).2 := by
    linear_combination ((1 : ℝ)) * heq_2_3
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_V0_V1_E2_E4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 4) (regS6 5) (p 3) = 0) (heq_3_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_0_1 + ((-1 : ℝ)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_2 + (((1 : ℝ) / 2)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_0
  have hx_1_0 : (p 1).1 = ((3 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_2 + (((-1 : ℝ) / 2)) * heq_3_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_3_0
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_2 + (((1 : ℝ) / 2)) * heq_3_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_3_0
  have hx_3_0 : (p 3).1 = ((-3 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_3
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_V0_V1_V3_V4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 3).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 3).2) (heq_3_0 : (p 3).1 + (p 0).1 = 2 * (regS6 4).1) (heq_3_1 : (p 3).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (-1 : ℝ) + ((-1 : ℝ)) * (p 3).1 := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((-1 : ℝ)) * heq_1_0 + ((1 : ℝ)) * heq_2_0
  have hx_0_1 : (p 0).2 = (-2 : ℝ) + ((-1 : ℝ)) * (p 3).2 := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_2_1
  have hx_1_0 : (p 1).1 = (3 : ℝ) + ((1 : ℝ)) * (p 3).1 := by
    linear_combination ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_0
  have hx_1_1 : (p 1).2 = (2 : ℝ) + ((1 : ℝ)) * (p 3).2 := by
    linear_combination ((1 : ℝ)) * heq_1_1 + ((-1 : ℝ)) * heq_2_1
  have hx_2_0 : (p 2).1 = (-2 : ℝ) + ((-1 : ℝ)) * (p 3).1 := by
    linear_combination ((1 : ℝ)) * heq_2_0
  have hx_2_1 : (p 2).2 = (0 : ℝ) + ((-1 : ℝ)) * (p 3).2 := by
    linear_combination ((1 : ℝ)) * heq_2_1
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_V0_E1_E2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_0 : (p 1).1 = ((5 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_3_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_3
  have hbad : 0 ≤ detS (p 0) (p 1) (regS6 5) := hnn 0 5
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 + 1) % 4 = 1 from rfl, hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1] at hbad
  norm_num at hbad

lemma cfg_n6_m4_V0_E1_E2_V4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_0 : (p 3).1 + (p 0).1 = 2 * (regS6 4).1) (heq_3_1 : (p 3).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_0 + (((-1 : ℝ) / 2)) * heq_3_1
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_0 : (p 1).1 = ((3 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_3 + ((-1 : ℝ)) * heq_3_0 + (((1 : ℝ) / 2)) * heq_3_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_1
  have hx_3_1 : (p 3).2 = (-1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_3_1
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_V0_E1_E2_E4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 4) (regS6 5) (p 3) = 0) (heq_3_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (2 : ℝ) + ((-1 : ℝ)) * (p 1).1 := by
    linear_combination ((1 : ℝ)) * heq_0_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = ((-3 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_3
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_V0_E1_V3_E4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 3).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 3).2) (heq_3_3 : detS (regS6 4) (regS6 5) (p 3) = 0) (heq_3_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (2 : ℝ) + ((-1 : ℝ)) * (p 1).1 := by
    linear_combination ((1 : ℝ)) * heq_0_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = (-2 : ℝ) + ((-1 : ℝ)) * (p 3).1 := by
    linear_combination ((1 : ℝ)) * heq_2_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_1 : (p 3).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_1_2 + ((1 : ℝ)) * heq_2_1
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_1, hx_2_0, hx_2_1, hx_3_1]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_E0_E1_E2_E3 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_0 : detS (regS6 3) (regS6 4) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hbad : (0 : ℝ) = (-2 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((1 : ℝ)) * heq_3_0
  norm_num at hbad

lemma cfg_n6_m4_E0_E1_E2_E4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 4) (regS6 5) (p 3) = 0) (heq_3_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((3 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_0
  have hx_1_0 : (p 1).1 = ((1 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = ((-3 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_3
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m4_E0_E1_E3_E4 (p : Fin 4 → ℝ × ℝ)
    (hnn : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS4 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 3) (regS6 4) (p 2) = 0) (heq_2_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_3 : detS (regS6 4) (regS6 5) (p 3) = 0) (heq_3_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS4 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((3 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_0
  have hx_1_0 : (p 1).1 = ((1 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = ((-1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_2_3 + (((-1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_3
  have hsh_eq : shS4 p = (8 : ℝ) := by
    dsimp only [shS4]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m5_V0_V1_V2_V3_V4 (p : Fin 5 → ℝ × ℝ)
    (hnn : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS5 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 2).2) (heq_3_0 : (p 3).1 + (p 4).1 = 2 * (regS6 3).1) (heq_3_1 : (p 3).2 + (p 4).2 = 2 * (regS6 3).2) (heq_4_0 : (p 4).1 + (p 0).1 = 2 * (regS6 4).1) (heq_4_1 : (p 4).2 + (p 0).2 = 2 * (regS6 4).2)
    : (7 : ℝ) ≤ shS5 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0 + (((-1 : ℝ) / 2)) * heq_3_0 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1 + (((-1 : ℝ) / 2)) * heq_3_1 + (((1 : ℝ) / 2)) * heq_4_1
  have hx_1_0 : (p 1).1 = ((3 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0 + (((1 : ℝ) / 2)) * heq_3_0 + (((-1 : ℝ) / 2)) * heq_4_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1 + (((1 : ℝ) / 2)) * heq_3_1 + (((-1 : ℝ) / 2)) * heq_4_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0 + (((-1 : ℝ) / 2)) * heq_3_0 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1 + (((-1 : ℝ) / 2)) * heq_3_1 + (((1 : ℝ) / 2)) * heq_4_1
  have hx_3_0 : (p 3).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_2_0 + (((1 : ℝ) / 2)) * heq_3_0 + (((-1 : ℝ) / 2)) * heq_4_0
  have hx_3_1 : (p 3).2 = (1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + (((1 : ℝ) / 2)) * heq_2_1 + (((1 : ℝ) / 2)) * heq_3_1 + (((-1 : ℝ) / 2)) * heq_4_1
  have hx_4_0 : (p 4).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_2_0 + (((1 : ℝ) / 2)) * heq_3_0 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_4_1 : (p 4).2 = (-1 : ℝ) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1 + (((1 : ℝ) / 2)) * heq_3_1 + (((1 : ℝ) / 2)) * heq_4_1
  have hsh_eq : shS5 p = (8 : ℝ) := by
    dsimp only [shS5]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1, hx_4_0, hx_4_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m5_V0_V1_V2_V3_E4 (p : Fin 5 → ℝ × ℝ)
    (hnn : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS5 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 2).2) (heq_3_0 : (p 3).1 + (p 4).1 = 2 * (regS6 3).1) (heq_3_1 : (p 3).2 + (p 4).2 = 2 * (regS6 3).2) (heq_4_4 : detS (regS6 4) (regS6 5) (p 4) = 0) (heq_4_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS5 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (2 : ℝ) + ((1 : ℝ)) * (p 4).1 := by
    linear_combination ((1 : ℝ)) * heq_0_0 + ((-1 : ℝ)) * heq_1_0 + ((1 : ℝ)) * heq_2_0 + ((-1 : ℝ)) * heq_3_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_2_1 + ((-1 : ℝ)) * heq_3_1 + ((1 : ℝ)) * heq_4_4
  have hx_1_0 : (p 1).1 = (0 : ℝ) + ((-1 : ℝ)) * (p 4).1 := by
    linear_combination ((1 : ℝ)) * heq_1_0 + ((-1 : ℝ)) * heq_2_0 + ((1 : ℝ)) * heq_3_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_1_1 + ((-1 : ℝ)) * heq_2_1 + ((1 : ℝ)) * heq_3_1 + ((-1 : ℝ)) * heq_4_4
  have hx_2_0 : (p 2).1 = (1 : ℝ) + ((1 : ℝ)) * (p 4).1 := by
    linear_combination ((1 : ℝ)) * heq_2_0 + ((-1 : ℝ)) * heq_3_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_2_1 + ((-1 : ℝ)) * heq_3_1 + ((1 : ℝ)) * heq_4_4
  have hx_3_0 : (p 3).1 = (-2 : ℝ) + ((-1 : ℝ)) * (p 4).1 := by
    linear_combination ((1 : ℝ)) * heq_3_0
  have hx_3_1 : (p 3).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_3_1 + ((-1 : ℝ)) * heq_4_4
  have hx_4_1 : (p 4).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_4
  have hsh_eq : shS5 p = (8 : ℝ) := by
    dsimp only [shS5]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1, hx_4_1]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m5_V0_V1_V2_E3_E4 (p : Fin 5 → ℝ × ℝ)
    (hnn : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS5 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_0 : (p 2).1 + (p 3).1 = 2 * (regS6 2).1) (heq_2_1 : (p 2).2 + (p 3).2 = 2 * (regS6 2).2) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_4 : detS (regS6 3) (regS6 4) (p 4) = 0) (heq_4_4 : detS (regS6 4) (regS6 5) (p 4) = 0) (heq_4_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS5 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((3 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((1 : ℝ) / 2)) * heq_0_1 + ((-1 : ℝ)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_0 + (((1 : ℝ) / 2)) * heq_2_1 + ((-1 : ℝ)) * heq_3_3 + (((-1 : ℝ) / 2)) * heq_4_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_0
  have hx_1_0 : (p 1).1 = ((1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_0 + (((-1 : ℝ) / 2)) * heq_2_1 + ((1 : ℝ)) * heq_3_3 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_4_0
  have hx_2_0 : (p 2).1 = ((1 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + (((-1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_0 + (((1 : ℝ) / 2)) * heq_2_1 + ((-1 : ℝ)) * heq_3_3 + (((-1 : ℝ) / 2)) * heq_4_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_4_0
  have hx_3_0 : (p 3).1 = ((-3 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + (((-1 : ℝ) / 2)) * heq_2_1 + ((1 : ℝ)) * heq_3_3 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_3_1 : (p 3).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_2_1 + ((-1 : ℝ)) * heq_4_0
  have hx_4_0 : (p 4).1 = ((-1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_3_4 + (((-1 : ℝ) / 2)) * heq_4_4
  have hx_4_1 : (p 4).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_4
  have hsh_eq : shS5 p = (8 : ℝ) := by
    dsimp only [shS5]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1, hx_4_0, hx_4_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m5_V0_V1_E2_E3_E4 (p : Fin 5 → ℝ × ℝ)
    (hnn : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS5 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_0 : (p 1).1 + (p 2).1 = 2 * (regS6 1).1) (heq_1_1 : (p 1).2 + (p 2).2 = 2 * (regS6 1).2) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_4 : detS (regS6 3) (regS6 4) (p 4) = 0) (heq_4_4 : detS (regS6 4) (regS6 5) (p 4) = 0) (heq_4_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS5 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_0_1 + ((-1 : ℝ)) * heq_1_0 + (((1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_2 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_0
  have hx_1_0 : (p 1).1 = ((3 : ℝ) / 2) := by
    linear_combination (((1 : ℝ) / 2)) * heq_0_1 + ((1 : ℝ)) * heq_1_0 + (((-1 : ℝ) / 2)) * heq_1_1 + ((-1 : ℝ)) * heq_2_2 + (((-1 : ℝ) / 2)) * heq_4_0
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((-1 : ℝ)) * heq_4_0
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1 + ((1 : ℝ)) * heq_2_2 + (((1 : ℝ) / 2)) * heq_4_0
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1 + ((1 : ℝ)) * heq_4_0
  have hx_3_0 : (p 3).1 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_3
  have hx_4_0 : (p 4).1 = ((-1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_3_4 + (((-1 : ℝ) / 2)) * heq_4_4
  have hx_4_1 : (p 4).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_4
  have hsh_eq : shS5 p = (7 : ℝ) := by
    dsimp only [shS5]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1, hx_4_0, hx_4_1]
    norm_num
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m5_V0_E1_E2_E3_E4 (p : Fin 5 → ℝ × ℝ)
    (hnn : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS5 p)
    (heq_0_0 : (p 0).1 + (p 1).1 = 2 * (regS6 0).1) (heq_0_1 : (p 0).2 + (p 1).2 = 2 * (regS6 0).2) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_4 : detS (regS6 3) (regS6 4) (p 4) = 0) (heq_4_4 : detS (regS6 4) (regS6 5) (p 4) = 0) (heq_4_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS5 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = (2 : ℝ) + ((-1 : ℝ)) * (p 1).1 := by
    linear_combination ((1 : ℝ)) * heq_0_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_0_1 + ((1 : ℝ)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_3
  have hx_4_0 : (p 4).1 = ((-1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_3_4 + (((-1 : ℝ) / 2)) * heq_4_4
  have hx_4_1 : (p 4).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_4
  have hsh_eq : shS5 p = (7 : ℝ) := by
    dsimp only [shS5]; rw [hx_0_0, hx_0_1, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1, hx_4_0, hx_4_1]
    ring
  rw [hsh_eq]; try linarith only []

lemma cfg_n6_m5_E0_E1_E2_E3_E4 (p : Fin 5 → ℝ × ℝ)
    (hnn : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regS6 k))
    (hsh_pos : 0 < shS5 p)
    (heq_0_0 : detS (regS6 0) (regS6 1) (p 0) = 0) (heq_0_1 : detS (regS6 0) (regS6 1) (p 1) = 0) (heq_1_1 : detS (regS6 1) (regS6 2) (p 1) = 0) (heq_1_2 : detS (regS6 1) (regS6 2) (p 2) = 0) (heq_2_2 : detS (regS6 2) (regS6 3) (p 2) = 0) (heq_2_3 : detS (regS6 2) (regS6 3) (p 3) = 0) (heq_3_3 : detS (regS6 3) (regS6 4) (p 3) = 0) (heq_3_4 : detS (regS6 3) (regS6 4) (p 4) = 0) (heq_4_4 : detS (regS6 4) (regS6 5) (p 4) = 0) (heq_4_0 : detS (regS6 4) (regS6 5) (p 0) = 0)
    : (7 : ℝ) ≤ shS5 p := by
  simp only [regS6, detS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hx_0_0 : (p 0).1 = ((3 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_0 + (((-1 : ℝ) / 2)) * heq_4_0
  have hx_0_1 : (p 0).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_0
  have hx_1_0 : (p 1).1 = ((1 : ℝ) / 2) := by
    linear_combination ((-1 : ℝ)) * heq_0_1 + (((1 : ℝ) / 2)) * heq_1_1
  have hx_1_1 : (p 1).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_1
  have hx_2_0 : (p 2).1 = ((-1 : ℝ) / 2) := by
    linear_combination (((-1 : ℝ) / 2)) * heq_1_2 + ((1 : ℝ)) * heq_2_2
  have hx_2_1 : (p 2).2 = (1 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_1_2
  have hx_3_0 : (p 3).1 = (-1 : ℝ) := by
    linear_combination (((1 : ℝ) / 2)) * heq_2_3 + (((1 : ℝ) / 2)) * heq_3_3
  have hx_3_1 : (p 3).2 = (0 : ℝ) := by
    linear_combination ((-1 : ℝ)) * heq_2_3 + ((1 : ℝ)) * heq_3_3
  have hx_4_0 : (p 4).1 = ((-1 : ℝ) / 2) := by
    linear_combination ((1 : ℝ)) * heq_3_4 + (((-1 : ℝ) / 2)) * heq_4_4
  have hx_4_1 : (p 4).2 = (-1 : ℝ) := by
    linear_combination ((1 : ℝ)) * heq_4_4
  have hsh_eq : shS5 p = (7 : ℝ) := by
    dsimp only [shS5]; rw [hx_0_0, hx_0_1, hx_1_0, hx_1_1, hx_2_0, hx_2_1, hx_3_0, hx_3_1, hx_4_0, hx_4_1]
    norm_num
  rw [hsh_eq]; try linarith only []


/-! ### Module S5a -/

private lemma fin_pred_val' {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (i.val + k - 1) % k = if i.val = 0 then k - 1 else i.val - 1 := by
  have hi := i.isLt; split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_succ_val' {k : ℕ} (i : Fin k) :
    (i.val + 1) % k = if i.val + 1 = k then 0 else i.val + 1 := by
  have hi := i.isLt; split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_mod_succ' {k : ℕ} (a i : ℕ) :
    (a + (i + 1) % k) % k = ((a + i) % k + 1) % k := by
  rw [Nat.add_mod a ((i + 1) % k) k, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((a + i) % k) 1 k, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma cross_smul_left (t : ℝ) (u v : E2) : cross (t • u) v = t * cross u v := by
  unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-! ## Section 5a: Compactness, shifting, midpoint theorem, and side labeling -/

noncomputable def shoelace {m : ℕ} (hm : 0 < m) (p : Fin m → E2) : ℝ :=
  ∑ i : Fin m, cross (p i) (p ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)

lemma regV_inradius_mem {n : ℕ} (hn : 5 ≤ n) {y : E2} (hy : ‖y‖ ≤ 1 / 2) :
    y ∈ convexHull ℝ (Set.range (regV n)) := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [mem_convexHull_ccw_iff hn3 (regV_isCCWAll hn3)]
  intro i
  set α : ℝ := 2 * Real.pi * (i.val : ℝ) / n
  set θ : ℝ := Real.pi / n
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hn_pos
  have hθ_lt : θ < Real.pi / 3 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos]) hθ_lt.le
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  set β : ℝ := 2 * Real.pi * (((i.val + 1) % n : ℕ) : ℝ) / n
  have hβ_eq : Real.cos β = Real.cos (α + 2 * θ) ∧ Real.sin β = Real.sin (α + 2 * θ) := by
    by_cases hw : i.val + 1 < n
    · have : β = α + 2 * θ := by
        dsimp [α, β, θ]; rw [Nat.mod_eq_of_lt hw]; push_cast; ring
      rw [this]; exact ⟨rfl, rfl⟩
    · have hi : i.val = n - 1 := by omega
      have : α + 2 * θ = β + 2 * Real.pi := by
        dsimp [α, β, θ]; rw [show i.val + 1 = n by omega, Nat.mod_self, hi,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_zero]
        field_simp [hn_pos.ne']; ring
      rw [this, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩
  have hdet : triDet (regV n i) (regV n ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) y =
      2 * Real.sin θ * (Real.cos θ - (y 0 * Real.cos (α + θ) + y 1 * Real.sin (α + θ))) := by
    dsimp [regV]; unfold triDet cross
    simp only [PiLp.sub_apply, mkE_zero, mkE_one]
    change (Real.cos β - Real.cos α) * (y 1 - Real.sin α) - (Real.sin β - Real.sin α) * (y 0 - Real.cos α) = _
    set γ := α + θ
    have hα_g : α = γ - θ := by dsimp [γ]; ring
    have hβ_g : α + 2 * θ = γ + θ := by dsimp [γ]; ring
    rw [hβ_eq.1, hβ_eq.2, hβ_g]
    simp only [hα_g, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    have hsc1 := Real.sin_sq_add_cos_sq γ
    linear_combination 2 * Real.sin θ * Real.cos θ * hsc1
  rw [hdet]
  have hcs : y 0 * Real.cos (α + θ) + y 1 * Real.sin (α + θ) ≤ ‖y‖ := by
    have hsq : (y 0 * Real.cos (α + θ) + y 1 * Real.sin (α + θ)) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq (α + θ)
      nlinarith [sq_nonneg (y 0 * Real.sin (α + θ) - y 1 * Real.cos (α + θ))]
    have hnrm : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg y]
  nlinarith

lemma norm_le_shoelace_of_contains_reg {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    {p : Fin m → E2} (hp : IsCCWAll p)
    (hsub : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range p)) (j : Fin m) :
    ‖p j‖ ≤ shoelace (by omega) p := by
  by_cases hz : p j = 0
  · rw [hz, norm_zero]
    have hvol := volume_ccw_polygon hm hp
    have hpos : 0 < shoelace (by omega) p := by
      rw [shoelace, ← shoelace_eq_fan hm p]
      exact Finset.sum_pos (fun i _ => hp _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact hpos.le
  · have hnr : 0 < ‖p j‖ := norm_pos_iff.mpr hz
    set u : E2 := (1 / (2 * ‖p j‖)) • mkE (-(p j 1)) (p j 0)
    have hun : ‖u‖ = 1 / 2 := by
      have hsq : ‖u‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hp_sq : p j 0 ^ 2 + p j 1 ^ 2 = ‖p j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        simp only [u, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one, Real.norm_eq_abs, sq_abs]
        field_simp [hnr.ne']; nlinarith
      nlinarith [norm_nonneg u]
    have hu_mem : u ∈ convexHull ℝ (Set.range p) := hsub (regV_inradius_mem hn (by rw [hun]))
    have hnu_mem : -u ∈ convexHull ℝ (Set.range p) := hsub (regV_inradius_mem hn (by rw [norm_neg, hun]))
    have htri_sub : convexHull ℝ ({p j, u, -u} : Set E2) ⊆ convexHull ℝ (Set.range p) :=
      convexHull_min (by
        rintro x (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ ⟨j, rfl⟩
        · exact hu_mem
        · exact hnu_mem) (convex_convexHull ℝ _)
    have hle := measure_mono (μ := volume) htri_sub
    rw [volume_triangle, volume_ccw_polygon hm hp] at hle
    have hdet : |triDet (p j) u (-u)| = ‖p j‖ := by
      have hd : triDet (p j) u (-u) = ‖p j‖ := by
        dsimp [u]; unfold triDet cross
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkE_zero, mkE_one]
        have hp_sq : p j 0 ^ 2 + p j 1 ^ 2 = ‖p j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        field_simp [hnr.ne']; nlinarith
      rw [hd, abs_of_pos hnr]
    rw [hdet] at hle
    have hpos : 0 ≤ shoelace (by omega) p / 2 := by
      have hsh : 0 < shoelace (by omega) p := by
        rw [shoelace, ← shoelace_eq_fan hm p]
        exact Finset.sum_pos (fun i _ => hp _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      linarith
    have := (ENNReal.ofReal_le_ofReal_iff hpos).mp hle
    linarith

lemma prune_to_vertexSet (S : Finset E2) :
    ∃ T ⊆ S, convexHull ℝ (T : Set E2) = convexHull ℝ (S : Set E2) ∧ IsVertexSet T.card T := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hred : ∃ p ∈ S, p ∈ convexHull ℝ ((S : Set E2) \ {p})
    · rcases hred with ⟨p, hpS, hp_in⟩
      have hcard : (S.erase p).card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem hpS
      rcases ih (S.erase p).card hcard (S.erase p) rfl with ⟨T, hTsub, hThull, hTv⟩
      refine ⟨T, hTsub.trans (Finset.erase_subset p S), ?_, hTv⟩
      rw [hThull]
      refine Set.Subset.antisymm (convexHull_mono (by simp [Finset.coe_erase])) ?_
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simpa [Finset.coe_erase] using hp_in
      · exact subset_convexHull ℝ _ (by simp [Finset.coe_erase, hx, hxp])
    · push Not at hred
      exact ⟨S, Finset.Subset.refl _, rfl, rfl, hred⟩

lemma volume_le_zero_of_card_le_two {T : Finset E2} (hT : T.card ≤ 2) :
    volume (convexHull ℝ (T : Set E2)) = 0 := by
  rcases Nat.le_succ_iff.mp (Nat.le_succ_of_le hT) with _ | _
  all_goals
    by_cases h0 : T.card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp
    · by_cases h1 : T.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
        simpa [convexHull_singleton] using measure_singleton a
      · have h2 : T.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨a, b, _, rfl⟩
        have := volume_triangle a b a
        simpa [show ({a, b, a} : Set E2) = {a, b} by ext; simp; tauto,
          show triDet a b a = 0 by simp [triDet, cross]] using this

lemma exists_min_circum_gon {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    (hne_ex : ∃ p : Fin m → E2, IsCCWAll p ∧ convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range p)) :
    ∃ (m' : ℕ) (q : Fin m' → E2) (hm3 : 3 ≤ m'), m' ≤ m ∧ IsCCWAll q ∧
      convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range q) ∧
      ∀ (k : ℕ) (r : Fin k → E2) (hk3 : 3 ≤ k), k ≤ m → IsCCWAll r →
        convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range r) →
        shoelace (by omega) q ≤ shoelace (by omega) r := by
  let Good (k : ℕ) (r : Fin k → E2) : Prop :=
    3 ≤ k ∧ k ≤ m ∧ IsCCWAll r ∧ convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range r)
  let V : Set ℝ := {A | ∃ (k : ℕ) (hk : 3 ≤ k) (r : Fin k → E2), Good k r ∧ A = shoelace (by omega) r}
  have hVne : V.Nonempty := by
    rcases hne_ex with ⟨p, hp, hsub⟩
    exact ⟨shoelace (by omega) p, m, hm, p, ⟨hm, le_rfl, hp, hsub⟩, rfl⟩
  have hreg_pos : 0 < shoelace (by omega) (regV n) := by
    rw [shoelace, shoelace_regV (by omega)]
    have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by exact_mod_cast (by omega : 0 < n))
      (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith [Real.pi_pos]) (by exact_mod_cast (by omega : 0 < n)))
        ((div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n))).mpr (by nlinarith only [h5n, Real.pi_pos])))
  have hVbdd : BddBelow V := by
    refine ⟨shoelace (by omega) (regV n), ?_⟩
    rintro A ⟨k, hk, r, ⟨hk3, _, hr, hsub⟩, rfl⟩
    have hle := measure_mono (μ := volume) hsub
    rw [volume_ccw_polygon (by omega) (regV_isCCWAll (by omega)), volume_ccw_polygon hk3 hr] at hle
    have hsh_nn : 0 ≤ shoelace (by omega) r / 2 := by
      have : 0 < shoelace (by omega) r := by
        rw [shoelace, ← shoelace_eq_fan hk3 r]
        exact Finset.sum_pos (fun i _ => hr _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      linarith
    have hle' := (ENNReal.ofReal_le_ofReal_iff (by dsimp only [shoelace] at hsh_nn; exact hsh_nn)).mp hle
    dsimp only [shoelace]; linarith only [hle']
  set I := sInf V
  have hI_le : ∀ A ∈ V, I ≤ A := fun A hA => csInf_le hVbdd hA
  have hseq : ∀ t : ℕ, ∃ A ∈ V, A < I + 1 / ((t : ℝ) + 1) := fun t =>
    exists_lt_of_csInf_lt hVne (by linarith [show 0 < 1 / ((t : ℝ) + 1) by positivity])
  choose Aseq hAseq_mem hAseq_lt using hseq
  choose kseq hkseq rseq hgood_seq hAseq_eq using hAseq_mem
  -- Pigeonhole on kseq t ∈ Finset.Icc 3 m
  have hfin_k : Set.Finite (Finset.Icc 3 m : Set ℕ) := Finset.finite_toSet _
  have hinf_k : ∃ k : ℕ, 3 ≤ k ∧ k ≤ m ∧ ({t : ℕ | kseq t = k}).Infinite := by
    by_contra hall; push Not at hall
    have hcov : (Set.univ : Set ℕ) ⊆ ⋃ k ∈ Finset.Icc 3 m, {t : ℕ | kseq t = k} := by
      intro t _
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨(hgood_seq t).1, (hgood_seq t).2.1⟩) rfl
    have hfin_u : (⋃ k ∈ Finset.Icc 3 m, {t : ℕ | kseq t = k}).Finite :=
      (Finset.finite_toSet _).biUnion fun k hk =>
        hall k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    exact Set.infinite_univ (hfin_u.subset hcov)
  rcases hinf_k with ⟨k0, hk0_3, hk0_m, hinf0⟩
  let φ0 : ℕ → ℕ := Nat.nth (fun t => kseq t = k0)
  have hφ0_mem : ∀ t : ℕ, kseq (φ0 t) = k0 := fun t => Nat.nth_mem_of_infinite hinf0 t
  have hφ0_strict : StrictMono φ0 := Nat.nth_strictMono hinf0
  let pseq : ℕ → Fin k0 → E2 := fun t => (hφ0_mem t) ▸ rseq (φ0 t)
  have hpseq_good : ∀ t : ℕ, Good k0 (pseq t) ∧ shoelace (by omega) (pseq t) < I + 1 / ((t : ℝ) + 1) := by
    intro t
    have hgp := hgood_seq (φ0 t)
    have hle_t : (t : ℝ) ≤ (φ0 t : ℝ) := by exact_mod_cast hφ0_strict.id_le t
    have hlt_a := hAseq_lt (φ0 t)
    rw [hAseq_eq (φ0 t)] at hlt_a
    have hinv : 1 / ((φ0 t : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcast : ∀ (k' : ℕ) (he : k' = k0) (r' : Fin k' → E2), Good k' r' → shoelace (by have := hgp.1; omega) r' < I + 1 / ((φ0 t : ℝ) + 1) →
        Good k0 (he ▸ r') ∧ shoelace (by omega) (he ▸ r') < I + 1 / ((t : ℝ) + 1) := by
      rintro _ rfl r' hg hl; exact ⟨hg, lt_of_lt_of_le hl (by linarith)⟩
    exact hcast (kseq (φ0 t)) (hφ0_mem t) (rseq (φ0 t)) hgp hlt_a
  -- Uniform norm bound R := I + 1
  have hpseq_bdd : ∀ t : ℕ, ∀ j : Fin k0, pseq t j ∈ Metric.closedBall (0 : E2) (I + 1) := by
    intro t j
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_le_shoelace_of_contains_reg hn hk0_3 (hpseq_good t).1.2.2.1 (hpseq_good t).1.2.2.2 j
    have h2 := (hpseq_good t).2
    have h3 : 1 / ((t : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ t by positivity]) (by positivity)
    linarith
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin k0 => Metric.closedBall (0 : E2) (I + 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 (I + 1)
  rcases hK.tendsto_subseq (fun t j _ => hpseq_bdd t j) with ⟨pstar, _, ψ, hψ_strict, hp_tend⟩
  have hpt_tend : ∀ j : Fin k0, Filter.Tendsto (fun t => pseq (ψ t) j) Filter.atTop (nhds (pstar j)) :=
    fun j => tendsto_pi_nhds.mp hp_tend j
  have hsh_tend : Filter.Tendsto (fun t => shoelace (by omega) (pseq (ψ t))) Filter.atTop
      (nhds (shoelace (by omega) pstar)) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    unfold cross
    exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.tendsto.comp (hpt_tend j)).mul
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.tendsto.comp (hpt_tend _))).sub
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.tendsto.comp (hpt_tend j)).mul
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.tendsto.comp (hpt_tend _)))
  have hsh_eq : shoelace (by omega) pstar = I := by
    refine le_antisymm ?_ ?_
    · have hlim_I : Filter.Tendsto (fun t : ℕ => I + 1 / ((t : ℝ) + 1)) Filter.atTop (nhds I) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine le_of_tendsto_of_tendsto hsh_tend hlim_I ?_
      refine Filter.Eventually.of_forall fun t => ?_
      have h1 := (hpseq_good (ψ t)).2
      have hle_t : (t : ℝ) ≤ (ψ t : ℝ) := by exact_mod_cast hψ_strict.id_le t
      have hinv : 1 / ((ψ t : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith only [hle_t])
      linarith only [h1, hinv]
    · refine ge_of_tendsto hsh_tend (Filter.Eventually.of_forall fun t => ?_)
      exact hI_le _ ⟨k0, hk0_3, pseq (ψ t), (hpseq_good (ψ t)).1, rfl⟩
  have htd_tend : ∀ a b c : E2, ∀ fa fb fc : ℕ → E2,
      Filter.Tendsto fa Filter.atTop (nhds a) → Filter.Tendsto fb Filter.atTop (nhds b) →
      Filter.Tendsto fc Filter.atTop (nhds c) →
      Filter.Tendsto (fun t => triDet (fa t) (fb t) (fc t)) Filter.atTop (nhds (triDet a b c)) := by
    intro a b c fa fb fc ha hb hc
    unfold triDet cross; simp only [PiLp.sub_apply]
    have c0 : ∀ {x} {fx : ℕ → E2}, Filter.Tendsto fx Filter.atTop (nhds x) →
        Filter.Tendsto (fun t => fx t 0) Filter.atTop (nhds (x 0)) :=
      fun h => (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.tendsto.comp h
    have c1 : ∀ {x} {fx : ℕ → E2}, Filter.Tendsto fx Filter.atTop (nhds x) →
        Filter.Tendsto (fun t => fx t 1) Filter.atTop (nhds (x 1)) :=
      fun h => (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.tendsto.comp h
    exact (((c0 hb).sub (c0 ha)).mul ((c1 hc).sub (c1 ha))).sub (((c1 hb).sub (c1 ha)).mul ((c0 hc).sub (c0 ha)))
  have hreg_in : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range pstar) := by
    -- Wait: show every regV n k lies in ⋃ i, Δ(pstar 0, pstar (i+1), pstar (i+2)) ⊆ convexHull (range pstar)!
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨k, rfl⟩
    have hmem_fan : ∀ t : ℕ, ∃ i : Fin (k0 - 2),
        regV n k ∈ convexHull ℝ ({pseq (ψ t) ⟨0, by omega⟩, pseq (ψ t) ⟨i.val + 1, by omega⟩,
          pseq (ψ t) ⟨i.val + 2, by omega⟩} : Set E2) := by
      intro t
      have hin := (hpseq_good (ψ t)).1.2.2.2 (subset_convexHull ℝ _ ⟨k, rfl⟩)
      rw [mem_convexHull_ccw_iff hk0_3 (hpseq_good (ψ t)).1.2.2.1] at hin
      have h01 : 0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨1, by omega⟩) (regV n k) := by
        have h0 := hin ⟨0, by omega⟩
        rw [show (⟨((0 : ℕ) + 1) % k0, Nat.mod_lt _ (by omega)⟩ : Fin k0) = ⟨1, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (show 1 < k0 by omega))] at h0
        exact h0
      have h0last : 0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (regV n k) (pseq (ψ t) ⟨k0 - 1, by omega⟩) := by
        rw [← triDet_cyclic (pseq (ψ t) ⟨k0 - 1, by omega⟩)]
        simpa [show (k0 - 1 + 1) % k0 = 0 by rw [show k0 - 1 + 1 = k0 by omega, Nat.mod_self]] using hin ⟨k0 - 1, by omega⟩
      have hgoal : ∀ d m : ℕ, 1 ≤ m → (hmk : m ≤ k0 - 2) → k0 - 2 - m = d →
          0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨m, by omega⟩) (regV n k) →
          ∃ (j : ℕ) (_ : m ≤ j) (hj : j ≤ k0 - 2),
            0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨j, by omega⟩) (regV n k) ∧
            0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (regV n k) (pseq (ψ t) ⟨j + 1, by omega⟩) := by
        intro d; induction d with
        | zero =>
          intro m _ hmk hd hpm
          exact ⟨m, le_rfl, hmk, hpm, by simpa [show m + 1 = k0 - 1 by omega] using h0last⟩
        | succ d ih =>
          intro m hm1 hmk hd hpm
          by_cases hnext : 0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨m + 1, by omega⟩) (regV n k)
          · rcases ih (m + 1) (by omega) (by omega) (by omega) hnext with ⟨j, hmj, hjk, hj1, hj2⟩
            exact ⟨j, by omega, hjk, hj1, hj2⟩
          · exact ⟨m, le_rfl, hmk, hpm, by rw [triDet_swap23]; linarith⟩
      rcases hgoal (k0 - 2 - 1) 1 le_rfl (by omega) rfl h01 with ⟨j, h1j, hjk, hj1, hj2⟩
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      simp only [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
      exact (mem_convexHull_triangle_iff ((hpseq_good (ψ t)).1.2.2.1 ⟨0, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))).mpr
        ⟨hj1, by simpa [Nat.mod_eq_of_lt (show j + 1 < k0 by omega)] using hin ⟨j, by omega⟩, by rwa [triDet_cyclic]⟩
    choose iseq hiseq using hmem_fan
    have hinf_i : ∃ i : Fin (k0 - 2), {t : ℕ | iseq t = i}.Infinite := by
      by_contra hall; push Not at hall
      exact Set.infinite_univ ((Set.finite_iUnion hall).subset (fun t _ => Set.mem_iUnion.mpr ⟨iseq t, rfl⟩))
    rcases hinf_i with ⟨i0, hinf_i0⟩
    let τ := Nat.nth (fun t => iseq t = i0)
    have hτ_strict : StrictMono τ := Nat.nth_strictMono hinf_i0
    have hτ_eq : ∀ t, iseq (τ t) = i0 := fun t => Nat.nth_mem_of_infinite hinf_i0 t
    have hweights : ∀ t, ∃ w : Fin 3 → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
        regV n k = w 0 • pseq (ψ (τ t)) ⟨0, by omega⟩ + w 1 • pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ +
          w 2 • pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ := by
      intro t
      have hm := hiseq (τ t); rw [hτ_eq t] at hm
      have htri := (hpseq_good (ψ (τ t))).1.2.2.1 ⟨0, by omega⟩ ⟨i0.val + 1, by omega⟩ ⟨i0.val + 2, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      rcases (mem_convexHull_triangle_iff htri).mp hm with ⟨h1, h2, h3⟩
      set α := triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (regV n k) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) /
        triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩)
      set β := triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (regV n k) /
        triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩)
      refine ⟨![1 - α - β, α, β], ?_, by simp [Fin.sum_univ_three]; ring, by
        have hcr := cramer2 (u := pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩)
          (v := pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩)
          (w := regV n k - pseq (ψ (τ t)) ⟨0, by omega⟩) htri.ne'
        have hα_eq : cross (regV n k - pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) =
            triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (regV n k) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) := rfl
        have hβ_eq : cross (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) (regV n k - pseq (ψ (τ t)) ⟨0, by omega⟩) =
            triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (regV n k) := rfl
        rw [hα_eq, hβ_eq] at hcr
        change regV n k = (1 - α - β) • pseq (ψ (τ t)) ⟨0, by omega⟩ + α • pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ + β • pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩
        change regV n k - pseq (ψ (τ t)) ⟨0, by omega⟩ = α • (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) + β • (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) at hcr
        refine extE ?_ ?_
        · have h0 := congrArg (fun x : E2 => x 0) hcr
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
          linarith only [h0]
        · have h1 := congrArg (fun x : E2 => x 1) hcr
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
          linarith only [h1]⟩
      intro r; fin_cases r
      · have : 1 - α - β = triDet (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) (regV n k) /
            triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) := by
          dsimp [α, β]; field_simp [htri.ne']; unfold triDet cross; simp only [PiLp.sub_apply]; ring
        change 0 ≤ 1 - α - β; rw [this]; exact div_nonneg h2 htri.le
      · change 0 ≤ α; exact div_nonneg (by rwa [triDet_cyclic, triDet_cyclic]) htri.le
      · change 0 ≤ β; exact div_nonneg h1 htri.le
    choose wseq hw_nn hw_sum hw_eq using hweights
    have hWK : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    rcases hWK.tendsto_subseq (fun t r _ => ⟨hw_nn t r, by
        have := Finset.single_le_sum (fun x _ => hw_nn t x) (Finset.mem_univ r); linarith [hw_sum t]⟩) with
      ⟨wstar, hwstar_mem, ρ, hρ_strict, hw_tend⟩
    have hw_c : ∀ r : Fin 3, Filter.Tendsto (fun t => wseq (ρ t) r) Filter.atTop (nhds (wstar r)) :=
      fun r => (tendsto_pi_nhds.mp hw_tend) r
    have hpt_sub : ∀ j : Fin k0, Filter.Tendsto (fun t => pseq (ψ (τ (ρ t))) j) Filter.atTop (nhds (pstar j)) :=
      fun j => (hpt_tend j).comp (hτ_strict.tendsto_atTop.comp hρ_strict.tendsto_atTop)
    have hlim_eq : regV n k = wstar 0 • pstar ⟨0, by omega⟩ + wstar 1 • pstar ⟨i0.val + 1, by omega⟩ +
        wstar 2 • pstar ⟨i0.val + 2, by omega⟩ := by
      refine tendsto_nhds_unique (l := (Filter.atTop : Filter ℕ)) tendsto_const_nhds ?_
      have h1 : Filter.Tendsto (fun t => wseq (ρ t) 0 • pseq (ψ (τ (ρ t))) ⟨0, by omega⟩ +
          wseq (ρ t) 1 • pseq (ψ (τ (ρ t))) ⟨i0.val + 1, by omega⟩ +
          wseq (ρ t) 2 • pseq (ψ (τ (ρ t))) ⟨i0.val + 2, by omega⟩) Filter.atTop
          (nhds (wstar 0 • pstar ⟨0, by omega⟩ + wstar 1 • pstar ⟨i0.val + 1, by omega⟩ +
          wstar 2 • pstar ⟨i0.val + 2, by omega⟩)) :=
        (((hw_c 0).smul (hpt_sub _)).add ((hw_c 1).smul (hpt_sub _))).add ((hw_c 2).smul (hpt_sub _))
      exact h1.congr fun t => (hw_eq (ρ t)).symm
    have hws_sum : wstar 0 + wstar 1 + wstar 2 = 1 :=
      tendsto_nhds_unique (((hw_c 0).add (hw_c 1)).add (hw_c 2))
        (tendsto_const_nhds.congr fun t => by have := hw_sum (ρ t); simp [Fin.sum_univ_three] at this; linarith)
    exact convexHull_mono (by rintro y (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
      (mem_convexHull_three_of_weights (hwstar_mem 0 trivial).1 (hwstar_mem 1 trivial).1 (hwstar_mem 2 trivial).1 hws_sum hlim_eq)
  -- Volume upper bound on convexHull (range pstar) via fan cover
  have hvol_le : volume (convexHull ℝ (Set.range pstar)) ≤ ENNReal.ofReal (I / 2) := by
    let Tfan : Fin (k0 - 2) → Set E2 := fun i =>
      convexHull ℝ ({pstar ⟨0, by omega⟩, pstar ⟨i.val + 1, by omega⟩, pstar ⟨i.val + 2, by omega⟩} : Set E2)
    have hcov : convexHull ℝ (Set.range pstar) ⊆ ⋃ i : Fin (k0 - 2), Tfan i := by
      intro x hx
      have hx_fin : x ∈ convexHull ℝ ((Finset.univ.image pstar : Finset E2) : Set E2) := by
        simpa [Finset.coe_image] using hx
      rw [Finset.convexHull_eq] at hx_fin
      rcases hx_fin with ⟨w, hw_nn, hw_sum, hcomb⟩
      let u : Fin k0 → ℝ := fun j => ∑ y ∈ (Finset.univ.image pstar).filter (fun z => z = pstar j), w y
      -- Even simpler: pick x_r ∈ convexHull (range (pseq (ψ r))) using Finset.centerMass!
      let w_fin : Fin k0 → ℝ := fun j => if (Finset.univ.filter fun l : Fin k0 => pstar l = pstar j).min'
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩ = j then w (pstar j) else 0
      have hwf_nn : ∀ j : Fin k0, 0 ≤ w_fin j := fun j => by
        dsimp [w_fin]; split_ifs
        · exact hw_nn _ (Finset.mem_image_of_mem pstar (Finset.mem_univ j))
        · exact le_rfl
      have hwf_sum : ∑ j : Fin k0, w_fin j = 1 := by
        rw [← hw_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image pstar) (g := pstar) (fun j _ => Finset.mem_image_of_mem pstar (Finset.mem_univ j)) w_fin]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨j0, _, rfl⟩
        set F := Finset.univ.filter fun l : Fin k0 => pstar l = pstar j0
        set jm := F.min' ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hjm_mem : jm ∈ F := Finset.min'_mem F _
        have hjm_eq : pstar jm = pstar j0 := (Finset.mem_filter.mp hjm_mem).2
        have : ∑ l ∈ F, w_fin l = w_fin jm :=
          Finset.sum_eq_single jm (fun l hl hne => by
            dsimp [w_fin]
            let Fl : Finset (Fin k0) := Finset.univ.filter fun m : Fin k0 => pstar m = pstar l
            have hFl : Fl.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            have hme : Fl.min' hFl = jm :=
              le_antisymm
                (Finset.min'_le Fl jm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm_eq.trans (Finset.mem_filter.mp hl).2.symm⟩))
                (Finset.min'_le F _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem Fl hFl)).2.trans (Finset.mem_filter.mp hl).2⟩))
            rw [if_neg (by change Fl.min' hFl ≠ l; rw [hme]; exact hne.symm)])
            (fun h => absurd hjm_mem h)
        rw [this]; dsimp [w_fin]
        let Fj : Finset (Fin k0) := Finset.univ.filter fun m : Fin k0 => pstar m = pstar jm
        have hFj : Fj.Nonempty := ⟨jm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hme : Fj.min' hFj = jm :=
          le_antisymm
            (Finset.min'_le Fj jm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
            (Finset.min'_le F _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem Fj hFj)).2.trans hjm_eq⟩))
        rw [if_pos (show Fj.min' hFj = jm from hme), hjm_eq]
      have hwf_comb : ∑ j : Fin k0, w_fin j • pstar j = x := by
        rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := pstar) (t := Finset.univ.image pstar)
          (fun j _ => Finset.mem_image_of_mem pstar (Finset.mem_univ j))]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨j0, _, rfl⟩
        set F := Finset.univ.filter fun l : Fin k0 => pstar l = pstar j0
        set jm := F.min' ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hjm_mem : jm ∈ F := Finset.min'_mem F _
        have hjm_eq : pstar jm = pstar j0 := (Finset.mem_filter.mp hjm_mem).2
        have : ∑ l ∈ F, w_fin l • pstar l = w_fin jm • pstar jm :=
          Finset.sum_eq_single jm (fun l hl hne => by
            dsimp [w_fin]
            let Fl : Finset (Fin k0) := Finset.univ.filter fun m : Fin k0 => pstar m = pstar l
            have hFl : Fl.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            have hme : Fl.min' hFl = jm :=
              le_antisymm
                (Finset.min'_le Fl jm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm_eq.trans (Finset.mem_filter.mp hl).2.symm⟩))
                (Finset.min'_le F _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem Fl hFl)).2.trans (Finset.mem_filter.mp hl).2⟩))
            rw [if_neg (by change Fl.min' hFl ≠ l; rw [hme]; exact hne.symm), zero_smul])
            (fun h => absurd hjm_mem h)
        rw [this]; dsimp [w_fin]
        let Fj : Finset (Fin k0) := Finset.univ.filter fun m : Fin k0 => pstar m = pstar jm
        have hFj : Fj.Nonempty := ⟨jm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hme : Fj.min' hFj = jm :=
          le_antisymm
            (Finset.min'_le Fj jm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
            (Finset.min'_le F _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem Fj hFj)).2.trans hjm_eq⟩))
        rw [if_pos (show Fj.min' hFj = jm from hme), hjm_eq]
      let xr : ℕ → E2 := fun t => ∑ j : Fin k0, w_fin j • pseq (ψ t) j
      have hxr_tend : Filter.Tendsto xr Filter.atTop (nhds x) := by
        rw [← hwf_comb]
        exact tendsto_finsetSum Finset.univ fun j _ => tendsto_const_nhds.smul (hpt_tend j)
      have hxr_mem : ∀ t, ∃ i : Fin (k0 - 2),
          xr t ∈ convexHull ℝ ({pseq (ψ t) ⟨0, by omega⟩, pseq (ψ t) ⟨i.val + 1, by omega⟩,
            pseq (ψ t) ⟨i.val + 2, by omega⟩} : Set E2) := by
        intro t
        have hxin : xr t ∈ convexHull ℝ (Set.range (pseq (ψ t))) :=
          (convex_convexHull ℝ (Set.range (pseq (ψ t)))).sum_mem
            (fun j _ => hwf_nn j) hwf_sum (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
        rw [mem_convexHull_ccw_iff hk0_3 (hpseq_good (ψ t)).1.2.2.1] at hxin
        have h01 : 0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨1, by omega⟩) (xr t) := by
          have h0 := hxin ⟨0, by omega⟩
          rw [show (⟨((0 : ℕ) + 1) % k0, Nat.mod_lt _ (by omega)⟩ : Fin k0) = ⟨1, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (show 1 < k0 by omega))] at h0
          exact h0
        have h0last : 0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (xr t) (pseq (ψ t) ⟨k0 - 1, by omega⟩) := by
          rw [← triDet_cyclic (pseq (ψ t) ⟨k0 - 1, by omega⟩)]
          simpa [show (k0 - 1 + 1) % k0 = 0 by rw [show k0 - 1 + 1 = k0 by omega, Nat.mod_self]] using hxin ⟨k0 - 1, by omega⟩
        have hgoal : ∀ d m : ℕ, 1 ≤ m → (hmk : m ≤ k0 - 2) → k0 - 2 - m = d →
            0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨m, by omega⟩) (xr t) →
            ∃ (j : ℕ) (_ : m ≤ j) (hj : j ≤ k0 - 2),
              0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨j, by omega⟩) (xr t) ∧
              0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (xr t) (pseq (ψ t) ⟨j + 1, by omega⟩) := by
          intro d; induction d with
          | zero => intro m _ hmk hd hpm; exact ⟨m, le_rfl, hmk, hpm, by simpa [show m + 1 = k0 - 1 by omega] using h0last⟩
          | succ d ih =>
            intro m hm1 hmk hd hpm
            by_cases hnext : 0 ≤ triDet (pseq (ψ t) ⟨0, by omega⟩) (pseq (ψ t) ⟨m + 1, by omega⟩) (xr t)
            · rcases ih (m + 1) (by omega) (by omega) (by omega) hnext with ⟨j, hmj, hjk, hj1, hj2⟩
              exact ⟨j, by omega, hjk, hj1, hj2⟩
            · exact ⟨m, le_rfl, hmk, hpm, by rw [triDet_swap23]; linarith⟩
        rcases hgoal (k0 - 2 - 1) 1 le_rfl (by omega) rfl h01 with ⟨j, h1j, hjk, hj1, hj2⟩
        refine ⟨⟨j - 1, by omega⟩, ?_⟩
        simp only [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
        exact (mem_convexHull_triangle_iff ((hpseq_good (ψ t)).1.2.2.1 ⟨0, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))).mpr
          ⟨hj1, by simpa [Nat.mod_eq_of_lt (show j + 1 < k0 by omega)] using hxin ⟨j, by omega⟩, by rwa [triDet_cyclic]⟩
      choose iseq hiseq using hxr_mem
      have hinf_i : ∃ i : Fin (k0 - 2), {t : ℕ | iseq t = i}.Infinite := by
        by_contra hall; push Not at hall
        exact Set.infinite_univ ((Set.finite_iUnion hall).subset (fun t _ => Set.mem_iUnion.mpr ⟨iseq t, rfl⟩))
      rcases hinf_i with ⟨i0, hinf_i0⟩
      let τ := Nat.nth (fun t => iseq t = i0)
      have hτ_strict : StrictMono τ := Nat.nth_strictMono hinf_i0
      have hτ_eq : ∀ t, iseq (τ t) = i0 := fun t => Nat.nth_mem_of_infinite hinf_i0 t
      have hweights : ∀ t, ∃ w : Fin 3 → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
          xr (τ t) = w 0 • pseq (ψ (τ t)) ⟨0, by omega⟩ + w 1 • pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ +
            w 2 • pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ := by
        intro t
        have hm := hiseq (τ t); rw [hτ_eq t] at hm
        have htri := (hpseq_good (ψ (τ t))).1.2.2.1 ⟨0, by omega⟩ ⟨i0.val + 1, by omega⟩ ⟨i0.val + 2, by omega⟩
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
        rcases (mem_convexHull_triangle_iff htri).mp hm with ⟨h1, h2, h3⟩
        set α := triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (xr (τ t)) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) /
          triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩)
        set β := triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (xr (τ t)) /
          triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩)
        refine ⟨![1 - α - β, α, β], ?_, by simp [Fin.sum_univ_three]; ring, by
        have hcr := cramer2 (u := pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩)
          (v := pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩)
          (w := xr (τ t) - pseq (ψ (τ t)) ⟨0, by omega⟩) htri.ne'
        have hα_eq : cross (xr (τ t) - pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) =
            triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (xr (τ t)) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) := rfl
        have hβ_eq : cross (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) (xr (τ t) - pseq (ψ (τ t)) ⟨0, by omega⟩) =
            triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (xr (τ t)) := rfl
        rw [hα_eq, hβ_eq] at hcr
        change xr (τ t) = (1 - α - β) • pseq (ψ (τ t)) ⟨0, by omega⟩ + α • pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ + β • pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩
        change xr (τ t) - pseq (ψ (τ t)) ⟨0, by omega⟩ = α • (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) + β • (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩ - pseq (ψ (τ t)) ⟨0, by omega⟩) at hcr
        refine extE ?_ ?_
        · have h0 := congrArg (fun x : E2 => x 0) hcr
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
          linarith only [h0]
        · have h1 := congrArg (fun x : E2 => x 1) hcr
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
          linarith only [h1]⟩
        intro r; fin_cases r
        · have : 1 - α - β = triDet (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) (xr (τ t)) /
              triDet (pseq (ψ (τ t)) ⟨0, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 1, by omega⟩) (pseq (ψ (τ t)) ⟨i0.val + 2, by omega⟩) := by
            dsimp [α, β]; field_simp [htri.ne']; unfold triDet cross; simp only [PiLp.sub_apply]; ring
          change 0 ≤ 1 - α - β; rw [this]; exact div_nonneg h2 htri.le
        · change 0 ≤ α; exact div_nonneg (by rwa [triDet_cyclic, triDet_cyclic]) htri.le
        · change 0 ≤ β; exact div_nonneg h1 htri.le
      choose wseq hw_nn hw_sum hw_eq using hweights
      rcases (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
          (fun t r _ => ⟨hw_nn t r, by linarith [Finset.single_le_sum (fun x _ => hw_nn t x) (Finset.mem_univ r), hw_sum t]⟩) with
        ⟨wstar, hwstar_mem, ρ, hρ_strict, hw_tend⟩
      have hw_c : ∀ r : Fin 3, Filter.Tendsto (fun t => wseq (ρ t) r) Filter.atTop (nhds (wstar r)) :=
        fun r => (tendsto_pi_nhds.mp hw_tend) r
      have hpt_sub : ∀ j : Fin k0, Filter.Tendsto (fun t => pseq (ψ (τ (ρ t))) j) Filter.atTop (nhds (pstar j)) :=
        fun j => (hpt_tend j).comp (hτ_strict.tendsto_atTop.comp hρ_strict.tendsto_atTop)
      have hlim_eq : x = wstar 0 • pstar ⟨0, by omega⟩ + wstar 1 • pstar ⟨i0.val + 1, by omega⟩ +
          wstar 2 • pstar ⟨i0.val + 2, by omega⟩ := by
        have h1 := hxr_tend.comp (hτ_strict.tendsto_atTop.comp hρ_strict.tendsto_atTop)
        have h2 := (((hw_c 0).smul (hpt_sub ⟨0, by omega⟩)).add ((hw_c 1).smul (hpt_sub ⟨i0.val + 1, by omega⟩))).add ((hw_c 2).smul (hpt_sub ⟨i0.val + 2, by omega⟩))
        exact tendsto_nhds_unique h1 (h2.congr fun t => (hw_eq (ρ t)).symm)
      have hws_sum : wstar 0 + wstar 1 + wstar 2 = 1 :=
        tendsto_nhds_unique (((hw_c 0).add (hw_c 1)).add (hw_c 2))
          (tendsto_const_nhds.congr fun t => by have := hw_sum (ρ t); simp [Fin.sum_univ_three] at this; linarith)
      exact Set.mem_iUnion.mpr ⟨i0, mem_convexHull_three_of_weights
        (hwstar_mem 0 trivial).1 (hwstar_mem 1 trivial).1 (hwstar_mem 2 trivial).1 hws_sum hlim_eq⟩
    have hnn : ∀ i : Fin (k0 - 2),
        0 ≤ triDet (pstar ⟨0, by omega⟩) (pstar ⟨i.val + 1, by omega⟩) (pstar ⟨i.val + 2, by omega⟩) := fun i =>
      ge_of_tendsto (htd_tend _ _ _ _ _ _ (hpt_tend _) (hpt_tend _) (hpt_tend _))
        (Filter.Eventually.of_forall fun t => ((hpseq_good (ψ t)).1.2.2.1 _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)).le)
    calc volume (convexHull ℝ (Set.range pstar))
        ≤ volume (⋃ i : Fin (k0 - 2), Tfan i) := measure_mono hcov
      _ ≤ ∑' i : Fin (k0 - 2), volume (Tfan i) := measure_iUnion_le _
      _ = ∑ i : Fin (k0 - 2), ENNReal.ofReal
            (triDet (pstar ⟨0, by omega⟩) (pstar ⟨i.val + 1, by omega⟩) (pstar ⟨i.val + 2, by omega⟩) / 2) := by
          rw [tsum_fintype]; exact Finset.sum_congr rfl fun i _ => by rw [volume_triangle, abs_of_nonneg (hnn i)]
      _ = ENNReal.ofReal ((∑ i : Fin (k0 - 2),
            triDet (pstar ⟨0, by omega⟩) (pstar ⟨i.val + 1, by omega⟩) (pstar ⟨i.val + 2, by omega⟩)) / 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hnn i) (by norm_num)), ← Finset.sum_div]
      _ = ENNReal.ofReal (I / 2) := by rw [shoelace_eq_fan hk0_3 pstar, ← hsh_eq]; rfl
  -- Prune Finset.univ.image pstar to extreme points Tstar
  rcases prune_to_vertexSet (Finset.univ.image pstar) with ⟨Tstar, hTsub, hThull, hTv⟩
  have hThull' : convexHull ℝ (Tstar : Set E2) = convexHull ℝ (Set.range pstar) := by
    simpa [Finset.coe_image] using hThull
  have hT_card_le : Tstar.card ≤ m :=
    le_trans (Finset.card_le_card hTsub) (le_trans Finset.card_image_le (by simpa using hk0_m))
  have hT_card_ge : 3 ≤ Tstar.card := by
    by_contra hlt; push Not at hlt
    have hv0 : volume (convexHull ℝ (Tstar : Set E2)) = 0 := volume_le_zero_of_card_le_two (by omega)
    have hreg_le := measure_mono (μ := volume) (hThull' ▸ hreg_in)
    rw [hv0, volume_ccw_polygon (by omega) (regV_isCCWAll (by omega))] at hreg_le
    have hle0 : (∑ i : Fin n, cross (regV n i) (regV n ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) / 2 ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (le_antisymm hreg_le zero_le)
    dsimp only [shoelace] at hreg_pos; linarith only [hreg_pos, hle0]
  rcases ccw_order_of_isVertexSet hT_card_ge hTv with ⟨q, hq_img, hq_ccw⟩
  have hq_rng : Set.range q = (Tstar : Set E2) := by ext x; simp [← hq_img]
  have hq_sub : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range q) := by
    rw [hq_rng, hThull']; exact hreg_in
  have hq_le_I : shoelace (by omega) q ≤ I := by
    have h1 := hvol_le
    rw [← hThull', ← hq_rng, volume_ccw_polygon hT_card_ge hq_ccw] at h1
    have hq_pos : 0 < shoelace (by omega) q := by
      rw [shoelace, ← shoelace_eq_fan hT_card_ge q]
      exact Finset.sum_pos (fun i _ => hq_ccw _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hI_ge : shoelace (by omega) (regV n) ≤ I := le_csInf hVne fun A ⟨k, hk, r, ⟨hk3, _, hr, hsub⟩, hA⟩ => by
      rw [hA]; have hm := measure_mono (μ := volume) hsub
      rw [volume_ccw_polygon (by omega) (regV_isCCWAll (by omega)), volume_ccw_polygon hk3 hr] at hm
      have hsr : 0 ≤ shoelace (by omega) r / 2 := by
        have hpr : 0 < shoelace (by omega) r := by
          rw [shoelace, ← shoelace_eq_fan hk3 r]
          exact Finset.sum_pos (fun i _ => hr _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        linarith only [hpr]
      have hm' := (ENNReal.ofReal_le_ofReal_iff (by dsimp only [shoelace] at hsr; exact hsr)).mp hm
      dsimp only [shoelace]; linarith only [hm']
    have hI_nn : 0 ≤ I / 2 := by linarith only [hreg_pos, hI_ge]
    have h1' := (ENNReal.ofReal_le_ofReal_iff hI_nn).mp h1
    dsimp only [shoelace]; linarith only [h1']
  exact ⟨Tstar.card, q, hT_card_ge, hT_card_le, hq_ccw, hq_sub, fun k r hk3 hkm hr hsub =>
    le_trans hq_le_I (hI_le _ ⟨k, hk3, r, ⟨hk3, hkm, hr, hsub⟩, rfl⟩)⟩


/-! ### Module S5b1 -/

/-! ## Section 5a (part 2): Shifting, midpoint theorem, and side labeling -/

lemma isCCWAll_of_small_perturb {m : ℕ} (hm : 3 ≤ m) {q : Fin m → E2} (hq : IsCCWAll q)
    {qfam : ℝ → Fin m → E2} (hq0 : qfam 0 = q)
    (hcont : ∀ i : Fin m, ContinuousAt (fun ε => qfam ε i) 0) :
    ∃ δ > 0, ∀ ε, |ε| < δ → IsCCWAll (qfam ε) := by
  let triples : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2
  have hmem : ∀ t ∈ triples, ∃ δ > 0, ∀ ε, |ε| < δ →
      0 < triDet (qfam ε t.1) (qfam ε t.2.1) (qfam ε t.2.2) := by
    intro ⟨a, b, c⟩ ht
    have h := Finset.mem_filter.mp ht
    have hpos : 0 < triDet (qfam 0 a) (qfam 0 b) (qfam 0 c) := by rw [hq0]; exact hq a b c h.2.1 h.2.2
    have hc : ContinuousAt (fun ε => triDet (qfam ε a) (qfam ε b) (qfam ε c)) 0 := by
      unfold triDet cross; simp only [PiLp.sub_apply]
      have c0 : ∀ i, ContinuousAt (fun ε => qfam ε i 0) 0 := fun i => (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.comp (hcont i)
      have c1 : ∀ i, ContinuousAt (fun ε => qfam ε i 1) 0 := fun i => (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.comp (hcont i)
      exact (((c0 b).sub (c0 a)).mul ((c1 c).sub (c1 a))).sub (((c1 b).sub (c1 a)).mul ((c0 c).sub (c0 a)))
    rcases Metric.continuousAt_iff.mp hc (triDet (qfam 0 a) (qfam 0 b) (qfam 0 c)) hpos with ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun ε hε => by
      have hd := hf (by simpa [Real.dist_eq] using hε)
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]⟩
  choose δf hδ_pos hδ_spec using hmem
  have hne : triples.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega⟩⟩
  let δ := triples.inf' hne fun t => if h : t ∈ triples then δf t h else 1
  have hδp : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro t ht; rw [dif_pos ht]; exact hδ_pos t ht
  refine ⟨δ, hδp, fun ε hε a b c hab hbc => ?_⟩
  have ht : (a, b, c) ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc⟩
  have hle : δ ≤ δf (a, b, c) ht := by
    have := Finset.inf'_le (f := fun t => if h : t ∈ triples then δf t h else 1) ht
    simpa [dif_pos ht] using this
  exact hδ_spec (a, b, c) ht ε (lt_of_lt_of_le hε hle)

lemma dotE_self_pos {u : E2} (hu : u ≠ 0) : 0 < dotE u u := by
  unfold dotE
  by_contra hle; push Not at hle
  exact hu (extE (by simp; nlinarith) (by simp; nlinarith))

lemma shoelace_perturb2 {m : ℕ} (hm : 3 ≤ m) (q q' : Fin m → E2) (j : Fin m)
    (s t : ℝ)
    (hq_j : q' j = q j + s • (q ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ - q j))
    (hq_j1 : q' ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
      q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ +
      t • (q ⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩ - q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hother : ∀ i : Fin m, i ≠ j → i ≠ ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ → q' i = q i) :
    shoelace (by omega) q - shoelace (by omega) q' =
      triDet (q j) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q' ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) +
      triDet (q j) (q' ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q' j) := by
  set jm : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  set j1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  set j2 : Fin m := ⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩
  have hj := j.isLt
  have hjm_v : jm.val = if j.val = 0 then m - 1 else j.val - 1 := fin_pred_val' hm j
  have hj1_v : j1.val = if j.val + 1 = m then 0 else j.val + 1 := fin_succ_val' j
  have hj2_v : j2.val = if j.val + 2 < m then j.val + 2 else j.val + 2 - m := by
    dsimp [j2]; split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · conv_lhs => rw [show j.val + 2 = (j.val + 2 - m) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show j.val + 2 - m < m by omega)
  have hj_ne_j1 : j ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hj1_v] at this; split_ifs at this <;> omega
  have hjm_j : jm ≠ j := fun e => by have := congrArg Fin.val e; rw [hjm_v] at this; split_ifs at this <;> omega
  have hjm_j1 : jm ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hjm_v, hj1_v] at this; split_ifs at this <;> omega
  have hj2_j : j2 ≠ j := fun e => by have := congrArg Fin.val e; rw [hj2_v] at this; split_ifs at this <;> omega
  have hj2_j1 : j2 ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hj2_v, hj1_v] at this; split_ifs at this <;> omega
  have hs1 : (⟨(jm.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext (by
    change (jm.val + 1) % m = j.val; rw [hjm_v]; split_ifs with h0
    · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show j.val - 1 + 1 = j.val by omega]; exact Nat.mod_eq_of_lt hj)
  have hs2 : (⟨(j1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j2 := Fin.ext (by
    change (j1.val + 1) % m = j2.val; rw [hj1_v, hj2_v]; split_ifs with h0 h2 h2
    · omega
    · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · exact Nat.mod_eq_of_lt (by omega)
    · conv_lhs => rw [show j.val + 2 = (j.val + 2 - m) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega))
  have hjm_j : jm ≠ j := fun e => by have := congrArg Fin.val e; rw [hjm_v] at this; split_ifs at this <;> omega
  have hjm_j1 : jm ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hjm_v, hj1_v] at this; split_ifs at this <;> omega
  have hj2_j : j2 ≠ j := fun e => by have := congrArg Fin.val e; rw [hj2_v] at this; split_ifs at this <;> omega
  have hj2_j1 : j2 ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hj2_v, hj1_v] at this; split_ifs at this <;> omega
  have hterm : ∀ i : Fin m, i ≠ jm → i ≠ j → i ≠ j1 →
      cross (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) -
      cross (q' i) (q' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = 0 := by
    intro i h1 h2 h3
    have hi := i.isLt
    have hi1_j : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ j := fun e =>
      h1 (Fin.ext (by
        have hval : (i.val + 1) % m = j.val := congrArg Fin.val e
        rw [fin_succ_val' i] at hval; rw [hjm_v]; split_ifs at hval ⊢ <;> omega))
    have hi1_j1 : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ j1 := fun e =>
      h2 (Fin.ext (by
        have hval : (i.val + 1) % m = j1.val := congrArg Fin.val e
        rw [fin_succ_val' i, hj1_v] at hval; split_ifs at hval <;> omega))
    rw [hother i h2 h3, hother _ hi1_j hi1_j1]; ring
  dsimp [shoelace]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({jm, j, j1} : Finset (Fin m)))
    (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hterm i hi.1 hi.2.1 hi.2.2)]
  rw [Finset.sum_insert (by simp [hjm_j, hjm_j1]), Finset.sum_insert (by simp [hj_ne_j1]), Finset.sum_singleton]
  rw [hs1, show (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j1 from rfl, hs2,
    hother jm hjm_j hjm_j1, hother j2 hj2_j hj2_j1, hq_j, hq_j1]
  unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma min_side_touches {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    {q : Fin m → E2} (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin m → E2), IsCCWAll r →
      convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range r) →
      shoelace (by omega) q ≤ shoelace (by omega) r) (j : Fin m) :
    ∃ k : Fin n, triDet (q j) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k) = 0 := by
  set jm : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  set j1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  set j2 : Fin m := ⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩
  by_contra hno; push Not at hno
  have hpos_v : ∀ k : Fin n, 0 < triDet (q j) (q j1) (regV n k) := fun k =>
    lt_of_le_of_ne ((mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) j) (hno k).symm
  have hjm_v : jm.val = if j.val = 0 then m - 1 else j.val - 1 := fin_pred_val' hm j
  have hj1_v : j1.val = if j.val + 1 = m then 0 else j.val + 1 := fin_succ_val' j
  have hj2_v : j2.val = if j.val + 2 < m then j.val + 2 else j.val + 2 - m := by
    dsimp [j2]; have hj := j.isLt; split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · conv_lhs => rw [show j.val + 2 = (j.val + 2 - m) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show j.val + 2 - m < m by omega)
  have hj := j.isLt
  set hdL : ℝ := triDet (q j) (q j1) (q jm)
  set hdR : ℝ := triDet (q j) (q j1) (q j2)
  have hhdL : 0 < hdL := isCCWAll_edge_pos hm hq j jm
    (fun e => by have := congrArg Fin.val e; rw [hjm_v] at this; split_ifs at this <;> omega)
    (by rw [hjm_v, fin_succ_val' j]; split_ifs <;> omega)
  have hhdR : 0 < hdR := isCCWAll_edge_pos hm hq j j2
    (fun e => by have := congrArg Fin.val e; rw [hj2_v] at this; split_ifs at this <;> omega)
    (by rw [hj2_v, fin_succ_val' j]; split_ifs <;> omega)
  have hj_ne_j1 : j ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hj1_v] at this; split_ifs at this <;> omega
  have hjm_j : jm ≠ j := fun e => by have := congrArg Fin.val e; rw [hjm_v] at this; split_ifs at this <;> omega
  have hjm_j1 : jm ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hjm_v, hj1_v] at this; split_ifs at this <;> omega
  have hj2_j : j2 ≠ j := fun e => by have := congrArg Fin.val e; rw [hj2_v] at this; split_ifs at this <;> omega
  have hj2_j1 : j2 ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hj2_v, hj1_v] at this; split_ifs at this <;> omega
  have hs1 : (⟨(jm.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext (by
    change (jm.val + 1) % m = j.val; rw [hjm_v]; split_ifs with h0
    · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show j.val - 1 + 1 = j.val by omega]; exact Nat.mod_eq_of_lt hj)
  have hs2 : (⟨(j1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j2 := Fin.ext (by
    change (j1.val + 1) % m = j2.val; rw [hj1_v, hj2_v]; split_ifs with h0 h2 h2
    · omega
    · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · exact Nat.mod_eq_of_lt (by omega)
    · conv_lhs => rw [show j.val + 2 = (j.val + 2 - m) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega))
  let qfam : ℝ → Fin m → E2 := fun ε i =>
    if i = j then q j + ε • (q jm - q j)
    else if i = j1 then q j1 + (ε * hdL / hdR) • (q j2 - q j1)
    else q i
  have hq0 : qfam 0 = q := by
    ext i; dsimp [qfam]; split_ifs with h1 h2
    · rw [h1]; simp
    · rw [h2]; simp
    · rfl
  have hcont : ∀ i, ContinuousAt (fun ε => qfam ε i) 0 := fun i => by
    dsimp [qfam]; split_ifs
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    · exact (continuous_const.add (((continuous_id.mul continuous_const).div_const _).smul continuous_const)).continuousAt
    · exact continuousAt_const
  rcases isCCWAll_of_small_perturb hm hq hq0 hcont with ⟨δ1, hδ1, hccw_f⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set mval := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n => triDet (q j) (q j1) (regV n k))
  have hmval_pos : 0 < mval := (Finset.lt_inf'_iff _).mpr fun k _ => hpos_v k
  -- For small ε > 0, all edges i ≠ j keep triDet ≥ 0 on regV n k (in fact edge jm stays same line, edge j1 stays same line!)
  set ε : ℝ := min (δ1 / 2) (min (1 / 2) (min (hdR / (2 * hdL)) (mval / (2 * hdL))))
  have hε_pos : 0 < ε := by positivity
  have hε_δ1 : |ε| < δ1 := by rw [abs_of_pos hε_pos]; linarith [min_le_left (δ1 / 2) (min (1 / 2) (min (hdR / (2 * hdL)) (mval / (2 * hdL))))]
  have hε_half : ε < 1 := by linarith [show ε ≤ 1 / 2 from le_trans (min_le_right _ _) (min_le_left _ _)]
  have hsR_lt : ε * hdL / hdR < 1 := by
    have hle : ε ≤ hdR / (2 * hdL) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hmul : ε * (2 * hdL) ≤ hdR := (le_div_iff₀ (by positivity : 0 < 2 * hdL)).mp hle
    rw [div_lt_one hhdR]; nlinarith only [hmul, hε_pos, hhdL]
  have hsh_lt : ε * hdL < mval := by
    have hle : ε ≤ mval / (2 * hdL) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmul : ε * (2 * hdL) ≤ mval := (le_div_iff₀ (by positivity : 0 < 2 * hdL)).mp hle
    nlinarith only [hmul, hε_pos, hhdL]
  have hccw' : IsCCWAll (qfam ε) := hccw_f ε hε_δ1
  have hsub' : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range (qfam ε)) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨k, rfl⟩
    rw [mem_convexHull_ccw_iff hm hccw']
    intro i
    have hi_orig : 0 ≤ triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k) :=
      (mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) i
    have hq_j : qfam ε j = q j + ε • (q jm - q j) := by dsimp [qfam]; simp
    have hq_j1 : qfam ε j1 = q j1 + (ε * hdL / hdR) • (q j2 - q j1) := by dsimp [qfam]; rw [if_neg hj_ne_j1.symm, if_pos rfl]
    by_cases hij : i = j
    · rw [hij, hq_j, show (⟨(j.val + 1) % m, _⟩ : Fin m) = j1 from rfl, hq_j1]
      have hv_j : triDet (q j) (q j1) (qfam ε j) = ε * hdL := by
        rw [hq_j]; dsimp only [hdL]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hv_j1 : triDet (q j) (q j1) (qfam ε j1) = ε * hdL := by
        have hneR : triDet (q j) (q j1) (q j2) ≠ 0 := hhdR.ne'
        rw [hq_j1]; dsimp only [hdL, hdR]
        unfold triDet cross at hneR ⊢
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hneR ⊢
        field_simp [hneR]; ring
      have hpar : ∃ lam : ℝ, 0 < lam ∧ qfam ε j1 - qfam ε j = lam • (q j1 - q j) := by
        have hcr : cross (q j1 - q j) (qfam ε j1 - qfam ε j) = 0 := by
          have : cross (q j1 - q j) (qfam ε j1 - qfam ε j) = triDet (q j) (q j1) (qfam ε j1) - triDet (q j) (q j1) (qfam ε j) := by
            unfold triDet cross; simp only [PiLp.sub_apply]; ring
          linarith
        have hne : q j1 - q j ≠ 0 := sub_ne_zero.mpr (fun e => hj_ne_j1 (isCCWAll_injective hm hq e).symm)
        set lam := dotE (q j1 - q j) (qfam ε j1 - qfam ε j) / dotE (q j1 - q j) (q j1 - q j)
        have hdn : 0 < dotE (q j1 - q j) (q j1 - q j) := dotE_self_pos hne
        have heq_v : qfam ε j1 - qfam ε j = lam • (q j1 - q j) := by
          set d := q j1 - q j
          set u := qfam ε j1 - qfam ε j
          have h0 : u 0 * dotE d d = dotE d u * d 0 := by
            unfold cross at hcr; unfold dotE; linear_combination -(d 1 * hcr)
          have h1 : u 1 * dotE d d = dotE d u * d 1 := by
            unfold cross at hcr; unfold dotE; linear_combination d 0 * hcr
          refine extE ?_ ?_
          · simp only [PiLp.smul_apply, smul_eq_mul, lam]
            rw [div_mul_eq_mul_div, eq_div_iff hdn.ne']; exact h0
          · simp only [PiLp.smul_apply, smul_eq_mul, lam]
            rw [div_mul_eq_mul_div, eq_div_iff hdn.ne']; exact h1
        have hlam_pos : 0 < lam := by
          have htd : 0 < triDet (qfam ε j) (qfam ε j1) (qfam ε j2) :=
            isCCWAll_edge_pos hm hccw' j j2 hj2_j (by change j2.val ≠ j1.val; rw [hj2_v, hj1_v]; split_ifs <;> omega)
          have hqj2 : qfam ε j2 = q j2 := by
            dsimp [qfam]; rw [if_neg hj2_j, if_neg hj2_j1]
          have hmul_eq : triDet (qfam ε j) (qfam ε j1) (qfam ε j2) = lam * (triDet (q j) (q j1) (q j2) - ε * hdL) := by
            rw [hqj2, show triDet (qfam ε j) (qfam ε j1) (q j2) = cross (qfam ε j1 - qfam ε j) (q j2 - qfam ε j) from rfl,
              heq_v, cross_smul_left]
            congr 1
            have : cross (q j1 - q j) (q j2 - qfam ε j) = triDet (q j) (q j1) (q j2) - triDet (q j) (q j1) (qfam ε j) := by
              unfold triDet cross; simp only [PiLp.sub_apply]; ring
            linarith
          have hdiff_p : 0 < triDet (q j) (q j1) (q j2) - ε * hdL := by
            have hle : ε ≤ hdR / (2 * hdL) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            have hmul : ε * (2 * hdL) ≤ hdR := (le_div_iff₀ (by positivity : 0 < 2 * hdL)).mp hle
            have : ε * hdL < hdR := by nlinarith only [hmul, hε_pos, hhdL]
            dsimp only [hdR] at this; linarith
          exact pos_of_mul_pos_left (by rwa [← hmul_eq]) hdiff_p.le
        exact ⟨lam, hlam_pos, heq_v⟩
      rcases hpar with ⟨lam, hlam, hpar_eq⟩
      have hval : triDet (qfam ε j) (qfam ε j1) (regV n k) = lam * (triDet (q j) (q j1) (regV n k) - ε * hdL) := by
        rw [show triDet (qfam ε j) (qfam ε j1) (regV n k) = cross (qfam ε j1 - qfam ε j) (regV n k - qfam ε j) from rfl,
          hpar_eq, cross_smul_left]
        congr 1
        have : cross (q j1 - q j) (regV n k - qfam ε j) =
            triDet (q j) (q j1) (regV n k) - triDet (q j) (q j1) (qfam ε j) := by
          unfold triDet cross; simp only [PiLp.sub_apply]; ring
        linarith
      rw [← hq_j, ← hq_j1, hval]
      have hge : mval ≤ triDet (q j) (q j1) (regV n k) := Finset.inf'_le _ (Finset.mem_univ k)
      exact mul_nonneg hlam.le (by linarith)
    · by_cases hijm : i = jm
      · rw [hijm, hs1, show qfam ε jm = q jm by dsimp [qfam]; rw [if_neg hjm_j, if_neg hjm_j1], hq_j]
        rw [show triDet (q jm) (q j + ε • (q jm - q j)) (regV n k) = (1 - ε) * triDet (q jm) (q j) (regV n k) by
          unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
        exact mul_nonneg (by linarith) (by simpa [hs1] using
          (mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) jm)
      · by_cases hij1 : i = j1
        · rw [hij1, hs2, hq_j1, show qfam ε j2 = q j2 by dsimp [qfam]; rw [if_neg hj2_j, if_neg hj2_j1]]
          rw [show triDet (q j1 + (ε * hdL / hdR) • (q j2 - q j1)) (q j2) (regV n k) =
              (1 - ε * hdL / hdR) * triDet (q j1) (q j2) (regV n k) by
            unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
          exact mul_nonneg (by linarith) (by simpa [hs2] using
            (mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) j1)
        · have hi := i.isLt
          have hi1_ne_j : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ j := fun e =>
            hijm (Fin.ext (by
              have hval : (i.val + 1) % m = j.val := congrArg Fin.val e
              rw [fin_succ_val' i] at hval; rw [hjm_v]; split_ifs at hval ⊢ <;> omega))
          have hi1_ne_j1 : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ j1 := fun e =>
            hij (Fin.ext (by
              have hval : (i.val + 1) % m = j1.val := congrArg Fin.val e
              rw [fin_succ_val' i, hj1_v] at hval; split_ifs at hval <;> omega))
          rw [show qfam ε i = q i by dsimp [qfam]; rw [if_neg hij, if_neg hij1],
            show qfam ε ⟨(i.val + 1) % m, _⟩ = q ⟨(i.val + 1) % m, _⟩ by dsimp [qfam]; rw [if_neg hi1_ne_j, if_neg hi1_ne_j1]]
          exact hi_orig
  have hdec : shoelace (by omega) (qfam ε) < shoelace (by omega) q := by
    have hq_j : qfam ε j = q j + ε • (q jm - q j) := by dsimp [qfam]; simp
    have hq_j1 : qfam ε j1 = q j1 + (ε * hdL / hdR) • (q j2 - q j1) := by dsimp [qfam]; rw [if_neg hj_ne_j1.symm, if_pos rfl]
    have hdiff := shoelace_perturb2 hm q (qfam ε) j ε (ε * hdL / hdR) hq_j hq_j1
      (fun i h1 h2 => by dsimp [qfam]; rw [if_neg h1, if_neg h2])
    have ht1 : triDet (q j) (q j1) (qfam ε j1) = ε * hdL := by
      have hneR : triDet (q j) (q j1) (q j2) ≠ 0 := hhdR.ne'
      rw [hq_j1]; dsimp only [hdL, hdR]
      unfold triDet cross at hneR ⊢
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hneR ⊢
      field_simp [hneR]; ring
    have ht2 : 0 < triDet (q j) (qfam ε j1) (qfam ε j) := by
      have hs1' : triDet (q j) (qfam ε j1) (qfam ε j) =
          ε * (hdL * (1 - ε * hdL / hdR) + (ε * hdL / hdR) * triDet (q j) (q j2) (q jm)) := by
        rw [hq_j, hq_j1]; dsimp only [hdL]
        unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hpos2 : 0 ≤ triDet (q j) (q j2) (q jm) := by
        by_cases hmj2 : jm = j2
        · rw [hmj2]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
        · exact (isCCWAll_cyclic_tri hq j j2 jm (by
            simp only [Fin.lt_def]
            have hne : j2.val ≠ jm.val := fun e => hmj2 (Fin.ext e.symm)
            rw [hj2_v, hjm_v] at hne ⊢
            split_ifs at hne ⊢ <;> omega)).le
      rw [hs1']
      exact mul_pos hε_pos (add_pos_of_pos_of_nonneg (mul_pos hhdL (by linarith)) (mul_nonneg (by positivity) hpos2))
    linarith [mul_pos hε_pos hhdL]
  linarith [hmin (qfam ε) hccw' hsub']

/-! ## Section 5b: Midpoint theorem and edge/vertex touching classification -/



private lemma triDet_shift_r (a b c : E2) (t : ℝ) :
    triDet a b (b + t • (c - b)) = t * triDet a b c := by
  unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma triDet_shift_both (a b c d : E2) (s t : ℝ) :
    triDet a (b + t • (c - b)) (a + s • (d - a)) =
      s * (triDet a b d + t * (triDet a c d - triDet a b d)) := by
  unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma perturb_area_eval (ε c σ a hdL hdR K dl dr : ℝ) (hdl : dl ≠ 0) (hdr : dr ≠ 0) :
    (ε * (c + σ * a) / dr) * hdR + (ε * (c - σ * a) / dl) * (hdL + (ε * (c + σ * a) / dr) * (K - hdL)) =
      ε * ((c + σ * a) * hdR / dr + (c - σ * a) * hdL / dl +
        ε * (c - σ * a) * (c + σ * a) * (K - hdL) / (dl * dr)) := by
  field_simp [hdl, hdr]; ring

set_option maxHeartbeats 400000 in
lemma min_side_no_one_sided_touch {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    {q : Fin m → E2} (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin m → E2), IsCCWAll r →
      convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range r) →
      shoelace (by omega) q ≤ shoelace (by omega) r)
    (j : Fin m) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let j1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let d : E2 := q j1 - q j
    let w : E2 := (1 / 2 : ℝ) • (q j + q j1)
    ¬ (∀ k : Fin n, triDet (q j) (q j1) (regV n k) = 0 → σ * dotE d (regV n k - w) < 0) := by
  intro j1 d w hall
  set jm : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  set j2 : Fin m := ⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩
  have hj := j.isLt
  have hjm_v : jm.val = if j.val = 0 then m - 1 else j.val - 1 := fin_pred_val' hm j
  have hj1_v : j1.val = if j.val + 1 = m then 0 else j.val + 1 := fin_succ_val' j
  have hj2_v : j2.val = if j.val + 2 < m then j.val + 2 else j.val + 2 - m := by
    dsimp [j2]; split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · conv_lhs => rw [show j.val + 2 = (j.val + 2 - m) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show j.val + 2 - m < m by omega)
  have hj_ne_j1 : j ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hj1_v] at this; split_ifs at this <;> omega
  have hjm_j : jm ≠ j := fun e => by have := congrArg Fin.val e; rw [hjm_v] at this; split_ifs at this <;> omega
  have hjm_j1 : jm ≠ j1 := fun e => by have := congrArg Fin.val e; rw [hjm_v, hj1_v] at this; split_ifs at this <;> omega
  have hj_j2 : j ≠ j2 := fun e => by have := congrArg Fin.val e; rw [hj2_v] at this; split_ifs at this <;> omega
  have hj1_j2 : j1 ≠ j2 := fun e => by have := congrArg Fin.val e; rw [hj1_v, hj2_v] at this; split_ifs at this <;> omega
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun e => hj_ne_j1 (isCCWAll_injective hm hq e).symm)
  set hdL : ℝ := triDet (q j) (q j1) (q jm)
  set hdR : ℝ := triDet (q j) (q j1) (q j2)
  have hhdL : 0 < hdL := isCCWAll_edge_pos hm hq j jm hjm_j (by dsimp [jm]; rw [fin_pred_val' hm j, fin_succ_val' j]; split_ifs <;> omega)
  have hhdR : 0 < hdR := isCCWAll_edge_pos hm hq j j2 hj_j2.symm (by
    dsimp [j2]; rw [fin_succ_val' j]; have hj := j.isLt; by_cases h1 : j.val + 2 < m
    · rw [Nat.mod_eq_of_lt h1]; split_ifs <;> omega
    · rw [show j.val + 2 = (j.val + 2 - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega)
  set St : Finset (Fin n) := Finset.univ.filter fun k => triDet (q j) (q j1) (regV n k) = 0
  rcases min_side_touches hn hm hq hsub hmin j with ⟨k0, hk0⟩
  have hSt_ne : St.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩⟩
  set mneg : ℝ := St.sup' hSt_ne fun k => σ * dotE d (regV n k - w)
  have hmneg : mneg < 0 := (Finset.sup'_lt_iff hSt_ne).mpr fun k hk => hall k (Finset.mem_filter.mp hk).2
  set c : ℝ := -mneg / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith only [hmneg]
  have htouch_le : ∀ k : Fin n, triDet (q j) (q j1) (regV n k) = 0 →
      σ * dotE d (regV n k - w) + c ≤ -c := fun k hk => by
    have hle : σ * dotE d (regV n k - w) ≤ mneg :=
      Finset.le_sup' (f := fun k => σ * dotE d (regV n k - w)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    linarith only [hle, hc_pos, show c = -mneg / 2 from rfl]
  set a : ℝ := dotE d d / 2
  set cL : ℝ := σ * dotE d (q jm - q j)
  set cR : ℝ := σ * dotE d (q j2 - q j1)
  set K : ℝ := triDet (q j) (q j2) (q jm)
  let DL : ℝ → ℝ := fun ε => hdL - ε * cL
  let DR : ℝ → ℝ := fun ε => hdR - ε * cR
  let sf : ℝ → ℝ := fun ε => ε * (c - σ * a) / DL ε
  let tf : ℝ → ℝ := fun ε => ε * (c + σ * a) / DR ε
  let qfam : ℝ → Fin m → E2 := fun ε i =>
    if i = j then q j + sf ε • (q jm - q j)
    else if i = j1 then q j1 + tf ε • (q j2 - q j1)
    else q i
  have hDL0 : DL 0 = hdL := by dsimp [DL]; ring
  have hDR0 : DR 0 = hdR := by dsimp [DR]; ring
  have hsf0 : sf 0 = 0 := by dsimp [sf]; simp
  have htf0 : tf 0 = 0 := by dsimp [tf]; simp
  have hq0 : qfam 0 = q := by
    ext i; dsimp [qfam]; split_ifs with h1 h2
    · rw [h1, hsf0, zero_smul, add_zero]
    · rw [h2, htf0, zero_smul, add_zero]
    · rfl
  have hDL_cont : ContinuousAt DL 0 := continuous_const.sub (continuous_id.mul continuous_const) |>.continuousAt
  have hDR_cont : ContinuousAt DR 0 := continuous_const.sub (continuous_id.mul continuous_const) |>.continuousAt
  have hsf_cont : ContinuousAt sf 0 := (continuous_id.mul continuous_const).continuousAt.div hDL_cont (by rw [hDL0]; exact hhdL.ne')
  have htf_cont : ContinuousAt tf 0 := (continuous_id.mul continuous_const).continuousAt.div hDR_cont (by rw [hDR0]; exact hhdR.ne')
  have hq_cont : ∀ i, ContinuousAt (fun ε => qfam ε i) 0 := fun i => by
    dsimp [qfam]; split_ifs
    · exact continuousAt_const.add (hsf_cont.smul continuousAt_const)
    · exact continuousAt_const.add (htf_cont.smul continuousAt_const)
    · exact continuousAt_const
  rcases isCCWAll_of_small_perturb hm hq hq0 hq_cont with ⟨δ1, hδ1, hccw_f⟩
  let fval : ℝ → E2 → ℝ := fun ε x => triDet (q j) (q j1) x - ε * (σ * dotE d (x - w) + c)
  have hpos_coeff : ContinuousAt (fun ε => (c + σ * a) * hdR / DR ε + (c - σ * a) * hdL / DL ε +
      ε * (c - σ * a) * (c + σ * a) * (K - hdL) / (DL ε * DR ε)) 0 := by
    have h1 := (continuousAt_const (y := (c + σ * a) * hdR)).div hDR_cont (by rw [hDR0]; exact hhdR.ne')
    have h2 := (continuousAt_const (y := (c - σ * a) * hdL)).div hDL_cont (by rw [hDL0]; exact hhdL.ne')
    have h3 := (((continuousAt_id.mul (continuousAt_const (y := c - σ * a))).mul (continuousAt_const (y := c + σ * a))).mul (continuousAt_const (y := K - hdL))).div (hDL_cont.mul hDR_cont) (by show DL 0 * DR 0 ≠ 0; rw [hDL0, hDR0]; exact mul_ne_zero hhdL.ne' hhdR.ne')
    exact (h1.add h2).add h3
  have hcoeff0 : (c + σ * a) * hdR / DR 0 + (c - σ * a) * hdL / DL 0 +
      0 * (c - σ * a) * (c + σ * a) * (K - hdL) / (DL 0 * DR 0) = 2 * c := by
    rw [hDL0, hDR0]; field_simp [hhdL.ne', hhdR.ne']; ring
  rcases Metric.continuousAt_iff.mp hpos_coeff c hc_pos with ⟨δ2, hδ2, hcoef_f⟩
  have hDL_pos_ex : ∃ δ3 > 0, ∀ ε, |ε| < δ3 → 0 < DL ε := by
    rcases Metric.continuousAt_iff.mp hDL_cont hdL hhdL with ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun ε hε => by have := hf (by simpa [Real.dist_eq] using hε); rw [Real.dist_eq, hDL0] at this; linarith [(abs_lt.mp this).1]⟩
  have hDR_pos_ex : ∃ δ4 > 0, ∀ ε, |ε| < δ4 → 0 < DR ε := by
    rcases Metric.continuousAt_iff.mp hDR_cont hdR hhdR with ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun ε hε => by have := hf (by simpa [Real.dist_eq] using hε); rw [Real.dist_eq, hDR0] at this; linarith [(abs_lt.mp this).1]⟩
  have hsf_lt_ex : ∃ δ5 > 0, ∀ ε, |ε| < δ5 → sf ε < 1 := by
    rcases Metric.continuousAt_iff.mp hsf_cont 1 zero_lt_one with ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun ε hε => by have := hf (by simpa [Real.dist_eq] using hε); rw [Real.dist_eq, hsf0] at this; linarith [(abs_lt.mp this).2]⟩
  have htf_lt_ex : ∃ δ6 > 0, ∀ ε, |ε| < δ6 → tf ε < 1 := by
    rcases Metric.continuousAt_iff.mp htf_cont 1 zero_lt_one with ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun ε hε => by have := hf (by simpa [Real.dist_eq] using hε); rw [Real.dist_eq, htf0] at this; linarith [(abs_lt.mp this).2]⟩
  have hf_j2_ex : ∃ δ7 > 0, ∀ ε, |ε| < δ7 → 0 < fval ε (q j2) := by
    have hc : ContinuousAt (fun ε => fval ε (q j2)) 0 := continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    have hf0 : fval 0 (q j2) = hdR := by dsimp [fval, hdR]; ring
    rcases Metric.continuousAt_iff.mp hc hdR hhdR with ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun ε hε => by have := hf (by simpa [Real.dist_eq] using hε); rw [Real.dist_eq, hf0] at this; linarith [(abs_lt.mp this).1]⟩
  have hnt_pos_ex : ∃ δ8 > 0, ∀ ε, |ε| < δ8 → ∀ k : Fin n, 0 < triDet (q j) (q j1) (regV n k) → 0 < fval ε (regV n k) := by
    let Sn : Finset (Fin n) := Finset.univ.filter fun k => 0 < triDet (q j) (q j1) (regV n k)
    have hper : ∀ k ∈ Sn, ∃ δ > 0, ∀ ε, |ε| < δ → 0 < fval ε (regV n k) := fun k hk => by
      have hp := (Finset.mem_filter.mp hk).2
      have hc : ContinuousAt (fun ε => fval ε (regV n k)) 0 := continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
      have hf0 : fval 0 (regV n k) = triDet (q j) (q j1) (regV n k) := by dsimp [fval]; simp
      rcases Metric.continuousAt_iff.mp hc (triDet (q j) (q j1) (regV n k)) hp with ⟨δ, hδ, hf⟩
      exact ⟨δ, hδ, fun ε hε => by have := hf (by simpa [Real.dist_eq] using hε); rw [Real.dist_eq, hf0] at this; linarith [(abs_lt.mp this).1]⟩
    by_cases hSne : Sn.Nonempty
    · choose δf hδp hδs using hper
      let δ := Sn.inf' hSne fun k => if h : k ∈ Sn then δf k h else 1
      refine ⟨δ, (Finset.lt_inf'_iff hSne).mpr fun k hk => by rw [dif_pos hk]; exact hδp k hk, fun ε hε k hk => ?_⟩
      have hkm : k ∈ Sn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      exact hδs k hkm ε (lt_of_lt_of_le hε (by simpa [dif_pos hkm] using Finset.inf'_le (f := fun k => if h : k ∈ Sn then δf k h else 1) hkm))
    · exact ⟨1, zero_lt_one, fun _ _ k hk => absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ hSne⟩
  rcases hDL_pos_ex with ⟨δ3, hδ3, hDLp⟩
  rcases hDR_pos_ex with ⟨δ4, hδ4, hDRp⟩
  rcases hsf_lt_ex with ⟨δ5, hδ5, hsflt⟩
  rcases htf_lt_ex with ⟨δ6, hδ6, htflt⟩
  rcases hf_j2_ex with ⟨δ7, hδ7, hfj2p⟩
  rcases hnt_pos_ex with ⟨δ8, hδ8, hntp⟩
  set δ := min (min δ1 δ2) (min (min δ3 δ4) (min (min δ5 δ6) (min δ7 δ8)))
  have hδ_pos : 0 < δ := by positivity
  set ε := δ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt : |ε| < δ := by rw [abs_of_pos hε_pos]; dsimp only [ε]; linarith only [hδ_pos]
  have h1 : |ε| < δ1 := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : |ε| < δ2 := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : |ε| < δ3 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have h4 : |ε| < δ4 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have h5 : |ε| < δ5 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have h6 : |ε| < δ6 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  have h7 : |ε| < δ7 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have h8 : |ε| < δ8 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hccw' : IsCCWAll (qfam ε) := hccw_f ε h1
  have hq_j : qfam ε j = q j + sf ε • (q jm - q j) := by dsimp [qfam]; simp
  have hq_j1 : qfam ε j1 = q j1 + tf ε • (q j2 - q j1) := by dsimp [qfam]; rw [if_neg hj_ne_j1.symm, if_pos rfl]
  have hq_jm : qfam ε jm = q jm := by dsimp [qfam]; rw [if_neg hjm_j, if_neg hjm_j1]
  have hq_j2 : qfam ε j2 = q j2 := by dsimp [qfam]; rw [if_neg hj_j2.symm, if_neg hj1_j2.symm]
  have hfj : fval ε (qfam ε j) = 0 := by
    rw [hq_j]; dsimp [fval]
    have ht : triDet (q j) (q j1) (q j + sf ε • (q jm - q j)) = sf ε * hdL := by
      dsimp only [hdL, hdR]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd1 : dotE d (q j + sf ε • (q jm - q j) - w) = -(dotE d d / 2) + sf ε * dotE d (q jm - q j) := by
      dsimp [w, d]; unfold dotE; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [ht, hd1]
    have hne := (hDLp ε h3).ne'
    have heq : sf ε * hdL - ε * (σ * (-(dotE d d / 2) + sf ε * dotE d (q jm - q j)) + c) = sf ε * DL ε - ε * (c - σ * a) := by
      dsimp only [DL, a, cL]; ring
    rw [heq]; dsimp only [sf]; rw [div_mul_cancel₀ _ hne]; ring
  have hfj1 : fval ε (qfam ε j1) = 0 := by
    rw [hq_j1]; dsimp [fval]
    have ht : triDet (q j) (q j1) (q j1 + tf ε • (q j2 - q j1)) = tf ε * hdR := by
      dsimp only [hdL, hdR]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd1 : dotE d (q j1 + tf ε • (q j2 - q j1) - w) = dotE d d / 2 + tf ε * dotE d (q j2 - q j1) := by
      dsimp [w, d]; unfold dotE; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [ht, hd1]
    have hne := (hDRp ε h4).ne'
    have heq : tf ε * hdR - ε * (σ * (dotE d d / 2 + tf ε * dotE d (q j2 - q j1)) + c) = tf ε * DR ε - ε * (c + σ * a) := by
      dsimp only [DR, a, cR]; ring
    rw [heq]; dsimp only [tf]; rw [div_mul_cancel₀ _ hne]; ring
  let nε : E2 := mkE (d 0 - ε * σ * d 1) (d 1 + ε * σ * d 0)
  have hf_eq_cr : ∀ x y : E2, fval ε x - fval ε y = cross nε (x - y) := fun x y => by
    dsimp [fval, nε, d]; unfold triDet cross dotE
    simp only [PiLp.sub_apply, mkE_zero, mkE_one]; ring
  have hnε_pos : 0 < dotE nε nε := by
    have : dotE nε nε = (1 + (ε * σ) ^ 2) * dotE d d := by
      dsimp [nε]; unfold dotE; ring
    rw [this]; exact mul_pos (by positivity) (dotE_self_pos hd_ne)
  have hpar_cr : cross nε (qfam ε j1 - qfam ε j) = 0 := by rw [← hf_eq_cr, hfj1, hfj, sub_self]
  set lam : ℝ := dotE nε (qfam ε j1 - qfam ε j) / dotE nε nε
  have hpar_eq : qfam ε j1 - qfam ε j = lam • nε := by
    have h0 : (qfam ε j1 0 - qfam ε j 0) * dotE nε nε = dotE nε (qfam ε j1 - qfam ε j) * nε 0 := by
      unfold cross at hpar_cr; unfold dotE; simp only [PiLp.sub_apply] at hpar_cr ⊢; linear_combination -nε 1 * hpar_cr
    have h1 : (qfam ε j1 1 - qfam ε j 1) * dotE nε nε = dotE nε (qfam ε j1 - qfam ε j) * nε 1 := by
      unfold cross at hpar_cr; unfold dotE; simp only [PiLp.sub_apply] at hpar_cr ⊢; linear_combination nε 0 * hpar_cr
    refine extE ?_ ?_
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lam]; field_simp [hnε_pos.ne']; linarith only [h0]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lam]; field_simp [hnε_pos.ne']; linarith only [h1]
  have htri_eq_f : ∀ x : E2, triDet (qfam ε j) (qfam ε j1) x = lam * fval ε x := fun x => by
    change cross (qfam ε j1 - qfam ε j) (x - qfam ε j) = _
    rw [hpar_eq, cross_smul_left, ← hf_eq_cr, hfj, sub_zero]
  have hlam_pos : 0 < lam := by
    have htd : 0 < triDet (qfam ε j) (qfam ε j1) (qfam ε j2) :=
      isCCWAll_edge_pos hm hccw' j j2 hj_j2.symm (by rw [hj2_v, fin_succ_val' j]; split_ifs <;> omega)
    rw [hq_j2, htri_eq_f] at htd
    nlinarith [hfj2p ε h7]
  have hsub' : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range (qfam ε)) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨k, rfl⟩
    rw [mem_convexHull_ccw_iff hm hccw']
    intro i
    have hi_orig : 0 ≤ triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k) :=
      (mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) i
    by_cases hij : i = j
    · rw [hij, show (⟨(j.val + 1) % m, _⟩ : Fin m) = j1 from rfl, htri_eq_f]
      have horig_j : 0 ≤ triDet (q j) (q j1) (regV n k) := by rwa [hij] at hi_orig
      rcases eq_or_lt_of_le horig_j with heq | hgt
      · have hfv : 0 ≤ fval ε (regV n k) := by
          dsimp [fval]; rw [← heq]; nlinarith [htouch_le k heq.symm]
        exact mul_nonneg hlam_pos.le hfv
      · exact mul_nonneg hlam_pos.le (hntp ε h8 k hgt).le
    · by_cases hijm : i = jm
      · have hsuc : (⟨(jm.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext (by
          dsimp [jm]; rw [fin_pred_val' hm j]; split_ifs with h0
          · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
          · rw [show j.val - 1 + 1 = j.val by omega]; exact Nat.mod_eq_of_lt hj)
        rw [hijm, hsuc, hq_jm, hq_j]
        rw [show triDet (q jm) (q j + sf ε • (q jm - q j)) (regV n k) = (1 - sf ε) * triDet (q jm) (q j) (regV n k) by
          unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
        exact mul_nonneg (by linarith [hsflt ε h5]) (by rwa [hijm, hsuc] at hi_orig)
      · by_cases hij1 : i = j1
        · have hsuc : (⟨(j1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j2 := Fin.ext (by
            dsimp [j1, j2]; rw [fin_succ_val' j]; split_ifs with h0
            · rw [show j.val + 2 = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rfl)
          rw [hij1, hsuc, hq_j1, hq_j2]
          rw [show triDet (q j1 + tf ε • (q j2 - q j1)) (q j2) (regV n k) = (1 - tf ε) * triDet (q j1) (q j2) (regV n k) by
            unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
          exact mul_nonneg (by linarith [htflt ε h6]) (by rwa [hij1, hsuc] at hi_orig)
        · have hi1_j : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ j := fun e =>
            hijm (Fin.ext (by have hi := i.isLt; have := congrArg Fin.val e; dsimp at this; rw [fin_succ_val' i] at this; rw [hjm_v]; split_ifs at this ⊢ <;> omega))
          have hi1_j1 : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ j1 := fun e =>
            hij (Fin.ext (by have hi := i.isLt; have := congrArg Fin.val e; dsimp at this; rw [fin_succ_val' i, hj1_v] at this; split_ifs at this <;> omega))
          rw [show qfam ε i = q i by dsimp [qfam]; rw [if_neg hij, if_neg hij1],
            show qfam ε ⟨(i.val + 1) % m, _⟩ = q ⟨(i.val + 1) % m, _⟩ by dsimp [qfam]; rw [if_neg hi1_j, if_neg hi1_j1]]
          exact hi_orig
  have hdec : shoelace (by omega) (qfam ε) < shoelace (by omega) q := by
    have hdiff := shoelace_perturb2 hm q (qfam ε) j (sf ε) (tf ε) hq_j hq_j1
      (fun i h1' h2' => by dsimp [qfam]; rw [if_neg h1', if_neg h2'])
    have heval : triDet (q j) (q j1) (qfam ε j1) + triDet (q j) (qfam ε j1) (qfam ε j) =
        ε * ((c + σ * a) * hdR / DR ε + (c - σ * a) * hdL / DL ε +
          ε * (c - σ * a) * (c + σ * a) * (K - hdL) / (DL ε * DR ε)) := by
      rw [hq_j, hq_j1]
      rw [triDet_shift_r, triDet_shift_both]
      exact perturb_area_eval ε c σ a hdL hdR K (DL ε) (DR ε) (hDLp ε h3).ne' (hDRp ε h4).ne'
    have hc_gt : c < (c + σ * a) * hdR / DR ε + (c - σ * a) * hdL / DL ε +
        ε * (c - σ * a) * (c + σ * a) * (K - hdL) / (DL ε * DR ε) := by
      have hd := hcoef_f (by simpa [Real.dist_eq] using h2)
      rw [Real.dist_eq, hcoeff0] at hd; linarith [(abs_lt.mp hd).1]
    have hpos_d : 0 < shoelace (by omega) q - shoelace (by omega) (qfam ε) := by
      rw [hdiff, heval]; exact mul_pos hε_pos (lt_trans hc_pos hc_gt)
    linarith only [hpos_d]
  linarith [hmin (qfam ε) hccw' hsub']

lemma min_side_midpoint_or_edge {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    {q : Fin m → E2} (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin m → E2), IsCCWAll r →
      convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range r) →
      shoelace (by omega) q ≤ shoelace (by omega) r) (j : Fin m) :
    let j1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let w : E2 := (1 / 2 : ℝ) • (q j + q j1)
    (∃ k : Fin n, w = regV n k) ∨
    (∃ k : Fin n, triDet (q j) (q j1) (regV n k) = 0 ∧
      triDet (q j) (q j1) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = 0 ∧
      ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
        w = (1 - τ) • regV n k + τ • regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  intro j1 w
  set d : E2 := q j1 - q j
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun e => by
    have hj := j.isLt; have := congrArg Fin.val (isCCWAll_injective hm hq e); dsimp [j1] at this; rw [fin_succ_val' j] at this; split_ifs at this <;> omega)
  have h1 := min_side_no_one_sided_touch hn hm hq hsub hmin j 1 (Or.inl rfl)
  have h2 := min_side_no_one_sided_touch hn hm hq hsub hmin j (-1) (Or.inr rfl)
  dsimp only at h1 h2; push Not at h1 h2
  rcases h1 with ⟨ka, hka_z, hka_ge⟩
  rcases h2 with ⟨kb, hkb_z, hkb_ge⟩
  have hka_nn : 0 ≤ dotE d (regV n ka - w) := by linarith
  have hkb_np : dotE d (regV n kb - w) ≤ 0 := by linarith
  have heq_of_zero : ∀ k : Fin n, triDet (q j) (q j1) (regV n k) = 0 →
      dotE d (regV n k - w) = 0 → w = regV n k := fun k hz hdz => by
    have hcr : cross d (regV n k - w) = 0 := by
      have : cross d (regV n k - w) = triDet (q j) (q j1) (regV n k) := by
        dsimp [d, w]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      linarith
    have hns : dotE (regV n k - w) (regV n k - w) * dotE d d = 0 := by
      have : dotE (regV n k - w) (regV n k - w) * dotE d d =
          cross d (regV n k - w) ^ 2 + dotE d (regV n k - w) ^ 2 := by
        unfold cross dotE; ring
      rw [this, hcr, hdz]; ring
    have h0 := (mul_eq_zero.mp hns).resolve_right (dotE_self_pos hd_ne).ne'
    have hsub0 : regV n k - w = 0 := by
      by_contra hne; exact (dotE_self_pos hne).ne' h0
    exact (sub_eq_zero.mp hsub0).symm
  by_cases ha0 : dotE d (regV n ka - w) = 0
  · exact Or.inl ⟨ka, heq_of_zero ka hka_z ha0⟩
  · by_cases hb0 : dotE d (regV n kb - w) = 0
    · exact Or.inl ⟨kb, heq_of_zero kb hkb_z hb0⟩
    · have hka_pos : 0 < dotE d (regV n ka - w) := lt_of_le_of_ne hka_nn (Ne.symm ha0)
      have hkb_neg : dotE d (regV n kb - w) < 0 := lt_of_le_of_ne hkb_np hb0
      have hab_ne : ka ≠ kb := fun e => by rw [e] at hka_pos; linarith
      -- Since regV n is strictly convex, ka and kb must be consecutive vertices!
      have hcol : ∀ k : Fin n, triDet (regV n kb) (regV n ka) (regV n k) = 0 → k = kb ∨ k = ka := fun k hk => by
        by_contra hno; push Not at hno
        have hlt1 : k ≠ kb := hno.1
        have hlt2 : k ≠ ka := hno.2
        have hne_z : triDet (regV n kb) (regV n ka) (regV n k) ≠ 0 := by
          by_cases h1' : kb < ka
          · by_cases h2' : ka < k
            · exact (regV_isCCWAll (by omega) kb ka k h1' h2').ne'
            · by_cases h3' : kb < k
              · have := regV_isCCWAll (by omega) kb k ka h3' (lt_of_le_of_ne (not_lt.mp h2') hlt2)
                rw [triDet_swap23]; linarith
              · have hpos := regV_isCCWAll (by omega) k kb ka (lt_of_le_of_ne (not_lt.mp h3') hlt1) h1'
                rw [triDet_cyclic, triDet_cyclic]; linarith only [hpos]
          · have h1' : ka < kb := lt_of_le_of_ne (not_lt.mp h1') hab_ne
            rw [show triDet (regV n kb) (regV n ka) (regV n k) = -triDet (regV n ka) (regV n kb) (regV n k) by
              unfold triDet cross; simp only [PiLp.sub_apply]; ring]
            by_cases h2' : kb < k
            · have hpos := regV_isCCWAll (by omega) ka kb k h1' h2'; exact neg_ne_zero.mpr hpos.ne'
            · by_cases h3' : ka < k
              · have hpos := regV_isCCWAll (by omega) ka k kb h3' (lt_of_le_of_ne (not_lt.mp h2') hlt1)
                rw [triDet_swap23, neg_neg]; exact hpos.ne'
              · have hpos := regV_isCCWAll (by omega) k ka kb (lt_of_le_of_ne (not_lt.mp h3') hlt2) h1'
                rw [triDet_cyclic, triDet_cyclic]; exact neg_ne_zero.mpr hpos.ne'
        exact hne_z hk
      -- Show line (regV kb, regV ka) equals line (q j, q j1) and that w lies strictly between them
      have hlam_ex : ∃ μ : ℝ, 0 < μ ∧ regV n ka - regV n kb = μ • d := by
        have hcr : cross d (regV n ka - regV n kb) = 0 := by
          have : cross d (regV n ka - regV n kb) = triDet (q j) (q j1) (regV n ka) - triDet (q j) (q j1) (regV n kb) := by
            dsimp [d]; unfold triDet cross; simp only [PiLp.sub_apply]; ring
          linarith
        set μ := dotE d (regV n ka - regV n kb) / dotE d d
        have hdn : 0 < dotE d d := dotE_self_pos hd_ne
        have heq_v : regV n ka - regV n kb = μ • d := by
          have h0 : (regV n ka 0 - regV n kb 0) * dotE d d = dotE d (regV n ka - regV n kb) * d 0 := by
            unfold cross at hcr; unfold dotE; simp only [PiLp.sub_apply] at hcr ⊢; linear_combination -d 1 * hcr
          have h1 : (regV n ka 1 - regV n kb 1) * dotE d d = dotE d (regV n ka - regV n kb) * d 1 := by
            unfold cross at hcr; unfold dotE; simp only [PiLp.sub_apply] at hcr ⊢; linear_combination d 0 * hcr
          refine extE ?_ ?_
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, μ]; field_simp [hdn.ne']; linarith only [h0]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, μ]; field_simp [hdn.ne']; linarith only [h1]
        have hμp : 0 < μ := by
          refine div_pos ?_ hdn
          have : dotE d (regV n ka - regV n kb) = dotE d (regV n ka - w) - dotE d (regV n kb - w) := by
            unfold dotE; simp only [PiLp.sub_apply]; ring
          linarith
        exact ⟨μ, hμp, heq_v⟩
      rcases hlam_ex with ⟨μ, hμp, hμ_eq⟩
      have hdet_eq : ∀ x : E2, triDet (regV n kb) (regV n ka) x = μ * triDet (q j) (q j1) x := fun x => by
        change cross (regV n ka - regV n kb) (x - regV n kb) = _
        rw [hμ_eq, cross_smul_left]; congr 1
        have : cross d (x - regV n kb) = triDet (q j) (q j1) x - triDet (q j) (q j1) (regV n kb) := by
          dsimp [d]; unfold triDet cross; simp only [PiLp.sub_apply]; ring
        linarith
      have hnn_all : ∀ k : Fin n, 0 ≤ triDet (regV n kb) (regV n ka) (regV n k) := fun k => by
        rw [hdet_eq]
        exact mul_nonneg hμp.le ((mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) j)
      have hka_succ : ka.val = (kb.val + 1) % n := by
        by_contra hno
        -- Pick an intermediate vertex between kb and ka (strictly positive on one side, negative on the other!)
        set kmid : Fin n := ⟨(kb.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have h1' : kmid ≠ kb := fun e => by have := congrArg Fin.val e; dsimp [kmid] at this; rw [fin_succ_val' kb] at this; split_ifs at this <;> omega
        have h2' : kmid ≠ ka := fun e => hno (congrArg Fin.val e).symm
        have hneg : triDet (regV n kb) (regV n ka) (regV n kmid) < 0 := by
          rw [triDet_swap23]
          suffices 0 < triDet (regV n kb) (regV n kmid) (regV n ka) by linarith
          refine isCCWAll_cyclic_tri (regV_isCCWAll (by omega)) kb kmid ka ?_
          have hmv : kmid.val = if kb.val + 1 = n then 0 else kb.val + 1 := fin_succ_val' kb
          have hk1 : kmid.val ≠ kb.val := fun e => h1' (Fin.ext e)
          have hk2 : kmid.val ≠ ka.val := fun e => h2' (Fin.ext e)
          simp only [Fin.lt_def]; split_ifs at hmv <;> omega
        linarith [hnn_all kmid]
      refine Or.inr ⟨kb, hkb_z, by rwa [show (⟨(kb.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ka from Fin.ext hka_succ.symm], ?_⟩
      set τ := -dotE d (regV n kb - w) / (dotE d (regV n ka - w) - dotE d (regV n kb - w))
      have hden : 0 < dotE d (regV n ka - w) - dotE d (regV n kb - w) := by linarith
      refine ⟨τ, div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
      rw [show (⟨(kb.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ka from Fin.ext hka_succ.symm]
      have hμ_val : dotE d (regV n ka - w) - dotE d (regV n kb - w) = μ * dotE d d := by
        have h1' : dotE d (regV n ka - w) - dotE d (regV n kb - w) = dotE d (regV n ka - regV n kb) := by
          unfold dotE; simp only [PiLp.sub_apply]; ring
        rw [h1', hμ_eq]; unfold dotE; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hbw : w - regV n kb = (-dotE d (regV n kb - w) / dotE d d) • d := by
        have hcr : cross d (w - regV n kb) = 0 := by
          have : cross d (w - regV n kb) = -triDet (q j) (q j1) (regV n kb) := by
            dsimp [d, w]; unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          linarith
        have hdn : 0 < dotE d d := dotE_self_pos hd_ne
        have hdt : dotE d (w - regV n kb) = -dotE d (regV n kb - w) := by unfold dotE; simp only [PiLp.sub_apply]; ring
        have h0 : (w 0 - regV n kb 0) * dotE d d = dotE d (w - regV n kb) * d 0 := by
          unfold cross at hcr; unfold dotE; simp only [PiLp.sub_apply] at hcr ⊢; linear_combination -d 1 * hcr
        have h1 : (w 1 - regV n kb 1) * dotE d d = dotE d (w - regV n kb) * d 1 := by
          unfold cross at hcr; unfold dotE; simp only [PiLp.sub_apply] at hcr ⊢; linear_combination d 0 * hcr
        refine extE ?_ ?_
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdn.ne']; rw [hdt] at h0; linarith only [h0]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdn.ne']; rw [hdt] at h1; linarith only [h1]
      have hτ_sm : τ • (regV n ka - regV n kb) = w - regV n kb := by
        rw [hμ_eq, smul_smul, hbw]; congr 1
        dsimp [τ]; rw [hμ_val]; field_simp [hμp.ne', (dotE_self_pos hd_ne).ne']
      apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · have := congrArg (fun x : E2 => x 0) hτ_sm; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
      · have := congrArg (fun x : E2 => x 1) hτ_sm; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith


/-! ### Module S5b2 -/

private lemma collinear_eq_smul {d u : E2} (hd : d ≠ 0) (hcr : cross d u = 0) :
    u = (dotE d u / dotE d d) • d := by
  have hdn : 0 < dotE d d := dotE_self_pos hd
  have h0 : u 0 * dotE d d = dotE d u * d 0 := by
    unfold cross at hcr; unfold dotE; linear_combination -(d 1 * hcr)
  have h1 : u 1 * dotE d d = dotE d u * d 1 := by
    unfold cross at hcr; unfold dotE; linear_combination d 0 * hcr
  refine extE ?_ ?_
  · simp only [PiLp.smul_apply, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hdn.ne']; exact h0
  · simp only [PiLp.smul_apply, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hdn.ne']; exact h1

/-! ## Section 5e: Strict label ordering, dihedral transforms, scaling, and lower bounds -/

lemma triDet_open_seg_pos {m : ℕ} (hm : 3 ≤ m) {q : Fin m → E2} (hq : IsCCWAll q)
    {i j l : Fin m} (hij : i < j) (hjl : j < l)
    {ti tj tl : ℝ} (hti0 : 0 < ti) (hti1 : ti < 1) (htj0 : 0 < tj) (htj1 : tj < 1)
    (htl0 : 0 < tl) (htl1 : tl < 1) :
    let ui := (1 - ti) • q i + ti • q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let uj := (1 - tj) • q j + tj • q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let ul := (1 - tl) • q l + tl • q ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    0 < triDet ui uj ul := by
  intro ui uj ul
  set i1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  set j1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  set l1 : Fin m := ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hcyc_nn : ∀ a b c : Fin m,
      ((a.val ≤ b.val ∧ b.val ≤ c.val) ∨ (b.val ≤ c.val ∧ c.val ≤ a.val) ∨ (c.val ≤ a.val ∧ a.val ≤ b.val)) →
      0 ≤ triDet (q a) (q b) (q c) := fun a b c h => by
    by_cases h1 : a = b
    · rw [h1]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
    · by_cases h2 : b = c
      · rw [h2]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
      · by_cases h3 : c = a
        · rw [h3]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
        · have hab : a.val ≠ b.val := fun e => h1 (Fin.ext e)
          have hbc : b.val ≠ c.val := fun e => h2 (Fin.ext e)
          have hca : c.val ≠ a.val := fun e => h3 (Fin.ext e)
          exact (isCCWAll_cyclic_tri hq a b c (by
            simp only [Fin.lt_def]; omega)).le
  have hi_v : i.val < j.val := hij
  have hj_v : j.val < l.val := hjl
  have hl_v : l.val < m := l.isLt
  have hi1_v : i1.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  have hj1_v : j1.val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
  have hl1_v : l1.val = if l.val + 1 = m then 0 else l.val + 1 := fin_succ_val' l
  have hpos_0 : 0 < triDet (q i) (q j) (q l) := hq i j l hij hjl
  have hn1 : 0 ≤ triDet (q i) (q j) (q l1) := hcyc_nn i j l1 (by split_ifs at hl1_v <;> omega)
  have hn2 : 0 ≤ triDet (q i) (q j1) (q l) := hcyc_nn i j1 l (by omega)
  have hn3 : 0 ≤ triDet (q i) (q j1) (q l1) := hcyc_nn i j1 l1 (by split_ifs at hl1_v <;> omega)
  have hn4 : 0 ≤ triDet (q i1) (q j) (q l) := hcyc_nn i1 j l (by omega)
  have hn5 : 0 ≤ triDet (q i1) (q j) (q l1) := hcyc_nn i1 j l1 (by split_ifs at hl1_v <;> omega)
  have hn6 : 0 ≤ triDet (q i1) (q j1) (q l) := hcyc_nn i1 j1 l (by omega)
  have hn7 : 0 ≤ triDet (q i1) (q j1) (q l1) := hcyc_nn i1 j1 l1 (by split_ifs at hl1_v <;> omega)
  have hexp : triDet ui uj ul =
      (1 - ti) * (1 - tj) * (1 - tl) * triDet (q i) (q j) (q l) +
      (1 - ti) * (1 - tj) * tl * triDet (q i) (q j) (q l1) +
      (1 - ti) * tj * (1 - tl) * triDet (q i) (q j1) (q l) +
      (1 - ti) * tj * tl * triDet (q i) (q j1) (q l1) +
      ti * (1 - tj) * (1 - tl) * triDet (q i1) (q j) (q l) +
      ti * (1 - tj) * tl * triDet (q i1) (q j) (q l1) +
      ti * tj * (1 - tl) * triDet (q i1) (q j1) (q l) +
      ti * tj * tl * triDet (q i1) (q j1) (q l1) := by
    dsimp [ui, uj, ul]; unfold triDet cross
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexp]
  have hp0 : 0 < (1 - ti) * (1 - tj) * (1 - tl) * triDet (q i) (q j) (q l) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hpos_0
  have hnn_sum : 0 ≤
      (1 - ti) * (1 - tj) * tl * triDet (q i) (q j) (q l1) +
      (1 - ti) * tj * (1 - tl) * triDet (q i) (q j1) (q l) +
      (1 - ti) * tj * tl * triDet (q i) (q j1) (q l1) +
      ti * (1 - tj) * (1 - tl) * triDet (q i1) (q j) (q l) +
      ti * (1 - tj) * tl * triDet (q i1) (q j) (q l1) +
      ti * tj * (1 - tl) * triDet (q i1) (q j1) (q l) +
      ti * tj * tl * triDet (q i1) (q j1) (q l1) := by
    have w1 : 0 ≤ 1 - ti := by linarith
    have w2 : 0 ≤ 1 - tj := by linarith
    have w3 : 0 ≤ 1 - tl := by linarith
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg w1 w2) htl0.le) hn1
    · exact mul_nonneg (mul_nonneg (mul_nonneg w1 htj0.le) w3) hn2
    · exact mul_nonneg (mul_nonneg (mul_nonneg w1 htj0.le) htl0.le) hn3
    · exact mul_nonneg (mul_nonneg (mul_nonneg hti0.le w2) w3) hn4
    · exact mul_nonneg (mul_nonneg (mul_nonneg hti0.le w2) htl0.le) hn5
    · exact mul_nonneg (mul_nonneg (mul_nonneg hti0.le htj0.le) w3) hn6
    · exact mul_nonneg (mul_nonneg (mul_nonneg hti0.le htj0.le) htl0.le) hn7
  linarith only [hp0, hnn_sum]

noncomputable def vPt (n : ℕ) (hn : 3 ≤ n) (pos : Fin (2 * n)) : E2 :=
  if pos.val % 2 = 0 then regV n ⟨pos.val / 2, by omega⟩
  else (1 / 2 : ℝ) • (regV n ⟨pos.val / 2, by omega⟩ + regV n ⟨(pos.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩)

lemma triDet_vPt_nonneg {n : ℕ} (hn : 3 ≤ n) {a b c : Fin (2 * n)}
    (hab : a < b) (hbc : b < c) : 0 ≤ triDet (vPt n hn a) (vPt n hn b) (vPt n hn c) := by
  have hreg_nn : ∀ x y z : Fin n,
      ((x.val ≤ y.val ∧ y.val ≤ z.val) ∨ (y.val ≤ z.val ∧ z.val ≤ x.val) ∨ (z.val ≤ x.val ∧ x.val ≤ y.val)) →
      0 ≤ triDet (regV n x) (regV n y) (regV n z) := fun x y z h => by
    by_cases h1 : x = y
    · rw [h1]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
    · by_cases h2 : y = z
      · rw [h2]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
      · by_cases h3 : z = x
        · rw [h3]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
        · exact (isCCWAll_cyclic_tri (regV_isCCWAll hn) x y z (by
            have hx := Fin.val_ne_of_ne h1; have hy := Fin.val_ne_of_ne h2; have hz := Fin.val_ne_of_ne h3
            simp only [Fin.lt_def]; omega)).le
  have hlin3 : ∀ (f : Fin (2 * n) → Fin n) (g : Fin (2 * n) → Fin n) (s : Fin (2 * n) → ℝ),
      (∀ p, vPt n hn p = (1 - s p) • regV n (f p) + s p • regV n (g p)) →
      (∀ p, 0 ≤ s p ∧ s p ≤ 1) →
      (∀ u1 ∈ ({f a, g a} : Set (Fin n)), ∀ u2 ∈ ({f b, g b} : Set (Fin n)),
        ∀ u3 ∈ ({f c, g c} : Set (Fin n)),
        ((u1.val ≤ u2.val ∧ u2.val ≤ u3.val) ∨ (u2.val ≤ u3.val ∧ u3.val ≤ u1.val) ∨ (u3.val ≤ u1.val ∧ u1.val ≤ u2.val))) →
      0 ≤ triDet (vPt n hn a) (vPt n hn b) (vPt n hn c) := by
    intro f g s hveq hsb hord
    rw [hveq a, hveq b, hveq c]
    have hexp : triDet ((1 - s a) • regV n (f a) + s a • regV n (g a))
        ((1 - s b) • regV n (f b) + s b • regV n (g b))
        ((1 - s c) • regV n (f c) + s c • regV n (g c)) =
        (1 - s a) * (1 - s b) * (1 - s c) * triDet (regV n (f a)) (regV n (f b)) (regV n (f c)) +
        (1 - s a) * (1 - s b) * s c * triDet (regV n (f a)) (regV n (f b)) (regV n (g c)) +
        (1 - s a) * s b * (1 - s c) * triDet (regV n (f a)) (regV n (g b)) (regV n (f c)) +
        (1 - s a) * s b * s c * triDet (regV n (f a)) (regV n (g b)) (regV n (g c)) +
        s a * (1 - s b) * (1 - s c) * triDet (regV n (g a)) (regV n (f b)) (regV n (f c)) +
        s a * (1 - s b) * s c * triDet (regV n (g a)) (regV n (f b)) (regV n (g c)) +
        s a * s b * (1 - s c) * triDet (regV n (g a)) (regV n (g b)) (regV n (f c)) +
        s a * s b * s c * triDet (regV n (g a)) (regV n (g b)) (regV n (g c)) := by
      unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have ha := hsb a; have hb := hsb b; have hc := hsb c
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc.1) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hb.1) (by linarith)) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hb.1) hc.1) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg ha.1 (by linarith)) (by linarith)) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg ha.1 (by linarith)) hc.1) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) (by linarith)) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
    · exact mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) hc.1) (hreg_nn _ _ _ (hord _ (by simp) _ (by simp) _ (by simp)))
  refine hlin3
    (fun p => ⟨p.val / 2, by omega⟩)
    (fun p => if p.val % 2 = 0 then ⟨p.val / 2, by omega⟩ else ⟨(p.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩)
    (fun p => if p.val % 2 = 0 then 0 else 1 / 2)
    (fun p => by dsimp [vPt]; split_ifs <;> (apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring))
    (fun p => by split_ifs <;> constructor <;> norm_num)
    (fun u1 hu1 u2 hu2 u3 hu3 => ?_)
  have hav : a.val < b.val := hab; have hbv : b.val < c.val := hbc; have hcv : c.val < 2 * n := c.isLt
  have hmem_bd : ∀ (p : Fin (2 * n)) (u : Fin n),
      u = ⟨p.val / 2, by omega⟩ ∨ u = (if p.val % 2 = 0 then ⟨p.val / 2, by omega⟩ else ⟨(p.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩) →
      u.val = p.val / 2 ∨ (p.val % 2 = 1 ∧ ((p.val / 2 + 1 < n ∧ u.val = p.val / 2 + 1) ∨ (p.val / 2 + 1 = n ∧ u.val = 0))) := by
    intro p u hu; rcases hu with rfl | rfl
    · exact Or.inl rfl
    · split_ifs with hp
      · exact Or.inl rfl
      · right; refine ⟨by omega, ?_⟩
        by_cases hw : p.val / 2 + 1 < n
        · left; exact ⟨hw, Nat.mod_eq_of_lt hw⟩
        · right; refine ⟨by omega, by dsimp; rw [show p.val / 2 + 1 = n by omega, Nat.mod_self]⟩
  have h1 := hmem_bd a u1 hu1
  have h2 := hmem_bd b u2 hu2
  have h3 := hmem_bd c u3 hu3
  rcases h1 with h1 | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩ <;>
    rcases h2 with h2 | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;>
    rcases h3 with h3 | ⟨_, ⟨_, h3⟩ | ⟨_, h3⟩⟩ <;> omega

lemma triDet_vPt_cyclic_pos_iff {n : ℕ} (hn : 5 ≤ n) {a b c : Fin (2 * n)}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hna1 : a.val % 2 = 1 → b.val ≠ (a.val + 2 * n - 1) % (2 * n) ∧ b.val ≠ (a.val + 1) % (2 * n) ∧
      c.val ≠ (a.val + 2 * n - 1) % (2 * n) ∧ c.val ≠ (a.val + 1) % (2 * n))
    (hna2 : b.val % 2 = 1 → a.val ≠ (b.val + 2 * n - 1) % (2 * n) ∧ a.val ≠ (b.val + 1) % (2 * n) ∧
      c.val ≠ (b.val + 2 * n - 1) % (2 * n) ∧ c.val ≠ (b.val + 1) % (2 * n))
    (hna3 : c.val % 2 = 1 → a.val ≠ (c.val + 2 * n - 1) % (2 * n) ∧ a.val ≠ (c.val + 1) % (2 * n) ∧
      b.val ≠ (c.val + 2 * n - 1) % (2 * n) ∧ b.val ≠ (c.val + 1) % (2 * n)) :
    0 < triDet (vPt n (by omega) a) (vPt n (by omega) b) (vPt n (by omega) c) ↔
      ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) := by
  have hpos_ord : ∀ x y z : Fin (2 * n), x < y → y < z →
      (x.val % 2 = 1 → y.val ≠ (x.val + 2 * n - 1) % (2 * n) ∧ y.val ≠ (x.val + 1) % (2 * n) ∧
        z.val ≠ (x.val + 2 * n - 1) % (2 * n) ∧ z.val ≠ (x.val + 1) % (2 * n)) →
      (y.val % 2 = 1 → x.val ≠ (y.val + 2 * n - 1) % (2 * n) ∧ x.val ≠ (y.val + 1) % (2 * n) ∧
        z.val ≠ (y.val + 2 * n - 1) % (2 * n) ∧ z.val ≠ (y.val + 1) % (2 * n)) →
      (z.val % 2 = 1 → x.val ≠ (z.val + 2 * n - 1) % (2 * n) ∧ x.val ≠ (z.val + 1) % (2 * n) ∧
        y.val ≠ (z.val + 2 * n - 1) % (2 * n) ∧ y.val ≠ (z.val + 1) % (2 * n)) →
      0 < triDet (vPt n (by omega) x) (vPt n (by omega) y) (vPt n (by omega) z) := by
    intro x y z hxy hyz nx ny nz
    have hnn := triDet_vPt_nonneg (by omega) hxy hyz
    have hne : triDet (vPt n (by omega) x) (vPt n (by omega) y) (vPt n (by omega) z) ≠ 0 := by
      -- Two vertices among x,y,z cannot lie on the same side of regV n unless they form (2k, 2k+1, 2k+2), forbidden by nx,ny,nz!
      -- Use strict convexity of regV n: expand as convex comb of {f, g} and find ONE strictly positive term!
      let f : Fin (2 * n) → Fin n := fun p => ⟨p.val / 2, by omega⟩
      let g : Fin (2 * n) → Fin n := fun p => if p.val % 2 = 0 then ⟨p.val / 2, by omega⟩ else ⟨(p.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩
      let s : Fin (2 * n) → ℝ := fun p => if p.val % 2 = 0 then 0 else 1 / 2
      have hreg_nn : ∀ u1 u2 u3 : Fin n,
          ((u1.val ≤ u2.val ∧ u2.val ≤ u3.val) ∨ (u2.val ≤ u3.val ∧ u3.val ≤ u1.val) ∨ (u3.val ≤ u1.val ∧ u1.val ≤ u2.val)) →
          0 ≤ triDet (regV n u1) (regV n u2) (regV n u3) := fun u1 u2 u3 h => by
        by_cases h1 : u1 = u2
        · rw [h1]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
        · by_cases h2 : u2 = u3
          · rw [h2]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
          · by_cases h3 : u3 = u1
            · rw [h3]; exact le_of_eq (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)
            · exact (isCCWAll_cyclic_tri (regV_isCCWAll (by omega)) u1 u2 u3 (by
                have hu1 := Fin.val_ne_of_ne h1; have hu2 := Fin.val_ne_of_ne h2; have hu3 := Fin.val_ne_of_ne h3
                simp only [Fin.lt_def]; omega)).le
      have hveq : ∀ p, vPt n (by omega) p = (1 - s p) • regV n (f p) + s p • regV n (g p) := fun p => by
        dsimp [vPt, f, g, s]; split_ifs <;> (apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring)
      -- At least one triple (u1 ∈ {f x, g x}, u2 ∈ {f y, g y}, u3 ∈ {f z, g z}) has 3 DISTINCT vertices!
      have hdistinct : ∃ u1 ∈ ({f x, g x} : Set (Fin n)), ∃ u2 ∈ ({f y, g y} : Set (Fin n)),
          ∃ u3 ∈ ({f z, g z} : Set (Fin n)), u1 ≠ u2 ∧ u2 ≠ u3 ∧ u3 ≠ u1 := by
        have hxv : x.val < y.val := hxy; have hyv : y.val < z.val := hyz; have hzv : z.val < 2 * n := z.isLt
        by_cases hx0 : x.val % 2 = 0
        · by_cases hy0 : y.val % 2 = 0
          · by_cases hz0 : z.val % 2 = 0
            · exact ⟨f x, by simp, f y, by simp, f z, by simp,
                fun e => by have := congrArg Fin.val e; dsimp [f] at this; omega,
                fun e => by have := congrArg Fin.val e; dsimp [f] at this; omega,
                fun e => by have := congrArg Fin.val e; dsimp [f] at this; omega⟩
            · have nz' := nz (by omega)
              refine ⟨f x, by simp, f y, by simp, f z, by simp,
                fun e => by have := congrArg Fin.val e; dsimp [f] at this; omega, ?_, ?_⟩
              · intro e; have hv := congrArg Fin.val e; dsimp [f] at hv
                have : y.val = (z.val + 2 * n - 1) % (2 * n) := by rw [fin_pred_val' (by omega) z]; split_ifs <;> omega
                exact nz'.2.2.1 this
              · intro e; have hv := congrArg Fin.val e; dsimp [f] at hv
                exact absurd (show x.val = (z.val + 1) % (2 * n) by rw [fin_succ_val' z]; split_ifs <;> omega) nz'.2.1
          · have ny' := ny (by omega)
            have hny_x : x.val / 2 ≠ y.val / 2 := by
              intro e; exact ny'.1 (by rw [fin_pred_val' (by omega) y]; split_ifs <;> omega)
            by_cases hz0 : z.val % 2 = 0
            · exact ⟨f x, by simp, f y, by simp, f z, by simp,
                fun e => hny_x (congrArg Fin.val e),
                fun e => ny'.2.2.2 (by have := congrArg Fin.val e; dsimp [f] at this; rw [fin_succ_val' y]; split_ifs <;> omega),
                fun e => by have := congrArg Fin.val e; dsimp [f] at this; omega⟩
            · have nz' := nz (by omega)
              have hxy_d : f x ≠ f y := fun e => hny_x (congrArg Fin.val e)
              have hyz_d : f y ≠ f z := fun e => ny'.2.2.2 (by have := congrArg Fin.val e; dsimp [f] at this; rw [fin_succ_val' y]; split_ifs <;> omega)
              by_cases hzx : f z = f x
              · refine ⟨f x, by simp, f y, by simp, g z, by simp, hxy_d, ?_, ?_⟩
                · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg hz0] at hv
                  have hm' : (z.val / 2 + 1) % n = z.val / 2 + 1 ∨ (z.val / 2 + 1) % n = 0 := by
                    by_cases hw : z.val / 2 + 1 < n; left; exact Nat.mod_eq_of_lt hw; right; rw [show z.val / 2 + 1 = n by omega, Nat.mod_self]
                  change y.val / 2 = (z.val / 2 + 1) % n at hv
                  rcases hm' with h | h <;> rw [h] at hv <;> omega
                · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg hz0] at hv
                  have := congrArg Fin.val hzx; dsimp [f] at this
                  change (z.val / 2 + 1) % n = x.val / 2 at hv
                  by_cases hw : z.val / 2 + 1 < n
                  · rw [Nat.mod_eq_of_lt hw] at hv; omega
                  · rw [show z.val / 2 + 1 = n by omega, Nat.mod_self] at hv; omega
              · exact ⟨f x, by simp, f y, by simp, f z, by simp, hxy_d, hyz_d, hzx⟩
        · have nx' := nx (by omega)
          have hxy_ne : f x ≠ f y := fun e => by
            have hv := congrArg Fin.val e; dsimp [f] at hv
            have : y.val = (x.val + 1) % (2 * n) := by rw [fin_succ_val' x]; split_ifs <;> omega
            exact nx'.2.1 this
          have hzx_ne : f z ≠ f x := fun e => by
            have hv := congrArg Fin.val e; dsimp [f] at hv; omega
          by_cases hyz_eq : f y = f z
          · have hz1 : z.val % 2 = 1 := by
              have := congrArg Fin.val hyz_eq; dsimp [f] at this; by_contra h0
              have ny' := ny (by omega); exact absurd (show z.val = (y.val + 1) % (2 * n) by rw [fin_succ_val' y]; split_ifs <;> omega) ny'.2.2.2
            by_cases hwrap : x.val / 2 = 0 ∧ z.val / 2 + 1 = n
            · refine ⟨g x, by simp, f y, by simp, g z, by simp, ?_, ?_, ?_⟩
              · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg (by omega)] at hv
                have hyz' : y.val / 2 = z.val / 2 := congrArg Fin.val hyz_eq
                have hm1 : (x.val / 2 + 1) % n = 1 := by rw [hwrap.1, zero_add]; exact Nat.mod_eq_of_lt (by omega)
                change (x.val / 2 + 1) % n = y.val / 2 at hv; rw [hm1] at hv; omega
              · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg (by omega)] at hv
                have hyz' : y.val / 2 = z.val / 2 := congrArg Fin.val hyz_eq
                change y.val / 2 = (z.val / 2 + 1) % n at hv
                rw [hwrap.2, Nat.mod_self] at hv; omega
              · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg (by omega), if_neg (by omega)] at hv
                change (z.val / 2 + 1) % n = (x.val / 2 + 1) % n at hv
                rw [hwrap.2, Nat.mod_self, hwrap.1, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
            · refine ⟨f x, by simp, f y, by simp, g z, by simp, hxy_ne, ?_, ?_⟩
              · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg (by omega)] at hv
                have hyz' : y.val / 2 = z.val / 2 := congrArg Fin.val hyz_eq
                change y.val / 2 = (z.val / 2 + 1) % n at hv
                by_cases hw : z.val / 2 + 1 < n
                · rw [Nat.mod_eq_of_lt hw] at hv; omega
                · rw [show z.val / 2 + 1 = n by omega, Nat.mod_self] at hv; omega
              · intro e; have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg (by omega)] at hv
                change (z.val / 2 + 1) % n = x.val / 2 at hv
                by_cases hw : z.val / 2 + 1 < n
                · rw [Nat.mod_eq_of_lt hw] at hv; omega
                · rw [show z.val / 2 + 1 = n by omega, Nat.mod_self] at hv; omega
          · exact ⟨f x, by simp, f y, by simp, f z, by simp, hxy_ne, hyz_eq, hzx_ne⟩
      -- Expand 8-term convex combination; every term ≥ 0 and the distinct triple has strictly positive weight!
      have hord : ∀ u1 ∈ ({f x, g x} : Set (Fin n)), ∀ u2 ∈ ({f y, g y} : Set (Fin n)),
          ∀ u3 ∈ ({f z, g z} : Set (Fin n)),
          ((u1.val ≤ u2.val ∧ u2.val ≤ u3.val) ∨ (u2.val ≤ u3.val ∧ u3.val ≤ u1.val) ∨ (u3.val ≤ u1.val ∧ u1.val ≤ u2.val)) := by
        intro u1 hu1 u2 hu2 u3 hu3
        have hxv : x.val < y.val := hxy; have hyv : y.val < z.val := hyz; have hzv : z.val < 2 * n := z.isLt
        have hm : ∀ (p : Fin (2 * n)) (u : Fin n), u ∈ ({f p, g p} : Set (Fin n)) →
            u.val = p.val / 2 ∨ (p.val % 2 = 1 ∧ ((p.val / 2 + 1 < n ∧ u.val = p.val / 2 + 1) ∨ (p.val / 2 + 1 = n ∧ u.val = 0))) := by
          intro p u hu; rcases hu with rfl | rfl
          · exact Or.inl rfl
          · dsimp [f, g]; split_ifs with hp
            · exact Or.inl rfl
            · right; refine ⟨by omega, ?_⟩
              by_cases hw : p.val / 2 + 1 < n; left; exact ⟨hw, Nat.mod_eq_of_lt hw⟩
              right; exact ⟨by omega, by change (p.val / 2 + 1) % n = 0; rw [show p.val / 2 + 1 = n by omega, Nat.mod_self]⟩
        rcases hm x u1 hu1 with h1 | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩ <;>
          rcases hm y u2 hu2 with h2 | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;>
          rcases hm z u3 hu3 with h3 | ⟨_, ⟨_, h3⟩ | ⟨_, h3⟩⟩ <;> omega
      have hterm_pos : ∀ u1 u2 u3 : Fin n, u1 ∈ ({f x, g x} : Set (Fin n)) → u2 ∈ ({f y, g y} : Set (Fin n)) →
          u3 ∈ ({f z, g z} : Set (Fin n)) → u1 ≠ u2 → u2 ≠ u3 → u3 ≠ u1 →
          0 < triDet (regV n u1) (regV n u2) (regV n u3) := fun u1 u2 u3 h1 h2 h3 d1 d2 d3 =>
        isCCWAll_cyclic_tri (regV_isCCWAll (by omega)) u1 u2 u3 (by
          have ho := hord u1 h1 u2 h2 u3 h3
          have n1 := Fin.val_ne_of_ne d1; have n2 := Fin.val_ne_of_ne d2; have n3 := Fin.val_ne_of_ne d3
          simp only [Fin.lt_def]; omega)
      -- For p with p.val % 2 = 0, s p = 0 and f p = g p; for p.val % 2 = 1, s p = 1/2 ∈ (0, 1).
      have hwt_pos : ∀ (p : Fin (2 * n)) (u : Fin n), u ∈ ({f p, g p} : Set (Fin n)) →
          0 < (if u = f p then 1 - s p else s p) := by
        intro p u hu; rcases hu with rfl | rfl
        · simp [s]; split_ifs <;> norm_num
        · by_cases hp : p.val % 2 = 0
          · have : g p = f p := by dsimp [f, g]; simp [hp]
            rw [this, if_pos rfl]; simp [s, hp]
          · have : g p ≠ f p := fun e => by
              have hv := congrArg Fin.val e; dsimp [f, g] at hv; rw [if_neg hp] at hv
              change (p.val / 2 + 1) % n = p.val / 2 at hv
              by_cases hw : p.val / 2 + 1 < n; rw [Nat.mod_eq_of_lt hw] at hv; omega
              rw [show p.val / 2 + 1 = n by omega, Nat.mod_self] at hv; omega
            rw [if_neg this]; simp [s, hp]
      have hpos : 0 < triDet (vPt n (by omega) x) (vPt n (by omega) y) (vPt n (by omega) z) := by
        rcases hdistinct with ⟨u1, hu1, u2, hu2, u3, hu3, d1, d2, d3⟩
        have htp := hterm_pos u1 u2 u3 hu1 hu2 hu3 d1 d2 d3
        rw [hveq x, hveq y, hveq z]
        have hx0 := by show 0 ≤ 1 - s x ∧ 0 ≤ s x; dsimp [s]; split_ifs <;> constructor <;> norm_num
        have hy0 := by show 0 ≤ 1 - s y ∧ 0 ≤ s y; dsimp [s]; split_ifs <;> constructor <;> norm_num
        have hz0 := by show 0 ≤ 1 - s z ∧ 0 ≤ s z; dsimp [s]; split_ifs <;> constructor <;> norm_num
        have hexp : triDet ((1 - s x) • regV n (f x) + s x • regV n (g x))
            ((1 - s y) • regV n (f y) + s y • regV n (g y))
            ((1 - s z) • regV n (f z) + s z • regV n (g z)) =
            (1 - s x) * (1 - s y) * (1 - s z) * triDet (regV n (f x)) (regV n (f y)) (regV n (f z)) +
            (1 - s x) * (1 - s y) * s z * triDet (regV n (f x)) (regV n (f y)) (regV n (g z)) +
            (1 - s x) * s y * (1 - s z) * triDet (regV n (f x)) (regV n (g y)) (regV n (f z)) +
            (1 - s x) * s y * s z * triDet (regV n (f x)) (regV n (g y)) (regV n (g z)) +
            s x * (1 - s y) * (1 - s z) * triDet (regV n (g x)) (regV n (f y)) (regV n (f z)) +
            s x * (1 - s y) * s z * triDet (regV n (g x)) (regV n (f y)) (regV n (g z)) +
            s x * s y * (1 - s z) * triDet (regV n (g x)) (regV n (g y)) (regV n (f z)) +
            s x * s y * s z * triDet (regV n (g x)) (regV n (g y)) (regV n (g z)) := by
          unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hexp]
        have hnn0 := mul_nonneg (mul_nonneg (mul_nonneg hx0.1 hy0.1) hz0.1) (hreg_nn (f x) (f y) (f z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn1 := mul_nonneg (mul_nonneg (mul_nonneg hx0.1 hy0.1) hz0.2) (hreg_nn (f x) (f y) (g z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn2 := mul_nonneg (mul_nonneg (mul_nonneg hx0.1 hy0.2) hz0.1) (hreg_nn (f x) (g y) (f z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn3 := mul_nonneg (mul_nonneg (mul_nonneg hx0.1 hy0.2) hz0.2) (hreg_nn (f x) (g y) (g z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn4 := mul_nonneg (mul_nonneg (mul_nonneg hx0.2 hy0.1) hz0.1) (hreg_nn (g x) (f y) (f z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn5 := mul_nonneg (mul_nonneg (mul_nonneg hx0.2 hy0.1) hz0.2) (hreg_nn (g x) (f y) (g z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn6 := mul_nonneg (mul_nonneg (mul_nonneg hx0.2 hy0.2) hz0.1) (hreg_nn (g x) (g y) (f z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hnn7 := mul_nonneg (mul_nonneg (mul_nonneg hx0.2 hy0.2) hz0.2) (hreg_nn (g x) (g y) (g z) (hord _ (by simp) _ (by simp) _ (by simp)))
        have hpick : ∀ (p : Fin (2 * n)) (u : Fin n), u ∈ ({f p, g p} : Set (Fin n)) →
            (u = f p ∧ 0 < 1 - s p) ∨ (u = g p ∧ 0 < s p) := by
          intro p u hu; rcases hu with rfl | rfl
          · left; exact ⟨rfl, by dsimp [s]; split_ifs <;> norm_num⟩
          · by_cases hp : p.val % 2 = 0
            · left; exact ⟨by dsimp [f, g]; simp [hp], by dsimp [s]; simp [hp]⟩
            · right; exact ⟨rfl, by dsimp [s]; simp [hp]⟩
        rcases hpick x u1 hu1 with ⟨rfl, w1⟩ | ⟨rfl, w1⟩ <;>
          rcases hpick y u2 hu2 with ⟨rfl, w2⟩ | ⟨rfl, w2⟩ <;>
          rcases hpick z u3 hu3 with ⟨rfl, w3⟩ | ⟨rfl, w3⟩ <;>
          linarith [mul_pos (mul_pos (mul_pos w1 w2) w3) htp]
      exact hpos.ne'
    exact lt_of_le_of_ne hnn hne.symm
  constructor
  · intro hp
    by_contra hnot
    have hrev : (a < c ∧ c < b) ∨ (c < b ∧ b < a) ∨ (b < a ∧ a < c) := by
      have n1 := Fin.val_ne_of_ne hab; have n2 := Fin.val_ne_of_ne hbc; have n3 := Fin.val_ne_of_ne hca
      simp only [Fin.lt_def] at hnot ⊢; omega
    have hpos_rev : 0 < triDet (vPt n (by omega) a) (vPt n (by omega) c) (vPt n (by omega) b) := by
      rcases hrev with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpos_ord a c b h1 h2
          (fun hx => ⟨(hna1 hx).2.2.1, (hna1 hx).2.2.2, (hna1 hx).1, (hna1 hx).2.1⟩)
          (fun hx => ⟨(hna3 hx).1, (hna3 hx).2.1, (hna3 hx).2.2.1, (hna3 hx).2.2.2⟩)
          (fun hx => ⟨(hna2 hx).1, (hna2 hx).2.1, (hna2 hx).2.2.1, (hna2 hx).2.2.2⟩)
      · rw [triDet_cyclic]; exact hpos_ord c b a h1 h2
          (fun hx => ⟨(hna3 hx).2.2.1, (hna3 hx).2.2.2, (hna3 hx).1, (hna3 hx).2.1⟩)
          (fun hx => ⟨(hna2 hx).2.2.1, (hna2 hx).2.2.2, (hna2 hx).1, (hna2 hx).2.1⟩)
          (fun hx => ⟨(hna1 hx).2.2.1, (hna1 hx).2.2.2, (hna1 hx).1, (hna1 hx).2.1⟩)
      · rw [triDet_cyclic, triDet_cyclic]; exact hpos_ord b a c h1 h2
          (fun hx => ⟨(hna2 hx).1, (hna2 hx).2.1, (hna2 hx).2.2.1, (hna2 hx).2.2.2⟩)
          (fun hx => ⟨(hna1 hx).1, (hna1 hx).2.1, (hna1 hx).2.2.1, (hna1 hx).2.2.2⟩)
          (fun hx => ⟨(hna3 hx).2.2.1, (hna3 hx).2.2.2, (hna3 hx).1, (hna3 hx).2.1⟩)
    rw [triDet_swap23] at hpos_rev; linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hpos_ord a b c h1 h2 hna1 hna2 hna3
    · rw [triDet_cyclic]; exact hpos_ord b c a h1 h2
        (fun hx => ⟨(hna2 hx).2.2.1, (hna2 hx).2.2.2, (hna2 hx).1, (hna2 hx).2.1⟩)
        (fun hx => ⟨(hna3 hx).2.2.1, (hna3 hx).2.2.2, (hna3 hx).1, (hna3 hx).2.1⟩)
        (fun hx => ⟨(hna1 hx).1, (hna1 hx).2.1, (hna1 hx).2.2.1, (hna1 hx).2.2.2⟩)
    · rw [triDet_cyclic, triDet_cyclic]; exact hpos_ord c a b h1 h2
        (fun hx => ⟨(hna3 hx).1, (hna3 hx).2.1, (hna3 hx).2.2.1, (hna3 hx).2.2.2⟩)
        (fun hx => ⟨(hna1 hx).2.2.1, (hna1 hx).2.2.2, (hna1 hx).1, (hna1 hx).2.1⟩)
        (fun hx => ⟨(hna2 hx).2.2.1, (hna2 hx).2.2.2, (hna2 hx).1, (hna2 hx).2.1⟩)

lemma min_side_label_order {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    {q : Fin m → E2} (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin m → E2), IsCCWAll r →
      convexHull ℝ (Set.range (regV n)) ⊆ convexHull ℝ (Set.range r) →
      shoelace (by omega) q ≤ shoelace (by omega) r) :
    ∃ (q' : Fin m → E2) (lbl : Fin m → Fin (2 * n)),
      IsCCWAll q' ∧
      shoelace (by omega) q' = shoelace (by omega) q ∧
      (∀ i : Fin m, ∀ k : Fin n,
        0 ≤ triDet (q' i) (q' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k)) ∧
      StrictMono lbl ∧
      (∀ i : Fin m, (lbl i).val % 2 = 1 → ∀ j : Fin m,
        (lbl j).val ≠ ((lbl i).val + 2 * n - 1) % (2 * n) ∧
        (lbl j).val ≠ ((lbl i).val + 1) % (2 * n)) ∧
      (∀ i : Fin m,
        let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        let k : Fin n := ⟨(lbl i).val / 2, by omega⟩
        if (lbl i).val % 2 = 1 then
          triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q' i) = 0 ∧
          triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q' j1) = 0
        else
          q' i + q' j1 = (2 : ℝ) • regV n k) := by
  classical
  have hmid := fun j => min_side_midpoint_or_edge hn hm hq hsub hmin j
  -- Build raw label for each edge j
  let rawPos : Fin m → Fin (2 * n) := fun j =>
    if h : ∃ k : Fin n, triDet (q j) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k) = 0 ∧
        triDet (q j) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = 0
    then ⟨2 * h.choose.val + 1, by omega⟩
    else ⟨2 * ((hmid j).resolve_right fun ⟨k, h1, h2, _⟩ => h ⟨k, h1, h2⟩).choose.val, by omega⟩
  have hmatch_raw : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin n := ⟨(rawPos i).val / 2, by omega⟩
      if (rawPos i).val % 2 = 1 then
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q j1) = 0
      else q i + q j1 = (2 : ℝ) • regV n k := by
    intro i j1 k; dsimp only [rawPos]
    by_cases h : ∃ k' : Fin n, triDet (q i) (q j1) (regV n k') = 0 ∧
        triDet (q i) (q j1) (regV n ⟨(k'.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = 0
    · have hraw : (rawPos i).val = 2 * h.choose.val + 1 := by
        dsimp only [rawPos]; rw [dif_pos (by simpa only [j1] using h)]
      rw [if_pos (by omega : (rawPos i).val % 2 = 1)]
      have hk_eq : k = h.choose := Fin.ext (by change (rawPos i).val / 2 = h.choose.val; rw [hraw]; omega)
      rw [hk_eq]
      have hs := h.choose_spec
      set k0 := h.choose; set k1 : Fin n := ⟨(k0.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hne_q : q j1 - q i ≠ 0 := sub_ne_zero.mpr (fun e => by
        have hi := i.isLt; have hv : (i.val + 1) % m = i.val := congrArg Fin.val (isCCWAll_injective hm hq e)
        rw [fin_succ_val' i] at hv; split_ifs at hv <;> omega)
      have hne_v : regV n k1 - regV n k0 ≠ 0 := sub_ne_zero.mpr (fun e => by
        have := congrArg Fin.val (isCCWAll_injective (by omega) (regV_isCCWAll (by omega)) e)
        dsimp [k1] at this; rw [fin_succ_val' k0] at this; split_ifs at this <;> omega)
      have hcr : cross (q j1 - q i) (regV n k1 - regV n k0) = 0 := by
        have : cross (q j1 - q i) (regV n k1 - regV n k0) = triDet (q i) (q j1) (regV n k1) - triDet (q i) (q j1) (regV n k0) := by
          unfold triDet cross; simp only [PiLp.sub_apply]; ring
        linarith [hs.1, hs.2]
      have hcol_pt : ∀ x : E2, triDet (q i) (q j1) x = 0 → triDet (regV n k0) (regV n k1) x = 0 := fun x hx => by
        have hcrx : cross (q j1 - q i) (x - regV n k0) = 0 := by
          have : cross (q j1 - q i) (x - regV n k0) = triDet (q i) (q j1) x - triDet (q i) (q j1) (regV n k0) := by
            unfold triDet cross; simp only [PiLp.sub_apply]; ring
          linarith [hs.1, hx]
        set μ := dotE (q j1 - q i) (regV n k1 - regV n k0) / dotE (q j1 - q i) (q j1 - q i)
        have heq_v : regV n k1 - regV n k0 = μ • (q j1 - q i) := collinear_eq_smul hne_q hcr
        change cross (regV n k1 - regV n k0) (x - regV n k0) = 0
        rw [heq_v, cross_smul_left, hcrx, mul_zero]
      exact ⟨hcol_pt (q i) (by unfold triDet cross; simp only [PiLp.sub_apply]; ring),
             hcol_pt (q j1) (by unfold triDet cross; simp only [PiLp.sub_apply]; ring)⟩
    · have hraw : (rawPos i).val = 2 * ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose.val := by
        dsimp only [rawPos]; rw [dif_neg (by simpa only [j1] using h)]
      rw [if_neg (by omega : ¬((rawPos i).val % 2 = 1))]
      have hk_eq : k = ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose :=
        Fin.ext (by change (rawPos i).val / 2 = _; rw [hraw]; omega)
      rw [hk_eq]
      have hs := ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose_spec
      apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · have := congrArg (fun x : E2 => x 0) hs; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
      · have := congrArg (fun x : E2 => x 1) hs; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
  -- Witness point vPt n (rawPos i) lies strictly inside open edge (q i, q (i+1))!
  have hv_open : ∀ i : Fin m, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      vPt n (by omega) (rawPos i) = (1 - t) • q i + t • q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i; set j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    by_cases h : ∃ k' : Fin n, triDet (q i) (q j1) (regV n k') = 0 ∧
        triDet (q i) (q j1) (regV n ⟨(k'.val + 1) % n, Nat.mod_lt _ (by omega)⟩) = 0
    · have hne : q j1 - q i ≠ 0 := sub_ne_zero.mpr (fun e => by
        have hi := i.isLt; have hv : (i.val + 1) % m = i.val := congrArg Fin.val (isCCWAll_injective hm hq e)
        rw [fin_succ_val' i] at hv; split_ifs at hv <;> omega)
      have hdn := dotE_self_pos hne
      have hseg_pt : ∀ x : E2, x ∈ convexHull ℝ (Set.range q) → triDet (q i) (q j1) x = 0 →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • q i + t • q j1 := fun x hx hz => by
        have hcr : cross (q j1 - q i) (x - q i) = 0 := hz
        set t := dotE (q j1 - q i) (x - q i) / dotE (q j1 - q i) (q j1 - q i)
        have hxe : x = (1 - t) • q i + t • q j1 := by
          have : x - q i = t • (q j1 - q i) := collinear_eq_smul hne hcr
          apply extE <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          · have := congrArg (fun p : E2 => p 0) this; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
          · have := congrArg (fun p : E2 => p 1) this; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
        refine ⟨t, ?_, ?_, hxe⟩
        · have hm' := (mem_convexHull_ccw_iff hm hq x).mp hx ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hsuc : (⟨((i.val + m - 1) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext (by
            have hi := i.isLt
            change ((i.val + m - 1) % m + 1) % m = i.val
            rw [fin_pred_val' hm i]; split_ifs with h0
            · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
            · rw [show i.val - 1 + 1 = i.val by omega]; exact Nat.mod_eq_of_lt hi)
          rw [hsuc, hxe] at hm'
          have hval : triDet (q ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) (q i) ((1 - t) • q i + t • q j1) =
              t * triDet (q ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) (q i) (q j1) := by
            unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hp := isCCWAll_edge_pos hm hq ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ j1
            (fun e => by have := congrArg Fin.val e; dsimp [j1] at this; rw [fin_pred_val' hm i, fin_succ_val' i] at this; split_ifs at this <;> omega)
            (by have hi := i.isLt; change j1.val ≠ ((i.val + m - 1) % m + 1) % m; rw [show ((i.val + m - 1) % m + 1) % m = i.val from congrArg Fin.val hsuc, show j1.val = (i.val + 1) % m from rfl, fin_succ_val' i]; split_ifs <;> omega)
          rw [hsuc] at hp; rw [hval] at hm'; nlinarith
        · have hm' := (mem_convexHull_ccw_iff hm hq x).mp hx j1
          rw [hxe] at hm'
          have hval : triDet (q j1) (q ⟨(j1.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ((1 - t) • q i + t • q j1) =
              (1 - t) * triDet (q j1) (q ⟨(j1.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q i) := by
            unfold triDet cross; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hp := isCCWAll_edge_pos hm hq j1 i
            (fun e => by have hi := i.isLt; have hv : i.val = (i.val + 1) % m := congrArg Fin.val e; rw [fin_succ_val' i] at hv; split_ifs at hv <;> omega)
            (by have hi := i.isLt; change i.val ≠ ((i.val + 1) % m + 1) % m; rw [fin_succ_val' i]; split_ifs with h0
                · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                · have hs := fin_succ_val' (⟨i.val + 1, by omega⟩ : Fin m); dsimp only at hs; rw [hs]; split_ifs <;> omega)
          rw [hval] at hm'; nlinarith
      rcases hseg_pt (regV n h.choose) (hsub (subset_convexHull ℝ _ ⟨_, rfl⟩)) h.choose_spec.1 with ⟨t1, ht10, ht11, hv1⟩
      rcases hseg_pt (regV n ⟨(h.choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (hsub (subset_convexHull ℝ _ ⟨_, rfl⟩)) h.choose_spec.2 with ⟨t2, ht20, ht21, hv2⟩
      have htne : t1 ≠ t2 := fun e => by
        have := hv1.trans (e ▸ hv2.symm)
        have := congrArg Fin.val (isCCWAll_injective (by omega) (regV_isCCWAll (by omega)) this)
        dsimp at this; rw [fin_succ_val' h.choose] at this; split_ifs at this <;> omega
      refine ⟨(t1 + t2) / 2, ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne htne with hlt | hgt <;> linarith
      · rcases lt_or_gt_of_ne htne with hlt | hgt <;> linarith
      · dsimp only [vPt, rawPos]; dsimp only [j1] at h; simp only [dif_pos h, show (2 * h.choose.val + 1) % 2 = 1 by omega, show ¬((1 : ℕ) = 0) by omega, if_false]
        rw [show (⟨(2 * h.choose.val + 1) / 2, by omega⟩ : Fin n) = h.choose from Fin.ext (by dsimp; omega),
          show (⟨((2 * h.choose.val + 1) / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨(h.choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by change ((2 * h.choose.val + 1) / 2 + 1) % n = (h.choose.val + 1) % n; rw [show (2 * h.choose.val + 1) / 2 = h.choose.val by omega]),
          hv1, hv2]
        apply extE <;> simp <;> ring
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      have hs := ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose_spec
      dsimp only [vPt, rawPos]; dsimp only [j1] at h; simp only [dif_neg h, show (2 * ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose.val) % 2 = 0 by omega, if_true]
      rw [show (⟨2 * ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose.val / 2, _⟩ : Fin n) =
        ((hmid i).resolve_right fun ⟨k', h1, h2, _⟩ => h ⟨k', h1, h2⟩).choose from Fin.ext (by dsimp; omega), ← hs]
      apply extE <;> simp <;> ring
  -- Helper: vPt n (rawPos j) on line of edge i forces j = i!
  have hv_unique_edge : ∀ i j : Fin m,
      triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (vPt n (by omega) (rawPos j)) = 0 → j = i := by
    intro i j hz
    rcases hv_open j with ⟨t, ht0, ht1, hveq⟩
    rw [hveq] at hz
    have hlin : (1 - t) * triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q j) +
        t * triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = 0 := by
      have : triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ((1 - t) • q j + t • q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = _ :=
        triDet_add_lin _ _ _ _ _ _ (by ring)
      linarith
    have h1nn := isCCWAll_edge_nonneg hm hq i j
    have h2nn := isCCWAll_edge_nonneg hm hq i ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hz1 : triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q j) = 0 := by nlinarith
    have hz2 : triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (q ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = 0 := by nlinarith
    have hj_in : j = i ∨ j.val = (i.val + 1) % m := by
      by_contra hno; push Not at hno; exact (isCCWAll_edge_pos hm hq i j hno.1 hno.2).ne' hz1
    have hj1_in : (j.val + 1) % m = i.val ∨ (j.val + 1) % m = (i.val + 1) % m := by
      by_contra hno; push Not at hno
      exact (isCCWAll_edge_pos hm hq i ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ (fun e => hno.1 (congrArg Fin.val e)) hno.2).ne' hz2
    rcases hj_in with hji | hji1
    · exact hji
    · rcases hj1_in with h1 | h2
      · exfalso; have hi := i.isLt; rw [hji1, fin_succ_val' i] at h1; split_ifs at h1 with h0
        · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · have hs := fin_succ_val' (⟨i.val + 1, by omega⟩ : Fin m); dsimp only at hs; rw [hs] at h1; split_ifs at h1 <;> omega
      · exfalso; have hi := i.isLt; rw [hji1, fin_succ_val' i] at h2; split_ifs at h2 with h0
        · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have hs := fin_succ_val' (⟨i.val + 1, by omega⟩ : Fin m); dsimp only at hs; rw [hs] at h2; split_ifs at h2 <;> omega
  have hraw_inj : Function.Injective rawPos := fun i j he =>
    (hv_unique_edge i j (by
      rw [← he]; rcases hv_open i with ⟨t, _, _, hv⟩; rw [hv]
      rw [triDet_add_lin _ _ _ _ _ _ (by ring)]
      unfold triDet cross; simp only [PiLp.sub_apply]; ring)).symm
  have hraw_noadj : ∀ i : Fin m, (rawPos i).val % 2 = 1 → ∀ j : Fin m,
      (rawPos j).val ≠ ((rawPos i).val + 2 * n - 1) % (2 * n) ∧
      (rawPos j).val ≠ ((rawPos i).val + 1) % (2 * n) := by
    intro i hi j
    set ki : Fin n := ⟨(rawPos i).val / 2, by omega⟩
    have hv_on : ∀ r : Fin n, r = ki ∨ r.val = (ki.val + 1) % n →
        triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n r) = 0 := fun r hr => by
      have hm_i := hmatch_raw i; dsimp only at hm_i; rw [if_pos hi] at hm_i
      have hne_v : regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki ≠ 0 := sub_ne_zero.mpr (fun e => by
        have := congrArg Fin.val (isCCWAll_injective (by omega) (regV_isCCWAll (by omega)) e)
        dsimp at this; rw [fin_succ_val' ki] at this; split_ifs at this <;> omega)
      have hne_q : q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - q i ≠ 0 := sub_ne_zero.mpr (fun e => by
        have hi := i.isLt; have hv : (i.val + 1) % m = i.val := congrArg Fin.val (isCCWAll_injective hm hq e)
        rw [fin_succ_val' i] at hv; split_ifs at hv <;> omega)
      have hcr : cross (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki)
          (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - q i) = 0 := by
        have : cross (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki)
            (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - q i) =
            triDet (regV n ki) (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) -
            triDet (regV n ki) (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q i) := by
          unfold triDet cross; simp only [PiLp.sub_apply]; ring
        linarith [hm_i.1, hm_i.2]
      have hcr_r : cross (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki) (regV n r - q i) = 0 := by
        have : cross (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki) (regV n r - q i) =
            triDet (regV n ki) (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (regV n r) -
            triDet (regV n ki) (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q i) := by
          unfold triDet cross; simp only [PiLp.sub_apply]; ring
        have hz : triDet (regV n ki) (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (regV n r) = 0 := by
          rcases hr with rfl | h2
          · unfold triDet cross; simp only [PiLp.sub_apply]; ring
          · rw [show r = ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h2]
            unfold triDet cross; simp only [PiLp.sub_apply]; ring
        linarith [hm_i.1, hz]
      set μ := dotE (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - q i) /
        dotE (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki) (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki)
      have heq_q : q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - q i = μ • (regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - regV n ki) :=
        collinear_eq_smul hne_v hcr
      change cross (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - q i) (regV n r - q i) = 0
      rw [heq_q, cross_smul_left, hcr_r, mul_zero]
    constructor
    · intro hprev
      have hj_even : (rawPos j).val % 2 = 0 := by rw [hprev, fin_pred_val' (by omega) (rawPos i)]; split_ifs <;> omega
      have hjk : (⟨(rawPos j).val / 2, by omega⟩ : Fin n) = ki := Fin.ext (by
        dsimp [ki]; rw [hprev, fin_pred_val' (by omega) (rawPos i)]; split_ifs <;> omega)
      have hvp : vPt n (by omega) (rawPos j) = regV n ki := by
        dsimp [vPt]; rw [if_pos hj_even, hjk]
      have hji := hv_unique_edge i j (by rw [hvp]; exact hv_on ki (Or.inl rfl))
      rw [hji] at hprev; have := (rawPos i).isLt; rw [fin_pred_val' (by omega) (rawPos i)] at hprev; split_ifs at hprev <;> omega
    · intro hnext
      have hj_even : (rawPos j).val % 2 = 0 := by rw [hnext, fin_succ_val' (rawPos i)]; split_ifs <;> omega
      have hjk : ((⟨(rawPos j).val / 2, by omega⟩ : Fin n).val) = (ki.val + 1) % n := by
        have hri := (rawPos i).isLt; have hki := ki.isLt; have hkieq : ki.val = (rawPos i).val / 2 := rfl
        change (rawPos j).val / 2 = (ki.val + 1) % n
        rw [hnext, fin_succ_val' (rawPos i), fin_succ_val' ki]; split_ifs <;> omega
      have hvp : vPt n (by omega) (rawPos j) = regV n ⟨(ki.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        dsimp [vPt]; rw [if_pos hj_even]; congr 1; exact Fin.ext hjk
      have hji := hv_unique_edge i j (by rw [hvp]; exact hv_on _ (Or.inr rfl))
      rw [hji] at hnext; have := (rawPos i).isLt; rw [fin_succ_val' (rawPos i)] at hnext; split_ifs at hnext <;> omega
  -- Cyclic shift rawPos so minimum value is at index 0!
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rcases Finset.exists_min_image Finset.univ rawPos Finset.univ_nonempty with ⟨s0, _, hs0_min⟩
  let q' : Fin m → E2 := fun i => q ⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
  let lbl : Fin m → Fin (2 * n) := fun i => rawPos ⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
  have hq'_ccw : IsCCWAll q' := isCCWAll_of_edges hm fun i j h1 h2 => by
    have hmod := add_mod_succ' s0.val i.val (k := m)
    dsimp [q']
    rw [show (⟨(s0.val + (i.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨((s0.val + i.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod]
    refine isCCWAll_edge_pos hm hq _ _ (fun e => h1 (Fin.ext ?_)) (fun e => h2 ?_)
    · have hv : (s0.val + j.val) % m = (s0.val + i.val) % m := congrArg Fin.val e
      by_cases hj : s0.val + j.val < m <;> by_cases hi : s0.val + i.val < m
      · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at hv; omega
      · rw [Nat.mod_eq_of_lt hj, show s0.val + i.val = (s0.val + i.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt hi, show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show s0.val + j.val = (s0.val + j.val - m) + m by omega, show s0.val + i.val = (s0.val + i.val - m) + m by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · dsimp at e; rw [← hmod] at e
      have hi1_lt := Nat.mod_lt (i.val + 1) (by omega : 0 < m)
      by_cases hj : s0.val + j.val < m <;> by_cases hi : s0.val + (i.val + 1) % m < m
      · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at e; omega
      · rw [Nat.mod_eq_of_lt hj, show s0.val + (i.val + 1) % m = (s0.val + (i.val + 1) % m - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e; omega
      · rw [Nat.mod_eq_of_lt hi, show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e; omega
      · rw [show s0.val + j.val = (s0.val + j.val - m) + m by omega, show s0.val + (i.val + 1) % m = (s0.val + (i.val + 1) % m - m) + m by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
  have hsh_eq : shoelace (by omega) q' = shoelace (by omega) q := by
    dsimp [shoelace, q']
    refine Finset.sum_equiv (Equiv.ofBijective (fun i : Fin m => (⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
      ⟨fun i j e => Fin.ext (by
        have hv : (s0.val + i.val) % m = (s0.val + j.val) % m := congrArg Fin.val e
        by_cases hi : s0.val + i.val < m <;> by_cases hj : s0.val + j.val < m
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
        · rw [Nat.mod_eq_of_lt hi, show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt hj, show s0.val + i.val = (s0.val + i.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [show s0.val + i.val = (s0.val + i.val - m) + m by omega, show s0.val + j.val = (s0.val + j.val - m) + m by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega),
       fun j => ⟨⟨(j.val + m - s0.val) % m, Nat.mod_lt _ (by omega)⟩, Fin.ext (by
        dsimp
        by_cases hle : s0.val ≤ j.val
        · rw [show j.val + m - s0.val = (j.val - s0.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show j.val - s0.val < m by omega), show s0.val + (j.val - s0.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · rw [Nat.mod_eq_of_lt (show j.val + m - s0.val < m by omega),
            show s0.val + (j.val + m - s0.val) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])⟩⟩)
      (fun _ => by simp) (fun i _ => by
        congr 2; exact Fin.ext (add_mod_succ' s0.val i.val (k := m)))
  have hlbl_min : ∀ i : Fin m, lbl ⟨0, by omega⟩ ≤ lbl i := fun i => by
    dsimp [lbl]; rw [show (⟨s0.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = s0 from Fin.ext (Nat.mod_eq_of_lt s0.isLt)]
    exact hs0_min _ (Finset.mem_univ _)
  have hlbl_inj : Function.Injective lbl := fun i j e => by
    have := congrArg Fin.val (hraw_inj e); dsimp at this
    apply Fin.ext
    by_cases hi : s0.val + i.val < m <;> by_cases hj : s0.val + j.val < m
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; omega
    · rw [Nat.mod_eq_of_lt hi, show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [Nat.mod_eq_of_lt hj, show s0.val + i.val = (s0.val + i.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [show s0.val + i.val = (s0.val + i.val - m) + m by omega, show s0.val + j.val = (s0.val + j.val - m) + m by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have hlbl_strict : StrictMono lbl := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · exact lt_of_le_of_ne (by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hlbl_min j) (fun e => hij.ne (hlbl_inj e))
    · have h0i : (⟨0, by omega⟩ : Fin m) < i := by simp only [Fin.lt_def]; omega
      rcases hv_open ⟨(s0.val + 0) % m, Nat.mod_lt _ (by omega)⟩ with ⟨t0, ht00, ht01, hv0⟩
      rcases hv_open ⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ with ⟨ti, hti0, hti1, hvi⟩
      rcases hv_open ⟨(s0.val + j.val) % m, Nat.mod_lt _ (by omega)⟩ with ⟨tj, htj0, htj1, hvj⟩
      have hvp : 0 < triDet (vPt n (by omega) (lbl ⟨0, by omega⟩)) (vPt n (by omega) (lbl i)) (vPt n (by omega) (lbl j)) := by
        have hpos := triDet_open_seg_pos hm hq'_ccw h0i hij ht00 ht01 hti0 hti1 htj0 htj1
        dsimp [q', lbl] at hpos ⊢
        have hm0 : (⟨(s0.val + (0 + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨((s0.val + 0) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (add_mod_succ' s0.val 0)
        have hmi : (⟨(s0.val + (i.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨((s0.val + i.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (add_mod_succ' s0.val i.val)
        have hmj : (⟨(s0.val + (j.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨((s0.val + j.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (add_mod_succ' s0.val j.val)
        simp only [add_zero] at hm0 hv0 ⊢; rw [hv0, hvi, hvj, ← hm0, ← hmi, ← hmj]; exact hpos
      have hcyc := (triDet_vPt_cyclic_pos_iff hn
        (fun e => h0i.ne (hlbl_inj e)) (fun e => hij.ne (hlbl_inj e)) (fun e => (lt_trans h0i hij).ne' (hlbl_inj e))
        (fun hx => ⟨(hraw_noadj _ hx _).1, (hraw_noadj _ hx _).2, (hraw_noadj _ hx _).1, (hraw_noadj _ hx _).2⟩)
        (fun hx => ⟨(hraw_noadj _ hx _).1, (hraw_noadj _ hx _).2, (hraw_noadj _ hx _).1, (hraw_noadj _ hx _).2⟩)
        (fun hx => ⟨(hraw_noadj _ hx _).1, (hraw_noadj _ hx _).2, (hraw_noadj _ hx _).1, (hraw_noadj _ hx _).2⟩)).mp hvp
      have h0_le_i := hlbl_min i
      have h0_le_j := hlbl_min j
      simp only [Fin.lt_def, Fin.le_def] at h0_le_i h0_le_j hcyc ⊢
      omega
  refine ⟨q', lbl, hq'_ccw, hsh_eq, ?_, hlbl_strict, fun i hi j => hraw_noadj _ hi _, ?_⟩
  · intro i k; dsimp [q']
    rw [show (⟨(s0.val + (i.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨((s0.val + i.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext (add_mod_succ' s0.val i.val)]
    exact (mem_convexHull_ccw_iff hm hq _).mp (hsub (subset_convexHull ℝ _ ⟨k, rfl⟩)) _
  · intro i; dsimp [q', lbl]
    rw [show (⟨(s0.val + (i.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨((s0.val + i.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext (add_mod_succ' s0.val i.val)]
    exact hmatch_raw _


/-! ### Module S5final -/

/-! ## Section 5f: Dihedral actions, scaling, dispatchers, lower bounds, and main theorem -/

noncomputable def rotE (n : ℕ) (r : ℕ) (x : E2) : E2 :=
  let θ := 2 * Real.pi * (r : ℝ) / n
  mkE (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1)

def refE (x : E2) : E2 := mkE (x 0) (-(x 1))

lemma rotE_cross (n r : ℕ) (u v : E2) : cross (rotE n r u) (rotE n r v) = cross u v := by
  dsimp [rotE]; unfold cross; simp only [mkE_zero, mkE_one]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * (r : ℝ) / n); linear_combination (u 0 * v 1 - u 1 * v 0) * h

lemma rotE_triDet (n r : ℕ) (a b c : E2) :
    triDet (rotE n r a) (rotE n r b) (rotE n r c) = triDet a b c := by
  dsimp [rotE]; unfold triDet cross; simp only [PiLp.sub_apply, mkE_zero, mkE_one]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * (r : ℝ) / n); linear_combination ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * h

lemma rotE_add (n r : ℕ) (u v : E2) : rotE n r (u + v) = rotE n r u + rotE n r v := by
  apply extE <;> (simp only [rotE, mkE_zero, mkE_one, PiLp.add_apply]; ring)

lemma rotE_smul (n r : ℕ) (t : ℝ) (u : E2) : rotE n r (t • u) = t • rotE n r u := by
  apply extE <;> (simp only [rotE, mkE_zero, mkE_one, PiLp.smul_apply, smul_eq_mul]; ring)

lemma rotE_regV {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < n) (k : Fin n) :
    rotE n r (regV n k) = regV n ⟨(k.val + r) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  dsimp [rotE, regV]
  apply extE <;> simp only [mkE_zero, mkE_one]
  · rw [← Real.cos_add]
    by_cases hw : k.val + r < n
    · rw [Nat.mod_eq_of_lt hw]; congr 1; push_cast; ring
    · rw [show (k.val + r) % n = k.val + r - n by
        conv_lhs => rw [show k.val + r = (k.val + r - n) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)]
      rw [show 2 * Real.pi * (r : ℝ) / n + 2 * Real.pi * (k.val : ℝ) / n =
        2 * Real.pi * ((k.val + r - n : ℕ) : ℝ) / n + 2 * Real.pi by
        rw [Nat.cast_sub (by omega : n ≤ k.val + r)]; push_cast; field_simp [hn_pos.ne']; ring, Real.cos_add_two_pi]
  · rw [← Real.sin_add]
    by_cases hw : k.val + r < n
    · rw [Nat.mod_eq_of_lt hw]; congr 1; push_cast; ring
    · rw [show (k.val + r) % n = k.val + r - n by
        conv_lhs => rw [show k.val + r = (k.val + r - n) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)]
      rw [show 2 * Real.pi * (r : ℝ) / n + 2 * Real.pi * (k.val : ℝ) / n =
        2 * Real.pi * ((k.val + r - n : ℕ) : ℝ) / n + 2 * Real.pi by
        rw [Nat.cast_sub (by omega : n ≤ k.val + r)]; push_cast; field_simp [hn_pos.ne']; ring, Real.sin_add_two_pi]

lemma refE_cross (u v : E2) : cross (refE u) (refE v) = -cross u v := by
  dsimp [refE]; unfold cross; simp only [mkE_zero, mkE_one]; ring

lemma refE_triDet (a b c : E2) : triDet (refE a) (refE b) (refE c) = -triDet a b c := by
  dsimp [refE]; unfold triDet cross; simp only [PiLp.sub_apply, mkE_zero, mkE_one]; ring

lemma refE_add (u v : E2) : refE (u + v) = refE u + refE v := by
  apply extE <;> (simp only [refE, mkE_zero, mkE_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring)

lemma refE_smul (t : ℝ) (u : E2) : refE (t • u) = t • refE u := by
  apply extE <;> (simp only [refE, mkE_zero, mkE_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring)

lemma refE_regV {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    refE (regV n k) = regV n ⟨(n - k.val) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  dsimp [refE, regV]
  apply extE <;> simp only [mkE_zero, mkE_one]
  · by_cases hk0 : k.val = 0
    · simp [hk0]
    · rw [Nat.mod_eq_of_lt (show n - k.val < n by omega)]
      rw [show 2 * Real.pi * ((n - k.val : ℕ) : ℝ) / n = 2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / n by
        rw [Nat.cast_sub (by omega : k.val ≤ n)]; field_simp [hn_pos.ne'], Real.cos_two_pi_sub]
  · by_cases hk0 : k.val = 0
    · simp [hk0]
    · rw [Nat.mod_eq_of_lt (show n - k.val < n by omega)]
      rw [show 2 * Real.pi * ((n - k.val : ℕ) : ℝ) / n = 2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / n by
        rw [Nat.cast_sub (by omega : k.val ≤ n)]; field_simp [hn_pos.ne'], Real.sin_two_pi_sub]

lemma dActNat_pred_mod {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) (k : Fin n) :
    dActNat n r false (2 * k.val) = 2 * ((k.val + r) % n) := by
  dsimp [dActNat]
  by_cases hw : k.val + r < n
  · rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show (k.val + r) % n = k.val + r - n by
      conv_lhs => rw [show k.val + r = (k.val + r - n) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)]
    rw [show 2 * k.val + 2 * r = 2 * (k.val + r - n) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma dActNat_edge_mod {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) (k : Fin n) :
    dActNat n r false (2 * k.val + 1) = 2 * ((k.val + r) % n) + 1 := by
  dsimp [dActNat]
  by_cases hw : k.val + r < n
  · rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show (k.val + r) % n = k.val + r - n by
      conv_lhs => rw [show k.val + r = (k.val + r - n) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)]
    rw [show 2 * k.val + 1 + 2 * r = (2 * (k.val + r - n) + 1) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

-- Cyclic shift preserving strictly-increasing label order given any labeled CCW polygon
lemma rot_and_shift_labels {n m : ℕ} (hn : 5 ≤ n) (hm : 3 ≤ m)
    (q : Fin m → E2) (lbl : Fin m → Fin (2 * n))
    (hnn : ∀ i : Fin m, ∀ k : Fin n,
      0 ≤ triDet (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k))
    (hstrict : StrictMono lbl)
    (hmatch : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin n := ⟨(lbl i).val / 2, by omega⟩
      if (lbl i).val % 2 = 1 then
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q j1) = 0
      else q i + q j1 = (2 : ℝ) • regV n k)
    (r : ℕ) (hr : r < n) (ref : Bool) :
    ∃ (q' : Fin m → E2) (lbl' : Fin m → Fin (2 * n)),
      shoelace (by omega) q' = shoelace (by omega) q ∧
      (∀ i : Fin m, ∀ k : Fin n,
        0 ≤ triDet (q' i) (q' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k)) ∧
      StrictMono lbl' ∧
      sameSetNat (List.ofFn (fun i : Fin m => (lbl' i).val))
        ((List.ofFn (fun i : Fin m => (lbl i).val)).map (dActNat n r ref)) = true ∧
      (∀ i : Fin m,
        let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        let k : Fin n := ⟨(lbl' i).val / 2, by omega⟩
        if (lbl' i).val % 2 = 1 then
          triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q' i) = 0 ∧
          triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (q' j1) = 0
        else q' i + q' j1 = (2 : ℝ) • regV n k) := by
  -- Step 1: apply rotE n r
  let qr : Fin m → E2 := fun i => rotE n r (q i)
  let lr : Fin m → Fin (2 * n) := fun i => ⟨dActNat n r false (lbl i).val, by dsimp [dActNat]; exact Nat.mod_lt _ (by omega)⟩
  have hqr_nn : ∀ i k, 0 ≤ triDet (qr i) (qr ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k) := fun i k => by
    have hk_eq : regV n k = rotE n r (regV n ⟨(k.val + n - r) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [rotE_regV (by omega) r hr]; congr 1; apply Fin.ext; dsimp
      by_cases hle : r ≤ k.val
      · rw [show k.val + n - r = (k.val - r) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show k.val - r < n by omega), show k.val - r + r = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      · rw [Nat.mod_eq_of_lt (show k.val + n - r < n by omega),
          show k.val + n - r + r = k.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    rw [hk_eq, rotE_triDet]; exact hnn i _
  have hqr_sh : shoelace (by omega) qr = shoelace (by omega) q :=
    Finset.sum_congr rfl fun i _ => rotE_cross n r _ _
  have hqr_match : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin n := ⟨(lr i).val / 2, by omega⟩
      if (lr i).val % 2 = 1 then
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (qr i) = 0 ∧
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (qr j1) = 0
      else qr i + qr j1 = (2 : ℝ) • regV n k := by
    intro i j1 k
    have hm_i := hmatch i; dsimp only at hm_i
    set k0 : Fin n := ⟨(lbl i).val / 2, by omega⟩
    by_cases hodd : (lbl i).val % 2 = 1
    · have hl_eq : (lbl i).val = 2 * k0.val + 1 := by dsimp [k0]; omega
      have hlr_eq : (lr i).val = 2 * ((k0.val + r) % n) + 1 := by dsimp [lr]; rw [hl_eq]; exact dActNat_edge_mod (by omega) hr k0
      have hmod1 : (lr i).val % 2 = 1 := by omega
      have hk_eq : k = ⟨(k0.val + r) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [k]; omega)
      have hk1_eq : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨((k0.val + 1) % n + r) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
        rw [hk_eq]; dsimp; rw [Nat.add_mod ((k0.val + r) % n) 1 n, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((k0.val + 1) % n) r n, Nat.mod_mod, ← Nat.add_mod]; ring_nf)
      rw [if_pos hodd] at hm_i; rw [if_pos hmod1, hk1_eq, hk_eq]
      rw [← rotE_regV (by omega) r hr k0, ← rotE_regV (by omega) r hr ⟨(k0.val + 1) % n, Nat.mod_lt _ (by omega)⟩]
      exact ⟨by rw [rotE_triDet]; exact hm_i.1, by rw [rotE_triDet]; exact hm_i.2⟩
    · have hl_eq : (lbl i).val = 2 * k0.val := by dsimp [k0]; omega
      have hlr_eq : (lr i).val = 2 * ((k0.val + r) % n) := by dsimp [lr]; rw [hl_eq]; exact dActNat_pred_mod (by omega) hr k0
      have hmod0 : (lr i).val % 2 = 0 := by omega
      have hk_eq : k = ⟨(k0.val + r) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [k]; omega)
      rw [if_neg hodd] at hm_i; rw [if_neg (by omega), hk_eq, ← rotE_regV (by omega) r hr k0]
      dsimp [qr]; rw [← rotE_add, hm_i, rotE_smul]
  -- Step 2: optionally apply refE + reverse index i ↦ m - 1 - i
  let qt : Fin m → E2 := if ref then fun i => refE (qr ⟨m - 1 - i.val, by omega⟩) else qr
  let lt : Fin m → Fin (2 * n) :=
    if ref then fun i =>
      let j : Fin m := ⟨(m - 1 - i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      ⟨(2 * n - (lr j).val) % (2 * n), Nat.mod_lt _ (by omega)⟩
    else lr
  have hqt_sh : shoelace (by omega) qt = shoelace (by omega) q := by
    rw [← hqr_sh]; dsimp [qt]; split_ifs
    · dsimp [shoelace]
      refine Finset.sum_equiv (Equiv.ofBijective (fun i : Fin m => (⟨(m - 1 - i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
        ⟨fun i j e => Fin.ext (by
          have hv := congrArg Fin.val e; dsimp at hv
          have hi := i.isLt; have hj := j.isLt
          rw [fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩, fin_pred_val' hm ⟨m - 1 - j.val, by omega⟩] at hv
          dsimp only at hv; split_ifs at hv <;> omega),
         fun j => ⟨⟨(m - 2 + m - j.val) % m, Nat.mod_lt _ (by omega)⟩, Fin.ext (by
          dsimp; have hj := j.isLt
          by_cases h1 : j.val = m - 1
          · rw [h1, show (m - 2 + m - (m - 1)) % m = m - 1 by
              rw [show m - 2 + m - (m - 1) = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)]
            simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
          · have h2 : (m - 2 + m - j.val) % m = m - 2 - j.val := by
              rw [show m - 2 + m - j.val = (m - 2 - j.val) + m by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h2, show m - 1 - (m - 2 - j.val) + m - 1 = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj])⟩⟩)
        (fun _ => by simp) (fun i _ => by
          have hi := i.isLt
          have h1 : (⟨m - 1 - (i.val + 1) % m, by omega⟩ : Fin m) = ⟨(m - 1 - i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by change m - 1 - (i.val + 1) % m = (m - 1 - i.val + m - 1) % m; rw [fin_succ_val' i, fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩]; dsimp only; split_ifs <;> omega)
          have h2 : (⟨((m - 1 - i.val + m - 1) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1 - i.val, by omega⟩ :=
            Fin.ext (by change ((m - 1 - i.val + m - 1) % m + 1) % m = m - 1 - i.val
                        rw [fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩]; dsimp only; split_ifs with h0
                        · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
                        · rw [show m - 1 - i.val - 1 + 1 = m - 1 - i.val by omega]; exact Nat.mod_eq_of_lt (by omega))
          change cross (refE (qr ⟨m - 1 - i.val, by omega⟩)) (refE (qr ⟨m - 1 - (i.val + 1) % m, by omega⟩)) = cross (qr ⟨(m - 1 - i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) (qr ⟨((m - 1 - i.val + m - 1) % m + 1) % m, Nat.mod_lt _ (by omega)⟩)
          rw [h1, h2, refE_cross, cross_anti, neg_neg])
    · rfl
  have hqt_nn : ∀ i k, 0 ≤ triDet (qt i) (qt ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (regV n k) := by
    intro i k; dsimp [qt]; split_ifs
    · have hi := i.isLt
      have h1 : (⟨m - 1 - (i.val + 1) % m, by omega⟩ : Fin m) = ⟨(m - 1 - i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by change m - 1 - (i.val + 1) % m = (m - 1 - i.val + m - 1) % m; rw [fin_succ_val' i, fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩]; dsimp only; split_ifs <;> omega)
      have h2 : (⟨((m - 1 - i.val + m - 1) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1 - i.val, by omega⟩ :=
        Fin.ext (by change ((m - 1 - i.val + m - 1) % m + 1) % m = m - 1 - i.val; rw [fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩]; dsimp only; split_ifs with h0
                    · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
                    · rw [show m - 1 - i.val - 1 + 1 = m - 1 - i.val by omega]; exact Nat.mod_eq_of_lt (by omega))
      have hk_eq : regV n k = refE (regV n ⟨(n - k.val) % n, Nat.mod_lt _ (by omega)⟩) := by
        rw [refE_regV (by omega)]; congr 1; apply Fin.ext; dsimp
        by_cases hk0 : k.val = 0; simp [hk0]
        rw [Nat.mod_eq_of_lt (show n - k.val < n by omega), show n - (n - k.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      dsimp only; rw [h1, hk_eq, refE_triDet, show triDet (qr ⟨m - 1 - i.val, _⟩) (qr ⟨(m - 1 - i.val + m - 1) % m, _⟩) _ =
        -triDet (qr ⟨(m - 1 - i.val + m - 1) % m, _⟩) (qr ⟨m - 1 - i.val, _⟩) _ by
        unfold triDet cross; simp only [PiLp.sub_apply]; ring, neg_neg, ← h2]
      exact hqr_nn _ _
    · exact hqr_nn i k
  have hqt_match : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin n := ⟨(lt i).val / 2, by omega⟩
      if (lt i).val % 2 = 1 then
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (qt i) = 0 ∧
        triDet (regV n k) (regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (qt j1) = 0
      else qt i + qt j1 = (2 : ℝ) • regV n k := by
    intro i j1 k; dsimp only [qt, lt]; by_cases href : ref = true
    · simp only [href, if_true]
      have hi := i.isLt
      set j : Fin m := ⟨(m - 1 - i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hj1_eq : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1 - i.val, by omega⟩ :=
        Fin.ext (by change ((m - 1 - i.val + m - 1) % m + 1) % m = m - 1 - i.val; rw [fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩]; dsimp only; split_ifs with h0
                    · rw [h0, show m - 1 + 1 = m by omega, Nat.mod_self]
                    · rw [show m - 1 - i.val - 1 + 1 = m - 1 - i.val by omega]; exact Nat.mod_eq_of_lt (by omega))
      have hi1_eq : (⟨m - 1 - j1.val, by omega⟩ : Fin m) = j :=
        Fin.ext (by change m - 1 - (i.val + 1) % m = (m - 1 - i.val + m - 1) % m; rw [fin_succ_val' i, fin_pred_val' hm ⟨m - 1 - i.val, by omega⟩]; dsimp only; split_ifs <;> omega)
      have hm_j := hqr_match j; dsimp only at hm_j; rw [hj1_eq] at hm_j
      set kj : Fin n := ⟨(lr j).val / 2, by omega⟩
      have hlj_lt := (lr j).isLt
      by_cases hodd : (lr j).val % 2 = 1
      · have hl_eq : (lr j).val = 2 * kj.val + 1 := by dsimp [kj]; omega
        have hlt_eq : (2 * n - (lr j).val) % (2 * n) = 2 * (n - 1 - kj.val) + 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hk_eq : k = ⟨(n - 1 - kj.val) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          change (lt i).val / 2 = (n - 1 - kj.val) % n; dsimp only [lt]; rw [if_pos href]; dsimp [j] at hlt_eq ⊢; rw [hlt_eq, Nat.mod_eq_of_lt (by omega)]; omega)
        have hrev_k1 : regV n k = refE (regV n ⟨(kj.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
          rw [refE_regV (by omega), hk_eq]; congr 1; apply Fin.ext; dsimp
          by_cases hw : kj.val + 1 < n
          · have hkj := kj.isLt; rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (show n - (kj.val + 1) < n by omega), Nat.mod_eq_of_lt (show n - 1 - kj.val < n by omega)]; omega
          · rw [show kj.val + 1 = n by omega, Nat.mod_self, show kj.val = n - 1 by omega]; simp
        have hrev_k : regV n ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = refE (regV n kj) := by
          rw [refE_regV (by omega), hk_eq]; congr 1; apply Fin.ext; dsimp
          by_cases h0 : kj.val = 0
          · rw [h0, Nat.mod_eq_of_lt (show n - 1 - 0 < n by omega), show n - 1 - 0 + 1 = n by omega, Nat.mod_self]; simp
          · rw [Nat.mod_eq_of_lt (show n - 1 - kj.val < n by omega), Nat.mod_eq_of_lt (show n - 1 - kj.val + 1 < n by omega),
              Nat.mod_eq_of_lt (show n - kj.val < n by omega)]; omega
        rw [if_pos hodd] at hm_j; rw [if_pos (by omega), hi1_eq, hrev_k1, hrev_k]
        have hswap : ∀ x : E2, triDet (refE (regV n ⟨(kj.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) (refE (regV n kj)) (refE x) =
            triDet (regV n kj) (regV n ⟨(kj.val + 1) % n, Nat.mod_lt _ (by omega)⟩) x := fun x => by
          rw [refE_triDet]; unfold triDet cross; simp only [PiLp.sub_apply]; ring
        rw [hswap, hswap]; exact ⟨hm_j.2, hm_j.1⟩
      · have hl_eq : (lr j).val = 2 * kj.val := by dsimp [kj]; omega
        have hlt_eq : (2 * n - (lr j).val) % (2 * n) = 2 * ((n - kj.val) % n) := by
          by_cases h0 : kj.val = 0
          · simp [hl_eq, h0]
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hk_eq : k = ⟨(n - kj.val) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          change (lt i).val / 2 = (n - kj.val) % n; dsimp only [lt]; rw [if_pos href]; dsimp [j] at hlt_eq ⊢; rw [hlt_eq]; omega)
        rw [if_neg hodd] at hm_j; rw [if_neg (by omega), hi1_eq, hk_eq, ← refE_regV (by omega) kj]
        rw [← refE_add, add_comm, hm_j, refE_smul]
    · have hm' := hqr_match i; dsimp only at hm'
      have hk_e : k = ⟨(lr i).val / 2, by omega⟩ := Fin.ext (by change (lt i).val / 2 = (lr i).val / 2; simp only [lt, href, Bool.false_eq_true, if_false])
      simp only [href, Bool.false_eq_true, if_false]; rw [hk_e]; exact hm'
  -- Step 3: cyclic shift so minimum of lt is at index 0 -> StrictMono!
  have hlt_inj : Function.Injective lt := by
    intro a b e
    have hlr_inj : Function.Injective lr := fun x y hxy => by
      have hv := congrArg Fin.val hxy; dsimp [lr, dActNat] at hv
      have hx := (lbl x).isLt; have hy := (lbl y).isLt
      have hx_eq : (lbl x).val = (lbl y).val := by
        by_cases h1 : (lbl x).val + 2 * r < 2 * n <;> by_cases h2 : (lbl y).val + 2 * r < 2 * n
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
        · rw [Nat.mod_eq_of_lt h1, show (lbl y).val + 2 * r = ((lbl y).val + 2 * r - 2 * n) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt h2, show (lbl x).val + 2 * r = ((lbl x).val + 2 * r - 2 * n) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [show (lbl x).val + 2 * r = ((lbl x).val + 2 * r - 2 * n) + 2 * n by omega,
            show (lbl y).val + 2 * r = ((lbl y).val + 2 * r - 2 * n) + 2 * n by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      exact hstrict.injective (Fin.ext hx_eq)
    dsimp [lt] at e; by_cases href : ref = true
    · simp only [href, if_true] at e
      have hv := congrArg Fin.val e; dsimp at hv
      have hx := (lr ⟨(m - 1 - a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩).isLt
      have hy := (lr ⟨(m - 1 - b.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩).isLt
      set xa : Fin m := ⟨(m - 1 - a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      set xb : Fin m := ⟨(m - 1 - b.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have heq_lr : (lr xa).val = (lr xb).val := by
        have hv' : (2 * n - (lr xa).val) % (2 * n) = (2 * n - (lr xb).val) % (2 * n) := hv
        by_cases h1 : (lr xa).val = 0 <;> by_cases h2 : (lr xb).val = 0
        · omega
        · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv'; omega
        · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv'; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv'; omega
      have hje : (m - 1 - a.val + m - 1) % m = (m - 1 - b.val + m - 1) % m := congrArg Fin.val (hlr_inj (Fin.ext heq_lr))
      rw [fin_pred_val' hm ⟨m - 1 - a.val, by omega⟩, fin_pred_val' hm ⟨m - 1 - b.val, by omega⟩] at hje
      dsimp only at hje; apply Fin.ext; have ha := a.isLt; have hb := b.isLt; split_ifs at hje <;> omega
    · simp only [href, if_false] at e; exact hlr_inj e
  -- lt is cyclically strictly increasing! Prove in 10 lines for both ref=false and ref=true:
  have hcyc_inc : ∀ a b c : Fin m, a < b → b < c →
      ((lt a < lt b ∧ lt b < lt c) ∨ (lt b < lt c ∧ lt c < lt a) ∨ (lt c < lt a ∧ lt a < lt b)) := by
    have hshift_cyc : ∀ (x y z : Fin (2 * n)) (d : ℕ), d < 2 * n →
        ((x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)) →
        let sx := (x.val + d) % (2 * n); let sy := (y.val + d) % (2 * n); let sz := (z.val + d) % (2 * n)
        (sx < sy ∧ sy < sz) ∨ (sy < sz ∧ sz < sx) ∨ (sz < sx ∧ sx < sy) := by
      intro x y z d hd h sx sy sz
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
      simp only [Fin.lt_def] at h
      have ex : sx = if x.val + d < 2 * n then x.val + d else x.val + d - 2 * n := by
        dsimp [sx]; split_ifs with h1; exact Nat.mod_eq_of_lt h1
        conv_lhs => rw [show x.val + d = (x.val + d - 2 * n) + 2 * n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have ey : sy = if y.val + d < 2 * n then y.val + d else y.val + d - 2 * n := by
        dsimp [sy]; split_ifs with h1; exact Nat.mod_eq_of_lt h1
        conv_lhs => rw [show y.val + d = (y.val + d - 2 * n) + 2 * n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have ez : sz = if z.val + d < 2 * n then z.val + d else z.val + d - 2 * n := by
        dsimp [sz]; split_ifs with h1; exact Nat.mod_eq_of_lt h1
        conv_lhs => rw [show z.val + d = (z.val + d - 2 * n) + 2 * n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [ex, ey, ez]; split_ifs <;> omega
    have hneg_cyc : ∀ x y z : Fin (2 * n),
        ((x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)) →
        let nx := (2 * n - x.val) % (2 * n); let ny := (2 * n - y.val) % (2 * n); let nz := (2 * n - z.val) % (2 * n)
        (nx < nz ∧ nz < ny) ∨ (nz < ny ∧ ny < nx) ∨ (ny < nx ∧ nx < nz) := by
      intro x y z h nx ny nz
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
      simp only [Fin.lt_def] at h
      have ex : nx = if x.val = 0 then 0 else 2 * n - x.val := by dsimp [nx]; split_ifs with h0; simp [h0]; exact Nat.mod_eq_of_lt (by omega)
      have ey : ny = if y.val = 0 then 0 else 2 * n - y.val := by dsimp [ny]; split_ifs with h0; simp [h0]; exact Nat.mod_eq_of_lt (by omega)
      have ez : nz = if z.val = 0 then 0 else 2 * n - z.val := by dsimp [nz]; split_ifs with h0; simp [h0]; exact Nat.mod_eq_of_lt (by omega)
      rw [ex, ey, ez]; split_ifs <;> omega
    have hlr_cyc : ∀ a b c : Fin m,
        ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) →
        ((lr a < lr b ∧ lr b < lr c) ∨ (lr b < lr c ∧ lr c < lr a) ∨ (lr c < lr a ∧ lr a < lr b)) := by
      intro a b c h
      have h0 : (lbl a < lbl b ∧ lbl b < lbl c) ∨ (lbl b < lbl c ∧ lbl c < lbl a) ∨ (lbl c < lbl a ∧ lbl a < lbl b) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hstrict h1, hstrict h2⟩
        · exact Or.inr (Or.inl ⟨hstrict h1, hstrict h2⟩)
        · exact Or.inr (Or.inr ⟨hstrict h1, hstrict h2⟩)
      exact hshift_cyc (lbl a) (lbl b) (lbl c) (2 * r) (by omega) h0
    intro a b c hab hbc; dsimp [lt]; by_cases href : ref = true
    · simp only [href, if_true]
      set ja : Fin m := ⟨(m - 1 - a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      set jb : Fin m := ⟨(m - 1 - b.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      set jc : Fin m := ⟨(m - 1 - c.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hrev : (jc < jb ∧ jb < ja) ∨ (jb < ja ∧ ja < jc) ∨ (ja < jc ∧ jc < jb) := by
        simp only [Fin.lt_def] at hab hbc ⊢; have hc := c.isLt
        dsimp [ja, jb, jc]
        have ha := a.isLt; have hb := b.isLt; rw [fin_pred_val' hm ⟨m - 1 - a.val, by omega⟩, fin_pred_val' hm ⟨m - 1 - b.val, by omega⟩, fin_pred_val' hm ⟨m - 1 - c.val, by omega⟩]
        dsimp only; split_ifs <;> omega
      have := hneg_cyc (lr jc) (lr jb) (lr ja) (hlr_cyc jc jb ja hrev)
      simp only [Fin.lt_def] at this ⊢; rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · simp only [href, if_false]; exact hlr_cyc a b c (Or.inl ⟨hab, hbc⟩)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rcases Finset.exists_min_image Finset.univ lt Finset.univ_nonempty with ⟨s0, _, hs0_min⟩
  let q' : Fin m → E2 := fun i => qt ⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
  let lbl' : Fin m → Fin (2 * n) := fun i => lt ⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
  have hsh_final : shoelace (by omega) q' = shoelace (by omega) q := by
    rw [← hqt_sh]; dsimp [shoelace, q']
    refine Finset.sum_equiv (Equiv.ofBijective (fun i : Fin m => (⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
      ⟨fun i j e => Fin.ext (by
        have hv : (s0.val + i.val) % m = (s0.val + j.val) % m := congrArg Fin.val e
        by_cases hi : s0.val + i.val < m <;> by_cases hj : s0.val + j.val < m
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
        · rw [Nat.mod_eq_of_lt hi, show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt hj, show s0.val + i.val = (s0.val + i.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [show s0.val + i.val = (s0.val + i.val - m) + m by omega, show s0.val + j.val = (s0.val + j.val - m) + m by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega),
       fun j => ⟨⟨(j.val + m - s0.val) % m, Nat.mod_lt _ (by omega)⟩, Fin.ext (by
        dsimp; by_cases hle : s0.val ≤ j.val
        · rw [show j.val + m - s0.val = (j.val - s0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val - s0.val < m by omega), show s0.val + (j.val - s0.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · rw [Nat.mod_eq_of_lt (show j.val + m - s0.val < m by omega), show s0.val + (j.val + m - s0.val) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])⟩⟩)
      (fun _ => by simp) (fun i _ => by congr 2; exact Fin.ext (add_mod_succ' s0.val i.val (k := m)))
  have hlbl'_strict : StrictMono lbl' := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · have : lbl' i = lt s0 := by dsimp [lbl']; congr 1; apply Fin.ext; dsimp; rw [hi0, add_zero, Nat.mod_eq_of_lt s0.isLt]
      rw [this]; exact lt_of_le_of_ne (hs0_min _ (Finset.mem_univ _)) (fun e => by
        have hv := congrArg Fin.val (hlt_inj e); dsimp at hv
        have hj := j.isLt; by_cases h1 : s0.val + j.val < m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega)
    · -- (s0, s0+i, s0+j) is cyclically ordered!
      set a : Fin m := s0
      set b : Fin m := ⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
      set c : Fin m := ⟨(s0.val + j.val) % m, Nat.mod_lt _ (by omega)⟩
      have habc : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
        simp only [Fin.lt_def] at hij ⊢; dsimp [a, b, c]
        have hi := i.isLt; have hj := j.isLt; have hs := s0.isLt
        by_cases h1 : s0.val + i.val < m <;> by_cases h2 : s0.val + j.val < m
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
        · rw [Nat.mod_eq_of_lt h1, show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · rw [show s0.val + i.val = (s0.val + i.val - m) + m by omega, show s0.val + j.val = (s0.val + j.val - m) + m by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hlt_cyc : (lt a < lt b ∧ lt b < lt c) ∨ (lt b < lt c ∧ lt c < lt a) ∨ (lt c < lt a ∧ lt a < lt b) := by
        rcases habc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcyc_inc a b c h1 h2
        · rcases hcyc_inc b c a h1 h2 with ⟨x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2⟩
          · exact Or.inr (Or.inl ⟨x1, x2⟩)
          · exact Or.inr (Or.inr ⟨x1, x2⟩)
          · exact Or.inl ⟨x1, x2⟩
        · rcases hcyc_inc c a b h1 h2 with ⟨x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2⟩
          · exact Or.inr (Or.inr ⟨x1, x2⟩)
          · exact Or.inl ⟨x1, x2⟩
          · exact Or.inr (Or.inl ⟨x1, x2⟩)
      have ha_b := hs0_min b (Finset.mem_univ _); have ha_c := hs0_min c (Finset.mem_univ _)
      have hne_ab : lt a ≠ lt b := fun e => by
        have hv : (s0.val + i.val) % m = s0.val := congrArg Fin.val (hlt_inj e.symm)
        have hi := i.isLt; have hs := s0.isLt
        by_cases h1 : s0.val + i.val < m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show (s0.val + i.val) % m = s0.val + i.val - m by
            conv_lhs => rw [show s0.val + i.val = (s0.val + i.val - m) + m by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_bc : lt b ≠ lt c := fun e => by
        have hv : (s0.val + i.val) % m = (s0.val + j.val) % m := congrArg Fin.val (hlt_inj e)
        have hi := i.isLt; have hj := j.isLt; simp only [Fin.lt_def] at hij
        by_cases h1 : s0.val + i.val < m <;> by_cases h2 : s0.val + j.val < m
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
        · rw [Nat.mod_eq_of_lt h1, show (s0.val + j.val) % m = s0.val + j.val - m by
            conv_lhs => rw [show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)] at hv; omega
        · omega
        · rw [show (s0.val + i.val) % m = s0.val + i.val - m by
              conv_lhs => rw [show s0.val + i.val = (s0.val + i.val - m) + m by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega),
            show (s0.val + j.val) % m = s0.val + j.val - m by
              conv_lhs => rw [show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_ac : lt a ≠ lt c := fun e => by
        have hv : (s0.val + j.val) % m = s0.val := congrArg Fin.val (hlt_inj e.symm)
        have hj := j.isLt; have hs := s0.isLt
        by_cases h1 : s0.val + j.val < m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show (s0.val + j.val) % m = s0.val + j.val - m by
            conv_lhs => rw [show s0.val + j.val = (s0.val + j.val - m) + m by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)] at hv; omega
      change (lt b).val < (lt c).val
      have h1 := Fin.val_ne_of_ne hne_ab; have h2 := Fin.val_ne_of_ne hne_bc; have h3 := Fin.val_ne_of_ne hne_ac
      simp only [Fin.lt_def, Fin.le_def] at ha_b ha_c hlt_cyc; omega
  have hsame : sameSetNat (List.ofFn (fun i : Fin m => (lbl' i).val))
      ((List.ofFn (fun i : Fin m => (lbl i).val)).map (dActNat n r ref)) = true := by
    have hmem_l : ∀ i : Fin m, (lbl' i).val ∈ (List.ofFn (fun j : Fin m => (lbl j).val)).map (dActNat n r ref) := by
      intro i; simp only [List.mem_map, List.mem_ofFn]
      dsimp [lbl', lt, lr]; by_cases href : ref = true
      · simp only [href, if_true]
        refine ⟨_, ⟨⟨(m - 1 - (s0.val + i.val) % m + m - 1) % m, Nat.mod_lt _ (by omega)⟩, rfl⟩, rfl⟩
      · simp only [href, if_false]; exact ⟨_, ⟨⟨(s0.val + i.val) % m, Nat.mod_lt _ (by omega)⟩, rfl⟩, rfl⟩
    have hmem_r : ∀ j : Fin m, dActNat n r ref (lbl j).val ∈ List.ofFn (fun i : Fin m => (lbl' i).val) := by
      intro j; simp only [List.mem_ofFn]
      dsimp [lbl', lt, lr]; by_cases href : ref = true
      · simp only [href, if_true]
        set t : Fin m := ⟨(m - 1 - j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨(t.val + m - s0.val) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
        have hst : (s0.val + (t.val + m - s0.val) % m) % m = t.val := by
          by_cases hle : s0.val ≤ t.val
          · rw [show t.val + m - s0.val = (t.val - s0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show t.val - s0.val < m by omega), show s0.val + (t.val - s0.val) = t.val by omega, Nat.mod_eq_of_lt t.isLt]
          · rw [Nat.mod_eq_of_lt (show t.val + m - s0.val < m by omega), show s0.val + (t.val + m - s0.val) = t.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        have hinv : (m - 1 - (s0.val + (t.val + m - s0.val) % m) % m + m - 1) % m = j.val := by
          rw [hst]; dsimp [t]; rw [fin_pred_val' hm ⟨m - 1 - j.val, by omega⟩]; dsimp only
          have hj := j.isLt; split_ifs with h0
          · rw [show m - 1 - (m - 1) + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 1 - (m - 1 - j.val - 1) + m - 1 = j.val + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hj
        rw [show (⟨(m - 1 - (s0.val + (t.val + m - s0.val) % m) % m + m - 1) % m, _⟩ : Fin m) = j from Fin.ext hinv]
        rfl
      · simp only [href, if_false]
        refine ⟨⟨(j.val + m - s0.val) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
        have hst : (s0.val + (j.val + m - s0.val) % m) % m = j.val := by
          by_cases hle : s0.val ≤ j.val
          · rw [show j.val + m - s0.val = (j.val - s0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val - s0.val < m by omega), show s0.val + (j.val - s0.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          · rw [Nat.mod_eq_of_lt (show j.val + m - s0.val < m by omega), show s0.val + (j.val + m - s0.val) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [show (⟨(s0.val + (j.val + m - s0.val) % m) % m, _⟩ : Fin m) = j from Fin.ext hst]
        rfl
    simp only [sameSetNat, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact ⟨fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hmem_l i,
           fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩; exact hmem_r j⟩
  refine ⟨q', lbl', hsh_final, ?_, hlbl'_strict, hsame, ?_⟩
  · intro i k; dsimp [q']
    rw [show (⟨(s0.val + (i.val + 1) % m) % m, _⟩ : Fin m) = ⟨((s0.val + i.val) % m + 1) % m, _⟩ from Fin.ext (add_mod_succ' s0.val i.val)]
    exact hqt_nn _ k
  · intro i; dsimp [q', lbl']
    rw [show (⟨(s0.val + (i.val + 1) % m) % m, _⟩ : Fin m) = ⟨((s0.val + i.val) % m + 1) % m, _⟩ from Fin.ext (add_mod_succ' s0.val i.val)]
    exact hqt_match _

-- Scaling identities for P_5 and H_6!
noncomputable def s1_5 : ℝ := Real.sin (2 * Real.pi / 5)
noncomputable def s1_6 : ℝ := Real.sqrt 3 / 2

lemma s1_5_pos : 0 < s1_5 :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma s1_6_pos : 0 < s1_6 := by dsimp [s1_6]; positivity

noncomputable def scale5 (x : E2) : ℝ × ℝ := (x 0, x 1 / s1_5)
noncomputable def scale6 (x : E2) : ℝ × ℝ := (x 0, x 1 / s1_6)

lemma scale5_regV (k : Fin 5) : scale5 (regV 5 k) = regS5 k := by
  have hcos1 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [h5]
  have hcos2 : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
    rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]; ring
  have hsin2 : Real.sin (4 * Real.pi / 5) = ((Real.sqrt 5 - 1) / 2) * s1_5 := by
    rw [show (4 : ℝ) * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul, hcos1]; dsimp [s1_5]; ring
  have hsne : s1_5 ≠ 0 := s1_5_pos.ne'
  fin_cases k <;> (dsimp [scale5, regV, regS5]; ext <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  · simp
  · simp
  · rw [show 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 by ring, hcos1]
  · rw [show 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 by ring]; change s1_5 / s1_5 = 1; field_simp [hsne]
  · rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, hcos2]
  · rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, hsin2]; field_simp [hsne]
  · rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub, hcos2]
  · rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub, hsin2]; field_simp [hsne]
  · rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub, hcos1]
  · rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]; change -s1_5 / s1_5 = -1; field_simp [hsne]

lemma scale6_regV (k : Fin 6) : scale6 (regV 6 k) = regS6 k := by
  have hsne : s1_6 ≠ 0 := s1_6_pos.ne'
  fin_cases k <;> (dsimp [scale6, regV, regS6]; ext <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  · simp
  · simp
  · rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  · rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]; change s1_6 / s1_6 = 1; field_simp [hsne]
  · rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; change s1_6 / s1_6 = 1; field_simp [hsne]
  · rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi]
  · rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.sin_pi]; simp
  · rw [show 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  · rw [show 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]; change -s1_6 / s1_6 = -1; field_simp [hsne]
  · rw [show 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  · rw [show 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]; change -s1_6 / s1_6 = -1; field_simp [hsne]

lemma detS_scale5 (a b c : E2) : detS (scale5 a) (scale5 b) (scale5 c) = triDet a b c / s1_5 := by
  dsimp [detS, scale5]; unfold triDet cross; simp only [PiLp.sub_apply]; field_simp [s1_5_pos.ne']

lemma detS_scale6 (a b c : E2) : detS (scale6 a) (scale6 b) (scale6 c) = triDet a b c / s1_6 := by
  dsimp [detS, scale6]; unfold triDet cross; simp only [PiLp.sub_apply]; field_simp [s1_6_pos.ne']

lemma sameSet_sorted_eq {m k : ℕ} (a : Fin m → Fin k) (c : List ℕ)
    (ha : StrictMono a) (hc_len : c.length = m) (hc_sort : c.Pairwise (· < ·))
    (hsame : sameSetNat (List.ofFn fun i : Fin m => (a i).val) c = true) :
    ∀ i : Fin m, (a i).val = c.get ⟨i.val, by omega⟩ := by
  have hperm : (List.ofFn fun i : Fin m => (a i).val).Perm c := by
    simp only [sameSetNat, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hsame
    have hnd1 : (List.ofFn fun i : Fin m => (a i).val).Nodup :=
      List.nodup_ofFn.mpr fun i j e => ha.injective (Fin.ext e)
    have hnd2 : c.Nodup := hc_sort.imp (fun h => h.ne)
    exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ⟨fun hx => hsame.1 x hx, fun hx => hsame.2 x hx⟩
  have hsort1 : (List.ofFn fun i : Fin m => (a i).val).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun i j hij => ha hij
  have heq : (List.ofFn fun i : Fin m => (a i).val) = c :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hsort1 hc_sort hperm
  intro i
  have hg : (List.ofFn fun i : Fin m => (a i).val).getD i.val 0 = c.getD i.val 0 := by rw [heq]
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by omega)] at hg
  simpa only [List.getElem_ofFn, List.get_eq_getElem] using hg

lemma sameSet_trans {a b c : List ℕ} (h1 : sameSetNat a b = true) (h2 : sameSetNat b c = true) :
    sameSetNat a c = true := by
  simp only [sameSetNat, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at *
  exact ⟨fun x hx => h2.1 x (h1.1 x hx), fun x hx => h1.2 x (h2.2 x hx)⟩

lemma sameSet_map_dAct_shift {n m : ℕ} (r : ℕ) (ref : Bool) (lbl : Fin m → Fin (2 * n)) (sh : Fin m) :
    sameSetNat ((List.ofFn fun i : Fin m => (lbl ⟨(sh.val + i.val) % m, Nat.mod_lt _ (Fin.pos sh)⟩).val).map (dActNat n r ref))
      ((List.ofFn fun i : Fin m => (lbl i).val).map (dActNat n r ref)) = true := by
  simp only [sameSetNat, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_map, List.mem_ofFn]
  constructor
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨(sh.val + i.val) % m, _⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hm : 0 < m := Fin.pos sh
    refine ⟨_, ⟨⟨(j.val + m - sh.val) % m, Nat.mod_lt _ hm⟩, rfl⟩, ?_⟩
    apply congrArg (dActNat n r ref)
    apply congrArg (fun x : Fin m => (lbl x).val)
    apply Fin.ext; change (sh.val + (j.val + m - sh.val) % m) % m = j.val
    by_cases hle : sh.val ≤ j.val
    · rw [show j.val + m - sh.val = (j.val - sh.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j.val - sh.val < m by omega), show sh.val + (j.val - sh.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.mod_eq_of_lt (show j.val + m - sh.val < m by omega),
        show sh.val + (j.val + m - sh.val) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma m5V {m : ℕ} (hm : 3 ≤ m) (q : Fin m → E2) (lbl : Fin m → Fin 10)
    (hmatch : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin 5 := ⟨(lbl i).val / 2, by omega⟩
      if (lbl i).val % 2 = 1 then
        triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
        triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q j1) = 0
      else q i + q j1 = (2 : ℝ) • regV 5 k)
    (i : Fin m) (v : Fin 5) (hl : (lbl i).val = 2 * v.val) :
    ((scale5 (q i)).1 + (scale5 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)).1 = 2 * (regS5 v).1) ∧
    ((scale5 (q i)).2 + (scale5 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)).2 = 2 * (regS5 v).2) := by
  have h := hmatch i; dsimp only at h
  rw [if_neg (by omega : ¬((lbl i).val % 2 = 1)), show (⟨(lbl i).val / 2, by omega⟩ : Fin 5) = v from Fin.ext (by change (lbl i).val / 2 = v.val; omega)] at h
  rw [← scale5_regV v]
  have h0 := congrArg (fun x : E2 => x 0) h
  have h1 := congrArg (fun x : E2 => x 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  exact ⟨h0, by dsimp [scale5]; field_simp [s1_5_pos.ne']; linarith⟩

private lemma m5E {m : ℕ} (hm : 3 ≤ m) (q : Fin m → E2) (lbl : Fin m → Fin 10)
    (hmatch : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin 5 := ⟨(lbl i).val / 2, by omega⟩
      if (lbl i).val % 2 = 1 then
        triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
        triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q j1) = 0
      else q i + q j1 = (2 : ℝ) • regV 5 k)
    (i : Fin m) (v : Fin 5) (hl : (lbl i).val = 2 * v.val + 1) :
    detS (regS5 v) (regS5 ⟨(v.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (scale5 (q i)) = 0 ∧
    detS (regS5 v) (regS5 ⟨(v.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (scale5 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) = 0 := by
  have h := hmatch i; dsimp only at h
  rw [if_pos (by omega : (lbl i).val % 2 = 1)] at h
  have hkv : (⟨(lbl i).val / 2, by omega⟩ : Fin 5) = v := Fin.ext (by change (lbl i).val / 2 = v.val; omega)
  have haux : ∀ k : Fin 5, k = v →
      (triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
       triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = 0) →
      detS (regS5 v) (regS5 ⟨(v.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (scale5 (q i)) = 0 ∧
      detS (regS5 v) (regS5 ⟨(v.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (scale5 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) = 0 := by
    rintro k rfl hk
    rw [← scale5_regV k, ← scale5_regV ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, detS_scale5, detS_scale5, hk.1, hk.2, zero_div]
    exact ⟨rfl, rfl⟩
  exact haux ⟨(lbl i).val / 2, by omega⟩ hkv h

private lemma m6V {m : ℕ} (hm : 3 ≤ m) (q : Fin m → E2) (lbl : Fin m → Fin 12)
    (hmatch : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin 6 := ⟨(lbl i).val / 2, by omega⟩
      if (lbl i).val % 2 = 1 then
        triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
        triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q j1) = 0
      else q i + q j1 = (2 : ℝ) • regV 6 k)
    (i : Fin m) (v : Fin 6) (hl : (lbl i).val = 2 * v.val) :
    ((scale6 (q i)).1 + (scale6 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)).1 = 2 * (regS6 v).1) ∧
    ((scale6 (q i)).2 + (scale6 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)).2 = 2 * (regS6 v).2) := by
  have h := hmatch i; dsimp only at h
  rw [if_neg (by omega : ¬((lbl i).val % 2 = 1)), show (⟨(lbl i).val / 2, by omega⟩ : Fin 6) = v from Fin.ext (by change (lbl i).val / 2 = v.val; omega)] at h
  rw [← scale6_regV v]
  have h0 := congrArg (fun x : E2 => x 0) h
  have h1 := congrArg (fun x : E2 => x 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  exact ⟨h0, by dsimp [scale6]; field_simp [s1_6_pos.ne']; linarith⟩

private lemma m6E {m : ℕ} (hm : 3 ≤ m) (q : Fin m → E2) (lbl : Fin m → Fin 12)
    (hmatch : ∀ i : Fin m,
      let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let k : Fin 6 := ⟨(lbl i).val / 2, by omega⟩
      if (lbl i).val % 2 = 1 then
        triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
        triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q j1) = 0
      else q i + q j1 = (2 : ℝ) • regV 6 k)
    (i : Fin m) (v : Fin 6) (hl : (lbl i).val = 2 * v.val + 1) :
    detS (regS6 v) (regS6 ⟨(v.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (scale6 (q i)) = 0 ∧
    detS (regS6 v) (regS6 ⟨(v.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (scale6 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) = 0 := by
  have h := hmatch i; dsimp only at h
  rw [if_pos (by omega : (lbl i).val % 2 = 1)] at h
  have hkv : (⟨(lbl i).val / 2, by omega⟩ : Fin 6) = v := Fin.ext (by change (lbl i).val / 2 = v.val; omega)
  have haux : ∀ k : Fin 6, k = v →
      (triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q i) = 0 ∧
       triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = 0) →
      detS (regS6 v) (regS6 ⟨(v.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (scale6 (q i)) = 0 ∧
      detS (regS6 v) (regS6 ⟨(v.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (scale6 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) = 0 := by
    rintro k rfl hk
    rw [← scale6_regV k, ← scale6_regV ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩, detS_scale6, detS_scale6, hk.1, hk.2, zero_div]
    exact ⟨rfl, rfl⟩
  exact haux ⟨(lbl i).val / 2, by omega⟩ hkv h

lemma lower_n5_m3 (q : Fin 3 → E2) (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV 5)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin 3 → E2), IsCCWAll r → convexHull ℝ (Set.range (regV 5)) ⊆ convexHull ℝ (Set.range r) → shoelace (by omega) q ≤ shoelace (by omega) r) :
    3 * Real.sqrt 5 * s1_5 ≤ shoelace (by omega) q := by
  rcases min_side_label_order (n := 5) (m := 3) (by omega) (by omega) hq hsub hmin with ⟨q0, lbl0, hccw0, hsh0, hnn0, hst0, hna0, hmatch0⟩
  rw [← hsh0]
  -- Normalize q0 so either lbl0 is even (rotate to 0) or all odd (rotate to 1)!
  have hnorm : ∃ (q1 : Fin 3 → E2) (lbl1 : Fin 3 → Fin (2 * 5)),
      shoelace (by omega) q1 = shoelace (by omega) q0 ∧
      (∀ i k, 0 ≤ triDet (q1 i) (q1 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regV 5 k)) ∧
      StrictMono lbl1 ∧ isNoAdjNat 5 (List.ofFn fun i : Fin 3 => (lbl1 i).val) = true ∧
      ((List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 0 ∨
       ((List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val), x % 2 = 1)) ∧
      (∀ i : Fin 3, let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩; let k : Fin 5 := ⟨(lbl1 i).val / 2, by omega⟩; if (lbl1 i).val % 2 = 1 then triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q1 i) = 0 ∧ triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q1 j1) = 0 else q1 i + q1 j1 = (2 : ℝ) • regV 5 k) := by
    -- Pick r0 := (n - (lbl0 i0).val / 2) % n where i0 is an even-label index if one exists, else 0!
    let r0 : ℕ := if h : ∃ i : Fin 3, (lbl0 i).val % 2 = 0 then (5 - (lbl0 h.choose).val / 2) % 5 else (5 - (lbl0 0).val / 2) % 5
    have hr0 : r0 < 5 := by dsimp [r0]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    rcases rot_and_shift_labels (n := 5) (m := 3) (by omega) (by omega) q0 lbl0 hnn0 hst0 hmatch0 r0 hr0 false with ⟨q1, lbl1, hsh1, hnn1, hst1, hsame1, hm1⟩
    have hna1 : isNoAdjNat 5 (List.ofFn fun i : Fin 3 => (lbl1 i).val) = true := by
      simp only [isNoAdjNat, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, decide_eq_false_iff_not, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      by_cases ho : (lbl1 i).val % 2 = 0; exact Or.inl ho; right
      have hmem1 : (lbl1 i).val ∈ (List.ofFn fun j : Fin 3 => (lbl0 j).val).map (dActNat 5 r0 false) :=
        (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) |> List.contains_iff_mem.mp)
      rcases List.mem_map.mp hmem1 with ⟨_, hjl, heq1⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
      have hoj : (lbl0 j).val % 2 = 1 := by dsimp [dActNat] at heq1; omega
      constructor
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 3 => (lbl0 t).val).map (dActNat 5 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).1; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 3 => (lbl0 t).val).map (dActNat 5 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).2; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
    have hhead1 : (List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 0 ∨
        ((List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val), x % 2 = 1) := by
      by_cases he : ∃ i : Fin 3, (lbl0 i).val % 2 = 0
      · left; have hr0e : r0 = (5 - (lbl0 he.choose).val / 2) % 5 := dif_pos he
        have h0_mem : 0 ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val) := by
          have hact : dActNat 5 r0 false (lbl0 he.choose).val = 0 := by
            rw [hr0e]; dsimp [dActNat]; have := he.choose_spec; have := (lbl0 he.choose).isLt; omega
          have hm := (Bool.and_eq_true _ _ |>.mp hsame1).2
          exact List.contains_iff_mem.mp (List.all_eq_true.mp hm 0 (List.mem_map.mpr ⟨(lbl0 he.choose).val, List.mem_ofFn.mpr ⟨_, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h0_mem with ⟨i0, hi0⟩
        have hle : (lbl1 0).val ≤ 0 := hi0 ▸ hst1.monotone (Fin.zero_le i0)
        simp [List.ofFn_succ, Nat.eq_zero_of_le_zero hle]
      · right; push Not at he
        have hr0e : r0 = (5 - (lbl0 0).val / 2) % 5 := dif_neg (by push Not; exact he)
        have hall_odd : ∀ x ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val), x % 2 = 1 := by
          rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          have hm := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          rcases List.mem_map.mp hm with ⟨_, hjl, heq⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
          have := he j; dsimp [dActNat] at heq; omega
        have h1_mem : 1 ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val) := by
          have hact : dActNat 5 r0 false (lbl0 0).val = 1 := by
            rw [hr0e]; dsimp [dActNat]; have := he 0; have := (lbl0 0).isLt; omega
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).2 1 (List.mem_map.mpr ⟨(lbl0 0).val, List.mem_ofFn.mpr ⟨0, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h1_mem with ⟨i1, hi1⟩
        have hle : (lbl1 0).val ≤ 1 := hi1 ▸ hst1.monotone (Fin.zero_le i1)
        have hod := hall_odd (lbl1 0).val (List.mem_ofFn.mpr ⟨0, rfl⟩)
        exact ⟨by simp [List.ofFn_succ]; omega, hall_odd⟩
    exact ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rcases hnorm with ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rw [← hsh1]
  rcases canon_of_list_5_3 (List.ofFn fun i : Fin 3 => (lbl1 i).val) (by simp) (List.pairwise_ofFn.mpr fun i j h => hst1 h) (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (lbl1 i).isLt) hna1 hhead1 with ⟨r, hr, ref, c, hc, hsame_c⟩
  rcases rot_and_shift_labels (n := 5) (m := 3) (by omega) (by omega) q1 lbl1 hnn1 hst1 hm1 r hr ref with ⟨q2, lbl2, hsh2, hnn2, hst2, hsame2, hm2⟩
  rw [← hsh2]
  have hsh_eq : shoelace (by omega) q2 = shS3 (fun i => scale5 (q2 i)) * s1_5 := by
    have hl : shoelace (by omega) q2 = cross (q2 0) (q2 1) + cross (q2 1) (q2 2) + cross (q2 2) (q2 0) := by dsimp [shoelace]; rw [Fin.sum_univ_three]; rfl
    rw [hl]; dsimp [shS3, scale5]; unfold cross; field_simp [s1_5_pos.ne']; ring
  rw [hsh_eq]; refine mul_le_mul_of_nonneg_right ?_ s1_5_pos.le
  have hnnS : ∀ i : Fin 3, ∀ k : Fin 5, 0 ≤ detS (scale5 (q2 i)) (scale5 (q2 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) (regS5 k) := fun i k => by
    rw [← scale5_regV k, detS_scale5]; exact div_nonneg (hnn2 i k) s1_5_pos.le
  have hshS_pos : 0 < shS3 (fun i => scale5 (q2 i)) := by
    have hq2_pos : 0 < shoelace (by omega) q2 := by
      rw [hsh2, hsh1, hsh0, shoelace, ← shoelace_eq_fan (by omega) q]
      exact Finset.sum_pos (fun i _ => hq _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hsh_eq] at hq2_pos; exact pos_of_mul_pos_left hq2_pos s1_5_pos.le
  have hsame_final := sameSet_trans hsame2 hsame_c
  simp only [canons_5_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_V0_V1_V2 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_V0_V1_E2 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_V0_V1_V3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5V (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m5V (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_V0_E1_E2 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_V0_E1_V3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5V (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m5V (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_V0_E1_E3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_E0_E1_E2 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m3_E0_E1_E3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2

lemma lower_n5_m4 (q : Fin 4 → E2) (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV 5)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin 4 → E2), IsCCWAll r → convexHull ℝ (Set.range (regV 5)) ⊆ convexHull ℝ (Set.range r) → shoelace (by omega) q ≤ shoelace (by omega) r) :
    3 * Real.sqrt 5 * s1_5 ≤ shoelace (by omega) q := by
  rcases min_side_label_order (n := 5) (m := 4) (by omega) (by omega) hq hsub hmin with ⟨q0, lbl0, hccw0, hsh0, hnn0, hst0, hna0, hmatch0⟩
  rw [← hsh0]
  -- Normalize q0 so either lbl0 is even (rotate to 0) or all odd (rotate to 1)!
  have hnorm : ∃ (q1 : Fin 4 → E2) (lbl1 : Fin 4 → Fin (2 * 5)),
      shoelace (by omega) q1 = shoelace (by omega) q0 ∧
      (∀ i k, 0 ≤ triDet (q1 i) (q1 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regV 5 k)) ∧
      StrictMono lbl1 ∧ isNoAdjNat 5 (List.ofFn fun i : Fin 4 => (lbl1 i).val) = true ∧
      ((List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 0 ∨
       ((List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val), x % 2 = 1)) ∧
      (∀ i : Fin 4, let j1 : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩; let k : Fin 5 := ⟨(lbl1 i).val / 2, by omega⟩; if (lbl1 i).val % 2 = 1 then triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q1 i) = 0 ∧ triDet (regV 5 k) (regV 5 ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (q1 j1) = 0 else q1 i + q1 j1 = (2 : ℝ) • regV 5 k) := by
    -- Pick r0 := (n - (lbl0 i0).val / 2) % n where i0 is an even-label index if one exists, else 0!
    let r0 : ℕ := if h : ∃ i : Fin 4, (lbl0 i).val % 2 = 0 then (5 - (lbl0 h.choose).val / 2) % 5 else (5 - (lbl0 0).val / 2) % 5
    have hr0 : r0 < 5 := by dsimp [r0]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    rcases rot_and_shift_labels (n := 5) (m := 4) (by omega) (by omega) q0 lbl0 hnn0 hst0 hmatch0 r0 hr0 false with ⟨q1, lbl1, hsh1, hnn1, hst1, hsame1, hm1⟩
    have hna1 : isNoAdjNat 5 (List.ofFn fun i : Fin 4 => (lbl1 i).val) = true := by
      simp only [isNoAdjNat, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, decide_eq_false_iff_not, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      by_cases ho : (lbl1 i).val % 2 = 0; exact Or.inl ho; right
      have hmem1 : (lbl1 i).val ∈ (List.ofFn fun j : Fin 4 => (lbl0 j).val).map (dActNat 5 r0 false) :=
        (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) |> List.contains_iff_mem.mp)
      rcases List.mem_map.mp hmem1 with ⟨_, hjl, heq1⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
      have hoj : (lbl0 j).val % 2 = 1 := by dsimp [dActNat] at heq1; omega
      constructor
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 4 => (lbl0 t).val).map (dActNat 5 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).1; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 4 => (lbl0 t).val).map (dActNat 5 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).2; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
    have hhead1 : (List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 0 ∨
        ((List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val), x % 2 = 1) := by
      by_cases he : ∃ i : Fin 4, (lbl0 i).val % 2 = 0
      · left; have hr0e : r0 = (5 - (lbl0 he.choose).val / 2) % 5 := dif_pos he
        have h0_mem : 0 ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val) := by
          have hact : dActNat 5 r0 false (lbl0 he.choose).val = 0 := by
            rw [hr0e]; dsimp [dActNat]; have := he.choose_spec; have := (lbl0 he.choose).isLt; omega
          have hm := (Bool.and_eq_true _ _ |>.mp hsame1).2
          exact List.contains_iff_mem.mp (List.all_eq_true.mp hm 0 (List.mem_map.mpr ⟨(lbl0 he.choose).val, List.mem_ofFn.mpr ⟨_, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h0_mem with ⟨i0, hi0⟩
        have hle : (lbl1 0).val ≤ 0 := hi0 ▸ hst1.monotone (Fin.zero_le i0)
        simp [List.ofFn_succ, Nat.eq_zero_of_le_zero hle]
      · right; push Not at he
        have hr0e : r0 = (5 - (lbl0 0).val / 2) % 5 := dif_neg (by push Not; exact he)
        have hall_odd : ∀ x ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val), x % 2 = 1 := by
          rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          have hm := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          rcases List.mem_map.mp hm with ⟨_, hjl, heq⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
          have := he j; dsimp [dActNat] at heq; omega
        have h1_mem : 1 ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val) := by
          have hact : dActNat 5 r0 false (lbl0 0).val = 1 := by
            rw [hr0e]; dsimp [dActNat]; have := he 0; have := (lbl0 0).isLt; omega
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).2 1 (List.mem_map.mpr ⟨(lbl0 0).val, List.mem_ofFn.mpr ⟨0, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h1_mem with ⟨i1, hi1⟩
        have hle : (lbl1 0).val ≤ 1 := hi1 ▸ hst1.monotone (Fin.zero_le i1)
        have hod := hall_odd (lbl1 0).val (List.mem_ofFn.mpr ⟨0, rfl⟩)
        exact ⟨by simp [List.ofFn_succ]; omega, hall_odd⟩
    exact ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rcases hnorm with ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rw [← hsh1]
  rcases canon_of_list_5_4 (List.ofFn fun i : Fin 4 => (lbl1 i).val) (by simp) (List.pairwise_ofFn.mpr fun i j h => hst1 h) (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (lbl1 i).isLt) hna1 hhead1 with ⟨r, hr, ref, c, hc, hsame_c⟩
  rcases rot_and_shift_labels (n := 5) (m := 4) (by omega) (by omega) q1 lbl1 hnn1 hst1 hm1 r hr ref with ⟨q2, lbl2, hsh2, hnn2, hst2, hsame2, hm2⟩
  rw [← hsh2]
  have hsh_eq : shoelace (by omega) q2 = shS4 (fun i => scale5 (q2 i)) * s1_5 := by
    have hl : shoelace (by omega) q2 = cross (q2 0) (q2 1) + cross (q2 1) (q2 2) + cross (q2 2) (q2 3) + cross (q2 3) (q2 0) := by dsimp [shoelace]; rw [Fin.sum_univ_four]; rfl
    rw [hl]; dsimp [shS4, scale5]; unfold cross; field_simp [s1_5_pos.ne']; ring
  rw [hsh_eq]; refine mul_le_mul_of_nonneg_right ?_ s1_5_pos.le
  have hnnS : ∀ i : Fin 4, ∀ k : Fin 5, 0 ≤ detS (scale5 (q2 i)) (scale5 (q2 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)) (regS5 k) := fun i k => by
    rw [← scale5_regV k, detS_scale5]; exact div_nonneg (hnn2 i k) s1_5_pos.le
  have hshS_pos : 0 < shS4 (fun i => scale5 (q2 i)) := by
    have hq2_pos : 0 < shoelace (by omega) q2 := by
      rw [hsh2, hsh1, hsh0, shoelace, ← shoelace_eq_fan (by omega) q]
      exact Finset.sum_pos (fun i _ => hq _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hsh_eq] at hq2_pos; exact pos_of_mul_pos_left hq2_pos s1_5_pos.le
  have hsame_final := sameSet_trans hsame2 hsame_c
  simp only [canons_5_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m4_V0_V1_V2_V3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m5V (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m5V (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m4_V0_V1_V2_E3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m4_V0_V1_E2_E3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m4_V0_E1_E2_E3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n5_m4_E0_E1_E2_E3 (fun i => scale5 (q2 i)) hnnS hshS_pos (m5E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m5E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m5E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m5E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m5E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2

lemma lower_n6_m3 (q : Fin 3 → E2) (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV 6)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin 3 → E2), IsCCWAll r → convexHull ℝ (Set.range (regV 6)) ⊆ convexHull ℝ (Set.range r) → shoelace (by omega) q ≤ shoelace (by omega) r) :
    7 * s1_6 ≤ shoelace (by omega) q := by
  rcases min_side_label_order (n := 6) (m := 3) (by omega) (by omega) hq hsub hmin with ⟨q0, lbl0, hccw0, hsh0, hnn0, hst0, hna0, hmatch0⟩
  rw [← hsh0]
  -- Normalize q0 so either lbl0 is even (rotate to 0) or all odd (rotate to 1)!
  have hnorm : ∃ (q1 : Fin 3 → E2) (lbl1 : Fin 3 → Fin (2 * 6)),
      shoelace (by omega) q1 = shoelace (by omega) q0 ∧
      (∀ i k, 0 ≤ triDet (q1 i) (q1 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (regV 6 k)) ∧
      StrictMono lbl1 ∧ isNoAdjNat 6 (List.ofFn fun i : Fin 3 => (lbl1 i).val) = true ∧
      ((List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 0 ∨
       ((List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val), x % 2 = 1)) ∧
      (∀ i : Fin 3, let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩; let k : Fin 6 := ⟨(lbl1 i).val / 2, by omega⟩; if (lbl1 i).val % 2 = 1 then triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q1 i) = 0 ∧ triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q1 j1) = 0 else q1 i + q1 j1 = (2 : ℝ) • regV 6 k) := by
    -- Pick r0 := (n - (lbl0 i0).val / 2) % n where i0 is an even-label index if one exists, else 0!
    let r0 : ℕ := if h : ∃ i : Fin 3, (lbl0 i).val % 2 = 0 then (6 - (lbl0 h.choose).val / 2) % 6 else (6 - (lbl0 0).val / 2) % 6
    have hr0 : r0 < 6 := by dsimp [r0]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    rcases rot_and_shift_labels (n := 6) (m := 3) (by omega) (by omega) q0 lbl0 hnn0 hst0 hmatch0 r0 hr0 false with ⟨q1, lbl1, hsh1, hnn1, hst1, hsame1, hm1⟩
    have hna1 : isNoAdjNat 6 (List.ofFn fun i : Fin 3 => (lbl1 i).val) = true := by
      simp only [isNoAdjNat, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, decide_eq_false_iff_not, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      by_cases ho : (lbl1 i).val % 2 = 0; exact Or.inl ho; right
      have hmem1 : (lbl1 i).val ∈ (List.ofFn fun j : Fin 3 => (lbl0 j).val).map (dActNat 6 r0 false) :=
        (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) |> List.contains_iff_mem.mp)
      rcases List.mem_map.mp hmem1 with ⟨_, hjl, heq1⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
      have hoj : (lbl0 j).val % 2 = 1 := by dsimp [dActNat] at heq1; omega
      constructor
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 3 => (lbl0 t).val).map (dActNat 6 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).1; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 3 => (lbl0 t).val).map (dActNat 6 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).2; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
    have hhead1 : (List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 0 ∨
        ((List.ofFn fun i : Fin 3 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val), x % 2 = 1) := by
      by_cases he : ∃ i : Fin 3, (lbl0 i).val % 2 = 0
      · left; have hr0e : r0 = (6 - (lbl0 he.choose).val / 2) % 6 := dif_pos he
        have h0_mem : 0 ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val) := by
          have hact : dActNat 6 r0 false (lbl0 he.choose).val = 0 := by
            rw [hr0e]; dsimp [dActNat]; have := he.choose_spec; have := (lbl0 he.choose).isLt; omega
          have hm := (Bool.and_eq_true _ _ |>.mp hsame1).2
          exact List.contains_iff_mem.mp (List.all_eq_true.mp hm 0 (List.mem_map.mpr ⟨(lbl0 he.choose).val, List.mem_ofFn.mpr ⟨_, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h0_mem with ⟨i0, hi0⟩
        have hle : (lbl1 0).val ≤ 0 := hi0 ▸ hst1.monotone (Fin.zero_le i0)
        simp [List.ofFn_succ, Nat.eq_zero_of_le_zero hle]
      · right; push Not at he
        have hr0e : r0 = (6 - (lbl0 0).val / 2) % 6 := dif_neg (by push Not; exact he)
        have hall_odd : ∀ x ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val), x % 2 = 1 := by
          rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          have hm := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          rcases List.mem_map.mp hm with ⟨_, hjl, heq⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
          have := he j; dsimp [dActNat] at heq; omega
        have h1_mem : 1 ∈ List.ofFn (fun i : Fin 3 => (lbl1 i).val) := by
          have hact : dActNat 6 r0 false (lbl0 0).val = 1 := by
            rw [hr0e]; dsimp [dActNat]; have := he 0; have := (lbl0 0).isLt; omega
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).2 1 (List.mem_map.mpr ⟨(lbl0 0).val, List.mem_ofFn.mpr ⟨0, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h1_mem with ⟨i1, hi1⟩
        have hle : (lbl1 0).val ≤ 1 := hi1 ▸ hst1.monotone (Fin.zero_le i1)
        have hod := hall_odd (lbl1 0).val (List.mem_ofFn.mpr ⟨0, rfl⟩)
        exact ⟨by simp [List.ofFn_succ]; omega, hall_odd⟩
    exact ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rcases hnorm with ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rw [← hsh1]
  rcases canon_of_list_6_3 (List.ofFn fun i : Fin 3 => (lbl1 i).val) (by simp) (List.pairwise_ofFn.mpr fun i j h => hst1 h) (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (lbl1 i).isLt) hna1 hhead1 with ⟨r, hr, ref, c, hc, hsame_c⟩
  rcases rot_and_shift_labels (n := 6) (m := 3) (by omega) (by omega) q1 lbl1 hnn1 hst1 hm1 r hr ref with ⟨q2, lbl2, hsh2, hnn2, hst2, hsame2, hm2⟩
  rw [← hsh2]
  have hsh_eq : shoelace (by omega) q2 = shS3 (fun i => scale6 (q2 i)) * s1_6 := by
    have hl : shoelace (by omega) q2 = cross (q2 0) (q2 1) + cross (q2 1) (q2 2) + cross (q2 2) (q2 0) := by dsimp [shoelace]; rw [Fin.sum_univ_three]; rfl
    rw [hl]; dsimp [shS3, scale6]; unfold cross; field_simp [s1_6_pos.ne']; ring
  rw [hsh_eq]; refine mul_le_mul_of_nonneg_right ?_ s1_6_pos.le
  have hnnS : ∀ i : Fin 3, ∀ k : Fin 6, 0 ≤ detS (scale6 (q2 i)) (scale6 (q2 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) (regS6 k) := fun i k => by
    rw [← scale6_regV k, detS_scale6]; exact div_nonneg (hnn2 i k) s1_6_pos.le
  have hshS_pos : 0 < shS3 (fun i => scale6 (q2 i)) := by
    have hq2_pos : 0 < shoelace (by omega) q2 := by
      rw [hsh2, hsh1, hsh0, shoelace, ← shoelace_eq_fan (by omega) q]
      exact Finset.sum_pos (fun i _ => hq _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hsh_eq] at hq2_pos; exact pos_of_mul_pos_left hq2_pos s1_6_pos.le
  have hsame_final := sameSet_trans hsame2 hsame_c
  simp only [canons_6_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_V1_V2 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_V1_E2 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_V1_V3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_V1_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_E1_E2 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_E1_V3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_E1_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_E1_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 4 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 4 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_E1_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 4 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 4 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_V2_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 2 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 2 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 4 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 4 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_V0_E2_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 2 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 2 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_E0_E1_E2 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_E0_E1_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m3_E0_E2_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 2 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 2 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 4 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 4 (hl 2)).2

lemma lower_n6_m4 (q : Fin 4 → E2) (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV 6)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin 4 → E2), IsCCWAll r → convexHull ℝ (Set.range (regV 6)) ⊆ convexHull ℝ (Set.range r) → shoelace (by omega) q ≤ shoelace (by omega) r) :
    7 * s1_6 ≤ shoelace (by omega) q := by
  rcases min_side_label_order (n := 6) (m := 4) (by omega) (by omega) hq hsub hmin with ⟨q0, lbl0, hccw0, hsh0, hnn0, hst0, hna0, hmatch0⟩
  rw [← hsh0]
  -- Normalize q0 so either lbl0 is even (rotate to 0) or all odd (rotate to 1)!
  have hnorm : ∃ (q1 : Fin 4 → E2) (lbl1 : Fin 4 → Fin (2 * 6)),
      shoelace (by omega) q1 = shoelace (by omega) q0 ∧
      (∀ i k, 0 ≤ triDet (q1 i) (q1 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) (regV 6 k)) ∧
      StrictMono lbl1 ∧ isNoAdjNat 6 (List.ofFn fun i : Fin 4 => (lbl1 i).val) = true ∧
      ((List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 0 ∨
       ((List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val), x % 2 = 1)) ∧
      (∀ i : Fin 4, let j1 : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩; let k : Fin 6 := ⟨(lbl1 i).val / 2, by omega⟩; if (lbl1 i).val % 2 = 1 then triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q1 i) = 0 ∧ triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q1 j1) = 0 else q1 i + q1 j1 = (2 : ℝ) • regV 6 k) := by
    -- Pick r0 := (n - (lbl0 i0).val / 2) % n where i0 is an even-label index if one exists, else 0!
    let r0 : ℕ := if h : ∃ i : Fin 4, (lbl0 i).val % 2 = 0 then (6 - (lbl0 h.choose).val / 2) % 6 else (6 - (lbl0 0).val / 2) % 6
    have hr0 : r0 < 6 := by dsimp [r0]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    rcases rot_and_shift_labels (n := 6) (m := 4) (by omega) (by omega) q0 lbl0 hnn0 hst0 hmatch0 r0 hr0 false with ⟨q1, lbl1, hsh1, hnn1, hst1, hsame1, hm1⟩
    have hna1 : isNoAdjNat 6 (List.ofFn fun i : Fin 4 => (lbl1 i).val) = true := by
      simp only [isNoAdjNat, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, decide_eq_false_iff_not, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      by_cases ho : (lbl1 i).val % 2 = 0; exact Or.inl ho; right
      have hmem1 : (lbl1 i).val ∈ (List.ofFn fun j : Fin 4 => (lbl0 j).val).map (dActNat 6 r0 false) :=
        (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) |> List.contains_iff_mem.mp)
      rcases List.mem_map.mp hmem1 with ⟨_, hjl, heq1⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
      have hoj : (lbl0 j).val % 2 = 1 := by dsimp [dActNat] at heq1; omega
      constructor
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 4 => (lbl0 t).val).map (dActNat 6 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).1; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 4 => (lbl0 t).val).map (dActNat 6 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).2; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
    have hhead1 : (List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 0 ∨
        ((List.ofFn fun i : Fin 4 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val), x % 2 = 1) := by
      by_cases he : ∃ i : Fin 4, (lbl0 i).val % 2 = 0
      · left; have hr0e : r0 = (6 - (lbl0 he.choose).val / 2) % 6 := dif_pos he
        have h0_mem : 0 ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val) := by
          have hact : dActNat 6 r0 false (lbl0 he.choose).val = 0 := by
            rw [hr0e]; dsimp [dActNat]; have := he.choose_spec; have := (lbl0 he.choose).isLt; omega
          have hm := (Bool.and_eq_true _ _ |>.mp hsame1).2
          exact List.contains_iff_mem.mp (List.all_eq_true.mp hm 0 (List.mem_map.mpr ⟨(lbl0 he.choose).val, List.mem_ofFn.mpr ⟨_, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h0_mem with ⟨i0, hi0⟩
        have hle : (lbl1 0).val ≤ 0 := hi0 ▸ hst1.monotone (Fin.zero_le i0)
        simp [List.ofFn_succ, Nat.eq_zero_of_le_zero hle]
      · right; push Not at he
        have hr0e : r0 = (6 - (lbl0 0).val / 2) % 6 := dif_neg (by push Not; exact he)
        have hall_odd : ∀ x ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val), x % 2 = 1 := by
          rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          have hm := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          rcases List.mem_map.mp hm with ⟨_, hjl, heq⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
          have := he j; dsimp [dActNat] at heq; omega
        have h1_mem : 1 ∈ List.ofFn (fun i : Fin 4 => (lbl1 i).val) := by
          have hact : dActNat 6 r0 false (lbl0 0).val = 1 := by
            rw [hr0e]; dsimp [dActNat]; have := he 0; have := (lbl0 0).isLt; omega
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).2 1 (List.mem_map.mpr ⟨(lbl0 0).val, List.mem_ofFn.mpr ⟨0, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h1_mem with ⟨i1, hi1⟩
        have hle : (lbl1 0).val ≤ 1 := hi1 ▸ hst1.monotone (Fin.zero_le i1)
        have hod := hall_odd (lbl1 0).val (List.mem_ofFn.mpr ⟨0, rfl⟩)
        exact ⟨by simp [List.ofFn_succ]; omega, hall_odd⟩
    exact ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rcases hnorm with ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rw [← hsh1]
  rcases canon_of_list_6_4 (List.ofFn fun i : Fin 4 => (lbl1 i).val) (by simp) (List.pairwise_ofFn.mpr fun i j h => hst1 h) (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (lbl1 i).isLt) hna1 hhead1 with ⟨r, hr, ref, c, hc, hsame_c⟩
  rcases rot_and_shift_labels (n := 6) (m := 4) (by omega) (by omega) q1 lbl1 hnn1 hst1 hm1 r hr ref with ⟨q2, lbl2, hsh2, hnn2, hst2, hsame2, hm2⟩
  rw [← hsh2]
  have hsh_eq : shoelace (by omega) q2 = shS4 (fun i => scale6 (q2 i)) * s1_6 := by
    have hl : shoelace (by omega) q2 = cross (q2 0) (q2 1) + cross (q2 1) (q2 2) + cross (q2 2) (q2 3) + cross (q2 3) (q2 0) := by dsimp [shoelace]; rw [Fin.sum_univ_four]; rfl
    rw [hl]; dsimp [shS4, scale6]; unfold cross; field_simp [s1_6_pos.ne']; ring
  rw [hsh_eq]; refine mul_le_mul_of_nonneg_right ?_ s1_6_pos.le
  have hnnS : ∀ i : Fin 4, ∀ k : Fin 6, 0 ≤ detS (scale6 (q2 i)) (scale6 (q2 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)) (regS6 k) := fun i k => by
    rw [← scale6_regV k, detS_scale6]; exact div_nonneg (hnn2 i k) s1_6_pos.le
  have hshS_pos : 0 < shS4 (fun i => scale6 (q2 i)) := by
    have hq2_pos : 0 < shoelace (by omega) q2 := by
      rw [hsh2, hsh1, hsh0, shoelace, ← shoelace_eq_fan (by omega) q]
      exact Finset.sum_pos (fun i _ => hq _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hsh_eq] at hq2_pos; exact pos_of_mul_pos_left hq2_pos s1_6_pos.le
  have hsame_final := sameSet_trans hsame2 hsame_c
  simp only [canons_6_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_V2_V3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_V2_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_V2_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_E2_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_E2_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_E2_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_V1_V3_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_E1_E2_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_E1_E2_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_E1_E2_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_V0_E1_V3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 3 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_E0_E1_E2_E3 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_E0_E1_E2_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m4_E0_E1_E3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 3 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 4 (hl 3)).2

lemma lower_n6_m5 (q : Fin 5 → E2) (hq : IsCCWAll q)
    (hsub : convexHull ℝ (Set.range (regV 6)) ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ (r : Fin 5 → E2), IsCCWAll r → convexHull ℝ (Set.range (regV 6)) ⊆ convexHull ℝ (Set.range r) → shoelace (by omega) q ≤ shoelace (by omega) r) :
    7 * s1_6 ≤ shoelace (by omega) q := by
  rcases min_side_label_order (n := 6) (m := 5) (by omega) (by omega) hq hsub hmin with ⟨q0, lbl0, hccw0, hsh0, hnn0, hst0, hna0, hmatch0⟩
  rw [← hsh0]
  -- Normalize q0 so either lbl0 is even (rotate to 0) or all odd (rotate to 1)!
  have hnorm : ∃ (q1 : Fin 5 → E2) (lbl1 : Fin 5 → Fin (2 * 6)),
      shoelace (by omega) q1 = shoelace (by omega) q0 ∧
      (∀ i k, 0 ≤ triDet (q1 i) (q1 ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) (regV 6 k)) ∧
      StrictMono lbl1 ∧ isNoAdjNat 6 (List.ofFn fun i : Fin 5 => (lbl1 i).val) = true ∧
      ((List.ofFn fun i : Fin 5 => (lbl1 i).val).head? = some 0 ∨
       ((List.ofFn fun i : Fin 5 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 5 => (lbl1 i).val), x % 2 = 1)) ∧
      (∀ i : Fin 5, let j1 : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩; let k : Fin 6 := ⟨(lbl1 i).val / 2, by omega⟩; if (lbl1 i).val % 2 = 1 then triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q1 i) = 0 ∧ triDet (regV 6 k) (regV 6 ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) (q1 j1) = 0 else q1 i + q1 j1 = (2 : ℝ) • regV 6 k) := by
    -- Pick r0 := (n - (lbl0 i0).val / 2) % n where i0 is an even-label index if one exists, else 0!
    let r0 : ℕ := if h : ∃ i : Fin 5, (lbl0 i).val % 2 = 0 then (6 - (lbl0 h.choose).val / 2) % 6 else (6 - (lbl0 0).val / 2) % 6
    have hr0 : r0 < 6 := by dsimp [r0]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    rcases rot_and_shift_labels (n := 6) (m := 5) (by omega) (by omega) q0 lbl0 hnn0 hst0 hmatch0 r0 hr0 false with ⟨q1, lbl1, hsh1, hnn1, hst1, hsame1, hm1⟩
    have hna1 : isNoAdjNat 6 (List.ofFn fun i : Fin 5 => (lbl1 i).val) = true := by
      simp only [isNoAdjNat, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, decide_eq_false_iff_not, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      by_cases ho : (lbl1 i).val % 2 = 0; exact Or.inl ho; right
      have hmem1 : (lbl1 i).val ∈ (List.ofFn fun j : Fin 5 => (lbl0 j).val).map (dActNat 6 r0 false) :=
        (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) |> List.contains_iff_mem.mp)
      rcases List.mem_map.mp hmem1 with ⟨_, hjl, heq1⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
      have hoj : (lbl0 j).val % 2 = 1 := by dsimp [dActNat] at heq1; omega
      constructor
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 5 => (lbl0 t).val).map (dActNat 6 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).1; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
      · rw [ne_eq, List.contains_iff_mem, List.mem_ofFn]; rintro ⟨l, hl⟩
        have hmem2 : (lbl1 l).val ∈ (List.ofFn fun t : Fin 5 => (lbl0 t).val).map (dActNat 6 r0 false) :=
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨l, rfl⟩) |> List.contains_iff_mem.mp)
        rcases List.mem_map.mp hmem2 with ⟨_, htl, heq2⟩; rcases List.mem_ofFn.mp htl with ⟨t, rfl⟩
        apply (hna0 j hoj t).2; dsimp [dActNat] at heq1 heq2; have := (lbl0 j).isLt; have := (lbl0 t).isLt; omega
    have hhead1 : (List.ofFn fun i : Fin 5 => (lbl1 i).val).head? = some 0 ∨
        ((List.ofFn fun i : Fin 5 => (lbl1 i).val).head? = some 1 ∧ ∀ x ∈ List.ofFn (fun i : Fin 5 => (lbl1 i).val), x % 2 = 1) := by
      by_cases he : ∃ i : Fin 5, (lbl0 i).val % 2 = 0
      · left; have hr0e : r0 = (6 - (lbl0 he.choose).val / 2) % 6 := dif_pos he
        have h0_mem : 0 ∈ List.ofFn (fun i : Fin 5 => (lbl1 i).val) := by
          have hact : dActNat 6 r0 false (lbl0 he.choose).val = 0 := by
            rw [hr0e]; dsimp [dActNat]; have := he.choose_spec; have := (lbl0 he.choose).isLt; omega
          have hm := (Bool.and_eq_true _ _ |>.mp hsame1).2
          exact List.contains_iff_mem.mp (List.all_eq_true.mp hm 0 (List.mem_map.mpr ⟨(lbl0 he.choose).val, List.mem_ofFn.mpr ⟨_, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h0_mem with ⟨i0, hi0⟩
        have hle : (lbl1 0).val ≤ 0 := hi0 ▸ hst1.monotone (Fin.zero_le i0)
        simp [List.ofFn_succ, Nat.eq_zero_of_le_zero hle]
      · right; push Not at he
        have hr0e : r0 = (6 - (lbl0 0).val / 2) % 6 := dif_neg (by push Not; exact he)
        have hall_odd : ∀ x ∈ List.ofFn (fun i : Fin 5 => (lbl1 i).val), x % 2 = 1 := by
          rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          have hm := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          rcases List.mem_map.mp hm with ⟨_, hjl, heq⟩; rcases List.mem_ofFn.mp hjl with ⟨j, rfl⟩
          have := he j; dsimp [dActNat] at heq; omega
        have h1_mem : 1 ∈ List.ofFn (fun i : Fin 5 => (lbl1 i).val) := by
          have hact : dActNat 6 r0 false (lbl0 0).val = 1 := by
            rw [hr0e]; dsimp [dActNat]; have := he 0; have := (lbl0 0).isLt; omega
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hsame1).2 1 (List.mem_map.mpr ⟨(lbl0 0).val, List.mem_ofFn.mpr ⟨0, rfl⟩, hact⟩))
        rcases List.mem_ofFn.mp h1_mem with ⟨i1, hi1⟩
        have hle : (lbl1 0).val ≤ 1 := hi1 ▸ hst1.monotone (Fin.zero_le i1)
        have hod := hall_odd (lbl1 0).val (List.mem_ofFn.mpr ⟨0, rfl⟩)
        exact ⟨by simp [List.ofFn_succ]; omega, hall_odd⟩
    exact ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rcases hnorm with ⟨q1, lbl1, hsh1, hnn1, hst1, hna1, hhead1, hm1⟩
  rw [← hsh1]
  rcases canon_of_list_6_5 (List.ofFn fun i : Fin 5 => (lbl1 i).val) (by simp) (List.pairwise_ofFn.mpr fun i j h => hst1 h) (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (lbl1 i).isLt) hna1 hhead1 with ⟨r, hr, ref, c, hc, hsame_c⟩
  rcases rot_and_shift_labels (n := 6) (m := 5) (by omega) (by omega) q1 lbl1 hnn1 hst1 hm1 r hr ref with ⟨q2, lbl2, hsh2, hnn2, hst2, hsame2, hm2⟩
  rw [← hsh2]
  have hsh_eq : shoelace (by omega) q2 = shS5 (fun i => scale6 (q2 i)) * s1_6 := by
    have hl : shoelace (by omega) q2 = cross (q2 0) (q2 1) + cross (q2 1) (q2 2) + cross (q2 2) (q2 3) + cross (q2 3) (q2 4) + cross (q2 4) (q2 0) := by dsimp [shoelace]; rw [Fin.sum_univ_five]; rfl
    rw [hl]; dsimp [shS5, scale6]; unfold cross; field_simp [s1_6_pos.ne']; ring
  rw [hsh_eq]; refine mul_le_mul_of_nonneg_right ?_ s1_6_pos.le
  have hnnS : ∀ i : Fin 5, ∀ k : Fin 6, 0 ≤ detS (scale6 (q2 i)) (scale6 (q2 ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) (regS6 k) := fun i k => by
    rw [← scale6_regV k, detS_scale6]; exact div_nonneg (hnn2 i k) s1_6_pos.le
  have hshS_pos : 0 < shS5 (fun i => scale6 (q2 i)) := by
    have hq2_pos : 0 < shoelace (by omega) q2 := by
      rw [hsh2, hsh1, hsh0, shoelace, ← shoelace_eq_fan (by omega) q]
      exact Finset.sum_pos (fun i _ => hq _ _ _ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hsh_eq] at hq2_pos; exact pos_of_mul_pos_left hq2_pos s1_6_pos.le
  have hsame_final := sameSet_trans hsame2 hsame_c
  simp only [canons_6_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m5_V0_V1_V2_V3_V4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 3 (hl 3)).2 (m6V (by omega) q2 lbl2 hm2 4 4 (hl 4)).1 (m6V (by omega) q2 lbl2 hm2 4 4 (hl 4)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m5_V0_V1_V2_V3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6V (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6V (by omega) q2 lbl2 hm2 3 3 (hl 3)).2 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).1 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m5_V0_V1_V2_E3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6V (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).1 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m5_V0_V1_E2_E3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6V (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).1 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m5_V0_E1_E2_E3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6V (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).1 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).2
  · have hl := sameSet_sorted_eq lbl2 _ hst2 rfl (by decide) hsame_final
    exact cfg_n6_m5_E0_E1_E2_E3_E4 (fun i => scale6 (q2 i)) hnnS hshS_pos (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).1 (m6E (by omega) q2 lbl2 hm2 0 0 (hl 0)).2 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).1 (m6E (by omega) q2 lbl2 hm2 1 1 (hl 1)).2 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).1 (m6E (by omega) q2 lbl2 hm2 2 2 (hl 2)).2 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).1 (m6E (by omega) q2 lbl2 hm2 3 3 (hl 3)).2 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).1 (m6E (by omega) q2 lbl2 hm2 4 4 (hl 4)).2

/-! ## Section 5g: Regular pentagon & hexagon lower bounds and main theorem -/

lemma pentagon_lower :
    IsVertexSet 5 (regularNGon 5) ∧
      ∀ T : Finset E2, IsVertexSet 4 T →
        convexHull ℝ (regularNGon 5 : Set E2) ⊆ convexHull ℝ (T : Set E2) →
        ENNReal.ofReal (3 / Real.sqrt 5) * volume (convexHull ℝ (regularNGon 5 : Set E2)) ≤
          volume (convexHull ℝ (T : Set E2)) := by
  refine ⟨regularNGon_isVertexSet (by norm_num), fun T hT hsub => ?_⟩
  rcases ccw_order_of_isVertexSet (by norm_num) hT with ⟨p, hp_img, hp_ccw⟩
  have hT_rng : (T : Set E2) = Set.range p := by rw [← hp_img]; simp [Finset.coe_image]
  have hP_rng : (regularNGon 5 : Set E2) = Set.range (regV 5) := by simp [regularNGon_eq_image, Finset.coe_image]
  rw [hT_rng, hP_rng] at hsub ⊢
  rcases exists_min_circum_gon (n := 5) (m := 4) (by norm_num) (by norm_num) ⟨p, hp_ccw, hsub⟩ with
    ⟨m', q, hm3, hm4, hq_ccw, hq_sub, hq_min⟩
  have hsh_lb : 3 * Real.sqrt 5 * s1_5 ≤ shoelace (by omega) q := by
    have hm_cases : m' = 3 ∨ m' = 4 := by omega
    rcases hm_cases with rfl | rfl
    · exact lower_n5_m3 q hq_ccw hq_sub (fun r hr hsr => hq_min 3 r (by norm_num) (by norm_num) hr hsr)
    · exact lower_n5_m4 q hq_ccw hq_sub (fun r hr hsr => hq_min 4 r (by norm_num) (by norm_num) hr hsr)
  have hsh_le : shoelace (by omega) q ≤ shoelace (by norm_num) p := hq_min 4 p (by norm_num) (by norm_num) hp_ccw hsub
  have hreg_sh : shoelace (by norm_num) (regV 5) = 5 * s1_5 := by
    dsimp [shoelace]; rw [shoelace_regV (by norm_num)]; dsimp [s1_5]
  rw [volume_ccw_polygon (by norm_num) (regV_isCCWAll (by norm_num)),
    volume_ccw_polygon (by norm_num) hp_ccw, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : 3 / Real.sqrt 5 * ((∑ i : Fin 5, cross (regV 5 i) (regV 5 ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩)) / 2) =
      3 * Real.sqrt 5 * s1_5 / 2 := by
    change 3 / Real.sqrt 5 * (shoelace (by norm_num) (regV 5) / 2) = _
    rw [hreg_sh]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; ring_nf; rw [h5]
  rw [hval]; change _ ≤ shoelace (by norm_num) p / 2; linarith only [hsh_lb, hsh_le]

lemma hexagon_lower :
    IsVertexSet 6 (regularNGon 6) ∧
      ∀ T : Finset E2, IsVertexSet 5 T →
        convexHull ℝ (regularNGon 6 : Set E2) ⊆ convexHull ℝ (T : Set E2) →
        ENNReal.ofReal (7 / 6) * volume (convexHull ℝ (regularNGon 6 : Set E2)) ≤
          volume (convexHull ℝ (T : Set E2)) := by
  refine ⟨regularNGon_isVertexSet (by norm_num), fun T hT hsub => ?_⟩
  rcases ccw_order_of_isVertexSet (by norm_num) hT with ⟨p, hp_img, hp_ccw⟩
  have hT_rng : (T : Set E2) = Set.range p := by rw [← hp_img]; simp [Finset.coe_image]
  have hH_rng : (regularNGon 6 : Set E2) = Set.range (regV 6) := by simp [regularNGon_eq_image, Finset.coe_image]
  rw [hT_rng, hH_rng] at hsub ⊢
  rcases exists_min_circum_gon (n := 6) (m := 5) (by norm_num) (by norm_num) ⟨p, hp_ccw, hsub⟩ with
    ⟨m', q, hm3, hm5, hq_ccw, hq_sub, hq_min⟩
  have hsh_lb : 7 * s1_6 ≤ shoelace (by omega) q := by
    have hm_cases : m' = 3 ∨ m' = 4 ∨ m' = 5 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact lower_n6_m3 q hq_ccw hq_sub (fun r hr hsr => hq_min 3 r (by norm_num) (by norm_num) hr hsr)
    · exact lower_n6_m4 q hq_ccw hq_sub (fun r hr hsr => hq_min 4 r (by norm_num) (by norm_num) hr hsr)
    · exact lower_n6_m5 q hq_ccw hq_sub (fun r hr hsr => hq_min 5 r (by norm_num) (by norm_num) hr hsr)
  have hsh_le : shoelace (by omega) q ≤ shoelace (by norm_num) p := hq_min 5 p (by norm_num) (by norm_num) hp_ccw hsub
  have hreg_sh : shoelace (by norm_num) (regV 6) = 6 * s1_6 := by
    dsimp [shoelace]; rw [shoelace_regV (by norm_num)]
    rw [show (2 : ℝ) * Real.pi / (6 : ℕ) = Real.pi / 3 by push_cast; ring, Real.sin_pi_div_three]
    dsimp [s1_6]
  rw [volume_ccw_polygon (by norm_num) (regV_isCCWAll (by norm_num)),
    volume_ccw_polygon (by norm_num) hp_ccw, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : (7 : ℝ) / 6 * ((∑ i : Fin 6, cross (regV 6 i) (regV 6 ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩)) / 2) =
      7 * s1_6 / 2 := by
    change (7 : ℝ) / 6 * (shoelace (by norm_num) (regV 6) / 2) = _
    rw [hreg_sh]; ring
  rw [hval]; change _ ≤ shoelace (by norm_num) p / 2; linarith only [hsh_lb, hsh_le]

end OMA.P_2108_00326

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00326_c2.main := by
  refine ⟨OMA.P_2108_00326.pentagon_upper, OMA.P_2108_00326.hexagon_upper,
    OMA.P_2108_00326.pentagon_lower, OMA.P_2108_00326.hexagon_lower,
    fun n hn => OMA.P_2108_00326.regularNGon_ext hn,
    OMA.P_2108_00326.regularBound_six, OMA.P_2108_00326.bound_six,
    fun n hn => OMA.P_2108_00326.regularBound_lt_bound hn, ?_⟩
  intro S hS hvol
  rcases OMA.P_2108_00326.hexagon_upper S hS with ⟨T, hT, hsub, hle⟩
  refine ⟨T, hT, hsub, lt_of_le_of_lt hle ?_⟩
  rw [hvol, mul_one, show OMA.S_arxiv_2108_00326_c2.bound 6 = 4 / 3 from OMA.P_2108_00326.bound_six]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
