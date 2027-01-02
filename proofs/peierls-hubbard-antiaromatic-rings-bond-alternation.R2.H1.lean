import OMAReductions.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R2
import Mathlib

open scoped BigOperators
open OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

namespace OMA.P_peierls_hubbard_antiaromatic_rings_bond_alternation_R2_H1

variable {ι : Type} [Fintype ι]

noncomputable def ray (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ A.mulVec x / (x ⬝ᵥ x)

lemma dot_pos (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma normalize_ray (A : Matrix ι ι ℝ) (x : ι → ℝ) (hx : x ≠ 0) :
    ∃ y : ι → ℝ, ‖y‖ = 1 ∧ ray A y = ray A x := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · unfold ray
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul]
    simp only [smul_eq_mul]
    have hd := dot_pos x hx
    field_simp

lemma ray_cont {X : Type} [TopologicalSpace X] (A : X → Matrix ι ι ℝ)
    (v : X → (ι → ℝ)) (hA : Continuous A) (hv : Continuous v)
    (hne : ∀ z, v z ≠ 0) : Continuous (fun z => ray (A z) (v z)) := by
  unfold ray
  apply Continuous.div
  · unfold Matrix.mulVec dotProduct
    simp only [show ∀ (f : ι → ℝ) (i : ι), f i = f i from fun _ _ => rfl] <;> fun_prop
  · unfold dotProduct
    fun_prop
  · exact fun z => (dot_pos _ (hne z)).ne'

abbrev UnitVec (ι : Type) [Fintype ι] := ↥(Metric.sphere (0 : ι → ℝ) 1)

lemma unit_ne (x : UnitVec ι) : (x : ι → ℝ) ≠ 0 := by
  have hx : ‖(x : ι → ℝ)‖ = 1 := by simpa [Metric.mem_sphere] using x.property
  exact norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)

lemma unit_nonempty [Nonempty ι] : Nonempty (UnitVec ι) := by
  obtain ⟨y, hy, _⟩ := normalize_ray (0 : Matrix ι ι ℝ) (1 : ι → ℝ) one_ne_zero
  exact ⟨⟨y, by simpa [Metric.mem_sphere] using hy⟩⟩

lemma ray_min [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ x : UnitVec ι, (∀ y : UnitVec ι, ray A x ≤ ray A y) ∧
      sInf {r : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ r = ray A v} = ray A x := by
  letI : CompactSpace (UnitVec ι) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Nonempty (UnitVec ι) := unit_nonempty
  have hc : Continuous (fun x : UnitVec ι => ray A x) :=
    ray_cont (fun _ : UnitVec ι => A) (fun x : UnitVec ι => x.val)
      continuous_const continuous_subtype_val unit_ne
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hm : ∀ y : UnitVec ι, ray A x ≤ ray A y := fun y => hx (Set.mem_univ y)
  refine ⟨x, hm, IsLeast.csInf_eq ?_⟩
  refine ⟨⟨x.val, unit_ne x, rfl⟩, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  obtain ⟨y, hy, he⟩ := normalize_ray A v hv
  rw [← he]
  exact hm ⟨y, by simpa [Metric.mem_sphere] using hy⟩

lemma ray_lower [Nonempty ι] {L : ℕ} (A : (Fin L → ℝ) → Matrix ι ι ℝ)
    (hc : Continuous A)
    (hs : ∀ (c : ℝ) (t : Fin L → ℝ) (x : ι → ℝ),
      ray (A (c • t)) x = c * (ray (A t) x - ray (A 0) x) + ray (A 0) x) :
    ∃ b d : ℝ, ∀ (t : Fin L → ℝ) (x : UnitVec ι),
      b * ‖t‖ + d ≤ ray (A t) x := by
  letI : CompactSpace (UnitVec ι) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Nonempty (UnitVec ι) := unit_nonempty
  let K := Metric.closedBall (0 : Fin L → ℝ) 1 ×ˢ (Set.univ : Set (UnitVec ι))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have hn : K.Nonempty := ⟨(0, Classical.arbitrary _), by simp [K]⟩
  let f := fun z : (Fin L → ℝ) × UnitVec ι => ray (A z.1) z.2 - ray (A 0) z.2
  have hf : Continuous f := by
    apply Continuous.sub
    · exact ray_cont _ _ (hc.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
        (fun z => unit_ne z.2)
    · exact ray_cont (fun _ => A 0) _ continuous_const (continuous_subtype_val.comp continuous_snd)
        (fun z => unit_ne z.2)
  obtain ⟨z, _, hz⟩ := hK.exists_isMinOn hn hf.continuousOn
  obtain ⟨y, hy, _⟩ := ray_min (A 0)
  refine ⟨f z, ray (A 0) y, ?_⟩
  intro t x
  by_cases ht : t = 0
  · simpa [ht] using hy x
  have hp := norm_pos_iff.mpr ht
  let u := ‖t‖⁻¹ • t
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have huK : (u, x) ∈ K := by simp [K, Metric.mem_closedBall, hu]
  have hle : f z ≤ ray (A u) x - ray (A 0) x := hz huK
  have he := hs ‖t‖ u x
  rw [show ‖t‖ • u = t from smul_inv_smul₀ hp.ne' t] at he
  rw [he, mul_comm (f z)]
  exact add_le_add (mul_le_mul_of_nonneg_left hle hp.le) (hy x)

lemma elastic_bound {L : ℕ} (t : Fin L → ℝ) (a : ℝ) :
    ‖t‖ ^ 2 ≤ 2 * (∑ j, (t j - a) ^ 2) + 2 * a ^ 2 := by
  let q := 2 * (∑ j, (t j - a) ^ 2) + 2 * a ^ 2
  have hq : 0 ≤ q := by unfold q; positivity
  have ht : ‖t‖ ≤ Real.sqrt q := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg q)).mpr
    intro j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hj : (t j - a) ^ 2 ≤ ∑ i, (t i - a) ^ 2 :=
      Finset.single_le_sum (f := fun i => (t i - a) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    unfold q
    nlinarith [sq_nonneg (t j - 2 * a)]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg t) ht 2) (Real.sq_sqrt hq).le

lemma coercive_bound (b d k a M : ℝ) (hk : 0 < k) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r q : ℝ, R ≤ r → r ^ 2 ≤ 2 * q + 2 * a ^ 2 →
      M ≤ b * r + d + k * q := by
  let R := max 1 ((2 / k) * (|b| + |M - d + k * a ^ 2|))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R, by linarith, ?_⟩
  intro r q hr hq
  have hr1 : 1 ≤ r := hR.trans hr
  have hr0 : 0 ≤ r := by linarith
  have haux : (2 / k) * (|b| + |M - d + k * a ^ 2|) ≤ r :=
    (le_max_right _ _).trans hr
  rw [div_mul_eq_mul_div, div_le_iff₀ hk] at haux
  have hm := mul_le_mul_of_nonneg_right haux hr0
  have hb := mul_le_mul_of_nonneg_right (neg_le_abs b) hr0
  have hc := mul_le_mul_of_nonneg_left hr1 (abs_nonneg (M - d + k * a ^ 2))
  have he := mul_le_mul_of_nonneg_left hq hk.le
  nlinarith only [hm, hb, hc, he, le_abs_self (M - d + k * a ^ 2)]

lemma joint_min [Nonempty ι] {L : ℕ} (A : (Fin L → ℝ) → Matrix ι ι ℝ)
    (hc : Continuous A) (S : Set (Fin L → ℝ)) (hS : IsClosed S) (hzero : 0 ∈ S)
    (k a : ℝ) (hk : 0 < k)
    (hs : ∀ (c : ℝ) (t : Fin L → ℝ) (x : ι → ℝ),
      ray (A (c • t)) x = c * (ray (A t) x - ray (A 0) x) + ray (A 0) x) :
    ∃ t ∈ S, ∀ v ∈ S,
      sInf {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ r = ray (A t) x} + k * (∑ j, (t j - a) ^ 2) ≤
      sInf {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ r = ray (A v) x} + k * (∑ j, (v j - a) ^ 2) := by
  letI : CompactSpace (UnitVec ι) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨b, d, hb⟩ := ray_lower A hc hs
  obtain ⟨x₀, _, _⟩ := ray_min (A 0)
  let f := fun z : (Fin L → ℝ) × UnitVec ι =>
    ray (A z.1) z.2 + k * (∑ j, (z.1 j - a) ^ 2)
  have hf : Continuous f := by
    apply Continuous.add
    · exact ray_cont _ _ (hc.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
        (fun z => unit_ne z.2)
    · fun_prop
  obtain ⟨R, hR, hbound⟩ := coercive_bound b d k a (f (0, x₀)) hk
  let K := (Metric.closedBall (0 : Fin L → ℝ) R ∩ S) ×ˢ (Set.univ : Set (UnitVec ι))
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right hS).prod isCompact_univ
  have hz : ((0 : Fin L → ℝ), x₀) ∈ K :=
    ⟨⟨Metric.mem_closedBall_self hR, hzero⟩, Set.mem_univ _⟩
  obtain ⟨z, hzk, hm⟩ := hK.exists_isMinOn ⟨_, hz⟩ hf.continuousOn
  refine ⟨z.1, hzk.1.2, ?_⟩
  intro v hv
  obtain ⟨x, hx, hxt⟩ := ray_min (A z.1)
  obtain ⟨y, _, hyv⟩ := ray_min (A v)
  rw [hxt, hyv]
  refine le_trans (add_le_add_left (hx z.2) _) ?_
  change f z ≤ f (v, y)
  by_cases hvr : ‖v‖ ≤ R
  · exact hm (show (v, y) ∈ K from
      ⟨⟨by simpa [Metric.mem_closedBall] using hvr, hv⟩, Set.mem_univ _⟩)
  · refine le_trans (hm hz) ?_
    exact le_trans (hbound ‖v‖ _ (le_of_not_ge hvr) (elastic_bound v a))
      (add_le_add_left (hb v y) _)

end OMA.P_peierls_hubbard_antiaromatic_rings_bond_alternation_R2_H1

open OMA.P_peierls_hubbard_antiaromatic_rings_bond_alternation_R2_H1 in
theorem OMA.solution : OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R2.H1 := by
  unfold OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R2.H1
  intro L hL h4 U k a hU hk ha
  let S : Set (Fin L → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ (∀ j, t (next (next j)) = t j)}
  have hS : IsClosed S := by
    change IsClosed ({t : Fin L → ℝ | ∀ j, 0 ≤ t j} ∩ {t | ∀ j, t (next (next j)) = t j})
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_eq (continuous_apply _) (continuous_apply _)
  have hzero : (0 : Fin L → ℝ) ∈ S := ⟨fun _ => le_rfl, fun _ => rfl⟩
  have hcont : Continuous (fun t : Fin L → ℝ => hubbard t U) := by
    unfold hubbard
    fun_prop
  have hscale : ∀ (c : ℝ) (t : Fin L → ℝ),
      hubbard (c • t) U = c • (hubbard t U - hubbard (0 : Fin L → ℝ) U) +
        hubbard (0 : Fin L → ℝ) U := by
    intro c t
    simp only [hubbard, Pi.zero_apply, zero_smul, Finset.sum_const_zero, neg_zero,
      zero_add, add_sub_cancel_right, smul_neg, Finset.smul_sum, Pi.smul_apply,
      smul_eq_mul, smul_smul]
  obtain ⟨t, ht, hm⟩ := joint_min (fun t : Fin L → ℝ => hubbard t U)
    hcont S hS hzero k a hk (by
      intro c t x
      rw [hscale c t]
      unfold ray
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      ring)
  exact ⟨t, ht.1, ht.2, fun v hv hp => hm v ⟨hv, hp⟩⟩