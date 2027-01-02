import OMAStatements.S_mo_429060_c2

open Finset hiding attach
open OMA.S_mo_429060_c2

namespace DualProof
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {K : OMA.S_mo_429060_c2.Complex V} {s : Finset V}

/-- The cubical cross section of a link cone. -/
abbrev Shell (K : OMA.S_mo_429060_c2.Complex V) (s : Finset V) :=
  {x : V → ℝ // x ∈ fan K s ∧ ‖x‖ = 1}

omit [Fintype V] [DecidableEq V] in
lemma scale {x : V → ℝ} (hx : x ∈ fan K s) {r : ℝ} (hr : 0 ≤ r) :
    r • x ∈ fan K s := by
  rcases hx with ⟨hp, hz, t, ht, ho⟩
  exact ⟨fun v => mul_nonneg hr (hp v), fun v hv => by simp [hz v hv],
    t, ht, fun v hv => by simp [ho v hv]⟩

omit [DecidableEq V] in
lemma fanClosed (K : OMA.S_mo_429060_c2.Complex V) (s : Finset V) : IsClosed (fan K s) := by
  have eq : fan K s = (⋂ v : V, {x : V → ℝ | 0 ≤ x v}) ∩
      ((⋂ v ∈ s, {x : V → ℝ | x v = 0}) ∩
      ⋃ t : Face K, ⋃ _ : s ⊆ t.val, ⋂ v : V, ⋂ _ : v ∉ t.val, {x : V → ℝ | x v = 0}) := by
    ext x
    simp [fan]
  rw [eq]
  refine (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    ((isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const).inter ?_)
  exact isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
    isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const

instance compactBlock (K : OMA.S_mo_429060_c2.Complex V) (a : Face K) : CompactSpace (Block K a) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.closedBall, dist_zero_right, Set.inter_def, Set.mem_ofPred_eq, and_comm] using!
    (isCompact_closedBall (0 : V → ℝ) 1).inter_right (fanClosed K a.val)

instance compactShell (K : OMA.S_mo_429060_c2.Complex V) (s : Finset V) : CompactSpace (Shell K s) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.sphere, dist_zero_right, Set.inter_def, Set.mem_ofPred_eq, and_comm] using!
    (isCompact_sphere (0 : V → ℝ) 1).inter_right (fanClosed K s)

omit [DecidableEq V] in
lemma hit {x : V → ℝ} (hp : ∀ v, 0 ≤ x v) (hx : ‖x‖ = 1) : ∃ i, x i = 1 := by
  by_contra! hn
  have h : ‖x‖ < 1 := by
    apply (pi_norm_lt_iff one_pos).mpr
    intro i
    have hi := (norm_le_pi_norm x i).trans hx.le
    rw [Real.norm_of_nonneg (hp i)] at hi ⊢
    exact hi.lt_of_ne (hn i)
  exact (ne_of_lt h) hx

omit [DecidableEq V] in
lemma totalPos (x : Shell K s) : 0 < ∑ v, x.val v := by
  obtain ⟨i, hi⟩ := hit x.property.1.1 x.property.2
  exact sum_pos' (fun v _ => x.property.1.1 v) ⟨i, mem_univ _, by rw [hi]; exact one_pos⟩

def normalize (x : Shell K s) : Realization K s :=
  ⟨(∑ v, x.val v)⁻¹ • x.val, scale x.property.1 (inv_nonneg.mpr (totalPos x).le), by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (totalPos x).ne'⟩

lemma normalized_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def rescale (x : Realization K s) : Shell K s :=
  ⟨‖x.val‖⁻¹ • x.val, scale x.property.1 (by positivity), normalized_norm (by
    intro h
    have := x.property.2
    simp [h] at this)⟩

/-- Switch from max-one to sum-one coordinates along rays. -/
def sections (K : OMA.S_mo_429060_c2.Complex V) (s : Finset V) : Shell K s ≃ₜ Realization K s := by
  have hl : Function.LeftInverse (rescale (K := K) (s := s)) normalize := by
    intro x
    apply Subtype.ext
    change ‖(∑ v, x.val v)⁻¹ • x.val‖⁻¹ • (∑ v, x.val v)⁻¹ • x.val = x.val
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (totalPos x).le), x.property.2,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (totalPos x).ne', one_smul]
  have hr : Function.RightInverse (rescale (K := K) (s := s)) normalize := by
    intro x
    have hx : x.val ≠ 0 := by
      intro h
      have := x.property.2
      simp [h] at this
    apply Subtype.ext
    change (∑ v, (‖x.val‖⁻¹ • x.val) v)⁻¹ • ‖x.val‖⁻¹ • x.val = x.val
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, x.property.2, mul_one, inv_inv]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hc : Continuous (normalize (K := K) (s := s)) := by
    apply Continuous.subtype_mk
    exact (Continuous.inv₀ (by fun_prop) (fun x => (totalPos x).ne')).smul continuous_subtype_val
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨normalize, rescale, hl, hr⟩) hc

lemma labelFan (p : Pieces K) : label K p ∈ fan K ∅ := by
  obtain ⟨t, ht, ho⟩ := p.2.property.1.2.2
  refine ⟨fun v => ?_, by simp, t, empty_subset _, fun v hv => ?_⟩
  · unfold label
    split
    · exact zero_le_one
    · exact p.2.property.1.1 v
  · simp [label, show v ∉ p.1.val from fun h => hv (ht h), ho v hv]

lemma labelNorm (p : Pieces K) : ‖label K p‖ = 1 := by
  obtain ⟨i, hi⟩ := K.inhabitedFace _ p.1.property
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro v
    unfold label
    split
    · simp
    · exact (norm_le_pi_norm p.2.val v).trans p.2.property.2
  · simpa [label, hi] using norm_le_pi_norm (label K p) i

def assembled (p : Pieces K) : Shell K ∅ := ⟨label K p, labelFan p, labelNorm p⟩

lemma assembled_cont (K : OMA.S_mo_429060_c2.Complex V) : Continuous (assembled (K := K)) := by
  apply Continuous.subtype_mk
  apply continuous_sigma_iff.mpr
  intro a
  apply continuous_pi
  intro i
  by_cases hi : i ∈ a.val
  · simpa only [label, if_pos hi] using
      (show Continuous (fun _ : Block K a => (1 : ℝ)) from continuous_const)
  · simpa only [label, if_neg hi, Function.comp_def] using!
      ((continuous_apply i).comp (continuous_subtype_val (p := fun x => x ∈ fan K a.val ∧ ‖x‖ ≤ 1)))

/-- All indices contained in the set of saturated coordinates represent this point. -/
lemma represent (x : Shell K ∅) (a : Face K) (ha : ∀ i ∈ a.val, x.val i = 1) :
    ∃ y : Block K a, label K ⟨a, y⟩ = x.val := by
  obtain ⟨t, _, ho⟩ := x.property.1.2.2
  have ht : a.val ⊆ t.val := by
    intro i hi
    by_contra hn
    exact zero_ne_one ((ho i hn).symm.trans (ha i hi))
  let z : V → ℝ := fun i => if i ∈ a.val then 0 else x.val i
  have hf : z ∈ fan K a.val := by
    refine ⟨fun i => ?_, fun i hi => by simp [z, hi], t, ht, fun i hi => by simp [z, ho i hi]⟩
    unfold z
    split
    · exact le_rfl
    · exact x.property.1.1 i
  have hn : ‖z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold z
    split
    · simp
    · exact (norm_le_pi_norm x.val i).trans x.property.2.le
  refine ⟨⟨z, hf, hn⟩, ?_⟩
  funext i
  by_cases hi : i ∈ a.val
  · simp [label, hi, ha i hi]
  · simp [label, z, hi]

def glue (K : OMA.S_mo_429060_c2.Complex V) : Dual K ≃ₜ Shell K ∅ := by
  let f : Dual K → Shell K ∅ := Quotient.lift assembled
    (fun _ _ h => Subtype.ext (Setoid.ker_def.mp h))
  have hc : Continuous f := (assembled_cont K).quotient_lift (fun _ _ h => Subtype.ext (Setoid.ker_def.mp h))
  have hb : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      exact Quotient.sound (Setoid.ker_def.mpr (congrArg Subtype.val h))
    · intro x
      obtain ⟨i, hi⟩ := hit x.property.1.1 x.property.2
      obtain ⟨t, _, ho⟩ := x.property.1.2.2
      have ht : i ∈ t.val := by
        by_contra hn
        exact zero_ne_one ((ho i hn).symm.trans hi)
      let a : Face K := ⟨{i}, K.down _ t.property _ (singleton_nonempty i) (singleton_subset_iff.mpr ht)⟩
      obtain ⟨y, hy⟩ := represent x a (by simp [a, hi])
      exact ⟨attach K a y, Subtype.ext hy⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc

/-- The saturated coordinates specify a unique stratum, and every face
occurs, witnessed by the apex in its own block. -/
lemma incidence (K : OMA.S_mo_429060_c2.Complex V) :
    ∃ stratum : Dual K → Face K, Function.Surjective stratum ∧
      ∀ (q : Dual K) (a : Face K), q ∈ Set.range (attach K a) ↔ a.val ⊆ (stratum q).val := by
  let topFace (x : Shell K ∅) : Finset V := univ.filter (fun i => x.val i = 1)
  have mem (x : Shell K ∅) (i : V) : i ∈ topFace x ↔ x.val i = 1 := by simp [topFace]
  have face (x : Shell K ∅) : topFace x ∈ K.faces := by
    obtain ⟨i, hi⟩ := hit x.property.1.1 x.property.2
    obtain ⟨t, _, ho⟩ := x.property.1.2.2
    apply K.down _ t.property _ ⟨i, (mem x i).mpr hi⟩
    intro j hj
    by_contra hn
    exact zero_ne_one ((ho j hn).symm.trans ((mem x j).mp hj))
  refine ⟨fun q => ⟨topFace (glue K q), face _⟩, ?_, ?_⟩
  · intro a
    let z : Block K a := ⟨0, ⟨by simp, by simp, a, Subset.rfl, by simp⟩, by simp⟩
    refine ⟨attach K a z, Subtype.ext ?_⟩
    change topFace (glue K (attach K a z)) = a.val
    ext i
    rw [mem]
    change label K ⟨a, z⟩ i = 1 ↔ i ∈ a.val
    by_cases hi : i ∈ a.val <;> simp [label, hi, z]
  · intro q a
    constructor
    · rintro ⟨x, rfl⟩ i hi
      apply (mem _ i).mpr
      change label K ⟨a, x⟩ i = 1
      simp [label, hi]
    · intro ha
      obtain ⟨x, hx⟩ := represent (glue K q) a (fun i hi => (mem _ i).mp (ha hi))
      exact ⟨x, (glue K).injective (Subtype.ext hx)⟩

lemma boundary (a : Face K) (x : Block K a) :
    ‖x.val‖ = 1 ↔
      ∃ b : Face K, a.val ⊂ b.val ∧ ∃ y : Block K b, attach K a x = attach K b y := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hit x.property.1.1 hx
    have hn : i ∉ a.val := fun h => zero_ne_one ((x.property.1.2.1 i h).symm.trans hi)
    obtain ⟨t, ht, ho⟩ := x.property.1.2.2
    have hi' : i ∈ t.val := by
      by_contra h
      exact zero_ne_one ((ho i h).symm.trans hi)
    let b : Face K := ⟨insert i a.val, K.down _ t.property _ (insert_nonempty _ _) (insert_subset hi' ht)⟩
    have hb : ∀ j ∈ b.val, label K ⟨a, x⟩ j = 1 := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simp [label, hn, hi]
      · simp [label, h]
    obtain ⟨y, hy⟩ := represent (assembled ⟨a, x⟩) b hb
    exact ⟨b, ssubset_insert hn, y, Quotient.sound (Setoid.ker_def.mpr hy.symm)⟩
  · rintro ⟨b, hb, y, hy⟩
    obtain ⟨i, hi, hn⟩ := exists_of_ssubset hb
    have he : label K ⟨a, x⟩ = label K ⟨b, y⟩ := Quotient.exact hy
    have hi' : x.val i = 1 := by simpa [label, hi, hn] using congrFun he i
    exact le_antisymm x.property.2 (by simpa [hi'] using norm_le_pi_norm x.val i)

lemma attach_inj (a : Face K) : Function.Injective (attach K a) := by
  intro x y h
  have he : label K ⟨a, x⟩ = label K ⟨a, y⟩ := Quotient.exact h
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ a.val
  · exact (x.property.1.2.1 i hi).trans (y.property.1.2.1 i hi).symm
  · simpa [label, hi] using congrFun he i

lemma diffSign {m n : ℕ} (h : n ≤ m) :
    (-1 : ℤ) ^ (m - n) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ n := by
  rw [← pow_add, show m + n = m - n + (n + n) by omega, pow_add,
    (show Even (n + n) from ⟨n, rfl⟩).neg_one_pow, mul_one]

omit [Fintype V] in
/-- Group the open cubes by their upper face and apply Boolean cancellation. -/
lemma count (K : OMA.S_mo_429060_c2.Complex V) : (∑ s ∈ K.faces, contribution K s) = euler K := by
  unfold contribution euler
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hp := K.inhabitedFace t ht
  have he : K.faces.filter (fun s => s ⊆ t) = t.powerset.erase ∅ := by
    ext s
    simp only [mem_filter, mem_erase, mem_powerset]
    exact ⟨fun h => ⟨(K.inhabitedFace _ h.1).ne_empty, h.2⟩,
      fun h => ⟨K.down _ ht _ (nonempty_iff_ne_empty.mpr h.1) h.2, h.2⟩⟩
  rw [← sum_filter, he]
  calc
    _ = ∑ s ∈ t.powerset.erase ∅, (-1 : ℤ) ^ t.card * (-1 : ℤ) ^ s.card := by
      exact sum_congr rfl fun s hs =>
        diffSign (card_le_card (mem_powerset.mp (mem_of_mem_erase hs)))
    _ = _ := by
      rw [← mul_sum, sum_erase_eq_sub (mem_powerset.mpr (empty_subset t)),
        sum_powerset_neg_one_pow_card_of_nonempty hp, diffSign (card_pos.mpr hp)]
      simp

omit [Fintype V] in
lemma obstruction (K : OMA.S_mo_429060_c2.Complex V) (hd : ∀ t ∈ K.faces, t.card ≤ 4) (hn : euler K ≠ 0) :
    ∃ s ∈ K.faces, contribution K s ≠ (-1 : ℤ) ^ (4 - s.card) := by
  by_contra! h
  have he : euler K = -euler K := by
    calc
      euler K = ∑ s ∈ K.faces, contribution K s := (count K).symm
      _ = -euler K := by
        unfold euler
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun s hs => ?_
        rw [h s hs, diffSign (hd s hs), diffSign (card_pos.mpr (K.inhabitedFace _ hs))]
        ring
  exact hn (by omega)

variable {a : Face K} {n : ℕ}

def direction (x : Block K a) (hx : x.val ≠ 0) : Shell K a.val :=
  ⟨‖x.val‖⁻¹ • x.val, scale x.property.1 (by positivity), normalized_norm hx⟩

/-- Cone the link map, sending the apex to zero even for the empty link. -/
def radial (e : Shell K a.val ≃ₜ Metric.sphere (0 : E n) 1) (x : Block K a) : E n :=
  if hx : x.val = 0 then 0 else ‖x.val‖ • (e (direction x hx)).val

omit [DecidableEq V] in
lemma radial_norm (e : Shell K a.val ≃ₜ Metric.sphere (0 : E n) 1) (x : Block K a) :
    ‖radial e x‖ = ‖x.val‖ := by
  unfold radial
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hi : ‖(e (direction x h)).val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (e (direction x h)).property
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hi, mul_one]

omit [DecidableEq V] in
lemma radial_cont (e : Shell K a.val ≃ₜ Metric.sphere (0 : E n) 1) :
    Continuous (radial e) := by
  let U := {x : Block K a | x.val ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun continuous_subtype_val continuous_const
  have hd : Continuous (fun x : U => direction x.val x.property) := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun x : U => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul hc
  have hU : ContinuousOn (radial e) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (radial e) =
        fun x : U => ‖x.val.val‖ • (e (direction x.val x.property)).val := by
      funext x
      exact dif_neg x.property
    rw [he]
    exact (continuous_subtype_val.comp continuous_subtype_val).norm.smul
      (continuous_subtype_val.comp (e.continuous.comp hd))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.val = 0
  · have hz : radial e x = 0 := dif_pos hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [hz, dist_zero_right, radial_norm]
    simpa only [Subtype.dist_eq, hx, dist_zero_right] using hy
  · exact hU.continuousAt (hu.mem_nhds hx)

omit [DecidableEq V] in
lemma radial_inj (e : Shell K a.val ≃ₜ Metric.sphere (0 : E n) 1) :
    Function.Injective (radial e) := by
  intro x y h
  have hn : ‖x.val‖ = ‖y.val‖ := by rw [← radial_norm e x, h, radial_norm]
  by_cases hx : x.val = 0
  · have hy : y.val = 0 := norm_eq_zero.mp (by rw [← hn, hx, norm_zero])
    exact Subtype.ext (hx.trans hy.symm)
  have hy : y.val ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hx)
  rw [radial, dif_neg hx, radial, dif_neg hy, ← hn] at h
  have hh := congrArg (fun w : E n => ‖x.val‖⁻¹ • w) h
  simp only [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul] at hh
  have hd : direction x hx = direction y hy := e.injective (Subtype.ext hh)
  have hi : ‖x.val‖⁻¹ • x.val = ‖y.val‖⁻¹ • y.val := congrArg Subtype.val hd
  rw [← hn] at hi
  apply Subtype.ext
  simpa only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul] using
    congrArg (fun w : V → ℝ => ‖x.val‖ • w) hi

def ballMap (e : Shell K a.val ≃ₜ Metric.sphere (0 : E n) 1) (x : Block K a) :
    Metric.closedBall (0 : E n) 1 :=
  ⟨radial e x, by rw [Metric.mem_closedBall, dist_zero_right, radial_norm]; exact x.property.2⟩

omit [DecidableEq V] in
lemma ball_surj (e : Shell K a.val ≃ₜ Metric.sphere (0 : E n) 1) :
    Function.Surjective (ballMap e) := by
  intro y
  by_cases hy : y.val = 0
  · have hz : (0 : V → ℝ) ∈ fan K a.val := by
      exact ⟨by simp, by simp, a, Subset.rfl, by simp⟩
    refine ⟨⟨0, hz, by simp⟩, Subtype.ext ?_⟩
    simp [ballMap, radial, hy]
  let u : Metric.sphere (0 : E n) 1 :=
    ⟨‖y.val‖⁻¹ • y.val, by rw [Metric.mem_sphere, dist_zero_right, normalized_norm hy]⟩
  let z := e.symm u
  have hn : ‖‖y.val‖ • z.val‖ = ‖y.val‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), z.property.2, mul_one]
  have hb : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using y.property
  let x : Block K a := ⟨‖y.val‖ • z.val, scale z.property.1 (norm_nonneg _), hn.le.trans hb⟩
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hy))
  have hd : direction x hx = z := by
    apply Subtype.ext
    change ‖‖y.val‖ • z.val‖⁻¹ • ‖y.val‖ • z.val = z.val
    rw [hn, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  refine ⟨x, Subtype.ext ?_⟩
  change radial e x = y.val
  rw [radial, dif_neg hx, hd, show e z = u from e.apply_symm_apply u]
  change ‖‖y.val‖ • z.val‖ • ‖y.val‖⁻¹ • y.val = y.val
  rw [hn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]

lemma regular (a : Face K) (n : ℕ)
    (h : Nonempty (Realization K a.val ≃ₜ Metric.sphere (0 : E n) 1)) :
    RegularBlock K a n := by
  obtain ⟨h⟩ := h
  let e := (sections K a.val).trans h
  have hc : Continuous (ballMap (a := a) e) := (radial_cont e).subtype_mk _
  have hb : Function.Bijective (ballMap (a := a) e) :=
    ⟨fun _ _ hxy => radial_inj e (congrArg Subtype.val hxy), ball_surj e⟩
  refine ⟨attach_inj a, continuous_quotient_mk'.comp continuous_sigmaMk,
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc, fun x => ?_⟩
  change ‖radial e x‖ = 1 ↔ _
  rw [radial_norm]
  exact boundary a x

lemma link_of_regular (a : Face K) (n : ℕ) (h : RegularBlock K a n) :
    Nonempty (Realization K a.val ≃ₜ Metric.sphere (0 : E n) 1) := by
  obtain ⟨_, _, e, he⟩ := h
  let j : Shell K a.val → Block K a := fun x => ⟨x.val, x.property.1, x.property.2.le⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hu (x : Shell K a.val) : (e (j x)).val ∈ Metric.sphere (0 : E n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, he, ← boundary]
    exact x.property.2
  let f : Shell K a.val → Metric.sphere (0 : E n) 1 := fun x => ⟨(e (j x)).val, hu x⟩
  have hc : Continuous f := (continuous_subtype_val.comp (e.continuous.comp hj)).subtype_mk _
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h' : e (j x) = e (j y) := Subtype.ext (congrArg (fun w : Metric.sphere (0 : E n) 1 => w.val) hxy)
      exact Subtype.ext (congrArg (fun w : Block K a => w.val) (e.injective h'))
    · intro y
      have hy : ‖y.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using y.property
      let b : Metric.closedBall (0 : E n) 1 := ⟨y.val, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le⟩
      obtain ⟨x, hx⟩ := e.surjective b
      have hn : ‖x.val‖ = 1 := by
        rw [boundary, ← he, hx]
        exact hy
      refine ⟨⟨x.val, x.property.1, hn⟩, Subtype.ext ?_⟩
      exact congrArg (fun w : Metric.closedBall (0 : E n) 1 => w.val) hx
  exact ⟨(sections K a.val).symm.trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc)⟩

end
end DualProof

open DualProof

theorem OMA.solution : type_of% @OMA.S_mo_429060_c2.main := by
  intro V _ _ K
  refine ⟨⟨(glue K).trans (sections K ∅), ?_⟩, incidence K,
    fun a n => ⟨regular a n, link_of_regular a n⟩, DualProof.count K, obstruction K⟩
  intro a x v
  change (∑ w, label K ⟨a, x⟩ w)⁻¹ * label K ⟨a, x⟩ v = _
  rw [div_eq_mul_inv, mul_comm]
