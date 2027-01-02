import OMAStatements.S_mo_429060_c2

namespace OMA.S_mo_429060_c2
noncomputable section
open Finset NormedSpace

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {C : Set X} {D : Set Y}

/-- A cone cut by a condition on the norm. -/
abbrev Cut (C : Set X) (p : ℝ → Prop) := {x : X // x ∈ C ∧ p ‖x‖}

/-- Extend a map of unit vectors radially. -/
def half (e : Cut C (· = 1) → Cut D (· = 1)) (x : X) : Y :=
  ‖x‖ • Function.extend Subtype.val (fun u => (e u).val) 0 (normalize x)

lemma half_smul (e : Cut C (· = 1) → Cut D (· = 1)) (u : Cut C (· = 1)) {r : ℝ} (hr : 0 < r) :
    half e (r • u.val) = r • (e u).val := by
  rw [half, norm_smul, Real.norm_of_nonneg hr.le, u.2.2, mul_one, normalize_smul_of_pos hr,
    normalize_eq_self_of_norm_eq_one u.2.2, Subtype.val_injective.extend_apply]

/-- Closure under nonnegative scaling. -/
abbrev Conic (C : Set X) := ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C

lemma unit_mem (hC : Conic C) {x : X} (hx : x ∈ C) (h : x ≠ 0) :
    normalize x ∈ C ∧ ‖normalize x‖ = 1 :=
  ⟨hC x hx _ (inv_nonneg.mpr (norm_nonneg x)), norm_normalize h⟩

lemma half_spec (hC : Conic C) (hD : Conic D) (h0 : (0 : Y) ∈ D) (e : Cut C (· = 1) ≃ₜ Cut D (· = 1)) {x : X} (hx : x ∈ C) :
    ‖half e x‖ = ‖x‖ ∧ half e x ∈ D ∧ half e.symm (half e x) = x := by
  by_cases h : x = 0
  · simp [half, h, h0]
  obtain ⟨r, hr, u, rfl⟩ : ∃ r : ℝ, 0 < r ∧ ∃ u : Cut C (· = 1), r • u.val = x :=
    ⟨‖x‖, norm_pos_iff.mpr h, ⟨_, unit_mem hC hx h⟩, norm_smul_normalize x⟩
  rw [half_smul e u hr, half_smul e.symm (e u) hr, e.symm_apply_apply]
  simp [norm_smul, u.2.2, (e u).2.2, hD _ (e u).2.1 _ hr.le]

lemma half_cont (hC : Conic C) (hD : Conic D) (h0 : (0 : Y) ∈ D) (e : Cut C (· = 1) ≃ₜ Cut D (· = 1)) :
    Continuous fun x : Cut C (· ≤ 1) => half e x.val := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x.val = 0
  · rw [ContinuousAt, show half e x.val = 0 by simp [half, h]]
    exact squeeze_zero_norm (fun y => (half_spec hC hD h0 e y.2.1).1.le)
      (by simpa [h] using continuous_subtype_val.norm.tendsto x)
  refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt
    (s := {y : Cut C (· ≤ 1) | y.val ≠ 0}) ((isOpen_ne.preimage continuous_subtype_val).mem_nhds h)
  have hc : Continuous fun y : {y : Cut C (· ≤ 1) | y.val ≠ 0} => y.val.val := by fun_prop
  exact (hc.norm.smul (continuous_subtype_val.comp (e.continuous.comp
    (((hc.norm.inv₀ fun y => norm_ne_zero_iff.mpr y.2).smul hc).subtype_mk
      fun y => unit_mem hC y.val.2.1 y.2)))).congr
    fun y => (half_smul e _ (norm_pos_iff.mpr y.2)).symm.trans (congrArg _ (norm_smul_normalize _))

def coneHomeo (hC : Conic C) (hD : Conic D) (h0 : (0 : X) ∈ C) (h1 : (0 : Y) ∈ D) (e : Cut C (· = 1) ≃ₜ Cut D (· = 1)) :
    Cut C (· ≤ 1) ≃ₜ Cut D (· ≤ 1) where
  toFun x := have h := half_spec hC hD h1 e x.2.1; ⟨half e x.val, h.2.1, h.1.trans_le x.2.2⟩
  invFun y := have h := half_spec hD hC h0 e.symm y.2.1
    ⟨half e.symm y.val, h.2.1, h.1.trans_le y.2.2⟩
  left_inv x := Subtype.ext (half_spec hC hD h1 e x.2.1).2.2
  right_inv y := Subtype.ext (half_spec hD hC h0 e.symm y.2.1).2.2
  continuous_toFun := (half_cont hC hD h1 e).subtype_mk _
  continuous_invFun := (half_cont hD hC h0 e.symm).subtype_mk _
end

variable {V : Type} [Fintype V] [DecidableEq V] {K : Complex V} {s : Finset V}

lemma scale {x : V → ℝ} (hx : x ∈ fan K s) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ fan K s :=
  have ⟨hp, hz, t, ht, ho⟩ := hx
  ⟨fun v => mul_nonneg hr (hp v), fun v hv => by simp [hz v hv], t, ht,
    fun v hv => by simp [ho v hv]⟩

instance (K : Complex V) (a : Face K) : CompactSpace (Block K a) := by
  have h (p : V → Prop) : IsClosed {x : V → ℝ | ∀ v, p v → x v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  have hf : IsClosed (fan K a.val) := by
    simp only [fan, Set.ofPred_and, Set.ofPred_exists]
    exact isClosed_Ici.inter
      ((h _).inter (isClosed_iUnion_of_finite fun t => isClosed_const.inter (h _)))
  exact isCompact_iff_compactSpace.mp <| (isCompact_closedBall 0 1).of_isClosed_subset
    (hf.inter (isClosed_le continuous_norm continuous_const))
    fun _ h => mem_closedBall_zero_iff.mpr h.2

lemma hit {x : V → ℝ} (hp : ∀ v, 0 ≤ x v) (hx : ‖x‖ = 1) : ∃ i, x i = 1 := by
  by_contra! hn
  refine ((pi_norm_lt_iff one_pos).mpr fun i => ?_).ne hx
  rw [Real.norm_of_nonneg (hp i)]
  exact ((Real.le_norm_self _).trans ((norm_le_pi_norm x i).trans hx.le)).lt_of_ne (hn i)

abbrev Shell (K : Complex V) (s : Finset V) := Cut (fan K s) (· = 1)

lemma totalPos (x : Shell K s) : 0 < ∑ v, x.val v :=
  have ⟨i, hi⟩ := hit x.2.1.1 x.2.2
  sum_pos' (fun v _ => x.2.1.1 v) ⟨i, mem_univ _, by simp [hi]⟩

lemma ne0 (x : Realization K s) : x.val ≠ 0 := fun h => by simpa [h] using x.2.2

/-- Switch from max-one to sum-one coordinates along rays. -/
def sec (K : Complex V) (s : Finset V) : Shell K s ≃ₜ Realization K s where
  toFun x := ⟨(∑ v, x.val v)⁻¹ • x.val, scale x.2.1 (inv_nonneg.mpr (totalPos x).le), by
    simp [← mul_sum, (totalPos x).ne']⟩
  invFun x := ⟨normalize x.val, scale x.2.1 (by positivity), norm_normalize (ne0 x)⟩
  left_inv x := Subtype.ext <| (normalize_smul_of_pos (inv_pos.mpr (totalPos x)) _).trans
    (normalize_eq_self_of_norm_eq_one x.2.2)
  right_inv x := Subtype.ext <| by simp [NormedSpace.normalize, ← mul_sum, x.2.2, ne0 x]
  continuous_toFun := ((Continuous.inv₀ (by fun_prop) fun x => (totalPos x).ne').smul
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ne0 x)).smul
    continuous_subtype_val).subtype_mk _

def assembled (p : Pieces K) : Shell K ∅ := ⟨label K p, by
  obtain ⟨t, ht, ho⟩ := p.2.2.1.2.2
  refine ⟨fun v => ?_, by simp, t, empty_subset _, fun v hv => ?_⟩
  · unfold label; split
    exacts [zero_le_one, p.2.2.1.1 v]
  · simp [label, show v ∉ p.1.val from fun h => hv (ht h), ho v hv], by
  obtain ⟨i, hi⟩ := K.inhabitedFace _ p.1.2
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v => ?_)
    (by simpa [label, hi] using norm_le_pi_norm (label K p) i)
  unfold label; split
  exacts [norm_one.le, (norm_le_pi_norm p.2.val v).trans p.2.2.2]⟩

/-- All indices contained in the set of saturated coordinates represent this point. -/
lemma represent (x : Shell K ∅) (a : Face K) (ha : ∀ i ∈ a.val, x.val i = 1) :
    ∃ y : Block K a, label K ⟨a, y⟩ = x.val := by
  obtain ⟨t, _, ho⟩ := x.2.1.2.2
  refine ⟨⟨(a.val : Set V)ᶜ.indicator x.val,
    ⟨Set.indicator_nonneg fun v _ => x.2.1.1 v, fun v hv => by simp [hv], t,
      fun i hi => by_contra fun hn => zero_ne_one ((ho i hn).symm.trans (ha i hi)),
      fun v hv => by simp [ho v hv]⟩,
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (norm_indicator_le_norm_self _ _).trans ((norm_le_pi_norm _ i).trans x.2.2.le)⟩,
    funext fun i => ?_⟩
  by_cases hi : i ∈ a.val <;> simp [label, hi, ha]

/-- The saturated coordinates. -/
def sat (x : Shell K ∅) : Face K := ⟨univ.filter (x.val · = 1), by
  obtain ⟨i, hi⟩ := hit x.2.1.1 x.2.2
  obtain ⟨t, _, ho⟩ := x.2.1.2.2
  exact K.down _ t.2 _ ⟨i, by simpa⟩ fun j hj =>
    by_contra fun hn => zero_ne_one ((ho j hn).symm.trans (by simpa using hj))⟩

def glue (K : Complex V) : Dual K ≃ₜ Shell K ∅ :=
  let f : Dual K → Shell K ∅ := Quotient.lift assembled fun _ _ h => Subtype.ext h
  have hf : f.Bijective :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound (congrArg Subtype.val h),
      fun x =>
        have ⟨y, hy⟩ := represent x (sat x) fun i hi => (mem_filter_univ i).mp hi
        ⟨attach K _ y, Subtype.ext hy⟩⟩
  have hc : Continuous (assembled (K := K)) := by
    refine (continuous_sigma fun a => continuous_pi fun i => ?_).subtype_mk _
    simp only [label]; split
    exacts [continuous_const, (continuous_apply i).comp continuous_subtype_val]
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) (hc.quotient_lift _)

def apex (a : Face K) : Block K a := ⟨0, ⟨by simp, by simp, a, Subset.rfl, by simp⟩, by simp⟩

lemma incidence (K : Complex V) :
    ∃ stratum : Dual K → Face K, Function.Surjective stratum ∧
      ∀ (q : Dual K) (a : Face K), q ∈ Set.range (attach K a) ↔ a.val ⊆ (stratum q).val := by
  refine ⟨fun q => sat (glue K q), fun a => ⟨attach K a (apex a), Subtype.ext ?_⟩,
    fun q a => ⟨?_, fun ha => ?_⟩⟩
  · change univ.filter (label K ⟨a, apex a⟩ · = 1) = a.val
    ext i
    by_cases hi : i ∈ a.val <;> simp [label, apex, hi]
  · rintro ⟨x, rfl⟩ i hi
    exact (mem_filter_univ i).mpr (if_pos hi)
  · obtain ⟨x, hx⟩ := represent (glue K q) a fun i hi => (mem_filter_univ i).mp (ha hi)
    exact ⟨x, (glue K).injective (Subtype.ext hx)⟩

lemma boundary (a : Face K) (x : Block K a) :
    ‖x.val‖ = 1 ↔
      ∃ b : Face K, a.val ⊂ b.val ∧ ∃ y : Block K b, attach K a x = attach K b y := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hit x.2.1.1 hx
    have hn : i ∉ a.val := fun h => zero_ne_one ((x.2.1.2.1 i h).symm.trans hi)
    obtain ⟨t, ht, ho⟩ := x.2.1.2.2
    have hi' : i ∈ t.val := by_contra fun h => zero_ne_one ((ho i h).symm.trans hi)
    let b : Face K := ⟨insert i a.val, K.down _ t.2 _ (insert_nonempty ..) (insert_subset hi' ht)⟩
    obtain ⟨y, hy⟩ := represent (assembled ⟨a, x⟩) b <| (forall_mem_insert ..).mpr
      ⟨(if_neg hn).trans hi, fun _ h => if_pos h⟩
    exact ⟨b, ssubset_insert hn, y, Quotient.sound hy.symm⟩
  · rintro ⟨b, hb, y, hy⟩
    obtain ⟨i, hi, hn⟩ := exists_of_ssubset hb
    have h : x.val i = 1 :=
      (if_neg hn).symm.trans ((congrFun (Quotient.exact hy) i).trans (if_pos hi))
    exact le_antisymm x.2.2 (by simpa [h] using norm_le_pi_norm x.val i)

lemma attach_inj (a : Face K) : Function.Injective (attach K a) :=
  fun x y h => Subtype.ext <| funext fun i => by
    by_cases hi : i ∈ a.val
    · rw [x.2.1.2.1 i hi, y.2.1.2.1 i hi]
    · simpa [label, hi] using congrFun (Quotient.exact h) i

lemma diffSign {m n : ℕ} (h : n ≤ m) : (-1 : ℤ) ^ (m - n) = (-1) ^ m * (-1) ^ n := by
  rw [← pow_add]; exact neg_one_pow_congr (by rw [Nat.even_sub h, Nat.even_add])

/-- Group the open cubes by their upper face and apply Boolean cancellation. -/
lemma count_eq (K : Complex V) : (∑ s ∈ K.faces, contribution K s) = euler K := by
  unfold contribution euler
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hp := K.inhabitedFace t ht
  rw [← sum_filter, show K.faces.filter (· ⊆ t) = t.powerset.erase ∅ by
    ext s
    simp only [mem_filter, mem_erase, mem_powerset, ← nonempty_iff_ne_empty]
    exact ⟨fun h => ⟨K.inhabitedFace _ h.1, h.2⟩, fun h => ⟨K.down _ ht _ h.1 h.2, h.2⟩⟩,
    sum_congr rfl fun s hs => diffSign (card_le_card (mem_powerset.mp (mem_of_mem_erase hs))),
    ← mul_sum, sum_erase_eq_sub (empty_mem_powerset t),
    sum_powerset_neg_one_pow_card_of_nonempty hp, diffSign (card_pos.mpr hp)]
  simp

lemma obstruction (K : Complex V) (hd : ∀ t ∈ K.faces, t.card ≤ 4) (hn : euler K ≠ 0) :
    ∃ s ∈ K.faces, contribution K s ≠ (-1 : ℤ) ^ (4 - s.card) := by
  by_contra! h
  have he : ∑ s ∈ K.faces, contribution K s = -euler K := by
    rw [euler, ← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [h s hs, diffSign (hd s hs), diffSign (card_pos.mpr (K.inhabitedFace _ hs))]
    ring
  rw [count_eq] at he
  omega

lemma regular (a : Face K) (n : ℕ)
    (h : Nonempty (Realization K a.val ≃ₜ Metric.sphere (0 : E n) 1)) :
    RegularBlock K a n := by
  obtain ⟨h⟩ := h
  have hC : Conic (fan K a.val) := fun _ hx _ => scale hx
  have hD : Conic (Set.univ : Set (E n)) := fun _ _ _ _ => trivial
  let e : Shell K a.val ≃ₜ Cut (Set.univ : Set (E n)) (· = 1) :=
    (sec K a.val).trans (h.trans ((Homeomorph.refl _).subtype fun _ => by simp))
  exact ⟨attach_inj a, continuous_quotient_mk'.comp continuous_sigmaMk,
    (coneHomeo hC hD (apex a).2.1 trivial e).trans ((Homeomorph.refl _).subtype fun _ => by simp),
    fun x => (Eq.congr_left (half_spec hC hD trivial e x.2.1).1).trans (boundary a x)⟩

lemma link_of_regular (a : Face K) (n : ℕ) (h : RegularBlock K a n) :
    Nonempty (Realization K a.val ≃ₜ Metric.sphere (0 : E n) 1) := by
  obtain ⟨_, _, e, he⟩ := h
  have H (x : Block K a) : ‖(e x).val‖ = 1 ↔ ‖x.val‖ = 1 := (he x).trans (boundary a x).symm
  exact ⟨(sec K a.val).symm.trans
    { toFun := fun x => ⟨(e ⟨x.val, x.2.1, x.2.2.le⟩).val,
        mem_sphere_zero_iff_norm.mpr ((H _).mpr x.2.2)⟩
      invFun := fun y => ⟨(e.symm ⟨y.val, Metric.sphere_subset_closedBall y.2⟩).val,
        (e.symm _).2.1, (H _).mp (by simp)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

end
end OMA.S_mo_429060_c2

open OMA.S_mo_429060_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_429060_c2.main := by
  intro V _ _ K
  exact ⟨⟨(glue K).trans (sec K ∅), fun _ _ _ => (div_eq_inv_mul _ _).symm⟩, incidence K,
    fun a n => ⟨regular a n, link_of_regular a n⟩, count_eq K, obstruction K⟩
