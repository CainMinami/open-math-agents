import OMAStatements.S_mo_403540_c2

open OMA.S_mo_403540_c2
open scoped CStarAlgebra Ring
open Filter Topology

namespace ProjectionComparison

variable {B : Type} [CStarAlgebra B]

lemma conj_one (p : B) : conjBy (1 : unitary B) p = p := by
  simp [conjBy]

lemma conj_mul (u v : unitary B) (p : B) :
    conjBy (u * v) p = conjBy u (conjBy v p) := by
  simp [conjBy, mul_assoc]

lemma conj_proj (u : unitary B) {p : B} (hp : IsStarProjection p) :
    IsStarProjection (conjBy u p) := by
  obtain ⟨hi, hs⟩ := isStarProjection_iff'.mp hp
  rw [isStarProjection_iff', conjBy]
  constructor
  · rw [mul_assoc, ← mul_assoc (star (u : B)), ← mul_assoc (star (u : B)),
      Unitary.coe_star_mul_self, one_mul, ← mul_assoc, mul_assoc (u : B), hi]
  · simp [hs, mul_assoc]

lemma conj_fixed (u : unitary B) (p : B) :
    conjBy u p = p ↔ Commute (u : B) p := by
  rw [conjBy, commute_iff_eq]
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (· * (u : B)) h
  · intro h
    rw [h, mul_assoc, Unitary.mul_star_self_of_mem u.prop, mul_one]

def Moves (p q : B) : Prop :=
  ∃ u : unitary B, Joined 1 u ∧ conjBy u p = q

lemma Moves.refl (p : B) : Moves p p := ⟨1, Joined.refl _, conj_one p⟩

lemma Moves.trans {p q r : B} (h : Moves p q) (k : Moves q r) : Moves p r := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := k
  exact ⟨v * u, by simpa only [one_mul] using hv.mul hu, conj_mul v u p⟩

lemma Moves.symm {p q : B} (h : Moves p q) : Moves q p := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u⁻¹, by simpa using hu.inv, by rw [← conj_mul, inv_mul_cancel, conj_one]⟩

/- The polar factor of an invertible intertwiner still intertwines. -/
lemma polar_moves [PartialOrder B] [StarOrderedRing B] {p q z : B} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hz : IsUnit z) (hb : IsUnit (CFC.abs z)) (hi : z * p = q * z)
    (hd : ‖z * (CFC.abs z)⁻¹ʳ - 1‖ < 2) : Moves p q := by
  let b := CFC.abs z
  let w := z * b⁻¹ʳ
  have hwb : w * b = z := Ring.inverse_mul_cancel_right b z hb
  have hsb : star b = b := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg z)).star_eq
  have hw : w ∈ unitary B := by
    apply (hz.mul hb.ringInverse).mem_unitary_of_star_mul_self
    change star w * w = 1
    apply hb.mul_left_inj.mp
    apply hb.mul_right_inj.mp
    change b * (star w * w * b) = b * (1 * b)
    calc
      _ = star (w * b) * (w * b) := by rw [star_mul w b, hsb]; simp only [mul_assoc]
      _ = _ := by rw [hwb, one_mul]; exact (CFC.abs_mul_abs z).symm
  have hi' : p * star z = star z * q := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
      using congrArg star hi
  have hc : Commute (star z * z) p := by
    rw [commute_iff_eq, mul_assoc, hi, ← mul_assoc p, hi', mul_assoc]
  have hbp : Commute b p := hc.cfcₙ_nnreal NNReal.sqrt
  have hwq : w * p = q * w := by
    apply hb.mul_left_inj.mp
    change w * p * b = q * w * b
    rw [mul_assoc, ← hbp.eq, ← mul_assoc, hwb, mul_assoc, hwb, hi]
  refine ⟨⟨w, hw⟩, Unitary.joined _ _ hd, ?_⟩
  change w * p * star w = q
  rw [hwq, mul_assoc, Unitary.mul_star_self_of_mem hw, mul_one]

lemma near_moves {p : B} (hp : IsStarProjection p) :
    ∀ᶠ q in 𝓝 p, IsStarProjection q → Moves p q := by
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  let z : B → B := fun q => q * p + (1 - q) * (1 - p)
  have hpp : p * p = p := hp.isIdempotentElem
  have hz : z p = 1 := by
    dsimp [z]
    rw [hpp, show (1 - p) * (1 - p) = 1 - p from hp.one_sub.isIdempotentElem,
      add_sub_cancel]
  have ht : Tendsto z (𝓝 p) (𝓝 1) := (show Continuous z by unfold z; fun_prop).tendsto' _ _ hz
  have ha : Tendsto (fun q => CFC.abs (z q)) (𝓝 p) (𝓝 1) :=
    (CFC.continuous_abs.tendsto' (1 : B) 1 CFC.abs_one).comp ht
  have hinv : Tendsto Ring.inverse (𝓝 (1 : B)) (𝓝 1) := by
    simpa only [Units.val_one, Ring.inverse_one] using
      (NormedRing.inverse_continuousAt (1 : Bˣ)).tendsto
  have hw : Tendsto (fun q => z q * (CFC.abs (z q))⁻¹ʳ) (𝓝 p) (𝓝 1) := by
    simpa only [one_mul, Function.comp_def] using ht.mul (hinv.comp ha)
  have ho : ∀ᶠ x : B in 𝓝 1, IsUnit x := Units.isOpen.mem_nhds isUnit_one
  filter_upwards [ht.eventually ho, ha.eventually ho,
    hw.eventually (Metric.ball_mem_nhds (1 : B) (show (0 : ℝ) < 2 by norm_num))]
      with q hqz hqa hqd
  intro hq
  apply polar_moves hp hq hqz hqa _ (mem_ball_iff_norm.mp hqd)
  have hqq : q * q = q := hq.isIdempotentElem
  dsimp [z]
  rw [add_mul, mul_assoc q, hpp, mul_assoc, sub_mul 1 p p, one_mul, hpp,
    sub_self, mul_zero, add_zero, mul_add, ← mul_assoc q q, hqq, ← mul_assoc q (1 - q),
    mul_sub q 1 q, mul_one, hqq, sub_self, zero_mul, add_zero]

/- Along a projection path the orbit under the identity component is clopen. -/
lemma path_moves {s : Set B} (hs : ∀ x ∈ s, IsStarProjection x)
    {p q : B} (h : JoinedIn s p q) : Moves p q := by
  obtain ⟨γ, hγ⟩ := h
  let S := {t : unitInterval | Moves p (γ t)}
  have he (t : unitInterval) : ∀ᶠ r in 𝓝 t, Moves (γ t) (γ r) := by
    filter_upwards [(γ.continuous.tendsto t).eventually (near_moves (hs _ (hγ t)))]
      with r hr using hr (hs _ (hγ r))
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
      filter_upwards [he t] with r hr using fun hpr => ht (Moves.trans hpr hr.symm)
    · refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
      filter_upwards [he t] with r hr using Moves.trans ht hr
  have h0 : (0 : unitInterval) ∈ S := by
    change Moves p (γ 0)
    rw [γ.source]
    exact Moves.refl p
  have h1 : (1 : unitInterval) ∈ S := (hc.eq_univ ⟨0, h0⟩).symm ▸ Set.mem_univ _
  change Moves p (γ 1) at h1
  rwa [γ.target] at h1

lemma orbit_closed {p q : B} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    UnitaryEq p q ↔ q ∈ closure (Set.range fun u : unitary B => conjBy u p) := by
  constructor
  · exact fun h => subset_closure h
  · intro h
    obtain ⟨r, ⟨u, rfl⟩, hr⟩ :=
      ((mem_closure_iff_frequently.mp h).and_eventually (near_moves hq)).exists
    obtain ⟨v, _, hv⟩ := (hr (conj_proj u hp)).symm
    exact ⟨v * u, (conj_mul v u p).trans hv⟩

variable {A : Type} [NonUnitalCStarAlgebra A]

lemma conj_mem (u : unitary A⁺¹) {p : A⁺¹} (hp : p ∈ projections A) :
    conjBy u p ∈ projections A :=
  ⟨by simp [conjBy, hp.1], conj_proj u hp.2⟩

lemma homotopy_criterion (A : Type) [NonUnitalCStarAlgebra A] :
    (∀ p ∈ projections A, ∀ q ∈ projections A,
        UnitaryEq p q ↔ JoinedIn (projections A) p q) ↔
      (∀ p ∈ projections A, ∀ u : unitary A⁺¹,
        ∃ w : unitary A⁺¹, Joined u w ∧ Commute (w : A⁺¹) p) := by
  constructor
  · intro h p hp u
    have hj := (h p hp _ (conj_mem u hp)).mp ⟨u, rfl⟩
    obtain ⟨v, hv, hvp⟩ := path_moves (fun _ hx => hx.2) hj
    refine ⟨v⁻¹ * u, by simpa only [inv_one, one_mul] using hv.inv.mul (Joined.refl u),
      (conj_fixed _ _).mp ?_⟩
    rw [conj_mul, ← hvp, ← conj_mul, inv_mul_cancel, conj_one]
  · intro h p hp q hq
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw, hwp⟩ := h p hp u
      have hc : Continuous (fun v : unitary A⁺¹ => conjBy v p) := by
        unfold conjBy
        fun_prop
      have hj := (joinedIn_univ.mpr hw.symm).map hc
      have hm : JoinedIn (projections A) (conjBy w p) (conjBy u p) := by
        apply hj.mono
        rintro _ ⟨v, _, rfl⟩
        exact conj_mem v hp
      rwa [(conj_fixed _ _).mpr hwp] at hm
    · intro hj
      obtain ⟨u, _, hu⟩ := path_moves (fun _ hx => hx.2) hj
      exact ⟨u, hu⟩

lemma restrict_unitary (u : unitary B) {p : B} (hp : IsStarProjection p) :
    star ((u : B) * p) * ((u : B) * p) = p ∧
      (u : B) * p * star ((u : B) * p) = conjBy u p := by
  obtain ⟨hi, hs⟩ := isStarProjection_iff'.mp hp
  rw [star_mul, hs]
  constructor
  · rw [mul_assoc, ← mul_assoc (star (u : B)), Unitary.star_mul_self_of_mem u.prop, one_mul, hi]
  · rw [← mul_assoc, mul_assoc (u : B) p p, hi, conjBy]

lemma initial_proj {v : B} (hv : v * star v * v = v) : IsStarProjection (star v * v) := by
  rw [isStarProjection_iff']
  exact ⟨by rw [mul_assoc (star v), ← mul_assoc v, hv], by simp⟩

lemma support {v p : B} (hp : IsStarProjection p) (he : star v * v = p) : v * p = v := by
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [star_sub, star_mul, hp.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
    ← mul_assoc (p * star v), ← mul_assoc (star v), mul_assoc p (star v), he]
  simp only [show p * p = p from hp.isIdempotentElem, sub_self]

/- Fill the complementary corner with the given conjugating unitary. -/
lemma extend_by_complement {v : B} (hv : v * star v * v = v) (u : unitary B)
    (hu : conjBy u (star v * v) = v * star v) :
    ∃ w : unitary B, (w : B) * (star v * v) = v := by
  let p := star v * v
  let a : B := u
  have ha : star a * a = 1 := Unitary.star_mul_self_of_mem u.prop
  have ha' : a * star a = 1 := Unitary.mul_star_self_of_mem u.prop
  have hp : IsStarProjection p := initial_proj hv
  have hvp : v * p = v := by unfold p; rw [← mul_assoc, hv]
  have hpu : a * p * star a = v * star v := hu
  have hpa : a * p = v * star v * a := by rw [← hpu, mul_assoc, ha, mul_one]
  let b := a * (1 - p)
  have hb : star b * b = 1 - p ∧ b * star b = 1 - v * star v := by
    have h := restrict_unitary u hp.one_sub
    refine ⟨h.1, h.2.trans ?_⟩
    change a * (1 - p) * star a = _
    rw [mul_sub, mul_one, sub_mul, ha', hpu]
  have hbv : v * star b = 0 := by
    unfold b
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_sub, mul_one,
      hvp, sub_self, zero_mul]
  have hvb : star v * b = 0 := by
    unfold b
    rw [mul_sub, mul_one, hpa, mul_sub, ← mul_assoc (star v) (v * star v),
      show star v * (v * star v) = star v from by
        simpa only [star_mul, star_star] using congrArg star hv, sub_self]
  have h₁ : b * star v = 0 := by simpa using congrArg star hbv
  have h₂ : star b * v = 0 := by simpa using congrArg star hvb
  have hw : v + b ∈ unitary B := by
    rw [Unitary.mem_iff, star_add, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      hbv, hvb, h₁, h₂, hb.1, hb.2]
    simp [p]
  refine ⟨⟨v + b, hw⟩, ?_⟩
  change (v + b) * p = v
  rw [add_mul, hvp, show b * p = 0 by
    unfold b
    rw [mul_assoc, sub_mul, one_mul, show p * p = p from hp.isIdempotentElem,
      sub_self, mul_zero], add_zero]

lemma extension_criterion (A : Type) [NonUnitalCStarAlgebra A] :
    (∀ p ∈ projections A, ∀ q ∈ projections A, UnitaryEq p q ↔ MvN p q) ↔
      (∀ v : A⁺¹, v.fst = 0 → v * star v * v = v →
        ∃ u : unitary A⁺¹, (u : A⁺¹) * (star v * v) = v) := by
  constructor
  · intro h v h0 hv
    have hp : star v * v ∈ projections A := ⟨by simp [h0], initial_proj hv⟩
    have hq : v * star v ∈ projections A := by
      refine ⟨by simp [h0], ?_⟩
      rw [isStarProjection_iff']
      exact ⟨by rw [← mul_assoc, hv], by simp⟩
    obtain ⟨u, hu⟩ := (h _ hp _ hq).mpr ⟨v, h0, rfl, rfl⟩
    exact extend_by_complement hv u hu
  · intro h p hp q hq
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u : A⁺¹) * p, by simp [hp.1], restrict_unitary u hp.2⟩
    · rintro ⟨v, h0, he, rfl⟩
      have hv : v * star v * v = v := by rw [mul_assoc, he, support hp.2 he]
      obtain ⟨u, hu⟩ := h v h0 hv
      rw [he] at hu
      exact ⟨u, by rw [← (restrict_unitary u hp.2).2, hu]⟩

end ProjectionComparison

open ProjectionComparison

theorem OMA.solution : type_of% @OMA.S_mo_403540_c2.main := by
  intro A inst
  exact ⟨extension_criterion A, homotopy_criterion A, fun _ hp _ hq => orbit_closed hp.2 hq.2⟩
