import OMAStatements.S_mo_309419_c2

open Matrix Filter Topology OMA.S_mo_309419_c2
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace Congruence

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
private lemma inj {H : V →L[ℝ] V} (h : IsUnit H) : Function.Injective H := by
  intro x y hxy
  have e (v : V) : Ring.inverse H (H v) = v := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel H h, one_apply_eq_self]
  exact (e x).symm.trans ((congrArg (fun a => Ring.inverse H a) hxy).trans (e y))

set_option maxHeartbeats 1000000 in
/-- Transport a kernel vector continuously along a constant-nullity stratum. -/
private lemma transport (T : V →ₗ[ℝ] V) (v : V) (hv : T v = 0)
    (U : Set V) (hu : U ∈ 𝓝 v) :
    ∀ᶠ L : V →L[ℝ] V in 𝓝 T.toContinuousLinearMap,
      Module.finrank ℝ (LinearMap.ker L.toLinearMap) = Module.finrank ℝ (LinearMap.ker T) →
      ∃ w ∈ U, L w = 0 := by
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨G, hG⟩ := g.exists_extend
  have hgt (x : V) : T (G (T x)) = T x := by
    change T ((G.comp T.range.subtype) (T.rangeRestrict x)) = _
    rw [hG]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (T.rangeRestrict x))
  let H := fun L : V →L[ℝ] V => 1 + G.toContinuousLinearMap * (L - T.toContinuousLinearMap)
  have hc : Continuous H := by unfold H; fun_prop
  have h1 : H T.toContinuousLinearMap = 1 := by simp [H]
  have hi : ContinuousAt (fun L => Ring.inverse (H L)) T.toContinuousLinearMap := by
    refine ContinuousAt.comp (f := H) (g := Ring.inverse) (x := T.toContinuousLinearMap) ?_ hc.continuousAt
    rw [h1]
    exact NormedRing.inverse_continuousAt (1 : (V →L[ℝ] V)ˣ)
  have hw : ∀ᶠ L in 𝓝 T.toContinuousLinearMap, Ring.inverse (H L) v ∈ U := by
    apply (hi.clm_apply continuousAt_const).preimage_mem_nhds
    simpa [h1] using hu
  have he : ∀ᶠ L in 𝓝 T.toContinuousLinearMap, IsUnit (H L) :=
    hc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp [h1]))
  filter_upwards [hw, he] with L hw he
  intro hd
  have hle : (LinearMap.ker L.toLinearMap).map (H L).toLinearMap ≤ LinearMap.ker T := by
    rintro _ ⟨x, hx, rfl⟩
    change L x = 0 at hx
    change T (x + G (L x - T x)) = 0
    simp [hx, hgt]
  have eq := Submodule.eq_of_le_of_finrank_eq hle
    (((LinearMap.ker L.toLinearMap).equivMapOfInjective (H L).toLinearMap (inj he)).finrank_eq.symm.trans hd)
  obtain ⟨x, hx, ex⟩ := (show v ∈ (LinearMap.ker L.toLinearMap).map (H L).toLinearMap from
    eq.symm ▸ (show v ∈ LinearMap.ker T from hv))
  refine ⟨x, ?_, hx⟩
  change H L x = v at ex
  rwa [← ex, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ he,
    one_apply_eq_self] at hw
end

variable {n : ℕ}

private def syl (U : Mat n) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun X => U * X + X * Uᵀ
    map_add' := by intros; simp [mul_add, add_mul]; abel
    map_smul' := by intros; simp [smul_add] }

private lemma nearUnit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a : V →L[ℝ] V}
    (ha : IsUnit a) : ∀ᶠ b in 𝓝 a, IsUnit b := Units.isOpen.mem_nhds ha

set_option maxHeartbeats 1000000 in
private lemma roots :
    ∀ᶠ S : Mat n in 𝓝 1, ∃ U : Mat n, IsUnit U ∧ U * U = S ∧ Function.Injective (syl U) := by
  have hd := (hasStrictFDerivAt_id (𝕜 := ℝ) (1 : Mat n)).mul'
    (hasStrictFDerivAt_id (𝕜 := ℝ) (1 : Mat n))
  have hm : Filter.map (fun X : Mat n => X * X) (𝓝 1) = 𝓝 1 := by
    have h := hd.map_nhds_eq_of_surj (by
      apply LinearMap.range_eq_top.mpr
      intro y
      refine ⟨(2 : ℝ)⁻¹ • y, ?_⟩
      change 1 * ((2 : ℝ)⁻¹ • y) + ((2 : ℝ)⁻¹ • y) * 1 = y
      rw [one_mul, mul_one, ← add_smul]
      norm_num)
    simpa [Pi.mul_def] using! h
  have hc : Continuous (syl (n := n)) := by
    apply continuous_clm_apply.mpr
    intro X
    change Continuous (fun U : Mat n => U * X + X * Uᵀ)
    fun_prop
  have hs : IsUnit (syl (1 : Mat n)) := by
    have e : syl (1 : Mat n) = 1 + 1 := by
      ext X : 1
      change 1 * X + X * (1 : Mat n)ᵀ = X + X
      simp
    rw [e]
    simpa only [map_add, map_one, ← one_add_one_eq_two] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map
      (algebraMap ℝ (Mat n →L[ℝ] Mat n))
  have hj : ∀ᶠ X in 𝓝 (1 : Mat n), IsUnit (syl X) := by
    apply (hc.tendsto 1).eventually
    exact nearUnit (V := Mat n) (a := syl 1) hs
  rw [← hm, eventually_map]
  filter_upwards [Units.isOpen.mem_nhds (isUnit_one (M := Mat n)),
    hj] with U hu hj
  exact ⟨U, hu, rfl, inj hj⟩

set_option maxHeartbeats 1000000 in
private lemma correct {A C X : Mat n} (u : (Mat n)ˣ)
    (hi : Function.Injective (syl (u : Mat n)))
    (h : Xᵀ * A * X = (u : Mat n) * u * C)
    (hs : (Aᵀ = A ∧ Cᵀ = C) ∨ (Aᵀ = -A ∧ Cᵀ = -C)) :
    (X * (↑u⁻¹ : Mat n)ᵀ)ᵀ * A * (X * (↑u⁻¹ : Mat n)ᵀ) = C := by
  have he : (u : Mat n) * u * C = C * ((u : Mat n)ᵀ * (u : Mat n)ᵀ) := by
    have ht := congrArg Matrix.transpose h
    rcases hs with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
      simp only [transpose_mul, transpose_transpose, ha, hc, mul_neg, neg_mul,
        neg_inj, ← mul_assoc] at ht ⊢ <;> exact h.symm.trans ht
  have hc : (u : Mat n) * C = C * (u : Mat n)ᵀ := by
    apply hi
    change (u : Mat n) * (↑u * C) + ↑u * C * (↑u : Mat n)ᵀ =
      ↑u * (C * (↑u : Mat n)ᵀ) + C * (↑u : Mat n)ᵀ * (↑u : Mat n)ᵀ
    rw [← mul_assoc, he, mul_assoc (↑u : Mat n) C, mul_assoc C, add_comm]
  have ht : (u : Mat n)ᵀ * (↑u⁻¹ : Mat n)ᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  rw [transpose_mul, transpose_transpose, mul_assoc _ Xᵀ, mul_assoc,
    ← mul_assoc (Xᵀ * A), h, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.inv_mul,
    one_mul, hc, mul_assoc, ht, mul_one]

set_option maxHeartbeats 1000000 in
private lemma localCong (C E : Mat n) (hc : Cᵀ = C) (he : Eᵀ = -E) :
    ∀ᶠ Z : Mat n × Mat n in 𝓝 (C,E),
      Z.1ᵀ = Z.1 → Z.2ᵀ = -Z.2 →
      nullity Z.1 Z.2 C E = nullity C E C E →
      ∃ P : Mat n, IsUnit P ∧ Pᵀ * Z.1 * P = C ∧ Pᵀ * Z.2 * P = E := by
  let U : Set (Mat n × Mat n) := {z | IsUnit z.1 ∧
    ∃ R : Mat n, IsUnit R ∧ R * R = z.1ᵀ * z.2 ∧ Function.Injective (syl R)}
  have hu : U ∈ 𝓝 (1,1) := by
    have ht : Tendsto (fun z : Mat n × Mat n => z.1ᵀ * z.2) (𝓝 (1,1)) (𝓝 1) :=
      (show Continuous (fun z : Mat n × Mat n => z.1ᵀ * z.2) by fun_prop).tendsto' _ _ (by simp)
    have hf : ∀ᶠ z : Mat n × Mat n in 𝓝 (1,1), IsUnit z.1 :=
      (continuous_fst.tendsto ((1 : Mat n),(1 : Mat n))).eventually
        (show ∀ᶠ X : Mat n in 𝓝 1, IsUnit X from Units.isOpen.mem_nhds isUnit_one)
    exact hf.and (ht.eventually roots)
  have h := transport (pencilMap C E C E) (1,1) (by simp [pencilMap]) U hu
  have hcont : Continuous (fun Z : Mat n × Mat n =>
      (pencilMap Z.1 Z.2 C E).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro z
    change Continuous (fun Z : Mat n × Mat n => (Z.1 * z.1 - z.2 * C, Z.2 * z.1 - z.2 * E))
    fun_prop
  filter_upwards [(hcont.tendsto (C,E)).eventually h] with Z hz
  intro ha hb hd
  obtain ⟨⟨X,Y⟩, ⟨hx, R, ⟨u,rfl⟩, hr, hi⟩, hxy⟩ := hz hd
  change (Z.1 * X - Y * C, Z.2 * X - Y * E) = (0,0) at hxy
  obtain ⟨h1,h2⟩ := Prod.mk.inj hxy
  change (u : Mat n) * u = Xᵀ * Y at hr
  refine ⟨X * (↑u⁻¹ : Mat n)ᵀ, IsUnit.mul hx ((isUnit_transpose _).mpr u⁻¹.isUnit),
    correct u hi ?_ (.inl ⟨ha,hc⟩), correct u hi ?_ (.inr ⟨hb,he⟩)⟩
  · rw [mul_assoc, sub_eq_zero.mp h1, hr, mul_assoc]
  · rw [mul_assoc, sub_eq_zero.mp h2, hr, mul_assoc]

private lemma gram (A X Y : Mat n) :
    (X * Y)ᵀ * A * (X * Y) = Yᵀ * (Xᵀ * A * X) * Y := by
  simp only [transpose_mul, mul_assoc]

set_option maxHeartbeats 1000000 in
private lemma invariant (A B C E : Mat n) (p : (Mat n)ˣ) :
    bounds ((p : Mat n)ᵀ * A * (↑p : Mat n)) ((p : Mat n)ᵀ * B * (↑p : Mat n)) = bounds A B ∧
    nullity ((p : Mat n)ᵀ * A * (↑p : Mat n)) ((p : Mat n)ᵀ * B * (↑p : Mat n)) C E = nullity A B C E := by
  constructor
  · ext t
    constructor
    · intro h X
      have ht := h ((↑p⁻¹ : Mat n) * X)
      rw [← gram A p, ← gram B p, ← mul_assoc (↑p : Mat n), Units.mul_inv, one_mul] at ht
      exact ht
    · intro h X
      simpa only [gram A p X, gram B p X] using h ((↑p : Mat n) * X)
  · let e : (Mat n × Mat n) ≃ₗ[ℝ] (Mat n × Mat n) :=
      { toFun := fun z => (↑p * z.1, (↑p⁻¹ : Mat n)ᵀ * z.2)
        invFun := fun z => (↑p⁻¹ * z.1, (↑p : Mat n)ᵀ * z.2)
        map_add' := by intros; simp [mul_add]
        map_smul' := by intros; simp
        left_inv := by intro z; simp [← mul_assoc, ← transpose_mul]
        right_inv := by intro z; simp [← mul_assoc, ← transpose_mul] }
    let K := LinearMap.ker (pencilMap ((p : Mat n)ᵀ * A * (↑p : Mat n)) ((p : Mat n)ᵀ * B * (↑p : Mat n)) C E)
    have equiv (F G X Y : Mat n) :
        (↑p : Mat n)ᵀ * F * (↑p : Mat n) * X - Y * G = 0 ↔
          F * (↑p * X) - (↑p⁻¹ : Mat n)ᵀ * Y * G = 0 := by
      rw [sub_eq_zero, sub_eq_zero, ← ((isUnit_transpose _).mpr p.isUnit).mul_right_inj
        (b := F * (↑p * X)), ← mul_assoc _ _ G, ← mul_assoc _ _ Y, ← transpose_mul, Units.inv_mul, transpose_one,
        one_mul]
      simp only [mul_assoc]
    have ek : K.map e.toLinearMap = LinearMap.ker (pencilMap A B C E) := by
      ext z
      obtain ⟨w,rfl⟩ := e.surjective z
      have em : e w ∈ K.map e.toLinearMap ↔ w ∈ K := by
        constructor
        · rintro ⟨x,hx,he⟩
          exact e.injective he ▸ hx
        · exact fun hw => ⟨w,hw,rfl⟩
      rw [em]
      simp only [K, LinearMap.mem_ker, pencilMap, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.mk_eq_zero, equiv, e, LinearEquiv.coe_mk]
    unfold nullity
    rw [← ek]
    exact (e.finrank_map_eq K).symm

set_option maxHeartbeats 1000000 in
private lemma approxGram {A B C E : Mat n} (h : bounds A B = bounds C E)
    (U : Set (Mat n × Mat n)) (hu : U ∈ 𝓝 (C,E)) :
    ∃ p : (Mat n)ˣ, ((↑p : Mat n)ᵀ * A * (↑p : Mat n), (↑p : Mat n)ᵀ * B * (↑p : Mat n)) ∈ U := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hu
  have hn : (C,E,r^2) ∉ bounds A B := by
    rw [h]
    intro hb
    have := hb 1
    simp at this
    nlinarith
  change ¬∀ X : Mat n, r^2 ≤ ‖Xᵀ * A * X - C‖ ^ 2 + ‖Xᵀ * B * X - E‖ ^ 2 at hn
  obtain ⟨X,hx⟩ := not_forall.mp hn
  have hd : (Xᵀ * A * X, Xᵀ * B * X) ∈ Metric.ball (C,E) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    dsimp
    constructor <;> nlinarith [sq_nonneg ‖Xᵀ * A * X - C‖, sq_nonneg ‖Xᵀ * B * X - E‖]
  let f := fun t : ℝ => algebraMap ℝ (Mat n) t - (-X)
  have hc : Continuous f := by simp only [f, Algebra.algebraMap_eq_smul_one]; fun_prop
  have ht : Tendsto (fun t => ((f t)ᵀ * A * f t, (f t)ᵀ * B * f t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Xᵀ * A * X, Xᵀ * B * X)) :=
    ((show Continuous (fun t => ((f t)ᵀ * A * f t, (f t)ᵀ * B * f t)) by fun_prop).tendsto'
      0 _ (by simp [f])).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∉ spectrum ℝ (-X) :=
    nhdsNE_le_cofinite _ (by
      change ((spectrum ℝ (-X))ᶜ)ᶜ.Finite
      rw [compl_compl]
      exact Matrix.finite_spectrum (-X))
  obtain ⟨t,ht1,ht2⟩ := (hs.and (ht.eventually (Metric.isOpen_ball.mem_nhds hd))).exists
  have hi : IsUnit (f t) := not_not.mp (spectrum.mem_iff.not.mp ht1)
  exact ⟨hi.unit, hball ht2⟩

set_option maxHeartbeats 1000000 in
private theorem criterion {A B C E : Mat n} (ha : Aᵀ = A) (hb : Bᵀ = -B)
    (hc : Cᵀ = C) (he : Eᵀ = -E) :
    (∃ P : Mat n, IsUnit P ∧ Pᵀ * A * P = C ∧ Pᵀ * B * P = E) ↔
      bounds A B = bounds C E ∧ nullity A B C E = nullity C E C E := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl, rfl⟩
    exact ⟨(invariant A B A B p).1.symm, (invariant A B _ _ p).2.symm⟩
  · rintro ⟨h,hd⟩
    obtain ⟨p,hp⟩ := approxGram h _ (localCong C E hc he)
    have h1 : ((↑p : Mat n)ᵀ * A * (↑p : Mat n))ᵀ = (↑p : Mat n)ᵀ * A * (↑p : Mat n) := by
      simp only [transpose_mul, transpose_transpose, ha, mul_assoc]
    have h2 : ((↑p : Mat n)ᵀ * B * (↑p : Mat n))ᵀ = -((↑p : Mat n)ᵀ * B * (↑p : Mat n)) := by
      simp only [transpose_mul, transpose_transpose, hb, mul_assoc, mul_neg, neg_mul]
    have hex : ∃ Q : Mat n, IsUnit Q ∧
        Qᵀ * ((↑p : Mat n)ᵀ * A * (↑p : Mat n)) * Q = C ∧
        Qᵀ * ((↑p : Mat n)ᵀ * B * (↑p : Mat n)) * Q = E :=
      hp h1 h2 ((invariant A B C E p).2.trans hd)
    obtain ⟨Q,hq,hc',he'⟩ := hex
    refine ⟨(↑p : Mat n) * Q, IsUnit.mul p.isUnit hq, ?_, ?_⟩
    · rw [gram, hc']
    · rw [gram, he']
end Congruence

theorem OMA.solution : type_of% @OMA.S_mo_309419_c2.main := by
  intro n A B hA hB p q m _ _ _
  refine Congruence.criterion ?_ hB ?_ ?_
  · simpa [Matrix.IsHermitian] using hA
  · simp [D]
  · simp [OMA.S_mo_309419_c2.J, transpose_sub, neg_sub]
