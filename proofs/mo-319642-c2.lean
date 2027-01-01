import OMAStatements.S_mo_319642_c2

open OMA.S_mo_319642_c2
namespace CircleSpectral

private theorem representation (V : Type) [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) :
    (∀ v : V, v ≠ 0 → ∃ (a : ℂ) (φ : Module.Dual ℂ V),
      φ v ≠ 0 ∧ ∀ w, φ (T w) = a * φ w) ↔
    ∃ (I : Type) (d : I → ℂ) (J : V →ₗ[ℂ] (I → ℂ)),
      Function.Injective J ∧ ∀ v i, J (T v) i = d i * J v i := by
  constructor
  · intro h
    let I := {p : ℂ × Module.Dual ℂ V // ∀ w, p.2 (T w) = p.1 * p.2 w}
    refine ⟨I, fun i => i.val.1, LinearMap.pi (fun i : I => i.val.2), ?_,
      fun v i => i.property v⟩
    intro v w he
    by_contra hn
    obtain ⟨a, φ, hφ, ht⟩ := h (v - w) (sub_ne_zero.mpr hn)
    apply hφ
    rw [map_sub, sub_eq_zero]
    exact congrFun he (⟨(a, φ), ht⟩ : I)
  · rintro ⟨I,d,J,hJ,e⟩ v hv
    have hn : J v ≠ 0 := fun h => hv (hJ (h.trans (map_zero J).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨d i, (LinearMap.proj i).comp J, hi, fun w => e w i⟩

private theorem divideAt (f : H) (z : Circle) :
    ∃ q : H, mult coord q - (z : ℂ) • q = f - f.val z • (1 : H) := by
  obtain ⟨F,U,oU,u,d,e⟩ := f.property
  refine ⟨⟨fun w => dslope F z w, dslope F z, U, oU, u,
    (Complex.differentiableOn_dslope (oU.mem_nhds (u z))).mpr d, fun _ => rfl⟩, ?_⟩
  apply Subtype.ext
  funext w
  change (w : ℂ) * dslope F z w - (z : ℂ) * dslope F z w =
    f.val w - f.val z * 1
  rw [mul_one, ← e w, ← e z, ← sub_mul]
  exact sub_smul_dslope F (z : ℂ) (w : ℂ)

private theorem cont (f : H) : Continuous f.val := by
  obtain ⟨F,U,_,u,d,e⟩ := f.property
  rw [← funext e]
  exact d.continuousOn.comp_continuous (show Continuous (fun z : Circle => (z : ℂ))
    from continuous_subtype_val) u

private theorem injectiveShift (a : ℂ) :
    Function.Injective (fun f : H => mult coord f - a • f) := by
  intro f g he
  have eq : ∀ z : Circle, f.val z ≠ g.val z → (z : ℂ) = a := by
    intro z hn
    have E := congrArg (fun r : H => r.val z) he
    change (z : ℂ) * f.val z - a * f.val z = (z : ℂ) * g.val z - a * g.val z at E
    rw [← sub_mul, ← sub_mul] at E
    exact sub_eq_zero.mp (by
      by_contra h
      exact hn (mul_left_cancel₀ h E))
  apply Subtype.ext
  funext z
  by_contra hz
  have hs : {w | f.val w ≠ g.val w} = {z} := by
    ext w
    exact ⟨fun h => Circle.ext ((eq w h).trans (eq z hz).symm),
      fun h => (show w = z from h).symm ▸ hz⟩
  have ho := isOpen_ne_fun (cont f) (cont g)
  rw [hs] at ho
  have hu := (isClopen_iff.mp ⟨isClosed_singleton, ho⟩).resolve_left
    (Set.singleton_nonempty z).ne_empty
  exact Circle.neg_ne_self z (show -z ∈ ({z} : Set Circle) by rw [hu]; trivial)

private theorem mapping (g : H) : algSpectrum (mult g) = Set.range g.val := by
  ext a
  constructor
  · intro h
    by_contra ha
    let b := g - a • (1 : H)
    have nz (z : Circle) : b.val z ≠ 0 := by
      change g.val z - a * 1 ≠ 0
      rw [mul_one]
      exact sub_ne_zero.mpr (fun e => ha ⟨z,e⟩)
    obtain ⟨F,U,oU,u,d,e⟩ := b.property
    let W := U ∩ F ⁻¹' ({0}ᶜ : Set ℂ)
    have oW : IsOpen W := d.continuousOn.isOpen_inter_preimage oU isOpen_compl_singleton
    have iw : ∀ z : Circle, (z : ℂ) ∈ W :=
      fun z => ⟨u z, show F z ≠ 0 by rw [e]; exact nz z⟩
    let r : H := ⟨fun z => (b.val z)⁻¹, F⁻¹, W, oW, iw,
      (d.mono Set.inter_subset_left).inv (fun _ hx => hx.2), fun z => congrArg Inv.inv (e z)⟩
    have rb : r * b = 1 := by
      apply Subtype.ext
      funext z
      exact inv_mul_cancel₀ (nz z)
    have shift (v : H) : mult g v - a • v = b * v := by
      dsimp only [b]
      rw [sub_mul, smul_mul_assoc, one_mul]
      rfl
    apply h
    refine ⟨Function.LeftInverse.injective (g := fun v => r * v) ?_, ?_⟩
    · intro v
      change r * (mult g v - a • v) = v
      rw [shift, ← mul_assoc, rb, one_mul]
    · intro v
      refine ⟨r * v, ?_⟩
      change mult g (r * v) - a • (r * v) = v
      rw [shift, ← mul_assoc, mul_comm b r, rb, one_mul]
  · rintro ⟨z,rfl⟩ h
    obtain ⟨v,hv⟩ := h.2 1
    have e := congrArg (fun r : H => r.val z) hv
    change g.val z * v.val z - g.val z * v.val z = 1 at e
    exact zero_ne_one ((sub_self _).symm.trans e)

private theorem dual (a : ℂ) (φ : Module.Dual ℂ H) (hn : φ ≠ 0) :
    (∀ f, φ (mult coord f) = a * φ f) ↔
      ∃ z : Circle, (z : ℂ) = a ∧ ∀ f : H, φ f = φ 1 * f.val z := by
  constructor
  · intro he
    have ha : a ∈ algSpectrum (mult coord) := by
      intro hb
      apply hn
      apply LinearMap.ext
      intro v
      obtain ⟨w,hw⟩ := hb.2 v
      change mult coord w - a • w = v at hw
      rw [← hw, map_sub, map_smul, he, smul_eq_mul, sub_self]
      rfl
    rw [mapping] at ha
    obtain ⟨z,hz⟩ := ha
    change (z : ℂ) = a at hz
    subst a
    refine ⟨z,rfl,fun f => ?_⟩
    obtain ⟨q,hq⟩ := divideAt f z
    have h := congrArg φ hq
    rw [map_sub, map_sub, map_smul, map_smul, he, smul_eq_mul, smul_eq_mul, sub_self] at h
    exact (sub_eq_zero.mp h.symm).trans (mul_comm _ _)
  · rintro ⟨z,rfl,h⟩ f
    rw [h (mult coord f), h f]
    exact mul_left_comm (φ 1) (z : ℂ) (f.val z)

private theorem commutant (T : Module.End ℂ H) :
    Commute T (mult coord) ↔ ∃! g : H, T = mult g := by
  constructor
  · intro h
    refine ⟨T 1, ?_, ?_⟩
    · apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext z
      obtain ⟨q,hq⟩ := divideAt f z
      have hc : T (mult coord q) = mult coord (T q) :=
        congrArg (fun S : Module.End ℂ H => S q) h.eq
      have he := congrArg T hq
      rw [map_sub, map_sub, map_smul, map_smul, hc] at he
      have hz := congrArg (fun r : H => r.val z) he
      change (z : ℂ) * (T q).val z - (z : ℂ) * (T q).val z =
        (T f).val z - f.val z * (T 1).val z at hz
      rw [sub_self] at hz
      exact (sub_eq_zero.mp hz.symm).trans (mul_comm _ _)
    · intro g hg
      rw [hg]
      exact (mul_one g).symm
  · rintro ⟨g,rfl,_⟩
    show mult g * mult coord = mult coord * mult g
    apply LinearMap.ext
    intro v
    exact mul_left_comm g coord v

end CircleSpectral

open CircleSpectral in
theorem OMA.solution : type_of% @OMA.S_mo_319642_c2.main :=
  ⟨representation, injectiveShift, dual, commutant, mapping⟩
