import OMAStatements.S_mo_230836_c2

noncomputable section
open OMA.S_mo_230836_c2 PowerSeries

private theorem scale_one (a : F) : σ 1 a = a := by
  have e : σ 1 = RingHom.id F := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro x
    simp only [σ, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
      Units.val_one, rescale_one, RingHom.id_apply]
  rw [e]
  rfl

private theorem scale_mul (p q : ℂˣ) (a : F) : σ (p*q) a = σ p (σ q a) := by
  have e : σ (p*q) = (σ p).comp (σ q) := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro x
    simp only [σ, RingHom.comp_apply, IsFractionRing.lift_algebraMap, Units.val_mul]
    rw [mul_comm, rescale_mul]
    rfl
  exact DFunLike.congr_fun e a

variable {n : ℕ}

private theorem twist_add (q : ℂˣ) (u v : V n) :
    twist q (u + v) = twist q u + twist q v := by
  funext i
  simp [twist]

private theorem twist_smul (q : ℂˣ) (a : F) (v : V n) :
    twist q (a • v) = σ q a • twist q v := by
  funext i
  simp [twist]

private theorem untwist (q : ℂˣ) (v : V n) : twist q (twist q⁻¹ v) = v := by
  funext i
  simp only [twist, ← scale_mul, mul_inv_cancel, scale_one]

private theorem untwist' (q : ℂˣ) (v : V n) : twist q⁻¹ (twist q v) = v := by
  simpa using untwist q⁻¹ v

private def extended (n : ℕ) : Subgroup (Ambient n) where
  carrier := {p | (∀ u v, p.2 (u + v) = p.2 u + p.2 v) ∧
    ∀ a : F, ∀ v, p.2 (a • v) = σ p.1 a • p.2 v}
  one_mem' := by
    constructor
    · intros; rfl
    · intro a v
      change a • v = σ 1 a • v
      rw [scale_one]
  mul_mem' := by
    intro p q hp hq
    constructor
    · intro u v
      change p.2 (q.2 (u + v)) = p.2 (q.2 u) + p.2 (q.2 v)
      rw [hq.1, hp.1]
    · intro a v
      change p.2 (q.2 (a • v)) = σ (p.1*q.1) a • p.2 (q.2 v)
      rw [hq.2, hp.2, scale_mul]
  inv_mem' := by
    intro p hp
    constructor
    · intro u v
      change p.2.symm (u + v) = p.2.symm u + p.2.symm v
      apply p.2.injective
      rw [hp.1]
      simp
    · intro a v
      change p.2.symm (a • v) = σ p.1⁻¹ a • p.2.symm v
      apply p.2.injective
      rw [hp.2, ← scale_mul, mul_inv_cancel, scale_one]
      simp

private theorem normalForm (p : Ambient n) :
    p ∈ extended n ↔ ∃ A : GLV n, ∀ v, p.2 v = A (twist p.1 v) := by
  constructor
  · intro hp
    let A : GLV n :=
      { toFun := fun v => p.2 (twist p.1⁻¹ v)
        invFun := fun v => twist p.1 (p.2.symm v)
        left_inv := by intro v; simp [untwist]
        right_inv := by intro v; simp [untwist']
        map_add' := by intro u v; rw [twist_add, hp.1]
        map_smul' := by
          intro a v
          change p.2 (twist p.1⁻¹ (a • v)) = a • p.2 (twist p.1⁻¹ v)
          rw [twist_smul, hp.2, ← scale_mul, mul_inv_cancel, scale_one] }
    refine ⟨A, fun v => ?_⟩
    change p.2 v = p.2 (twist p.1⁻¹ (twist p.1 v))
    rw [untwist']
  · rintro ⟨A, h⟩
    constructor
    · intro u v
      rw [h, twist_add, map_add, h, h]
    · intro a v
      rw [h, twist_smul, map_smul, h]

private def classify (h : extended n) : Connection n :=
  ⟨h.val.1, h.val.2, h.property.1, h.property.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_230836_c2.main := by
  refine ⟨?_, ?_, ?_, scale_mul, ?_⟩
  · rintro ⟨φ, _, h⟩
    have hz : ∀ z, coeff 0 (φ z X) = 0 := by
      intro z
      rw [coeff_zero_eq_constantCoeff]
      by_contra hn
      have hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
      have hx : IsUnit (X : R) := by simpa using hu.map (φ z).symm
      simpa using isUnit_iff_constantCoeff.mp hx
    have hd := h X 0
    simp only [hz, derivative_X] at hd
    have he := hd.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    simp at he
  · intro f k
    simp only [coeff_rescale]
    have hd := ((hasDerivAt_id' (1 : ℂ)).pow k).mul_const (coeff k f)
    cases k with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hd
    | succ k => simpa [coeff_succ_X_mul, coeff_derivative, mul_comm] using hd
  · intro q f
    exact IsFractionRing.lift_algebraMap _ _
  · intro n
    refine ⟨extended n, normalForm, ?_, ?_, classify, fun h => ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro q A
      let S : Equiv.Perm (V n) :=
        ⟨twist q, twist q⁻¹, untwist' q, untwist q⟩
      let p : Ambient n := (q, S.trans A.toEquiv)
      have hp : p ∈ extended n := (normalForm p).mpr ⟨A, fun _ => rfl⟩
      exact ⟨⟨p, hp⟩, rfl, fun _ => rfl⟩
    · intro g
      apply (normalForm _).mpr
      refine ⟨g, fun v => ?_⟩
      change g v = g (twist 1 v)
      congr 1
      funext i
      exact (scale_one _).symm
    · intro D
      exact ⟨⟨(D.q, D.T), D.additive, D.semilinear⟩, rfl⟩
    · intro h k
      change (∃ g : GLV n, frame g * h.val * (frame g)⁻¹ = k.val) ↔
        h.val.1 = k.val.1 ∧ ∃ g : GLV n, ∀ v, g (h.val.2 v) = k.val.2 (g v)
      simp only [mul_inv_eq_iff_eq_mul]
      constructor
      · rintro ⟨g, e⟩
        refine ⟨?_, g, fun v => ?_⟩
        · simpa [frame] using congrArg Prod.fst e
        · exact DFunLike.congr_fun (congrArg Prod.snd e) v
      · rintro ⟨eq, g, hg⟩
        refine ⟨g, Prod.ext ?_ (Equiv.ext hg)⟩
        simpa [frame] using eq
