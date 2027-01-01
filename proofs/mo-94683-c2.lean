import OMAStatements.S_mo_94683_c2

namespace FactorPullback

variable {G L : Type} [Group G] [Group L]

private theorem equivariant (a : MulAut G) (x : G) :
    MulAut.conj (a x) = a * MulAut.conj x * a⁻¹ := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
    MulAut.apply_inv_self]

private theorem invariant (p : MulAut G →* L) :
    (p.comp MulAut.conj).ker.Characteristic := by
  constructor
  intro a
  ext x
  change p (MulAut.conj (a x)) = 1 ↔ p (MulAut.conj x) = 1
  rw [equivariant, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]

private theorem displacement (p : MulAut G →* L) (a : MulAut G) (ha : p a = 1)
    (x : G) : a x * x⁻¹ ∈ (p.comp MulAut.conj).ker := by
  change p (MulAut.conj (a x * x⁻¹)) = 1
  rw [map_mul, map_inv, equivariant]
  simp [ha]

private theorem nonzero (p : MulAut G →* L) (a : MulAut G) (ha : p a = 1)
    (hne : a ≠ 1) : (p.comp MulAut.conj).ker ≠ ⊥ := by
  intro h
  apply hne
  ext x
  have hx := displacement p a ha x
  rw [h, Subgroup.mem_bot, mul_inv_eq_one] at hx
  exact hx

private theorem central (x : G) : MulAut.conj x = 1 ↔ x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    have hy : MulAut.conj x y = y := by rw [h]; rfl
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hy
    exact hy.symm
  · intro h
    ext y
    change MulAut.conj x y = y
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    exact (h y).symm

end FactorPullback

open FactorPullback

theorem OMA.solution : type_of% @OMA.S_mo_94683_c2.main := by
  intro G H K _ _ _ _ _ _ e
  let p := (MonoidHom.snd H K).comp e.toMonoidHom
  let q := (MonoidHom.fst H K).comp e.toMonoidHom
  let A := (p.comp MulAut.conj).ker
  let B := (q.comp MulAut.conj).ker
  let u := fun h : H => e.symm (h, 1)
  let v := fun k : K => e.symm (1, k)
  have hu (h : H) : p (u h) = 1 := by
    change (e (e.symm (h, 1))).2 = 1
    rw [e.apply_symm_apply]
  have hv (k : K) : q (v k) = 1 := by
    change (e (e.symm (1, k))).1 = 1
    rw [e.apply_symm_apply]
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  have hA : A ≠ ⊥ := by
    apply nonzero p (u h) (hu h)
    intro he
    apply hh
    simpa [u] using congrArg Prod.fst (congrArg e he)
  have hB : B ≠ ⊥ := by
    apply nonzero q (v k) (hv k)
    intro he
    apply hk
    simpa [v] using congrArg Prod.snd (congrArg e he)
  have meet : A ⊓ B = Subgroup.center G := by
    ext x
    change (e (MulAut.conj x)).2 = 1 ∧ (e (MulAut.conj x)).1 = 1 ↔ _
    rw [← central, ← e.injective.eq_iff, map_one]
    exact ⟨fun t => Prod.ext t.2 t.1, fun t => by rw [t]; exact ⟨rfl, rfl⟩⟩
  refine ⟨A, B, fun _ => Iff.rfl, fun _ => Iff.rfl, invariant p, invariant q,
    hA, hB, meet, ?_, ?_⟩
  · rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    let a := u (e (MulAut.conj x)).1
    let b := v (e (MulAut.conj x)).2
    have split : MulAut.conj x = a * b := by
      apply e.injective
      simp [a, b, u, v]
    have ha : a (b y) * (b y)⁻¹ ∈ A := displacement p a (hu _) _
    have hb : b y * y⁻¹ ∈ B := displacement q b (hv _) _
    have hab : a (b y) * (b y)⁻¹ * (b y * y⁻¹) ∈ A ⊔ B :=
      (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) ha) ((le_sup_right : B ≤ A ⊔ B) hb)
    rw [commutatorElement_def, ← MulAut.conj_apply, split, MulAut.mul_apply]
    simpa only [← mul_assoc, inv_mul_cancel_right] using hab
  · intro hz
    rw [hz] at meet
    constructor
    · intro ht
      exact hB (by simpa [ht] using meet)
    · intro ht
      exact hA (by simpa [ht] using meet)
