import OMAStatements.S_mo_176179_c2

namespace OMA.S_mo_176179_c2

/- 只记录有限群同态能看到的值。两个元素的编码相同，就无法被任何有限目标区分。 -/
private theorem columns (K : Type) [Group K]
    (h : ∀ (G : Type) [Group G] [Finite G], Finite (K →* G)) :
    ∃ c : K → Column, ∀ (G : Type) [Group G] [Finite G] (p : K →* G) (a b : K),
      c a = c b → p a = p b := by
  classical
  let number (n : ℕ) (s : Group (Fin n)) : (K →* Fin n) → ℕ :=
    fun p => (@Finite.equivFin _ (h (Fin n)) p).val
  let c : K → Column := fun a n s i =>
    (Function.invFun (number n s) i a).val
  refine ⟨c, ?_⟩
  intro G _ _ p a b hab
  let e := (Finite.equivFin G).symm
  let s : Group (Fin (Nat.card G)) := e.group
  let m : Mul (Fin (Nat.card G)) := s.toMul
  let u : Fin (Nat.card G) ≃* G := e.mulEquiv
  let q := u.symm.toMonoidHom.comp p
  let j := number (Nat.card G) inferInstance
  have hj : Function.Injective j := by
    intro r t he
    exact (@Finite.equivFin _ (h (Fin (Nat.card G)))).injective (Fin.ext he)
  have he := congrFun (congrFun (congrFun hab (Nat.card G)) inferInstance) (j q)
  change (Function.invFun j (j q) a).val = (Function.invFun j (j q) b).val at he
  rw [Function.leftInverse_invFun hj q] at he
  exact u.symm.injective (Fin.ext he)

private theorem forward (f : FinGrpFun) (hf : IsRepresentable f) : WordCriterion f := by
  classical
  obtain ⟨K, inst, hk⟩ := hf
  obtain ⟨c, hc⟩ := columns K (fun G _ _ => (hk G).1)
  let d := Function.invFun c
  have hd (G : Type) [Group G] [Finite G] (p : K →* G) (a : K) :
      p (d (c a)) = p a :=
    hc G p _ _ Function.apply_invFun_apply
  let row (G : Type) [Group G] [Finite G] (p : K →* G) : Column → G := fun i => p (d i)
  refine ⟨fun G _ _ => Set.range (row G), ?_, ?_⟩
  · intro G _ _
    have hi : Function.Injective (row G) := by
      intro p q he
      ext a
      exact (hd G p a).symm.trans ((congrFun he (c a)).trans (hd G q a))
    let e := Equiv.ofInjective (row G) hi
    have hfin := (hk G).1
    exact ⟨Finite.of_equiv _ e, (hk G).2.trans (Nat.card_congr e)⟩
  · intro G _ _ x hx
    by_contra! hn
    /- 若没有群字能分离 x，则所有行共有的乘法关系在 x 上也成立。 -/
    have transfer (w : FreeGroup Column)
        (hw : ∀ (H : Type) [Group H] [Finite H] (p : K →* H),
          FreeGroup.lift (row H p) w = 1) : FreeGroup.lift x w = 1 := by
      by_contra hne
      obtain ⟨H, s, t, y, ⟨p, rfl⟩, hy⟩ := hn w hne
      exact hy (hw H p)
    let p : K →* G := {
      toFun := fun a => x (c a)
      map_one' := by
        have h := transfer (FreeGroup.of (c 1)) (by
          intro H _ _ q
          simp [row, hd])
        simpa using h
      map_mul' := by
        intro a b
        have h := transfer (FreeGroup.of (c (a * b)) *
            (FreeGroup.of (c a) * FreeGroup.of (c b))⁻¹) (by
          intro H _ _ q
          simp [row, hd])
        simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] using h
    }
    apply hx
    refine ⟨p, ?_⟩
    funext i
    have h := transfer (FreeGroup.of (c (d i)) * (FreeGroup.of i)⁻¹) (by
      intro H _ _ q
      simp [row, hd])
    change x (c (d i)) = x i
    simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] using h


private theorem backward (f : FinGrpFun) (hf : WordCriterion f) : IsRepresentable f := by
  classical
  obtain ⟨rows, hcard, hsep⟩ := hf
  /- 取所有行共同满足的关系作为群的定义关系。分离条件排除了额外的行。 -/
  let R : Set (FreeGroup Column) := {w |
    ∀ (H : Type) [Group H] [Finite H] (y : Column → H), y ∈ rows H →
      FreeGroup.lift y w = 1}
  refine ⟨PresentedGroup R, inferInstance, ?_⟩
  intro G _ _
  let eval (p : PresentedGroup R →* G) : Column → G := fun i => p (PresentedGroup.of i)
  have mem (p : PresentedGroup R →* G) : eval p ∈ rows G := by
    by_contra hn
    obtain ⟨w, hw, hr⟩ := hsep G (eval p) hn
    apply hw
    have he : p.comp (PresentedGroup.mk R) = FreeGroup.lift (eval p) := by
      apply FreeGroup.ext_hom
      intro i
      rw [FreeGroup.lift_apply_of]
      rfl
    rw [← he, MonoidHom.comp_apply, PresentedGroup.one_of_mem (show w ∈ R from hr), map_one]
  have rel (x : rows G) : ∀ w ∈ R, FreeGroup.lift x.val w = 1 :=
    fun _ hw => hw G x.val x.property
  let e : (PresentedGroup R →* G) ≃ rows G := {
    toFun := fun p => ⟨eval p, mem p⟩
    invFun := fun x => PresentedGroup.toGroup (rel x)
    left_inv := by
      intro p
      apply PresentedGroup.ext
      intro i
      exact PresentedGroup.toGroup.of (rel ⟨eval p, mem p⟩)
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      exact PresentedGroup.toGroup.of (rel x)
  }
  have hfin := (hcard G).1
  exact ⟨Finite.of_equiv _ e.symm, (hcard G).2.trans (Nat.card_congr e.symm)⟩

end OMA.S_mo_176179_c2

open OMA.S_mo_176179_c2

theorem OMA.solution : type_of% @OMA.S_mo_176179_c2.main := by
  intro f
  refine ⟨⟨forward f, backward f⟩, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, he⟩
    refine ⟨b, forward b hb, forward _ ?_⟩
    obtain ⟨K, s, hk⟩ := ha
    refine ⟨K, s, ?_⟩
    intro G _ _
    exact ⟨(hk G).1, (he G).trans (hk G).2⟩
  · rintro ⟨b, hb, ha⟩
    exact ⟨_, b, backward _ ha, backward b hb, fun _ _ _ => rfl⟩

