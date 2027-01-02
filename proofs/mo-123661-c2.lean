import OMAStatements.S_mo_123661_c2

open OMA.S_mo_123661_c2

namespace OMA.BorelProof

noncomputable section

variable {G : Type} [Group G]

section Layer
variable (A : Subgroup G) [A.Normal]

/- 任意截面下的分解 x = u s(q)。截面不必在单位元处归一化。 -/
private def joinCoord (u : A) (q : G ⧸ A) : G := u.val * sectionRep A q

private lemma proj_rep (q : G ⧸ A) :
    QuotientGroup.mk' A (sectionRep A q) = q := Quotient.out_eq' q

private lemma proj_join (u : A) (q : G ⧸ A) :
    QuotientGroup.mk' A (joinCoord A u q) = q := by
  have hu : QuotientGroup.mk' A u.val = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
  rw [joinCoord, map_mul, hu, proj_rep, one_mul]

private lemma comp_join (u : A) (q : G ⧸ A) :
    component A (joinCoord A u q) = u := by
  apply Subtype.ext
  change joinCoord A u q * (sectionRep A (QuotientGroup.mk' A (joinCoord A u q)))⁻¹ = u.val
  rw [proj_join, joinCoord, mul_inv_cancel_right]

private lemma join_comp (x : G) :
    joinCoord A (component A x) (QuotientGroup.mk' A x) = x := by
  simp [joinCoord, component]

private lemma join_mul (u v : A) (q r : G ⧸ A) :
    joinCoord A u q * joinCoord A v r =
      joinCoord A (u * action A q v * factor A q r) (q * r) := by
  simp only [joinCoord, Subgroup.coe_mul, action, factor]
  group

private lemma assemble_join (b : G ⧸ A → G ⧸ A) (a : A →* A) (t : G ⧸ A → A)
    (u : A) (q : G ⧸ A) :
    assemble A b a t (joinCoord A u q) = joinCoord A (a u * t q) (b q) := by
  change joinCoord A (a (component A (joinCoord A u q)) *
    t (QuotientGroup.mk' A (joinCoord A u q))) (b (QuotientGroup.mk' A (joinCoord A u q))) = _
  rw [comp_join, proj_join]

private lemma action_mul (q : G ⧸ A) (u v : A) :
    action A q (u * v) = action A q u * action A q v := by
  apply Subtype.ext
  simp only [action, Subgroup.coe_mul]
  group

/- 方程的充分性。单射性先在商上检查，再在纤维上检查。 -/
private lemma assemble_bijective [Finite G] (b : MulAut (G ⧸ A)) (a : A →* A)
    (t : G ⧸ A → A) (ha : Function.Injective a) :
    Function.Bijective (assemble A b a t) := by
  apply Finite.injective_iff_bijective.mp
  suffices ∀ u v q r, assemble A b a t (joinCoord A u q) =
      assemble A b a t (joinCoord A v r) → joinCoord A u q = joinCoord A v r by
    intro x y h
    simpa only [join_comp] using this (component A x) (component A y)
      (QuotientGroup.mk' A x) (QuotientGroup.mk' A y) (by simpa only [join_comp] using h)
  intro u v q r h
  rw [assemble_join, assemble_join] at h
  have hq := congrArg (QuotientGroup.mk' A) h
  rw [proj_join, proj_join] at hq
  obtain rfl := b.injective hq
  have hu := congrArg (component A) h
  rw [comp_join, comp_join] at hu
  rw [ha (mul_right_cancel hu)]

private lemma assemble_mul [IsMulCommutative A] (b : MulAut (G ⧸ A)) (a : A →* A)
    (t : G ⧸ A → A) (he : equations A b a t) (x y : G) :
    assemble A b a t (x * y) = assemble A b a t x * assemble A b a t y := by
  suffices ∀ u v q r, assemble A b a t (joinCoord A u q * joinCoord A v r) =
      assemble A b a t (joinCoord A u q) * assemble A b a t (joinCoord A v r) by
    simpa only [join_comp] using this (component A x) (component A y)
      (QuotientGroup.mk' A x) (QuotientGroup.mk' A y)
  intro u v q r
  rw [join_mul, assemble_join, assemble_join, assemble_join, join_mul, map_mul b,
    map_mul a, map_mul a, he.1, mul_assoc _ (a (factor A q r)), he.2, action_mul]
  congr 1
  ac_rfl


private lemma conj_join [IsMulCommutative A] (u v : A) (q : G ⧸ A) :
    joinCoord A u q * v.val * (joinCoord A u q)⁻¹ = (action A q v).val := by
  have hc : u.val * (action A q v).val = (action A q v).val * u.val :=
    congrArg Subtype.val (mul_comm' u (action A q v))
  calc
    _ = u.val * (action A q v).val * u.val⁻¹ := by
      simp only [joinCoord, action]
      group
    _ = _ := by rw [hc, mul_inv_cancel_right]

/- 必要性。任意自同构给出在 A 上的限制、在商上的诱导映射与截面位移。 -/
private lemma recover [IsMulCommutative A] (e : MulAut G)
    (he : A.map e.toMonoidHom = A) :
    let b := QuotientGroup.congr A A e he
    ∃ (a : A →* A) (t : G ⧸ A → A),
      Function.Injective a ∧ equations A b a t ∧ ⇑e = assemble A b a t := by
  let b := QuotientGroup.congr A A e he
  let a := (e.subgroupMap A).trans (MulEquiv.subgroupCongr he)
  let t := fun q => component A (e (sectionRep A q))
  have ha (u : A) : (a u).val = e u.val := rfl
  have hs (q : G ⧸ A) : e (sectionRep A q) = joinCoord A (t q) (b q) := by
    have hp : QuotientGroup.mk' A (e (sectionRep A q)) = b q := by
      change b (QuotientGroup.mk' A (sectionRep A q)) = b q
      rw [proj_rep]
    exact (hp ▸ join_comp A (e (sectionRep A q)) :
      joinCoord A (t q) (b q) = e (sectionRep A q)).symm
  have hj (u : A) (q : G ⧸ A) :
      e (joinCoord A u q) = joinCoord A (a u * t q) (b q) := by
    rw [joinCoord, map_mul, hs]
    simp only [joinCoord, Subgroup.coe_mul, ha, mul_assoc]
  refine ⟨a.toMonoidHom, t, a.injective, ⟨?_, ?_⟩, ?_⟩
  · intro q u
    apply Subtype.ext
    change e (sectionRep A q * u.val * (sectionRep A q)⁻¹) =
      (action A (b q) (a u)).val
    rw [map_mul, map_mul, map_inv, hs, ← ha, conj_join]
  · intro q r
    have hf : joinCoord A (factor A q r) (q * r) = sectionRep A q * sectionRep A r := by
      simp [joinCoord, factor]
    have h := hj (factor A q r) (q * r)
    rw [hf, map_mul, hs, hs, join_mul] at h
    have h' := congrArg (component A) h.symm
    rw [comp_join, comp_join] at h'
    exact h'
  · funext x
    have h := hj (component A x) (QuotientGroup.mk' A x)
    rw [join_comp] at h
    exact h

end Layer

/- 归纳中每次都消去最深的导出层。递归不会在非阿贝尔层调用自同构分类。 -/
private lemma lifts_iff (d : ℕ) (H : Type) [Group H] [Finite H]
    (hd : derivedSeries H d = ⊥) (f : H → H) :
    f ∈ lifts d H ↔ ∃ e : MulAut H, ⇑e = f := by
  induction d generalizing H with
  | zero =>
    have hx (x : H) : x = 1 := by
      have h : x ∈ derivedSeries H 0 := Subgroup.mem_top x
      rwa [hd, Subgroup.mem_bot] at h
    have hf : f = id := funext fun x => (hx (f x)).trans (hx x).symm
    subst f
    exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by simp [lifts]⟩
  | succ d ih =>
    let A := derivedSeries H d
    have : IsMulCommutative A := Subgroup.commutator_self_eq_bot_iff.mp hd
    have hq : derivedSeries (H ⧸ A) d = ⊥ := by
      rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective A), Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
    rw [lifts]
    change f ∈ extendLayer A (lifts d (H ⧸ A)) ↔ _
    constructor
    · rintro ⟨_, b, hb, a, t, ha, he, rfl⟩
      obtain ⟨β, rfl⟩ := (ih _ hq b).mp hb
      exact ⟨MulEquiv.mk' (Equiv.ofBijective _ (assemble_bijective A β a t ha))
        (assemble_mul A β a t he), rfl⟩
    · rintro ⟨e, rfl⟩
      have he := Subgroup.characteristic_iff_map_eq.mp
        (inferInstance : A.Characteristic) e
      let b := QuotientGroup.congr A A e he
      exact ⟨inferInstance, b, (ih _ hq b).mpr ⟨b, rfl⟩, recover A e he⟩


private lemma inner_normal (H : Type) [Group H] :
    (MulAut.conj : H →* MulAut H).range.Normal := by
  constructor
  rintro _ ⟨h, rfl⟩ e
  refine ⟨e h, ?_⟩
  ext x
  simp [MulAut.conj_apply]

private lemma classify (H : Type) [Group H] [Finite H] (d : ℕ)
    (hd : derivedSeries H d = ⊥) : describesOut H d := by
  let M := MulAut.toPerm H
  have inj : Function.Injective M.rangeRestrict := by
    intro e f h
    ext x
    exact congrArg (fun σ : M.range => σ.val x) h
  let E := MulEquiv.ofBijective M.rangeRestrict ⟨inj, M.rangeRestrict_surjective⟩
  have applyE (σ : M.range) (x : H) : E.symm σ x = σ.val x :=
    congrArg (fun τ : M.range => τ.val x) (E.apply_symm_apply σ)
  let J := (MulAut.conj : H →* MulAut H).range
  have hJ : J.Normal := inner_normal H
  let π := (QuotientGroup.mk' J).comp E.symm.toMonoidHom
  have onto : Function.Surjective π := (QuotientGroup.mk'_surjective J).comp E.symm.surjective
  refine ⟨M.range, ?_, π.ker, ?_, inferInstance, hJ,
    ⟨QuotientGroup.quotientKerEquivOfSurjective π onto⟩⟩
  · intro f
    rw [lifts_iff d H hd]
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨E e, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨E.symm σ, funext (applyE σ)⟩
  · intro σ
    change ((E.symm σ : MulAut H) : MulAut H ⧸ J) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h, fun x => ?_⟩
      rw [← applyE, ← hh, MulAut.conj_apply]
    · rintro ⟨h, hh⟩
      refine ⟨h, ?_⟩
      ext x
      rw [MulAut.conj_apply, applyE, hh]

private lemma forPGroup (B : Type) [Group B] [Finite B] (p : ℕ) [Fact p.Prime]
    (U : Subgroup B) [U.Normal] (hp : IsPGroup p U) (hc : IsMulCommutative (B ⧸ U)) :
    ∃ d : ℕ, derivedSeries B d = ⊥ ∧ describesOut B d := by
  have : Group.IsNilpotent U := hp.isNilpotent
  have hs : Group.IsSolvable B := (Group.isSolvable_iff_subgroup_quotient U).mpr
    ⟨inferInstance, Group.isSolvable_of_comm fun x y => mul_comm' x y⟩
  obtain ⟨d, hd⟩ := hs.solvable
  exact ⟨d, hd, classify B d hd⟩


section MatrixBound

variable {n : ℕ} {F : Type} [Field F] [Finite F]

private def mat (x : borel n F) : Matrix (Fin n) (Fin n) F := x.val.val

private lemma upper (x : borel n F) {i j : Fin n} (h : j < i) : mat x i j = 0 :=
  (show x.val.val.IsUpperTriangular from x.property) h

private def diagonalHom (i : Fin n) : borel n F →* F where
  toFun x := mat x i i
  map_one' := by
    change (1 : Matrix (Fin n) (Fin n) F) i i = 1
    simp
  map_mul' x y := by
    change (mat x * mat y) i i = mat x i i * mat y i i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ h
      rcases lt_or_gt_of_ne h with hj | hj
      · rw [upper x hj, zero_mul]
      · rw [upper y hj, mul_zero]
    · simp

/- X 和 Y 在第 m 条上对角线以前为零，则 XY 在第 2m 条以前为零。
因此在这个范围内，(1+X)(1+Y) 的偏移量就是 X+Y。 -/
private lemma band (k : ℕ) (x : borel n F) (hx : x ∈ derivedSeries (borel n F) (k + 1))
    (i j : Fin n) (hij : j.val < i.val + 2 ^ k) : (mat x - 1) i j = 0 := by
  induction k generalizing x i j with
  | zero =>
    by_cases he : i = j
    · subst j
      have h : (diagonalHom (F := F) i).toHomUnits x = 1 :=
        Abelianization.commutator_subset_ker _ hx
      have hd : mat x i i = 1 := congrArg Units.val h
      simp [hd]
    · have hji : j < i := by simp only [pow_zero] at hij; omega
      simp [upper x hji, he]
  | succ k ih =>
    let H := derivedSeries (borel n F) (k + 1)
    have hprod (u v : H) : ((mat u.val - 1) * (mat v.val - 1)) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l.val < i.val + 2 ^ k
      · rw [ih _ u.property i l hl, zero_mul]
      · have hj : j.val < l.val + 2 ^ k := by rw [pow_succ] at hij; omega
        rw [ih _ v.property l j hj, mul_zero]
    let entry : H →* Multiplicative F :=
      { toFun := fun u => Multiplicative.ofAdd ((mat u.val - 1) i j)
        map_one' := by
          change Multiplicative.ofAdd (((1 : Matrix (Fin n) (Fin n) F) - 1) i j) = 1
          simp
        map_mul' := by
          intro u v
          apply Multiplicative.toAdd.injective
          change (mat u.val * mat v.val - 1) i j =
            (mat u.val - 1) i j + (mat v.val - 1) i j
          have h := hprod u v
          simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.sub_apply] at h ⊢
          linear_combination h }
    change x ∈ ⁅H, H⁆ at hx
    rw [← H.map_subtype_commutator] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have h : entry u = 1 := Abelianization.commutator_subset_ker entry hu
    exact congrArg Multiplicative.toAdd h

private lemma borel_length (n : ℕ) (F : Type) [Field F] [Finite F] (k : ℕ)
    (hk : n ≤ 2 ^ k) : derivedSeries (borel n F) (k + 1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h : mat x - 1 = 0 := by
    ext i j
    exact band k x hx i j (by omega)
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h))

end MatrixBound
end
end OMA.BorelProof

open OMA.BorelProof

theorem OMA.solution : type_of% @OMA.S_mo_123661_c2.main := by
  refine ⟨?_, forPGroup⟩
  intro n F _ _ k hk
  exact classify (borel n F) (k + 1) (borel_length n F k hk)
