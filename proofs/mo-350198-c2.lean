import OMAStatements.S_mo_350198_c2

namespace OMA.S_mo_350198_c2
open ExteriorAlgebra
variable {K : Type} [Field K] {n : ℕ}

private def stable (U : (Submodule K (A K n))) : Prop :=
  ∀ (v : V K n) (x : (A K n)), x ∈ U → ι K v * x ∈ U

private theorem step_stable {U : (Submodule K (A K n))} (h : stable U) (x : candidates U) :
    stable (extend U x.val) := by
  intro v z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [mul_add, mul_smul_comm]
  exact (show U ≤ extend U x.val from le_sup_left)
    (U.add_mem (h v a ha) (U.smul_mem c (x.property.2 v)))

private def ideal (U : (Submodule K (A K n))) (h : stable U) : (Submodule (A K n) (A K n)) where
  carrier := U
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  smul_mem' := by
    intro a
    change ∀ ⦃x : (A K n)⦄, x ∈ U → a * x ∈ U
    induction a using ExteriorAlgebra.induction with
    | algebraMap c => intro x hx; rw [← Algebra.smul_def]; exact U.smul_mem c hx
    | ι v => exact fun {x} hx => h v x hx
    | mul a b ha hb => intro x hx; rw [mul_assoc]; exact ha (hb hx)
    | add a b ha hb => intro x hx; rw [add_mul]; exact U.add_mem (ha hx) (hb hx)

private theorem witness [Finite K] {U : (Submodule K (A K n))} (h : stable U) (I : (Submodule (A K n) (A K n)))
    (hne : ∃ x ∈ I, x ∉ U) : ∃ x : candidates U, x.val ∈ I := by
  classical
  have aux (s : Finset (V K n)) :
      ∃ x ∈ I, x ∉ U ∧ ∀ v ∈ s, ι K v * x ∈ U := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx,hxu⟩ := hne
      exact ⟨x,hx,hxu,by simp⟩
    | @insert v s _ ih =>
      obtain ⟨x,hx,hxu,hs⟩ := ih
      by_cases hv : ι K v * x ∈ U
      · refine ⟨x,hx,hxu,?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv
        · exact hs w hw
      refine ⟨ι K v * x, I.smul_mem _ hx, hv, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [← mul_assoc, ι_sq_zero, zero_mul]; exact U.zero_mem
      · rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := K) w v),
          neg_mul, mul_assoc]
        exact U.neg_mem (h v _ (hs w hw))
  let := Fintype.ofFinite (V K n)
  obtain ⟨x,hx,hxu,hs⟩ := aux Finset.univ
  exact ⟨⟨x,hxu,fun v => hs v (Finset.mem_univ _)⟩,hx⟩

private abbrev targets (U : (Submodule K (A K n))) (D : Set (A K n)) :=
  {I : (Submodule (A K n) (A K n)) // U ≤ I.restrictScalars K ∧ ∀ y ∈ D, y ∉ I}

private abbrev child (num : (A K n) ↪ ℕ) (U : (Submodule K (A K n))) (D : Set (A K n)) (x : candidates U) :=
  targets (extend U x.val) (exclude num U D x.val)

private theorem contains {num : (A K n) ↪ ℕ} {U : (Submodule K (A K n))} {D : Set (A K n)} {x : candidates U}
    (I : child num U D x) : x.val ∈ I.val :=
  I.property.1 (show x.val ∈ extend U x.val from
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))

private theorem split_count [Finite K] [Finite (A K n)] (num : (A K n) ↪ ℕ) (U : (Submodule K (A K n)))
    (D : Set (A K n)) (h : stable U) (ok : ¬ ∃ x ∈ U, x ∈ D) :
    Nat.card (targets U D) = 1 + ∑ᶠ x : candidates U, Nat.card (child num U D x) := by
  classical
  let := Fintype.ofFinite (candidates U)
  let f : Unit ⊕ (Σ x : candidates U, child num U D x) → targets U D
    | .inl _ => ⟨ideal U h, le_rfl, fun y hy hU => ok ⟨y,hU,hy⟩⟩
    | .inr ⟨x,I⟩ => ⟨I.val, le_trans (show U ≤ extend U x.val from le_sup_left) I.property.1,
        fun y hy => I.property.2 y (Or.inl hy)⟩
  have inj : Function.Injective f := by
    rintro (⟨⟩ | ⟨x,I⟩) (⟨⟩ | ⟨y,J⟩) he
    · rfl
    · have e : ideal U h = J.val := congrArg Subtype.val he
      exact (y.property.1 (show y.val ∈ ideal U h from e.symm ▸ contains J)).elim
    · have e : I.val = ideal U h := congrArg Subtype.val he
      exact (x.property.1 (show x.val ∈ ideal U h from e ▸ contains I)).elim
    · have e : I.val = J.val := congrArg Subtype.val he
      have ex : x = y := by
        apply Subtype.ext
        apply num.injective
        apply le_antisymm
        · by_contra! hlt
          exact I.property.2 _ (Or.inr ⟨y.property,hlt⟩) (e.symm ▸ contains J)
        · by_contra! hlt
          exact J.property.2 _ (Or.inr ⟨x.property,hlt⟩) (e ▸ contains I)
      subst y
      rw [show I = J from Subtype.ext e]
  have surj : Function.Surjective f := by
    intro I
    by_cases he : I.val ≤ ideal U h
    · exact ⟨.inl (), Subtype.ext (le_antisymm (show ideal U h ≤ I.val from
        fun _ hy => I.property.1 hy) he)⟩
    have hne : ∃ x ∈ I.val, x ∉ U := by
      by_contra! hall
      exact he (fun x hx => hall x hx)
    obtain ⟨z,hz⟩ := witness h I.val hne
    let s := Finset.univ.filter (fun x : candidates U => x.val ∈ I.val)
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image (fun x => num x.val)
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
    have hle : extend U x.val ≤ I.val.restrictScalars K :=
      sup_le I.property.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Finset.mem_filter.mp hx).2)
    refine ⟨.inr ⟨x,⟨I.val,hle,?_⟩⟩,rfl⟩
    rintro y (hy | ⟨hy,hlt⟩) hi
    · exact I.property.2 _ hy hi
    · exact not_lt_of_ge (hmin ⟨y,hy⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) hlt
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm, Nat.card_sum,
    Nat.card_sigma, finsum_eq_sum_of_fintype]
  simp

private theorem grow [Module.Finite K (A K n)] {U : (Submodule K (A K n))} (x : candidates U) :
    Module.finrank K U < Module.finrank K (extend U x.val) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge le_sup_left (fun he => x.property.1 ?_)
  exact he (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))

private theorem solve [Finite K] [Finite (A K n)] [Module.Finite K (A K n)] (num : (A K n) ↪ ℕ)
    (k : ℕ) (U : (Submodule K (A K n))) (D : Set (A K n)) (h : stable U)
    (bound : Module.finrank K (A K n) ≤ Module.finrank K U + k) :
    Nat.card (targets U D) = count num k U D := by
  classical
  induction k generalizing U D with
  | zero =>
    rw [count]
    split
    · next bad =>
        obtain ⟨x,hx,hd⟩ := bad
        have : IsEmpty (targets U D) := ⟨fun I => I.property.2 x hd (I.property.1 hx)⟩
        simp
    · next ok =>
        rw [split_count num U D h ok]
        have : IsEmpty (candidates U) := by
          constructor
          intro x
          have hx := grow x
          have hu := (extend U x.val).finrank_le
          omega
        let := Fintype.ofFinite (candidates U)
        rw [finsum_eq_sum_of_fintype]
        have hz : (∑ x : candidates U, Nat.card (child num U D x)) = 0 :=
          Finset.sum_eq_zero fun x _ => isEmptyElim x
        rw [hz, add_zero]
  | succ k ih =>
    rw [count]
    split
    · next bad =>
        obtain ⟨x,hx,hd⟩ := bad
        have : IsEmpty (targets U D) := ⟨fun I => I.property.2 x hd (I.property.1 hx)⟩
        simp
    · next ok =>
        rw [split_count num U D h ok]
        congr 1
        apply finsum_congr
        intro x
        apply ih _ _ (step_stable h x)
        have hx := grow x
        omega

end OMA.S_mo_350198_c2

open OMA.S_mo_350198_c2

theorem OMA.solution : type_of% @OMA.S_mo_350198_c2.main := by
  intro K inst fin n num
  let b := (Pi.basisFun K (Fin n)).ExteriorAlgebra
  let := Module.Finite.of_basis b
  let := Module.finite_of_finite K (M := A K n)
  let e : Submodule (A K n) (A K n) ≃ targets (K := K) (n := n) ⊥ ∅ :=
    { toFun := fun I => ⟨I,bot_le,by simp⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  apply solve
  · intro v x hx
    have hx0 : x = 0 := hx
    rw [hx0, mul_zero]
    exact Submodule.zero_mem _
  · rw [Module.finrank_eq_card_basis b, Fintype.card_finset, Fintype.card_fin]
    exact Nat.le_add_left _ _
