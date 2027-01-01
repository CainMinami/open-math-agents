import OMAStatements.S_mo_209806_c2

namespace OMA.S_mo_209806_c2

variable {n p : ℕ}

/- The regular permutation representation makes the tests at each level finite. -/
private theorem finiteLevel (d : ℕ) :
    {i : Index n p | i.N.index = d}.Finite := by
  let f := fun i : Index n p => i.N
  have hf : Function.Injective f := by
    rintro ⟨N, _, _⟩ ⟨M, _, _⟩ (h : N = M)
    cases h
    rfl
  let K := fun t : Fin n → Equiv.Perm (Fin d) => (FreeGroup.lift t).ker
  refine ((Set.finite_range K).preimage hf.injOn).subset ?_
  intro i hi
  have : Finite (Q i) := i.finite
  have hd : Nat.card (Q i) = d := hi
  let e : Q i ≃ Fin d := (Finite.equivFin (Q i)).trans (finCongr hd)
  let g := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (Q i) (Q i))
  have hg : Function.Injective g := by
    intro a b hab
    have h := e.permCongrHom.injective hab
    have h' : a * 1 = b * 1 := congrArg (fun σ : Equiv.Perm (Q i) => σ 1) h
    simpa using h'
  let q := QuotientGroup.mk' i.N
  refine ⟨FreeGroup.lift.symm (g.comp q), ?_⟩
  dsimp only [K, f]
  rw [Equiv.apply_symm_apply, MonoidHom.ker_comp_of_injective q g hg]
  exact QuotientGroup.ker_mk' _

private theorem common (i j : Index n p) :
    ∃ l : Index n p, l.N ≤ i.N ∧ l.N ≤ j.N := by
  have : Finite (Q i) := i.finite
  have : Finite (Q j) := j.finite
  let f := (QuotientGroup.mk' i.N).prod (QuotientGroup.mk' j.N)
  have hp : IsPGroup p (Q i × Q j) := by
    obtain ⟨a, ha⟩ := isPGroup_iff_card_dvd_pow.mp i.pgroup
    obtain ⟨b, hb⟩ := isPGroup_iff_card_dvd_pow.mp j.pgroup
    apply IsPGroup.of_card_dvd_pow (n := a+b)
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_dvd_mul ha hb
  let e := QuotientGroup.quotientKerEquivRange f
  have hker : f.ker = i.N ⊓ j.N := by
    unfold f
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  refine ⟨⟨f.ker, Finite.of_equiv _ e.symm.toEquiv,
    (hp.to_subgroup f.range).of_equiv e.symm⟩, ?_, ?_⟩
  · change f.ker ≤ i.N
    rw [hker]
    exact inf_le_left
  · change f.ker ≤ j.N
    rw [hker]
    exact inf_le_right

private theorem refineFinite (s : Set (Index n p)) (hs : s.Finite) :
    ∃ l : Index n p, ∀ i ∈ s, l.N ≤ i.N := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨⟨⊤, inferInstance, ?_⟩, by simp⟩
    intro g
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (⊤ : Subgroup (Word n)) g
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top _)
  | @insert i s _ _ ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨l, hi, hl⟩ := common i j
    refine ⟨l, ?_⟩
    intro t ht
    rcases ht with rfl | ht
    · exact hi
    · exact hl.trans (hj t ht)

private theorem approximate (x : tuples n p) (m : ℕ) :
    ∃ a : Word n, ∀ k ≤ m, ∀ i : Index n p, i.N.index = p ^ k →
      QuotientGroup.mk' i.N a = x.val i := by
  have hs := (Set.finite_Iic m).biUnion
    (fun k _ => finiteLevel (n := n) (p := p) (p ^ k))
  obtain ⟨l, hl⟩ := refineFinite _ hs
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective l.N (x.val l)
  refine ⟨a, ?_⟩
  intro k hk i hi
  have h := hl i (Set.mem_biUnion hk hi)
  have ht := x.property l i h
  rw [← ha] at ht
  exact ht

private def leftPart (a : ℕ → Word n) : ℕ → Word n
  | 0 => 1
  | k + 1 => if k % 2 = 0 then leftPart a k
      else a (k+1) * (a k)⁻¹ * leftPart a k

private theorem splitStream (a : ℕ → Word n) (ha : Stable n p a) :
    ∃ b c : Letter n p, ∀ k, b.val k * c.val k = a k := by
  have hb : Stable n p (leftPart a) := by
    intro k i hi m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [leftPart]
      split
      · exact ih
      · rw [map_mul, map_mul, map_inv, ha k i hi (m+1) (by omega),
            ha k i hi m hm, mul_inv_cancel, one_mul, ih]
  let c := fun k => (leftPart a k)⁻¹ * a k
  have hc : Stable n p c := by
    intro k i hi m hm
    unfold c
    rw [map_mul, map_inv, hb k i hi m hm, ha k i hi m hm, map_mul, map_inv]
  refine ⟨⟨leftPart a, hb, 0, by decide, ?_⟩, ⟨c, hc, 1, by decide, ?_⟩, ?_⟩
  · intro k hk
    rw [leftPart, if_pos hk]
  · intro k hk
    unfold c
    rw [leftPart, if_neg (show k % 2 ≠ 0 by omega)]
    group
  · intro k
    exact mul_inv_cancel_left _ _

private theorem levels (hp : Nat.Prime p) (i : Index n p) :
    ∃ k : ℕ, i.N.index = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Q i) := i.finite
  exact IsPGroup.iff_card.mp i.pgroup

variable (d : Index n p → ℕ) (hd : ∀ i, i.N.index = p ^ d i)

private def realize (d : Index n p → ℕ) (hd : ∀ i, i.N.index = p ^ d i)
    (a : Letter n p) : tuples n p := by
  refine ⟨fun i => QuotientGroup.mk' i.N (a.val (d i)), ?_⟩
  intro i j h
  change transition i j h (QuotientGroup.mk' i.N (a.val (d i))) =
    QuotientGroup.mk' j.N (a.val (d j))
  rw [← a.property.1 _ i (hd i) (max (d i) (d j)) (le_max_left _ _),
      ← a.property.1 _ j (hd j) (max (d i) (d j)) (le_max_right _ _)]
  rfl

private theorem coordinate (i : Index n p) (k : ℕ) (hk : i.N.index = p ^ k)
    (w : FreeGroup (Letter n p)) :
    (FreeGroup.lift (realize d hd) w).val i = QuotientGroup.mk' i.N (substAt k w) := by
  let proj : tuples n p →* Q i :=
    { toFun := fun x => x.val i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : proj.comp (FreeGroup.lift (realize d hd)) =
      (QuotientGroup.mk' i.N).comp (substAt (n := n) (p := p) k) := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, substAt, FreeGroup.lift_apply_of]
    change QuotientGroup.mk' i.N (a.val (d i)) = QuotientGroup.mk' i.N (a.val k)
    rw [← a.property.1 _ i (hd i) (max (d i) k) (le_max_left _ _),
        ← a.property.1 _ i hk (max (d i) k) (le_max_right _ _)]
  exact DFunLike.congr_fun he w

private theorem onto : Function.Surjective (FreeGroup.lift (realize d hd)) := by
  intro x
  choose a ha using approximate x
  have hs : Stable n p a := by
    intro k i hi m hm
    rw [ha m k hm i hi, ha k k le_rfl i hi]
  obtain ⟨b, c, hbc⟩ := splitStream a hs
  refine ⟨FreeGroup.of b * FreeGroup.of c, ?_⟩
  apply Subtype.ext
  funext i
  rw [coordinate d hd i (d i) (hd i)]
  simp only [substAt, map_mul, FreeGroup.lift_apply_of]
  rw [← map_mul, hbc, ha _ _ le_rfl i (hd i)]

private theorem relations :
    Subgroup.normalClosure (relators n p) = (FreeGroup.lift (realize d hd)).ker := by
  let f := FreeGroup.lift (realize d hd)
  have he : relators n p = (f.ker : Set (FreeGroup (Letter n p))) := by
    ext w
    change (∀ k (i : Index n p), i.N.index = p ^ k → substAt k w ∈ i.N) ↔ f w = 1
    constructor
    · intro hw
      apply Subtype.ext
      funext i
      change (FreeGroup.lift (realize d hd) w).val i = 1
      rw [coordinate d hd i (d i) (hd i)]
      exact (QuotientGroup.eq_one_iff _).mpr (hw _ i (hd i))
    · intro hw k i hk
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' i.N (substAt k w) = 1
      rw [← coordinate d hd i k hk]
      exact congrArg (fun x : tuples n p => x.val i) hw
  rw [he]
  exact Subgroup.normalClosure_eq_self _

end OMA.S_mo_209806_c2

open OMA.S_mo_209806_c2

theorem OMA.solution : type_of% @OMA.S_mo_209806_c2.main := by
  intro n p _ hp
  choose d hd using levels (n := n) hp
  change Nonempty ((FreeGroup (Letter n p) ⧸ Subgroup.normalClosure (relators n p)) ≃*
    tuples n p)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (relations d hd)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onto d hd))⟩
