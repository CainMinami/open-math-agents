import OMAStatements.S_mo_331472_c2

open Polynomial OMA.S_mo_331472_c2
namespace DivisorProof
noncomputable section
variable {k : Type} {n : ℕ}

private theorem splitInf (D : Multiset (P1 k)) :
    ∃ (s : Multiset k) (m : ℕ), D = s.map some + Multiset.replicate m none := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons a D ih =>
    obtain ⟨s,m,rfl⟩ := ih
    cases a with
    | none => exact ⟨s, m+1, by simp [Multiset.replicate_succ]⟩
    | some b => exact ⟨b ::ₘ s, m, by simp⟩

private theorem affine (s : Multiset k) (m : ℕ) :
    (s.map some + Multiset.replicate m none).filterMap id = s := by
  have h : (Multiset.replicate m (none : Option k)).filterMap id = 0 := by
    induction m with
    | zero => simp
    | succ m ih => simp [Multiset.replicate_succ, ih]
  rw [Multiset.filterMap_add, h, add_zero, Multiset.filterMap_map]
  exact Multiset.filterMap_some _

variable [Field k] [IsAlgClosed k]

private def divisor (L : LinearSystem k n) : DivN k n :=
  ⟨L.rep.val.roots.map some + Multiset.replicate (n - L.rep.val.natDegree) none, by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      ← (IsAlgClosed.splits L.rep.val).natDegree_eq_card_roots]
    exact Nat.add_sub_of_le (natDegree_le_of_degree_le (mem_degreeLE.mp L.rep.property))⟩

private theorem formula (p : degreeLE k n) (hp : p ≠ 0) :
    (divisor (n := n) (Projectivization.mk k p hp)).val =
      p.val.roots.map some + Multiset.replicate (n - p.val.natDegree) none := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k p hp
  simp only [divisor, ← ha, Units.smul_def, Submodule.coe_smul_of_tower]
  rw [(IsAlgClosed.splits ((a : k) • p.val)).natDegree_eq_card_roots,
    roots_smul_nonzero _ a.ne_zero, (IsAlgClosed.splits p.val).natDegree_eq_card_roots]

private theorem divisor_inj : Function.Injective (divisor (k := k) (n := n)) := by
  intro L M h
  have hr := congrArg (fun D : DivN k n => D.val.filterMap id) h
  simp only [divisor, affine] at hr
  have hm : M.rep.val ≠ 0 := fun e => M.rep_nonzero (Subtype.ext e)
  have hc : M.rep.val.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hm
  rw [← L.mk_rep, ← M.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨L.rep.val.leadingCoeff * (M.rep.val.leadingCoeff)⁻¹, Subtype.ext ?_⟩
  change (_ : k) • M.rep.val = L.rep.val
  calc
    _ = (L.rep.val.leadingCoeff * (M.rep.val.leadingCoeff)⁻¹) •
        (M.rep.val.leadingCoeff • (M.rep.val.roots.map (X - C ·)).prod) := by
          rw [smul_eq_C_mul M.rep.val.leadingCoeff, ← (IsAlgClosed.splits M.rep.val).eq_prod_roots]
    _ = _ := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, ← hr, smul_eq_C_mul]
      exact (IsAlgClosed.splits L.rep.val).eq_prod_roots.symm

private theorem divisor_surj : Function.Surjective (divisor (k := k) (n := n)) := by
  rintro ⟨D,hD⟩
  obtain ⟨s,m,rfl⟩ := splitInf D
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate] at hD
  let p : degreeLE k n := ⟨(s.map (X - C ·)).prod, mem_degreeLE.mpr
    (degree_le_of_natDegree_le (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega))⟩
  have hp : p ≠ 0 := fun h => (monic_multisetProd_X_sub_C s).ne_zero
    (congrArg Subtype.val h)
  refine ⟨Projectivization.mk k p hp, Subtype.ext ?_⟩
  rw [formula]
  simp only [p, roots_multiset_prod_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card,
    show n - s.card = m by omega]

end
section
variable {k : Type} {n : ℕ}

private theorem distinct (x : Config k n) : (forgetOrder k n x).Nodup :=
  (Finset.univ.map x).nodup

private theorem memForget (x : Config k n) (a : P1 k) :
    a ∈ forgetOrder k n x ↔ ∃ i, x i = a := by
  change a ∈ Finset.univ.map x ↔ _
  simp [Finset.mem_map]

private theorem enumerate (D : DivN k n) :
    (∃ x : Config k n, forgetOrder k n x = D.val) ↔ D.val.Nodup := by
  constructor
  · rintro ⟨x,h⟩
    rw [← h]
    exact (Finset.univ.map x).nodup
  intro hd
  let s : Finset (P1 k) := ⟨D.val,hd⟩
  let u : Fin n ≃ ↥s := (Finset.equivFinOfCardEq (s := s) D.property).symm
  let x : Config k n := ⟨fun i => (u i).val, Subtype.val_injective.comp u.injective⟩
  refine ⟨x, (Multiset.Nodup.ext (distinct x) hd).mpr ?_⟩
  intro a
  rw [memForget]
  constructor
  · rintro ⟨i,rfl⟩
    exact (u i).property
  intro ha
  obtain ⟨i,hi⟩ := u.surjective ⟨a,ha⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private theorem fibres (x y : Config k n) :
    forgetOrder k n x = forgetOrder k n y ↔ ∃ σ, relabel k n x σ = y := by
  rw [Multiset.Nodup.ext (distinct x) (distinct y)]
  simp only [memForget]
  constructor
  · intro h
    have hh : ∀ i, ∃ j, x j = y i := fun i => (h (y i)).mpr ⟨i,rfl⟩
    choose u hu using hh
    have hi : Function.Injective u := by
      intro i j hij
      exact y.injective (by rw [← hu, ← hu, hij])
    exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hi),
      Function.Embedding.ext hu⟩
  rintro ⟨σ,rfl⟩ a
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i, congrArg x (σ.apply_symm_apply i)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,rfl⟩

variable [Field k]

private theorem orbitRefl (x : Config k n) : orbit k n x x := by
  refine ⟨⟨Equiv.refl _, LinearEquiv.refl k _, ?_⟩, Function.Embedding.ext (fun _ => rfl)⟩
  intro p
  exact ⟨1, by simp⟩

private theorem orbitSymm {x y : Config k n} (h : orbit k n x y) : orbit k n y x := by
  obtain ⟨⟨g,A,hA⟩,rfl⟩ := h
  refine ⟨⟨g.symm,A.symm,?_⟩, Function.Embedding.ext (fun i => g.symm_apply_apply (x i))⟩
  intro p
  obtain ⟨c,hc⟩ := hA (g.symm p)
  rw [g.apply_symm_apply] at hc
  refine ⟨c⁻¹, A.injective ?_⟩
  rw [A.apply_symm_apply, map_smul, hc, smul_smul]
  simp

private theorem orbitTrans {x y z : Config k n} (h : orbit k n x y) (j : orbit k n y z) :
    orbit k n x z := by
  obtain ⟨⟨g,A,hA⟩,rfl⟩ := h
  obtain ⟨⟨f,B,hB⟩,rfl⟩ := j
  refine ⟨⟨g.trans f,A.trans B,?_⟩, Function.Embedding.ext (fun _ => rfl)⟩
  intro p
  obtain ⟨c,hc⟩ := hA p
  obtain ⟨d,hd⟩ := hB (g p)
  exact ⟨c*d, by rw [LinearEquiv.trans_apply, hc, map_smul, hd, smul_smul]; rfl⟩

private theorem moduli (x y : Config k n) :
    mark k n x = mark k n y ↔ orbit k n x y := by
  constructor
  · intro h
    let P : M0n k n → Prop := Quot.lift (orbit k n x) (by
      intro a b hab
      exact propext ⟨fun ha => orbitTrans ha hab, fun hb => orbitTrans hb (orbitSymm hab)⟩)
    change P (mark k n y)
    rw [← h]
    exact orbitRefl x
  exact Quot.sound

private theorem unordered (x y : Config k n) :
    (∃ g : PGL2 k, (forgetOrder k n x).map g.val = forgetOrder k n y) ↔
      ∃ σ, mark k n (relabel k n x σ) = mark k n y := by
  have act (g : PGL2 k) :
      (forgetOrder k n x).map g.val = forgetOrder k n (move k n g x) := by
    rw [forgetOrder, forgetOrder, Finset.map_val, Finset.map_val, Multiset.map_map]
    rfl
  simp only [act, fibres, moduli, orbit]
  exact ⟨fun ⟨g,σ,h⟩ => ⟨σ,g,h⟩, fun ⟨σ,g,h⟩ => ⟨g,σ,h⟩⟩

end
end DivisorProof

open DivisorProof in
theorem OMA.solution : type_of% @OMA.S_mo_331472_c2.main := by
  intro k inst alg n
  let e : LinearSystem k n ≃ DivN k n :=
    Equiv.ofBijective divisor ⟨divisor_inj, divisor_surj⟩
  let f : Config k n → LinearSystem k n := fun x =>
    e.symm ⟨forgetOrder k n x, by simp [forgetOrder]⟩
  have hf (x) : (e (f x)).val = forgetOrder k n x := by simp [f]
  refine ⟨e, f, formula, hf, ?_, ?_, moduli, ?_⟩
  · intro L
    refine Iff.trans (exists_congr fun x => ?_) (enumerate (e L))
    rw [← e.injective.eq_iff, Subtype.ext_iff, hf]
  · intro x y
    rw [← e.injective.eq_iff, Subtype.ext_iff, hf, hf, fibres]
  · intro x y
    simp only [hf]
    exact unordered x y
