import OMAStatements.S_mo_389042_c2

open NumberField NumberField.IsCMField NumberField.Units OMA.S_mo_389042_c2
noncomputable section
namespace CMUnitCalculation

variable (L : Type) [Field L] [NumberField L]

private def dirichletMap :
    torsion L × Multiplicative (Fin (rank L) → ℤ) →* (𝓞 L)ˣ where
  toFun p := p.1.val * ∏ i, fundSystem L i ^ (p.2.toAdd i)
  map_one' := by simp
  map_mul' p q := by simp [zpow_add, Finset.prod_mul_distrib, mul_mul_mul_comm]

private theorem dirichletBij : Function.Bijective (dirichletMap L) := by
  have h (x : (𝓞 L)ˣ) : ∃! p, x = dirichletMap L p := exist_unique_eq_mul_prod L x
  exact ⟨fun p q e => (h _).unique rfl e, fun x => (h x).exists.imp fun _ e => e.symm⟩

private theorem squareProd (G H : Type) [CommGroup G] [CommGroup H] :
    (powMonoidHom (α := G × H) 2).range =
    (powMonoidHom (α := G) 2).range.prod (powMonoidHom (α := H) 2).range := by
  ext ⟨g,h⟩
  constructor
  · rintro ⟨⟨a,b⟩, he⟩
    exact ⟨⟨a,congrArg Prod.fst he⟩,⟨b,congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), Prod.ext ha hb⟩

private theorem squareIndex :
    (powMonoidHom (α := (𝓞 L)ˣ) 2).range.index = 2 ^ (rank L + 1) := by
  let e := MulEquiv.ofBijective (dirichletMap L) (dirichletBij L)
  rw [← e.map_range_powMonoidHom 2, Subgroup.index_map_equiv, squareProd,
    Subgroup.index_prod, IsCyclic.index_powMonoidHom_range,
    Nat.gcd_eq_right (show 2 ∣ Nat.card (torsion L) from (even_torsionOrder L).two_dvd), pow_succ, mul_comm]
  congr 1
  simpa using! AddSubgroup.index_range_nsmul (Fin (rank L) → ℤ) 2

variable [IsCMField L]

private theorem normKer : (unitNorm L).ker = torsion L := by
  ext u
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  change u * unitsComplexConj L u = 1 ↔ _
  constructor
  · intro h
    apply (mem_torsion L).mpr
    intro w
    have he := congrArg (fun v : (𝓞 L)ˣ => w (v : L)) h
    change w ((u : L) * complexConj L (u : L)) = w 1 at he
    rw [map_mul, infinitePlace_complexConj, map_one] at he
    nlinarith [pos_at_place u w]
  · intro hu
    rw [show unitsComplexConj L u = u⁻¹ from unitsComplexConj_torsion L ⟨u,hu⟩,
      mul_inv_cancel]

private theorem tateIndex :
    indexRealUnits L * Nat.card (tateH0 L) = 2 ^ (rank (maximalRealSubfield L) + 1) := by
  have hm : (realUnits L).map (unitNorm L) =
      (powMonoidHom (α := realUnits L) 2).range := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨⟨u,hu⟩, Subtype.ext ?_⟩
      change u ^ 2 = u * unitsComplexConj L u
      rw [(unitsComplexConj_eq_self_iff L u).mpr hu, pow_two]
    · rintro ⟨u,rfl⟩
      refine ⟨u.val,u.property,Subtype.ext ?_⟩
      change u.val * unitsComplexConj L u.val = u.val ^ 2
      rw [(unitsComplexConj_eq_self_iff L _).mpr u.property, pow_two]
  let K := maximalRealSubfield L
  let f := (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom
  have hi : Function.Injective f := by
    intro a b h
    apply RingOfIntegers.ext
    apply (algebraMap K L).injective
    exact congrArg (fun t : 𝓞 L => (t : L)) h
  let e : (𝓞 K)ˣ ≃* realUnits L := MonoidHom.ofInjective (Units.map_injective hi)
  change (realUnits L ⊔ torsion L).index * (unitNorm L).range.index = _
  rw [← normKer L, ← Subgroup.index_map, hm, ← e.map_range_powMonoidHom 2,
    Subgroup.index_map_equiv, squareIndex]

private theorem hilbert (z : torsion L) : ∃ x : Lˣ, represents L x z := by
  by_cases h : 1 + (z.val : L) = 0
  · have hn : ∃ t : L, t ≠ complexConj L t := by
      by_contra! he
      exact complexConj_ne_one L (AlgEquiv.ext fun t => (he t).symm)
    obtain ⟨t, ht⟩ := hn
    let x := Units.mk0 (t - complexConj L t) (sub_ne_zero.mpr ht)
    refine ⟨x, (div_eq_iff ((map_ne_zero (complexConj L)).mpr x.ne_zero)).mpr ?_⟩
    change t - complexConj L t = (z.val : L) * complexConj L (t - complexConj L t)
    rw [map_sub, complexConj_apply_apply, show (z.val : L) = -1 by linear_combination h]
    ring
  · let x := Units.mk0 (1 + (z.val : L)) h
    refine ⟨x, (div_eq_iff ((map_ne_zero (complexConj L)).mpr x.ne_zero)).mpr ?_⟩
    change 1 + (z.val : L) = (z.val : L) * complexConj L (1 + (z.val : L))
    rw [map_add, map_one, complexConj_torsion, mul_add, mul_one,
      mul_inv_cancel₀ (coe_ne_zero z.val), add_comm]

private theorem sameClass (x y : Lˣ) (z w : torsion L)
    (hx : represents L x z) (hy : represents L y w) :
    ((QuotientGroup.mk z : unitH1 L) = QuotientGroup.mk w ↔
        ∃ (u : (𝓞 L)ˣ) (a : Lˣ), complexConj L (a : L) = (a : L) ∧
          (y : L) = (x : L) * (u : L) * (a : L)) := by
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  apply exists_congr
  intro u
  rw [eq_inv_mul_iff_mul_eq, Subtype.ext_iff, ← (NumberField.Units.coe_injective L).eq_iff]
  simp only [Subgroup.coe_mul, unitsMulComplexConjInv_apply, NumberField.Units.coe_mul,
    map_units_inv]
  change (z.val : L) * ((u : L) * (complexConj L (u : L))⁻¹) = (w.val : L) ↔ _
  unfold represents at hx hy
  rw [← hx, ← hy, ← div_eq_mul_inv, div_mul_div_comm, ← map_mul]
  have hu := coe_ne_zero u
  have hx' := x.ne_zero
  have hy' := y.ne_zero
  constructor
  · intro he
    let a := Units.mk0 ((y : L) / ((x : L) * (u : L))) (div_ne_zero hy' (mul_ne_zero hx' hu))
    refine ⟨a, ?_, (mul_div_cancel₀ _ (mul_ne_zero hx' hu)).symm⟩
    change complexConj L ((y : L) / ((x : L) * (u : L))) = (y : L) / ((x : L) * (u : L))
    rw [map_div₀, div_eq_div_iff ((map_ne_zero (complexConj L)).mpr (mul_ne_zero hx' hu)) (mul_ne_zero hx' hu)]
    rw [div_eq_div_iff ((map_ne_zero (complexConj L)).mpr (mul_ne_zero hx' hu)) ((map_ne_zero (complexConj L)).mpr hy')] at he
    exact (mul_comm _ _).trans he
  · rintro ⟨a,ha,he⟩
    rw [he, map_mul (complexConj L) ((x : L) * (u : L)), ha, mul_div_mul_right _ _ a.ne_zero]

end CMUnitCalculation

open CMUnitCalculation

theorem OMA.solution : type_of% @OMA.S_mo_389042_c2.main := by
  intro L _ _ _
  exact ⟨normKer L, indexRealUnits_mul_eq L, tateIndex L, hilbert L, sameClass L⟩
end
