import OMAStatements.S_mo_66194_c2

namespace OMA.S_mo_66194_c2
open NumberField Set
noncomputable section
variable (K : Type) [Field K] [NumberField K]
local instance (i : Idx K) : TopologicalSpace (Res K i) := ⊥
local instance (i : Idx K) : DiscreteTopology (Res K i) := ⟨rfl⟩

private def freePart (q : R K → ℤ) : (𝓞 K)ˣ :=
  ∏ j, Units.fundSystem K j ^ q j

private theorem splitUnit (u : (𝓞 K)ˣ) :
    ∃ (l : Labels K) (q : R K → ℤ), u = rep K l * freePart K q ^ 2 := by
  obtain ⟨⟨ζ, e⟩, he, _⟩ := Units.exist_unique_eq_mul_prod K u
  let b : R K → Fin 2 := fun j => ⟨(e j % 2).toNat, by omega⟩
  refine ⟨(ζ, b), fun j => e j / 2, ?_⟩
  rw [he, rep, freePart, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change _ ^ e j = _ ^ (b j).val * (_ ^ (e j / 2)) ^ (2 : ℕ)
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  dsimp [b]
  omega

omit [NumberField K] in
private theorem posSq (u v : (𝓞 K)ˣ) :
    positive K (u * v ^ 2) ↔ positive K u := by
  apply forall_congr'
  intro σ
  have h : σ ((v.val : 𝓞 K) : K) ≠ 0 :=
    (Units.map (σ.comp (algebraMap (𝓞 K) K)).toMonoidHom v).ne_zero
  simp only [pow_two, Units.val_mul, map_mul]
  exact mul_pos_iff_of_pos_right (mul_self_pos.mpr h)

private def liftExp (q : R K → ℤ) : R K → Residues := fun j => residues (q j)

private theorem evalInt (l : Labels K) (q : R K → ℤ) :
    evaluate K l (liftExp K q) = (diag K (rep K l * freePart K q ^ 2)).val := by
  funext i
  have : Finite ((𝓞 K) ⧸ i.val) := i.val.finiteQuotientOfFreeOfNeBot i.property
  change red K i (rep K l) * _ = red K i (rep K l * freePart K q ^ 2)
  rw [map_mul, map_pow, freePart, map_prod, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hm : ((liftExp K q j (modulus K i)).val : ℤ) = q j % (Nat.card (Res K i) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (modulus K i).property.ne'))
  rw [← zpow_natCast, hm, zpow_mod_natCard, map_zpow, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

private theorem evalCont (l : Labels K) : Continuous (evaluate K l) := by
  apply continuous_pi
  intro i
  let f : (R K → Fin (modulus K i).val) → Res K i := fun b =>
    red K i (rep K l) * ∏ j, (red K i (Units.fundSystem K j) ^ 2) ^ (b j).val
  exact (continuous_of_discreteTopology (f := f)).comp
    (continuous_pi fun j => (continuous_apply (modulus K i)).comp (continuous_apply j))

private theorem params :
    closure (range (liftExp K)) = {a : R K → Residues | ∀ j, a j ∈ Zhat} := by
  change closure (range (Pi.map (fun _ : R K => residues))) = _
  rw [range_piMap, closure_pi_set]
  ext a
  simp [Set.mem_pi, Zhat]

private theorem describe (P : (𝓞 K)ˣ → Prop)
    (hp : ∀ u v, P (u * v ^ 2) ↔ P u) :
    closure (diag K '' {u | P u}) = family K P := by
  let S := (Subtype.val : Hat K → _) '' (diag K '' {u | P u})
  let T := ⋃ l : {l : Labels K // P (rep K l)},
    evaluate K l.val '' closure (range (liftExp K))
  have hT : IsClosed T :=
    isClosed_iUnion_of_finite fun l =>
      (isClosed_closure.isCompact.image (evalCont K l.val)).isClosed
  have hST : S ⊆ T := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨l, q, eq⟩ := splitUnit K u
    rw [eq] at hu ⊢
    exact mem_iUnion.mpr ⟨⟨l, (hp _ _).mp hu⟩, liftExp K q, subset_closure
      (mem_range_self q), evalInt K l q⟩
  ext x
  rw [closure_subtype]
  constructor
  · intro hx
    obtain ⟨l, a, ha, e⟩ := mem_iUnion.mp (show x.val ∈ T from closure_minimal hST hT hx)
    rw [params] at ha
    exact ⟨l.val, l.property, a, ha, e⟩
  · rintro ⟨l, hl, a, ha, e⟩
    have hs : evaluate K l '' range (liftExp K) ⊆ S := by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, (hp _ (freePart K q)).mpr hl, rfl⟩, (evalInt K l q).symm⟩
    apply closure_mono hs
    apply image_closure_subset_closure_image (evalCont K l)
    rw [params]
    exact ⟨a, ha, e⟩
end
end OMA.S_mo_66194_c2

open OMA.S_mo_66194_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_66194_c2.main := by
  intro K _ _
  refine ⟨?_, describe K (positive K) (posSq K)⟩
  simpa using describe K (fun _ => True) (fun _ _ => Iff.rfl)
