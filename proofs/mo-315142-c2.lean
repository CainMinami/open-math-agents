import OMAStatements.S_mo_315142_c2

namespace OMA.S_mo_315142_c2

variable {G : Type} [NonUnitalNonAssocRing G] [Module ℂ G] [Module ℚ G]
  [SMulCommClass ℂ G G] [IsScalarTower ℂ G G] [IsScalarTower ℚ ℂ G]
  {P : Bool → Submodule ℂ G} {H : Submodule ℂ G}

private theorem inner (b : BasicClassical P) (f : Module.End ℂ G)
    (hf : f ∈ Submonoid.closure (generators (P false))) :
    (∀ x y, f (x * y) = f x * f y) ∧ (∀ i, ∀ y ∈ P i, f y ∈ P i) := by
  induction hf using Submonoid.closure_induction with
  | one => exact ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | mul f g _ _ hf hg =>
    refine ⟨fun x y => ?_, fun i y hy => hf.2 i _ (hg.2 i y hy)⟩
    change f (g (x * y)) = f (g x) * f (g y)
    rw [hg.1, hf.1]
  | mem f h =>
    obtain ⟨x, hx, hn, rfl⟩ := h
    refine ⟨Module.End.exp_mul_of_derivation ℂ G _ (b.evenJacobi x hx) hn, ?_⟩
    intro i y hy
    let D := LinearMap.mulLeft ℂ x
    have hp (n : ℕ) : (D ^ n) y ∈ P i := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        simpa [D] using b.grade false i x hx _ ih
    rw [IsNilpotent.exp, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro n _
    rw [LinearMap.smul_apply]
    exact (P i).smul_of_tower_mem _ (hp n)

variable [FiniteDimensional ℂ G]

private theorem transport (b : BasicClassical P) (w : H ≃ₗ[ℂ] H)
    (hw : w ∈ weylGroup (P false) H) (i : Bool) (a : Module.Dual ℂ H) :
    Module.finrank ℂ (weightSpace H (P i) (w.symm.dualMap a)) =
      Module.finrank ℂ (weightSpace H (P i) a) := by
  obtain ⟨F, hF, hwF⟩ := hw
  obtain ⟨hm, hg⟩ := inner b F.toLinearMap hF
  change ∀ x y, F (x * y) = F x * F y at hm
  have hs : (P i).map F.toLinearMap = P i := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (F.submoduleMap (P i)).finrank_eq.symm
    rintro _ ⟨x, hx, rfl⟩
    exact hg i x hx
  have he : (weightSpace H (P i) a).map F.toLinearMap =
      weightSpace H (P i) (w.symm.dualMap a) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, ex⟩, rfl⟩
      refine ⟨hg i x hx, fun h => ?_⟩
      change (h : G) * F x = a (w.symm h) • F x
      have eq := congrArg F (ex (w.symm h))
      rwa [hm, hwF, w.apply_symm_apply, map_smul] at eq
    · rintro ⟨hy, ey⟩
      rw [← hs] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, ⟨hx, fun h => F.injective ?_⟩, rfl⟩
      rw [hm, hwF, map_smul]
      have eq := ey (w h)
      change (w h : G) * F x = a (w.symm (w h)) • F x at eq
      rwa [w.symm_apply_apply] at eq
  rw [← he]
  exact (F.submoduleMap _).finrank_eq.symm

open Classical in
private theorem changeSum {U : Submodule ℂ G} {p : Multiset (Module.Dual ℂ H)}
    (hp : PositiveHalf H U p) (W : Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ H)
    (hw : ∀ a, Module.finrank ℂ (weightSpace H U (W a)) =
      Module.finrank ℂ (weightSpace H U a)) :
    W p.sum = p.sum - (p - p.map W).sum - (p - p.map W).sum := by
  let q := p.map W
  have bal (a : Module.Dual ℂ H) :
      q.count a + q.count (-a) = p.count a + p.count (-a) := by
    obtain ⟨t, rfl⟩ := W.surjective a
    unfold q
    rw [← map_neg, Multiset.count_map_eq_count' _ _ W.injective,
      Multiset.count_map_eq_count' _ _ W.injective, map_neg, hp, hp, hw, map_eq_zero_iff W W.injective]
  have neg : q - p = (p - q).map Neg.neg := by
    apply Multiset.ext.mpr
    intro a
    have e := Multiset.count_map_eq_count' Neg.neg (p - q) neg_injective (-a)
    rw [neg_neg] at e
    rw [e, Multiset.count_sub, Multiset.count_sub]
    have := bal a
    omega
  have add : q + (p - q) = p + (q - p) := by
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  have eq := congrArg Multiset.sum add
  rw [Multiset.sum_add, Multiset.sum_add, neg] at eq
  have en : ((p - q).map Neg.neg).sum = -(p - q).sum := by
    simpa using (Multiset.sum_map_neg (m := p - q) (f := id))
  rw [en] at eq
  rw [map_multiset_sum]
  change q.sum = p.sum - (p - q).sum - (p - q).sum
  rw [eq_sub_iff_add_eq, eq, sub_eq_add_neg]

end OMA.S_mo_315142_c2

open OMA.S_mo_315142_c2

theorem OMA.solution : type_of% @OMA.S_mo_315142_c2.main := by
  intro G _ _ _ _ _ _ _ P H even odd w b _ he ho hw
  dsimp only
  have h := transport b w hw
  refine ⟨h, ?_⟩
  rw [map_smul, map_sub, changeSum he _ (h false), changeSum ho _ (h true)]
  module
