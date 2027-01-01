import OMAStatements.S_mo_416285_c2

namespace OMA.S_mo_416285_c2
noncomputable section
open MvPowerSeries
variable {k : Type} [Field k]

def pairCoeff (F : Series k) : Row k →ₗ[k] k :=
  Finsupp.linearCombination k (fun n => coeff n F)

@[simp] theorem onEntry (F : Series k) (n : Idx) :
    pairCoeff F (entry n) = coeff n F := by
  simp [pairCoeff, entry]

theorem onDiff (F : Series k) (i : Bool) (n : Idx) :
    pairCoeff F (diffEntry i n) = coeff n (pderiv k i F) := by
  simp only [diffEntry, map_smul, onEntry, smul_eq_mul, coeff_pderiv, mul_comm]

theorem onConv (C F G : Series k) (v : Idx → Row k)
    (h : ∀ n, pairCoeff F (v n) = coeff n G) (n : Idx) :
    pairCoeff F (conv C v n) = coeff n (C * G) := by
  simp only [conv, map_sum, map_smul, h, smul_eq_mul, coeff_mul]

theorem onShift (F : Series k) (m : Idx) (i : Bool) (n : Idx) :
    pairCoeff F (shift m i n) = coeff n (monomial m 1 * pderiv k i F) := by
  rw [shift, coeff_monomial_mul]
  split <;> simp [onDiff]

def coords (r : Idx → Row k) : Data r ≃ₗ[k] (Space r →ₗ[k] k) :=
  (Module.Basis.ofVectorSpace k (Space r)).constr k

theorem generatedPair (r : Idx → Row k) (a : Data r) :
    pairCoeff (generate r a) = (coords r a).comp (relations r).mkQ := by
  apply Finsupp.lhom_ext
  intro n b
  have he : Finsupp.single n b = b • (entry (k := k) n) := by
    simp [entry, Finsupp.smul_single]
  rw [he, map_smul, map_smul, onEntry]
  rfl

theorem genInj (r : Idx → Row k) : Function.Injective (generate r) := by
  intro a b hab
  apply (coords r).injective
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (relations r).mkQ_surjective x
  have h := congrArg pairCoeff hab
  rw [generatedPair, generatedPair] at h
  exact LinearMap.congr_fun h v

theorem genZero (r : Idx → Row k) : generate r 0 = 0 := by
  apply MvPowerSeries.ext
  intro n
  change coords r 0 ((relations r).mkQ (entry n)) = coeff n (0 : Series k)
  rw [(coords r).map_zero, LinearMap.zero_apply, map_zero]

theorem genRange (r : Idx → Row k) (F : Series k) :
    (∃ a, generate r a = F) ↔ relations r ≤ LinearMap.ker (pairCoeff F) := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [generatedPair]
    intro x hx
    have hz : (relations r).mkQ x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp [LinearMap.mem_ker, hz]
  · intro h
    let L := (relations r).liftQ (pairCoeff F) h
    refine ⟨(coords r).symm L, MvPowerSeries.ext fun n => ?_⟩
    change coords r ((coords r).symm L) ((relations r).mkQ (entry n)) = coeff n F
    rw [LinearEquiv.apply_symm_apply]
    exact onEntry F n

theorem classify (A B : Series k) (R : Series k → Idx → Row k)
    (h : ∀ H F n, pairCoeff F (R H n) = coeff n (D A B F - H * F)) :
    Classifies A B R := by
  have rangeEq (H F : Series k) :
      (∃ a, generate (R H) a = F) ↔ ¬ IsUnit F ∧ D A B F = F * H := by
    rw [genRange, relations, Submodule.span_le, Set.insert_subset_iff,
      Set.range_subset_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not,
      mul_comm F H]
    simp only [SetLike.mem_coe, LinearMap.mem_ker, onEntry, coeff_zero_eq_constantCoeff_apply, h]
    refine and_congr_right fun _ => ?_
    constructor
    · intro he
      apply sub_eq_zero.mp
      exact MvPowerSeries.ext fun n => (he n).trans (map_zero _).symm
    · intro he n
      rw [he, sub_self, map_zero]
  have sound (H : Series k) (a : Data (R H)) (ha : a ≠ 0) :
      Solution A B (generate (R H) a) ∧ D A B (generate (R H) a) = generate (R H) a * H := by
    obtain ⟨hu, he⟩ := (rangeEq H _).mp ⟨a, rfl⟩
    exact ⟨⟨fun hz => ha (genInj _ (hz.trans (genZero _).symm)), hu, H, he⟩, he⟩
  refine ⟨fun H => genInj _, sound, fun F => ⟨?_, ?_⟩⟩
  · rintro ⟨hf, hu, H, he⟩
    obtain ⟨a, ha⟩ := (rangeEq H F).mpr ⟨hu, he⟩
    refine ⟨H, a, ?_, ha⟩
    rintro rfl
    exact hf (ha.symm.trans (genZero _))
  · rintro ⟨H, a, ha, rfl⟩
    exact (sound H a ha).1

end
end OMA.S_mo_416285_c2

open OMA.S_mo_416285_c2 MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_416285_c2.main := by
  intro k inst
  constructor
  · intro A B
    apply classify
    intro H F n
    rw [rows, map_sub, map_add, onConv A F _ _ (onDiff F false),
      onConv B F _ _ (onDiff F true), onConv H F _ _ (onEntry F), D, map_sub, map_add]
  · apply classify
    intro H F n
    have hx : (X false : Series k) * (X true + X false ^ 2) =
        X false * X true + X false ^ 3 := by ring
    have hy : (X true : Series k) ^ 2 * (1 + X true) = X true ^ 2 + X true ^ 3 := by ring
    rw [D, hx, hy]
    simp only [specialRows, map_sub, map_add, onShift, onConv H F F entry (onEntry F),
      add_mul, X_pow_eq]
    rw [X_def, X_def, monomial_mul_monomial, one_mul]
