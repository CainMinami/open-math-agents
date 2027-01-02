import OMAStatements.S_mo_345034_c2
import Mathlib

namespace CountableIndexW3
open MeasureTheory

private lemma exists_hom_rat (Q : Type) [AddCommGroup Q]
    (hQ : ∀ n : ℕ, n ≠ 0 → ∀ q : Q, ∃ r : Q, n • r = q) (q : Q) : ∃ φ : ℚ →+ Q, φ 1 = q := by
  have hz : ∀ (z : ℤ), z ≠ 0 → ∀ q : Q, ∃ r : Q, z • r = q := by
    intro z hz q
    obtain ⟨r, hr⟩ := hQ z.natAbs (Int.natAbs_ne_zero.2 hz) q
    rcases Int.natAbs_eq z with h | h
    · exact ⟨r, by rw [h, natCast_zsmul, hr]⟩
    · exact ⟨-r, by rw [h, neg_smul, smul_neg, neg_neg, natCast_zsmul, hr]⟩
  classical
  let I : DivisibleBy Q ℤ :=
    { div := fun a z => if h : z = 0 then 0 else (hz z h a).choose
      div_zero := fun a => by simp
      div_cancel := fun {z} a h => by
        simp only [h, dif_neg, not_false_eq_true]
        exact (hz z h a).choose_spec }
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible Q).extension_property_addMonoidHom
    (Int.castAddHom ℚ) Int.cast_injective (zmultiplesHom Q q)
  refine ⟨φ, ?_⟩
  have := DFunLike.congr_fun hφ 1
  simpa using this

private lemma exists_surj (Q : Type) [AddCommGroup Q]
    (hQ : ∀ n : ℕ, n ≠ 0 → ∀ q : Q, ∃ r : Q, n • r = q) (hc : Cardinal.mk Q ≤ Cardinal.continuum) :
    ∃ F : ℝ →+ Q, Function.Surjective F := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hB : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℚ ℝ) = Cardinal.continuum := by
    rw [B.mk_eq_rank'', Real.rank_rat_real]
  obtain ⟨e⟩ : Nonempty (Q ↪ Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    rw [← Cardinal.le_def, hB]; exact hc
  choose φ hφ using exists_hom_rat Q hQ
  let r := Function.invFun e
  have hr : ∀ q, r (e q) = q := Function.leftInverse_invFun e.injective
  refine ⟨(Finsupp.liftAddHom (fun i => φ (r i))).comp B.repr.toLinearMap.toAddMonoidHom, fun q => ?_⟩
  refine ⟨B (e q), ?_⟩
  simp [hr, hφ]

private lemma quot_div (H : AddSubgroup ℝ) (n : ℕ) (hn : n ≠ 0) (q : ℝ ⧸ H) :
    ∃ r : ℝ ⧸ H, n • r = q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨((x / n : ℝ) : ℝ ⧸ H), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]

private lemma quot_infinite (H : AddSubgroup ℝ) (hH : H ≠ ⊤) : Infinite (ℝ ⧸ H) := by
  by_contra hf
  rw [not_infinite_iff_finite] at hf
  apply hH
  rw [eq_top_iff]
  intro x _
  obtain ⟨r, hr⟩ := quot_div H (Nat.card (ℝ ⧸ H)) Nat.card_pos.ne' (x : ℝ ⧸ H)
  rw [card_nsmul_eq_zero'] at hr
  exact (QuotientAddGroup.eq_zero_iff x).1 hr.symm

private lemma not_meas (H : AddSubgroup ℝ) (hH : H ≠ ⊤) (hc : Countable (ℝ ⧸ H)) :
    ¬ NullMeasurableSet (H : Set ℝ) volume := by
  intro hm
  have hpos : volume (H : Set ℝ) ≠ 0 := by
    intro h0
    have hU : (Set.univ : Set ℝ) = ⋃ q : ℝ ⧸ H, (fun x => -q.out + x) ⁻¹' (H : Set ℝ) := by
      symm
      rw [Set.eq_univ_iff_forall]
      intro x
      refine Set.mem_iUnion.2 ⟨(x : ℝ ⧸ H), ?_⟩
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (x : ℝ ⧸ H))
    have : volume (Set.univ : Set ℝ) = 0 := by
      rw [hU, measure_iUnion_null_iff]
      intro q
      rw [measure_preimage_add, h0]
    simp at this
  obtain ⟨E, hE, hEm, hEe⟩ := hm.exists_measurable_subset_ae_eq
  have hEpos : 0 < volume E := by
    rw [measure_congr hEe]; exact pos_iff_ne_zero.2 hpos
  have hn := Measure.sub_mem_nhds_zero_of_addHaar_pos volume E hEm hEpos
  have hn' : (H : Set ℝ) ∈ nhds (0 : ℝ) := by
    refine Filter.mem_of_superset hn ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H.sub_mem (hE ha) (hE hb)
  have ho := H.isOpen_of_mem_nhds hn'
  have hcl : IsClopen (H : Set ℝ) := ⟨H.isClosed_of_isOpen ho, ho⟩
  have := hcl.eq_univ ⟨0, H.zero_mem⟩
  exact hH (SetLike.coe_injective (by rw [this]; rfl))

end CountableIndexW3

open CountableIndexW3 in
theorem OMA.solution : type_of% @OMA.S_mo_345034_c2.main := by
  have classify : ∀ (Q : Type) [AddCommGroup Q], (∃ H : AddSubgroup ℝ, Nonempty ((ℝ ⧸ H) ≃+ Q)) ↔
      (∀ n : ℕ, n ≠ 0 → ∀ q : Q, ∃ r : Q, n • r = q) ∧ Cardinal.mk Q ≤ Cardinal.continuum := by
    intro Q _
    constructor
    · rintro ⟨H, ⟨e⟩⟩
      refine ⟨fun n hn q => ?_, ?_⟩
      · obtain ⟨r, hr⟩ := quot_div H n hn (e.symm q)
        exact ⟨e r, by rw [← map_nsmul, hr, e.apply_symm_apply]⟩
      · rw [← Cardinal.mk_real]
        exact Cardinal.mk_le_of_surjective (f := fun x : ℝ => e (x : ℝ ⧸ H))
          (e.surjective.comp QuotientAddGroup.mk_surjective)
    · rintro ⟨h1, h2⟩
      obtain ⟨F, hF⟩ := exists_surj Q h1 h2
      exact ⟨F.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective F hF⟩⟩
  refine ⟨classify, fun H hH hc => ⟨quot_infinite H hH, not_meas H hH hc⟩, ?_⟩
  let Z : AddSubgroup ℚ := AddSubgroup.zmultiples (1 : ℚ)
  obtain ⟨H, ⟨e⟩⟩ := (classify (ℚ ⧸ Z)).2 ⟨fun n hn q => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨((x / n : ℚ) : ℚ ⧸ Z), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)],
    (Cardinal.mk_le_aleph0_iff.2 (QuotientAddGroup.mk_surjective.countable)).trans
      Cardinal.aleph0_le_continuum⟩
  have hhalf : (((1 / 2 : ℚ)) : ℚ ⧸ Z) ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    have h2 : ((2 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      rw [zsmul_eq_mul, mul_one] at hz
      rw [hz]; norm_num
    have := Int.cast_injective h2
    omega
  have hdbl : 2 • (((1 / 2 : ℚ)) : ℚ ⧸ Z) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by norm_num⟩
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (e.symm ((1 / 2 : ℚ) : ℚ ⧸ Z))
  have hxH : x ∉ H := by
    intro h
    rw [(QuotientAddGroup.eq_zero_iff x).2 h] at hx
    exact hhalf (by simpa using (congrArg e hx).symm)
  have hxH2 : 2 • x ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hx, ← map_nsmul, hdbl, map_zero]
  refine ⟨H, ?_, quot_infinite H (fun h => hxH (h ▸ AddSubgroup.mem_top x)), ?_⟩
  · have : Countable (ℚ ⧸ Z) := QuotientAddGroup.mk_surjective.countable
    exact e.injective.countable
  · rintro F rfl
    rw [AddMonoidHom.mem_ker, map_nsmul, nsmul_eq_mul] at hxH2
    apply hxH
    rw [AddMonoidHom.mem_ker]
    simpa using hxH2
