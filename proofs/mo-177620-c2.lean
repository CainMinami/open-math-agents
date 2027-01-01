import OMAStatements.S_mo_177620_c2

open OMA.S_mo_177620_c2 Metric

namespace SchattenObstruction

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ranks_nonempty (n : ℕ) : (rankAtMost (H := H) n).Nonempty := by
  refine ⟨0, ?_⟩
  change Module.rank ℂ (LinearMap.range (0 : H →ₗ[ℂ] H)) ≤ _
  simp

private lemma finite_mem {A : Ops H} {d : ℕ} (h : A ∈ rankAtMost d)
    {p : ℝ} (hp : 0 < p) : Schatten p A := by
  apply summable_of_ne_finset_zero (s := Finset.range d)
  intro n hn
  have hdn : d ≤ n := Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt))
  have hm : A ∈ rankAtMost n := le_trans (show Module.rank ℂ
    (LinearMap.range A.toLinearMap) ≤ (d : Cardinal) from h) (by exact_mod_cast hdn)
  rw [infDist_zero_of_mem hm, Real.zero_rpow hp.ne']

private lemma approx {A : Ops H} {n : ℕ} {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (h : (∑ i ∈ Finset.range n, infDist A (rankAtMost i) ^ p) < n * t ^ p) :
    ∃ B ∈ rankAtMost n, dist A B < t := by
  apply (infDist_lt_iff (ranks_nonempty n)).mp
  by_contra! hbad
  apply h.not_ge
  calc
    (n : ℝ) * t ^ p = ∑ _i ∈ Finset.range n, t ^ p := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Real.rpow_le_rpow ht.le _ hp.le
      refine hbad.trans (infDist_le_infDist_of_subset ?_ (ranks_nonempty i))
      intro B hB
      change Module.rank ℂ (LinearMap.range B.toLinearMap) ≤ (i : Cardinal) at hB
      exact hB.trans (by exact_mod_cast (Finset.mem_range.mp hi).le)


private lemma obstruction {n : ℕ} (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (hd : Module.rank ℂ K = ((n + n + 1 : ℕ) : Cardinal))
    {t : ℝ} (ht : 0 < t) {A B C : Ops H} (hb : B ∈ rankAtMost n)
    (hc : C ∈ rankAtMost n) (hab : dist A B < t)
    (hac : dist (A + (2*t) • K.starProjection) C < t) : False := by
  let U := LinearMap.range C.toLinearMap
  let V := LinearMap.range B.toLinearMap
  let D := (C.toLinearMap - B.toLinearMap).comp K.subtype
  let f : K →ₗ[ℂ] ↥(U ⊔ V) := D.codRestrict (U ⊔ V) fun x =>
    Submodule.sub_mem _ (Submodule.mem_sup_left (show C x ∈ U from ⟨x, rfl⟩))
      (Submodule.mem_sup_right (show B x ∈ V from ⟨x, rfl⟩))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have he : C x - B x = 0 := congrArg Subtype.val hx
    have heq := sub_eq_zero.mp he
    by_contra hne
    have hxpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr (fun h => hne (Subtype.ext h))
    rw [dist_eq_norm] at hab hac
    have h₁ := lt_of_le_of_lt ((A - B).le_opNorm (x : H)) (mul_lt_mul_of_pos_right hab hxpos)
    have h₂ := lt_of_le_of_lt ((A + (2*t) • K.starProjection - C).le_opNorm (x : H))
      (mul_lt_mul_of_pos_right hac hxpos)
    simp only [sub_apply, add_apply,
      smul_apply, Submodule.starProjection_mem_subspace_eq_self, heq] at h₁ h₂
    have h₃ := norm_sub_le (A x + (2*t) • (x : H) - B x) (A x - B x)
    rw [show A x + (2*t) • (x : H) - B x - (A x - B x) = (2*t) • (x : H) by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*t)] at h₃
    linarith
  have hle : Module.rank ℂ K ≤ (n : Cardinal) + n :=
    (f.rank_le_of_injective hf).trans ((Submodule.rank_add_le_rank_add_rank U V).trans
      (add_le_add hc hb))
  rw [hd, ← Nat.cast_add] at hle
  exact (Nat.not_succ_le_self (n+n)) (by exact_mod_cast hle)

end SchattenObstruction

open SchattenObstruction

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_177620_c2.main := by
  intro H _ _ _ _ hinf p hp Q _ _ q hq hexact
  have hp' : 0 < p := by linarith
  let F := q ⁻¹' {q 0}
  have : IsClosed F := isClosed_singleton.preimage hq
  have : Nonempty F := ⟨⟨0, rfl⟩⟩
  let E (k : ℕ) : Set F := {A | ∀ n : ℕ,
    (∑ i ∈ Finset.range n, infDist (A : Ops H) (rankAtMost i) ^ p) ≤ (k : ℝ)}
  have hclosed : ∀ k, IsClosed (E k) := by
    intro k
    unfold E
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro n
    apply isClosed_le _ continuous_const
    apply continuous_finsetSum
    intro i _
    exact ((continuous_infDist_pt (rankAtMost i)).comp continuous_subtype_val).rpow_const
      (fun _ => Or.inr hp'.le)
  have hcover : ⋃ k, E k = Set.univ := by
    apply Set.eq_univ_of_forall
    intro A
    have ha := (hexact A 0).mp A.property
    rw [sub_zero] at ha
    unfold Schatten at ha
    obtain ⟨k, hk⟩ := exists_nat_gt (∑' i : ℕ, infDist (A : Ops H) (rankAtMost i) ^ p)
    exact Set.mem_iUnion.mpr ⟨k, fun n =>
      (ha.sum_le_tsum (Finset.range n) (fun _ _ => Real.rpow_nonneg infDist_nonneg p)).trans hk.le⟩
  obtain ⟨k, A, hA⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA)
  let t := r / 3
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / t ^ p)
  have hkn := (div_lt_iff₀ (Real.rpow_pos_of_pos ht p)).mp hn
  obtain ⟨B, hb, hab⟩ := approx hp' ht (lt_of_le_of_lt (interior_subset hA n) hkn)
  let d := n + n + 1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_lt_aleph0 (n := d)).le.trans hinf)
  let K := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ K := Module.Finite.span_of_finite ℂ (Set.finite_range v)
  have hd : Module.rank ℂ K = (d : Cardinal) := by
    rw [← Module.finrank_eq_rank]
    simp [K, finrank_span_eq_card hv]
  let P : Ops H := (2*t) • K.starProjection
  have hP : P ∈ rankAtMost d := by
    change Module.rank ℂ (LinearMap.range P.toLinearMap) ≤ (d : Cardinal)
    rw [← hd]
    apply Submodule.rank_mono
    rintro _ ⟨x, rfl⟩
    exact K.smul_of_tower_mem (2*t) (K.starProjection_apply_mem x)
  have hy : q (A.val + P) = q A.val := by
    rw [hexact, add_sub_cancel_left]
    exact finite_mem hP hp'
  let Y : F := ⟨A.val + P, hy.trans A.property⟩
  have hyball : Y ∈ ball A r := by
    change dist (A.val + P) A.val < r
    rw [dist_eq_norm, add_sub_cancel_left]
    unfold P
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*t)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left K.starProjection_norm_le
      (by positivity : 0 ≤ 2*t)) ?_
    unfold t
    linarith
  obtain ⟨C, hc, hac⟩ := approx hp' ht (lt_of_le_of_lt (hball hyball n) hkn)
  exact obstruction K hd ht hb hc hab hac
