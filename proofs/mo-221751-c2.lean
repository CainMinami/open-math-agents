import OMAStatements.S_mo_221751_c2
open Matrix Filter Topology
namespace OMA.S_mo_221751_c2
variable {n : ℕ} {S : Mat n}

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem start [NeZero n] (hs : S.IsSymm) : ∃ d, feasible S d := by
  have ha : IsSelfAdjoint S := isHermitian_iff_isSelfAdjoint.mp (isHermitian_iff_isSymm.mpr hs)
  have h : -S ≤ algebraMap ℝ (Mat n) ‖-S‖ := by
    refine le_algebraMap_of_spectrum_le (fun r hr => ?_) ha.neg
    exact (Real.le_norm_self r).trans (spectrum.norm_le_norm_of_mem hr)
  have hp := Matrix.le_iff.mp h
  rw [sub_neg_eq_add, add_comm] at hp
  refine ⟨fun _ => ‖-S‖ + 1, fun i => by positivity, ?_⟩
  change (S + algebraMap ℝ (Mat n) (‖-S‖ + 1)).PosDef
  rw [map_add, map_one, ← add_assoc]
  exact PosDef.one.posSemidef_add hp

open scoped Matrix.Norms.Elementwise
private theorem cont {d : Fin n → ℝ} (hd : feasible S d) : ContinuousAt (cost S) d := by
  have hi := continuousAt_matrix_inv (S + diagonal d) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd.2.det_pos.ne')
  have hc : Continuous (fun x : Fin n → ℝ => S + diagonal x) :=
    continuous_const.add continuous_id.matrix_diagonal
  exact (continuousAt_const.sub (continuousAt_const.mul (hi.comp (f := fun x : Fin n → ℝ => S + diagonal x) (x := d) hc.continuousAt))).norm

private theorem rational_trial {d : Fin n → ℝ} (hd : feasible S d)
    {b : ℝ} (hb : cost S d < b) :
    ∃ q, feasible S (point q) ∧ cost S (point q) < b := by
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.mp (cont hd) (b - cost S d) (by linarith)
  have step (i : Fin n) : ∃ q : ℚ, d i < q ∧ (q : ℝ) < d i + δ ∧ (q : ℝ) ≠ 0 := by
    rcases lt_or_gt_of_ne (hd.1 i) with h | h
    · obtain ⟨q, hq, hu⟩ := exists_rat_btwn (lt_min (show d i < d i + δ by linarith) h)
      exact ⟨q, hq, (lt_min_iff.mp hu).1, (lt_min_iff.mp hu).2.ne⟩
    · obtain ⟨q, hq, hu⟩ := exists_rat_btwn (show d i < d i + δ by linarith)
      exact ⟨q, hq, hu, (h.trans hq).ne'⟩
  choose q hq hu hn using step
  refine ⟨q, ⟨hn, ?_⟩, ?_⟩
  · have hp : (diagonal (point q - d)).PosDef :=
      PosDef.diagonal (fun i => sub_pos.mpr (hq i))
    have hh := hd.2.add hp
    rw [add_assoc, diagonal_add] at hh
    have he : (fun i => d i + (point q - d) i) = point q := by
      ext i
      simp
    rwa [he] at hh
  · have hdist : dist (point q) d < δ := by
      rw [dist_eq_norm, pi_norm_lt_iff hδ]
      intro i
      rw [Pi.sub_apply, point, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hq i))]
      exact sub_lt_iff_lt_add'.mpr (hu i)
    have he := H hdist
    rw [Real.dist_eq] at he
    linarith [(abs_lt.mp he).2]

private theorem lower (hs : S.det = 0) (d : Fin n → ℝ) :
    1 ≤ (n : ℝ) * cost S d := by
  let B := S * (S + diagonal d)⁻¹
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr (show B.det = 0 by
    unfold B; rw [det_mul, hs, zero_mul])
  have hfix : (1 - B) *ᵥ v = v := by rw [sub_mulVec, one_mulVec, hz, sub_zero]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  rw [one_mul]
  have hc : 0 ≤ cost S d := norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    ‖v i‖ = ‖∑ j, (1 - B) i j * v j‖ := congrArg (fun x => ‖x i‖) hfix.symm
    _ ≤ ∑ _j : Fin n, cost S d * ‖v‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm (1 - B))
        (norm_le_pi_norm v j) (norm_nonneg _) hc
    _ = _ := by simp [mul_assoc]

private theorem no_min :
    let A : Mat 2 := diagonal ![-1, 0]
    A.IsSymm ∧ A.det = 0 ∧
      ∀ d, feasible A d → ∃ d', feasible A d' ∧ cost A d' < cost A d := by
  intro A
  refine ⟨isSymm_diagonal _, by simp [A, det_diagonal, Fin.prod_univ_two], ?_⟩
  have pos (x : Fin 2 → ℝ) (hx : feasible A x) : 0 < -1 + x 0 := by
    have h := hx.2
    rw [show A = diagonal ![-1, 0] from rfl, diagonal_add, posDef_diagonal_iff] at h
    exact h 0
  have formula (x : Fin 2 → ℝ) (hx : feasible A x) :
      cost A x = 1 + (-1 + x 0)⁻¹ := by
    let v : Fin 2 → ℝ := fun i => ![-1, 0] i + x i
    have h := hx.2
    unfold A at h
    rw [diagonal_add, posDef_diagonal_iff] at h
    have hi : (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [diagonal_mul_diagonal]
      exact (congrArg diagonal (funext fun i => mul_inv_cancel₀ (h i).ne')).trans diagonal_one
    have he : A + diagonal x = diagonal v := diagonal_add _ _
    rw [cost, he, hi]
    unfold A
    rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_sub, Matrix.norm_diagonal]
    have hp := inv_pos.mpr (pos x hx)
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
      intro i
      fin_cases i <;> simp [v, Real.norm_eq_abs, abs_le] <;> linarith [pos x hx]
    · apply le_trans _ (norm_le_pi_norm _ (0 : Fin 2))
      simp [v, Real.norm_eq_abs, le_abs_self]
  intro d hd
  have hp := pos d hd
  let y : Fin 2 → ℝ := fun _ => d 0 + 1
  have hy : feasible A y := by
    refine ⟨fun i => by dsimp [y]; linarith, ?_⟩
    unfold A
    rw [diagonal_add, posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [y] <;> linarith
  refine ⟨y, hy, ?_⟩
  rw [formula y hy, formula d hd]
  gcongr
  · dsimp [y]; linarith
  all_goals dsimp [y] <;> linarith

end OMA.S_mo_221751_c2
open OMA.S_mo_221751_c2
theorem OMA.solution : type_of% @OMA.S_mo_221751_c2.main := by
  classical
  refine ⟨?_, no_min⟩
  intro n S hs hz
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hz
  let : NeZero n := ⟨hn⟩
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let V := cost S '' {x | feasible S x}
  obtain ⟨d₀, hd₀⟩ := start hs
  have hne : V.Nonempty := ⟨_, d₀, hd₀, rfl⟩
  have hl : 1 / (n : ℝ) ∈ lowerBounds V := by
    rintro _ ⟨d, _, rfl⟩
    rw [div_le_iff₀ hp, mul_comm]
    exact lower hz d
  have hg := isGLB_csInf hne ⟨_, hl⟩
  refine ⟨sInf V, hg, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp (hg.2 hl)
  · intro d hd
    constructor
    · intro hm q hq
      exact hm.2 ⟨_, hq, rfl⟩
    · intro h
      refine ⟨⟨d, hd, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      by_contra! hlt
      obtain ⟨q, hq, hlt'⟩ := rational_trial hx hlt
      exact hlt'.not_ge (h q hq)
  · intro e he ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    obtain ⟨q, hq, hlt'⟩ := rational_trial hx hlt
    obtain ⟨m, rfl⟩ := he q
    filter_upwards [eventually_ge_atTop m] with N hN
    let T := (Finset.range (N + 1)).filter (fun j => feasible S (point (e j)))
    have mem (j : ℕ) : j ∈ T ↔ j ≤ N ∧ feasible S (point (e j)) := by
      simp [T]
    have hm := (mem m).mpr ⟨hN, hq⟩
    obtain ⟨k, hk, hmin⟩ := T.exists_min_image (fun j => cost S (point (e j))) ⟨m, hm⟩
    obtain ⟨hkN, hf⟩ := (mem k).mp hk
    exact ⟨k, hkN, hf, fun j hj hjf => hmin j ((mem j).mpr ⟨hj, hjf⟩),
      hg.1 ⟨_, hf, rfl⟩, (hmin m hm).trans_lt hlt'⟩
