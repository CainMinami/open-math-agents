import OMAStatements.S_mo_334719_c2

open OMA.S_mo_334719_c2

namespace LatticeRecovery

variable {n : ℕ} (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem converges (y : Space n) :
    Summable (fun v : L => ‖(v : Space n) - y‖⁻¹ ^ (n + 1)) := by
  apply ZLattice.summable_norm_sub_inv_pow
  rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  exact Nat.lt_succ_self n

private theorem rational_dense : Dense (Set.range (shift (n := n))) := by
  have h : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin n => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  exact e.surjective.denseRange.comp h e.continuous

/- At a lattice point one summand alone exceeds any prescribed bound
   on a sufficiently small punctured ball. -/
private theorem large_samples [NeZero n] (x : Space n) (hx : x ∈ L)
    (ε : ℝ) (hε : 0 < ε) (B : ℝ) :
    ∃ q : Fin n → ℚ, dist x (shift q) < ε ∧ B < coordinates L q := by
  have hp : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨y, ⟨⟨q, rfl⟩, hne⟩, hd⟩ :=
    Metric.mem_closure_iff.mp ((rational_dense.sdiff_singleton x) x)
      (min ε (max B 1)⁻¹) (lt_min hε (inv_pos.mpr hp))
  refine ⟨q, (lt_min_iff.mp hd).1, ?_⟩
  have hd0 : 0 < dist x (shift q) := dist_pos.mpr (Ne.symm (show shift q ≠ x from hne))
  have hlarge : max B 1 < ‖x - shift q‖⁻¹ := by
    rw [← dist_eq_norm]
    simpa only [inv_inv] using
      (inv_lt_inv₀ (inv_pos.mpr hp) hd0).mpr (lt_min_iff.mp hd).2
  calc
    B < ‖x - shift q‖⁻¹ := lt_of_le_of_lt (le_max_left _ _) hlarge
    _ ≤ ‖x - shift q‖⁻¹ ^ (n + 1) :=
      le_self_pow₀ ((le_max_right _ _).trans hlarge.le) (Nat.succ_ne_zero _)
    _ ≤ coordinates L q := (converges L (shift q)).le_tsum ⟨x, hx⟩ (fun _ _ => by positivity)

/- On a ball missing the lattice, moving the center by less than half
   the radius preserves at least half the distance to every summand. -/
private theorem recover [NeZero n] (x : Space n) :
    x ∈ L ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ q : Fin n → ℚ, dist x (shift q) < ε ∧ B < coordinates L q := by
  refine ⟨large_samples L x, ?_⟩
  intro hu
  by_contra hx
  have hc : IsClosed (L : Set (Space n)) :=
    @AddSubgroup.isClosed_of_discrete _ _ _ _ _ L.toAddSubgroup
      (inferInstanceAs (DiscreteTopology L))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hx
  obtain ⟨q, hq, hbig⟩ := hu (r / 2) (by positivity)
    (∑' v : L, (2 : ℝ) ^ (n + 1) * ‖(v : Space n) - x‖⁻¹ ^ (n + 1))
  apply hbig.not_ge
  refine (converges L (shift q)).tsum_le_tsum ?_ ((converges L x).mul_left _)
  intro v
  have hv : r ≤ dist (v : Space n) x := by
    exact le_of_not_gt fun h => hball (Metric.mem_ball.mpr h) v.property
  have ht := dist_triangle (v : Space n) (shift q) x
  rw [dist_comm (shift q) x] at ht
  have hd : dist (v : Space n) x / 2 ≤ dist (v : Space n) (shift q) := by linarith
  have hpos : 0 < dist (v : Space n) x / 2 := half_pos (hr.trans_le hv)
  rw [← mul_pow, ← dist_eq_norm, ← dist_eq_norm]
  apply pow_le_pow_left₀ (by positivity)
  have hi := (inv_le_inv₀ (hpos.trans_le hd) hpos).mpr hd
  rw [inv_div, div_eq_mul_inv] at hi
  exact hi

end LatticeRecovery

open LatticeRecovery

theorem OMA.solution : type_of% @OMA.S_mo_334719_c2.main := by
  intro n hn L hL hfull
  refine ⟨converges L, recover L, ?_⟩
  intro M hM hfullM
  constructor
  · intro he
    ext x
    rw [recover L x, recover M x, he]
  · rintro rfl
    rfl
