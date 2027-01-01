import OMAStatements.S_mo_439135_c2

open MeasureTheory Metric Set Module OMA.S_mo_439135_c2
open scoped ENNReal Function

private theorem packing {V : Type} {d R : ℕ} {r : ℝ} (hr : 0 < r)
    (s : Finset V) (f : V → EuclideanSpace ℝ (Fin d)) (c : V)
    (hc : ∀ v, dist (f v) (f c) ≤ R * r)
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → r ≤ dist (f u) (f v)) :
    s.card ≤ (2 * R + 1) ^ d := by
  let δ := r / 2
  let ρ := (2 * (R : ℝ) + 1) * δ
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 0 < ρ := by unfold ρ; positivity
  have hdis : Set.Pairwise (s : Set V) (Disjoint on fun v => ball (f v) δ) := by
    intro u hu v hv huv
    apply ball_disjoint_ball
    simpa [δ, add_halves] using hs u hu v hv huv
  have sub : (⋃ v ∈ s, ball (f v) δ) ⊆ ball (f c) ρ := by
    refine iUnion₂_subset fun v _ => ball_subset_ball' ?_
    unfold ρ δ
    linarith [hc v]
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have m := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at m
  simp only [μ.addHaar_ball_of_pos _ hd, μ.addHaar_ball_of_pos _ hp,
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at m
  have j := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 zero_lt_one).ne'
    measure_ball_lt_top.ne).1 m
  have k := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hp.le d) j
  have l : (s.card : ℝ) * δ ^ d ≤ (2 * (R : ℝ) + 1) ^ d * δ ^ d := by
    simpa [ρ, mul_pow, ENNReal.toReal_ofReal (pow_nonneg hd.le d)] using k
  exact_mod_cast (le_of_mul_le_mul_right l (pow_pos hd d))

private theorem alongWalk {V : Type} {G : SimpleGraph V} {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (h : ∀ u v, u ≠ v → (G.Adj u v ↔ dist (f u) (f v) < r))
    {x y : V} (p : G.Walk x y) : dist (f x) (f y) ≤ p.length * r := by
  induction p with
  | nil => simp
  | @cons a b z e p ih =>
    refine (dist_triangle (f a) (f b) (f z)).trans ?_
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    exact add_le_add ((h a b e.ne).mp e).le ih

theorem OMA.solution : type_of% @OMA.S_mo_439135_c2.main := by
  intro V inst G hG
  let _ : Nonempty V := hG.nonempty
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  obtain ⟨s, hi, he⟩ := G.exists_isNIndepSet_indepNum
  refine le_iInf fun d => le_iInf fun ⟨f, r, _, hr, h⟩ => ?_
  rw [ENat.natCast_le_natCast, ← he]
  apply Nat.clog_le_of_le_pow
  apply packing hr s f c
  · intro v
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_edist c v
    have hle : (p.length : ℕ∞) ≤ G.radius := hp.trans_le (G.edist_le_eccent.trans_eq hc)
    have hl : p.length ≤ G.radius.toNat := by
      simpa using ENat.toNat_le_toNat hle (G.radius_ne_top_iff.mpr hG)
    rw [dist_comm]
    exact (alongWalk f r h p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hr.le)
  · intro u hu v hv huv
    exact le_of_not_gt fun lt => hi hu hv huv ((h u v huv).mpr lt)
