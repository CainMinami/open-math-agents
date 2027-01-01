import OMAStatements.S_arxiv_2112_05094_c2
import Mathlib

namespace AltProj

open Filter Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Firm nonexpansiveness of a nearest point onto a convex set. -/
lemma proj_ineq {A : Set H} (hA : Convex ℝ A) {u p : H} (hp : p ∈ A)
    (hmin : ∀ y ∈ A, ‖u - p‖ ≤ ‖u - y‖) {c : H} (hc : c ∈ A) :
    ‖p - c‖ ^ 2 + ‖u - p‖ ^ 2 ≤ ‖u - c‖ ^ 2 := by
  have : Nonempty A := ⟨⟨p, hp⟩⟩
  have hinf : ‖u - p‖ = ⨅ w : A, ‖u - w‖ := by
    refine le_antisymm (le_ciInf fun w => hmin w w.2) ?_
    have hb : BddBelow (Set.range fun w : A => ‖u - (w : H)‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hb ⟨p, hp⟩
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero hA hp).1 hinf c hc
  have e : u - c = (u - p) + (p - c) := by abel
  rw [e, norm_add_sq_real]
  have : inner ℝ (u - p) (p - c) = - inner ℝ (u - p) (c - p) := by
    rw [← inner_neg_right, neg_sub]
  nlinarith

lemma fin2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide

end AltProj

open AltProj Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05094_c2.main := by
  intro H _ _ _ A hcl hcv ⟨c, hc⟩ i hinf x hx
  have hcA : ∀ k, c ∈ A k := fun k => Set.mem_iInter.1 hc k
  -- Fejér monotonicity with respect to every point of the intersection
  have hstep : ∀ w ∈ ⋂ k, A k, ∀ n,
      ‖x (n + 1) - w‖ ^ 2 + ‖x n - x (n + 1)‖ ^ 2 ≤ ‖x n - w‖ ^ 2 := fun w hw n =>
    proj_ineq (hcv _) (hx n).1 (hx n).2 (Set.mem_iInter.1 hw _)
  have hfej : ∀ w ∈ ⋂ k, A k, Antitone (fun n => ‖x n - w‖) := by
    intro w hw
    refine antitone_nat_of_succ_le fun n => ?_
    have := hstep w hw n
    have h1 := norm_nonneg (x (n + 1) - w)
    have h2 := norm_nonneg (x n - w)
    nlinarith [sq_nonneg ‖x n - x (n + 1)‖]
  -- the steps tend to zero
  have hsum : ∀ N, ∑ n ∈ Finset.range N, ‖x n - x (n + 1)‖ ^ 2 ≤ ‖x 0 - c‖ ^ 2 := by
    intro N
    have : ∀ N, ∑ n ∈ Finset.range N, ‖x n - x (n + 1)‖ ^ 2 + ‖x N - c‖ ^ 2 ≤ ‖x 0 - c‖ ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have := hstep c hc N
        linarith
    have := this N
    nlinarith [sq_nonneg ‖x N - c‖]
  have hsq : Tendsto (fun n => ‖x n - x (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun n => sq_nonneg _) hsum).tendsto_atTop_zero
  have hd : Tendsto (fun n => ‖x n - x (n + 1)‖) atTop (𝓝 0) := by
    have := hsq.sqrt
    simp only [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  -- a cluster point
  have hbdd : ∀ n, x n ∈ Metric.closedBall c ‖x 0 - c‖ := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hfej c hc (Nat.zero_le n)
  obtain ⟨z, -, φ, hφ, hφz⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd
  -- the iterates approach every set
  have hnear : ∀ k : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∃ a ∈ A k, ‖x n - a‖ < ε := by
    intro k ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnN : N ≤ n := le_of_max_le_left hn
    have hxn : x n ∈ A (i n) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact (hx m).1
    by_cases hik : i n = k
    · exact ⟨x n, hik ▸ hxn, by simpa using hε⟩
    have hex : ∃ m, n < m ∧ i m = k := by
      obtain ⟨m, hm, hmk⟩ := hinf k (n + 1)
      exact ⟨m, by omega, hmk⟩
    classical
    let m := Nat.find hex
    have hm : n < m ∧ i m = k := Nat.find_spec hex
    have hlt : ∀ l, n < l → l < m → i l = i n := fun l h1 h2 =>
      fin2 _ _ k (fun h => Nat.find_min hex h2 ⟨h1, h⟩) hik
    have hconst : ∀ l, n ≤ l → l < m → x l = x n := by
      intro l hl1 hl2
      induction l, hl1 using Nat.le_induction with
      | base => rfl
      | succ l hl ih =>
        have ih := ih (by omega)
        have hi : i (l + 1) = i n := hlt _ (by omega) hl2
        have h0 := (hx l).2 (x n) (hi ▸ hxn)
        rw [ih, sub_self, norm_zero] at h0
        have : x n - x (l + 1) = 0 := norm_le_zero_iff.1 h0
        rw [← ih]; rw [ih]; exact (sub_eq_zero.1 this).symm
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hxm' : x m' = x n := hconst m' (by omega) (by omega)
    refine ⟨x m, hm.2 ▸ (by rw [hm']; exact (hx m').1), ?_⟩
    have := hN m' (by omega)
    rw [dist_eq_norm, sub_zero, norm_norm, hxm', ← hm'] at this
    exact this
  have hz : z ∈ ⋂ k, A k := by
    refine Set.mem_iInter.2 fun k => ?_
    rw [← (hcl k).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hnear k (ε / 2) (by linarith)
    obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.1 hφz) (ε / 2) (by linarith)
    let j := max K0 N
    obtain ⟨a, ha, hadist⟩ := hN (φ j) (le_trans (le_max_right K0 N) (hφ.id_le j))
    refine ⟨a, ha, ?_⟩
    have h1 := hK0 j (le_max_left _ _)
    rw [Function.comp_apply] at h1
    calc dist z a ≤ dist z (x (φ j)) + dist (x (φ j)) a := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [dist_comm z, dist_eq_norm (x (φ j)) a]; exact add_lt_add h1 hadist
      _ = ε := by ring
  refine ⟨z, hz, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.1 hφz) ε hε
  refine ⟨φ K0, fun n hn => ?_⟩
  have h1 := hK0 K0 le_rfl
  rw [Function.comp_apply, dist_eq_norm] at h1
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hfej z hz hn) h1
