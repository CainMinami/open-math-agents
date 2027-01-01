import OMAStatements.S_mo_436138_c2

open OMA.S_mo_436138_c2 Filter Topology
open MvPolynomial
variable {n : ℕ}

private def r (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

private noncomputable def bowl (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ((∑ i : Fin n, X i ^ 2) - 1)^2

private lemma value (x : Fin n → ℝ) : eval x (bowl n) = (r x - 1)^2 := by
  simp [bowl, r]

private lemma rc : Continuous (r (n := n)) := by
  unfold r
  fun_prop

private lemma scale (t : ℝ) (x : Fin n → ℝ) : r (t • x) = t^2 * r x := by
  simp [r, Finset.mul_sum, mul_pow]

private lemma rzero : r (0 : Fin n → ℝ) = 0 := by simp [r]

private lemma good (v : Fin n → ℝ) (hv : r v = 1) : nice (bowl n) := by
  intro x hx y
  have h : ∀ᶠ z in 𝓝 x, eval x (bowl n) ≤ eval z (bowl n) := hx
  have line : IsLocalMin (fun t : ℝ => (t^2 * r x - 1)^2) 1 := by
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 x) := by
      simpa [ContinuousAt] using (show Continuous (fun t : ℝ => t • x) by fun_prop).continuousAt (x := 1)
    change ∀ᶠ t : ℝ in 𝓝 1, ((1 : ℝ)^2 * r x - 1)^2 ≤ (t^2 * r x - 1)^2
    filter_upwards [ht.eventually h] with t ht'
    simpa only [value, scale, one_pow, one_mul] using ht'
  have d := line.hasDerivAt_eq_zero
    (((((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (r x)).sub_const 1).pow 2)
  norm_num [Pi.pow_apply] at d
  rcases d with h1 | h0
  · rw [value, value, h1, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · have x0 : x = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (x j))).mp h0 i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    subst x
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using (show Continuous (fun t : ℝ => t • v) by fun_prop).continuousAt (x := 0)
    have near : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 < t ∧ t < 1) ∧
        eval (0 : Fin n → ℝ) (bowl n) ≤ eval (t • v) (bowl n) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        mem_nhdsWithin_of_mem_nhds (ht.eventually h)] with t hp hl he
      exact ⟨⟨hp, hl⟩, he⟩
    obtain ⟨t, ⟨hp, hl⟩, he⟩ := near.exists
    rw [value, value, rzero, scale, hv] at he
    have ht2 : t^2 < 1 := by nlinarith
    nlinarith [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr ht2)]

private lemma bad (v : Fin n → ℝ) (hv : r v = 1) : ¬ nice (-bowl n) := by
  have h : IsLocalMin (fun z => eval z (-bowl n)) (0 : Fin n → ℝ) := by
    have near : ∀ᶠ z : Fin n → ℝ in 𝓝 0, r z < 1 :=
      rc.continuousAt.eventually (gt_mem_nhds (by rw [rzero]; norm_num))
    change ∀ᶠ z : Fin n → ℝ in 𝓝 0, eval (0 : Fin n → ℝ) (-bowl n) ≤ eval z (-bowl n)
    filter_upwards [near] with z hz
    rw [map_neg, map_neg, value, value, rzero]
    have hn : 0 ≤ r z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
    nlinarith
  intro hh
  have e := hh 0 h ((2 : ℝ) • v)
  rw [map_neg, map_neg, value, value, rzero, scale, hv] at e
  norm_num at e

theorem OMA.solution : type_of% @OMA.S_mo_436138_c2.main := by
  rintro n hn ⟨criterion, hc⟩
  let i : Fin n := ⟨0, by omega⟩
  let v : Fin n → ℝ := fun j => if j = i then 1 else 0
  have hv : r v = 1 := by simp [r, v, ite_pow]
  have same : symmetries (-bowl n) = symmetries (bowl n) := by
    ext g
    simp [symmetries]
  apply bad v hv
  apply (hc _).mp
  rw [same]
  exact (hc _).mpr (good v hv)
