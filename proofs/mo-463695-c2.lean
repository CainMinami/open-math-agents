import OMAStatements.S_mo_463695_c2

open Filter Topology

private theorem star {X : Type} (d : X → X → ℝ) (hd : ∀ x, d x x = 0)
    (r : X → ℝ) (hr : ∀ x, 0 < r x) (h : ∀ x y, d x y ≤ r x * r y) :
    ∃ m : MetricSpace X, ∀ x y, d x y ≤ m.dist x y := by
  classical
  let s := fun x => r x ^ 2
  have hs (x) : 0 < s x := pow_pos (hr x) _
  let m : MetricSpace X := {
    dist := fun x y => if x = y then 0 else s x + s y
    dist_self := by simp
    dist_comm := by
      intro x y
      simp only [eq_comm (a := x) (b := y), add_comm (s x)]
    dist_triangle := by
      intro x y z
      by_cases a : x = y
      · subst y; simp
      by_cases b : y = z
      · subst z; simp
      rw [if_neg a, if_neg b]
      split <;> linarith [hs x, hs y, hs z]
    eq_of_dist_eq_zero := by
      intro x y hxy
      by_contra hn
      rw [if_neg hn] at hxy
      linarith [hs x, hs y] }
  refine ⟨m, fun x y => ?_⟩
  change d x y ≤ if x = y then 0 else r x ^ 2 + r y ^ 2
  split
  · subst y; exact (hd x).le
  · nlinarith [h x y, sq_nonneg (r x - r y), sq_nonneg (r x), sq_nonneg (r y)]

private theorem vanish {X : Type} (f : X → ℝ) (x : (X → ℝ) → X) :
    Tendsto (fun i => (1 + |i (x i)|)⁻¹ * f (x i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop (fun z => |f z| / ε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos (show 0 < 1 + |i (x i)| by positivity)]
  apply (inv_mul_lt_iff₀ (by positivity : 0 < 1 + |i (x i)|)).mpr
  apply (div_lt_iff₀ he).mp
  exact lt_of_le_of_lt (hi (x i)) (by linarith [le_abs_self (i (x i))])

theorem OMA.solution : type_of% @OMA.S_mo_463695_c2.main := by
  classical
  intro X d hd hsym hpos
  constructor
  · rintro ⟨m, hm⟩ I l n p w hw ht
    let _ : MetricSpace X := m
    obtain ⟨g, hg⟩ : ∃ g : X → ℝ, ∀ x y, d x y ≤ g x * g y := by
      cases isEmpty_or_nonempty X with
      | inl h => exact ⟨fun _ => 0, fun x => isEmptyElim x⟩
      | inr h =>
        obtain ⟨o⟩ := h
        refine ⟨fun x => 1 + dist x o, fun x y => ?_⟩
        have t := dist_triangle x o y
        rw [dist_comm o y] at t
        exact (hm x y).trans (t.trans (by
          nlinarith [mul_nonneg (dist_nonneg (x := x) (y := o)) (dist_nonneg (x := y) (y := o))]))
    have lim := (ht g).mul (ht g)
    rw [mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
    · intro i
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hw i a) (hw i b)) (hpos _ _)
    · intro i
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      exact (mul_le_mul_of_nonneg_left (hg (p i a) (p i b))
        (mul_nonneg (hw i a) (hw i b))).trans (by ring_nf; exact le_rfl)
  · intro H
    by_contra hn
    let r := fun (i : X → ℝ) x => 1 + |i x|
    have hr (i : X → ℝ) (x : X) : 0 < r i x := by unfold r; positivity
    have bad (i : X → ℝ) : ∃ x y, r i x * r i y < d x y := by
      by_contra! h
      exact hn (star d hd (r i) (hr i) h)
    choose x y hxy using bad
    let p := fun i => ![x i, y i]
    let w := fun i (a : Fin 2) => (r i (p i a))⁻¹
    have lim := H (X → ℝ) atTop (fun _ => 2) p w
      (fun i a => (inv_pos.mpr (hr i _)).le) (by
        intro f
        simpa [Fin.sum_univ_two, w, p, r] using (vanish f x).add (vanish f y))
    obtain ⟨i, hi⟩ := (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
    simp only [Fin.sum_univ_two, w, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      hd, mul_zero, zero_add, add_zero, hsym (y i) (x i)] at hi
    have ht : 1 < (r i (x i))⁻¹ * (r i (y i))⁻¹ * d (x i) (y i) := by
      rw [← mul_inv, lt_inv_mul_iff₀ (mul_pos (hr i _) (hr i _)), mul_one]
      exact hxy i
    rw [mul_comm (r i (y i))⁻¹ (r i (x i))⁻¹] at hi
    linarith
