import OMAStatements.S_mo_335989_c2

open OMA.S_mo_335989_c2

private theorem grid_pos {K n : ℕ} {x : Fin K → ℝ} (hx : x ∈ grid K n) :
    ∀ j, 0 < x j := by
  classical
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  intro j
  dsimp
  positivity

private theorem grid_near {K : ℕ} (z : Fin K → ℝ) (hz : ∀ j, 0 < z j)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y ∈ grid K n, dist y z < δ := by
  classical
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / δ)
  have hD : 0 < (d : ℝ) + 1 := by positivity
  have he : 1 < δ * ((d : ℝ) + 1) := by
    nlinarith [(div_lt_iff₀ hδ).mp hd]
  let a := fun j => ⌊z j * ((d : ℝ) + 1)⌋₊
  refine ⟨max d (Finset.univ.sup a), ?_⟩
  intro n hn
  have ha (j) : a j ≤ n :=
    le_trans (Finset.le_sup (Finset.mem_univ j)) (max_le_iff.mp hn).2
  let p : Fin K → Fin (n+1) × Fin (n+1) := fun j =>
    (⟨a j, Nat.lt_succ_of_le (ha j)⟩, ⟨d, Nat.lt_succ_of_le (max_le_iff.mp hn).1⟩)
  refine ⟨fun j => ((a j : ℝ) + 1) / ((d : ℝ) + 1),
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, (dist_pi_lt_iff hδ).mpr ?_⟩
  intro j
  rw [Real.dist_eq, abs_lt]
  have hl : (a j : ℝ) ≤ z j * ((d : ℝ) + 1) :=
    Nat.floor_le (mul_nonneg (hz j).le hD.le)
  have hu : z j * ((d : ℝ) + 1) < (a j : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · linarith [(lt_div_iff₀ hD).mpr hu]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_335989_c2.main := by
  classical
  intro L K _ blocks hb _ B c α hα
  let g : (Fin K → ℝ) → ℝ := fun x =>
    (L : ℝ) + α * ∑ i, ((∑ j, B i j * x j) - c i)^2
  have eq (x : Fin K → ℝ) (hx : ∀ j, 0 < x j) : cost blocks B c α x = g x := by
    have h (i : Fin L) : ∑ j ∈ blocks i, x j ≠ 0 :=
      (Finset.sum_pos (fun j _ => hx j) (hb i)).ne'
    simp [cost, h, g]
  constructor
  · intro n
    apply Finset.exists_min_image
    exact Finset.univ_nonempty.image _
  intro ε hε
  let S := g '' {x | ∀ j, 0 < x j}
  have hS : S.Nonempty := ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    unfold g
    positivity
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := exists_lt_of_csInf_lt hS
    (show sInf S < sInf S + ε / 2 by linarith)
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := w))
    (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := grid_near w hw δ hδ
  refine ⟨N, ?_⟩
  intro n hn x hx hmin
  obtain ⟨y, hy, hyw⟩ := hN n hn
  refine ⟨grid_pos hx, ?_⟩
  intro z hz
  have hxy := hmin y hy
  rw [eq y (grid_pos hy)] at hxy
  rw [eq z hz]
  have hz' : sInf S ≤ g z := csInf_le hB ⟨z, hz, rfl⟩
  have hy' := hd hyw
  rw [Real.dist_eq, abs_lt] at hy'
  linarith
