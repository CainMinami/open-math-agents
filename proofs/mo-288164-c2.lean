import OMAStatements.S_mo_288164_c2

open Filter Topology Polynomial Set OMA.S_mo_288164_c2

namespace ParityCount

private noncomputable def lin (a b : ℤ) : ℤ[X] := C a * X + C b

private theorem pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    PositiveCoefficients (lin a b) := by
  have hd := natDegree_C_mul_X a ha.ne'
  unfold PositiveCoefficients lin
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hd]; decide), hd]
  refine ⟨by decide, ?_⟩
  intro i hi
  rw [coeff_add, coeff_C_mul_X, coeff_C]
  interval_cases i <;> simp [ha, hb]

private def hits (P : ℤ[X]) (N : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℕ, ⌊((P.eval (n : ℤ) : ℤ) : ℝ) * Real.sqrt 2⌋ = (m : ℤ)^2 + 1}

private theorem fin (P : ℤ[X]) (N : ℕ) : (hits P N).Finite :=
  (finite_Iic N).subset fun _ h => h.2.1

private noncomputable def count (a b : ℤ) (N : ℕ) : ℝ :=
  hitCount (lin a b) (Real.sqrt 2) 2 N

private theorem split_le (N : ℕ) :
    count 2 1 N + count 2 2 N ≤ count 1 2 (2*N) := by
  let f : ℕ → ℕ := fun n => 2*n-1
  let g : ℕ → ℕ := fun n => 2*n
  have h : f '' hits (lin 2 1) N ∪ g '' hits (lin 2 2) N ⊆ hits (lin 1 2) (2*N) := by
    rintro _ (⟨n, ⟨hn, hN, m, hm⟩, rfl⟩ | ⟨n, ⟨hn, hN, m, hm⟩, rfl⟩)
    · refine ⟨by unfold f; omega, by unfold f; omega, m, ?_⟩
      have e : (lin 1 2).eval (f n : ℤ) = (lin 2 1).eval (n : ℤ) := by
        simp [lin, f, Nat.cast_sub (show 1 ≤ 2*n by omega)]
        ring
      rw [e]
      exact hm
    · refine ⟨by unfold g; omega, by unfold g; omega, m, ?_⟩
      simpa [lin, g] using hm
  have hd : Disjoint (f '' hits (lin 2 1) N) (g '' hits (lin 2 2) N) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨n, hn, rfl⟩ ⟨m, _, he⟩
    have := hn.1
    unfold f g at he
    omega
  have hc := Set.ncard_le_ncard h (fin _ _)
  rw [Set.ncard_union_eq hd ((fin _ _).image _) ((fin _ _).image _),
    Set.ncard_image_of_injective _ (show Function.Injective f by unfold Function.Injective f; intros; omega),
    Set.ncard_image_of_injective _ (show Function.Injective g by unfold Function.Injective g; intros; omega)] at hc
  unfold count
  exact_mod_cast (show hitCount (lin 2 1) (Real.sqrt 2) 2 N +
    hitCount (lin 2 2) (Real.sqrt 2) 2 N ≤ hitCount (lin 1 2) (Real.sqrt 2) 2 (2*N) from hc)

end ParityCount

open ParityCount

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288164_c2.main) := by
  intro h
  have lim (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
      Tendsto (fun N : ℕ => count a b N / Real.sqrt N) atTop (𝓝 1) := by
    simpa only [count, Real.sqrt_eq_rpow, Nat.cast_ofNat] using
      h 2 le_rfl _ (by positivity) irrational_sqrt_two _ (pos ha hb)
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; simp; omega) tendsto_id
  have low := ((lim 2 1 (by decide) (by decide)).add
    (lim 2 2 (by decide) (by decide))).eventually (lt_mem_nhds (show (1.8 : ℝ) < 1+1 by norm_num))
  have high := ((lim 1 2 (by decide) (by decide)).comp ht).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1.1 by norm_num))
  obtain ⟨n, hn, hl, hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and (low.and high)).exists
  change 1.8 < count 2 1 n / Real.sqrt n + count 2 2 n / Real.sqrt n at hl
  change count 1 2 (2*n) / Real.sqrt (↑(2*n : ℕ)) < 1.1 at hu
  rw [← add_div, lt_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity), Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)] at hu
  have hs : Real.sqrt 2 < 1.5 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp : 0 < Real.sqrt n := by positivity
  linarith [split_le n, mul_lt_mul_of_pos_right hs hp]
