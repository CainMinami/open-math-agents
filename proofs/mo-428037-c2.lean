import OMAStatements.S_mo_428037_c2

open OMA.S_mo_428037_c2 Filter Topology Set

private theorem splitBound (s : ℕ → Fin 3) (m n : ℕ) :
    (words s (m+n)).ncard ≤ (words s m).ncard * (words s n).ncard := by
  rw [← Set.ncard_prod]
  let cut := fun w : Fin (m+n) → Fin 3 =>
    ((fun i : Fin m => w ⟨i.val, by omega⟩),
     (fun i : Fin n => w ⟨m+i.val, by omega⟩))
  refine Set.ncard_le_ncard_of_injOn cut ?_ ?_
  · rintro _ ⟨j, rfl⟩
    refine ⟨⟨j, rfl⟩, ⟨j+m, ?_⟩⟩
    funext i
    simp [cut, Nat.add_assoc]
  · intro v _ w _ e
    funext i
    by_cases hi : i.val < m
    · exact congrFun (congrArg Prod.fst e) ⟨i.val, hi⟩
    · have eq := congrFun (congrArg Prod.snd e) ⟨i.val-m, by omega⟩
      simp only [cut, Nat.add_sub_of_le (le_of_not_gt hi), Fin.eta] at eq
      exact eq

private theorem prefixes (s : ℕ → Fin 3) (m : ℕ) :
    (fun x : ℕ → Fin 3 => fun i : Fin m => x i.val) '' orbitClosure s = words s m := by
  let p := fun x : ℕ → Fin 3 => fun i : Fin m => x i.val
  have hp : Continuous p := continuous_pi fun i => continuous_apply i.val
  have hc : IsClosed (p ⁻¹' words s m) :=
    (Set.toFinite (words s m)).isClosed.preimage hp
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply (show orbitClosure s ⊆ p ⁻¹' words s m from closure_minimal ?_ hc) hx
    rintro _ ⟨j, rfl⟩
    exact ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨fun i => s (j+i), subset_closure ⟨j, rfl⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_428037_c2.main := by
  intro k f a _ _ eigen
  let s := signs a
  let u := fun m => Real.logb 2 (words s m).ncard
  have pos (m : ℕ) : 0 < (words s m).ncard :=
    (Set.ncard_pos).2 ⟨_, 0, rfl⟩
  have rp (m : ℕ) : 0 < ((words s m).ncard : ℝ) := by exact_mod_cast pos m
  have sub : Subadditive u := by
    intro m n
    unfold u
    rw [← Real.logb_mul (rp m).ne' (rp n).ne']
    apply Real.logb_le_logb_of_le (by norm_num) (rp _)
    exact_mod_cast splitBound s m n
  have bd : BddBelow (range fun m : ℕ => u m / m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast (show 1 ≤ (words s m).ncard from pos m)
  have lim := sub.tendsto_lim bd
  refine ⟨sub.lim, lim, ?_⟩
  intro z hz nz
  have same : signs (fun n => (hecke k f n z / f z).re) = s := by
    funext j
    simp only [s, signs, eigen (j+1) (Nat.succ_pos j) z hz, mul_div_cancel_right₀ _ nz,
      Complex.ofReal_re]
  rw [same]
  intro r
  simp only [prefixes]
  have small : Tendsto (fun m : ℕ => (r : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (lim.comp (tendsto_add_atTop_nat r)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add small)
  rw [add_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change u (m+r) / ((m+r : ℕ) : ℝ) * (1 + (r : ℝ) / m) = u (m+r) / m
  rw [Nat.cast_add]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr : (0 : ℝ) < (m : ℝ) + r := by positivity
  field_simp
