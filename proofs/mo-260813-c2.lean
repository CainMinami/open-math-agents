import OMAStatements.S_mo_260813_c2

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_260813_c2.main := by
  intro n t k a b T m τ κ C _ ht hk _ _ _ _ _ _ _ _ _ _ _ _ _ c _ hc r ε _ _ _ hs
  have hk1 : 1 ≤ k := by omega
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  let i : Fin (k + 1) := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by unfold i; split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega
  have hji : c j ≤ c i := hj i (Finset.mem_univ i)
  have hlim := (tendsto_rpow_atTop (show 0 < 1 - (r + ε) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (eventually_gt_atTop ((c i : ℝ) * (k + 1 : ℝ))))
  refine ⟨N, ?_⟩
  rintro q _ hq ⟨p, hp⟩
  obtain ⟨_, hoff, hlo, hhi⟩ := hp j
  have hq0 : (0 : ℝ) < q j := by exact_mod_cast (hq j).1.pos
  let B := (q j : ℝ) ^ (r + ε)
  have hB : 0 < B := Real.rpow_pos_of_pos hq0 _
  have hsmall : (c i : ℝ) * ((k + 1 : ℝ) * B) < q j := by
    have h : (c i : ℝ) * (k + 1 : ℝ) < (q j : ℝ) ^ (1 - (r + ε)) :=
      hN _ (hq j).2.2.le
    rw [Real.rpow_sub hq0, Real.rpow_one, lt_div_iff₀ hB, mul_assoc] at h
    exact h
  let x := p j * c i % q j
  let y := p j * c j % q j
  have hx : (x : ℝ) ≤ B := hoff i hij
  have hxy : x < y := by
    have hkb : B ≤ (k : ℝ) * B := le_mul_of_one_le_left hB.le (by exact_mod_cast hk1)
    exact_mod_cast (show (x : ℝ) < (y : ℝ) from lt_of_le_of_lt hx
      (lt_of_lt_of_le (lt_add_of_le_of_pos hkb one_pos) hlo))
  have hy : c i * y < q j := by
    exact_mod_cast (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi
      (Nat.cast_nonneg (α := ℝ) (c i))) hsmall)
  have hlt : c j * x < c i * y :=
    lt_of_le_of_lt (Nat.mul_le_mul_right x hji) (Nat.mul_lt_mul_of_pos_left hxy (hc i).1)
  have he : c j * x % q j = c i * y % q j := by
    unfold x y
    rw [Nat.mul_mod_mod, Nat.mul_mod_mod]
    congr 1
    ring
  rw [Nat.mod_eq_of_lt (hlt.trans hy), Nat.mod_eq_of_lt hy] at he
  exact hlt.ne he
