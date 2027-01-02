import OMAStatements.S_mo_209974_c2

open OMA.S_mo_209974_c2

private theorem zero_iter (u : Term) (h : u.c = 0) (n : ℕ) :
    (alpha^[n] u).c = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; simp [alpha, ih]

private theorem iterA (k n : ℕ) :
    alpha^[n] (termA exampleA 1 0 k) =
      ⟨(2/3 : ℂ)^k * k.choose n, (k : ℤ) - n, n⟩ := by
  induction n with
  | zero => simp [termA, exampleA]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [alpha, Int.cast_sub, Int.cast_natCast, Nat.cast_succ]
    congr 1
    · apply (div_eq_iff (by exact_mod_cast Nat.succ_ne_zero n :
          (n : ℂ) + 1 ≠ 0)).2
      by_cases h : n ≤ k
      · have e := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq k n)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at e
        rw [mul_assoc, ← e, mul_assoc]
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < n),
            Nat.choose_eq_zero_of_lt (by omega : k < n + 1)]
        simp
    · omega

private theorem act (s : ℂ) (m k n : ℕ) :
    action exampleA 0 1 1 s m k n =
      if m = 0 then (2/3 : ℂ)^k * k.choose n * s^n else 0 := by
  have hb := zero_iter (termB 0 1 m k) (by simp [termB]) n
  by_cases h : m = 0
  · subst m
    simp [action, evaluate, iterA, hb]
  · have ha := zero_iter (termA exampleA 1 m k) (by simp [termA, exampleA, h]) n
    simp [action, evaluate, ha, hb, h]

private theorem inner (s : ℂ) (m k : ℕ) :
    HasSum (fun n => (1 : ℂ) * action exampleA 0 1 1 s m k n)
      (if m = 0 then ((2/3 : ℂ)*(s+1))^k else 0) := by
  by_cases h : m = 0
  · simp only [act, if_pos h, one_mul]
    rw [mul_pow, add_pow, Finset.mul_sum]
    refine (hasSum_sum_of_ne_finset_zero (f := fun n : ℕ =>
      (2/3 : ℂ)^k * k.choose n * s^n) (s := Finset.range (k+1)) ?_).congr_fun
      (fun _ => rfl) |>.trans_eq ?_
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt (by omega : k < n)]
    · apply congrArg nhds
      apply Finset.sum_congr rfl
      intro i _
      rw [one_pow]
      ring
  · simp [act, h]

private theorem outer {x v : ℂ} (hx : HasSum (fun k : ℕ => x^k) v) :
    DoubleSum (fun m k => if m = 0 then x^k else 0) v := by
  refine ⟨_, ?_, hasSum_ite_eq (0 : ℕ) v⟩
  intro m
  by_cases h : m = 0
  · simpa [h] using hx
  · simp [h]

private theorem ratio : ‖(2/3 : ℂ)‖ = 2/3 := by
  norm_num [norm_div, show (3 : ℂ) = ↑(3 : ℝ) by norm_num,
    Complex.norm_of_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_209974_c2.main := by
  refine ⟨⟨fun _ => 3, ?_, fun _ _ => analyticAt_const⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    unfold InputSum
    simp only [act, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    apply outer
    have hg := hasSum_geometric_of_norm_lt_one (show ‖(2/3 : ℂ)‖ < 1 by rw [ratio]; norm_num)
    rw [show (1 - (2/3 : ℂ))⁻¹ = 3 by norm_num] at hg
    exact hg
  · intro z hz
    simpa [G] using hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hz.symm)
  · intro s hs
    refine ⟨_, inner s, outer ?_⟩
    have h : ‖(2/3 : ℂ) * (s+1)‖ < 1 := by
      rw [norm_mul, ratio]
      have ht := norm_add_le s 1
      rw [norm_one] at ht
      linarith
    have hg := hasSum_geometric_of_norm_lt_one h
    rw [show 1 - (2/3 : ℂ) * (s+1) = (1-2*s)/3 by ring, inv_div] at hg
    exact hg
  · refine ⟨by norm_num [norm_div], ?_, ?_⟩
    · exact (analyticAt_const.sub analyticAt_id).inv (by norm_num)
    · rintro ⟨v, u, hu, r, hr, _⟩
      have hs := (hr 0).summable
      have he : u 0 = fun k => ((2/3 : ℂ)*((1/2 : ℂ)+1))^k := by
        funext k
        exact (hu 0 k).unique (inner (1/2) 0 k)
      rw [he, summable_geometric_iff_norm_lt_one] at hs
      norm_num [show (2/3 : ℂ)*(1/2+1) = 1 by norm_num] at hs
