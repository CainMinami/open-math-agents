import OMAStatements.S_mo_104399_c2

open Filter OMA.S_mo_104399_c2

private theorem cast_bound {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (Padic.nonarchimedean _ _).trans (max_le ih (le_of_eq (norm_one)))

private theorem sum_bound {p : ℕ} [Fact p.Prime] {f : ℕ → ℚ_[p]} {s : ℚ_[p]}
    {b : ℝ} (hb : 0 ≤ b) (hs : HasSum f s) (hf : ∀ n, ‖f n‖ ≤ b) : ‖s‖ ≤ b := by
  have ht : Tendsto (fun t : Finset ℕ => ∑ n ∈ t, f n) atTop (nhds s) := hs
  apply le_of_tendsto ht.norm
  apply Eventually.of_forall
  intro t
  change ‖∑ n ∈ t, f n‖ ≤ b
  induction t using Finset.induction_on with
  | empty => simpa using hb
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans (max_le (hf a) ih)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104399_c2.main) := by
  rintro ⟨s, hs, hp⟩
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have small : ‖s q‖ ≤ (2 : ℝ)⁻¹ := by
    have ht := (hasSum_nat_add_iff' 2).mpr (hs q)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      mul_one, add_neg_cancel, sub_zero] at ht
    refine sum_bound (by norm_num) ht ?_
    intro n
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (m := 2) (n := n + 2) (by decide) (by omega)
    rw [hm, Nat.cast_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_mul]
    have htwo : ‖((2 : ℕ) : ℚ_[q.val])‖ = (2 : ℝ)⁻¹ := by
      simpa [q] using (Padic.norm_p (p := 2))
    rw [htwo]
    exact mul_le_of_le_one_right (by norm_num) (cast_bound m)
  let w (p : Nat.Primes) := 1 - 1 / (p.val : ℝ) ^ 3
  have hw (p : Nat.Primes) : 0 < w p := by
    have h : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ h (by decide)))
  let F (p : Nat.Primes) := ‖s p‖ ^ w p
  have hF (p : Nat.Primes) : 0 ≤ F p := Real.rpow_nonneg (norm_nonneg _) _
  have hu (p : Nat.Primes) : F p ≤ 1 := by
    refine Real.rpow_le_one (norm_nonneg _) ?_ (hw p).le
    refine sum_bound zero_le_one (hs p) ?_
    intro n
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact cast_bound _
  have hq : F q < 1 := Real.rpow_lt_one (norm_nonneg _) (small.trans_lt (by norm_num)) (hw q)
  have ht : Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, F p) atTop (nhds 1) := hp
  apply hq.not_ge
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ({q} : Finset Nat.Primes)] with t h
  have hmem : q ∈ t := h (Finset.mem_singleton_self q)
  change (∏ p ∈ t, F p) ≤ F q
  rw [← Finset.mul_prod_erase t F hmem]
  exact mul_le_of_le_one_right (hF q)
    (Finset.prod_le_one (fun p _ => hF p) (fun p _ => hu p))
