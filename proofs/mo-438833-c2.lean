import OMAStatements.S_mo_438833_c2

open OMA.S_mo_438833_c2

private lemma coord (n : ℕ) (i : Fin (n+1)) (x : Vec n) :
    dot n (q n i.val) x = x i := by
  simp [dot, q, ← Fin.ext_iff]

private lemma steps (n : ℕ) : Arnoldi n := by
  have orth : ∀ j ≤ n, ∀ k ≤ n, dot n (q n j) (q n k) = if j = k then 1 else 0 := by
    intro j hj k _
    exact coord n ⟨j, by omega⟩ (q n k)
  refine ⟨orth, ?_⟩
  intro j hj
  have hs : shift n (q n j) = q n (j+1) := by
    funext i
    unfold shift q prev
    split <;> simp only [Fin.val_last] <;> split_ifs <;> first | rfl | omega
  rw [hs, Finset.sum_eq_zero, sub_zero]
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [orth k (by omega) _ hj, if_neg (by omega), zero_smul]

private lemma early (n m : ℕ) (hm : m ≤ n) (z : ℂ) (hz : Ritz n m z) : z = 0 := by
  obtain ⟨x, hx, supp, eq⟩ := hz
  by_contra h
  apply hx
  funext i
  suffices ∀ j : ℕ, ∀ a : Fin (n+1), a.val = j → x a = 0 from this _ i rfl
  intro j
  induction j with
  | zero =>
    intro a ha
    by_cases b : a.val < m
    · specialize eq a b
      rw [coord, coord, shift, prev, dif_pos ha, supp _ (by simp; omega)] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left h
    · exact supp a (by omega)
  | succ j ih =>
    intro a ha
    by_cases b : a.val < m
    · specialize eq a b
      rw [coord, coord, shift, ih _ (by unfold prev; rw [dif_neg (by omega)]; simp [ha])] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left h
    · exact supp a (by omega)

private lemma unitNorm (n : ℕ) (w : ℂ) (y : Vec n) (hy : y ≠ 0)
    (he : shift n y = w • y) : ‖w‖ = 1 := by
  have inj : Function.Injective (prev n) := by
    intro i j h
    apply Fin.ext
    have e := congrArg Fin.val h
    unfold prev at e
    split_ifs at e <;> simp only [Fin.val_last] at e <;> omega
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  have pos : 0 < ∑ i, ‖y i‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i, Finset.mem_univ _, norm_pos_iff.mpr hi⟩
  apply mul_right_cancel₀ pos.ne'
  rw [one_mul, Finset.mul_sum]
  refine Eq.trans ?_ (p.sum_comp (fun i => ‖y i‖))
  apply Finset.sum_congr rfl
  intro i _
  change ‖w‖ * ‖y i‖ = ‖shift n y i‖
  rw [he, Pi.smul_apply, smul_eq_mul, norm_mul]

private lemma full (n : ℕ) : Success n (n+1) := by
  have h : (1 : Vec n) ≠ 0 := one_ne_zero
  refine ⟨1, 1, ⟨1, h, ?_, ?_⟩, ⟨1, h, ?_⟩, ?_⟩
  · intro i hi
    omega
  · intro i _
    simp [coord, shift]
  · rw [one_smul]
    rfl
  · simp

private lemma cost (C n : ℕ) (hn : 2*C ≤ n) :
    C * ((n+1)^2 + (n+1)) < work n (n+1) := by
  unfold work
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]
  have h := Finset.sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at h
  have e : C * (n+2) < (∑ i ∈ Finset.range (n+1), i) + (n+1) := by
    nlinarith [Nat.mul_le_mul_right (n+2) hn]
  convert Nat.mul_lt_mul_of_pos_right e (show 0 < n+1 by omega) using 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_438833_c2.main := by
  intro C B
  let n := 2*C+B
  refine ⟨n, by unfold n; omega, steps n, full n, ?_⟩
  intro m hm hs
  have eq : m = n+1 := by
    by_contra h
    obtain ⟨z, w, hz, ⟨y, hy, he⟩, hd⟩ := hs
    rw [early n m (by omega) z hz, zero_sub, norm_neg, unitNorm n w y hy he] at hd
    norm_num at hd
  subst m
  exact ⟨rfl, cost C n (by unfold n; omega), by simp [space, sq]⟩
