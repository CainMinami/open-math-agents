import OMAStatements.S_mo_229030_c2

open OMA.S_mo_229030_c2

private lemma hasDerivAt_iteratedDeriv_smooth {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
    (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k))) x
  simpa [iteratedDeriv_succ] using hdiff.hasDerivAt

private noncomputable def Fterm (f : ℝ → ℝ) (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ c ∈ comps n r, ∏ j : Fin r, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ)

private lemma comps_zero_right (n : ℕ) (hn : 1 ≤ n) : comps n 0 = ∅ := by
  ext c
  simp only [comps, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _; simp; omega

private lemma comps_gt (n r : ℕ) (h : n < r) : comps n r = ∅ := by
  ext c
  simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.notMem_empty, iff_false, not_and]
  intro hc hsum
  have h1 : r ≤ ∑ j : Fin r, c j := by
    calc r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j : Fin r, c j := Finset.sum_le_sum fun j _ => (hc j).1
  omega

private lemma Fterm_zero_right (f : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    Fterm f n 0 x = 0 := by
  simp [Fterm, comps_zero_right n hn]

private lemma Fterm_gt (f : ℝ → ℝ) (n r : ℕ) (h : n < r) (x : ℝ) :
    Fterm f n r x = 0 := by
  simp [Fterm, comps_gt n r h]

private lemma sum_comps_step (f : ℝ → ℝ) (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (x : ℝ) :
    ((n + 1 : ℕ) : ℝ) * Fterm f (n + 1) r x =
      (r : ℝ) * iteratedDeriv 1 f x * Fterm f n (r - 1) x +
      ∑ c ∈ comps n r, ∑ k : Fin r,
        (iteratedDeriv (c k + 1) f x / (Nat.factorial (c k) : ℝ)) *
          ∏ j ∈ Finset.univ.erase k, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ) := by
  let w (c : Fin r → ℕ) : ℝ := ∏ j : Fin r, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ)
  have hLHS : ((n + 1 : ℕ) : ℝ) * Fterm f (n + 1) r x =
      ∑ c ∈ comps (n + 1) r, ∑ k : Fin r, (c k : ℝ) * w c := by
    rw [Fterm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hsum : ∑ k : Fin r, c k = n + 1 := (Finset.mem_filter.mp hc).2
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
  rw [hLHS, Finset.sum_comm]
  have hsplit : ∀ k : Fin r,
      ∑ c ∈ comps (n + 1) r, (c k : ℝ) * w c =
        (∑ c ∈ (comps (n + 1) r).filter (fun c => c k = 1), (c k : ℝ) * w c) +
        (∑ c ∈ (comps (n + 1) r).filter (fun c => ¬ c k = 1), (c k : ℝ) * w c) :=
    fun k => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hconst : ∀ k : Fin (r' + 1),
        ∑ c ∈ (comps (n + 1) (r' + 1)).filter (fun c => c k = 1), (c k : ℝ) * w c =
          iteratedDeriv 1 f x * Fterm f n r' x := by
      intro k
      rw [Fterm, Finset.mul_sum]
      refine Finset.sum_nbij (fun c => fun j : Fin r' => c (k.succAbove j)) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, comps, Fintype.mem_piFinset, Finset.mem_Icc] at hc ⊢
        rcases hc with ⟨⟨hc_bnd, hc_sum⟩, hck⟩
        refine ⟨fun j => ?_, ?_⟩
        · have h1 := (hc_bnd (k.succAbove j)).1
          have h2 : c (k.succAbove j) ≤ n := by
            have hle : c k + c (k.succAbove j) ≤ ∑ i : Fin (r' + 1), c i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
              have hmem : k.succAbove j ∈ Finset.univ.erase k :=
                Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩
              exact add_le_add le_rfl (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
            omega
          exact ⟨h1, h2⟩
        · have := Fin.sum_univ_succAbove c k
          omega
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
        ext i
        by_cases hik : i = k
        · rw [hik, hc₁.2, hc₂.2]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          exact congr_fun heq j
      · intro c' hc'
        simp only [Finset.mem_coe, comps, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_Icc] at hc'
        let c : Fin (r' + 1) → ℕ := Fin.insertNth (α := fun _ => ℕ) k 1 c'
        refine ⟨c, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, comps, Fintype.mem_piFinset,
            Finset.mem_Icc]
          refine ⟨⟨fun i => ?_, ?_⟩, Fin.insertNth_apply_same (α := fun _ => ℕ) k 1 c'⟩
          · by_cases hik : i = k
            · rw [hik]; simp only [c, Fin.insertNth_apply_same]; omega
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              simp only [c, Fin.insertNth_apply_succAbove]
              have := hc'.1 j; omega
          · rw [Fin.sum_univ_succAbove c k]
            simp only [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hc'.2]
            omega
        · ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => ℕ) k 1 c' j
      · intro c hc
        simp only [Finset.mem_filter] at hc
        simp only [hc.2, Nat.cast_one, one_mul, w, Fin.prod_univ_succAbove _ k,
          Nat.factorial_one, Nat.cast_one, div_one]
    simp_rw [hconst]
    simp [mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_nbij (fun c => Function.update c k (c k - 1)) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, comps, Fintype.mem_piFinset, Finset.mem_Icc] at hc ⊢
      rcases hc with ⟨⟨hc_bnd, hc_sum⟩, hck⟩
      have hck2 : 2 ≤ c k := by have := (hc_bnd k).1; omega
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; have := (hc_bnd j).2; omega
        · simp only [Function.update_of_ne hjk]
          have h1 := (hc_bnd j).1
          have h2 : c j ≤ n := by
            have hle : c k + c j ≤ ∑ i : Fin r, c i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
              exact add_le_add le_rfl (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩))
            omega
          exact ⟨h1, h2⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
        have hrest : ∑ j ∈ Finset.univ.erase k, Function.update c k (c k - 1) j =
            ∑ j ∈ Finset.univ.erase k, c j :=
          Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [hrest]
        have hsum' := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)
        omega
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, comps, Fintype.mem_piFinset,
        Finset.mem_Icc] at hc₁ hc₂
      have h1 : 2 ≤ c₁ k := by have := (hc₁.1.1 k).1; omega
      have h2 : 2 ≤ c₂ k := by have := (hc₂.1.1 k).1; omega
      ext j
      by_cases hjk : j = k
      · subst hjk
        have := congr_fun heq j
        simp only [Function.update_self] at this
        omega
      · have := congr_fun heq j
        simpa [Function.update_of_ne hjk] using this
    · intro c hc
      simp only [Finset.mem_coe, comps, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc] at hc
      let c' := Function.update c k (c k + 1)
      refine ⟨c', ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, comps, Fintype.mem_piFinset,
          Finset.mem_Icc]
        refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
        · by_cases hjk : j = k
          · subst hjk; simp only [c', Function.update_self]; have := hc.1 j; omega
          · simp only [c', Function.update_of_ne hjk]; have := hc.1 j; omega
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [c', Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase k, Function.update c k (c k + 1) j =
              ∑ j ∈ Finset.univ.erase k, c j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [hrest]
          have hsum' := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)
          omega
        · simp only [c', Function.update_self]; have := (hc.1 k).1; omega
      · ext j
        by_cases hjk : j = k
        · subst hjk; simp [c']
        · simp [c', Function.update_of_ne hjk]
    · intro c hc
      simp only [Finset.mem_filter, comps, Fintype.mem_piFinset, Finset.mem_Icc] at hc
      have hck2 : 2 ≤ c k := by have := (hc.1.1 k).1; omega
      simp only [w, Function.update_self, show c k - 1 + 1 = c k by omega]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hrest : ∏ j ∈ Finset.univ.erase k,
            iteratedDeriv (Function.update c k (c k - 1) j) f x /
              (Nat.factorial (Function.update c k (c k - 1) j) : ℝ) =
          ∏ j ∈ Finset.univ.erase k, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ) :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, ← mul_assoc]
      congr 1
      have hfac : (Nat.factorial (c k) : ℝ) = (c k : ℝ) * (Nat.factorial (c k - 1) : ℝ) := by
        have h1 : c k = (c k - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ]
        push_cast
        congr 1
        exact_mod_cast h1.symm
      have hck0 : (c k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]
      field_simp [hck0]

private lemma hasDerivAt_Fterm {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (n r : ℕ) (x : ℝ) :
    HasDerivAt (Fterm f n r)
      (∑ c ∈ comps n r, ∑ k : Fin r,
        (iteratedDeriv (c k + 1) f x / (Nat.factorial (c k) : ℝ)) *
          ∏ j ∈ Finset.univ.erase k, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ)) x := by
  unfold Fterm
  refine HasDerivAt.fun_sum fun c _ => ?_
  have hprod := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun j : Fin r => fun y : ℝ => iteratedDeriv (c j) f y / (Nat.factorial (c j) : ℝ))
    (f' := fun j : Fin r => iteratedDeriv (c j + 1) f x / (Nat.factorial (c j) : ℝ))
    (fun j _ => (hasDerivAt_iteratedDeriv_smooth hf (c j) x).div_const _)
  have hfun : (∏ i : Fin r, fun y : ℝ => iteratedDeriv (c i) f y / (Nat.factorial (c i) : ℝ)) =
      (fun y : ℝ => ∏ j : Fin r, iteratedDeriv (c j) f y / (Nat.factorial (c j) : ℝ)) := by
    funext y; simp [Finset.prod_apply]
  rw [hfun] at hprod
  simpa only [smul_eq_mul, mul_comm] using hprod

theorem OMA.solution : type_of% @OMA.S_mo_229030_c2.main := by
  intro n hn f g hf hg
  induction n, hn using Nat.le_induction with
  | base =>
    intro x
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one, Nat.cast_one, div_one,
      iteratedDeriv_one]
    have hcomps : comps 1 1 = {fun _ => 1} := by
      ext c
      simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h; ext i; fin_cases i; exact h.2
      · rintro rfl; simp
    rw [hcomps, Finset.sum_singleton, Fin.prod_univ_one]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one]
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      ((hasDerivAt_iteratedDeriv_smooth hg 0 (f x)).comp x
        (hasDerivAt_iteratedDeriv_smooth hf 0 x)).deriv
  | succ n hn ih =>
    intro x
    have hfun : (fun y => iteratedDeriv n (g ∘ f) y / (Nat.factorial n : ℝ)) =
        (fun y => ∑ r ∈ Finset.Icc 1 n,
          iteratedDeriv r g (f y) / (Nat.factorial r : ℝ) * Fterm f n r y) := by
      funext y; exact ih y
    have hLHS : HasDerivAt (fun y => iteratedDeriv n (g ∘ f) y / (Nat.factorial n : ℝ))
        (iteratedDeriv (n + 1) (g ∘ f) x / (Nat.factorial n : ℝ)) x :=
      (hasDerivAt_iteratedDeriv_smooth (hg.comp hf) n x).div_const _
    have hRHS : HasDerivAt (fun y => ∑ r ∈ Finset.Icc 1 n,
          iteratedDeriv r g (f y) / (Nat.factorial r : ℝ) * Fterm f n r y)
        (∑ r ∈ Finset.Icc 1 n,
          ((iteratedDeriv (r + 1) g (f x) * iteratedDeriv 1 f x / (Nat.factorial r : ℝ)) *
            Fterm f n r x +
          (iteratedDeriv r g (f x) / (Nat.factorial r : ℝ)) *
            ∑ c ∈ comps n r, ∑ k : Fin r,
              (iteratedDeriv (c k + 1) f x / (Nat.factorial (c k) : ℝ)) *
                ∏ j ∈ Finset.univ.erase k,
                  iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ))) x := by
      refine HasDerivAt.fun_sum fun r _ => ?_
      have hg' : HasDerivAt (fun y => iteratedDeriv r g (f y) / (Nat.factorial r : ℝ))
          (iteratedDeriv (r + 1) g (f x) * iteratedDeriv 1 f x / (Nat.factorial r : ℝ)) x := by
        have h1 := (hasDerivAt_iteratedDeriv_smooth hg r (f x)).comp x
          (hasDerivAt_iteratedDeriv_smooth hf 0 x)
        simpa [iteratedDeriv_one] using h1.div_const (Nat.factorial r : ℝ)
      exact hg'.mul (hasDerivAt_Fterm hf n r x)
    rw [hfun] at hLHS
    have heq := hLHS.unique hRHS
    have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hGoal : ((n + 1 : ℕ) : ℝ) * (iteratedDeriv (n + 1) (g ∘ f) x / (Nat.factorial (n + 1) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc 1 (n + 1),
          iteratedDeriv r g (f x) / (Nat.factorial r : ℝ) * Fterm f (n + 1) r x := by
      have hL : ((n + 1 : ℕ) : ℝ) * (iteratedDeriv (n + 1) (g ∘ f) x / (Nat.factorial (n + 1) : ℝ)) =
          iteratedDeriv (n + 1) (g ∘ f) x / (Nat.factorial n : ℝ) := by
        rw [hfac]; field_simp [hn1]
      rw [hL, heq, Finset.mul_sum]
      have hR : ∑ r ∈ Finset.Icc 1 (n + 1),
          ((n + 1 : ℕ) : ℝ) * (iteratedDeriv r g (f x) / (Nat.factorial r : ℝ) * Fterm f (n + 1) r x) =
          (∑ r ∈ Finset.Icc 1 (n + 1),
            iteratedDeriv r g (f x) / (Nat.factorial r : ℝ) *
              ((r : ℝ) * iteratedDeriv 1 f x * Fterm f n (r - 1) x)) +
          (∑ r ∈ Finset.Icc 1 (n + 1),
            iteratedDeriv r g (f x) / (Nat.factorial r : ℝ) *
              ∑ c ∈ comps n r, ∑ k : Fin r,
                (iteratedDeriv (c k + 1) f x / (Nat.factorial (c k) : ℝ)) *
                  ∏ j ∈ Finset.univ.erase k,
                    iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [← mul_add, ← sum_comps_step f n r hn hr1 x]
        ring
      rw [hR, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n + 1),
          Finset.sum_insert (by simp)]
        rw [Fterm_zero_right f n hn x, mul_zero, mul_zero, zero_add]
        refine Finset.sum_nbij (fun r => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; dsimp only at h; omega
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr
          exact ⟨r - 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
        · intro r _
          simp only [Nat.add_sub_cancel]
          have hrfac : (Nat.factorial (r + 1) : ℝ) = ((r + 1 : ℕ) : ℝ) * (Nat.factorial r : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rfl
          have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          rw [hrfac]; push_cast; field_simp [hr0]
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        rw [comps_gt n (n + 1) (by omega), Finset.sum_empty, mul_zero, add_zero]
    exact mul_left_cancel₀ hn1 hGoal
