import OMAStatements.S_oeis_a005517_c2

open Nat OMA.S_oeis_a005517_c2

lemma pth (k : ℕ) : (nth Nat.Prime k).Prime := nth_mem_of_infinite infinite_setOfPred_prime _

lemma pmono : Monotone (nth Nat.Prime) := nth_monotone infinite_setOfPred_prime

lemma p2mul (k : ℕ) (hk : 4 ≤ k) : 2 * (k + 1) ≤ nth Nat.Prime k := by
  induction k, hk using Nat.le_induction with
  | base => simp [nth_prime_four_eq_eleven]
  | succ k hk ih =>
    have hp := pth k
    have hq := pth (k + 1)
    have hlt : nth Nat.Prime k < nth Nat.Prime (k + 1) :=
      nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self k)
    have ho1 : Odd (nth Nat.Prime k) := hp.odd_of_ne_two (by
      have := add_two_le_nth_prime k; omega)
    have ho2 : Odd (nth Nat.Prime (k + 1)) := hq.odd_of_ne_two (by
      have := add_two_le_nth_prime (k + 1); omega)
    rcases ho1 with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩; omega

lemma szpos (T : RTree) : 1 ≤ T.size := by cases T; simp [RTree.size]

lemma mpos (T : RTree) : 1 ≤ matula T := by
  cases T with
  | node cs =>
    refine succ_le_of_lt ?_
    simp only [matula]
    exact List.prod_pos fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
      exact (pth _).pos

lemma prod_pow (cs : List RTree) (f : RTree → ℕ) (e : ℕ) :
    (cs.map f).prod ^ e = (cs.map fun t => f t ^ e).prod := by
  induction cs with
  | nil => simp
  | cons t ts ih => simp [mul_pow, ih]

lemma prod_ge (cs : List RTree) (f : RTree → ℕ) (hf : ∀ t ∈ cs, 5 ^ t.size ≤ f t) :
    5 ^ (cs.map RTree.size).sum ≤ (cs.map f).prod := by
  induction cs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact mul_le_mul (hf t (by simp)) (ih fun u hu => hf u (by simp [hu])) (Nat.zero_le _)
      (Nat.zero_le _)

lemma cube_child (T : RTree) (hT : 5 ^ (T.size - 1) ≤ matula T ^ 3) :
    5 ^ T.size ≤ nth Nat.Prime (matula T - 1) ^ 3 := by
  have hm := mpos T
  have hs := szpos T
  have hp2 : 2 ≤ nth Nat.Prime (matula T - 1) := (pth _).two_le
  by_cases h1 : T.size = 1
  · rw [h1]; exact le_trans (by decide : 5 ≤ 2 ^ 3) (pow_le_pow_left' hp2 3)
  by_cases h2 : T.size = 2
  · rw [h2] at hT ⊢
    have hm2 : 2 ≤ matula T := by
      by_contra h; have : matula T = 1 := by omega
      simp [this] at hT
    have : 3 ≤ nth Nat.Prime (matula T - 1) := by
      simpa [nth_prime_one_eq_three] using pmono (show 1 ≤ matula T - 1 by omega)
    exact le_trans (by decide : 5 ^ 2 ≤ 3 ^ 3) (pow_le_pow_left' this 3)
  by_cases h3 : T.size = 3
  · rw [h3] at hT ⊢
    have hm3 : 3 ≤ matula T := by
      by_contra h
      have : matula T = 1 ∨ matula T = 2 := by omega
      rcases this with h | h <;> simp [h] at hT
    have : 5 ≤ nth Nat.Prime (matula T - 1) := by
      simpa [nth_prime_two_eq_five] using pmono (show 2 ≤ matula T - 1 by omega)
    exact pow_le_pow_left' this 3
  · have hs4 : 4 ≤ T.size := by omega
    have hm5 : 5 ≤ matula T := by
      have : 125 ≤ matula T ^ 3 :=
        le_trans (pow_le_pow_right' (by decide : 1 ≤ 5) (show 3 ≤ T.size - 1 by omega)) hT
      by_contra h; have := pow_le_pow_left' (show matula T ≤ 4 by omega) 3; omega
    have hp : 2 * matula T ≤ nth Nat.Prime (matula T - 1) := by
      simpa [Nat.sub_add_cancel hm] using p2mul (matula T - 1) (by omega)
    have : 5 * 5 ^ (T.size - 1) ≤ nth Nat.Prime (matula T - 1) ^ 3 :=
      calc 5 * 5 ^ (T.size - 1) ≤ 8 * 5 ^ (T.size - 1) := mul_le_mul_right _ (by decide)
        _ ≤ 8 * matula T ^ 3 := mul_le_mul_left 8 hT
        _ = (2 * matula T) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_left' hp 3
    have hpow : 5 ^ T.size = 5 * 5 ^ (T.size - 1) :=
      (congrArg (5 ^ ·) (Nat.sub_add_cancel hs).symm).trans (by rw [pow_succ, mul_comm])
    rwa [hpow]

lemma cube_ge : ∀ T : RTree, 5 ^ (T.size - 1) ≤ matula T ^ 3
  | .node cs => by
    have hs : (RTree.node cs).size - 1 = (cs.map RTree.size).sum := by simp [RTree.size]
    rw [hs, matula, prod_pow]
    exact prod_ge cs _ fun t ht => cube_child t (cube_ge t)
termination_by T => T.size
decreasing_by
  simp only [RTree.size]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := RTree.size) ht)
  omega

lemma cube_child27 (T : RTree) (hs2 : 2 ≤ T.size) (hne3 : T.size ≠ 3) :
    27 * 5 ^ (T.size - 2) ≤ nth Nat.Prime (matula T - 1) ^ 3 := by
  have hm := mpos T
  have hT := cube_ge T
  by_cases h2 : T.size = 2
  · rw [h2] at hT ⊢
    have hm2 : 2 ≤ matula T := by
      by_contra h; have : matula T = 1 := by omega
      simp [this] at hT
    have : 3 ≤ nth Nat.Prime (matula T - 1) := by
      simpa [nth_prime_one_eq_three] using pmono (show 1 ≤ matula T - 1 by omega)
    simpa using pow_le_pow_left' this 3
  · have hs4 : 4 ≤ T.size := by omega
    have hm5 : 5 ≤ matula T := by
      have : 125 ≤ matula T ^ 3 :=
        le_trans (pow_le_pow_right' (by decide : 1 ≤ 5) (show 3 ≤ T.size - 1 by omega)) hT
      by_contra h; have := pow_le_pow_left' (show matula T ≤ 4 by omega) 3; omega
    have hp : 2 * matula T ≤ nth Nat.Prime (matula T - 1) := by
      simpa [Nat.sub_add_cancel hm] using p2mul (matula T - 1) (by omega)
    have hpow : 5 ^ (T.size - 1) = 5 * 5 ^ (T.size - 2) := by rw [← pow_succ']; congr 1; omega
    calc 27 * 5 ^ (T.size - 2) ≤ 40 * 5 ^ (T.size - 2) := mul_le_mul_right _ (by decide)
      _ = 8 * (5 * 5 ^ (T.size - 2)) := by ring
      _ = 8 * 5 ^ (T.size - 1) := by rw [hpow]
      _ ≤ 8 * matula T ^ 3 := mul_le_mul_left 8 hT
      _ = (2 * matula T) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left' hp 3

lemma prod_one {cs : List RTree} {f : RTree → ℕ} (hf : ∀ t ∈ cs, 5 ^ t.size ≤ f t)
    {t0 : RTree} (ht0 : t0 ∈ cs) {c : ℕ} (h0 : c * 5 ^ (t0.size - 2) ≤ f t0) (h2 : 2 ≤ t0.size) :
    c * 5 ^ ((cs.map RTree.size).sum - 2) ≤ (cs.map f).prod := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht0
  have h1 := prod_ge l1 f fun t ht => hf t (by simp [ht])
  have h2' := prod_ge l2 f fun t ht => hf t (by simp [ht])
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.prod_append,
    List.prod_cons]
  have : (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 2 =
      (l1.map RTree.size).sum + (t0.size - 2 + (l2.map RTree.size).sum) := by omega
  rw [this, pow_add, pow_add]
  calc c * (5 ^ (l1.map RTree.size).sum * (5 ^ (t0.size - 2) * 5 ^ (l2.map RTree.size).sum))
      = 5 ^ (l1.map RTree.size).sum * (c * 5 ^ (t0.size - 2) * 5 ^ (l2.map RTree.size).sum) := by ring
    _ ≤ _ := mul_le_mul h1 (mul_le_mul h0 h2' (Nat.zero_le _) (Nat.zero_le _))
        (Nat.zero_le _) (Nat.zero_le _)

lemma two_sz (cs : List RTree) (s : ℕ)
    (h : 2 ≤ (cs.filter fun t => t.size == s).length) :
    ∃ l1 t1 l2 t2 l3, cs = l1 ++ t1 :: l2 ++ t2 :: l3 ∧ t1.size = s ∧ t2.size = s := by
  induction cs with
  | nil => simp at h
  | cons t ts ih =>
    by_cases ht : t.size = s
    · simp only [List.filter_cons, beq_iff_eq.mpr ht, ↓reduceIte, List.length_cons] at h
      obtain ⟨t2, ht2⟩ := List.exists_mem_of_length_pos (show 0 < (ts.filter fun u => u.size == s).length by omega)
      rw [List.mem_filter, beq_iff_eq] at ht2
      obtain ⟨l2, l3, rfl⟩ := List.append_of_mem ht2.1
      exact ⟨[], t, l2, t2, l3, rfl, ht, ht2.2⟩
    · simp only [List.filter_cons, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨l1, t1, l2, t2, l3, rfl, h1, h2⟩ := ih h
      exact ⟨t :: l1, t1, l2, t2, l3, rfl, h1, h2⟩

lemma cnt_mod (cs : List RTree) (s : ℕ) (hs : s % 3 ≠ 0)
    (hall : ∀ t ∈ cs, t.size = s ∨ t.size % 3 = 0) :
    (cs.map RTree.size).sum % 3 = (s * (cs.filter fun t => t.size == s).length) % 3 := by
  induction cs with
  | nil => simp
  | cons t ts ih =>
    have ih' := ih fun u hu => hall u (by simp [hu])
    rcases hall t (by simp) with h | h
    · simp [h, add_mod, mul_add, ih']; omega
    · have : t.size ≠ s := by intro e; rw [e] at h; exact hs h
      simp [this, add_mod, h, ih']

lemma cube_le (a b : ℕ) (h : a ^ 3 ≤ b ^ 3) : a ≤ b :=
  le_of_not_gt fun hlt => not_lt_of_ge h (Nat.pow_lt_pow_left hlt (by decide))

lemma m_ge (T : RTree) : deutsch T.size ≤ matula T := by
  have hs := szpos T
  have hm := mpos T
  have hc := cube_ge T
  by_cases h1 : T.size = 1
  · rw [h1]; simp [deutsch]; exact hm
  by_cases h2 : T.size = 2
  · rw [h2] at hc ⊢; simp [deutsch]
    by_contra h; have : matula T = 1 := by omega
    simp [this] at hc
  have hs3 : 3 ≤ T.size := by omega
  cases T with
  | node cs =>
    have hsum : (cs.map RTree.size).sum = (RTree.node cs).size - 1 := by simp [RTree.size]
    have hf : ∀ t ∈ cs, 5 ^ t.size ≤ nth Nat.Prime (matula t - 1) ^ 3 :=
      fun t _ => cube_child t (cube_ge t)
    have hprod : matula (RTree.node cs) ^ 3 =
        (cs.map fun t => nth Nat.Prime (matula t - 1) ^ 3).prod := by simp [matula, prod_pow]
    have hmod : (RTree.node cs).size % 3 = 0 ∨ (RTree.node cs).size % 3 = 1 ∨
        (RTree.node cs).size % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · set k := ((RTree.node cs).size - 3) / 3
      have hd : deutsch (RTree.node cs).size = 3 * 5 ^ k := by
        unfold deutsch; simp [show (RTree.node cs).size ≠ 0 by omega,
          show (RTree.node cs).size ≠ 1 by omega, show (RTree.node cs).size ≠ 2 by omega, hm0, k]
      rw [hd]; refine cube_le _ _ ?_
      have : (3 * 5 ^ k) ^ 3 = 27 * 5 ^ ((cs.map RTree.size).sum - 2) := by
        have : 3 * k = (cs.map RTree.size).sum - 2 := by omega
        rw [mul_pow, ← pow_mul, mul_comm k 3, this]; ring
      rw [this, hprod]
      by_cases hex : ∃ t ∈ cs, 2 ≤ t.size ∧ t.size ≠ 3
      · obtain ⟨t0, ht0, ht2, ht3⟩ := hex
        exact prod_one hf ht0 (cube_child27 t0 ht2 ht3) ht2
      · push Not at hex
        have hall : ∀ t ∈ cs, t.size = 1 ∨ t.size = 3 := fun t ht => by
          have := szpos t; by_cases h : t.size = 1 <;> [exact Or.inl h; exact Or.inr (hex t ht (by omega))]
        have hcnt : 2 ≤ (cs.filter fun t => t.size == 1).length := by
          have := cnt_mod cs 1 (by decide) (fun t ht => (hall t ht).imp id (by intro h; omega))
          omega
        obtain ⟨l1, t1, l2, t2, l3, rfl, ht1, ht2⟩ := two_sz cs 1 hcnt
        have hp1 : 8 ≤ nth Nat.Prime (matula t1 - 1) ^ 3 := pow_le_pow_left' (pth _).two_le 3
        have hp2 : 8 ≤ nth Nat.Prime (matula t2 - 1) ^ 3 := pow_le_pow_left' (pth _).two_le 3
        have g1 := prod_ge l1 _ fun t ht => hf t (by simp [ht])
        have g2 := prod_ge l2 _ fun t ht => hf t (by simp [ht])
        have g3 := prod_ge l3 _ fun t ht => hf t (by simp [ht])
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.prod_append,
          List.prod_cons, ht1, ht2]
        have : (l1.map RTree.size).sum + (1 + (l2.map RTree.size).sum) + (1 + (l3.map RTree.size).sum) - 2 =
            (l1.map RTree.size).sum + (l2.map RTree.size).sum + (l3.map RTree.size).sum := by omega
        rw [this, pow_add, pow_add]
        calc 27 * (5 ^ (l1.map RTree.size).sum * 5 ^ (l2.map RTree.size).sum * 5 ^ (l3.map RTree.size).sum)
            ≤ 64 * (5 ^ (l1.map RTree.size).sum * 5 ^ (l2.map RTree.size).sum * 5 ^ (l3.map RTree.size).sum) :=
              mul_le_mul_right _ (by decide)
          _ = 5 ^ (l1.map RTree.size).sum * (8 * 5 ^ (l2.map RTree.size).sum) *
                (8 * 5 ^ (l3.map RTree.size).sum) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul g1 (mul_le_mul hp1 g2 (Nat.zero_le _) (Nat.zero_le _))
                (Nat.zero_le _) (Nat.zero_le _))
              (mul_le_mul hp2 g3 (Nat.zero_le _) (Nat.zero_le _))
              (Nat.zero_le _) (Nat.zero_le _)
    · set k := ((RTree.node cs).size - 1) / 3
      have hd : deutsch (RTree.node cs).size = 5 ^ k := by
        unfold deutsch; simp [show (RTree.node cs).size ≠ 0 by omega,
          show (RTree.node cs).size ≠ 1 by omega, show (RTree.node cs).size ≠ 2 by omega,
          show (RTree.node cs).size % 3 ≠ 0 by omega, hm1, k]
      rw [hd]; refine cube_le _ _ ?_
      rw [← pow_mul, show k * 3 = (RTree.node cs).size - 1 by omega]
      exact hc
    · set k := ((RTree.node cs).size - 5) / 3
      have hd : deutsch (RTree.node cs).size = 9 * 5 ^ k := by
        unfold deutsch; simp [show (RTree.node cs).size ≠ 0 by omega,
          show (RTree.node cs).size ≠ 1 by omega, show (RTree.node cs).size ≠ 2 by omega,
          show (RTree.node cs).size % 3 ≠ 0 by omega, show (RTree.node cs).size % 3 ≠ 1 by omega, k]
      rw [hd]; refine cube_le _ _ ?_
      have : (9 * 5 ^ k) ^ 3 = 729 * 5 ^ ((cs.map RTree.size).sum - 4) := by
        have : 3 * k = (cs.map RTree.size).sum - 4 := by omega
        rw [mul_pow, ← pow_mul, mul_comm k 3, this]; ring
      rw [this, hprod]
      by_cases hex : ∃ t ∈ cs, t.size = 1 ∨ 4 ≤ t.size
      · obtain ⟨t0, ht0, h14⟩ := hex
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht0
        have g1 := prod_ge l1 _ fun t ht => hf t (by simp [ht])
        have g2 := prod_ge l2 _ fun t ht => hf t (by simp [ht])
        have h0 : 8 * 5 ^ (t0.size - 1) ≤ nth Nat.Prime (matula t0 - 1) ^ 3 := by
          rcases h14 with h | h
          · rw [h]; simpa using pow_le_pow_left' (pth _).two_le 3
          · have hT0 := cube_ge t0
            have hm5 : 5 ≤ matula t0 := by
              have : 125 ≤ matula t0 ^ 3 :=
                le_trans (pow_le_pow_right' (by decide : 1 ≤ 5) (show 3 ≤ t0.size - 1 by omega)) hT0
              by_contra hlt; have := pow_le_pow_left' (show matula t0 ≤ 4 by omega) 3; omega
            have hp : 2 * matula t0 ≤ nth Nat.Prime (matula t0 - 1) := by
              simpa [Nat.sub_add_cancel (mpos t0)] using p2mul (matula t0 - 1) (by omega)
            calc 8 * 5 ^ (t0.size - 1) ≤ 8 * matula t0 ^ 3 := mul_le_mul_left 8 hT0
              _ = (2 * matula t0) ^ 3 := by ring
              _ ≤ _ := pow_le_pow_left' hp 3
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.prod_append,
          List.prod_cons]
        have e1 : (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 1 =
            ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4) + 3 := by
          have : 4 ≤ (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) := by
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum; omega
          omega
        have e2 : (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 1 =
            (l1.map RTree.size).sum + (t0.size - 1 + (l2.map RTree.size).sum) := by
          have := szpos t0; omega
        calc 729 * 5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4)
            ≤ 1000 * 5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4) :=
              mul_le_mul_right _ (by decide)
          _ = 8 * (5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4) * 5 ^ 3) := by ring
          _ = 8 * 5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 1) := by
              rw [← pow_add, ← e1]
          _ = 5 ^ (l1.map RTree.size).sum * (8 * 5 ^ (t0.size - 1) * 5 ^ (l2.map RTree.size).sum) := by
              rw [e2, pow_add, pow_add]; ring
          _ ≤ _ := mul_le_mul g1 (mul_le_mul h0 g2 (Nat.zero_le _) (Nat.zero_le _))
              (Nat.zero_le _) (Nat.zero_le _)
      · push Not at hex
        have hall : ∀ t ∈ cs, t.size = 2 ∨ t.size = 3 := fun t ht => by
          have := szpos t; have := hex t ht; omega
        have hcnt : 2 ≤ (cs.filter fun t => t.size == 2).length := by
          have := cnt_mod cs 2 (by decide) (fun t ht => (hall t ht).imp id (by intro h; omega))
          omega
        obtain ⟨l1, t1, l2, t2, l3, rfl, ht1, ht2⟩ := two_sz cs 2 hcnt
        have hp1 : 27 ≤ nth Nat.Prime (matula t1 - 1) ^ 3 := by
          simpa [ht1] using cube_child27 t1 (by omega) (by omega)
        have hp2 : 27 ≤ nth Nat.Prime (matula t2 - 1) ^ 3 := by
          simpa [ht2] using cube_child27 t2 (by omega) (by omega)
        have g1 := prod_ge l1 _ fun t ht => hf t (by simp [ht])
        have g2 := prod_ge l2 _ fun t ht => hf t (by simp [ht])
        have g3 := prod_ge l3 _ fun t ht => hf t (by simp [ht])
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.prod_append,
          List.prod_cons, ht1, ht2]
        have : (l1.map RTree.size).sum + (2 + (l2.map RTree.size).sum) + (2 + (l3.map RTree.size).sum) - 4 =
            (l1.map RTree.size).sum + (l2.map RTree.size).sum + (l3.map RTree.size).sum := by omega
        rw [this, pow_add, pow_add]
        calc 729 * (5 ^ (l1.map RTree.size).sum * 5 ^ (l2.map RTree.size).sum * 5 ^ (l3.map RTree.size).sum)
            = 5 ^ (l1.map RTree.size).sum * (27 * 5 ^ (l2.map RTree.size).sum) *
                (27 * 5 ^ (l3.map RTree.size).sum) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul g1 (mul_le_mul hp1 g2 (Nat.zero_le _) (Nat.zero_le _))
                (Nat.zero_le _) (Nat.zero_le _))
              (mul_le_mul hp2 g3 (Nat.zero_le _) (Nat.zero_le _))
              (Nat.zero_le _) (Nat.zero_le _)

def u1 : RTree := .node []
def u2 : RTree := .node [u1]
def u3 : RTree := .node [u2]
lemma u1s : u1.size = 1 ∧ matula u1 = 1 := ⟨by simp [u1, RTree.size], by simp [u1, matula]⟩
lemma u2s : u2.size = 2 ∧ matula u2 = 2 :=
  ⟨by simp [u2, RTree.size, u1s.1], by simp [u2, matula, u1s.2]⟩
lemma u3s : u3.size = 3 ∧ matula u3 = 3 :=
  ⟨by simp [u3, RTree.size, u2s.1], by simp [u3, matula, u2s.2]⟩

lemma exists_d (n : ℕ) (hn : 1 ≤ n) : ∃ T : RTree, T.size = n ∧ matula T = deutsch n := by
  by_cases h1 : n = 1
  · subst h1; exact ⟨u1, u1s.1, by simp [u1s.2, deutsch]⟩
  by_cases h2 : n = 2
  · subst h2; exact ⟨u2, u2s.1, by simp [u2s.2, deutsch]⟩
  have hn3 : 3 ≤ n := by omega
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hm0 | hm1 | hm2
  · set k := (n - 3) / 3
    refine ⟨.node (u2 :: List.replicate k u3), ?_, ?_⟩
    · simp [RTree.size, u2s.1, u3s.1]; omega
    · simp [matula, u2s.2, u3s.2, deutsch, nth_prime_one_eq_three, nth_prime_two_eq_five,
        show n ≠ 0 by omega, h1, h2, hm0, k]
  · set k := (n - 1) / 3
    refine ⟨.node (List.replicate k u3), ?_, ?_⟩
    · simp [RTree.size, u3s.1]; omega
    · simp [matula, u3s.2, deutsch, nth_prime_two_eq_five, show n ≠ 0 by omega, h1, h2, hm1, k]
  · set k := (n - 5) / 3
    refine ⟨.node (u2 :: u2 :: List.replicate k u3), ?_, ?_⟩
    · simp [RTree.size, u2s.1, u3s.1]; omega
    · simp [matula, u2s.2, u3s.2, deutsch, nth_prime_one_eq_three, nth_prime_two_eq_five,
        show n ≠ 0 by omega, h1, h2, hm2, k]; ring

lemma min_eq (n : ℕ) (hn : 1 ≤ n) : minMatula n = deutsch n := by
  obtain ⟨T0, hT0s, hT0m⟩ := exists_d n hn
  refine le_antisymm (Nat.sInf_le ⟨T0, hT0s, hT0m⟩) ?_
  refine le_csInf ⟨deutsch n, T0, hT0s, hT0m⟩ ?_
  rintro m ⟨T, rfl, rfl⟩
  exact m_ge T

lemma dshift (n : ℕ) (hn : 3 ≤ n) : deutsch (n + 3) = 5 * deutsch n := by
  have h0 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n + 3 ≠ 0 ∧ n + 3 ≠ 1 ∧ n + 3 ≠ 2 := by omega
  have hm : (n + 3) % 3 = n % 3 := by omega
  unfold deutsch
  simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, ↓reduceIte, hm]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · simp [h]; rw [show n / 3 = (n - 3) / 3 + 1 by omega, pow_succ]; ring
  · simp [h]; rw [show (n + 2) / 3 = (n - 1) / 3 + 1 by omega, pow_succ, mul_comm]
  · simp [h]; rw [show (n - 2) / 3 = (n - 5) / 3 + 1 by omega, pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a005517_c2.main := by
  refine ⟨min_eq, ?_⟩
  ext m
  have h5 : (5 : PowerSeries ℚ) = PowerSeries.C 5 := (map_ofNat PowerSeries.C 5).symm
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
  rw [h5, h2, h3, mul_sub, mul_one, map_sub, mul_left_comm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  obtain _ | _ | _ | _ | _ | k := m
  · simp [min_eq, deutsch]
  · simp [min_eq, deutsch]
  · simp [min_eq, deutsch]
  · simp [min_eq, deutsch]
  · simp [min_eq, deutsch]; norm_num
  · simp only [PowerSeries.coeff_mk, show ¬ (k + 5 < 3) by omega, ↓reduceIte,
      map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    have hneq : k + 5 ≠ 0 ∧ k + 5 ≠ 1 ∧ k + 5 ≠ 2 ∧ k + 5 ≠ 4 := by omega
    simp only [hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have hsub : k + 5 - 3 + 1 = k + 3 := by omega
    rw [hsub, min_eq (k + 5 + 1) (by omega), min_eq (k + 3) (by omega)]
    unfold deutsch
    have hne : k + 5 + 1 ≠ 0 ∧ k + 5 + 1 ≠ 1 ∧ k + 5 + 1 ≠ 2 ∧
        k + 3 ≠ 0 ∧ k + 3 ≠ 1 ∧ k + 3 ≠ 2 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
    have hmod : (k + 5 + 1) % 3 = (k + 3) % 3 := by omega
    rw [hmod]
    rcases (show (k + 3) % 3 = 0 ∨ (k + 3) % 3 = 1 ∨ (k + 3) % 3 = 2 by omega) with h | h | h
    · simp only [h, ↓reduceIte, show (k + 5 + 1 - 3) / 3 = (k + 3 - 3) / 3 + 1 by omega, pow_succ]
      push_cast; ring
    · simp only [h, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte,
        show (k + 5 + 1 - 1) / 3 = (k + 3 - 1) / 3 + 1 by omega, pow_succ]
      push_cast; ring
    · simp only [h, show ¬ ((2 : ℕ) = 0) by decide, show ¬ ((2 : ℕ) = 1) by decide, ↓reduceIte,
        show (k + 5 + 1 - 5) / 3 = (k + 3 - 5) / 3 + 1 by omega, pow_succ]
      push_cast; ring
