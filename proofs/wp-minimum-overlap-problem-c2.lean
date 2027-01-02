import OMAStatements.S_wp_minimum_overlap_problem_c2
import Mathlib

namespace MinOv

open OMA.S_wp_minimum_overlap_problem_c2 Finset Filter

lemma card_compl (n : ℕ) (A : Finset ℤ) (hA : A ⊆ Icc (1 : ℤ) (2 * n)) (hc : #A = n) :
    #(Icc (1 : ℤ) (2 * n) \ A) = n := by
  rw [card_sdiff_of_subset hA, hc, Int.card_Icc]
  omega

lemma good_exists (n : ℕ) : ∃ m, Good n m := by
  refine ⟨#(Icc (1 : ℤ) n ×ˢ (Icc (1 : ℤ) (2 * n) \ Icc (1 : ℤ) n)), Icc (1 : ℤ) n, ?_, ?_, fun k => ?_⟩
  · exact Icc_subset_Icc le_rfl (by omega)
  · rw [Int.card_Icc]; omega
  · exact card_le_card (filter_subset _ _)

lemma good_M (n : ℕ) : Good n (M n) := Nat.sInf_mem (s := {m | Good n m}) (good_exists n)

lemma M_le {n m : ℕ} (h : Good n m) : M n ≤ m := Nat.sInf_le h

/-- blow-up by the factor `q` -/
lemma blow {n m : ℕ} (q : ℕ) (hq : 0 < q) (h : Good n m) : Good (q * n) (q * m) := by
  obtain ⟨A, hA, hc, hk⟩ := h
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hdm : ∀ x : ℤ, x - 1 = q * ((x - 1) / q) + (x - 1) % q := fun x => (Int.mul_ediv_add_emod _ _).symm
  have hm0 : ∀ x : ℤ, 0 ≤ (x - 1) % q := fun x => Int.emod_nonneg _ hq'.ne'
  have hm1 : ∀ x : ℤ, (x - 1) % q < q := fun x => Int.emod_lt_of_pos _ hq'
  have hdiv : ∀ y r : ℤ, 0 ≤ r → r < q → (q * (y - 1) + 1 + r - 1) / q + 1 = y := by
    intro y r h0 h1
    have : (q * (y - 1) + 1 + r - 1 : ℤ) = r + q * (y - 1) := by ring
    rw [this, Int.add_mul_ediv_left _ _ hq'.ne', Int.ediv_eq_zero_of_lt h0 h1]
    ring
  have hrange : ∀ x : ℤ, x ∈ Icc (1 : ℤ) (2 * (q * n : ℕ)) → (x - 1) / q + 1 ∈ Icc (1 : ℤ) (2 * n) := by
    intro x hx
    rw [mem_Icc] at hx ⊢
    constructor
    · have := Int.ediv_nonneg (by linarith : 0 ≤ x - 1) hq'.le
      linarith
    · have : (x - 1) / q < 2 * n := by
        apply Int.ediv_lt_of_lt_mul hq'
        have := hx.2
        push_cast at this
        linarith
      linarith
  refine ⟨{x ∈ Icc (1 : ℤ) (2 * (q * n : ℕ)) | (x - 1) / q + 1 ∈ A}, filter_subset _ _, ?_, fun k => ?_⟩
  · have : #(A ×ˢ Ico (0 : ℤ) q) = q * n := by
      rw [card_product, hc, Int.card_Ico]; simp [mul_comm]
    refine Eq.trans (Eq.symm ?_) this
    apply card_bij (fun (p : ℤ × ℤ) _ => q * (p.1 - 1) + 1 + p.2)
    · rintro ⟨y, r⟩ hp
      simp only [mem_product, mem_Ico] at hp
      have hy := mem_Icc.1 (hA hp.1)
      simp only [mem_filter, mem_Icc]
      rw [hdiv y r hp.2.1 hp.2.2]
      refine ⟨⟨?_, ?_⟩, hp.1⟩
      · have : 0 ≤ (q : ℤ) * (y - 1) := mul_nonneg hq'.le (by linarith)
        linarith
      · push_cast
        have : (q : ℤ) * y ≤ q * (2 * n) := mul_le_mul_of_nonneg_left hy.2 hq'.le
        nlinarith
    · rintro ⟨y, r⟩ hp ⟨y', r'⟩ hp' he
      simp only [mem_product, mem_Ico] at hp hp' he
      have h1 := hdiv y r hp.2.1 hp.2.2
      rw [he, hdiv y' r' hp'.2.1 hp'.2.2] at h1
      subst h1
      have : r = r' := by linarith
      rw [this]
    · intro x hx
      simp only [mem_filter] at hx
      refine ⟨((x - 1) / q + 1, (x - 1) % q), ?_, ?_⟩
      · simp only [mem_product, mem_Ico]
        exact ⟨hx.2, hm0 x, hm1 x⟩
      · have := hdm x
        simp only
        linarith
  · have hcard : #(Ico (0 : ℤ) q) = q := by rw [Int.card_Ico]; simp
    rw [overlap]
    refine (card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => (p.2 - 1) % q)
      (t := Ico (0 : ℤ) q) ?_ m ?_).trans (by rw [hcard, mul_comm])
    · intro p _
      exact mem_Ico.2 ⟨hm0 _, hm1 _⟩
    · intro r hr
      refine le_trans ?_ (hk ((k + r) / q))
      rw [overlap]
      have key : ∀ p : ℤ × ℤ, p.1 - p.2 = k → (p.2 - 1) % q = r →
          ((p.1 - 1) / q + 1) - ((p.2 - 1) / q + 1) = (k + r) / q := by
        intro p h1 h2
        have e1 := hdm p.1
        have e2 := hdm p.2
        have : k + r = (p.1 - 1) % q + q * ((p.1 - 1) / q - (p.2 - 1) / q) := by
          rw [mul_sub]; linarith
        rw [this, Int.add_mul_ediv_left _ _ hq'.ne', Int.ediv_eq_zero_of_lt (hm0 _) (hm1 _)]
        ring
      apply card_le_card_of_injOn (fun p : ℤ × ℤ => ((p.1 - 1) / (q : ℤ) + 1, (p.2 - 1) / (q : ℤ) + 1))
      · intro p hp
        simp only [coe_filter, mem_filter, mem_product, Finset.mem_sdiff, Set.mem_ofPred_eq] at hp ⊢
        obtain ⟨⟨⟨⟨_, h1⟩, h2, h3⟩, h4⟩, h5⟩ := hp
        exact ⟨⟨h1, hrange _ h2, fun h => h3 ⟨h2, h⟩⟩, key p h4 h5⟩
      · rintro p hp p' hp' he
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp hp'
        simp only [Prod.mk.injEq] at he
        have e2 := hdm p.2
        have e2' := hdm p'.2
        rw [hp.2] at e2
        rw [hp'.2] at e2'
        have h3 : (p.2 - 1) / (q : ℤ) = (p'.2 - 1) / q := by linarith [he.2]
        rw [h3] at e2
        have h4 : p.2 = p'.2 := by linarith
        have h5 : p.1 = p'.1 := by linarith [hp.1.2, hp'.1.2]
        exact Prod.ext h5 h4

/-- adding two integers -/
lemma step {n m : ℕ} (h : Good n m) : Good (n + 1) (m + 2) := by
  obtain ⟨A, hA, hc, hk⟩ := h
  have hA' : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 2 * n := fun a ha => mem_Icc.1 (hA ha)
  refine ⟨insert (2 * n + 1 : ℤ) A, ?_, ?_, fun k => ?_⟩
  · intro a ha
    rw [mem_insert] at ha
    rw [mem_Icc]
    push_cast
    rcases ha with rfl | ha
    · omega
    · have := hA' a ha; omega
  · rw [card_insert_of_notMem, hc]
    intro h; have := hA' _ h; omega
  · rw [overlap]
    refine le_trans (card_le_card (t := {p ∈ A ×ˢ (Icc (1 : ℤ) (2 * n) \ A) | p.1 - p.2 = k} ∪
      {((2 * n + 1 : ℤ), (2 * n + 1 - k : ℤ)), ((2 * n + 2 + k : ℤ), (2 * n + 2 : ℤ))}) ?_) ?_
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product, mem_insert, Finset.mem_sdiff, mem_Icc, not_or, mem_union,
        mem_singleton, Prod.mk.injEq] at hp ⊢
      push_cast at hp
      obtain ⟨⟨ha, ⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      rcases ha with rfl | ha
      · right; left; omega
      · by_cases hb : b = 2 * n + 2
        · right; right; omega
        · left; exact ⟨⟨ha, ⟨h1, by omega⟩, h4⟩, h5⟩
    · refine (card_union_le _ _).trans ?_
      have := hk k
      rw [overlap] at this
      have h2 := card_le_two (a := ((2 * n + 1 : ℤ), (2 * n + 1 - k : ℤ)))
        (b := ((2 * n + 2 + k : ℤ), (2 * n + 2 : ℤ)))
      omega

lemma steps {n m : ℕ} (h : Good n m) (r : ℕ) : Good (n + r) (m + 2 * r) := by
  induction r with
  | zero => simpa using h
  | succ r ih => exact step ih

lemma lower {n m : ℕ} (h : Good n m) : n * n ≤ m * (4 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨A, hA, hc, hk⟩ := h
  have h1 : #(A ×ˢ (Icc (1 : ℤ) (2 * n) \ A)) = n * n := by
    rw [card_product, card_compl n A hA hc, hc]
  rw [← h1]
  have h2 : #(Ico (-(2 * n) : ℤ) (2 * n)) = 4 * n := by rw [Int.card_Ico]; omega
  rw [← h2]
  refine card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => p.1 - p.2) ?_ m (fun k _ => hk k)
  rintro ⟨a, b⟩ hp
  simp only [mem_product, Finset.mem_sdiff] at hp
  have h3 := mem_Icc.1 (hA hp.1)
  have h4 := mem_Icc.1 hp.2.1
  simp only [mem_Ico]
  omega

def ex : Finset ℤ := {5, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 26}

lemma good15 : Good 15 6 := by
  refine ⟨ex, by decide +kernel, by decide +kernel, fun k => ?_⟩
  by_cases h : k ∈ Icc (-30 : ℤ) 30
  · have : ∀ k ∈ Icc (-30 : ℤ) 30, overlap ex (Icc (1 : ℤ) (2 * (15 : ℕ)) \ ex) k ≤ 6 := by
      unfold overlap
      decide +kernel
    exact this k h
  · rw [overlap, filter_eq_empty_iff.2]
    · simp
    rintro ⟨a, b⟩ hp he
    simp only [mem_product, Finset.mem_sdiff] at hp
    have hs : ex ⊆ Icc (1 : ℤ) 30 := by decide +kernel
    have h3 := mem_Icc.1 (hs hp.1)
    have h4 := mem_Icc.1 hp.2.1
    apply h
    rw [mem_Icc]
    simp only at he
    push_cast at h4
    omega

lemma M_bound (n N : ℕ) (hn : 0 < n) (hN : n ≤ N) :
    (M N : ℝ) / N ≤ (M n : ℝ) / n + 2 * n / N := by
  have hq : 0 < N / n := Nat.div_pos hN hn
  have h1 := M_le (steps (blow (N / n) hq (good_M n)) (N % n))
  have h2 : N / n * n + N % n = N := Nat.div_add_mod' N n
  rw [h2] at h1
  have h3 : N % n < n := Nat.mod_lt _ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hn.trans_le hN
  have h4 : (M N : ℝ) ≤ (N / n : ℕ) * M n + 2 * n := by
    have : M N ≤ N / n * M n + 2 * n := by omega
    exact_mod_cast this
  have h5 : ((N / n : ℕ) : ℝ) ≤ N / n := Nat.cast_div_le
  have h6 : (M N : ℝ) ≤ (N : ℝ) / n * M n + 2 * n := by
    have : ((N / n : ℕ) : ℝ) * M n ≤ (N : ℝ) / n * M n := by gcongr
    linarith
  rw [div_le_iff₀ hN']
  calc (M N : ℝ) ≤ (N : ℝ) / n * M n + 2 * n := h6
    _ = _ := by field_simp

end MinOv

open MinOv OMA.S_wp_minimum_overlap_problem_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem_c2.main := by
  set S := {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = (M n : ℝ) / n} with hS
  have hlow : ∀ n : ℕ, 0 < n → (1 / 4 : ℝ) ≤ (M n : ℝ) / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) * n ≤ M n * (4 * n) := by exact_mod_cast lower (good_M n)
    rw [le_div_iff₀ hn']
    have : (n : ℝ) ≤ 4 * M n := le_of_mul_le_mul_right (by linarith) hn'
    linarith
  have hlb : (1 / 4 : ℝ) ∈ lowerBounds S := by
    rintro x ⟨n, hn, rfl⟩; exact hlow n hn
  have hne : S.Nonempty := ⟨_, 1, one_pos, rfl⟩
  have hglb : IsGLB S (sInf S) := isGLB_csInf hne ⟨_, hlb⟩
  refine ⟨sInf S, ?_, hglb, hglb.2 hlb, ?_⟩
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ha.trans_le (hglb.1 ⟨n, hn, rfl⟩)
    · intro a ha
      obtain ⟨x, ⟨n, hn, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne ha
      have ht : Tendsto (fun N : ℕ => (M n : ℝ) / n + 2 * n / N) atTop (nhds ((M n : ℝ) / n + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [add_zero] at ht
      filter_upwards [ht.eventually_lt_const hx, eventually_ge_atTop n] with N h1 h2
      exact (M_bound n N hn h2).trans_lt h1
  · refine (hglb.1 ⟨15, by norm_num, rfl⟩).trans ?_
    have : (M 15 : ℝ) ≤ 6 := by exact_mod_cast M_le good15
    push_cast
    linarith
