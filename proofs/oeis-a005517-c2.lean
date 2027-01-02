import OMAStatements.S_oeis_a005517_c2

namespace OMA.P_oeis_a005517_c2

open OMA.S_oeis_a005517_c2

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := by
  rw [Nat.nth_eq_sInf]
  exact le_antisymm (Nat.sInf_le ⟨by decide, by simp⟩) (le_csInf ⟨2, by decide, by simp⟩ fun p hp => hp.1.two_le)

private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  rw [Nat.nth_eq_sInf]
  have hmem : 3 ∈ {p : ℕ | p.Prime ∧ ∀ k < 1, Nat.nth Nat.Prime k < p} :=
    ⟨by decide, fun k hk => by interval_cases k; rw [nth_prime_0]; decide⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3, hmem⟩ fun p hp => ?_)
  have h0 := hp.2 0 (by decide)
  rw [nth_prime_0] at h0
  omega

private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  rw [Nat.nth_eq_sInf]
  have hmem : 5 ∈ {p : ℕ | p.Prime ∧ ∀ k < 2, Nat.nth Nat.Prime k < p} :=
    ⟨by decide, fun k hk => by interval_cases k <;> simp [nth_prime_0, nth_prime_1]⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨5, hmem⟩ fun p hp => ?_)
  have h1 := hp.2 1 (by decide)
  rw [nth_prime_1] at h1
  have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1 (by decide)
  omega

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [Nat.nth_eq_sInf]
  have hmem : 7 ∈ {p : ℕ | p.Prime ∧ ∀ k < 3, Nat.nth Nat.Prime k < p} :=
    ⟨by decide, fun k hk => by interval_cases k <;> simp [nth_prime_0, nth_prime_1, nth_prime_2]⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨7, hmem⟩ fun p hp => ?_)
  have h2 := hp.2 2 (by decide)
  rw [nth_prime_2] at h2
  have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hp.1 (by decide)
  omega

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  rw [Nat.nth_eq_sInf]
  have hmem : 11 ∈ {p : ℕ | p.Prime ∧ ∀ k < 4, Nat.nth Nat.Prime k < p} :=
    ⟨by decide, fun k hk => by interval_cases k <;> simp [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3]⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨11, hmem⟩ fun p hp => ?_)
  have h3 := hp.2 3 (by decide)
  rw [nth_prime_3] at h3
  have hne : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hp.1 (by decide))
  omega

private lemma nth_prime_ge_two_mul (k : ℕ) (hk : 4 ≤ k) :
    2 * (k + 1) ≤ Nat.nth Nat.Prime k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d with
  | zero => rw [zero_add, nth_prime_4]; decide
  | succ d ih =>
    have hlt : Nat.nth Nat.Prime (d + 4) < Nat.nth Nat.Prime (d + 1 + 4) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hp1 : (Nat.nth Nat.Prime (d + 4)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hp2 : (Nat.nth Nat.Prime (d + 1 + 4)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hodd1 : Odd (Nat.nth Nat.Prime (d + 4)) := hp1.odd_of_ne_two (by omega)
    have hodd2 : Odd (Nat.nth Nat.Prime (d + 1 + 4)) := hp2.odd_of_ne_two (by omega)
    rcases hodd1 with ⟨a, ha⟩
    rcases hodd2 with ⟨b, hb⟩
    omega

private lemma size_pos (T : RTree) : 1 ≤ T.size := by
  cases T with
  | node cs => simp [RTree.size]

private lemma matula_pos (T : RTree) : 1 ≤ matula T := by
  cases T with
  | node cs =>
    rw [matula]
    have hpos : ∀ x ∈ cs.map (fun t => Nat.nth Nat.Prime (matula t - 1)), 0 < x := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
    exact List.prod_pos hpos

private lemma prod_map_pow (cs : List RTree) (f : RTree → ℕ) (e : ℕ) :
    (cs.map f).prod ^ e = (cs.map fun t => f t ^ e).prod := by
  induction cs with
  | nil => simp
  | cons t ts ih => simp [mul_pow, ih]

private lemma prod_ge_five_pow (cs : List RTree) (f : RTree → ℕ)
    (hf : ∀ t ∈ cs, 5 ^ t.size ≤ f t) :
    5 ^ (cs.map RTree.size).sum ≤ (cs.map f).prod := by
  induction cs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (hf t (List.mem_cons_self ..))
      (ih fun u hu => hf u (List.mem_cons_of_mem t hu))

private lemma child_cube_ge (T : RTree) (hT : 5 ^ (T.size - 1) ≤ (matula T) ^ 3) :
    5 ^ T.size ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := by
  have hm := matula_pos T
  have hs := size_pos T
  by_cases h1 : T.size = 1
  · rw [h1]
    have hp : 2 ≤ Nat.nth Nat.Prime (matula T - 1) :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le
    calc 5 ^ 1 ≤ 2 ^ 3 := by decide
      _ ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
  · by_cases h2 : T.size = 2
    · rw [h2] at hT ⊢
      have hm2 : 2 ≤ matula T := by
        by_contra hlt; have : matula T = 1 := by omega
        rw [this] at hT; norm_num at hT
      have hp : 3 ≤ Nat.nth Nat.Prime (matula T - 1) := by
        rw [← nth_prime_1]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
      calc 5 ^ 2 ≤ 3 ^ 3 := by decide
        _ ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
    · by_cases h3 : T.size = 3
      · rw [h3] at hT ⊢
        have hm3 : 3 ≤ matula T := by
          by_contra hlt
          have : matula T = 1 ∨ matula T = 2 := by omega
          rcases this with h | h <;> (rw [h] at hT; norm_num at hT)
        have hp : 5 ≤ Nat.nth Nat.Prime (matula T - 1) := by
          rw [← nth_prime_2]
          exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
        exact Nat.pow_le_pow_left hp 3
      · have hs4 : 4 ≤ T.size := by omega
        have h125 : 125 ≤ (matula T) ^ 3 :=
          le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) (show 3 ≤ T.size - 1 by omega)) hT
        have hm5 : 5 ≤ matula T := by
          by_contra hlt
          have : matula T ≤ 4 := by omega
          have : (matula T) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left this 3
          omega
        have hp : 2 * matula T ≤ Nat.nth Nat.Prime (matula T - 1) := by
          have := nth_prime_ge_two_mul (matula T - 1) (by omega)
          rwa [Nat.sub_add_cancel hm] at this
        have hcube : 8 * (matula T) ^ 3 ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := by
          calc 8 * (matula T) ^ 3 = (2 * matula T) ^ 3 := by ring
            _ ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
        have hpow : 5 ^ T.size = 5 * 5 ^ (T.size - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hs]
        rw [hpow]
        calc 5 * 5 ^ (T.size - 1) ≤ 8 * 5 ^ (T.size - 1) := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 8 * (matula T) ^ 3 := Nat.mul_le_mul_left 8 hT
          _ ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := hcube

private lemma matula_cube_ge : ∀ T : RTree, 5 ^ (T.size - 1) ≤ (matula T) ^ 3
  | RTree.node cs => by
    simp only [RTree.size, Nat.add_sub_cancel_left, matula, prod_map_pow]
    exact prod_ge_five_pow cs (fun t => (Nat.nth Nat.Prime (matula t - 1)) ^ 3)
      fun t ht => child_cube_ge t (matula_cube_ge t)
termination_by T => T.size
decreasing_by
  simp only [RTree.size]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := RTree.size) ht)
  omega

private lemma child_cube_ge_27 (T : RTree) (hs2 : 2 ≤ T.size) (hne3 : T.size ≠ 3) :
    27 * 5 ^ (T.size - 2) ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := by
  have hm := matula_pos T
  have hT := matula_cube_ge T
  by_cases h2 : T.size = 2
  · rw [h2] at hT ⊢
    have hm2 : 2 ≤ matula T := by
      by_contra hlt; have : matula T = 1 := by omega
      rw [this] at hT; norm_num at hT
    have hp : 3 ≤ Nat.nth Nat.Prime (matula T - 1) := by
      rw [← nth_prime_1]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    simpa using Nat.pow_le_pow_left hp 3
  · have hs4 : 4 ≤ T.size := by omega
    have h125 : 125 ≤ (matula T) ^ 3 :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) (show 3 ≤ T.size - 1 by omega)) hT
    have hm5 : 5 ≤ matula T := by
      by_contra hlt
      have : (matula T) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hp : 2 * matula T ≤ Nat.nth Nat.Prime (matula T - 1) := by
      have := nth_prime_ge_two_mul (matula T - 1) (by omega)
      rwa [Nat.sub_add_cancel hm] at this
    have hcube : 8 * (matula T) ^ 3 ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := by
      calc 8 * (matula T) ^ 3 = (2 * matula T) ^ 3 := by ring
        _ ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
    have hpow : 5 ^ (T.size - 1) = 5 * 5 ^ (T.size - 2) := by
      rw [← pow_succ']; congr 1; omega
    calc 27 * 5 ^ (T.size - 2) ≤ 40 * 5 ^ (T.size - 2) := Nat.mul_le_mul_right _ (by decide)
      _ = 8 * (5 * 5 ^ (T.size - 2)) := by ring
      _ = 8 * 5 ^ (T.size - 1) := by rw [hpow]
      _ ≤ 8 * (matula T) ^ 3 := Nat.mul_le_mul_left 8 hT
      _ ≤ (Nat.nth Nat.Prime (matula T - 1)) ^ 3 := hcube

private lemma prod_ge_with_one {cs : List RTree} {f : RTree → ℕ}
    (hf : ∀ t ∈ cs, 5 ^ t.size ≤ f t) {t0 : RTree} (ht0 : t0 ∈ cs) {c : ℕ}
    (h0 : c * 5 ^ (t0.size - 2) ≤ f t0) (h2 : 2 ≤ t0.size) :
    c * 5 ^ ((cs.map RTree.size).sum - 2) ≤ (cs.map f).prod := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht0
  have h1 := prod_ge_five_pow l1 f (fun t ht => hf t (by simp [ht]))
  have h2' := prod_ge_five_pow l2 f (fun t ht => hf t (by simp [ht]))
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.prod_append, List.prod_cons]
  have hexp : (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 2 =
      (l1.map RTree.size).sum + ((t0.size - 2) + (l2.map RTree.size).sum) := by omega
  rw [hexp, pow_add, pow_add]
  calc c * (5 ^ (l1.map RTree.size).sum * (5 ^ (t0.size - 2) * 5 ^ (l2.map RTree.size).sum))
      = 5 ^ (l1.map RTree.size).sum * ((c * 5 ^ (t0.size - 2)) * 5 ^ (l2.map RTree.size).sum) := by ring
    _ ≤ (l1.map f).prod * (f t0 * (l2.map f).prod) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h0 h2')

private lemma matula_ge_deutsch (T : RTree) : deutsch T.size ≤ matula T := by
  have hs := size_pos T
  have hm := matula_pos T
  have hcube := matula_cube_ge T
  by_cases h1 : T.size = 1
  · rw [h1]; simp [deutsch]; exact hm
  · by_cases h2 : T.size = 2
    · rw [h2] at hcube ⊢; simp [deutsch]
      by_contra hlt; have : matula T = 1 := by omega
      rw [this] at hcube; norm_num at hcube
    · have hs3 : 3 ≤ T.size := by omega
      cases T with
      | node cs =>
        have hsum : (cs.map RTree.size).sum = (RTree.node cs).size - 1 := by simp [RTree.size]
        have hf : ∀ t ∈ cs, 5 ^ t.size ≤ (Nat.nth Nat.Prime (matula t - 1)) ^ 3 :=
          fun t _ => child_cube_ge t (matula_cube_ge t)
        have hprod : (matula (RTree.node cs)) ^ 3 =
            (cs.map fun t => (Nat.nth Nat.Prime (matula t - 1)) ^ 3).prod := by
          simp [matula, prod_map_pow]
        have hmod : (RTree.node cs).size % 3 = 0 ∨ (RTree.node cs).size % 3 = 1 ∨
            (RTree.node cs).size % 3 = 2 := by omega
        rcases hmod with hm0 | hm1 | hm2
        · -- n = 3k + 3
          set k := ((RTree.node cs).size - 3) / 3
          have hdeutsch : deutsch (RTree.node cs).size = 3 * 5 ^ k := by
            unfold deutsch; simp [show (RTree.node cs).size ≠ 0 by omega,
              show (RTree.node cs).size ≠ 1 by omega, show (RTree.node cs).size ≠ 2 by omega, hm0, k]
          rw [hdeutsch]
          suffices h27 : (3 * 5 ^ k) ^ 3 ≤ (matula (RTree.node cs)) ^ 3 by
            exact le_of_not_gt fun hlt => not_lt_of_ge h27 (Nat.pow_lt_pow_left hlt (by decide))
          have h3k : (3 * 5 ^ k) ^ 3 = 27 * 5 ^ ((cs.map RTree.size).sum - 2) := by
            have : 3 * k = (cs.map RTree.size).sum - 2 := by omega
            rw [mul_pow, ← pow_mul, mul_comm k 3, this]; ring
          rw [h3k, hprod]
          by_cases hex : ∃ t ∈ cs, 2 ≤ t.size ∧ t.size ≠ 3
          · rcases hex with ⟨t0, ht0, ht2, ht3⟩
            exact prod_ge_with_one hf ht0 (child_cube_ge_27 t0 ht2 ht3) ht2
          · push Not at hex
            have hall13 : ∀ t ∈ cs, t.size = 1 ∨ t.size = 3 := by
              intro t ht
              have hts := size_pos t
              by_cases h : t.size = 1
              · left; exact h
              · right; exact hex t ht (by omega)
            -- Count of size-1 trees must be >= 2 since sum = 3k + 2
            have hcnt : 2 ≤ (cs.filter fun t => t.size == 1).length := by
              have hsum_mod : (cs.map RTree.size).sum % 3 = 2 := by omega
              have hmod_cnt : ∀ l : List RTree, (∀ t ∈ l, t.size = 1 ∨ t.size = 3) →
                  (l.map RTree.size).sum % 3 = (l.filter fun t => t.size == 1).length % 3 := by
                intro l hl
                induction l with
                | nil => simp
                | cons t ts ih =>
                  have ih' := ih fun u hu => hl u (List.mem_cons_of_mem t hu)
                  rcases hl t (List.mem_cons_self ..) with h1' | h3'
                  · simp [h1', Nat.add_mod, ih']; omega
                  · simp [h3', Nat.add_mod, ih']
              have := hmod_cnt cs hall13
              omega
            -- Extract two distinct size-1 trees from cs
            have hex2 : ∃ l1 t1 l2 t2 l3, cs = l1 ++ t1 :: l2 ++ t2 :: l3 ∧ t1.size = 1 ∧ t2.size = 1 := by
              have haux : ∀ l : List RTree, 2 ≤ (l.filter fun t => t.size == 1).length →
                  ∃ l1 t1 l2 t2 l3, l = l1 ++ t1 :: l2 ++ t2 :: l3 ∧ t1.size = 1 ∧ t2.size = 1 := by
                intro l
                induction l with
                | nil => simp
                | cons t ts ih =>
                  by_cases ht1 : t.size = 1
                  · simp only [List.filter_cons, beq_iff_eq.mpr ht1, ↓reduceIte, List.length_cons]
                    intro hge
                    have hpos : 0 < (ts.filter fun u => u.size == 1).length := by omega
                    obtain ⟨t2, ht2⟩ := List.exists_mem_of_length_pos hpos
                    rw [List.mem_filter, beq_iff_eq] at ht2
                    obtain ⟨l2, l3, rfl⟩ := List.append_of_mem ht2.1
                    exact ⟨[], t, l2, t2, l3, rfl, ht1, ht2.2⟩
                  · simp only [List.filter_cons, beq_eq_false_iff_ne.mpr ht1, Bool.false_eq_true, ↓reduceIte]
                    intro hge
                    obtain ⟨l1, t1, l2, t2, l3, rfl, h1', h2'⟩ := ih hge
                    exact ⟨t :: l1, t1, l2, t2, l3, rfl, h1', h2'⟩
              exact haux cs hcnt
            rcases hex2 with ⟨l1, t1, l2, t2, l3, rfl, ht1, ht2⟩
            have h1' := prod_ge_five_pow l1 _ (fun t ht => hf t (by simp [ht]))
            have h2' := prod_ge_five_pow l2 _ (fun t ht => hf t (by simp [ht]))
            have h3' := prod_ge_five_pow l3 _ (fun t ht => hf t (by simp [ht]))
            have hp1 : 8 ≤ (Nat.nth Nat.Prime (matula t1 - 1)) ^ 3 :=
              Nat.pow_le_pow_left (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le 3
            have hp2 : 8 ≤ (Nat.nth Nat.Prime (matula t2 - 1)) ^ 3 :=
              Nat.pow_le_pow_left (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le 3
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
              List.prod_append, List.prod_cons, ht1, ht2]
            have hexp : (l1.map RTree.size).sum + (1 + (l2.map RTree.size).sum) + (1 + (l3.map RTree.size).sum) - 2 =
                (l1.map RTree.size).sum + (l2.map RTree.size).sum + (l3.map RTree.size).sum := by omega
            rw [hexp, pow_add, pow_add]
            calc 27 * (5 ^ (l1.map RTree.size).sum * 5 ^ (l2.map RTree.size).sum * 5 ^ (l3.map RTree.size).sum)
                ≤ 64 * (5 ^ (l1.map RTree.size).sum * 5 ^ (l2.map RTree.size).sum * 5 ^ (l3.map RTree.size).sum) :=
                  Nat.mul_le_mul_right _ (by decide)
              _ = 5 ^ (l1.map RTree.size).sum * (8 * 5 ^ (l2.map RTree.size).sum) * (8 * 5 ^ (l3.map RTree.size).sum) := by ring
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1' (Nat.mul_le_mul hp1 h2')) (Nat.mul_le_mul hp2 h3')
        · -- n = 3k + 1
          set k := ((RTree.node cs).size - 1) / 3
          have hdeutsch : deutsch (RTree.node cs).size = 5 ^ k := by
            unfold deutsch; simp [show (RTree.node cs).size ≠ 0 by omega,
              show (RTree.node cs).size ≠ 1 by omega, show (RTree.node cs).size ≠ 2 by omega,
              show (RTree.node cs).size % 3 ≠ 0 by omega, hm1, k]
          rw [hdeutsch]
          suffices hpow : (5 ^ k) ^ 3 ≤ (matula (RTree.node cs)) ^ 3 by
            exact le_of_not_gt fun hlt => not_lt_of_ge hpow (Nat.pow_lt_pow_left hlt (by decide))
          rw [← pow_mul, show k * 3 = (RTree.node cs).size - 1 by omega]
          exact hcube
        · -- n = 3k + 5
          set k := ((RTree.node cs).size - 5) / 3
          have hdeutsch : deutsch (RTree.node cs).size = 9 * 5 ^ k := by
            unfold deutsch; simp [show (RTree.node cs).size ≠ 0 by omega,
              show (RTree.node cs).size ≠ 1 by omega, show (RTree.node cs).size ≠ 2 by omega,
              show (RTree.node cs).size % 3 ≠ 0 by omega, show (RTree.node cs).size % 3 ≠ 1 by omega, k]
          rw [hdeutsch]
          suffices h729 : (9 * 5 ^ k) ^ 3 ≤ (matula (RTree.node cs)) ^ 3 by
            exact le_of_not_gt fun hlt => not_lt_of_ge h729 (Nat.pow_lt_pow_left hlt (by decide))
          have h3k : (9 * 5 ^ k) ^ 3 = 729 * 5 ^ ((cs.map RTree.size).sum - 4) := by
            have : 3 * k = (cs.map RTree.size).sum - 4 := by omega
            rw [mul_pow, ← pow_mul, mul_comm k 3, this]; ring
          rw [h3k, hprod]
          by_cases hex14 : ∃ t ∈ cs, t.size = 1 ∨ 4 ≤ t.size
          · rcases hex14 with ⟨t0, ht0, h14⟩
            obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht0
            have h1' := prod_ge_five_pow l1 _ (fun t ht => hf t (by simp [ht]))
            have h2' := prod_ge_five_pow l2 _ (fun t ht => hf t (by simp [ht]))
            have h0 : 8 * 5 ^ (t0.size - 1) ≤ (Nat.nth Nat.Prime (matula t0 - 1)) ^ 3 := by
              rcases h14 with h1' | h4'
              · rw [h1']; simpa using Nat.pow_le_pow_left (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le 3
              · have hT0 := matula_cube_ge t0
                have h125 : 125 ≤ (matula t0) ^ 3 :=
                  le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) (show 3 ≤ t0.size - 1 by omega)) hT0
                have hm5 : 5 ≤ matula t0 := by
                  by_contra hlt
                  have : (matula t0) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
                  omega
                have hp : 2 * matula t0 ≤ Nat.nth Nat.Prime (matula t0 - 1) := by
                  have := nth_prime_ge_two_mul (matula t0 - 1) (by omega)
                  rwa [Nat.sub_add_cancel (matula_pos t0)] at this
                calc 8 * 5 ^ (t0.size - 1) ≤ 8 * (matula t0) ^ 3 := Nat.mul_le_mul_left 8 hT0
                  _ = (2 * matula t0) ^ 3 := by ring
                  _ ≤ (Nat.nth Nat.Prime (matula t0 - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
              List.prod_append, List.prod_cons]
            have hexp : (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 1 =
                ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4) + 3 := by
              have : 4 ≤ (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) := by
                simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum
                omega
              omega
            have hexp2 : (l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 1 =
                (l1.map RTree.size).sum + ((t0.size - 1) + (l2.map RTree.size).sum) := by
              have := size_pos t0; omega
            calc 729 * 5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4)
                ≤ 1000 * 5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4) :=
                  Nat.mul_le_mul_right _ (by decide)
              _ = 8 * (5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 4) * 5 ^ 3) := by ring
              _ = 8 * 5 ^ ((l1.map RTree.size).sum + (t0.size + (l2.map RTree.size).sum) - 1) := by
                  rw [← pow_add, ← hexp]
              _ = 5 ^ (l1.map RTree.size).sum * ((8 * 5 ^ (t0.size - 1)) * 5 ^ (l2.map RTree.size).sum) := by
                  rw [hexp2, pow_add, pow_add]; ring
              _ ≤ _ := Nat.mul_le_mul h1' (Nat.mul_le_mul h0 h2')
          · push Not at hex14
            have hall23 : ∀ t ∈ cs, t.size = 2 ∨ t.size = 3 := by
              intro t ht
              have hts := size_pos t
              have ⟨h1', h4'⟩ := hex14 t ht
              omega
            have hcnt : 2 ≤ (cs.filter fun t => t.size == 2).length := by
              have hsum_mod : (cs.map RTree.size).sum % 3 = 1 := by omega
              have hmod_cnt : ∀ l : List RTree, (∀ t ∈ l, t.size = 2 ∨ t.size = 3) →
                  (l.map RTree.size).sum % 3 = (2 * (l.filter fun t => t.size == 2).length) % 3 := by
                intro l hl
                induction l with
                | nil => simp
                | cons t ts ih =>
                  have ih' := ih fun u hu => hl u (List.mem_cons_of_mem t hu)
                  rcases hl t (List.mem_cons_self ..) with h2' | h3'
                  · simp [h2', Nat.add_mod, mul_add, ih']; omega
                  · simp [h3', Nat.add_mod, ih']
              have := hmod_cnt cs hall23
              omega
            have hex2 : ∃ l1 t1 l2 t2 l3, cs = l1 ++ t1 :: l2 ++ t2 :: l3 ∧ t1.size = 2 ∧ t2.size = 2 := by
              have haux : ∀ l : List RTree, 2 ≤ (l.filter fun t => t.size == 2).length →
                  ∃ l1 t1 l2 t2 l3, l = l1 ++ t1 :: l2 ++ t2 :: l3 ∧ t1.size = 2 ∧ t2.size = 2 := by
                intro l
                induction l with
                | nil => simp
                | cons t ts ih =>
                  by_cases ht2 : t.size = 2
                  · simp only [List.filter_cons, beq_iff_eq.mpr ht2, ↓reduceIte, List.length_cons]
                    intro hge
                    have hpos : 0 < (ts.filter fun u => u.size == 2).length := by omega
                    obtain ⟨t2, ht2'⟩ := List.exists_mem_of_length_pos hpos
                    rw [List.mem_filter, beq_iff_eq] at ht2'
                    obtain ⟨l2, l3, rfl⟩ := List.append_of_mem ht2'.1
                    exact ⟨[], t, l2, t2, l3, rfl, ht2, ht2'.2⟩
                  · simp only [List.filter_cons, beq_eq_false_iff_ne.mpr ht2, Bool.false_eq_true, ↓reduceIte]
                    intro hge
                    obtain ⟨l1, t1, l2, t2, l3, rfl, h1', h2'⟩ := ih hge
                    exact ⟨t :: l1, t1, l2, t2, l3, rfl, h1', h2'⟩
              exact haux cs hcnt
            rcases hex2 with ⟨l1, t1, l2, t2, l3, rfl, ht1, ht2⟩
            have h1' := prod_ge_five_pow l1 _ (fun t ht => hf t (by simp [ht]))
            have h2' := prod_ge_five_pow l2 _ (fun t ht => hf t (by simp [ht]))
            have h3' := prod_ge_five_pow l3 _ (fun t ht => hf t (by simp [ht]))
            have hp1 : 27 ≤ (Nat.nth Nat.Prime (matula t1 - 1)) ^ 3 := by
              simpa [ht1] using child_cube_ge_27 t1 (by omega) (by omega)
            have hp2 : 27 ≤ (Nat.nth Nat.Prime (matula t2 - 1)) ^ 3 := by
              simpa [ht2] using child_cube_ge_27 t2 (by omega) (by omega)
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
              List.prod_append, List.prod_cons, ht1, ht2]
            have hexp : (l1.map RTree.size).sum + (2 + (l2.map RTree.size).sum) + (2 + (l3.map RTree.size).sum) - 4 =
                (l1.map RTree.size).sum + (l2.map RTree.size).sum + (l3.map RTree.size).sum := by omega
            rw [hexp, pow_add, pow_add]
            calc 729 * (5 ^ (l1.map RTree.size).sum * 5 ^ (l2.map RTree.size).sum * 5 ^ (l3.map RTree.size).sum)
                = 5 ^ (l1.map RTree.size).sum * (27 * 5 ^ (l2.map RTree.size).sum) * (27 * 5 ^ (l3.map RTree.size).sum) := by ring
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1' (Nat.mul_le_mul hp1 h2')) (Nat.mul_le_mul hp2 h3')

private def t1 : RTree := RTree.node []
private def t2 : RTree := RTree.node [t1]
private def t3 : RTree := RTree.node [t2]

private lemma t1_spec : t1.size = 1 ∧ matula t1 = 1 := ⟨by simp [t1, RTree.size], by simp [t1, matula]⟩
private lemma t2_spec : t2.size = 2 ∧ matula t2 = 2 :=
  ⟨by simp [t2, RTree.size, t1_spec.1], by simp [t2, matula, t1_spec.2, nth_prime_0]⟩
private lemma t3_spec : t3.size = 3 ∧ matula t3 = 3 :=
  ⟨by simp [t3, RTree.size, t2_spec.1], by simp [t3, matula, t2_spec.2, nth_prime_1]⟩

private lemma exists_tree_deutsch (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : RTree, T.size = n ∧ matula T = deutsch n := by
  by_cases h1 : n = 1
  · subst h1; exact ⟨t1, t1_spec.1, by simp [t1_spec.2, deutsch]⟩
  · by_cases h2 : n = 2
    · subst h2; exact ⟨t2, t2_spec.1, by simp [t2_spec.2, deutsch]⟩
    · have hn3 : 3 ≤ n := by omega
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · set k := (n - 3) / 3
        refine ⟨RTree.node (t2 :: List.replicate k t3), ?_, ?_⟩
        · simp [RTree.size, t2_spec.1, t3_spec.1]; omega
        · simp [matula, t2_spec.2, t3_spec.2, nth_prime_1, nth_prime_2, deutsch,
            show n ≠ 0 by omega, h1, h2, hm0, k]
      · set k := (n - 1) / 3
        refine ⟨RTree.node (List.replicate k t3), ?_, ?_⟩
        · simp [RTree.size, t3_spec.1]; omega
        · simp [matula, t3_spec.2, nth_prime_2, deutsch,
            show n ≠ 0 by omega, h1, h2, show n % 3 ≠ 0 by omega, hm1, k]
      · set k := (n - 5) / 3
        refine ⟨RTree.node (t2 :: t2 :: List.replicate k t3), ?_, ?_⟩
        · simp [RTree.size, t2_spec.1, t3_spec.1]; omega
        · simp [matula, t2_spec.2, t3_spec.2, nth_prime_1, nth_prime_2, deutsch,
            show n ≠ 0 by omega, h1, h2, show n % 3 ≠ 0 by omega, show n % 3 ≠ 1 by omega, k]
          ring

private lemma minMatula_eq_deutsch (n : ℕ) (hn : 1 ≤ n) : minMatula n = deutsch n := by
  obtain ⟨T0, hT0s, hT0m⟩ := exists_tree_deutsch n hn
  refine le_antisymm (Nat.sInf_le ⟨T0, hT0s, hT0m⟩) ?_
  refine le_csInf ⟨deutsch n, T0, hT0s, hT0m⟩ ?_
  rintro m ⟨T, rfl, rfl⟩
  exact matula_ge_deutsch T

theorem main : type_of% @OMA.S_oeis_a005517_c2.main := by
  refine ⟨minMatula_eq_deutsch, ?_⟩
  ext m
  have h5 : (5 : PowerSeries ℚ) = PowerSeries.C 5 := (map_ofNat PowerSeries.C 5).symm
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
  rw [h5, h2, h3, mul_sub, mul_one, map_sub, mul_left_comm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  obtain _ | _ | _ | _ | _ | k := m
  · simp [minMatula_eq_deutsch, deutsch]
  · simp [minMatula_eq_deutsch, deutsch]
  · simp [minMatula_eq_deutsch, deutsch]
  · simp [minMatula_eq_deutsch, deutsch]
  · simp [minMatula_eq_deutsch, deutsch]; norm_num
  · simp only [PowerSeries.coeff_mk, show ¬ (k + 5 < 3) by omega, ↓reduceIte,
      map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    have hneq : k + 5 ≠ 0 ∧ k + 5 ≠ 1 ∧ k + 5 ≠ 2 ∧ k + 5 ≠ 4 := by omega
    simp only [hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have hsub : k + 5 - 3 + 1 = k + 3 := by omega
    rw [hsub, minMatula_eq_deutsch (k + 5 + 1) (by omega), minMatula_eq_deutsch (k + 3) (by omega)]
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

end OMA.P_oeis_a005517_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005517_c2.main :=
  OMA.P_oeis_a005517_c2.main
