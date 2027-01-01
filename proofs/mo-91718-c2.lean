import OMAStatements.S_mo_91718_c2

open OMA.S_mo_91718_c2

theorem OMA.solution : type_of% @OMA.S_mo_91718_c2.main := by
  classical
  intro k
  constructor
  · intro f s
    constructor
    · rintro ⟨c, g, hg, he⟩
      refine ⟨c, fun i p a => g i (p ^ a), ?_⟩
      intro n hn h
      rw [he n hn h]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
        (ArithmeticFunction.IsMultiplicative.multiplicative_factorization (g i) (hg i) h)
    · rintro ⟨c, x, he⟩
      let g : Fin k → ArithmeticFunction ℂ := fun i =>
        ⟨fun n => if n = 0 then 0 else n.factorization.prod (x i), by simp⟩
      have val (i) (n : ℕ) (h : n ≠ 0) : g i n = n.factorization.prod (x i) := by
        change (if n = 0 then 0 else _) = _
        rw [if_neg h]
      refine ⟨c, g, ?_, ?_⟩
      · intro i
        constructor
        · rw [val i 1 one_ne_zero]
          simp
        · intro a b hab
          by_cases ha : a = 0
          · simp [ha]
          by_cases hb : b = 0
          · simp [hb]
          rw [val i _ (mul_ne_zero ha hb), val i a ha, val i b hb,
            Nat.factorization_mul_of_coprime hab]
          apply Finsupp.prod_add_index_of_disjoint
          simpa only [Nat.support_factorization] using hab.disjoint_primeFactors
      · intro n hn h
        simp only [val _ n h, he n hn h]
  · intro N f
    let r : Fin (k+1) → ℕ := fun i => 2 ^ (N + i.val)
    let d : Fin (k+1) → ℕ := fun j => 3 ^ j.val
    have rp (i) : 0 < r i := by unfold r; positivity
    have dp (i) : 0 < d i := by unfold d; positivity
    have cop (i j) : (r i).Coprime (d j) :=
      Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
    have bound (i j) : N < r i * d j := by
      apply lt_of_lt_of_le _ (Nat.le_of_dvd (Nat.mul_pos (rp i) (dp j)) (dvd_mul_right _ _))
      exact lt_of_le_of_lt (Nat.le_add_right N i.val) Nat.lt_two_pow_self
    have row (i j t u) (e : r i * d j = r t * d u) : i.val ≤ t.val := by
      have h : r i ∣ r t := (cop i u).dvd_of_dvd_mul_right (e ▸ dvd_mul_right (r i) (d j) : r i ∣ r t * d u)
      have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (show 2 ^ (N + i.val) ≤ 2 ^ (N + t.val) from Nat.le_of_dvd (rp t) h)
      omega
    let h : ArithmeticFunction ℂ :=
      ⟨fun n => if n ≤ N then f n else if ∃ t, n = r t * d t then 1 else 0, by simp⟩
    have hprefix (n : ℕ) (hn : n ≤ N) : h n = f n := by
      change (if n ≤ N then f n else _) = _
      rw [if_pos hn]
    refine ⟨h, hprefix, ?_⟩
    rintro ⟨c, g, hg, he⟩
    let A : Matrix (Fin (k+1)) (Fin k) ℂ := Matrix.of fun i l => c l * g l (r i)
    let B : Matrix (Fin k) (Fin (k+1)) ℂ := Matrix.of fun l j => g l (d j)
    have prod : A * B = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have eq : (∃ t, r i * d j = r t * d t) ↔ i = j := by
        constructor
        · rintro ⟨t, e⟩
          have it : i = t := Fin.ext (le_antisymm (row i j t t e) (row t t i j e.symm))
          subst t
          have dj := Nat.eq_of_mul_eq_mul_left (rp i) e
          exact Fin.ext (le_antisymm
            ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp dj.ge)
            ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp dj.le))
        · rintro rfl
          exact ⟨i, rfl⟩
      have hv := he (r i * d j) (Set.mem_univ _) (Nat.mul_pos (rp i) (dp j)).ne'
      change (if r i * d j ≤ N then f _ else if ∃ t, r i * d j = r t * d t then 1 else 0) = _ at hv
      rw [if_neg (not_le.mpr (bound i j)), if_congr eq rfl rfl] at hv
      rw [hv]
      apply Finset.sum_congr rfl
      intro l _
      change c l * g l (r i) * g l (d j) = _
      rw [mul_assoc, (hg l).map_mul_of_coprime (cop i j)]
    have hr := (Matrix.rank_mul_le A B).trans (min_le_left _ _)
    have bad := hr.trans (Matrix.rank_le_card_width A)
    rw [prod, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at bad
    omega
