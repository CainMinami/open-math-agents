import OMAStatements.S_mo_269498_c2

open OMA.S_mo_269498_c2 Matrix

variable {d : ℕ}

private lemma commPowerIdentity (A B : Matrix (Fin d) (Fin d) ℤ) (h : Commute (B*A-A*B) A) (k : ℕ) :
    (B*A^k-A^k*B)*A = k • ((B*A-A*B)*A^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := (h.pow_right k).eq
    rw [pow_succ, succ_nsmul]
    calc
      _ = (B*A^k-A^k*B)*A*A + A^k*(B*A-A*B)*A := by noncomm_ring
      _ = _ := by rw [ih, ← e, smul_mul_assoc]; simp only [mul_assoc]

private lemma size (A : Matrix (Fin d) (Fin d) ℤ) : ∃ r : ℕ, 0 < r ∧ ∀ (k : ℕ) i j,
    ((A^k) i j).natAbs ≤ r^k := by
  let t := Finset.univ.sup fun p : Fin d × Fin d => (A p.1 p.2).natAbs
  refine ⟨d*t+1, by omega, ?_⟩
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases e : i = j <;> simp [e]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    calc
      _ ≤ ∑ l : Fin d, ((A^k) i l * A l j).natAbs := by
        generalize (Finset.univ : Finset (Fin d)) = s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha hs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left hs _)
      _ ≤ ∑ _l : Fin d, (d*t+1)^k * t := by
        apply Finset.sum_le_sum
        intro l _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ih i l) (Finset.le_sup (f := fun p : Fin d × Fin d =>
          (A p.1 p.2).natAbs) (Finset.mem_univ (l,j)))
      _ ≤ _ := by simp; nlinarith [Nat.zero_le ((d*t+1)^k)]


private lemma witnessEntry (C : Matrix (Fin d) (Fin d) ℤ) (h : C ≠ 0) :
    ∃ i j, C i j ≠ 0 := by
  by_contra! he
  exact h (Matrix.ext he)

private lemma bound {n : ℕ} {z : ℤ} (hz : z ≠ 0) (hd : (n : ℤ) ∣ z) :
    n ≤ z.natAbs := by
  simpa using Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr hd)

theorem OMA.solution : type_of% @OMA.S_mo_269498_c2.main := by
  intro d A
  constructor
  · intro hinf
    obtain ⟨r, hr, hs⟩ := size A
    refine ⟨r+1, by omega, ?_⟩
    intro n k _ hk h
    obtain ⟨i,j,hij⟩ := witnessEntry _ (sub_ne_zero.mpr (hinf k hk))
    apply (bound hij (h i j)).trans
    rw [Matrix.sub_apply]
    apply (Int.natAbs_sub_le ..).trans
    have ho : ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 1 := by
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    exact (Nat.add_le_add (hs k i j) ho).trans
      (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) hk.ne'))
  · rintro ⟨B, hn, hc⟩
    obtain ⟨i,j,hij⟩ := witnessEntry _ hn
    refine ⟨((B*A-A*B) i j).natAbs, Int.natAbs_pos.mpr hij, ?_⟩
    intro n k _ hk h
    let f := (Int.castRingHom (ZMod n)).mapMatrix (m := Fin d)
    have he : f (A^k) = 1 := by
      rw [← map_one f, ← sub_eq_zero, ← map_sub]
      ext a b
      change (((A^k-1) a b : ℤ) : ZMod n) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h a b)
    have eq := congrArg f (commPowerIdentity A B hc k)
    simp only [map_mul, map_sub, map_nsmul, he, mul_one, one_mul, sub_self, zero_mul] at eq
    have hz : f (k • (B*A-A*B)) = 0 := by
      rw [map_nsmul, map_sub, map_mul, map_mul]
      exact eq.symm
    have hd : (n : ℤ) ∣ (k • (B*A-A*B)) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg (fun X => X i j) hz)
    simp only [Matrix.smul_apply, nsmul_eq_mul] at hd
    simpa [Int.natAbs_mul, Nat.mul_comm] using
      bound (mul_ne_zero (Int.natCast_ne_zero.mpr hk.ne') hij) hd
