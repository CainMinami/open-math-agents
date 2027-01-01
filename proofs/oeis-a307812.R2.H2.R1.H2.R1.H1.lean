import OMAReductions.R_oeis_a307812_R2_H2_R1_H2_R1

/-!
The j-th decimal digit determines the parity of the quotient by 10^j.
Together with the power of five this suffices to lift the suffix.
-/

namespace OddSuffix307812

private lemma liftDigits {t k : ℕ} (ht : 5^k ∣ t)
    (odd : ∀ i < k, t / 10^i % 2 = 1)
    (f : ℕ → ℕ) (step : ∀ j : ℕ,
      f (j+1) ≡ f j % 10^j + 10^j [MOD 2^(j+1)] ∧ f (j+1) ≡ 0 [MOD 5^(j+1)]) :
    t ≡ f k [MOD 10^k] := by
  induction k with
  | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ j ih =>
    have prev : t % 10^j = f j % 10^j :=
      ih (dvd_trans (pow_dvd_pow 5 (Nat.le_succ j)) ht)
        (fun i hi => odd i (Nat.lt_succ_of_lt hi))
    have coarse : t ≡ f j % 10^j + 10^j [MOD 10^j * 2] := by
      have e := Nat.mod_add_div (t % (10^j*2)) (10^j)
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, odd j (Nat.lt_succ_self j),
        mul_one, prev] at e
      unfold Nat.ModEq
      rw [e, Nat.mod_mod]
    have dvd : 2^(j+1) ∣ 10^j * 2 := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) j) dvd_rfl
    rw [show (10:ℕ)^(j+1) = 2^(j+1) * 5^(j+1) by rw [← mul_pow]; rfl]
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 5).pow_left (j+1)).pow_right (j+1))).mp
    exact ⟨(coarse.of_dvd dvd).trans (step j).1.symm,
      (Nat.modEq_zero_iff_dvd.mpr ht).trans (step j).2.symm⟩

private lemma powerBound (k : ℕ) : 2 * 2^k ≤ 5^k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have : 0 < 5^k := by positivity
    omega

private lemma size {n k : ℕ} (hn : 0 < n) (ho : ¬ 2 ∣ n) (hd : 5^k ∣ n) :
    10^k ≤ n*(n+1)/2 ∧ 5^k ∣ n*(n+1)/2 := by
  have m := Nat.le_of_dvd hn hd
  have hh : 2^k ≤ (n+1)/2 := by have := powerBound k; omega
  have e : n*(n+1)/2 = n*((n+1)/2) := by
    rw [← Nat.mul_div_assoc n (show 2 ∣ n+1 by omega)]
  rw [e, show (10:ℕ)^k = 5^k * 2^k by rw [← mul_pow]; rfl]
  exact ⟨Nat.mul_le_mul m hh, dvd_mul_of_dvd_left hd _⟩

private lemma parity {t k : ℕ} (ht : 10^k ≤ t)
    (ho : ¬ 2 ∣ (Nat.digits 10 t).prod) (i : ℕ) (hi : i < k) :
    t / 10^i % 2 = 1 := by
  have h : i < (Nat.digits 10 t).length := by
    by_contra! h
    exact ht.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) t).mp (h.trans hi.le))
  have e := Nat.getD_digits t i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at e
  change (Nat.digits 10 t)[i] = t / 10^i % 10 at e
  have mem := List.getElem_mem h
  rw [e] at mem
  have hodd : ¬ 2 ∣ t / 10^i % 10 := fun hd => ho (dvd_trans hd (List.dvd_prod mem))
  omega

private lemma blocks (t k : ℕ) (ht : 10^k ≤ t) (nz : 0 ∉ Nat.digits 10 t) :
    (Nat.digits 10 (t % 10^k)).length = k ∧
    (Nat.digits 10 (t % 10^k)).prod * (Nat.digits 10 (t / 10^k)).prod =
      (Nat.digits 10 t).prod := by
  let xs := Nat.digits 10 t
  have lt (d : ℕ) (h : d ∈ xs) : d < 10 := Nat.digits_lt_base (by decide) h
  have long : k ≤ xs.length := by
    by_contra! short
    exact ht.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) t).mp short.le)
  have repr := Nat.ofDigits_mod_pow_eq_ofDigits_take k (by decide : 0 < 10) xs lt
  rw [show Nat.ofDigits 10 xs = t from Nat.ofDigits_digits _ _] at repr
  have low : Nat.digits 10 (t % 10^k) = xs.take k := by
    rw [repr]
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hd => lt d (List.mem_of_mem_take hd)
    · intro h e
      have mem := List.getLast_mem (l := xs.take k) h
      rw [e] at mem
      exact nz (List.mem_of_mem_take mem)
  have len : (Nat.digits 10 (t % 10^k)).length = k := by
    rw [low, List.length_take, min_eq_left long]
  refine ⟨len, ?_⟩
  rw [← List.prod_append, Nat.digits_append_digits (by decide : 0 < 10), len,
    Nat.mod_add_div]

end OddSuffix307812

open OddSuffix307812

theorem OMA.solution : OMA.R_oeis_a307812_R2_H2_R1_H2_R1.H1 := by
  intro n k hn ho hd eq
  let t := n*(n+1)/2
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j v =>
      (Nat.chineseRemainder
        (((Nat.Coprime.pow_left (j+1) (by decide : Nat.Coprime 2 5))).pow_right (j+1))
        (v % 10^j + 10^j) 0).val)
  have step (j : ℕ) :
      f (j+1) ≡ f j % 10^j + 10^j [MOD 2^(j+1)] ∧ f (j+1) ≡ 0 [MOD 5^(j+1)] :=
    (Nat.chineseRemainder
      (((by decide : Nat.Coprime 2 5).pow_left (j+1)).pow_right (j+1))
      (f j % 10^j + 10^j) 0).property
  obtain ⟨ht, dv⟩ := size hn ho hd
  have odd : ¬ 2 ∣ (Nat.digits 10 t).prod := by rw [show (Nat.digits 10 t).prod = n from eq]; exact ho
  have nz : 0 ∉ Nat.digits 10 t := fun h =>
    odd (dvd_trans (dvd_zero 2) (List.dvd_prod h))
  have res : t % 10^k = f k % 10^k := liftDigits dv (parity ht odd) f step
  have mul := (blocks t k ht nz).2.trans eq
  rw [res] at mul
  exact ⟨res, ⟨_, mul.symm⟩, mul⟩
