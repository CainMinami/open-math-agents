import OMAStatements.S_oeis_a147803_c2
import Mathlib

open OMA.S_oeis_a147803_c2

private theorem scan_extend (a : Nat) (ha : 0 < a) (k : Nat) :
    a ≤ k → scan a k = rad a := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    by_cases h : a = k + 1
    · simp [rad, h]
    · have hle : a ≤ k := by omega
      have hnd : ¬ (k + 1) ∣ a := by
        intro hd
        have := Nat.le_of_dvd ha hd
        omega
      simpa [scan, hnd] using ih hle

private theorem scan_mul_power (a n : Nat) (hn : 0 < n)
    (ha : ¬ 5 ∣ a) (k : Nat) :
    scan (a * 5 ^ n) k = (if 5 ≤ k then 5 else 1) * scan a k := by
  have hp5 : Nat.Prime 5 := by decide
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    by_cases he : k + 1 = 5
    · have hlt : ¬ 5 ≤ k := by omega
      have hle : 5 ≤ k + 1 := by omega
      have hdp : 5 ∣ a * 5 ^ n :=
        dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) a
      simp only [scan, Nat.succ_eq_add_one, if_pos hle, ih, if_neg hlt, one_mul]
      simp [he, hp5, ha, hdp]
    · have hle : (5 ≤ k + 1) = (5 ≤ k) := by
        apply propext
        omega
      rw [scan, scan, ih]
      simp only [hle]
      have hd : (Nat.Prime (k + 1) ∧ k + 1 ∣ a * 5 ^ n) ↔
          (Nat.Prime (k + 1) ∧ k + 1 ∣ a) := by
        constructor
        · rintro ⟨hp, hm⟩
          refine ⟨hp, (hp.dvd_mul.mp hm).resolve_right ?_⟩
          intro hh
          have hh' := hp.dvd_of_dvd_pow hh
          exact he ((Nat.dvd_prime hp5).mp hh' |>.resolve_left hp.ne_one)
        · rintro ⟨hp, hm⟩
          exact ⟨hp, dvd_mul_of_dvd_left hm _⟩
      rw [if_congr hd rfl rfl]
      split <;> simp [Nat.mul_left_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a147803_c2.main := by
  intro n m hm hlt
  have hm0 : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    subst m
    exact (by decide : ¬ Nat.Coprime 0 5) hm
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    simp at hlt
    omega
  have hpow : Nat.Coprime m (5 ^ n) := hm.pow_right n
  have hadd : 5 ^ n - m + m = 5 ^ n := Nat.sub_add_cancel hlt.le
  have hc : Nat.Coprime m (5 ^ n - m) := by
    change Nat.gcd m (5 ^ n - m) = 1
    have hd : Nat.gcd m (5 ^ n - m) ∣ 5 ^ n := by
      calc
        Nat.gcd m (5 ^ n - m) ∣ 5 ^ n - m + m :=
          Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        _ = 5 ^ n := hadd
    have hg := Nat.dvd_gcd (Nat.gcd_dvd_left m (5 ^ n - m)) hd
    change Nat.gcd m (5 ^ n) = 1 at hpow
    simpa [hpow] using hg
  refine ⟨hc, ?_⟩
  let a := m * (5 ^ n - m)
  have ha : 0 < a := Nat.mul_pos hm0 (Nat.sub_pos_of_lt hlt)
  have hp5 : Nat.Prime 5 := by decide
  have h5p : 5 ∣ 5 ^ n := dvd_pow_self 5 (by omega)
  have h5m : ¬ 5 ∣ m := by
    intro hd
    have hg := Nat.dvd_gcd hd (dvd_refl 5)
    change Nat.gcd m 5 = 1 at hm
    rw [hm] at hg
    exact (by decide : ¬ 5 ∣ (1 : Nat)) hg
  have h5a : ¬ 5 ∣ a := by
    intro hd
    rcases hp5.dvd_mul.mp hd with h | h
    · exact h5m h
    · apply h5m
      exact (Nat.dvd_add_iff_right h).mpr (show 5 ∣ 5 ^ n - m + m by rw [hadd]; exact h5p)
  change scan (a * 5 ^ n) (a * 5 ^ n) = 5 * rad a
  have h5b : 5 ≤ a * 5 ^ n :=
    Nat.le_of_dvd (Nat.mul_pos ha (by positivity)) (dvd_mul_of_dvd_right h5p a)
  have hab : a ≤ a * 5 ^ n := Nat.le_of_dvd
    (Nat.mul_pos ha (by positivity)) (dvd_mul_right _ _)
  rw [scan_mul_power a n hn h5a, if_pos h5b, scan_extend a ha _ hab]
