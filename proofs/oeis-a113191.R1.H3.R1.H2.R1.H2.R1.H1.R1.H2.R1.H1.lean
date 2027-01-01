import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
-- Credit: @Zac0dev

open OMA.S_oeis_a113191 (lucas)
open Nat (fib)

private theorem lucas_add_fib (n : ℕ) : lucas n + fib n = 2 * fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [show lucas (n + 2) = lucas n + lucas (n + 1) from rfl,
      Nat.fib_add_two (n := n), Nat.fib_add_two (n := n + 1)]
    omega

private theorem lucas_dvd_fib (n : ℕ) : lucas n ∣ fib (2 * n) := by
  rw [Nat.fib_two_mul, ← lucas_add_fib, Nat.add_sub_cancel]
  exact Nat.dvd_mul_left _ _

/- A common divisor divides F_{2 gcd(u,v)}. For even u and odd v this
   divides F_u, so the common divisor must divide 2. -/
private theorem index_cases {u v : ℕ} (huv : v < u) (hv : Odd v)
    (hn : ¬ (lucas u).Coprime (lucas v)) :
    2 ∣ lucas u ∨ (Odd u ∧ ¬ u.Prime) := by
  let g := (lucas u).gcd (lucas v)
  have hg : g ≠ 1 := hn
  have hu : g ∣ lucas u := Nat.gcd_dvd_left _ _
  have hf : g ∣ fib (2 * u.gcd v) := by
    rw [← Nat.gcd_mul_left, Nat.fib_gcd]
    exact Nat.dvd_gcd (hu.trans (lucas_dvd_fib u))
      ((Nat.gcd_dvd_right _ _).trans (lucas_dvd_fib v))
  rcases Nat.even_or_odd u with he | ho
  · left
    have hd : 2 * u.gcd v ∣ u :=
      (Nat.coprime_two_left.mpr (hv.of_dvd_nat (Nat.gcd_dvd_right u v))).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp he) (Nat.gcd_dvd_left _ _)
    have hfu := hf.trans (Nat.fib_dvd _ _ hd)
    have hc := Nat.Coprime.of_dvd_left hfu (Nat.fib_coprime_fib_succ u)
    have h₂ : g ∣ 2 := hc.dvd_of_dvd_mul_right
      (show g ∣ 2 * fib (u + 1) by rw [← lucas_add_fib]; exact dvd_add hu hfu)
    rwa [← (Nat.dvd_prime Nat.prime_two).mp h₂ |>.resolve_left hg]
  · refine Or.inr ⟨ho, fun hp => ?_⟩
    have hvpos : 0 < v := by obtain ⟨k, hk⟩ := hv; omega
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hvpos huv)
    rw [hc.gcd_eq_one] at hf
    exact hg (Nat.eq_one_of_dvd_one (show g ∣ 1 from hf))

/- Both factors are free of q cubed. The product therefore cannot
   contain the fifth power forced by a perfect power of exponent ≥ 5. -/
private theorem exclude_power {x y q a p : ℕ} (hp : 5 ≤ p) (hq : q.Prime)
    (hd : q ∣ x) (hx : ¬ q ^ 3 ∣ x) (hy : ¬ q ^ 3 ∣ y) : x * y ≠ a ^ p := by
  intro he
  have ha := hq.dvd_of_dvd_pow (show q ∣ a ^ p by rw [← he]; exact dvd_mul_of_dvd_left hd y)
  have h : q ^ 5 ∣ x * y := by
    rw [he]
    exact (Nat.pow_dvd_pow q hp).trans (pow_dvd_pow_of_dvd ha p)
  obtain ⟨r, s, hr, hs, hrs⟩ := Nat.dvd_mul.mp h
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp (dvd_of_mul_right_eq _ hrs)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp (dvd_of_mul_left_eq _ hrs)
  rw [← pow_add] at hrs
  have hij := Nat.pow_right_injective hq.two_le hrs
  by_cases hi : 3 ≤ i
  · exact hx ((Nat.pow_dvd_pow q hi).trans hr)
  · exact hy ((Nat.pow_dvd_pow q (by omega : 3 ≤ j)).trans hs)

/- Scan consecutive residues modulo q cubed. At odd multiples of d
   also check that the residue vanishes modulo q. -/
private def scan (d q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, x, y =>
    decide (x ≠ 0 ∧ (n % 2 = 1 → n % d = 0 → x % q = 0)) &&
      scan d q k (n + 1) y ((x + y) % (q ^ 3))

private theorem scan_spec {d q k n i : ℕ}
    (h : scan d q k n (lucas n % (q ^ 3)) (lucas (n + 1) % (q ^ 3)) = true)
    (lo : n ≤ i) (hi : i < n + k) :
    ¬ q ^ 3 ∣ lucas i ∧ (Odd i → d ∣ i → q ∣ lucas i) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hn, hd⟩, hnext⟩
    rcases lo.eq_or_lt with rfl | hlt
    · refine ⟨fun he => hn (Nat.mod_eq_zero_of_dvd he), fun ho hm => ?_⟩
      have ht := hd (Nat.odd_iff.mp ho) (Nat.mod_eq_zero_of_dvd hm)
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self q (by decide : 3 ≠ 0))] at ht
      exact Nat.dvd_of_mod_eq_zero ht
    · apply ih (n := n + 1) _ hlt (by omega)
      rw [show lucas (n + 1 + 1) = lucas n + lucas (n + 1) from rfl,
        Nat.add_mod (lucas n) (lucas (n + 1))]
      exact hnext

private def checked (d q : ℕ) : Bool := scan d q 601 0 2 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checks :
    checked 3 2 = true ∧ checked 5 11 = true ∧ checked 7 29 = true ∧
    checked 11 199 = true ∧ checked 13 521 = true ∧ checked 17 3571 = true ∧
    checked 19 9349 = true ∧ checked 23 139 = true := by
  decide +kernel

private theorem checked_spec {d q i : ℕ} (hq : q.Prime) (h : checked d q = true)
    (hi : i ≤ 600) : ¬ q ^ 3 ∣ lucas i ∧ (Odd i → d ∣ i → q ∣ lucas i) := by
  have hq3 : 2 < q ^ 3 := by
    have := Nat.pow_le_pow_left hq.two_le 3
    omega
  apply scan_spec (n := 0) (k := 601) _ (Nat.zero_le _) (by omega)
  rw [show lucas 0 = 2 from rfl, show lucas 1 = 1 from rfl,
    Nat.mod_eq_of_lt hq3, Nat.mod_eq_of_lt (by omega : 1 < q ^ 3)]
  exact h

theorem OMA.solution : OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v a p hlo _ hu huv hv hn _ hp _ _
  obtain ⟨c₂, c₅, c₇, c₁₁, c₁₃, c₁₇, c₁₉, c₂₃⟩ := checks
  have hb : v ≤ 600 := by omega
  rcases index_cases huv hv hn with hd | ⟨ho, hnp⟩
  · exact exclude_power hp Nat.prime_two hd (checked_spec Nat.prime_two c₂ hu).1
      (checked_spec Nat.prime_two c₂ hb).1
  have finish : ∀ d q : ℕ, q.Prime → checked d q = true → d ∣ u →
      lucas u * lucas v ≠ a ^ p := by
    intro d q hq hc hd
    obtain ⟨hx, hm⟩ := checked_spec hq hc hu
    exact exclude_power hp hq (hm ho hd) hx (checked_spec hq hc hb).1
  have hd := Nat.minFac_dvd u
  have hprime := Nat.minFac_prime (by omega : u ≠ 1)
  have hodd := ho.of_dvd_nat hd
  have hsmall : u.minFac ≤ 24 := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < u) hnp
    by_contra! h
    have := Nat.pow_le_pow_left (show 25 ≤ u.minFac by omega) 2
    omega
  have cases' : ∀ d : ℕ, d ≤ 24 → d.Prime → Odd d →
      d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨ d = 23 := by
    intro d hdp hpr hod
    interval_cases d <;> norm_num [Nat.odd_iff] at *
  rcases cases' _ hsmall hprime hodd with h|h|h|h|h|h|h|h <;> rw [h] at hd
  · exact finish 3 2 Nat.prime_two c₂ hd
  · exact finish 5 11 (by norm_num) c₅ hd
  · exact finish 7 29 (by norm_num) c₇ hd
  · exact finish 11 199 (by norm_num) c₁₁ hd
  · exact finish 13 521 (by norm_num) c₁₃ hd
  · exact finish 17 3571 (by norm_num) c₁₇ hd
  · exact finish 19 9349 (by norm_num) c₁₉ hd
  · exact finish 23 139 (by norm_num) c₂₃ hd
