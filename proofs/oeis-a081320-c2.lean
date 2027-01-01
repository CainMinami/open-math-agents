import OMAStatements.S_oeis_a081320_c2

-- Problem: A081320 (corrected edition): the largest 3-smooth divisor of F(n)
-- Upstream: open-math-agents statements/oeis-a081320-c2.lean (declaration OMA.S_oeis_a081320_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`L`: if m ≡ c or 5c (mod 6c) with c = 2^i 3^j, then m = c·w with w prime to 6, so the 3-smooth
part of m is c (`decomp`). Fibonacci numbers are periodic mod 144 with period 24 (`per`), so for
12 ∤ n the 3-smooth part of F(n) depends only on n mod 12 (`a_small`), which gives the first part.
For the second, `Pk` shows F(12k)·u = 144·k·w with u, w prime to 6, by strong induction on k:
k = 2j uses F(2m) = F(m)(2F(m+1) - F(m)), whose second factor is 2 or 10 mod 12; k = 3j uses
F(3m) = A(2A² - 3AB + 3B²) with A = F(m), B = F(m+1), whose second factor is 3 mod 18; and for k
prime to 6, F(12k) ≡ 144 or 720 (mod 864) by periodicity mod 864 (period 144). Comparing the
2- and 3-adic valuations gives a(12k) = 2^(v₂k+4) 3^(v₃k+2) = A065331(k)·144.
-/

namespace P81320
open OMA.S_oeis_a081320_c2 Nat

theorem cop6 (w : ℕ) (h : w % 6 = 1 ∨ w % 6 = 5) : Nat.Coprime w 6 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h <;> rw [h] <;> decide

theorem nd2 {w : ℕ} (hw : Nat.Coprime w 6) : ¬ 2 ∣ w := fun h =>
  absurd (Nat.dvd_gcd h (by norm_num : 2 ∣ 6)) (by rw [hw]; decide)

theorem nd3 {w : ℕ} (hw : Nat.Coprime w 6) : ¬ 3 ∣ w := fun h =>
  absurd (Nat.dvd_gcd h (by norm_num : 3 ∣ 6)) (by rw [hw]; decide)

theorem ne0 {w : ℕ} (hw : Nat.Coprime w 6) : w ≠ 0 := by
  rintro rfl; exact nd2 hw (dvd_zero 2)

theorem fw {w : ℕ} (hw : Nat.Coprime w 6) : w.factorization 2 = 0 ∧ w.factorization 3 = 0 :=
  ⟨Nat.factorization_eq_zero_of_not_dvd (nd2 hw), Nat.factorization_eq_zero_of_not_dvd (nd3 hw)⟩

theorem fpp (i j : ℕ) : (2 ^ i * 3 ^ j).factorization 2 = i ∧ (2 ^ i * 3 ^ j).factorization 3 = j := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp [Finsupp.single_apply]

theorem decomp (i j w : ℕ) (hw : Nat.Coprime w 6) : smooth3Part (2 ^ i * 3 ^ j * w) = 2 ^ i * 3 ^ j := by
  unfold smooth3Part
  rw [Nat.factorization_mul (by positivity) (ne0 hw)]
  simp only [Finsupp.add_apply, (fpp i j).1, (fpp i j).2, (fw hw).1, (fw hw).2, add_zero]

theorem L (i j m : ℕ)
    (h : m % (6 * (2 ^ i * 3 ^ j)) = 2 ^ i * 3 ^ j ∨ m % (6 * (2 ^ i * 3 ^ j)) = 5 * (2 ^ i * 3 ^ j)) :
    smooth3Part m = 2 ^ i * 3 ^ j := by
  set c := 2 ^ i * 3 ^ j with hc
  have hc0 : 0 < c := by positivity
  have hdm := Nat.div_add_mod m (6 * c)
  rcases h with h | h
  · have : m = c * (6 * (m / (6 * c)) + 1) := by rw [h] at hdm; linarith
    rw [this, ← mul_assoc, hc, decomp]; exact cop6 _ (by omega)
  · have : m = c * (6 * (m / (6 * c)) + 5) := by rw [h] at hdm; linarith
    rw [this, ← mul_assoc, hc, decomp]; exact cop6 _ (by omega)

theorem per (M P : ℕ) (h0 : fib P % M = 0) (h1 : fib (P - 1) % M = 1) (hP : 1 ≤ P) :
    ∀ n, fib n % M = fib (n % P) % M := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n (Q + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have e : fib n = fib (n - (Q + 1)) * fib Q + fib (n - (Q + 1) + 1) * fib (Q + 1) := by
        rw [← Nat.fib_add]; congr 1; omega
      have : fib n % M = fib (n - (Q + 1)) % M := by
        rw [e, Nat.add_mod, Nat.mul_mod (fib (n - (Q + 1) + 1)), h0, mul_zero, Nat.zero_mod,
          add_zero, Nat.mod_mod, Nat.mul_mod, h1, mul_one, Nat.mod_mod]
      rw [this, ih _ (by omega)]
      conv_rhs => rw [show n = n - (Q + 1) + (Q + 1) by omega, Nat.add_mod_right]

def ei (r : ℕ) : ℕ := if r % 6 = 3 then 1 else if r = 6 then 3 else 0
def ej (r : ℕ) : ℕ := if r = 4 ∨ r = 8 then 1 else 0

theorem a_small (n : ℕ) (h : n % 12 ≠ 0) : a n = 2 ^ ei (n % 12) * 3 ^ ej (n % 12) := by
  unfold a; apply L
  have hp := per 144 24 (by decide) (by decide) (by norm_num) n
  have key : ∀ r < 24, r % 12 ≠ 0 →
      (fib r % (6 * (2 ^ ei (r % 12) * 3 ^ ej (r % 12))) = 2 ^ ei (r % 12) * 3 ^ ej (r % 12) ∨
       fib r % (6 * (2 ^ ei (r % 12) * 3 ^ ej (r % 12))) = 5 * (2 ^ ei (r % 12) * 3 ^ ej (r % 12))) := by
    decide
  have hr := key (n % 24) (Nat.mod_lt _ (by norm_num)) (by omega)
  rw [show n % 24 % 12 = n % 12 by omega] at hr
  have hd0 : ∀ r < 12, 6 * (2 ^ ei r * 3 ^ ej r) ∣ 144 := by decide
  have hd := hd0 (n % 12) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.mod_mod_of_dvd (fib n) hd, hp, Nat.mod_mod_of_dvd _ hd]
  exact hr

theorem Pk : ∀ k, 1 ≤ k → ∃ w u, Nat.Coprime w 6 ∧ Nat.Coprime u 6 ∧ fib (12 * k) * u = 144 * k * w := by
  have h144 := per 144 24 (by decide) (by decide) (by norm_num)
  have hA : ∀ j, fib (12 * j) % 144 = 0 ∧
      (fib (12 * j + 1) % 144 = 1 ∨ fib (12 * j + 1) % 144 = 89) := by
    intro j; rw [h144 (12 * j), h144 (12 * j + 1)]
    rcases (by omega : (12 * j) % 24 = 0 ∨ (12 * j) % 24 = 12) with h | h
    · rw [h, show (12 * j + 1) % 24 = 1 by omega]; decide
    · rw [h, show (12 * j + 1) % 24 = 13 by omega]; decide
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h2 : 2 ∣ k
    · obtain ⟨j, rfl⟩ := h2
      obtain ⟨w, u, hw, hu, h⟩ := ih j (by omega) (by omega)
      have hAB : fib (12 * j) ≤ fib (12 * j + 1) := Nat.fib_mono (by omega)
      obtain ⟨hA0, hB⟩ := hA j
      have e : fib (12 * (2 * j)) = fib (12 * j) * (2 * fib (12 * j + 1) - fib (12 * j)) := by
        rw [show 12 * (2 * j) = 2 * (12 * j) by ring, Nat.fib_two_mul]
      obtain ⟨c, hc⟩ : ∃ c, 2 * fib (12 * j + 1) - fib (12 * j) = 2 * c :=
        ⟨(2 * fib (12 * j + 1) - fib (12 * j)) / 2, by omega⟩
      have hc6 : c % 6 = 1 ∨ c % 6 = 5 := by omega
      refine ⟨w * c, u, Nat.Coprime.mul_left hw (cop6 c hc6), hu, ?_⟩
      rw [e, hc]
      calc fib (12 * j) * (2 * c) * u = (fib (12 * j) * u) * (2 * c) := by ring
        _ = 144 * j * w * (2 * c) := by rw [h]
        _ = 144 * (2 * j) * (w * c) := by ring
    · by_cases h3 : 3 ∣ k
      · obtain ⟨j, rfl⟩ := h3
        obtain ⟨w, u, hw, hu, h⟩ := ih j (by omega) (by omega)
        obtain ⟨hA0, hB⟩ := hA j
        obtain ⟨m, hm⟩ : ∃ m, 12 * j = m + 1 := ⟨12 * j - 1, by omega⟩
        set A := fib (12 * j) with hAdef
        set B := fib (12 * j + 1) with hBdef
        have hAB : A ≤ B := Nat.fib_mono (by omega)
        have hfm : fib m + A = B := by
          rw [hAdef, hBdef, hm, Nat.fib_add_two, add_comm]
        have e3 : (fib (12 * (3 * j)) : ℤ) = A * (2 * A ^ 2 + 3 * B ^ 2 - 3 * A * B) := by
          have e1 : fib (12 * (3 * j)) = fib (2 * (12 * j)) * fib m + fib (2 * (12 * j) + 1) * fib (m + 1) := by
            rw [← Nat.fib_add]; congr 1; omega
          rw [e1, Nat.fib_two_mul, Nat.fib_two_mul_add_one, ← hAdef, show m + 1 = 12 * j by omega, ← hAdef]
          have hfm' : (fib m : ℤ) = B - A := by
            have : ((fib m + A : ℕ) : ℤ) = B := by rw [hfm]
            push_cast at this; linarith
          rw [show 12 * j + 1 = 12 * j + 1 from rfl, ← hBdef]
          push_cast [Nat.cast_sub (show A ≤ 2 * B by omega)]
          rw [hfm']; ring
        have hle : 3 * A * B ≤ 2 * A ^ 2 + 3 * B ^ 2 := by nlinarith
        obtain ⟨s, hs⟩ : ∃ s, A = 144 * s := ⟨A / 144, by omega⟩
        obtain ⟨t, e, he, ht⟩ : ∃ t e, (e = 1 ∨ e = 5) ∧ B = 6 * t + e :=
          ⟨B / 6, B % 6, by omega, by omega⟩
        set E := 2 * A ^ 2 + 3 * B ^ 2 - 3 * A * B with hE
        have hEz : (E : ℤ) = 2 * A ^ 2 + 3 * B ^ 2 - 3 * A * B := by
          rw [hE]; push_cast [Nat.cast_sub hle]; ring
        have hE18 : E % 18 = 3 := by
          have : ∃ K : ℤ, (E : ℤ) = 18 * K + 3 := by
            rcases he with rfl | rfl
            · exact ⟨2304 * s ^ 2 + 6 * t ^ 2 + 2 * t - 144 * s * t - 24 * s, by
                rw [hEz, hs, ht]; push_cast; ring⟩
            · exact ⟨2304 * s ^ 2 + 6 * t ^ 2 + 10 * t + 4 - 144 * s * t - 120 * s, by
                rw [hEz, hs, ht]; push_cast; ring⟩
          obtain ⟨K, hK⟩ := this
          omega
        obtain ⟨c, hc⟩ : ∃ c, E = 3 * c := ⟨E / 3, by omega⟩
        have hc6 : c % 6 = 1 ∨ c % 6 = 5 := by omega
        have hf : fib (12 * (3 * j)) = A * (3 * c) := by
          have : (fib (12 * (3 * j)) : ℤ) = ((A * E : ℕ) : ℤ) := by rw [e3]; push_cast; rw [hEz]
          rw [← hc]; exact_mod_cast this
        refine ⟨w * c, u, Nat.Coprime.mul_left hw (cop6 c hc6), hu, ?_⟩
        rw [hf]
        calc A * (3 * c) * u = (A * u) * (3 * c) := by ring
          _ = 144 * j * w * (3 * c) := by rw [hAdef, h]
          _ = 144 * (3 * j) * (w * c) := by ring
      · have h864 := per 864 144 (by decide) (by decide) (by norm_num) (12 * k)
        have hr : (12 * k) % 144 = 12 * (k % 12) := by omega
        have hk12 : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by omega
        have hm : fib (12 * k) % 864 = 144 ∨ fib (12 * k) % 864 = 720 := by
          rw [h864, hr]
          rcases hk12 with h | h | h | h <;> rw [h] <;> decide
        have hf : fib (12 * k) = 144 * (fib (12 * k) / 144) := by omega
        refine ⟨fib (12 * k) / 144, k, cop6 _ (by omega), cop6 k (by omega), ?_⟩
        calc fib (12 * k) * k = 144 * (fib (12 * k) / 144) * k := by rw [← hf]
          _ = 144 * k * (fib (12 * k) / 144) := by ring

end P81320

open OMA.S_oeis_a081320_c2 P81320 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a081320_c2.main := by
  refine ⟨fun n hn h12 => ?_, fun k hk => ?_⟩
  · rw [a_small n h12, a_small (n - 12) (by omega), show (n - 12) % 12 = n % 12 by omega]
  · obtain ⟨w, u, hw, hu, h⟩ := Pk k hk
    have hF0 : fib (12 * k) ≠ 0 := (Nat.fib_pos.2 (by omega)).ne'
    have h144 : (144 : ℕ) = 2 ^ 4 * 3 ^ 2 := by norm_num
    have f2 : ∀ p, (fib (12 * k) * u).factorization p = (144 * k * w).factorization p := by rw [h]; simp
    have g : ∀ p, (fib (12 * k)).factorization p + u.factorization p =
        (2 ^ 4 * 3 ^ 2 : ℕ).factorization p + k.factorization p + w.factorization p := by
      intro p
      have := f2 p
      rw [Nat.factorization_mul hF0 (ne0 hu), h144, Nat.factorization_mul (by positivity) (ne0 hw),
        Nat.factorization_mul (by positivity) (by omega)] at this
      simpa using this
    have g2 := g 2; have g3 := g 3
    rw [(fpp 4 2).1, (fw hu).1, (fw hw).1] at g2
    rw [(fpp 4 2).2, (fw hu).2, (fw hw).2] at g3
    unfold a a065331 smooth3Part
    rw [show (fib (12 * k)).factorization 2 = k.factorization 2 + 4 by omega,
      show (fib (12 * k)).factorization 3 = k.factorization 3 + 2 by omega, pow_add, pow_add]
    ring

