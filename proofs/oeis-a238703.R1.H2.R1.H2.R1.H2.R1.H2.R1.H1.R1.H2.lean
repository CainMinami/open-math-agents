import OMAReductions.R_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Step oeis-a238703.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
Credit: @Nocitule

A search over `k ≤ 100` finds a prime for every pair in the window.
-/

namespace P_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

/-- `f` holds on `lo, ..., lo + c - 1`; recursion on `c` keeps the arguments small for the kernel. -/
def up (f : ℕ → Bool) (lo c : ℕ) : Bool := Nat.rec true (fun i r => f (lo + i) && r) c

lemma up_sound {f : ℕ → Bool} {lo c : ℕ} (h : up f lo c = true) :
    ∀ n ∈ List.range' lo c, f n = true := by
  induction c with
  | zero => intro n hn; simp at hn
  | succ c ih =>
    intro n hn
    have h' : (f (lo + c) && up f lo c) = true := h
    rw [Bool.and_eq_true] at h'
    have hn' := List.mem_range'_1.1 hn
    rcases Nat.lt_or_ge n (lo + c) with h1 | h1
    · exact ih h'.2 n (List.mem_range'_1.2 ⟨hn'.1, h1⟩)
    · have : n = lo + c := by omega
      rw [this]; exact h'.1

-- Trial division and its soundness proof, from oeis-a007917.R1.H1.R1.H2.R1.H2.R1 on main
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a007917.R1.H1.R1.H2.R1.H2.R1.lean
def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 (Nat.sqrt n))

lemma noOddDivUp_sound (n : ℕ) :
    ∀ (fuel d : ℕ), Odd d → Nat.sqrt n + 1 ≤ d + 2 * fuel →
      noOddDivUp n d fuel = true →
      ∀ m : ℕ, Odd m → d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hcov _ m _ hm hmsq _
    have h1 : Nat.sqrt n + 1 ≤ m := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  | succ k ih =>
    intro d hd hcov hres m hm hdm hmsq hdvd
    dsimp only [noOddDivUp] at hres
    split_ifs at hres with hlt
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hres
      rcases eq_or_lt_of_le hdm with rfl | hlt_m
      · exact hres.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · have hd2 : Odd (d + 2) := by
          obtain ⟨j, rfl⟩ := hd
          exact ⟨j + 1, by ring⟩
        have hdm2 : d + 2 ≤ m := by
          obtain ⟨j, rfl⟩ := hd
          obtain ⟨l, rfl⟩ := hm
          omega
        exact ih (d + 2) hd2 (by omega) hres.2 m hm hdm2 hmsq hdvd

lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hn3, hn2⟩, hno⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hm_dvd
      exact hn2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd n.minFac := Nat.odd_iff.mpr (hm_prime.eq_two_or_odd.resolve_left hm_ne2)
    have hm3 : 3 ≤ n.minFac := by
      have := hm_prime.two_le
      omega
    exact noOddDivUp_sound n (Nat.sqrt n) 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma all : ∀ n ∈ List.range' 901 300, (isPrimeFast n || (List.range' 3 (n / 12)).all (fun m =>
    Nat.blt (n / m) 12 || !(Nat.beq (Nat.gcd m n) 1) ||
      (List.range' 1 100).any (fun k => isPrimeFast (k * n / m)))) = true :=
  up_sound (f := fun n => (isPrimeFast n || (List.range' 3 (n / 12)).all (fun m =>
    Nat.blt (n / m) 12 || !(Nat.beq (Nat.gcd m n) 1) ||
      (List.range' 1 100).any (fun k => isPrimeFast (k * n / m))))) (by decide +kernel)

end P_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n m h1 h2 h3 h4 h5 h6 h7 _
  have h := P_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.all n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (P_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.isPrimeFast_sound h) h6
  · have h8 : m ≤ n / 12 := by
      rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).1 h7
    have h9 := List.all_eq_true.1 h m (List.mem_range'_1.2 ⟨h3, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq,
      Nat.blt_eq] at h9
    rcases h9 with (h9 | h9) | h9
    · omega
    · exact absurd h5 h9
    · obtain ⟨k, hk, hp⟩ := List.any_eq_true.1 h9
      have := List.mem_range'_1.1 hk
      exact ⟨k, by omega, by omega, P_oeis_a238703_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.isPrimeFast_sound hp⟩
