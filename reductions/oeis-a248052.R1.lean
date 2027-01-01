import OMAStatements.S_oeis_a248052
import Mathlib

/-!
# Reduction oeis-a248052.R1

Split at `17`. `H1` is both parts on the finite range `n ≤ 17` (resp. `m ≤ 17`); it is proved
below as `H1_holds` from explicit witness tables. Prime counts are computed by the kernel and each
value `prime (k ^ 2)` is certified by counting primes below it. All numbers tested are below
`17689 = 133 ^ 2`, where trial division by `d < 133` decides primality. `H2` and `H3` are the two
open tails.
-/

namespace OMA.R_oeis_a248052_R1

open OMA.S_oeis_a248052

/-- Both parts on the finite range up to `17`. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 17 → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.primeCounting (m ^ 2) + Nat.primeCounting (n ^ 2)) ∧
    (∀ m : ℕ, 0 < m → m ≤ 17 → ∃ n : ℕ, 0 < n ∧ m + n ∣ prime (m ^ 2) + prime (n ^ 2))

/-- The open tail of the first part. -/
def H2 : Prop := ∀ n : ℕ, 17 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.primeCounting (m ^ 2) + Nat.primeCounting (n ^ 2)

/-- The open tail of the second part. -/
def H3 : Prop := ∀ m : ℕ, 17 < m → ∃ n : ℕ, 0 < n ∧ m + n ∣ prime (m ^ 2) + prime (n ^ 2)

/-- Trial division by `d < 133` decides primality below `17689`. -/
theorem tp_iff {p : ℕ} (hp : p < 17689) : (decide (2 ≤ p) && (List.range 133).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) = true ↔ p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hn
    have hpos : 0 < p := by omega
    have hsq := Nat.minFac_sq_le_self hpos hn
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hm2 := hmp.two_le
    have hlt : Nat.minFac p < 133 := by nlinarith
    rcases h _ hlt with (h' | h') | h'
    · omega
    · nlinarith
    · exact h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · intro hpr
    refine ⟨hpr.two_le, fun d _ => ?_⟩
    by_cases hd : d < 2
    · exact Or.inl (Or.inl hd)
    by_cases hdd : p < d * d
    · exact Or.inl (Or.inr hdd)
    refine Or.inr fun hmod => ?_
    rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      nlinarith

theorem count_eq {n : ℕ} (hn : n ≤ 17689) :
    Nat.count Nat.Prime n = Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_range] at hx
  exact (tp_iff (by omega)).symm

theorem pc_eq {n : ℕ} (hn : n < 17689) : Nat.primeCounting n = Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) (n + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', count_eq (by omega)]

theorem prime_eq {k q : ℕ} (hq : q < 17689) (htp : (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true)
    (hc : Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) q = k - 1) : prime k = q := by
  rw [← count_eq hq.le] at hc
  unfold prime
  rw [← hc]
  exact Nat.nth_count ((tp_iff hq).mp htp)

theorem w1_ok : ∀ x ∈ ([(1, 1), (2, 2), (3, 1), (4, 8), (5, 7), (6, 7), (7, 5), (8, 1), (9, 25), (10, 35), (11, 15), (12, 14), (13, 13), (14, 12), (15, 1), (16, 4), (17, 23)] : List (ℕ × ℕ)),
    0 < x.2 ∧ x.2 ^ 2 < 17689 ∧ x.1 ^ 2 < 17689 ∧
      x.2 + x.1 ∣ Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) (x.2 ^ 2 + 1) + Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) (x.1 ^ 2 + 1) := by
  decide +kernel

theorem w2_ok : ∀ x ∈ ([(1, 1, 2, 2), (2, 1, 7, 2), (3, 2, 23, 7), (4, 1, 53, 2), (5, 3, 97, 23), (6, 8, 151, 311), (7, 2, 227, 7), (8, 6, 311, 151), (9, 6, 419, 151), (10, 45, 541, 17609), (11, 9, 661, 419), (12, 4, 827, 53), (13, 15, 1009, 1427), (14, 2, 1193, 7), (15, 13, 1427, 1009), (16, 17, 1619, 1879), (17, 4, 1879, 53)] : List (ℕ × ℕ × ℕ × ℕ)),
    0 < x.2.1 ∧ x.2.2.1 < 17689 ∧ x.2.2.2 < 17689 ∧
      (decide (2 ≤ x.2.2.1) && (List.range 133).all (fun d => decide (d < 2) || decide (x.2.2.1 < d * d) || decide (x.2.2.1 % d ≠ 0))) = true ∧ Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) x.2.2.1 = x.1 ^ 2 - 1 ∧
      (decide (2 ≤ x.2.2.2) && (List.range 133).all (fun d => decide (d < 2) || decide (x.2.2.2 < d * d) || decide (x.2.2.2 % d ≠ 0))) = true ∧ Nat.count (fun q => (decide (2 ≤ q) && (List.range 133).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) x.2.2.2 = x.2.1 ^ 2 - 1 ∧
      x.1 + x.2.1 ∣ x.2.2.1 + x.2.2.2 := by
  decide +kernel

theorem cover : ∀ n < 18, n = 0 ∨ ((∃ x ∈ ([(1, 1), (2, 2), (3, 1), (4, 8), (5, 7), (6, 7), (7, 5), (8, 1), (9, 25), (10, 35), (11, 15), (12, 14), (13, 13), (14, 12), (15, 1), (16, 4), (17, 23)] : List (ℕ × ℕ)), x.1 = n) ∧
    ∃ x ∈ ([(1, 1, 2, 2), (2, 1, 7, 2), (3, 2, 23, 7), (4, 1, 53, 2), (5, 3, 97, 23), (6, 8, 151, 311), (7, 2, 227, 7), (8, 6, 311, 151), (9, 6, 419, 151), (10, 45, 541, 17609), (11, 9, 661, 419), (12, 4, 827, 53), (13, 15, 1009, 1427), (14, 2, 1193, 7), (15, 13, 1427, 1009), (16, 17, 1619, 1879), (17, 4, 1879, 53)] : List (ℕ × ℕ × ℕ × ℕ)), x.1 = n) := by
  decide +kernel

theorem H1_holds : H1 := by
  refine ⟨fun n h0 hN => ?_, fun m h0 hN => ?_⟩
  · rcases cover n (by omega) with h | ⟨⟨x, hx, rfl⟩, -⟩
    · omega
    obtain ⟨hm, hl1, hl2, hd⟩ := w1_ok x hx
    refine ⟨x.2, hm, ?_⟩
    rw [pc_eq hl1, pc_eq hl2]
    exact hd
  · rcases cover m (by omega) with h | ⟨-, ⟨x, hx, rfl⟩⟩
    · omega
    obtain ⟨hk, hl1, hl2, ht1, hc1, ht2, hc2, hd⟩ := w2_ok x hx
    refine ⟨x.2.1, hk, ?_⟩
    rw [prime_eq hl1 ht1 hc1, prime_eq hl2 ht2 hc2]
    exact hd

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a248052.main := by
  intro h1 h2 h3
  refine ⟨fun n hn => ?_, fun m hm => ?_⟩
  · by_cases h : n ≤ 17
    · exact h1.1 n hn h
    · exact h2 n (by omega)
  · by_cases h : m ≤ 17
    · exact h1.2 m hm h
    · exact h3 m (by omega)

end OMA.R_oeis_a248052_R1
