import OMAReductions.R_oeis_a247835_R1

-- Step oeis-a247835.R1.H1
-- Reduction by @chaselario. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- `L` lists the first 102 primes. Counting the primes in each gap `[L i, L (i+1))` (by `decide`)
-- gives `Nat.count Nat.Prime (L i) = i`, hence `Nat.nth Nat.Prime i = L i` by `Nat.nth_count`.
-- For each `2 ≤ n ≤ 100` the witness `W n` is the least prime with `p_n^3 ≤ r^2`; its primality
-- is checked by trial division by `m < 114` with `m^2 ≤ r` (`114^2 > r`), and the bounds by `decide`.

namespace OMA.A247835H1Aux

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557]

def W : List ℕ := [0, 0, 13, 19, 37, 47, 71, 83, 113, 157, 173, 227, 263, 283, 331, 389, 457, 479, 557, 599, 631, 709, 757, 853, 967, 1019, 1049, 1109, 1151, 1213, 1433, 1511, 1607, 1657, 1823, 1861, 1973, 2083, 2161, 2281, 2399, 2437, 2647, 2683, 2767, 2819, 3067, 3331, 3433, 3467, 3557, 3697, 3761, 3989, 4127, 4271, 4421, 4463, 4621, 4721, 4783, 5021, 5381, 5501, 5557, 5647, 6029, 6197, 6469, 6521, 6637, 6803, 7039, 7207, 7393, 7499, 7673, 7919, 8039, 8273, 8581, 8641, 8951, 9011, 9199, 9337, 9521, 9781, 9901, 9967, 10093, 10487, 10753, 10883, 11149, 11287, 11489, 11897, 11969, 12589, 12799]

theorem gaps : ∀ i < 101, L.getD i 0 ≤ L.getD (i + 1) 0 ∧
    Nat.count (fun k => Nat.Prime (L.getD i 0 + k)) (L.getD (i + 1) 0 - L.getD i 0) = 1 := by
  set_option maxRecDepth 100000 in decide

theorem L_prime : ∀ i < 102, Nat.Prime (L.getD i 0) := by
  set_option maxRecDepth 100000 in decide

theorem count_L : ∀ i ≤ 101, Nat.count Nat.Prime (L.getD i 0) = i := by
  intro i hi
  induction i with
  | zero => decide
  | succ j ih =>
    obtain ⟨hle, hg⟩ := gaps j (by omega)
    rw [← Nat.add_sub_cancel' hle, Nat.count_add, ih (by omega), hg]

theorem nth_L (i : ℕ) (hi : i ≤ 101) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have h := Nat.nth_count (L_prime i (by omega))
  rwa [count_L i hi] at h

theorem prime_of_trial (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 114 ^ 2)
    (h : ∀ m < 114, 2 ≤ m ∧ m * m ≤ p → p % m ≠ 0) : p.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmlt : p.minFac < 114 := by
    by_contra hge
    have : 114 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (not_lt.mp hge) 2
    omega
  exact h _ hmlt ⟨hm2, by rw [← sq]; exact hsq⟩ (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

theorem wit : ∀ n < 101, 2 ≤ n → 2 ≤ W.getD n 0 ∧ W.getD n 0 < 114 ^ 2 ∧
    (∀ m < 114, 2 ≤ m ∧ m * m ≤ W.getD n 0 → W.getD n 0 % m ≠ 0) ∧
    L.getD n 0 ^ 3 ≤ W.getD n 0 ^ 2 ∧ W.getD n 0 ^ 2 ≤ L.getD n 0 ^ 2 * L.getD (n + 1) 0 := by
  set_option maxRecDepth 100000 in decide

end OMA.A247835H1Aux

open OMA.A247835H1Aux in
theorem OMA.solution : OMA.R_oeis_a247835_R1.H1 := by
  intro n h2 h100
  obtain ⟨hw2, hwlt, htr, hlo, hhi⟩ := wit n (by omega) h2
  refine ⟨W.getD n 0, prime_of_trial _ hw2 hwlt htr, ?_, ?_⟩
  · rw [nth_L n (by omega)]; exact hlo
  · rw [nth_L n (by omega), nth_L (n + 1) (by omega)]; exact hhi
