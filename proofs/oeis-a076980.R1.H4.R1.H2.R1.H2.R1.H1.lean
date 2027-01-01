import OMAReductions.R_oeis_a076980_R1_H4_R1_H2_R1_H2_R1

/-!
For 600 < p ≤ 1200 the next prime q is at most 1201 (1201 is prime), so both Leyland numbers
u < v lie in [603, 1202]. A pair x, y with x^y + y^x ≤ 1202 has x, y ≤ 10 (else 2^11 = 2048
already exceeds the bound), and checking the finitely many pairs below leaves only
945 = 3^6 + 6^3 and 1124 = 2^10 + 10^2 in that interval. Hence u = 945 and v = 1124, so
p ≤ 943 and q ≥ 1123, contradicting that 947 is a prime strictly between p and q.
-/

open OMA.S_oeis_a076980

private lemma leyland_mem {m : ℕ} (hm : IsLeyland m) (hlo : 603 ≤ m) (hhi : m ≤ 1202) :
    m = 945 ∨ m = 1124 := by
  rcases hm with rfl | ⟨x, y, hx, hy, rfl⟩
  · omega
  · have hxle : x ≤ 10 := by
      by_contra hgt
      have hx11 : 11 ≤ x := by omega
      have h1 : 2 ^ 11 ≤ y ^ x := by
        calc 2 ^ 11 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) hx11
          _ ≤ y ^ x := Nat.pow_le_pow_left hy x
      omega
    have hyle : y ≤ 10 := by
      by_contra hgt
      have hy11 : 11 ≤ y := by omega
      have h1 : 2 ^ 11 ≤ x ^ y := by
        calc 2 ^ 11 ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hy11
          _ ≤ x ^ y := Nat.pow_le_pow_left hx y
      omega
    have hcheck : ∀ a < 11, ∀ b < 11,
        (2 ≤ a ∧ 2 ≤ b ∧ 603 ≤ a ^ b + b ^ a ∧ a ^ b + b ^ a ≤ 1202) →
        (a ^ b + b ^ a = 945 ∨ a ^ b + b ^ a = 1124) := by
      decide +kernel
    exact hcheck x (by omega) y (by omega) ⟨hx, hy, hlo, hhi⟩

theorem OMA.solution : OMA.R_oeis_a076980_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p q hlo hhi _ _ hpq hno u v hu hv hpu huv hvq
  have hqle : q ≤ 1201 := by
    by_contra hgt
    exact hno 1201 (by omega) (by omega) (by norm_num)
  have hum := leyland_mem hu (by omega) (by omega)
  have hvm := leyland_mem hv (by omega) (by omega)
  rcases hum with rfl | rfl <;> rcases hvm with rfl | rfl
  all_goals first
    | omega
    | exact hno 947 (by omega) (by omega) (by norm_num)
