import OMAReductions.R_oeis_a076980_R2_H3_R1_H2_R1

/-!
The Leyland numbers up to 700 are 3, 8, 17, 32, 54, 57, 100, 145, 177, 320, 368, 512, 593
(`x ^ y + y ^ x ≤ 700` forces `x, y < 10`). (The list `L` below also has the entry 553, which is
not a Leyland number; it is not needed and does no harm.) For `u` one of 320, 368, 512, 593 the
primes 331, 373, 521, 599 lie just above `u` and below every larger Leyland number, so any Leyland
`v > u` has a prime in `(u, v)`.
-/

namespace Aux

open OMA.S_oeis_a076980

def L : List ℕ := [3, 8, 17, 32, 54, 57, 100, 145, 177, 320, 368, 512, 553, 593]

theorem pairs : ∀ x < 10, ∀ y < 10, 1 < x → 1 < y → x ^ y + y ^ x ≤ 700 →
    L.contains (x ^ y + y ^ x) = true := by
  decide +kernel

/-- Every Leyland number up to 700 is in the list. -/
theorem small {m : ℕ} (h : IsLeyland m) (hm : m ≤ 700) : L.contains m = true := by
  rcases h with rfl | ⟨x, y, hx, hy, rfl⟩
  · rfl
  · have hx10 : x < 10 := by
      by_contra h9
      have h1 : 2 ^ 10 ≤ y ^ 10 := Nat.pow_le_pow_left hy 10
      have h2 : y ^ 10 ≤ y ^ x := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 : ℕ) ^ 10 = 1024 := by norm_num
      linarith [Nat.zero_le (x ^ y)]
    have hy10 : y < 10 := by
      by_contra h9
      have h1 : 2 ^ 10 ≤ x ^ 10 := Nat.pow_le_pow_left hx 10
      have h2 : x ^ 10 ≤ x ^ y := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 : ℕ) ^ 10 = 1024 := by norm_num
      linarith [Nat.zero_le (y ^ x)]
    exact pairs x hx10 y hy10 hx hy hm

/-- A prime just above each entry of `L` in (300, 600]. -/
def z (u : ℕ) : ℕ :=
  if u ≤ 320 then 331 else if u ≤ 368 then 373 else if u ≤ 512 then 521
  else if u ≤ 553 then 557 else 599

def P : List ℕ := [331, 373, 521, 557, 599]

theorem P_prime {p : ℕ} (h : P.contains p = true) : p.Prime := by
  have : p = 331 ∨ p = 373 ∨ p = 521 ∨ p = 557 ∨ p = 599 := by
    simpa [P] using h
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem check1 : ∀ u < 700, L.contains u = true → 300 < u →
    u < z u ∧ z u < 700 ∧ P.contains (z u) = true := by
  decide +kernel

def ok (u v : ℕ) : Bool :=
  !(L.contains u && L.contains v && decide (300 < u) && decide (u < v)) || decide (z u < v)

theorem check2 : L.all (fun u => L.all (fun v => ok u v)) = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a076980_R2_H3_R1_H2_R1.H1 := by
  intro u v hu hu600 hLu hLv huv hne
  have hu700 : u ≤ 700 := by omega
  have hu' := Aux.small hLu hu700
  obtain ⟨h1, h3, h2⟩ := Aux.check1 u (by omega) hu' (by omega)
  refine ⟨Aux.z u, h1, ?_, Aux.P_prime h2⟩
  by_cases hv : v ≤ 700
  · have hv' := Aux.small hLv hv
    have hum : u ∈ Aux.L := by simpa using hu'
    have hvm : v ∈ Aux.L := by simpa using hv'
    have hok := List.all_eq_true.mp (List.all_eq_true.mp Aux.check2 u hum) v hvm
    simp only [Aux.ok, hu', hv', decide_eq_true hu, decide_eq_true huv, Bool.and_self,
      Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
    exact hok
  · omega
