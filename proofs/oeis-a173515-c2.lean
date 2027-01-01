import OMAStatements.S_oeis_a173515_c2
import Mathlib

namespace PfA173515
open OMA.S_oeis_a173515_c2

theorem cube9 (x : ℕ) : x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
  rw [Nat.pow_mod]; have := Nat.mod_lt x (show 0 < 9 by norm_num)
  interval_cases x % 9 <;> simp

theorem p1 (n : ℕ) (hn : n % 9 = 4 ∨ n % 9 = 5) (z : ℕ) : ¬ Solves n z := by
  rintro ⟨x, y, -, -, h⟩
  have a := cube9 x
  have b := cube9 y
  have c := cube9 z
  omega

theorem lb (n z : ℕ) (h : Solves n z) : n + 2 ≤ z^3 := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  have := Nat.one_le_pow 3 x hx
  have := Nat.one_le_pow 3 y hy
  omega

theorem low (n z x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x^3 + y^3 + n = z^3)
    (hs : ∀ w < z, ∀ x < z, ∀ y < z, 0 < x → 0 < y → x^3 + y^3 + n ≠ w^3) : IsLowest n z := by
  refine ⟨⟨x, y, hx, hy, h⟩, ?_⟩
  rintro w ⟨x', y', h1, h2, h3⟩
  by_contra hlt
  push Not at hlt
  have a : x' ≤ w := by
    by_contra h'; push Not at h'
    have := Nat.pow_lt_pow_left h' (show 3 ≠ 0 by norm_num); omega
  have b : y' ≤ w := by
    by_contra h'; push Not at h'
    have := Nat.pow_lt_pow_left h' (show 3 ≠ 0 by norm_num); omega
  exact hs w hlt x' (by omega) y' (by omega) h1 h2 h3

theorem p5 (c : ℕ) (hc : 2 ≤ c) : IsLowest (c^3 - 2) c := by
  have h8 : 2^3 ≤ c^3 := Nat.pow_le_pow_left hc 3
  refine ⟨⟨1, 1, one_pos, one_pos, by omega⟩, ?_⟩
  intro w hw
  have h1 := lb _ _ hw
  by_contra hlt
  push Not at hlt
  have := Nat.pow_lt_pow_left hlt (show 3 ≠ 0 by norm_num)
  omega

end PfA173515

theorem OMA.solution : type_of% @OMA.S_oeis_a173515_c2.main := by
  refine ⟨PfA173515.p1, ⟨⟨472715493453327032, 569936821113563493509, by norm_num, by norm_num, by norm_num⟩,
    ⟨2736111468807040, 8778405442862239, by norm_num, by norm_num, by norm_num⟩⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
    fun n z _ h => PfA173515.lb n z h, PfA173515.p5⟩
  · exact PfA173515.low 1 9 6 8 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact PfA173515.low 2 7 5 6 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact PfA173515.low 6 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact PfA173515.low 8 18 12 16 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact PfA173515.low 10 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact PfA173515.low 11 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact ⟨6*t, 8*t, by omega, by omega, by ring⟩
  · exact ⟨5*t, 6*t, by omega, by omega, by ring⟩
