import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
The hypotheses force a = 2 (300 < u, v < u and u + v = 49 * a ^ 3 give
300 < 49 * a ^ 3 < 900), hence u + v = 392.  Writing u = t + 196, v = 196 - t
gives 105 <= t <= 195, and the hypothesis equation becomes
b ^ 3 = N t := t^2 * (196^2 - t^2)^2 + 5488 * (196^2 + 7 * t^2)^2.
No t in [105, 195] gives a cube: N t mod 13 is a non-cube except for t = 108, 113,
121, 126, 134, 139, 147, 152, 160, 165, 173, 178, 186, 191, where N t mod 9 is a
non-cube except for t = 134, 152, and there N t mod 31 is 5 resp. 7.  So no
numbers meet all the conditions (nothing is vacuous from the sizes: the 91 values
of t do satisfy the first conditions and a cube-residue computation rules them out).
-/

namespace Aux

def N (t : ℕ) : ℕ := t ^ 2 * (38416 - t ^ 2) ^ 2 + 5488 * (38416 + 7 * t ^ 2) ^ 2

lemma cube13 (x : ℕ) :
    x ^ 3 % 13 = 0 ∨
      x ^ 3 % 13 = 1 ∨
      x ^ 3 % 13 = 5 ∨
      x ^ 3 % 13 = 8 ∨
      x ^ 3 % 13 = 12 := by
  rw [Nat.pow_mod]
  have hx : x % 13 < 13 := Nat.mod_lt _ (by norm_num)
  interval_cases h : x % 13 <;> decide

lemma cube9 (x : ℕ) :
    x ^ 3 % 9 = 0 ∨
      x ^ 3 % 9 = 1 ∨
      x ^ 3 % 9 = 8 := by
  rw [Nat.pow_mod]
  have hx : x % 9 < 9 := Nat.mod_lt _ (by norm_num)
  interval_cases h : x % 9 <;> decide

lemma cube31 (x : ℕ) :
    x ^ 3 % 31 = 0 ∨
      x ^ 3 % 31 = 1 ∨
      x ^ 3 % 31 = 2 ∨
      x ^ 3 % 31 = 4 ∨
      x ^ 3 % 31 = 8 ∨
      x ^ 3 % 31 = 15 ∨
      x ^ 3 % 31 = 16 ∨
      x ^ 3 % 31 = 23 ∨
      x ^ 3 % 31 = 27 ∨
      x ^ 3 % 31 = 29 ∨
      x ^ 3 % 31 = 30 := by
  rw [Nat.pow_mod]
  have hx : x % 31 < 31 := Nat.mod_lt _ (by norm_num)
  interval_cases h : x % 31 <;> decide

end Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro u v a b hlo hhi hv0 hvL hcop h7u h7v ha0 hb337 hbodd hb14 hcopab hcoua hcova h7b hq
    hup hdown hsum heq hpar h3 h49 hmain
  -- a = 2
  have hA1 : 300 < 49 * a ^ 3 := by omega
  have hA2 : 49 * a ^ 3 < 900 := by omega
  have ha_le : a ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ a := by omega
    have hp : (3:ℕ) ^ 3 ≤ a ^ 3 := by gcongr
    omega
  have ha2 : a = 2 := by
    have h1 : 1 ≤ a := by omega
    interval_cases a
    · omega
    · rfl
  have hsum392 : u + v = 392 := by
    rw [ha2] at hsum
    norm_num at hsum
    exact hsum
  -- t = u - 196, so u = t + 196 and v = 196 - t
  set t : ℕ := u - 196 with htdef
  have huN : u = t + 196 := by omega
  have hvN : v = 196 - t := by omega
  have ht_lo : 105 ≤ t := by omega
  have ht_hi : t ≤ 195 := by omega
  -- the equation becomes b^3 = N t
  have huZ : (u : ℤ) = (t : ℤ) + 196 := by
    rw [huN]; push_cast; ring
  have hvZ : (v : ℤ) = 196 - (t : ℤ) := by
    have hle : t ≤ 196 := by omega
    rw [hvN, Nat.cast_sub hle]
    rfl
  have haZ : (a : ℤ) = 2 := by rw [ha2]; norm_num
  have hNcast : (Aux.N t : ℤ) =
      (t : ℤ) ^ 2 * (38416 - (t : ℤ) ^ 2) ^ 2 + 5488 * (38416 + 7 * (t : ℤ) ^ 2) ^ 2 := by
    have ht2 : t ^ 2 ≤ 38416 := by nlinarith
    simp only [Aux.N, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub ht2]
  have hZ : (b : ℤ) ^ 3 =
      (t : ℤ) ^ 2 * (38416 - (t : ℤ) ^ 2) ^ 2 + 5488 * (38416 + 7 * (t : ℤ) ^ 2) ^ 2 := by
    have h4 : (4 : ℤ) * (b : ℤ) ^ 3 =
        4 * ((t : ℤ) ^ 2 * (38416 - (t : ℤ) ^ 2) ^ 2 +
          5488 * (38416 + 7 * (t : ℤ) ^ 2) ^ 2) := by
      rw [heq, haZ, huZ, hvZ]
      ring
    linarith
  have hb : b ^ 3 = Aux.N t := by
    have hcast : ((b ^ 3 : ℕ) : ℤ) = (Aux.N t : ℤ) := by
      push_cast
      rw [hZ, hNcast]
    exact_mod_cast hcast
  -- finite part: no t in [105, 195] makes N t a cube
  exfalso
  have hc13 := Aux.cube13 b
  have hc9 := Aux.cube9 b
  have hc31 := Aux.cube31 b
  interval_cases t <;>
    first
    | (have h := congrArg (fun y : ℕ => y % 13) hb
       norm_num [Aux.N] at h
       rcases hc13 with h0|h1|h5|h8|h12 <;> omega)
    | (have h := congrArg (fun y : ℕ => y % 9) hb
       norm_num [Aux.N] at h
       rcases hc9 with h0|h1|h8 <;> omega)
    | (have h := congrArg (fun y : ℕ => y % 31) hb
       norm_num [Aux.N] at h
       rcases hc31 with h0|h1|h2|h4|h8|h15|h16|h23|h27|h29|h30 <;> omega)
