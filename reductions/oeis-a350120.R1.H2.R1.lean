import OMAReductions.R_oeis_a350120_R1

-- Reduction oeis-a350120.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A350120
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e01f58d14bfbd8b570a07085c3bec8426ea7856d/reductions/oeis-a350120.R1.lean

/-!
For F(x) = 3x(x+1)+1, write the classes of exact divisibility
using maximal roots and nonzero last digits. The choices are
two complementary roots times six digits at 7, and two times
twelve at 13. The final prime-value question thus only needs
288 progressions per exponent, with no exact valuation tests.
-/

namespace OMA.R_oeis_a350120_R1_H2_R1

/-- A root at the next precision, chosen in the fundamental interval. -/
def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∃ u : ℕ, u < 7 ^ (a + 1) ∧
    7 ^ (a + 1) ∣ 3 * u * (u + 1) + 1

/-- Every lower-precision root is congruent to one of a complementary
pair. The difference F(r)-F(u) is 3(r-u)(r+u+1). -/
def H2 : Prop :=
  ∀ p e r u : ℕ, (p = 7 ∨ p = 13) → 0 < e → u < p ^ (e + 1) →
    p ^ (e + 1) ∣ 3 * u * (u + 1) + 1 → p ^ e ∣ 3 * r * (r + 1) + 1 →
    r ≡ u [MOD p ^ e] ∨ r ≡ (p ^ (e + 1) - 1 - u) [MOD p ^ e]

/-- A congruence which fails at the next precision has a nonzero digit. -/
def H3 : Prop :=
  ∀ d p x y : ℕ, 0 < p → x ≡ y [MOD d] → ¬ x ≡ y [MOD d * p] →
    ∃ t : ℕ, 0 < t ∧ t < p ∧ x ≡ y + d * t [MOD d * p]

/-- Prime values on the resulting explicit list of progressions. -/
def H4 : Prop :=
  ∀ a u : ℕ, 5 ≤ a → u < 7 ^ (a + 1) → 7 ^ (a + 1) ∣ 3 * u * (u + 1) + 1 →
    ∀ v w i j : ℕ, (v = u ∨ v = 7 ^ (a + 1) - 1 - u) → (w = 7 ∨ w = 161) →
      0 < i → i < 7 → 0 < j → j < 13 →
      ∃ k : ℕ, 0 < k ∧ k ≡ v + 7 ^ a * i [MOD 7 ^ (a + 1)] ∧
        k ≡ w + 13 * j [MOD 169] ∧ ((3 * k * (k + 1) + 1) / (7 ^ a * 13)).Prime

private theorem reflect {M u : ℕ} (hu : u < M) (h : M ∣ 3 * u * (u + 1) + 1) :
    M ∣ 3 * (M - 1 - u) * (M - 1 - u + 1) + 1 := by
  let v := M - 1 - u
  have hv : v + u + 1 = M := by unfold v; omega
  have eq : 3 * v * (v + 1) + 1 + 3 * u * M =
      3 * u * (u + 1) + 1 + 3 * v * M := by
    conv_lhs => arg 2; rw [← hv]
    conv_rhs => arg 2; rw [← hv]
    ring
  have hd := Nat.dvd_add h (dvd_mul_left M (3 * v))
  rw [← eq] at hd
  exact (Nat.dvd_add_iff_left (dvd_mul_left M (3 * u))).mpr hd

private theorem distinct {M x y : ℕ} (hx : ¬ M ∣ 3 * x * (x + 1) + 1)
    (hy : M ∣ 3 * y * (y + 1) + 1) : ¬ x ≡ y [MOD M] := by
  intro h
  have he := (((Nat.ModEq.refl 3).mul h).mul (h.add (Nat.ModEq.refl 1))).add
    (Nat.ModEq.refl 1)
  exact hx (Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hy)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a350120_R1.H2 := by
  intro root pair digit values a ha r _ h7 h7' h13 h13'
  obtain ⟨u, hu, hroot⟩ := root a ha
  have base : ∃ v : ℕ, (v = u ∨ v = 7 ^ (a + 1) - 1 - u) ∧
      r ≡ v [MOD 7 ^ a] ∧ 7 ^ (a + 1) ∣ 3 * v * (v + 1) + 1 := by
    rcases pair 7 a r u (Or.inl rfl) (by omega) hu hroot h7 with h | h
    · exact ⟨u, Or.inl rfl, h, hroot⟩
    · exact ⟨_, Or.inr rfl, h, reflect hu hroot⟩
  obtain ⟨v, hv, hv₀, hv₁⟩ := base
  have other : ∃ w : ℕ, (w = 7 ∨ w = 161) ∧
      r ≡ w [MOD 13] ∧ 169 ∣ 3 * w * (w + 1) + 1 := by
    rcases pair 13 1 r 7 (Or.inr rfl) (by decide) (by decide) (by decide) h13 with h | h
    · exact ⟨7, Or.inl rfl, h, by decide⟩
    · exact ⟨161, Or.inr rfl, h, by decide⟩
  obtain ⟨w, hw, hw₀, hw₁⟩ := other
  obtain ⟨i, hi, hi', hit⟩ := digit (7 ^ a) 7 r v (by decide) hv₀ (distinct h7' hv₁)
  obtain ⟨j, hj, hj', hjt⟩ := digit 13 13 r w (by decide) hw₀ (distinct h13' hw₁)
  obtain ⟨k, hk, hk₇, hk₁₃, hp⟩ := values a u ha hu hroot v w i j hv hw hi hi' hj hj'
  have cop : Nat.Coprime (7 ^ (a + 1)) 169 :=
    (by decide : Nat.Coprime 7 169).pow_left _
  exact ⟨k, hk, (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨hk₇.trans hit.symm, hk₁₃.trans hjt.symm⟩, hp⟩

end OMA.R_oeis_a350120_R1_H2_R1
