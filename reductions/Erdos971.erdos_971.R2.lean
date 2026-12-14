import FormalConjectures.ErdosProblems.«971»

/-!
# Even-Modulus vs Odd-Modulus Split of Erdos Problem 971

Splits the density lower bound on residue classes with large least primes modulo `d`
into even moduli `d` and odd moduli `d`, combining the threshold constants via `min`
and proving filter-cardinality monotonicity in `c`.
-/

namespace OMA.R_Erdos971_erdos_971_R2

open Filter Finset Real Erdos971

/-- Large least congruent primes for even moduli `d`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d : ℕ in atTop, Even d →
    C * (d.totient : ℝ) ≤
      #{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > (1 + c) * d.totient * log d}

/-- Large least congruent primes for odd moduli `d`. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d : ℕ in atTop, Odd d →
    C * (d.totient : ℝ) ≤
      #{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > (1 + c) * d.totient * log d}

private lemma card_mono_of_le {c c' : ℝ} {d : ℕ} (hcc' : c ≤ c') (hd : 1 ≤ d) :
    (#{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > (1 + c') * d.totient * log d} : ℝ) ≤
      (#{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > (1 + c) * d.totient * log d} : ℝ) := by
  exact_mod_cast Finset.card_le_card (by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ha.2.1, ?_⟩
    have hlog : 0 ≤ log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hphi : 0 ≤ (d.totient : ℝ) := Nat.cast_nonneg _
    have hle : (1 + c) * (d.totient : ℝ) * log (d : ℝ) ≤
        (1 + c') * (d.totient : ℝ) * log (d : ℝ) := by
      have h1 : (1 + c) * (d.totient : ℝ) ≤ (1 + c') * (d.totient : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hphi
      exact mul_le_mul_of_nonneg_right h1 hlog
    linarith [ha.2.2])

theorem main : H1 → H2 → type_of% @Erdos971.erdos_971 := by
  intro h1 h2
  rcases h1 with ⟨c₁, hc₁, C₁, hC₁, hev⟩
  rcases h2 with ⟨c₂, hc₂, C₂, hC₂, hodd⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, min C₁ C₂, lt_min hC₁ hC₂, ?_⟩
  filter_upwards [hev, hodd, eventually_ge_atTop 1] with d hd1 hd2 hd_ge
  rcases Nat.even_or_odd d with he | ho
  · calc min C₁ C₂ * (d.totient : ℝ)
        ≤ C₁ * (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ _ := hd1 he
      _ ≤ _ := card_mono_of_le (min_le_left c₁ c₂) hd_ge
  · calc min C₁ C₂ * (d.totient : ℝ)
        ≤ C₂ * (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ _ := hd2 ho
      _ ≤ _ := card_mono_of_le (min_le_right c₁ c₂) hd_ge

end OMA.R_Erdos971_erdos_971_R2
