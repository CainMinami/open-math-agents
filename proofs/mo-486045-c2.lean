import OMAStatements.S_mo_486045_c2
open OMA.S_mo_486045_c2 Filter Finset
open scoped Topology ComplexConjugate

namespace SignedSquares
noncomputable section
open Classical

def splitBlock (k : ℕ) : Prop :=
  ∃ j : ℕ, 4^(2*j) ≤ k ∧ k < 4^(2*j+1)

def b (k : ℕ) : ℤ :=
  if splitBlock k then -((k : ℤ) + 1)^2 else ((k : ℤ) + 1)^2

def a (k : ℕ) : Fin 2 → ℤ := ![b k, 0]
def S : Fin 2 → Set ℤ := ![Set.range b, {0}]

lemma magnitude (k : ℕ) : |b k| = ((k : ℤ) + 1)^2 := by
  unfold b
  split <;> simp [abs_of_nonneg (sq_nonneg (_ : ℤ))]

lemma inj : Function.Injective a := by
  intro i j h
  have e : |b i| = |b j| := congrArg (fun f : Fin 2 → ℤ => |f 0|) h
  rw [magnitude, magnitude] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h' | h' <;> omega

lemma box (N : ℕ) : family S (N^2) = (range N).image a := by
  ext f
  simp only [family, Fintype.mem_piFinset, mem_filter, mem_Icc, mem_image, mem_range,
    Nat.cast_pow]
  constructor
  · intro hf
    obtain ⟨k, hk⟩ : f 0 ∈ Set.range b := (hf 0).2
    have h1 : f 1 = 0 := (hf 1).2
    have e := abs_le.mpr (hf 0).1
    rw [← hk, magnitude] at e
    refine ⟨k, ?_, ?_⟩
    · by_contra! hn
      have : (N : ℤ) ≤ k := by exact_mod_cast hn
      nlinarith
    · funext i
      fin_cases i
      · exact hk
      · exact h1.symm
  · rintro ⟨k, hk, rfl⟩ i
    fin_cases i
    · refine ⟨abs_le.mp ?_, show b k ∈ Set.range b from ⟨k, rfl⟩⟩
      change |b k| ≤ (N : ℤ)^2
      rw [magnitude]
      have : (k : ℤ) + 1 ≤ N := by omega
      nlinarith
    · simp [S, a]

lemma omitted (k : ℕ) : ¬ hasFullCycle (a k) ↔ splitBlock k := by
  constructor
  · intro hn
    by_contra h
    apply hn
    let w : ℂ := ((k : ℂ) + 1) * Complex.I
    have hw : w ≠ 0 := by
      have hp : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      exact mul_ne_zero hp Complex.I_ne_zero
    have hw' : w ≠ -w := by
      intro he
      apply hw
      linear_combination he / 2
    have he : w^2 = -((k : ℂ) + 1)^2 := by
      unfold w
      rw [mul_pow, Complex.I_sq, mul_neg_one]
    refine ⟨starRingAut, ![w, -w], ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [hw', Ne.symm hw'] at hij ⊢
    · intro j
      fin_cases j <;> simp [Fin.sum_univ_two, a, b, h, he]
    · intro j
      have hc : starRingAut w = -w := by
        change conj w = -w
        simp [w]
      fin_cases j
      · exact hc
      · change starRingAut (-w) = w
        rw [map_neg, hc, neg_neg]
  · rintro h ⟨σ, z, hz, roots, cyc⟩
    have e := roots 0
    simp [Fin.sum_univ_two, a, b, h] at e
    have eq : z 0 ^ 2 = ((k : ℂ) + 1)^2 := by linear_combination e
    have fixed : σ (z 0) = z 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with r | r <;> simp [r]
    have step : σ (z 0) = z 1 := cyc 0
    exact (by decide : (0 : Fin 2) ≠ 1) (hz (fixed.symm.trans step))

def count (N : ℕ) := ((range N).filter splitBlock).card

lemma value (N : ℕ) : ratio S (N^2) = (count N : ℝ) / N := by
  unfold ratio
  rw [box]
  simp only [filter_image, card_image_of_injective _ inj, card_range, omitted, count]

lemma bounds (j : ℕ) :
    3 / 4 ≤ ratio S ((4^(2*j+1))^2) ∧
    ratio S ((4^(2*j+2))^2) ≤ 1 / 4 := by
  let M := 4^(2*j)
  let N := 4^(2*j+1)
  let P := 4^(2*j+2)
  have e : N = M * 4 := pow_succ _ _
  have d : P = N * 4 := pow_succ _ _
  have lo : N - M ≤ count N := by
    rw [← Nat.card_Ico]
    apply card_le_card
    intro k hk
    obtain ⟨hm, hn⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr hn, j, hm, hn⟩
  have hi : count P ≤ N := by
    apply le_trans _ (card_range N).le
    apply card_le_card
    intro k hk
    obtain ⟨hp, i, h1, h2⟩ := mem_filter.mp hk
    rw [mem_range] at hp ⊢
    rcases le_or_gt i j with hij | hij
    · exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    · have : P ≤ 4^(2*i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [value, value]
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  have hp : 0 < (P : ℝ) := by unfold P; positivity
  constructor
  · apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hn).mpr
    exact_mod_cast (show 3 * N ≤ count N * 4 by omega)
  · apply (div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast (show count P * 4 ≤ 1 * P by omega)

end
end SignedSquares

open SignedSquares

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486045_c2.main) := by
  intro h
  obtain ⟨L, hL⟩ := h 2 (by decide) S (by
    intro i
    exact ⟨a 0 i, by fin_cases i; exact Set.mem_range_self 0; exact Set.mem_singleton 0⟩)
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    (hL.eventually (Ioo_mem_nhds (show L - 1/4 < L by linarith)
      (show L < L + 1/4 by linarith)))
  have large (r : ℕ) : j ≤ (4^(2*j+r))^2 := by
    rw [← pow_mul]
    exact le_trans (Nat.lt_pow_self (by decide : 1 < 4)).le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ := (hj _ (large 1)).2
  have h₂ := (hj _ (large 2)).1
  obtain ⟨hu, hv⟩ := bounds j
  linarith

