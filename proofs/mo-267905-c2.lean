import OMAStatements.S_mo_267905_c2
import Mathlib

namespace CubeC2
open scoped Pointwise
open Finset OMA.S_mo_267905_c2

lemma mem_nsmul_Ico (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ∀ m : ℤ, 0 ≤ m → m ≤ k * ((N : ℤ) - 1) → m ∈ k • Ico (0 : ℤ) N := by
  induction k with
  | zero =>
    intro m h0 h1
    have : m = 0 := by simp at h1; omega
    simp [this]
  | succ k ih =>
    intro m h0 h1
    have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    have hk : (0 : ℤ) ≤ k * ((N : ℤ) - 1) := by
      apply mul_nonneg <;> omega
    push_cast at h1
    rw [succ_nsmul]
    by_cases h : m ≤ k * ((N : ℤ) - 1)
    · exact mem_add.2 ⟨m, ih m h0 h, 0, by simp; omega, by simp⟩
    · exact mem_add.2 ⟨k * ((N : ℤ) - 1), ih _ hk le_rfl, m - k * ((N : ℤ) - 1),
        by rw [mem_Ico]; constructor <;> nlinarith, by ring⟩

lemma fin_sum (d : ℕ) (S : Finset (Fin d)) :
    ∑ i ∈ S, (2 : ℤ) ^ (i : ℕ) = ((∑ j ∈ S.map Fin.valEmbedding, 2 ^ j : ℕ) : ℤ) := by
  simp

end CubeC2

open scoped Pointwise in
open Finset OMA.S_mo_267905_c2 CubeC2 in
theorem OMA.solution : type_of% @OMA.S_mo_267905_c2.main := by
  intro k hk
  refine ⟨?_, ?_⟩
  · intro G _ _ A K hA hK d a₀ a hsub
    have hpos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
    have h1 := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A k k
    have h2 : (#(k • A - k • A) : ℝ) ≤ ((#(A + A) : ℝ) / #A) ^ (k + k) * #A := by
      have h1' := (NNRat.cast_le (K := ℝ)).2 h1
      push_cast at h1'
      exact h1'
    have h3 : (#(A + A) : ℝ) / #A ≤ K := by rwa [div_le_iff₀ hpos]
    have h4 : (#(cube a₀ a) : ℝ) ≤ #(k • A - k • A) := by exact_mod_cast card_le_card hsub
    have h5 : ((#(A + A) : ℝ) / #A) ^ (k + k) ≤ K ^ (k + k) :=
      pow_le_pow_left₀ (by positivity) h3 _
    have h6 : (#(cube a₀ a) : ℝ) ≤ K ^ (2 * k) * #A := by
      rw [two_mul]
      exact h4.trans (h2.trans (mul_le_mul_of_nonneg_right h5 hpos.le))
    exact ⟨h6, fun h => by rw [h] at h6; exact_mod_cast h6⟩
  · intro N hN
    have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    refine ⟨?_, ?_⟩
    · have : Ico (0 : ℤ) N + Ico (0 : ℤ) N ⊆ Ico (0 : ℤ) (2 * N) := by
        intro x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
        rw [mem_Ico] at *
        omega
      refine (card_le_card this).trans ?_
      simp
    · intro d hd
      have hd' : (2 : ℤ) ^ d ≤ 2 * k * ((N : ℤ) - 1) + 1 := by
        have : ((2 ^ d : ℕ) : ℤ) ≤ ((2 * k * (N - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hd
        push_cast [Nat.cast_sub hN] at this
        exact this
      refine ⟨-(k * ((N : ℤ) - 1)), fun i => 2 ^ (i : ℕ), ?_, ?_⟩
      · intro x hx
        obtain ⟨S, -, rfl⟩ := mem_image.1 hx
        simp only [fin_sum]
        have hlt : ∑ j ∈ S.map Fin.valEmbedding, 2 ^ j < 2 ^ d :=
          Nat.geomSum_lt le_rfl (by
            intro j hj
            obtain ⟨i, -, rfl⟩ := mem_map.1 hj
            exact i.2)
        generalize ∑ j ∈ S.map Fin.valEmbedding, 2 ^ j = s at hlt
        have hlt' : (s : ℤ) < 2 ^ d := by exact_mod_cast hlt
        have hs0 : (0 : ℤ) ≤ s := by positivity
        have hz : (0 : ℤ) ∈ k • Ico (0 : ℤ) N :=
          mem_nsmul_Ico N hN k 0 le_rfl (mul_nonneg (by positivity) (by omega))
        by_cases h : 0 ≤ -(k * ((N : ℤ) - 1)) + (s : ℤ)
        · exact mem_sub.2 ⟨_, mem_nsmul_Ico N hN k _ h (by nlinarith), 0, hz, by simp⟩
        · exact mem_sub.2 ⟨0, hz, _, mem_nsmul_Ico N hN k (-(-(k * ((N : ℤ) - 1)) + (s : ℤ)))
            (by linarith) (by linarith), by ring⟩
      · unfold cube
        rw [card_image_of_injective]
        · simp
        · intro S T h
          simp only [fin_sum, add_right_inj, Nat.cast_inj] at h
          exact map_injective _ (Finset.geomSum_injective le_rfl h)
