import OMAStatements.S_mo_203850_c2
import Mathlib

open Finset OMA.S_mo_203850_c2

namespace QuadSplit

private def f (p : ℤ × ℤ) : ℤ × ℤ := (-(p.1 + p.2), p.1 * p.2)

private lemma factor (b c m : ℤ) (h : b ^ 2 - 4 * c = m ^ 2) :
    ∃ r s : ℤ, -(r + s) = b ∧ r * s = c := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' b <;> obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
  · exact ⟨j - k, -(k + j), by ring, by nlinarith⟩
  · exfalso
    have e : (2 : ℤ) * (2 * k ^ 2 - 2 * j ^ 2 - 2 * j - 2 * c) = 1 := by linarith
    generalize 2 * k ^ 2 - 2 * j ^ 2 - 2 * j - 2 * c = X at e; omega
  · exfalso
    have e : (2 : ℤ) * (2 * k ^ 2 + 2 * k - 2 * j ^ 2 - 2 * c) = -1 := by linarith
    generalize 2 * k ^ 2 + 2 * k - 2 * j ^ 2 - 2 * c = X at e; omega
  · exact ⟨j - k, -(k + j + 1), by ring, by nlinarith⟩

private lemma cover (N : ℕ) :
    S N ⊆ (Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N) ×ˢ Icc (-(2 * N : ℤ)) (2 * N)).image f := by
  intro p hp
  simp only [S, mem_filter, mem_product, mem_Icc] at hp
  obtain ⟨⟨⟨hb1, hb2⟩, hc1, hc2⟩, m, hm⟩ := hp
  obtain ⟨r, s, hb, hc⟩ := factor _ _ _ hm
  have hK : (N : ℤ) < ((Nat.sqrt N : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have hKN : (Nat.sqrt N : ℤ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
  have hcabs : |r| * |s| ≤ N := by rw [← abs_mul, hc]; exact abs_le.mpr ⟨hc1, hc2⟩
  have hsmall : |r| ≤ Nat.sqrt N ∨ |s| ≤ Nat.sqrt N := by
    by_contra hh
    push Not at hh
    nlinarith [abs_nonneg r, abs_nonneg s]
  have hbabs : |r + s| ≤ N := by rw [abs_le]; constructor <;> linarith
  simp only [mem_image, mem_product, mem_Icc, Prod.exists]
  rcases hsmall with h | h
  · refine ⟨r, s, ⟨abs_le.mp h, ?_⟩, ?_⟩
    · have := abs_le.mp h; have := abs_le.mp hbabs; constructor <;> linarith
    · simp [f, hb, hc]
  · refine ⟨s, r, ⟨abs_le.mp h, ?_⟩, ?_⟩
    · have := abs_le.mp h; have := abs_le.mp hbabs; constructor <;> linarith
    · simp only [f]; rw [add_comm, mul_comm, hb, hc]

private lemma upper (N : ℕ) : (S N).card ≤ (2 * Nat.sqrt N + 1) * (4 * N + 1) := by
  refine (card_le_card (cover N)).trans (card_image_le.trans ?_)
  rw [card_product, Int.card_Icc, Int.card_Icc]
  apply le_of_eq
  have e1 : ((Nat.sqrt N : ℤ) + 1 - -(Nat.sqrt N : ℤ)).toNat = 2 * Nat.sqrt N + 1 := by omega
  have e2 : ((2 * N : ℤ) + 1 - -(2 * N : ℤ)).toNat = 4 * N + 1 := by omega
  rw [e1, e2]

private lemma lower (N : ℕ) : 2 * N + 1 ≤ (S N).card := by
  have hsub : (Icc (-(N : ℤ)) N).image (fun b => (b, (0 : ℤ))) ⊆ S N := by
    intro p hp
    simp only [mem_image, mem_Icc] at hp
    obtain ⟨b, ⟨h1, h2⟩, rfl⟩ := hp
    simp only [S, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨h1, h2⟩, by omega, by omega⟩, b, by ring⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Int.card_Icc] at this
  omega

end QuadSplit

open QuadSplit in
theorem OMA.solution : type_of% @OMA.S_mo_203850_c2.main := by
  refine ⟨fun N => ⟨lower N, upper N⟩, ?_⟩
  have hlim : Filter.Tendsto (fun N : ℕ => 15 * (N : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul 15
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall fun N => by positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hup : ((S N).card : ℝ) ≤ (2 * Real.sqrt N + 1) * (4 * N + 1) := by
      have h1 : ((S N).card : ℝ) ≤ ((2 * Nat.sqrt N + 1) * (4 * N + 1) : ℕ) := by
        exact_mod_cast upper N
      push_cast at h1
      have := Real.nat_sqrt_le_real_sqrt (a := N)
      nlinarith
    have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN'
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
    have hrp : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    rw [hrp, div_le_iff₀ (by positivity)]
    have hpos : 0 < Real.sqrt N := by linarith
    have : 15 * (Real.sqrt N)⁻¹ * (N : ℝ) ^ 2 = 15 * Real.sqrt N * N := by
      field_simp
      nlinarith
    rw [this]
    nlinarith
