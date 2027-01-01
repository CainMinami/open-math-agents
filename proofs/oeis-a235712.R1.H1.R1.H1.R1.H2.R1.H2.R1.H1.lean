import OMAReductions.R_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @parton69
-- Source: Zhi-Wei Sun, https://oeis.org/A235712 and arXiv:1405.0290, Conjecture 2.4.
-- Credit: @keiichisince1986-bot (statement), @loopstudioapp (initial split),
-- @survexman and @Alewawa (reflection), @walterreade (interval split).
-- Credit: @jmillertasirio for the finite prime enumeration idea on a sibling.
-- Background on the root problem: @perturbedmuffin, notes #1817292, #2069635, #2091983.

-- The reflected side alone suffices throughout this progression, independently
-- of the three square tests and of the primality of q - 6. The reflected prime
-- can always be taken within 28 of q. We index the progression before testing
-- primality, then certify both the prime and the positive symbol in each case.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem short_reflection (q : ℕ) (lo : 600 < q) (hi : q ≤ 1200)
    (res : q % 5 = 1) (hp : q.Prime) :
    ∃ a : ℕ, Odd a ∧ a ≤ 27 ∧ (q - 1 - a).Prime ∧ jacobiSym (2 ^ a + 1) q = 1 := by
  have classify : ∀ i : Fin 120, let n := 601 + 5 * i.val; Nat.Prime n →
      n = 601 ∨ n = 631 ∨ n = 641 ∨ n = 661 ∨ n = 691 ∨ n = 701 ∨
      n = 751 ∨ n = 761 ∨ n = 811 ∨ n = 821 ∨ n = 881 ∨ n = 911 ∨
      n = 941 ∨ n = 971 ∨ n = 991 ∨ n = 1021 ∨ n = 1031 ∨ n = 1051 ∨
      n = 1061 ∨ n = 1091 ∨ n = 1151 ∨ n = 1171 ∨ n = 1181 := by
    decide +kernel
  have index : ∃ i : Fin 120, 601 + 5 * i.val = q := by
    refine ⟨⟨(q - 601) / 5, by omega⟩, ?_⟩
    change 601 + 5 * ((q - 601) / 5) = q
    omega
  obtain ⟨i, hiq⟩ := index
  have h : Nat.Prime (601 + 5 * i.val) →
      601 + 5 * i.val = 601 ∨ 601 + 5 * i.val = 631 ∨ 601 + 5 * i.val = 641 ∨ 601 + 5 * i.val = 661 ∨ 601 + 5 * i.val = 691 ∨ 601 + 5 * i.val = 701 ∨
      601 + 5 * i.val = 751 ∨ 601 + 5 * i.val = 761 ∨ 601 + 5 * i.val = 811 ∨ 601 + 5 * i.val = 821 ∨ 601 + 5 * i.val = 881 ∨ 601 + 5 * i.val = 911 ∨
      601 + 5 * i.val = 941 ∨ 601 + 5 * i.val = 971 ∨ 601 + 5 * i.val = 991 ∨ 601 + 5 * i.val = 1021 ∨ 601 + 5 * i.val = 1031 ∨ 601 + 5 * i.val = 1051 ∨
      601 + 5 * i.val = 1061 ∨ 601 + 5 * i.val = 1091 ∨ 601 + 5 * i.val = 1151 ∨ 601 + 5 * i.val = 1171 ∨ 601 + 5 * i.val = 1181 := classify i
  rw [hiq] at h
  rcases h hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨21, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨27, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨27, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, by decide, by decide, by decide, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q lo hi hp _ res _ _ _ _
  obtain ⟨a, ha, hle, hprime, hsign⟩ := short_reflection q lo hi res hp
  exact ⟨a, ha, by omega, Or.inr ⟨hprime, hsign⟩⟩
