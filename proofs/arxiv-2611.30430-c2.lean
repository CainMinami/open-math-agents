import OMAStatements.S_arxiv_2611_30430_c2
import Mathlib

namespace Lane2PerfectC2

open OMA.S_arxiv_2611_30430_c2

theorem even_of_rel (a b c m : ℤ) (h : 4 * m ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) : Even a := by
  have h2 : a ^ 2 = 2 * (b ^ 2 + c ^ 2 - 2 * m ^ 2) := by linarith
  have he : Even (a ^ 2) := ⟨b ^ 2 + c ^ 2 - 2 * m ^ 2, by rw [h2]; ring⟩
  exact (Int.even_pow.1 he).1

theorem heron_expand (x y z : ℤ) :
    heronQ x y z = 2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2
      - x ^ 4 - y ^ 4 - z ^ 4 := by
  unfold heronQ; ring

theorem edition_thm : ∀ a b c ma mb mc : ℤ,
    4 * ma ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 →
    4 * mb ^ 2 = 2 * a ^ 2 + 2 * c ^ 2 - b ^ 2 →
    4 * mc ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 →
    (Even a ∧ Even b ∧ Even c) ∧
    (2 * (2 * mb) ^ 2 + 2 * (2 * mc) ^ 2 - (2 * ma) ^ 2 = (3 * a) ^ 2 ∧
      2 * (2 * ma) ^ 2 + 2 * (2 * mc) ^ 2 - (2 * mb) ^ 2 = (3 * b) ^ 2 ∧
      2 * (2 * ma) ^ 2 + 2 * (2 * mb) ^ 2 - (2 * mc) ^ 2 = (3 * c) ^ 2) ∧
    heronQ (2 * ma) (2 * mb) (2 * mc) = 9 * heronQ a b c := by
  intro a b c ma mb mc ha hb hc
  refine ⟨⟨even_of_rel a b c ma ha, even_of_rel b a c mb hb, even_of_rel c a b mc hc⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · linear_combination 2 * hb + 2 * hc - ha
  · linear_combination 2 * ha + 2 * hc - hb
  · linear_combination 2 * ha + 2 * hb - hc
  · rw [heron_expand, heron_expand]
    have e1 : (2 * ma) ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 := by linear_combination ha
    have e2 : (2 * mb) ^ 2 = 2 * a ^ 2 + 2 * c ^ 2 - b ^ 2 := by linear_combination hb
    have e3 : (2 * mc) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 := by linear_combination hc
    have f1 : (2 * ma) ^ 4 = ((2 * ma) ^ 2) ^ 2 := by ring
    have f2 : (2 * mb) ^ 4 = ((2 * mb) ^ 2) ^ 2 := by ring
    have f3 : (2 * mc) ^ 4 = ((2 * mc) ^ 2) ^ 2 := by ring
    rw [f1, f2, f3, e1, e2, e3]
    ring

end Lane2PerfectC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30430_c2.main := Lane2PerfectC2.edition_thm
