import OMAStatements.S_arxiv_2002_03615_c2
import Mathlib

namespace OMA.P_arxiv_2002_03615_c2

open OMA.S_arxiv_2002_03615_c2

/-- A fixed point of a Möbius map with nonzero determinant. -/
theorem exists_fixed (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    ∃ p : OnePoint ℂ, mob a b c d p = p := by
  by_cases hc : c = 0
  · refine ⟨OnePoint.infty, ?_⟩
    simp [mob, hc]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim c (d - a) (-b))
    obtain ⟨z, hz⟩ := exists_quadratic_eq_zero hc ⟨s, hs⟩
    have hden : c * z + d ≠ 0 := by
      intro h0
      have h1 : a * z + b = 0 := by linear_combination z * h0 - hz
      apply hdet
      have hd : d = -(c * z) := by linear_combination h0
      have hb : b = -(a * z) := by linear_combination h1
      rw [hd, hb]; ring
    refine ⟨(z : OnePoint ℂ), ?_⟩
    simp only [mob, hden, if_false]
    congr 1
    rw [div_eq_iff hden]
    linear_combination -hz

theorem iterate_fixed {α : Type*} (f : α → α) (p : α) (hp : f p = p) (n : ℕ) :
    f^[n] p = p := Function.iterate_fixed hp n

theorem not_dense_singleton (p : OnePoint ℂ) : ¬ Dense ({p} : Set (OnePoint ℂ)) := by
  intro h
  have hcl : closure ({p} : Set (OnePoint ℂ)) = {p} := closure_singleton
  have huniv : ({p} : Set (OnePoint ℂ)) = Set.univ := by
    rw [← hcl]; exact h.closure_eq
  obtain ⟨q, hq⟩ : ∃ q : OnePoint ℂ, q ≠ p := by
    by_cases hp : p = OnePoint.infty
    · exact ⟨((0 : ℂ) : OnePoint ℂ), by rw [hp]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => hp h.symm⟩
  have : q ∈ ({p} : Set (OnePoint ℂ)) := by rw [huniv]; trivial
  exact hq this

end OMA.P_arxiv_2002_03615_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615_c2.main := by
  intro a b c d hdet
  obtain ⟨p, hp⟩ := OMA.P_arxiv_2002_03615_c2.exists_fixed a b c d hdet
  refine ⟨p, hp, ?_⟩
  have hrange : (Set.range fun n : ℕ => (OMA.S_arxiv_2002_03615_c2.mob a b c d)^[n] p) = {p} := by
    ext q
    constructor
    · rintro ⟨n, rfl⟩
      exact OMA.P_arxiv_2002_03615_c2.iterate_fixed _ p hp n
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      exact ⟨0, by simp [hq]⟩
  rw [hrange]
  exact OMA.P_arxiv_2002_03615_c2.not_dense_singleton p
