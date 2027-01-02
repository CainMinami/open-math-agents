import OMAStatements.S_mo_259177_c2
import Mathlib

namespace MO259177C2

open Polynomial

noncomputable def P {p : ℕ} (T : Finset (Fin p)) : ℚ[X] := ∑ i ∈ T, X ^ i.val

lemma aeval_P {p : ℕ} (z : ℂ) (T : Finset (Fin p)) :
    aeval z (P T) = ∑ i ∈ T, z ^ i.val := by
  simp [P, map_sum]

lemma P_ne_zero {p : ℕ} (T : Finset (Fin p)) (hT : T.Nonempty) : P T ≠ 0 := by
  intro h
  have : (P T).eval 1 = (T.card : ℚ) := by simp [P, eval_finsetSum]
  rw [h, eval_zero] at this
  have hc : (T.card : ℚ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  exact hc this.symm

lemma deg_P {p : ℕ} (hp : 2 ≤ p) (T : Finset (Fin p)) (hT : (⟨p - 1, by omega⟩ : Fin p) ∉ T) :
    (P T).natDegree ≤ p - 2 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [natDegree_X_pow]
  have h1 := i.isLt
  have h2 : i.val ≠ p - 1 := by
    intro h; apply hT; have : i = ⟨p - 1, by omega⟩ := Fin.ext h
    rw [← this]; exact hi
  omega

lemma no_vanish {p : ℕ} (hp : p.Prime) (z : ℂ) (hz : IsPrimitiveRoot z p) (T : Finset (Fin p))
    (hT : T.Nonempty) (hlast : (⟨p - 1, by have := hp.two_le; omega⟩ : Fin p) ∉ T)
    (h0 : ∑ i ∈ T, z ^ i.val = 0) : False := by
  have h2 := hp.two_le
  have hmin : cyclotomic p ℚ = minpoly ℚ z := cyclotomic_eq_minpoly_rat hz hp.pos
  have hdvd : cyclotomic p ℚ ∣ P T := by
    rw [hmin]; apply minpoly.dvd; rw [aeval_P]; exact h0
  have hle := natDegree_le_of_dvd hdvd (P_ne_zero T hT)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hle
  have := deg_P h2 T hlast
  omega

end MO259177C2

theorem OMA.solution : type_of% @OMA.S_mo_259177_c2.main := by
  intro p hp z hz S
  have h2 := hp.two_le
  have htot : ∑ i : Fin p, z ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => z ^ i) p]
    exact hz.geom_sum_eq_zero (by omega)
  have hsplit : ∑ i ∈ S, z ^ i.val + ∑ i ∈ Sᶜ, z ^ i.val = 0 := by
    rw [Finset.sum_add_sum_compl]; exact htot
  constructor
  · intro h0
    by_contra hne
    rw [not_or] at hne
    have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne.1
    have hSc : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]; exact hne.2
    have hc0 : ∑ i ∈ Sᶜ, z ^ i.val = 0 := by rw [h0, zero_add] at hsplit; exact hsplit
    by_cases hl : (⟨p - 1, by omega⟩ : Fin p) ∈ S
    · exact MO259177C2.no_vanish hp z hz Sᶜ hSc (by simpa using hl) hc0
    · exact MO259177C2.no_vanish hp z hz S hS hl h0
  · rintro (rfl | rfl)
    · simp
    · exact htot
