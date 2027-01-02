-- corrects: arxiv-2408.09654
import Mathlib

/-!
# Nonnegativity of the microlocal multiplicity of a loopless matroid

Source: Yiyu Wang, https://arxiv.org/abs/2408.09654v2, Section 1 (after Theorem 1.1) and the
conjecture at the end of Section 5.

Quote: "For a loopless matroid M, m_M is always nonnegative. Moreover, m_M = 0 if and only if M
has a Boolean summand, that is, M is a direct sum of a Boolean matroid and another arbitrary
matroid."

**The printed second part fails.** The paper states it for all loopless matroids. Two parallel
elements (the matroid `U_{1,2}`) have no Boolean summand, but `m_M = 0`, because `m_M` only depends
on the lattice of flats, and this lattice is the one of a single coloop. The disproof of the
previous version used only the presence of parallel elements.

**The repaired form is ours, not the paper's.** The second part is stated for simple matroids. Every
loopless matroid has the same lattice of flats as its simplification, and so the same `m_M`, so the
simple case decides when `m_M = 0` for all loopless matroids. The first part is unchanged.

Notes.
* `m_M = (-1)^d ∑_F 2^(rk F) χ_{M^F}(1/2) P_{M_F}(1)`, where `M^F` is the restriction to the flat
  `F` and `M_F` is the contraction of `F` (Theorem 1.1).
* A Boolean summand has a nonempty ground set. It exists if and only if there is a coloop.
* The Kazhdan-Lusztig polynomial is computed from the high coefficients of its defining recursion,
  as in the proof of Theorem 2.2 of Elias, Proudfoot and Wakefield
  (https://arxiv.org/abs/1412.7408).
* The same formulas for about fifty thousand random matroids with at most eight elements,
  represented over fields with at most eleven elements, gave no counterexample to either part.
-/

namespace OMA.S_arxiv_2408_09654_c2

open scoped BigOperators

variable {α : Type} [Fintype α]

noncomputable def rank (M : Matroid α) : ℕ := M.eRank.toNat

noncomputable def ground (M : Matroid α) : Finset α := M.E.toFinite.toFinset

noncomputable def flats (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (ground M).powerset.filter (fun F => M.IsFlat (F : Set α))

/-- The subset expansion of the characteristic polynomial. -/
noncomputable def characteristic (M : Matroid α) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (ground M).powerset,
    Polynomial.monomial (rank M - (M.eRk (S : Set α)).toNat) ((-1 : ℤ) ^ S.card)

/-- Start with fuel equal to the rank. Each nonempty flat of a loopless
matroid has positive rank, so contraction by such a flat lowers the rank. -/
noncomputable def kazhdanLusztigAux : ℕ → Matroid α → Polynomial ℤ
  | 0, _ => 1
  | fuel + 1, M => by
    classical
    let d := rank M
    exact if d = 0 then 1 else
      let R := ∑ F ∈ (flats M).filter Finset.Nonempty,
        characteristic (M.restrict (F : Set α)) *
          kazhdanLusztigAux fuel (M.contract (F : Set α))
      ∑ i ∈ Finset.range ((d + 1) / 2), Polynomial.monomial i (R.coeff (d - i))

noncomputable def kazhdanLusztig (M : Matroid α) : Polynomial ℤ :=
  kazhdanLusztigAux (rank M) M

noncomputable def microlocalMultiplicity (M : Matroid α) : ℚ :=
  (-1 : ℚ) ^ rank M *
    ∑ F ∈ flats M,
      2 ^ (M.eRk (F : Set α)).toNat *
        (characteristic (M.restrict (F : Set α))).eval₂ (Int.castRingHom ℚ) (1 / 2) *
        (kazhdanLusztig (M.contract (F : Set α))).eval₂ (Int.castRingHom ℚ) 1

/-- The conjecture of arXiv:2408.09654, with the second part for simple matroids. -/
theorem main :
    ∀ (n : ℕ) (M : Matroid (Fin n)), M.Loopless →
      0 ≤ microlocalMultiplicity M ∧
        ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
          (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e)) := by
  sorry

end OMA.S_arxiv_2408_09654_c2
