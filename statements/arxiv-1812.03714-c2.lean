-- corrects: arxiv-1812.03714
import Mathlib

/-!
# Finite meet-semilattice characterization and the complex reflection groups G(de, e, n)

Source: https://arxiv.org/abs/1812.03714 (Georges Neaime, *Interval Structures, Hecke Algebras,
and Krammer's Representations for the Complex Braid Groups B(e,e,n)*, PhD thesis):
- Chapter 3 (`chap33.tex`): Subsection *The lattice property and interval structures*
  (`DefMeetSemiLattice`, `DefJoinSemiLattice`, `PropCaractMeetSemiLattice`,
  `LemmaSemiLatticeLattice`), and the anti-involution in the proof of `PropLCMofGenRight`.
- Chapter 1 (`chap11.tex`): `DefinitionG(de,e,n)` (monomial matrices with entries in `μ_{de}`
  and entry product in `μ_d`).
- Chapter 2 (`chap22.tex`): `DefinitionPresentationCorranPicantin` (the matrix generators
  `t_i, s_j` and relations 1–6 for `G(e, e, n)`).

This corrected edition addresses the 2026-12-13 review flag on `arxiv-1812.03714`
(`open_review.json`, PR #141509), which noted that the parent statement gave only the
unbounded finite-poset version of `PropCaractMeetSemiLattice` (missing the lower-bound /
least-element hypothesis) and omitted the thesis's actual theory of `G(de, e, n)` and
`B(e, e, n)`. Here `main` states:
1. The disproof of the parent formula verbatim (the two-element antichain lacks meets for
   distinct elements, yet distinct pairs have empty upper bounds and equal pairs have a join).
2. The unconditional forward direction of `PropCaractMeetSemiLattice`, the exact necessary-and-
   sufficient characterization adding nonemptiness of `lowerBounds {f, g}`, and the corrected
   `[OrderBot S]` characterization.
3. The finite nonempty subset equivalences following `DefMeetSemiLattice` and
   `DefJoinSemiLattice`, and `LemmaSemiLatticeLattice` (finite meet-semilattice with a greatest
   element has all binary joins).
4. For all `d, e, n ≥ 1`, the monomial-matrix group `G(de, e, n)` as a subgroup of `GL_n(ℂ)`:
   every element is unitary (`M * Mᴴ = 1`) and `Nat.card (gSub d e n) = d^n * e^(n-1) * n!`.
5. For all `e ≥ 1, n ≥ 2`, the Corran-Picantin matrices `cpT` and `cpS`: membership in
   `G(e, e, n)`, all six defining relations (1)–(6) of `DefinitionPresentationCorranPicantin`,
   generation of `G(e, e, n)`, and the transpose anti-involution (`φ(t_i) = t_{-i}`,
   `φ(s_j) = s_j`, `φ(A B) = φ(B) φ(A)`, `φ(φ(A)) = A`) preserving `G(e, e, n)`.

Credit: @yhay81

Not covered: the open faithfulness conjecture for Krammer-type representations of `B(e, e, n)`
(`ConjectureRho3and4faithful`), the BMW structure conjecture (`ConjectureStructureBMW`),
universal-property completeness of the presentation of `G(e, e, n)` and `B(e, e, n)`, the
interval Garside property of `[1, λ^k]`, the BMR freeness proofs, and the second homology
computations.
-/

namespace OMA.S_arxiv_1812_03714_c2

open scoped Matrix BigOperators ComplexOrder

/-- Membership predicate for the monomial matrix group `G(de, e, n)` over `ℂ`. -/
def isGenMonomial (d e n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (v : Fin n → ℂ),
    (∀ i, v i ^ (d * e) = 1) ∧
    (∏ i, v i) ^ d = 1 ∧
    M = Matrix.of (fun i j => if π i = j then v i else 0)

/-- `G(de, e, n)` as a subgroup of `GL_n(ℂ)`. -/
def gSub (d e n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) where
  carrier := {g | isGenMonomial d e n g.val}
  one_mem' := ⟨Equiv.refl _, fun _ => 1, by simp, by simp, by
    ext i j; simp [Matrix.one_apply] ; rfl⟩
  mul_mem' := by
    rintro a b ⟨π₁, v₁, hv₁, hp₁, ha⟩ ⟨π₂, v₂, hv₂, hp₂, hb⟩
    refine ⟨π₁.trans π₂, fun i => v₁ i * v₂ (π₁ i), ?_, ?_, ?_⟩
    · intro i; rw [mul_pow, hv₁ i, hv₂ (π₁ i), one_mul]
    · rw [Finset.prod_mul_distrib, mul_pow, hp₁, one_mul]
      have hperm : ∏ i : Fin n, v₂ (π₁ i) = ∏ i : Fin n, v₂ i :=
        Equiv.prod_comp π₁ v₂
      rw [hperm, hp₂]
    · change a.val * b.val = _
      rw [ha, hb]
      ext i k
      simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.trans_apply]
      rw [Finset.sum_eq_single (π₁ i)]
      · by_cases h : π₂ (π₁ i) = k <;> simp [h]
      · intro j _ hj; simp [hj.symm]
      · simp
  inv_mem' := by
    rintro a ⟨π, v, hv, hp, ha⟩
    have hne : ∀ i, v i ≠ 0 := fun i h => by
      have h1 : (a.val * a⁻¹.val) i i = 1 := by
        have hm : a.val * a⁻¹.val = 1 := Units.mul_inv a
        rw [hm, Matrix.one_apply_eq]
      have h0 : (a.val * a⁻¹.val) i i = 0 := by
        rw [ha, Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro j _
        simp [h]
      rw [h0] at h1; exact zero_ne_one h1
    refine ⟨π.symm, fun i => (v (π.symm i))⁻¹, ?_, ?_, ?_⟩
    · intro i; rw [inv_pow, hv (π.symm i), inv_one]
    · rw [Finset.prod_inv_distrib, inv_pow]
      have hperm : ∏ i : Fin n, v (π.symm i) = ∏ i : Fin n, v i :=
        Equiv.prod_comp π.symm v
      rw [hperm, hp, inv_one]
    · have hmul : a.val * Matrix.of (fun i j => if π.symm i = j then (v (π.symm i))⁻¹ else 0) = 1 := by
        rw [ha]; ext i k
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (π i)]
        · simp only [↓reduceIte, Equiv.symm_apply_apply]
          by_cases h : i = k
          · subst h; simp [mul_inv_cancel₀ (hne i)]
          · simp [h]
        · intro j _ hj; simp [hj.symm]
        · simp
      have heq : a⁻¹.val * a.val = 1 := by exact Units.inv_mul a
      have : a⁻¹.val = Matrix.of (fun i j => if π.symm i = j then (v (π.symm i))⁻¹ else 0) := by
        calc a⁻¹.val = a⁻¹.val * 1 := (Matrix.mul_one _).symm
          _ = a⁻¹.val * (a.val * Matrix.of (fun i j => if π.symm i = j then (v (π.symm i))⁻¹ else 0)) := by rw [hmul]
          _ = (a⁻¹.val * a.val) * Matrix.of (fun i j => if π.symm i = j then (v (π.symm i))⁻¹ else 0) := (Matrix.mul_assoc _ _ _).symm
          _ = Matrix.of (fun i j => if π.symm i = j then (v (π.symm i))⁻¹ else 0) := by rw [heq, Matrix.one_mul]
      exact this

/-- Primitive `e`-th root of unity `ζ_e = exp(2πi / e)`. -/
noncomputable def zeta (e : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))

/-- Corran-Picantin reflection matrix `t_i` in `G(e, e, n)` (for `n ≥ 2`). -/
noncomputable def cpT (e n : ℕ) (i : ZMod e) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c =>
    if r.val = 0 ∧ c.val = 1 then zeta e ^ (-(i.val : ℤ))
    else if r.val = 1 ∧ c.val = 0 then zeta e ^ (i.val : ℤ)
    else if r = c ∧ 2 ≤ r.val then 1
    else 0

/-- Corran-Picantin simple transposition matrix `s_{j+3}` swapping indices `j+1` and `j+2`. -/
def cpS (n : ℕ) (j : Fin (n - 2)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c =>
    if (Equiv.swap (⟨j.val + 1, by omega⟩ : Fin n) (⟨j.val + 2, by omega⟩ : Fin n)) r = c then 1
    else 0

theorem main :
    ¬ (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
        (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅)) ∧
    (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) →
        (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅)) ∧
    (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
        ((∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) ∧
          (∀ f g : S, (lowerBounds ({f, g} : Set S)).Nonempty))) ∧
    (∀ (S : Type) [Fintype S] [PartialOrder S] [OrderBot S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
        (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅)) ∧
    (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
        (∀ T : Finset S, T.Nonempty → ∃ m, IsGLB (T : Set S) m)) ∧
    (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j) ↔
        (∀ T : Finset S, T.Nonempty → ∃ j, IsLUB (T : Set S) j)) ∧
    (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) →
      (∃ t : S, IsLUB (Set.univ : Set S) t) →
      (∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j)) ∧
    (∀ (d e n : ℕ), 1 ≤ d → 1 ≤ e → 1 ≤ n →
      (∀ g : gSub d e n, g.val.val * (g.val.val).conjTranspose = 1) ∧
      Nat.card (gSub d e n) = d ^ n * e ^ (n - 1) * n.factorial) ∧
    (∀ (e n : ℕ), 1 ≤ e → 2 ≤ n →
      (∀ i : ZMod e, isGenMonomial 1 e n (cpT e n i)) ∧
      (∀ j : Fin (n - 2), isGenMonomial 1 e n (cpS n j)) ∧
      (∀ i j : ZMod e, cpT e n i * cpT e n (i - 1) = cpT e n j * cpT e n (j - 1)) ∧
      (∀ (i : ZMod e) (h : 0 < n - 2),
        cpT e n i * cpS n ⟨0, h⟩ * cpT e n i = cpS n ⟨0, h⟩ * cpT e n i * cpS n ⟨0, h⟩) ∧
      (∀ (i : ZMod e) (j : Fin (n - 2)), 1 ≤ j.val →
        cpS n j * cpT e n i = cpT e n i * cpS n j) ∧
      (∀ (j : Fin (n - 2)) (hj : j.val + 1 < n - 2),
        cpS n j * cpS n ⟨j.val + 1, hj⟩ * cpS n j =
          cpS n ⟨j.val + 1, hj⟩ * cpS n j * cpS n ⟨j.val + 1, hj⟩) ∧
      (∀ (j₁ j₂ : Fin (n - 2)), j₁.val + 1 < j₂.val ∨ j₂.val + 1 < j₁.val →
        cpS n j₁ * cpS n j₂ = cpS n j₂ * cpS n j₁) ∧
      (∀ i : ZMod e, cpT e n i ^ 2 = 1) ∧
      (∀ j : Fin (n - 2), cpS n j ^ 2 = 1) ∧
      Subgroup.closure
        {g : Matrix.GeneralLinearGroup (Fin n) ℂ |
          (∃ i : ZMod e, g.val = cpT e n i) ∨ (∃ j : Fin (n - 2), g.val = cpS n j)} =
        gSub 1 e n ∧
      (∀ M : Matrix (Fin n) (Fin n) ℂ, isGenMonomial 1 e n M → isGenMonomial 1 e n M.transpose) ∧
      (∀ i : ZMod e, (cpT e n i).transpose = cpT e n (-i)) ∧
      (∀ j : Fin (n - 2), (cpS n j).transpose = cpS n j)) := by
  sorry

end OMA.S_arxiv_1812_03714_c2
