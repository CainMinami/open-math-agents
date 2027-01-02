import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2_H1_R1
import Mathlib

/-!
# Schaefer (1978) Parsimonious Unique Positive 1-in-3 SAT First-Bit Reduction

Reduces `ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R2.H1.R1.H1` (sub-exponential Unique 3-SAT
First-Bit on `t^4` variables) to `H1` (sub-exponential Unique Positive 1-in-3 SAT First-Bit
on `t^4` variables, zero auxiliary variables) and `H2` (polynomial-time tensor compilation).
Proves exact pointwise equivalence `sat M w <-> sat1 T w` including degenerate triples.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2_H1_R1_H1_R1

open ComplexityTheory

private lemma lit_even_true (w : ℕ → Bool) (n : ℕ) (i : Fin n) (h : i.val % 2 = 0) :
    (w (i.val / 2) ^^ decide (i.val % 2 = 1)) = w (i.val / 2) := by
  have h1 : i.val % 2 ≠ 1 := by omega
  simp [h1]

private lemma lit_odd_true (w : ℕ → Bool) (n : ℕ) (i : Fin n) (h : i.val % 2 = 1) :
    (w (i.val / 2) ^^ decide (i.val % 2 = 1)) = !(w (i.val / 2)) := by
  simp [h]

private lemma sat_iff_sat1 (N : ℕ) (T M : List Bool)
    (hshape : ∀ i j l : Fin (2 * N),
      (M[(i.val * (2 * N) + j.val) * (2 * N) + l.val]?).getD false = true ↔
      (i.val % 2 = 0 ∧ j.val % 2 = 0 ∧ l.val % 2 = 0 ∧
        (T[((i.val / 2) * N + j.val / 2) * N + l.val / 2]?).getD false = true) ∨
      (i.val % 2 = 1 ∧ j.val % 2 = 1 ∧ l.val = j.val ∧
        ∃ c : Fin N,
          (T[((i.val / 2) * N + j.val / 2) * N + c.val]?).getD false = true ∨
          (T[((i.val / 2) * N + c.val) * N + j.val / 2]?).getD false = true ∨
          (T[(c.val * N + i.val / 2) * N + j.val / 2]?).getD false = true))
    (w : ℕ → Bool) :
    (∀ i j l : Fin (2 * N),
      (M[(i.val * (2 * N) + j.val) * (2 * N) + l.val]?).getD false = true →
      (w (i.val / 2) ^^ decide (i.val % 2 = 1)) = true ∨
      (w (j.val / 2) ^^ decide (j.val % 2 = 1)) = true ∨
      (w (l.val / 2) ^^ decide (l.val % 2 = 1)) = true) ↔
    (∀ a b c : Fin N,
      (T[(a.val * N + b.val) * N + c.val]?).getD false = true →
      ((w a.val = true ∧ w b.val = false ∧ w c.val = false) ∨
       (w a.val = false ∧ w b.val = true ∧ w c.val = false) ∨
       (w a.val = false ∧ w b.val = false ∧ w c.val = true))) := by
  constructor
  · intro hsat a b c hT
    have h1 : w a.val = true ∨ w b.val = true ∨ w c.val = true := by
      have hi : 2 * a.val < 2 * N := by omega
      have hj : 2 * b.val < 2 * N := by omega
      have hl : 2 * c.val < 2 * N := by omega
      have hM : (M[((⟨2 * a.val, hi⟩ : Fin (2 * N)).val * (2 * N) +
          (⟨2 * b.val, hj⟩ : Fin (2 * N)).val) * (2 * N) +
          (⟨2 * c.val, hl⟩ : Fin (2 * N)).val]?).getD false = true := by
        rw [hshape]
        left
        refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
        simpa [Nat.mul_div_right _ (by norm_num : 0 < 2)] using hT
      have hc := hsat ⟨2 * a.val, hi⟩ ⟨2 * b.val, hj⟩ ⟨2 * c.val, hl⟩ hM
      rw [lit_even_true _ _ _ (by dsimp; omega), lit_even_true _ _ _ (by dsimp; omega),
        lit_even_true _ _ _ (by dsimp; omega)] at hc
      simpa [Nat.mul_div_right _ (by norm_num : 0 < 2)] using hc
    have hpair : ∀ x y : Fin N,
        (∃ z : Fin N,
          (T[(x.val * N + y.val) * N + z.val]?).getD false = true ∨
          (T[(x.val * N + z.val) * N + y.val]?).getD false = true ∨
          (T[(z.val * N + x.val) * N + y.val]?).getD false = true) →
        w x.val = false ∨ w y.val = false := by
      intro x y hex
      have hi : 2 * x.val + 1 < 2 * N := by omega
      have hj : 2 * y.val + 1 < 2 * N := by omega
      have hM : (M[((⟨2 * x.val + 1, hi⟩ : Fin (2 * N)).val * (2 * N) +
          (⟨2 * y.val + 1, hj⟩ : Fin (2 * N)).val) * (2 * N) +
          (⟨2 * y.val + 1, hj⟩ : Fin (2 * N)).val]?).getD false = true := by
        rw [hshape]
        right
        refine ⟨by dsimp; omega, by dsimp; omega, rfl, ?_⟩
        simpa [show (2 * x.val + 1) / 2 = x.val by omega,
          show (2 * y.val + 1) / 2 = y.val by omega] using hex
      have hc := hsat ⟨2 * x.val + 1, hi⟩ ⟨2 * y.val + 1, hj⟩ ⟨2 * y.val + 1, hj⟩ hM
      rw [lit_odd_true _ _ _ (by dsimp; omega), lit_odd_true _ _ _ (by dsimp; omega)] at hc
      simp only [show (2 * x.val + 1) / 2 = x.val by omega,
        show (2 * y.val + 1) / 2 = y.val by omega, Bool.not_eq_true'] at hc
      rcases hc with hx | hy | hy <;> [exact Or.inl hx; exact Or.inr hy; exact Or.inr hy]
    have hab : w a.val = false ∨ w b.val = false := hpair a b ⟨c, Or.inl hT⟩
    have hac : w a.val = false ∨ w c.val = false := hpair a c ⟨b, Or.inr (Or.inl hT)⟩
    have hbc : w b.val = false ∨ w c.val = false := hpair b c ⟨a, Or.inr (Or.inr hT)⟩
    rcases Bool.eq_false_or_eq_true (w a.val) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (w b.val) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (w c.val) with hc | hc <;>
    simp [ha, hb, hc] at h1 hab hac hbc ⊢
  · intro hsat1 i j l hM
    rcases (hshape i j l).mp hM with ⟨hi0, hj0, hl0, hT⟩ | ⟨hi1, hj1, hlj, c, hT⟩
    · rw [lit_even_true _ _ _ hi0, lit_even_true _ _ _ hj0, lit_even_true _ _ _ hl0]
      have h := hsat1 ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ ⟨l.val / 2, by omega⟩ hT
      rcases h with ⟨ha, _, _⟩ | ⟨_, hb, _⟩ | ⟨_, _, hc⟩
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hc)
    · rw [lit_odd_true _ _ _ hi1, lit_odd_true _ _ _ hj1]
      have hnotboth : w (i.val / 2) = false ∨ w (j.val / 2) = false := by
        rcases hT with h1 | h2 | h3
        · rcases hsat1 ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ c h1 with
            ⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩ <;> [exact Or.inr hb; exact Or.inl ha; exact Or.inl ha]
        · rcases hsat1 ⟨i.val / 2, by omega⟩ c ⟨j.val / 2, by omega⟩ h2 with
            ⟨_, _, hb⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩ <;> [exact Or.inr hb; exact Or.inl ha; exact Or.inl ha]
        · rcases hsat1 c ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ h3 with
            ⟨_, ha, _⟩ | ⟨_, _, hb⟩ | ⟨_, ha, _⟩ <;> [exact Or.inl ha; exact Or.inr hb; exact Or.inl ha]
      rcases hnotboth with ha | hb
      · exact Or.inl (by simp [ha])
      · exact Or.inr (Or.inl (by simp [hb]))

/-- Sub-exponential Unique Positive 1-in-3 SAT First-Bit lower bound on `N = t^4` variables:
no polynomial-time machine given `(1^t, 1^(2^(4*t^3+12)), T)` outputs `w 0` for every dense
Positive 1-in-3 SAT indicator tensor `T` of length `(t^4)^3` with a unique satisfying assignment
`w` on `< t^4`. -/
def H1 : Prop :=
  ¬ ∃ bit1 : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime bit1 ∧
    ∀ t : ℕ, 0 < t → ∀ T : List Bool, T.length = (t ^ 4) ^ 3 →
      let N := t ^ 4
      let sat1 := fun (w : ℕ → Bool) => ∀ a b c : Fin N,
        (T[(a.val * N + b.val) * N + c.val]?).getD false = true →
        ((w a.val = true ∧ w b.val = false ∧ w c.val = false) ∨
         (w a.val = false ∧ w b.val = true ∧ w c.val = false) ∨
         (w a.val = false ∧ w b.val = false ∧ w c.val = true))
      ∀ w, sat1 w → (∀ v, sat1 v → ∀ a < N, v a = w a) →
        bit1 ((List.replicate t false, List.replicate (2 ^ (4 * t ^ 3 + 12)) false), T) = w 0

/-- Polynomial-time compilation of a Positive 1-in-3 SAT tensor `T` (`(t^4)^3` bits) into the
parsimoniously equivalent 3-CNF tensor `M` (`(2*t^4)^3` bits) with positive clauses `(a ∨ b ∨ c)`
and pairwise negative clauses `(¬a ∨ ¬b)` for every co-occurring pair of slots, composed with
any polynomial-time Unique 3-SAT First-Bit solver `bit`. -/
def H2 : Prop :=
  ∀ bit : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime bit →
    ∃ bit1 : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime bit1 ∧
      ∀ t : ℕ, 0 < t → ∀ T : List Bool, T.length = (t ^ 4) ^ 3 →
        let N := t ^ 4
        let n := 2 * N
        ∃ M : List Bool, M.length = n ^ 3 ∧
          (∀ i j l : Fin n,
            (M[(i.val * n + j.val) * n + l.val]?).getD false = true ↔
            (i.val % 2 = 0 ∧ j.val % 2 = 0 ∧ l.val % 2 = 0 ∧
              (T[((i.val / 2) * N + j.val / 2) * N + l.val / 2]?).getD false = true) ∨
            (i.val % 2 = 1 ∧ j.val % 2 = 1 ∧ l.val = j.val ∧
              ∃ c : Fin N,
                (T[((i.val / 2) * N + j.val / 2) * N + c.val]?).getD false = true ∨
                (T[((i.val / 2) * N + c.val) * N + j.val / 2]?).getD false = true ∨
                (T[(c.val * N + i.val / 2) * N + j.val / 2]?).getD false = true)) ∧
          bit1 ((List.replicate t false, List.replicate (2 ^ (4 * t ^ 3 + 12)) false), T) =
            bit ((List.replicate t false, List.replicate (2 ^ (4 * t ^ 3 + 12)) false), M)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2_H1_R1.H1 := by
  rintro hHard hComp ⟨bit, hbitPoly, hbitValid⟩
  obtain ⟨bit1, hbit1Poly, hbit1Spec⟩ := hComp bit hbitPoly
  apply hHard
  refine ⟨bit1, hbit1Poly, ?_⟩
  intro t ht T hTlen N sat1 w hw huniq
  obtain ⟨M, hMlen, hMshape, hEq⟩ := hbit1Spec t ht T hTlen
  have hiff : ∀ v : ℕ → Bool,
      (∀ i j l : Fin (2 * N),
        (M[(i.val * (2 * N) + j.val) * (2 * N) + l.val]?).getD false = true →
        (v (i.val / 2) ^^ decide (i.val % 2 = 1)) = true ∨
        (v (j.val / 2) ^^ decide (j.val % 2 = 1)) = true ∨
        (v (l.val / 2) ^^ decide (l.val % 2 = 1)) = true) ↔ sat1 v :=
    fun v => sat_iff_sat1 N T M hMshape v
  rw [hEq]
  exact hbitValid t ht M hMlen w ((hiff w).mpr hw) (fun v hv => huniq v ((hiff v).mp hv))

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2_H1_R1_H1_R1
