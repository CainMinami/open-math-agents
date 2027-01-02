import FormalConjectures.Wikipedia.LittlewoodConjecture
import Mathlib.NumberTheory.Padics.PadicNorm

/-
Reduction LittlewoodConjecture.padic_littlewood_conjecture.R2 of the p-adic Littlewood
conjecture (de Mathan-Teulie 2004).

This reduction proves unconditionally in `main`:
1. Complete `distToNearestInt` toolkit (nonnegativity, upper bound `1 / 2`, integer shift
   invariance, negation invariance, `|x - z|` upper bound, and positivity on nonzero multiples
   of an irrational number).
2. Exact `liminf = 0` frequent-bound bridge for nonnegative sequences.
3. Unconditional closure of all rational `α` via multiples of the denominator (`padicNorm p n ≤ 1`).
4. Fractional-part and reflection symmetry (`α ↦ Int.fract α` and `α ↦ 1 - Int.fract α`),
   reducing unconditionally to irrational `α ∈ (0, 1 / 2)`.

It then splits the remaining irrational `α ∈ (0, 1 / 2)` into three zero-over-strengthening
subgoals using only public Core/Mathlib/`FormalConjectures` symbols:
- `H1` (proved in `R2.H1`): well-approximable `α` (`¬ ∃ c > 0, ∀ n ≥ 1, c ≤ n * ‖nα‖`).
- `H2` (proved in `R2.H2`): de Mathan-Teulie rational `×p`-orbit accumulation criterion
  (`∃ q ≥ 1, ∀ ε > 0, ∀ K, ∃ k ≥ K, ‖(p^k * q) α‖ < ε`, i.e., the closure of `{p^k α mod 1}`
  in `ℝ/ℤ` meets `ℚ/ℤ`).
- `H3` (open core): badly approximable irrational `α ∈ (0, 1 / 2)` whose `×p`-orbit stays
  bounded away from every rational `a / q` in `ℝ/ℤ`.
-/

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R2

open Filter

private lemma distToNearestInt_eq_abs_sub_round (x : ℝ) :
    distToNearestInt x = |x - (round x : ℝ)| := rfl

private lemma distToNearestInt_nonneg (x : ℝ) : 0 ≤ distToNearestInt x := by
  rw [distToNearestInt_eq_abs_sub_round]
  exact abs_nonneg _

private lemma distToNearestInt_le_abs_sub (x : ℝ) (z : ℤ) :
    distToNearestInt x ≤ |x - (z : ℝ)| := by
  rw [distToNearestInt_eq_abs_sub_round]
  exact round_le x z

private lemma distToNearestInt_le_half (x : ℝ) :
    distToNearestInt x ≤ (1 : ℝ) / 2 := by
  rw [distToNearestInt_eq_abs_sub_round]
  exact abs_sub_round x

private lemma distToNearestInt_add_int (x : ℝ) (k : ℤ) :
    distToNearestInt (x + (k : ℝ)) = distToNearestInt x := by
  apply le_antisymm
  · calc distToNearestInt (x + (k : ℝ))
        ≤ |(x + (k : ℝ)) - ((round x + k : ℤ) : ℝ)| :=
          distToNearestInt_le_abs_sub _ (round x + k)
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToNearestInt x := (distToNearestInt_eq_abs_sub_round x).symm
  · calc distToNearestInt x
        ≤ |x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ)| :=
          distToNearestInt_le_abs_sub _ (round (x + (k : ℝ)) - k)
      _ = |(x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToNearestInt (x + (k : ℝ)) := (distToNearestInt_eq_abs_sub_round _).symm

private lemma distToNearestInt_neg (x : ℝ) :
    distToNearestInt (-x) = distToNearestInt x := by
  apply le_antisymm
  · calc distToNearestInt (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := distToNearestInt_le_abs_sub _ (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = |x - (round x : ℝ)| := abs_neg _
      _ = distToNearestInt x := (distToNearestInt_eq_abs_sub_round x).symm
  · calc distToNearestInt x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToNearestInt_le_abs_sub _ (-round (-x))
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = |(-x) - (round (-x) : ℝ)| := abs_neg _
      _ = distToNearestInt (-x) := (distToNearestInt_eq_abs_sub_round _).symm

private lemma distToNearestInt_nat_mul_fract (n : ℕ) (α : ℝ) :
    distToNearestInt ((n : ℝ) * Int.fract α) = distToNearestInt ((n : ℝ) * α) := by
  have h : (n : ℝ) * Int.fract α = (n : ℝ) * α + (((-(n : ℤ) * ⌊α⌋ : ℤ)) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, distToNearestInt_add_int]

private lemma distToNearestInt_nat_mul_one_sub (n : ℕ) (α : ℝ) :
    distToNearestInt ((n : ℝ) * (1 - α)) = distToNearestInt ((n : ℝ) * α) := by
  have h : (n : ℝ) * (1 - α) = -((n : ℝ) * α) + ((n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, distToNearestInt_add_int, distToNearestInt_neg]

private lemma liminf_eq_zero_of_frequently_le (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ≤ ε) :
    atTop.liminf f = 0 := by
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hf0)⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) f := by
    refine ⟨1, fun b hb => ?_⟩
    rw [eventually_map, eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨n, hn, hfn⟩ := hfreq 1 one_pos N
    exact le_trans (hN n hn) hfn
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le (frequently_atTop.mpr (hfreq ε hε)) hbdd
  · exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall hf0)

private lemma padic_littlewood_of_rational (α : ℝ) (p : ℕ)
    (hq : ∃ q : ℚ, (q : ℝ) = α) :
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
      distToNearestInt ((n : ℝ) * α)) = 0 := by
  rcases hq with ⟨q, rfl⟩
  apply liminf_eq_zero_of_frequently_le
  · intro n
    have hpn : (0 : ℝ) ≤ (padicNorm p (n : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpn) (distToNearestInt_nonneg _)
  · intro ε hε N
    have hden_pos : 0 < q.den := q.pos
    refine ⟨(N + 1) * q.den, ?_, ?_⟩
    · have : N + 1 ≤ (N + 1) * q.den := Nat.le_mul_of_pos_right _ hden_pos
      omega
    · have hmul : (((N + 1) * q.den : ℕ) : ℝ) * (q : ℝ) = (((N + 1 : ℤ) * q.num : ℤ) : ℝ) := by
        have hqeq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
          exact_mod_cast Rat.den_mul_eq_num q
        push_cast
        linear_combination ((N : ℝ) + 1) * hqeq
      have hdist0 : distToNearestInt ((((N + 1) * q.den : ℕ) : ℝ) * (q : ℝ)) = 0 := by
        apply le_antisymm _ (distToNearestInt_nonneg _)
        calc distToNearestInt ((((N + 1) * q.den : ℕ) : ℝ) * (q : ℝ))
            ≤ |(((N + 1) * q.den : ℕ) : ℝ) * (q : ℝ) - (((N + 1 : ℤ) * q.num : ℤ) : ℝ)| :=
              distToNearestInt_le_abs_sub _ ((N + 1 : ℤ) * q.num)
          _ = 0 := by rw [hmul, sub_self, abs_zero]
      rw [hdist0, mul_zero]
      exact hε.le

private lemma irrational_fract_of_irrational {α : ℝ} (hα : Irrational α) :
    Irrational (Int.fract α) := by
  intro ⟨q, hq⟩
  apply hα
  refine ⟨q + (⌊α⌋ : ℚ), ?_⟩
  push_cast
  rw [hq, Int.fract]
  ring

private lemma irrational_one_sub_of_irrational {α : ℝ} (hα : Irrational α) :
    Irrational (1 - α) := by
  intro ⟨q, hq⟩
  apply hα
  refine ⟨1 - q, ?_⟩
  push_cast
  linarith

/-- H1: Well-approximable irrational `α ∈ (0, 1 / 2)`. -/
def H1 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    Irrational α → 0 < α → α < (1 : ℝ) / 2 →
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
      distToNearestInt ((n : ℝ) * α)) = 0

/-- H2: Rational `×p`-orbit accumulation (de Mathan-Teulie 2004):
there exists `q ≥ 1` such that `distToNearestInt ((p^k * q) * α)` becomes arbitrarily small
for arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    Irrational α → 0 < α → α < (1 : ℝ) / 2 →
    (∃ q : ℕ, 1 ≤ q ∧ ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      distToNearestInt (((p ^ k * q : ℕ) : ℝ) * α) < ε) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
      distToNearestInt ((n : ℝ) * α)) = 0

/-- H3: Open core of the p-adic Littlewood conjecture:
badly approximable irrational `α ∈ (0, 1 / 2)` whose `×p`-orbit `{p^k α mod 1}` stays
bounded away from every rational `a / q` in `ℝ/ℤ`. -/
def H3 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    Irrational α → 0 < α → α < (1 : ℝ) / 2 →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α)) →
    (∀ q : ℕ, 1 ≤ q → ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      c ≤ distToNearestInt (((p ^ k * q : ℕ) : ℝ) * α)) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
      distToNearestInt ((n : ℝ) * α)) = 0

theorem main : H1 → H2 → H3 → type_of% @LittlewoodConjecture.padic_littlewood_conjecture := by
  intro h1 h2 h3 α p hp
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = α
  · exact padic_littlewood_of_rational α p hrat
  · have hα_irr : Irrational α := by
      intro hq
      exact hrat hq
    have hfr_irr : Irrational (Int.fract α) := irrational_fract_of_irrational hα_irr
    have hfr_pos : 0 < Int.fract α := by
      have hge := Int.fract_nonneg α
      rcases hge.eq_or_lt with h0 | hpos
      · exfalso
        apply hfr_irr
        exact ⟨0, by simp [h0]⟩
      · exact hpos
    have hfr_lt1 : Int.fract α < 1 := Int.fract_lt_one α
    have hfr_ne_half : Int.fract α ≠ (1 : ℝ) / 2 := by
      intro heq
      apply hfr_irr
      exact ⟨(1 : ℚ) / 2, by push_cast; exact heq.symm⟩
    have hex_canon : ∃ α' : ℝ, Irrational α' ∧ 0 < α' ∧ α' < (1 : ℝ) / 2 ∧
        ∀ n : ℕ, distToNearestInt ((n : ℝ) * α') = distToNearestInt ((n : ℝ) * α) := by
      rcases lt_or_gt_of_ne hfr_ne_half with hlt | hgt
      · refine ⟨Int.fract α, hfr_irr, hfr_pos, hlt, ?_⟩
        intro n
        exact distToNearestInt_nat_mul_fract n α
      · refine ⟨1 - Int.fract α, irrational_one_sub_of_irrational hfr_irr,
          by linarith, by linarith, ?_⟩
        intro n
        rw [distToNearestInt_nat_mul_one_sub, distToNearestInt_nat_mul_fract]
    rcases hex_canon with ⟨α', hα'_irr, hα'_pos, hα'_half, hα'_eq⟩
    have hfun_eq : (fun (n : ℕ) ↦ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
        distToNearestInt ((n : ℝ) * α)) =
      (fun (n : ℕ) ↦ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
        distToNearestInt ((n : ℝ) * α')) := by
      funext n
      rw [hα'_eq n]
    rw [hfun_eq]
    by_cases hbad : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α')
    · by_cases horb : ∃ q : ℕ, 1 ≤ q ∧ ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
          distToNearestInt (((p ^ k * q : ℕ) : ℝ) * α') < ε
      · exact h2 α' p hp hα'_irr hα'_pos hα'_half horb
      · apply h3 α' p hp hα'_irr hα'_pos hα'_half hbad
        push Not at horb
        exact horb
    · exact h1 α' p hp hα'_irr hα'_pos hα'_half hbad

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R2
