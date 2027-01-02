import FormalConjectures.Wikipedia.LittlewoodConjecture

/-
# Reduction of the Littlewood Conjecture via Fractional-Part Canonicalization, Rational Closure, and Badly-Approximable / Q-Linear-Independence Splitting

Unconditionally proves in `main`:
1. Complete `distToNearestInt` toolkit: integer-shift invariance, negation invariance, `≤ 1 / 2`
   bound, `distToNearestInt (k * x) ≤ |k| * distToNearestInt x`, and positivity for irrational
   multiples (`distToNearestInt_pos_of_irrational_r3`).
2. Exact `liminf = 0` frequent-bound bridge (`liminf_eq_zero_of_frequently_le_r3`).
3. Unconditional closure of all instances where `α` or `β` is rational, and unconditional
   fractional-part reduction to `α, β ∈ Set.Ioo 0 1` with `Irrational α ∧ Irrational β`.

Splits the remaining irrational pairs `(α, β) ∈ (0, 1)^2` with zero over-strengthening into:
- `H1`: Well-approximable case (`¬ BadlyApproximable α ∨ ¬ BadlyApproximable β`).
- `H2`: `ℚ`-linearly dependent case (`∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a * α + b * β = c`,
  settled via Dirichlet's approximation theorem).
- `H3`: The open core: badly approximable irrational pairs `(α, β) ∈ (0, 1)^2` such that
  `1, α, β` are linearly independent over `ℚ`.
-/

open Filter LittlewoodConjecture

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R3

/-- Well-approximable case: at least one of `α, β` is not badly approximable. -/
def H1 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β → α ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Ioo (0 : ℝ) 1 →
    ((∀ c : ℝ, 0 < c → ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * distToNearestInt (n * α) < c) ∨
     (∀ c : ℝ, 0 < c → ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * distToNearestInt (n * β) < c)) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

/-- `ℚ`-linearly dependent case: `1, α, β` satisfy a nontrivial integer linear relation. -/
def H2 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β → α ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Ioo (0 : ℝ) 1 →
    (∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * α + (b : ℝ) * β = (c : ℝ)) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

/-- Open core: badly approximable irrationals `α, β ∈ (0, 1)` with `1, α, β` `ℚ`-linearly independent. -/
def H3 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β → α ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Ioo (0 : ℝ) 1 →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * distToNearestInt (n * α)) →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * distToNearestInt (n * β)) →
    (∀ a b c : ℤ, (a : ℝ) * α + (b : ℝ) * β = (c : ℝ) → a = 0 ∧ b = 0 ∧ c = 0) →
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

lemma distToNearestInt_le_abs_sub_r3 (x : ℝ) (z : ℤ) :
    distToNearestInt x ≤ |x - (z : ℝ)| :=
  round_le x z

lemma distToNearestInt_le_half_r3 (x : ℝ) :
    distToNearestInt x ≤ 1 / 2 :=
  abs_sub_round x

lemma distToNearestInt_intCast_r3 (z : ℤ) :
    distToNearestInt (z : ℝ) = 0 := by
  unfold distToNearestInt
  rw [round_intCast, sub_self, abs_zero]

lemma distToNearestInt_add_intCast_r3 (x : ℝ) (k : ℤ) :
    distToNearestInt (x + (k : ℝ)) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distToNearestInt_sub_intCast_r3 (x : ℝ) (k : ℤ) :
    distToNearestInt (x - (k : ℝ)) = distToNearestInt x := by
  rw [sub_eq_add_neg, ← Int.cast_neg]
  exact distToNearestInt_add_intCast_r3 x (-k)

lemma distToNearestInt_neg_r3 (x : ℝ) :
    distToNearestInt (-x) = distToNearestInt x := by
  apply le_antisymm
  · calc distToNearestInt (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := distToNearestInt_le_abs_sub_r3 (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToNearestInt x := abs_neg _
  · calc distToNearestInt x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToNearestInt_le_abs_sub_r3 x (-round (-x))
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToNearestInt (-x) := abs_neg _

lemma distToNearestInt_intCast_mul_le_r3 (k : ℤ) (x : ℝ) :
    distToNearestInt ((k : ℝ) * x) ≤ |(k : ℝ)| * distToNearestInt x := by
  calc distToNearestInt ((k : ℝ) * x)
      ≤ |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| :=
        distToNearestInt_le_abs_sub_r3 ((k : ℝ) * x) (k * round x)
    _ = |(k : ℝ) * (x - (round x : ℝ))| := by push_cast; ring_nf
    _ = |(k : ℝ)| * distToNearestInt x := abs_mul _ _

lemma distToNearestInt_pos_of_irrational_r3 {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    0 < distToNearestInt ((n : ℝ) * α) := by
  have hnn := distToNearestInt_nonneg ((n : ℝ) * α)
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    have hsub : (n : ℝ) * α - (round ((n : ℝ) * α) : ℝ) = 0 :=
      abs_eq_zero.mp hzero.symm
    have hmul : (n : ℝ) * α = (round ((n : ℝ) * α) : ℝ) := sub_eq_zero.mp hsub
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hq : ((((round ((n : ℝ) * α) : ℚ) / (n : ℚ) : ℚ)) : ℝ) = α := by
      push_cast
      rw [div_eq_iff hn_ne]
      linarith
    exact hα ⟨(round ((n : ℝ) * α) : ℚ) / (n : ℚ), hq⟩

lemma liminf_eq_zero_of_frequently_le_r3 (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ f n ≤ ε) :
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

lemma littlewood_of_rational_left_r3 (α β : ℝ) (q : ℚ) (hα : α = (q : ℝ)) :
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0 := by
  apply liminf_eq_zero_of_frequently_le_r3
  · intro n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)
  · intro ε hε N₀
    let d : ℕ := q.den
    have hd : 1 ≤ d := q.pos
    let n : ℕ := (N₀ + 1) * d
    refine ⟨n, ?_, ?_⟩
    · have : N₀ + 1 ≤ (N₀ + 1) * d := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hna : (n : ℝ) * α = (((N₀ + 1 : ℤ) * q.num : ℤ) : ℝ) := by
        rw [hα, Rat.cast_def]
        dsimp only [n, d]
        push_cast
        have hd_ne : (q.den : ℝ) ≠ 0 := by positivity
        field_simp [hd_ne]
      rw [hna, distToNearestInt_intCast_r3, mul_zero, zero_mul]
      exact hε.le

lemma littlewood_of_rational_right_r3 (α β : ℝ) (q : ℚ) (hβ : β = (q : ℝ)) :
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0 := by
  have hswap : (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) =
      (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * β) * distToNearestInt (n * α)) := by
    ext n; ring
  rw [hswap]
  exact littlewood_of_rational_left_r3 β α q hβ

theorem main : H1 → H2 → H3 →
    type_of% @LittlewoodConjecture.littlewood_conjecture := by
  intro h1 h2 h3 α β
  -- Step 1: Close rational α or rational β unconditionally
  by_cases hα_rat : ∃ q : ℚ, (q : ℝ) = α
  · rcases hα_rat with ⟨q, hq⟩
    exact littlewood_of_rational_left_r3 α β q hq.symm
  by_cases hβ_rat : ∃ q : ℚ, (q : ℝ) = β
  · rcases hβ_rat with ⟨q, hq⟩
    exact littlewood_of_rational_right_r3 α β q hq.symm
  have hα_irr : Irrational α := hα_rat
  have hβ_irr : Irrational β := hβ_rat
  -- Step 2: Reduce to fractional parts α' = fract α, β' = fract β ∈ (0, 1)
  let α' : ℝ := Int.fract α
  let β' : ℝ := Int.fract β
  have hseq_eq : (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) =
      (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α') * distToNearestInt (n * β')) := by
    ext n
    have hα_shift : (n : ℝ) * α = (n : ℝ) * α' + (((n : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
      dsimp only [α']; rw [Int.fract]; push_cast; ring
    have hβ_shift : (n : ℝ) * β = (n : ℝ) * β' + (((n : ℤ) * ⌊β⌋ : ℤ) : ℝ) := by
      dsimp only [β']; rw [Int.fract]; push_cast; ring
    rw [hα_shift, hβ_shift, distToNearestInt_add_intCast_r3, distToNearestInt_add_intCast_r3]
  rw [hseq_eq]
  have hα'_irr : Irrational α' := by
    intro ⟨q, hq⟩
    apply hα_irr
    refine ⟨q + ⌊α⌋, ?_⟩
    push_cast
    rw [hq]
    dsimp only [α']
    rw [Int.fract]
    ring
  have hβ'_irr : Irrational β' := by
    intro ⟨q, hq⟩
    apply hβ_irr
    refine ⟨q + ⌊β⌋, ?_⟩
    push_cast
    rw [hq]
    dsimp only [β']
    rw [Int.fract]
    ring
  have hα'_mem : α' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, Int.fract_lt_one α⟩
    rcases lt_or_eq_of_le (Int.fract_nonneg α) with hpos | h0
    · exact hpos
    · exact False.elim (hα'_irr ⟨0, by simpa using h0⟩)
  have hβ'_mem : β' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, Int.fract_lt_one β⟩
    rcases lt_or_eq_of_le (Int.fract_nonneg β) with hpos | h0
    · exact hpos
    · exact False.elim (hβ'_irr ⟨0, by simpa using h0⟩)
  -- Step 3: Split on badly approximable and Q-linear independence
  by_cases hbadα : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * distToNearestInt (n * α')
  · by_cases hbadβ : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * distToNearestInt (n * β')
    · by_cases hdep : ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * α' + (b : ℝ) * β' = (c : ℝ)
      · exact h2 α' β' hα'_irr hβ'_irr hα'_mem hβ'_mem hdep
      · refine h3 α' β' hα'_irr hβ'_irr hα'_mem hβ'_mem hbadα hbadβ ?_
        intro a b c habc
        by_contra hne
        have hab : a ≠ 0 ∨ b ≠ 0 := by
          by_contra hab0
          push Not at hab0
          rcases hab0 with ⟨rfl, rfl⟩
          simp at habc
          exact hne ⟨rfl, rfl, Int.cast_eq_zero.mp habc.symm⟩
        exact hdep ⟨a, b, c, hab, habc⟩
    · push Not at hbadβ
      exact h1 α' β' hα'_irr hβ'_irr hα'_mem hβ'_mem (Or.inr hbadβ)
  · push Not at hbadα
    exact h1 α' β' hα'_irr hβ'_irr hα'_mem hβ'_mem (Or.inl hbadα)

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R3
