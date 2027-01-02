import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1`

Split of the minimal-parameter walk leaf of the reduction above (at the
minimal parameter `R = 4` of the four-mod-six branch: a trajectory of
the pure two-dimensional iteration whose seed sits inside the linear
envelope and whose coefficients are, from some row on, all at most five
must reach a unit coefficient) at the power-of-two rows.

At a row `k` with `k + 2 = 2 ^ a` the coefficient is
`gcd (x + R - 1) (2 ^ (a + 1))`, a divisor of a power of two; the slack
`E = 2 * k + R - 1 - x` satisfies `x + R - 1 = 2 * k + 2 * R - 2 - E`, so
`x + R - 1` is odd exactly when `E` is. An odd slack at such a row makes
the coefficient one — death is certain there. This case is proved inside
the main below; the remaining trajectory must carry an even slack at
every sufficiently large power-of-two row, and the residual leaf splits
by the residue of that slack modulo four:

* H1 — *eventually scans at the power-of-two rows*. If the slack is `0
  modulo 4` at every sufficiently large power-of-two row, the coefficient
  there is exactly two (a scan). Together with the eventually small
  coefficients this reaches a unit coefficient.
* H2 — *cofinally heavy even steps at the power-of-two rows*. If the slack
  is `2 modulo 4` at power-of-two rows cofinally, the coefficient there is
  at least four. Together with the eventually small coefficients this
  reaches a unit coefficient.

(The two residues are the only options for an even slack; the constant
`W = 2 * R - 6` is `2 modulo 4` on this branch — at the minimal parameter
`W = 2` —, so a slack `0 modulo 4` forces `W - E` to have exactly one
factor of two, and a slack `2 modulo 4` makes `W - E` divisible by four.)
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- The first coordinate of the pure iteration advances by one per row. -/
private theorem pure_fst {R k x : ℕ} : ∀ j : ℕ,
    ((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1
      = k + j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    dsimp only
    omega

/-- `k + 2` is bounded by the power `2 ^ (k + 2)`. -/
private theorem two_pow_ge_add_two (k : ℕ) : k + 2 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc k + 3 ≤ (k + 2) + (k + 2) := by omega
      _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := Nat.add_le_add ih ih
      _ = 2 ^ (k + 2) * 2 := by rw [Nat.mul_comm, Nat.two_mul]
      _ = 2 ^ (k + 3) := (Nat.pow_succ 2 (k + 2)).symm

/-- Composition of divisibility (with independent variables, so that the
rewriting below cannot loop through self-referential terms). -/
private theorem dvd_of_dvd_dvd {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨u * v, by rw [hv, hu, Nat.mul_assoc]⟩

/-- A divisor of `2 * n` whose gcd with `n` is one divides two. -/
private theorem dvd_two_of_dvd_two_mul {d n : ℕ} (h1 : Nat.gcd d n = 1)
    (h2 : d ∣ 2 * n) : d ∣ 2 := by
  have hd2 : d ∣ 2 * d := ⟨2, Nat.mul_comm 2 d⟩
  have hgd : d ∣ Nat.gcd (2 * n) (2 * d) := Nat.dvd_gcd h2 hd2
  rw [Nat.gcd_mul_left] at hgd
  rw [Nat.gcd_comm, h1, Nat.mul_one] at hgd
  exact hgd

/-- An odd number is coprime to every power of two. -/
private theorem gcd_one_of_odd_two_pow {m : ℕ} (hm : m % 2 = 1) :
    ∀ t : ℕ, Nat.gcd m (2 ^ t) = 1 := by
  intro t
  induction t with
  | zero => rw [Nat.pow_zero]; exact Nat.gcd_one_right m
  | succ t ih =>
    have hpt : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd1 : Nat.gcd m (2 ^ (t + 1)) ∣ m := Nat.gcd_dvd_left m (2 ^ (t + 1))
    have hd2 : Nat.gcd m (2 ^ (t + 1)) ∣ 2 * 2 ^ t := by
      rw [hpt]; exact Nat.gcd_dvd_right m (2 * 2 ^ t)
    have hgc : Nat.gcd (Nat.gcd m (2 ^ (t + 1))) (2 ^ t) = 1 := by
      have e1 : Nat.gcd (Nat.gcd m (2 ^ (t + 1))) (2 ^ t) ∣ m :=
        dvd_of_dvd_dvd (Nat.gcd_dvd_left (Nat.gcd m (2 ^ (t + 1))) (2 ^ t)) hd1
      have e2 : Nat.gcd (Nat.gcd m (2 ^ (t + 1))) (2 ^ t) ∣ 2 ^ t :=
        Nat.gcd_dvd_right (Nat.gcd m (2 ^ (t + 1))) (2 ^ t)
      have hsub := Nat.dvd_gcd e1 e2
      rw [ih] at hsub
      exact Nat.eq_one_of_dvd_one hsub
    have hdvd2 : Nat.gcd m (2 ^ (t + 1)) ∣ 2 := dvd_two_of_dvd_two_mul hgc hd2
    have hle : Nat.gcd m (2 ^ (t + 1)) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < Nat.gcd m (2 ^ (t + 1)) :=
      Nat.gcd_pos_of_pos_right m (Nat.two_pow_pos (t + 1))
    rcases Nat.eq_or_lt_of_le hle with heq2 | hlt
    · have h2m : 2 ∣ m := by rw [heq2] at hd1; exact hd1
      rw [Nat.mod_eq_zero_of_dvd h2m] at hm
      omega
    · have h1 : Nat.gcd m (2 ^ (t + 1)) ≤ 1 := by
        have h2 : Nat.gcd m (2 ^ (t + 1)) < Nat.succ 1 := hlt
        exact Nat.lt_succ_iff.mp h2
      exact Nat.le_antisymm h1 (Nat.succ_le_of_lt hpos)

/-- **Eventually small coefficients with scans at the power-of-two rows.**
If the seed sits inside the linear envelope, no coefficient of at least
six occurs from some row on, and the slack at every sufficiently large
power-of-two row is zero modulo four (the coefficient there is then
exactly two), a unit coefficient is reached. -/
def H1 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=4 → R=4 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∃ J : ℕ, ∀ j : ℕ, J ≤ (next^[j] (k,x)).1 →
        ¬ (6 ≤ coeff (next^[j] (k,x)))) →
      (∃ A : ℕ, ∀ a : ℕ, A ≤ a → k ≤ 2^a-2 ∧
        (2*(2^a-2)+R-1-(next^[2^a-2-k] (k,x)).2) % 4 = 0) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **Eventually small coefficients with heavy steps at the power-of-two
rows.** If the seed sits inside the linear envelope, no coefficient of at
least six occurs from some row on, and the slack at power-of-two rows is
two modulo four cofinally (the coefficient there is then at least four), a
unit coefficient is reached. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=4 → R=4 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∃ J : ℕ, ∀ j : ℕ, J ≤ (next^[j] (k,x)).1 →
        ¬ (6 ≤ coeff (next^[j] (k,x)))) →
      (∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ k ≤ 2^a-2 ∧
        (2*(2^a-2)+R-1-(next^[2^a-2-k] (k,x)).2) % 4 = 2) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **The reduction.** The minimal-parameter walk leaf of the reduction
above follows from the scan-at-powers leaf and the heavy-at-powers leaf;
the case of an odd slack at a power-of-two row is closed inside the
proof. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hscan hheavy R hR hReven hmod hR4
  refine fun k x hx henv hJ => ?_
  rcases Classical.em (∃ a : ℕ, 1 ≤ a ∧ k ≤ 2^a-2 ∧
      (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 2 = 1)
    with hodd | hodd
  · -- odd slack at a power-of-two row: the coefficient there is one
    obtain ⟨a, ha1, hak, hoddE⟩ := hodd
    show ∃ j : ℕ, Nat.gcd
      (((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).2+R-1)
      (2*((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1+4) = 1
    refine ⟨2^a-2-k, ?_⟩
    have hf := pure_fst (R := R) (k := k) (x := x) (2^a-2-k)
    have hp : 2^(a+1) = 2*2^a := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2a : (2:ℕ) ≤ 2^a := by
      rw [← Nat.pow_one (2:ℕ)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hrow : 2*((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).1+4 = 2^(a+1) := by
      rw [hf]; omega
    have hXodd : (((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2+R-1) % 2 = 1 := by
      omega
    rw [hrow]
    exact gcd_one_of_odd_two_pow hXodd (a+1)
  · -- even slack at every reachable power-of-two row
    have heven : ∀ a : ℕ, 1 ≤ a → k ≤ 2^a-2 →
        (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 2 = 0 := by
      intro a ha1 hak
      by_cases h : (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 2 = 1
      · exact absurd ⟨a, ha1, hak, h⟩ hodd
      · omega
    rcases Classical.em (∃ A : ℕ, ∀ a : ℕ, A ≤ a → k ≤ 2^a-2 ∧
        (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 4 = 0)
      with hA | hA
    · exact hscan R hR hReven hmod hR4 k x hx henv hJ hA
    · refine hheavy R hR hReven hmod hR4 k x hx henv hJ ?_
      intro A
      rcases Classical.em (∃ a : ℕ, A ≤ a ∧ k ≤ 2^a-2 ∧
          (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 4 = 2)
        with hex | hnex
      · exact hex
      · exfalso
        refine hA ⟨A + (k+2), ?_⟩
        intro a ha
        have hguard : k ≤ 2^a-2 := by
          have h1 : k + 2 ≤ 2 ^ (k + 2) := two_pow_ge_add_two k
          have h2 : 2 ^ (k + 2) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hne2 : (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 4 ≠ 2 := by
          intro he4
          exact hnex ⟨a, by omega, hguard, he4⟩
        have he := heven a (by omega) hguard
        have hlt : (2*(2^a-2)+R-1-((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[2^a-2-k] (k,x)).2) % 4 < 4 :=
          Nat.mod_lt _ (by decide)
        exact ⟨hguard, by omega⟩

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
