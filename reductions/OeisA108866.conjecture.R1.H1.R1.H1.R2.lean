import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1

/-
# Four separated moments for Ordowski's square test

-- Credit: @djinyus
-- Source: https://oeis.org/A108866 (Thomas Ordowski)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/114133
-- Credit: @alecdibble (valuation helpers and sum_ranges from that reduction)

Multiplying by p² makes the test a congruence modulo p⁶. Write each
unit index as pj+b. Geometric division of its denominator through degree
three separates j and b, so only a fixed number of length-p sums remain.
In modular evaluation cancel the last multiple of p before division.
The error estimate and the equivalence below hold for every prime.

A modular check of the expression E gives E/p⁴ modulo p equal to 1616
and 1840934 for p = 16843 and 2124679 respectively. These numerical
checks are not used in the proof.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R1_H1_R2
open OeisA108866 Finset

private theorem val_add {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : ((x + y) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

private theorem val_sum {p : ℕ} [Fact p.Prime] {v : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (h : ∀ i ∈ s, ((f i) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) :
    ((∑ i ∈ s, f i) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact val_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem val_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ a ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ b ≤ padicValRat p q})) :
    ((x*y) ∈ {q : ℚ | q = 0 ∨ (a+b) ≤ padicValRat p q}) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hz : x*y = 0
  · exact Or.inl hz
  exact Or.inr (by rw [padicValRat.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]; omega)

private theorem nat_val_at_least_zero (p k : ℕ) : ((k : ℚ) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
  Or.inr (zero_le_padicValRat_of_nat k)

private theorem inverse_nat_val {p k : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    (((k : ℚ)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk, Nat.cast_zero, neg_zero]

private theorem inverse_nat_pow_val {p k j : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    ((((k : ℚ)^j)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
  right
  rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk,
    Nat.cast_zero, mul_zero, neg_zero]

private theorem val_neg {p : ℕ} {j : ℤ} {x : ℚ} (h : (x ∈ {q : ℚ | q = 0 ∨ j ≤ padicValRat p q})) :
    ((-x) ∈ {q : ℚ | q = 0 ∨ j ≤ padicValRat p q}) := by
  rcases h with rfl | h
  · exact Or.inl (neg_zero)
  right
  simpa only [padicValRat.neg] using h

private theorem vSub {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : ((x-y) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  simpa only [sub_eq_add_neg] using val_add hx (val_neg hy)

private theorem vP {p n : ℕ} [Fact p.Prime] : (((p : ℚ)^n) ∈ {q : ℚ | q = 0 ∨ (n : ℤ) ≤ padicValRat p q}) := by
  right
  rw [padicValRat.pow, padicValRat.of_nat, padicValNat_self, Nat.cast_one, mul_one]

private theorem sum_ranges (f : ℕ → ℚ) (p m : ℕ) :
    (∑ i ∈ Finset.range (p*m), f (i+1)) =
      ∑ j ∈ Finset.range m, ∑ b ∈ Finset.range p, f (p*j+(b+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1

private theorem unit_error {p : ℕ} [Fact p.Prime] (j b : ℕ) (hb : 0 < b) (hlt : b < p) :
    (p : ℚ)^2 * ((2 : ℚ)^(p*j+b) / ((p*j+b : ℕ) : ℚ)) -
      (∑ d ∈ range 4, ((p : ℚ)^2 * ((2 : ℚ)^p)^j * (-(p : ℚ)*j)^d) *
        ((2 : ℚ)^b / (b : ℚ)^(d+1))) ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
  have nb : ¬ p ∣ b := fun h => hlt.not_ge (Nat.le_of_dvd hb h)
  have nx : ¬ p ∣ p*j+b :=
    fun h => nb ((Nat.dvd_add_iff_right (dvd_mul_right p j)).2 h)
  have hn : (b : ℚ) ≠ 0 := by positivity
  have hp : (p : ℚ)*(j : ℚ)+(b : ℚ) ≠ 0 := by positivity
  have val := val_mul (vP (p := p) (n := 6))
    (val_mul (nat_val_at_least_zero p (2^(p*j+b)*j^4))
      (val_mul (inverse_nat_pow_val (j := 4) nb) (inverse_nat_val nx)))
  change (p : ℚ)^6 * (↑(2^(p*j+b)*j^4 : ℕ) *
    (((b : ℚ)^4)⁻¹ * ((p*j+b : ℕ) : ℚ)⁻¹)) ∈
      {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} at val
  convert val using 1
  simp only [sum_range_succ,sum_range_zero]
  push_cast
  rw [pow_add (2 : ℚ) (p*j) b,pow_mul]
  field_simp
  ring

private theorem blocks {p : ℕ} (hp : 0 < p) :
    (p : ℚ)^2 * ratExpression (p^2) =
      (-2 + ∑ j ∈ range p, (p : ℚ) * (((2 : ℚ)^p)^(j+1) / ((j+1 : ℕ) : ℚ))) +
      ∑ j ∈ range p, ∑ i ∈ range (p-1),
        (p : ℚ)^2 * ((2 : ℚ)^(p*j+(i+1)) / ((p*j+(i+1) : ℕ) : ℚ)) := by
  rw [ratExpression,if_pos (by positivity),mul_add]
  rw [show (p : ℚ)^2 * (-2 / ((p^2 : ℕ) : ℚ)) = -2 by push_cast; field_simp]
  let F := fun k : ℕ => (2 : ℚ)^k / (k : ℚ)
  have fixed (i : ℕ) : (2 : ℚ)^(i+1) / ((i : ℚ)+1) = F (i+1) := by simp [F]
  simp_rw [fixed]
  rw [sq p,sum_ranges F,mul_sum,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have last : ∑ b ∈ range p, F (p*j+(b+1)) =
      (∑ b ∈ range (p-1), F (p*j+(b+1))) + F (p*(j+1)) := by
    have e := sum_range_succ (fun b => F (p*j+(b+1))) (p-1)
    rw [Nat.sub_add_cancel hp,← Nat.mul_succ] at e
    exact e
  rw [last,mul_add,mul_sum,add_comm]
  congr 1
  unfold F
  rw [pow_mul]
  push_cast
  field_simp

private theorem scaled_iff {p : ℕ} [hp : Fact p.Prime] (z : ℚ) :
    z.num ≡ 0 [ZMOD (((p^2 : ℕ) : ℤ)^2)] ↔
      (p : ℚ)^2 * z ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := mt Rat.num_eq_zero.mp hz
  have pn : (p : ℚ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,← pow_mul]
  change (p : ℤ)^4 ∣ z.num ↔ (p : ℚ)^2 * z = 0 ∨ 6 ≤ padicValRat p ((p : ℚ)^2*z)
  rw [or_iff_right (mul_ne_zero pn hz),padicValRat.mul pn hz,padicValRat.pow,
    padicValRat.self hp.out.one_lt,padicValRat_def]
  constructor
  · intro h
    have h1 := (dvd_pow_self (p : ℤ) (by decide : 4 ≠ 0)).trans h
    have hd : p ∣ z.num.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1)
    have cop := z.reduced
    have den := padicValNat.eq_zero_of_not_dvd (p := p)
      (fun he => hp.out.not_dvd_one (cop ▸ Nat.dvd_gcd hd he))
    have h4 := ((padicValInt_dvd_iff (p := p) 4 z.num).mp h).resolve_left hn
    omega
  · intro h
    exact (padicValInt_dvd_iff (p := p) 4 z.num).mpr (.inr (by omega))

private theorem separate (m n : ℕ) (a b : ℕ → ℕ → ℚ) :
    (∑ d ∈ range 4, (∑ j ∈ range m, a d j) * (∑ i ∈ range n, b d i)) =
      ∑ j ∈ range m, ∑ i ∈ range n, ∑ d ∈ range 4, a d j * b d i := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- All indices on the right are bounded by p, even for the full p⁶ test. -/
theorem square_test {p : ℕ} (hp : p.Prime) :
    let X := (2 : ℚ)^p
    let A := fun d : ℕ => ∑ j ∈ range p, (p : ℚ)^2 * X^j * (-(p : ℚ)*j)^d
    let B := fun d : ℕ => ∑ i ∈ range (p-1), (2 : ℚ)^(i+1) / ((i+1 : ℕ) : ℚ)^(d+1)
    let E := (-2 + ∑ j ∈ range p, (p : ℚ) * (X^(j+1) / ((j+1 : ℕ) : ℚ))) +
      ∑ d ∈ range 4, A d * B d
    (ratExpression (p^2)).num ≡ 0 [ZMOD (((p^2 : ℕ) : ℤ)^2)] ↔
      E = 0 ∨ 6 ≤ padicValRat p E := by
  intro X A B E
  let inst : Fact p.Prime := ⟨hp⟩
  let a := fun d j : ℕ => (p : ℚ)^2 * X^j * (-(p : ℚ)*j)^d
  let b := fun d i : ℕ => (2 : ℚ)^(i+1) / ((i+1 : ℕ) : ℚ)^(d+1)
  have sep : (∑ d ∈ range 4, A d * B d) =
      ∑ j ∈ range p, ∑ i ∈ range (p-1), ∑ d ∈ range 4, a d j * b d i :=
    separate p (p-1) a b
  have err : (p : ℚ)^2 * ratExpression (p^2) - E ∈
      {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
    unfold E X
    rw [blocks hp.pos,sep,add_sub_add_left_eq_sub,← sum_sub_distrib]
    apply val_sum
    intro j _
    rw [← sum_sub_distrib]
    refine val_sum _ _ (fun i hi => ?_)
    exact unit_error j (i+1) (by omega) (by have := mem_range.mp hi; omega)
  rw [scaled_iff]
  constructor
  · intro h
    have := vSub h err
    rw [sub_sub_cancel] at this
    exact this
  · intro h
    have := val_add err (show E ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} from h)
    rw [sub_add_cancel] at this
    exact this

/-- Wolstenholme primes of exact harmonic order three. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    padicValRat p (∑ i ∈ range (p-1), 1 / ((i+1 : ℕ) : ℚ)) = 3 →
    let X := (2 : ℚ)^p
    let A := fun d : ℕ => ∑ j ∈ range p, (p : ℚ)^2 * X^j * (-(p : ℚ)*j)^d
    let B := fun d : ℕ => ∑ i ∈ range (p-1), (2 : ℚ)^(i+1) / ((i+1 : ℕ) : ℚ)^(d+1)
    let E := (-2 + ∑ j ∈ range p, (p : ℚ) * (X^(j+1) / ((j+1 : ℕ) : ℚ))) +
      ∑ d ∈ range 4, A d * B d
    E ≠ 0 ∧ padicValRat p E < 6

/-- The exceptional higher-order branch. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    4 ≤ padicValRat p (∑ i ∈ range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    let X := (2 : ℚ)^p
    let A := fun d : ℕ => ∑ j ∈ range p, (p : ℚ)^2 * X^j * (-(p : ℚ)*j)^d
    let B := fun d : ℕ => ∑ i ∈ range (p-1), (2 : ℚ)^(i+1) / ((i+1 : ℕ) : ℚ)^(d+1)
    let E := (-2 + ∑ j ∈ range p, (p : ℚ) * (X^(j+1) / ((j+1 : ℕ) : ℚ))) +
      ∑ d ∈ range 4, A d * B d
    E ≠ 0 ∧ padicValRat p E < 6

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1_H1_R1.H1 := by
  intro h₁ h₂ p hp large hw pass
  have he := Iff.mp (square_test hp) pass
  rcases hw.eq_or_lt with h|h
  · obtain ⟨hne,hlt⟩ := h₁ p hp large h.symm
    exact hlt.not_ge (Or.resolve_left he hne)
  · obtain ⟨hne,hlt⟩ := h₂ p hp large (by omega)
    exact hlt.not_ge (Or.resolve_left he hne)

end OMA.R_OeisA108866_conjecture_R1_H1_R1_H1_R2
