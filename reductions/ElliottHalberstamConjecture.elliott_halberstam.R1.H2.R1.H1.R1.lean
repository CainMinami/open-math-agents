import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1_H2_R1
import Mathlib

-- Reduction ElliottHalberstamConjecture.elliott_halberstam.R1.H2.R1.H1.R1
-- Credit: @kumagi

/-!
# The endpoint via signed factorial moments

Classical Bombieri–Vinogradov has a logarithmic gap at the top.
H1 keeps this gap. H2 is a separate open input only on the omitted
interval, with no maximum and no absolute values. Write t for the
prime count in a reduced class and u for π(x)/φ(q). The kth falling
factorial of t counts ordered tuples of k distinct primes in the class.
H2 combines these correlations with the coefficients of the monic
fourth Charlier polynomial.

We absorb repeated-prime terms using only spacing in a progression.
The fourth power mean inequality gives the endpoint including the maximum
over classes. The signed estimate is sufficient, possibly stronger
than the target. In particular H2 is not claimed as a consequence of
the classical theorem.
-/

open Finset Filter ElliottHalberstamConjecture

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1_H2_R1_H1_R1

/-- Classical range, with a log loss in the cutoff. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, 1 ≤ B ∧ ∀ᶠ x : ℕ in atTop,
    (∑ q ∈ (Icc 1 x.sqrt).filter (fun q : ℕ => (q : ℝ) * Real.log x ^ B ≤ x.sqrt), E x q)
      ≤ (x : ℝ) / (2 * Real.log x ^ m)

/-- Signed correlation estimate on the top interval only. -/
def H2 : Prop :=
  ∀ B r : ℕ, 1 ≤ B → ∀ᶠ x : ℕ in atTop,
    (∑ q ∈ (Icc 1 x.sqrt).filter (fun q : ℕ => ¬ (q : ℝ) * Real.log x ^ B ≤ x.sqrt),
      if h : 0 < q then
        letI : NeZero q := ⟨h.ne'⟩
        ∑ a : (ZMod q)ˣ,
          let t : ℝ := x.primeCountingMod q a
          let u : ℝ := (x.primeCounting : ℝ) / q.totient
          t*(t-1)*(t-2)*(t-3) - 4*u*t*(t-1)*(t-2) +
            6*u^2*t*(t-1) - 4*u^3*t + u^4
      else 0) ≤ (x.sqrt : ℝ) * (x : ℝ)^2 / Real.log x ^ r

theorem classSize (x q : ℕ) (a : ZMod q) :
    x.primeCountingMod q a ≤ x / q + 1 := by
  unfold Nat.primeCountingMod
  rw [← card_range (x / q + 1)]
  apply card_le_card_of_injOn (fun n => n / q)
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1))))
  · intro m hm n hn he
    have hz := (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hr : m % q = n % q := (ZMod.natCast_eq_natCast_iff m n q).mp hz
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n := by rw [hr,he,Nat.mod_add_div]

/-- The cost for a single class is quadratic in its actual size.
The bound is uniform in the centering parameter. -/
theorem factorialBound (n : ℕ) (u : ℝ) :
    let t : ℝ := n
    |t-u|^4 ≤ 2*(t*(t-1)*(t-2)*(t-3) - 4*u*t*(t-1)*(t-2) +
      6*u^2*t*(t-1) - 4*u^3*t + u^4) + 100*t^2 := by
  dsimp only
  rw [(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs]
  have h : (n : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show n ≤ n^2 by cases n with
      | zero => simp
      | succ k => rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega))
  linarith only [sq_nonneg (((n:ℝ)-u)^2-7*n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ((n:ℝ)-u+4)),
    h, Nat.cast_nonneg (α := ℝ) n]

private theorem classSquares (x q : ℕ) [NeZero q] (hq : q ≤ x) :
    (∑ a : (ZMod q)ˣ, (x.primeCountingMod q a : ℝ)^2) ≤ 4*(x : ℝ)^2 / q := by
  have hpos : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht (a : (ZMod q)ˣ) : (x.primeCountingMod q a : ℝ) ≤ 2*x / q := by
    apply (le_div_iff₀ hpos).mpr
    have h : x.primeCountingMod q a * q ≤ 2*x := by
      apply (Nat.mul_le_mul_right q (classSize x q a)).trans
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self x q
      omega
    exact_mod_cast h
  calc
    _ ≤ ∑ _a : (ZMod q)ˣ, (2*(x:ℝ)/q)^2 :=
      sum_le_sum (fun a _ => pow_le_pow_left₀ (by positivity) (ht a) _)
    _ = (q.totient : ℝ)*(2*(x:ℝ)/q)^2 := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ ≤ (q : ℝ)*(2*(x:ℝ)/q)^2 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.totient_le q) (sq_nonneg _)
    _ = _ := by field_simp; ring

private theorem errorBound (x q : ℕ) (hq : 0 < q) (hqx : q ≤ x) :
    E x q ^ 4 ≤ 2 * (if h : 0 < q then
        letI : NeZero q := ⟨h.ne'⟩
        ∑ a : (ZMod q)ˣ,
          let t : ℝ := x.primeCountingMod q a
          let u : ℝ := (x.primeCounting : ℝ) / q.totient
          t*(t-1)*(t-2)*(t-3) - 4*u*t*(t-1)*(t-2) +
            6*u^2*t*(t-1) - 4*u^3*t + u^4
      else 0) + 400 * (x:ℝ)^2 / q := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [dif_pos hq]
  let u := (x.primeCounting : ℝ) / q.totient
  let t (a : (ZMod q)ˣ) : ℝ := x.primeCountingMod q a
  obtain ⟨a,ha⟩ := Finite.exists_max (fun b => |t b-u|)
  have he : E x q = |t a-u| :=
    le_antisymm (ciSup_le ha) (le_ciSup (Set.finite_range (fun b => |t b-u|)).bddAbove a)
  rw [he]
  have ht := classSquares x q hqx
  calc
    _ ≤ ∑ b : (ZMod q)ˣ, |t b-u|^4 :=
      single_le_sum (f := fun b => |t b-u|^4) (fun _ _ => by positivity) (mem_univ a)
    _ ≤ ∑ b : (ZMod q)ˣ, (2*(t b*(t b-1)*(t b-2)*(t b-3) - 4*u*t b*(t b-1)*(t b-2) +
          6*u^2*t b*(t b-1) - 4*u^3*t b + u^4) + 100*(t b)^2) :=
      sum_le_sum (fun b _ => factorialBound (x.primeCountingMod q b) u)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 100)).trans_eq (by ring)

private theorem errorNonneg (x q : ℕ) (_hq : 0 < q) : 0 ≤ E x q := by
  let : NeZero q := ⟨_hq.ne'⟩
  unfold E
  exact le_trans (abs_nonneg _) (le_ciSup
    (Set.finite_range (fun a : (ZMod q)ˣ =>
      |(x.primeCountingMod q a : ℝ) - (x.primeCounting : ℝ)/q.totient|)).bddAbove 1)

private theorem logSmall (r : ℕ) :
    ∀ᶠ x : ℕ in atTop, Real.log (x:ℝ)^r ≤ (x.sqrt:ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := r*2)).def
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with x hx hx'
  have he : (Real.log (x:ℝ)^r)^2 ≤ (1/4)*(x:ℝ) := by
    simpa only [id_eq,Real.norm_eq_abs,pow_mul,abs_of_nonneg (sq_nonneg (Real.log (x:ℝ)^r)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)] using hx
  have hs : (x:ℝ) < ((x.sqrt:ℝ)+1)^2 := by
    rw [sq]; exact_mod_cast Nat.lt_succ_sqrt x
  have hq : (1:ℝ) ≤ x.sqrt := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ x from hx'))
  nlinarith [sq_nonneg ((x.sqrt:ℝ)-1)]

private theorem scaleBound (X Q L : ℝ) (m : ℕ) (hq : Q^2 ≤ X)
    (hl : 6432 ≤ L) :
    Q^3 * (402 * Q * X^2 / L^(4*m+1)) ≤ (X/(2*L^m))^4 := by
  have hp : 0 < L := by linarith
  have h4 : Q^4 ≤ X^2 := by
    rw [show Q^4 = (Q^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hq 2
  calc
    _ = (402/L) * Q^4 * X^2 / (L^m)^4 := by
      rw [pow_succ L (4*m), Nat.mul_comm 4 m, pow_mul L m 4]
      ring
    _ ≤ (1/16:ℝ) * X^2 * X^2 / (L^m)^4 := by
      have ha : 402/L ≤ (1/16:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
      gcongr
    _ = _ := by ring

theorem upperSum (x : ℕ) (S : Finset ℕ) (F : ℕ → ℝ) (L : ℝ) (m : ℕ)
    (hl : 6432 ≤ L) (hs : S ⊆ Icc 1 x.sqrt)
    (hcut : ∀ q ∈ S, L^(4*m+1) ≤ (q:ℝ))
    (hf : ∀ q ∈ S, E x q ^ 4 ≤ 2 * F q + 400 * (x:ℝ)^2 / q)
    (hsum : ∑ q ∈ S, F q ≤ (x.sqrt : ℝ) * (x:ℝ)^2 / L^(4*m+1)) :
    ∑ q ∈ S, E x q ≤ (x:ℝ) / (2 * L^m) := by
  have hp : 0 < L := by linarith
  have hc : (S.card:ℝ) ≤ x.sqrt := by
    exact_mod_cast (card_le_card hs).trans (by simp)
  have hfour : ∑ q ∈ S, E x q ^ 4 ≤ 402 * (x.sqrt:ℝ) * (x:ℝ)^2 / L^(4*m+1) := by
    calc
      _ ≤ ∑ q ∈ S, (2 * F q + 400 * (x:ℝ)^2 / L^(4*m+1)) := by
        apply sum_le_sum
        intro q hq
        exact (hf q hq).trans (add_le_add le_rfl
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (hcut q hq)))
      _ = 2*(∑ q ∈ S, F q) + (S.card:ℝ)*(400*(x:ℝ)^2 / L^(4*m+1)) := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      _ ≤ 2*((x.sqrt:ℝ)*(x:ℝ)^2 / L^(4*m+1)) +
          (x.sqrt:ℝ)*(400*(x:ℝ)^2 / L^(4*m+1)) := by gcongr
      _ = _ := by ring
  have hq : (x.sqrt:ℝ)^2 ≤ x := by rw [sq]; exact_mod_cast Nat.sqrt_le x
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (S.card:ℝ)^3 * ∑ q ∈ S, E x q^4 :=
      pow_sum_le_card_mul_sum_pow (f := E x) (fun q hq => errorNonneg x q (mem_Icc.mp (hs hq)).1) 3
    _ ≤ (x.sqrt:ℝ)^3 * (402 * (x.sqrt:ℝ) * (x:ℝ)^2 / L^(4*m+1)) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc _) hfour
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ _ := scaleBound _ _ _ _ hq hl

theorem main : H1 → H2 →
    OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1_H2_R1.H1 := by
  intro low high m
  obtain ⟨B,hB,hlow⟩ := low m
  apply eventually_atTop.1
  filter_upwards [hlow, high B (4*m+1) hB, logSmall (4*m+1+B),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (6432:ℝ))] with x hs hu hc hl
  change 6432 ≤ Real.log (x:ℝ) at hl
  let P := fun q : ℕ => (q:ℝ)*Real.log x ^ B ≤ x.sqrt
  let S := (Icc 1 x.sqrt).filter (fun q => ¬P q)
  have ht : S ⊆ Icc 1 x.sqrt := filter_subset _ _
  have hp : 0 < Real.log (x:ℝ) := by linarith
  have hcut : ∀ q ∈ S, Real.log x ^ (4*m+1) ≤ (q:ℝ) := by
    intro q hq
    have h : (x.sqrt:ℝ) < (q:ℝ)*Real.log x ^ B := lt_of_not_ge (mem_filter.mp hq).2
    rw [pow_add] at hc
    exact le_of_mul_le_mul_right (hc.trans h.le) (by positivity)
  rw [← sum_filter_add_sum_filter_not (Icc 1 x.sqrt) P (E x)]
  have he := upperSum x S _ _ m hl ht hcut (fun q hq =>
    errorBound x q (mem_Icc.mp (ht hq)).1
      ((mem_Icc.mp (ht hq)).2.trans (Nat.sqrt_le_self x))) hu
  exact (add_le_add hs he).trans_eq (by ring)

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1_H2_R1_H1_R1
