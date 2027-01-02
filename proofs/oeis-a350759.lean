import OMAStatements.S_oeis_a350759
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

namespace OeisA350759Proof

open OMA.S_oeis_a350759 Finset
open scoped Nat

private def hMul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℤ) * f j * g (n - j)

private def q : ℕ → ℕ → ℤ
  | 0 => fun n => if n = 0 then 1 else 0
  | k + 1 => hMul F (q k)

private lemma hMul_succ (f g : ℕ → ℤ) (n : ℕ) :
    hMul f g (n + 1) = hMul (fun m => f (m + 1)) g n + hMul f (fun m => g (m + 1)) n := by
  simp only [hMul, mul_assoc]
  rw [sum_choose_succ_mul (fun i j => f i * g j), add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.sub_add_comm (mem_range_succ_iff.1 hj)]

private lemma hMul_left_comm : ∀ (n : ℕ) (a b c : ℕ → ℤ),
    hMul a (hMul b c) n = hMul b (hMul a c) n
  | 0, a, b, c => by simp [hMul, mul_left_comm]
  | n + 1, a, b, c => by
    have h (f g : ℕ → ℤ) : (fun m => hMul f g (m + 1)) =
        hMul (fun m => f (m + 1)) g + hMul f (fun m => g (m + 1)) := funext (hMul_succ f g)
    have add (f g g' : ℕ → ℤ) : hMul f (g + g') n = hMul f g n + hMul f g' n := by
      simp [hMul, mul_add, sum_add_distrib]
    rw [hMul_succ, hMul_succ, h b c, h a c, add, add, hMul_left_comm n (fun m => a (m + 1)),
      hMul_left_comm n a (fun m => b (m + 1)), hMul_left_comm n a b]
    ring

private lemma hMul_q_zero (f : ℕ → ℤ) (n : ℕ) : hMul f (q 0) n = f n := by
  rw [hMul, sum_eq_single n]
  · simp [q]
  · intro j hj hne
    simp [q, show n - j ≠ 0 by simp at hj; omega]
  · simp

private lemma q_succ : ∀ k n : ℕ, q (k + 1) (n + 1) = (k + 1) * hMul (fun m => F (m + 1)) (q k) n
  | 0, n => by
    show hMul F (q 0) (n + 1) = _
    rw [hMul_q_zero, hMul_q_zero]
    simp
  | k + 1, n => by
    have h : (fun m => q (k + 1) (m + 1)) =
        fun m => (k + 1 : ℤ) * hMul (fun i => F (i + 1)) (q k) m := funext (q_succ k)
    have smul (c : ℤ) (f g : ℕ → ℤ) : hMul f (fun m => c * g m) n = c * hMul f g n := by
      simp [hMul, mul_sum, mul_left_comm, mul_assoc]
    show hMul F (q (k + 1)) (n + 1) = _
    rw [hMul_succ, h, smul (k + 1) F (hMul (fun i => F (i + 1)) (q k)),
      hMul_left_comm n F _ (q k)]
    show hMul (fun m => F (m + 1)) (q (k + 1)) n +
      (k + 1) * hMul (fun m => F (m + 1)) (q (k + 1)) n = _
    push_cast
    ring

private lemma q_vanish : ∀ k n : ℕ, n < 2 * k → q k n = 0
  | 0, _, h => by omega
  | k + 1, n, h => by
    rw [q, hMul]
    refine sum_eq_zero fun j hj => ?_
    rcases j with _ | _ | j
    · simp [F]
    · simp [F]
    · rw [q_vanish k _ (by have := mem_range.1 hj; omega), mul_zero]

private lemma b_eq (n : ℕ) : ∀ N, n < N → (b n : ℚ) = ∑ k ∈ range N, (q k n : ℚ) / k ! := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro N h
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [sum_range_succ']
  cases n with
  | zero => simp [b, egfExp, q, hMul, F]
  | succ n =>
    have step : ∀ k ∈ range M, (q (k + 1) (n + 1) : ℚ) / (k + 1)! =
        ∑ j ∈ range (n + 1), (n.choose j : ℚ) * F (j + 1) * (q k (n - j) / k !) := fun k _ => by
      rw [q_succ, hMul, Nat.factorial_succ]
      push_cast
      rw [mul_div_mul_left _ _ (by positivity : (k + 1 : ℚ) ≠ 0), sum_div]
      exact sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [sum_congr rfl step, sum_comm, show q 0 (n + 1) = 0 from rfl, Int.cast_zero, zero_div,
      add_zero, b, egfExp, Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, ← ih (n - j) (by omega) M (by omega)]
    push_cast [b]
    ring

private lemma b_prime {p : ℕ} [Fact p.Prime] : (b p : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have key : ((p - 1)! : ℤ) * b p = ∑ k ∈ range p, (((p - 1)! / k ! : ℕ) : ℤ) * q k p := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, b_eq p (p + 1) (by omega), sum_range_succ,
      q_vanish p p (by have := hp.pos; omega), Int.cast_zero, zero_div, add_zero, mul_sum,
      Int.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial (by simp at hk; omega))]
    ring
  have h0 : ((p - 1)! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    have := hp.two_le
    omega
  replace key := congrArg (Int.cast : ℤ → ZMod p) key
  rw [Int.cast_sum, sum_eq_single 1] at key
  · rw [Nat.factorial_one, Nat.div_one, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      show q 1 p = F p from hMul_q_zero F p] at key
    rw [mul_left_cancel₀ h0 key]
    simp [F, hp.ne_zero, ZMod.pow_card]
  · intro k _ hk
    match k, hk with
    | 0, _ => simp [q, hp.ne_zero]
    | k + 2, _ =>
      rw [Int.cast_mul, q, hMul, Int.cast_sum, sum_eq_zero, mul_zero]
      intro j hj
      rcases j.eq_zero_or_pos with rfl | h0
      · simp [F]
      rcases (mem_range_succ_iff.1 hj).eq_or_lt with rfl | h
      · simp [q, hMul, F]
      · simp [(ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self h0.ne' h)]
  · exact fun h => absurd (mem_range.2 hp.one_lt) h

private lemma b_succ {p : ℕ} [Fact p.Prime] : (b (p + 1) : ZMod p) = 0 := by
  rw [b, egfExp, Int.cast_sum]
  refine sum_eq_zero fun ⟨j, hj⟩ _ => ?_
  rcases j with _ | j
  · simp [F]
  rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with h | h
  · rw [show F (j + 1 + 1) = (-1) ^ p * p by
      rw [h, F, if_neg p.succ_ne_zero]; push_cast; ring]
    simp
  · simp [(ZMod.natCast_eq_zero_iff _ _).2
      ((Fact.out : p.Prime).dvd_choose_self j.succ_ne_zero h)]

private lemma stirling1_eq (R : Type*) [CommRing R] : ∀ n k : ℕ,
    (stirling1 n k : R) = (∏ i ∈ range n, (Polynomial.X - Polynomial.C (i : R))).coeff k
  | 0, k => by cases k <;> simp [stirling1, Polynomial.coeff_one]
  | n + 1, 0 => by
    rw [prod_range_succ, Polynomial.mul_coeff_zero, ← stirling1_eq R n]
    cases n <;> simp [stirling1]
  | n + 1, k + 1 => by
    rw [prod_range_succ, Polynomial.coeff_mul_X_sub_C, ← stirling1_eq R n, ← stirling1_eq R n,
      stirling1]
    push_cast
    ring

private lemma a_mod {p : ℕ} [Fact p.Prime] : (a p : ZMod p) = 1 ∧ (a (p + 1) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hs (k : ℕ) : (stirling1 p k : ZMod p) =
      (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).coeff k := by
    rw [stirling1_eq]
    congr 1
    have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hr
    have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (Polynomial.monic_X_pow_sub (p := (Polynomial.X : Polynomial (ZMod p))) (n := p)
        (by simpa using hp.one_lt))
      (by rw [hr, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]; exact ZMod.card p)
    rw [hr] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [← Fin.prod_univ_eq_prod_range]
    exact (prod_congr rfl fun i _ => by
      rw [show ((i : ℕ) : ZMod (m + 1)) = i from ZMod.natCast_zmod_val (n := m + 1) i]).trans h
  have h1 (k : ℕ) : (stirling1 (p + 1) (k + 1) : ZMod p) = stirling1 p k := by simp [stirling1]
  have b1 : b 1 = 0 := by simp [b, egfExp, F]
  have b2 : b 2 = -1 := by simp [b, egfExp, F, Fin.sum_univ_two]
  constructor
  · simp [a, hs, Polynomial.coeff_X_pow, Polynomial.coeff_X, mul_sub, sum_sub_distrib, hp.pos,
      b_prime, b1]
  · rw [a, Int.cast_sum, sum_range_succ']
    simp [h1, hs, Polynomial.coeff_X_pow, Polynomial.coeff_X, mul_sub, sum_sub_distrib, hp.pos,
      b_succ, b2, show stirling1 (p + 1) 0 = 0 from rfl]

end OeisA350759Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a350759.main := by
  intro p hp
  have := Fact.mk hp
  obtain ⟨h1, h2⟩ := OeisA350759Proof.a_mod (p := p)
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [h1, h2, one_add_one_eq_two]
