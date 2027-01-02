import OMAStatements.S_mo_237737
import Mathlib

open OMA.S_mo_237737

private lemma pell (n : ℕ) :
    let (x,y) := pellPair n
    0 < x ∧ 0 ≤ y ∧ y ≤ x ∧ Odd x ∧ |x^2 - 2*y^2| = 1 := by
  induction n with
  | zero => norm_num [pellPair, show Odd (1:ℤ) from odd_one]
  | succ n ih =>
    rw [pellPair]
    generalize pellPair n = t at *
    obtain ⟨x,y⟩ := t
    obtain ⟨p,q,_,⟨k,hk⟩,e⟩ := ih
    dsimp
    refine ⟨by omega,by omega,by omega,⟨k+y,by omega⟩,?_⟩
    rwa [show (x+2*y)^2-2*(x+y)^2 = -(x^2-2*y^2) by ring, abs_neg]

private lemma descend (x y : ℤ) (p : 0 ≤ x) (q : 0 ≤ y) (e : |x^2-2*y^2| = 1) :
    ∃ n, pellPair n = (x,y) := by
  have b := abs_le.mp e.le
  by_cases z : y = 0
  · subst y
    have : x = 1 := by
      by_cases h : x = 0
      · simp [h] at e
      have : 1 ≤ x := by omega
      nlinarith
    subst x
    exact ⟨0,rfl⟩
  have yp : 1 ≤ y := by omega
  have l : y ≤ x := by nlinarith
  have u : x < 2*y := by nlinarith
  obtain ⟨n,h⟩ := descend (2*y-x) (x-y) (by omega) (by omega)
    (by rwa [show (2*y-x)^2-2*(x-y)^2 = -(x^2-2*y^2) by ring, abs_neg])
  exact ⟨n+1,by simp only [pellPair,h,Prod.mk.injEq]; constructor <;> omega⟩
termination_by y.toNat
decreasing_by omega

private lemma factorBound (x y : ℤ) :
    |(x:ℝ) - y*Real.sqrt 2| * |(x:ℝ) + y*Real.sqrt 2| = ↑(|x^2-2*y^2| : ℤ) := by
  rw [← abs_mul]
  push_cast
  rw [mul_comm, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by norm_num), mul_comm _ (2:ℝ)]

private lemma normCriterion (q : ℤ) (hq : 0 < q) :
    qualifies q ↔ ∃ n, q = (pellPair n).2 := by
  have one : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have lo : (q:ℝ) < q*Real.sqrt 2 :=
    lt_mul_of_one_lt_right (by linarith) (by nlinarith [Real.sqrt_nonneg 2])
  have hi : (q:ℝ)*Real.sqrt 2 < q*(3/2:ℝ) :=
    mul_lt_mul_of_pos_left (by nlinarith [Real.sqrt_nonneg 2]) (by linarith)
  have test : qualifies q ↔ ∃ x : ℤ, Odd x ∧
      (q:ℝ) * |(x:ℝ) - q*Real.sqrt 2| < 1/2 := by
    have eq (k : ℤ) : |(q:ℝ) * (Real.sqrt 2 / 2) + 1/2 - k| =
        |((2*k-1:ℤ):ℝ) - q*Real.sqrt 2| / 2 := by
      push_cast
      rw [show (q:ℝ) * (Real.sqrt 2 / 2) + 1/2 - k =
        -((2*k-1:ℝ) - q*Real.sqrt 2) / 2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    constructor
    · rintro ⟨k,h⟩
      rw [eq,abs_of_pos (show (0:ℝ) < q by linarith)] at h
      exact ⟨2*k-1,⟨k-1,by omega⟩,by linarith⟩
    · rintro ⟨x,⟨k,hk⟩,h⟩
      refine ⟨k+1, ?_⟩
      rw [eq, abs_of_pos (show (0:ℝ) < q by linarith), show 2*(k+1)-1 = x by omega]
      linarith
  rw [test]
  constructor
  · rintro ⟨x,odd,h⟩
    have small : |(x:ℝ) - q*Real.sqrt 2| < 1/2 :=
      lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) one) h
    obtain ⟨l,u⟩ := abs_lt.mp small
    have xp : (0:ℝ) < x := by linarith
    have bound : |x^2 - 2*q^2| < (2:ℤ) := by
      have hh := mul_le_mul_of_nonneg_left
        (show |(x:ℝ) + q*Real.sqrt 2| ≤ 4*q by rw [abs_le]; constructor <;> linarith)
        (abs_nonneg ((x:ℝ) - q*Real.sqrt 2))
      rw [factorBound] at hh
      exact_mod_cast (show (↑(|x^2 - 2*q^2| : ℤ) : ℝ) < 2 by linarith)
    have parity := Int.odd_iff.mp (odd.pow (n := 2))
    obtain ⟨n,hn⟩ := descend x q (by exact_mod_cast xp.le) hq.le
      (by simp only [abs_eq_max_neg] at bound ⊢; omega)
    exact ⟨n, by rw [hn]⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨p,_,le,odd,e⟩ := pell n
    refine ⟨_,odd,?_⟩
    have b := factorBound (pellPair n).1 (pellPair n).2
    rw [e,Int.cast_one] at b
    have l : ((pellPair n).2:ℝ) ≤ (pellPair n).1 := by exact_mod_cast le
    have u := le_abs_self (((pellPair n).1:ℝ) + (pellPair n).2*Real.sqrt 2)
    by_contra! h
    nlinarith [abs_nonneg (((pellPair n).1:ℝ) - (pellPair n).2*Real.sqrt 2)]

theorem OMA.solution : type_of% @OMA.S_mo_237737.main := by
  have irr : Irrational (Real.sqrt 2 / 2) := by
    simpa using irrational_sqrt_two.div_natCast (m := 2) (by norm_num)
  refine ⟨irr, ?_, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro a b e
    by_cases h : a = 0
    · simp [h] at e
      have : (1:ℤ) = 2*b := by exact_mod_cast (show (1:ℝ) = 2*b by linarith)
      omega
    exact ((irr.intCast_mul h).add_intCast b).ne_rational 1 2 (by simpa using e.symm)
  · intro n
    simp only [pellPair]
    exact lt_add_of_pos_left _ (pell n).1
  · have flip (q : ℤ) : qualifies q → qualifies (-q) := by
      rintro ⟨k,h⟩
      refine ⟨1-k,?_⟩
      push_cast
      rw [abs_neg, show -(q:ℝ)*(Real.sqrt 2/2)+1/2-(1-k) =
        -((q:ℝ)*(Real.sqrt 2/2)+1/2-k) by ring, abs_neg]
      exact h
    intro q
    rw [Int.natCast_natAbs]
    rcases lt_trichotomy q 0 with h|rfl|h
    · rw [abs_of_neg h, ← normCriterion _ (by omega)]
      exact ⟨flip q,fun u => by simpa using flip _ u⟩
    · exact iff_of_true ⟨0,by norm_num⟩ ⟨0,by simp [pellPair]⟩
    · rw [abs_of_pos h,normCriterion q h]
