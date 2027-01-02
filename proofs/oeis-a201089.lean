import OMAStatements.S_oeis_a201089
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Problem: A201089, bounded four-entry arrays with bounded first and second differences.
-- Source: https://oeis.org/A201089
-- Original sequence: R. H. Hardin; conjectured parity formulas: Colin Barker.
-- Statement credit: @VashaTS.
-- The proof counts independent endpoint intervals after fixing the middle pair,
-- uses negation and reversal to reduce the middle pairs to triangular sectors,
-- and evaluates the resulting polynomial sums exactly.

noncomputable section

namespace A201089Proof
open Finset OMA.S_oeis_a201089

-- admissible endpoints once the middle pair is fixed
def E (n : ℕ) (b c : ℤ) : Finset ℤ :=
  Icc (max (-n : ℤ) (max (b-n) (2*b-c-n))) (min (n : ℤ) (min (b+n) (2*b-c+n)))

-- endpoint pairs belonging to a middle pair
def F (n : ℕ) (b c : ℤ) : Finset (ℤ × ℤ) :=
  (E n b c ×ˢ E n c b).filter fun _ => -(n : ℤ) ≤ c-b ∧ c-b ≤ n

def W (n : ℕ) (b c : ℤ) : ℤ := (F n b c).card

def M (n : ℕ) : ℤ := 2*n+1

lemma W_swap (n : ℕ) (b c : ℤ) : W n b c = W n c b := by
  unfold W
  exact_mod_cast card_equiv (Equiv.prodComm ℤ ℤ) fun _ => by simp [F, E, -filter_const]; omega

lemma W_neg (n : ℕ) (b c : ℤ) : W n (-b) (-c) = W n b c := by
  unfold W
  exact_mod_cast card_equiv (Equiv.neg (ℤ × ℤ)) fun _ => by simp [F, E, -filter_const]; omega

-- same-sign middle pairs
lemma W_pos (n : ℕ) (b c : ℤ) (h0 : 0 ≤ b) (h : b ≤ c) (hc : c ≤ n) :
    W n b c = (M n-b-max 0 (c-2*b))*(M n-2*c+b) := by
  rw [W, F, filter_true_of_mem fun _ _ => ⟨by omega, by omega⟩, card_product, Nat.cast_mul,
    E, E, Int.card_Icc, Int.card_Icc, M]
  congr 1 <;> omega

-- opposite-sign middle pairs
lemma W_cross (n u c : ℕ) (h : u ≤ c) (hc : c ≤ n) :
    W n (-u) ((c-u : ℕ)) = (M n-c-u)*(M n-2*c+u) := by
  rw [W, F, filter_true_of_mem fun _ _ => ⟨by omega, by omega⟩, card_product, Nat.cast_mul,
    E, E, Int.card_Icc, Int.card_Icc, M]
  congr 1 <;> omega

-- contribution of one anti-diagonal
def row (n c : ℕ) : ℤ :=
  2*(∑ b ∈ range (c+1), W n b c) + (∑ u ∈ range (c+1), W n (-u) ((c-u : ℕ)))
    - W n c c - 2*W n 0 c

lemma sum_quad (a b c : ℤ) (n : ℕ) :
    6*(∑ i ∈ range n, (a*(i:ℤ)^2+b*i+c)) = a*(n-1)*n*(2*n-1)+3*b*n*(n-1)+6*c*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma row_formula (n c k : ℕ) (hc : c ≤ n) (h0 : 2*k ≤ c) (h1 : c ≤ 2*k+1) :
    6*row n c = 3*c*(c+1)*(3*c-1)+6*(3*M n-c)*(M n-2*c)*(c+1)+4*k*(k+1)*(2*k+1)
      -6*(5*c-2*M n)*k*(k+1)-12*c*(M n-2*c)*(k+1)-6*(M n-c)*(3*M n-5*c) := by
  have h : ∀ b ∈ range (c+1), 2*W n b c + W n (-b) ((c-b : ℕ))
      = (-3*(b:ℤ)^2+5*c*b+(3*M n-c)*(M n-2*c)) - 2*(max 0 ((c:ℤ)-2*b)*(M n-2*c+b)) := fun b hb => by
    rw [mem_range] at hb
    rw [W_pos n b c (by omega) (by omega) (by omega), W_cross n b c (by omega) hc]; ring
  have hcut : ∑ b ∈ range (c+1), max 0 ((c:ℤ)-2*b)*(M n-2*c+b)
      = ∑ b ∈ range (k+1), (-2*(b:ℤ)^2+(5*c-2*M n)*b+c*(M n-2*c)) := by
    rw [← sum_subset (range_mono (show k+1 ≤ c+1 by omega))]
    · exact sum_congr rfl fun b hb => by rw [mem_range] at hb; rw [max_eq_right (by omega)]; ring
    · intro b _ hb; rw [mem_range] at hb; rw [max_eq_left (by omega), zero_mul]
  rw [row, mul_sum, ← sum_add_distrib, sum_congr rfl h, sum_sub_distrib, ← mul_sum, hcut]
  simp (disch := omega) only [W_pos, max_eq_left, max_eq_right]
  have h2 := sum_quad (-3) (5*c) ((3*M n-c)*(M n-2*c)) (c+1)
  have h3 := sum_quad (-2) (5*c-2*M n) (c*(M n-2*c)) (k+1)
  push_cast at h2 h3
  linear_combination h2 - 2*h3

lemma tri (n k : ℕ) (hk : 2*k ≤ n) :
    6*(∑ c ∈ range (2*k+1), row n c) = 106*k^4+106*k^3+29*k^2-k-120*M n*k^3-90*M n*k^2
      -18*M n*k+36*(M n)^2*k^2+18*(M n)^2*k := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, sum_range_succ, sum_range_succ]
    have h1 := row_formula n (2*k+1) k (by omega) (by omega) le_rfl
    have h2 := row_formula n (2*k+1+1) (k+1) (by omega) (by omega) (by omega)
    push_cast at h1 h2 ⊢
    linear_combination ih (by omega) + h1 + h2

lemma sum_Icc_sym (N : ℕ) (f : ℤ → ℤ) :
    ∑ i ∈ Icc (-(N:ℤ)) N, f i = ∑ i ∈ range (N+1), (f i + f (-i)) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ _ (N+1), Nat.cast_add_one, sum_Icc_succ_eq_add_endpoints, ih]; ring

lemma tri_sq (n m : ℕ) : ∑ b ∈ range m, ∑ c ∈ range m, W n b c
    = 2*(∑ c ∈ range m, ∑ b ∈ range (c+1), W n b c) - ∑ b ∈ range m, W n b b := by
  induction m with
  | zero => simp
  | succ m ih => simp only [sum_range_succ _ m, sum_add_distrib, W_swap n m]; omega

lemma mem_box (n : ℕ) (x : ℤ) : x ∈ box n ↔ -(n:ℤ) ≤ x ∧ x ≤ n := by
  refine mem_image.trans ⟨?_, fun h => ⟨(x+n).toNat, mem_range.2 (by omega), by omega⟩⟩
  rintro ⟨k, hk, rfl⟩
  rw [mem_range] at hk; omega

theorem a_eq (n : ℕ) : (a n : ℤ) = 2*(∑ c ∈ range (n+1), row n c) + (M n)^2 := by
  rw [show a n = ((Icc (-(n:ℤ)) n).sigma fun b => (Icc (-(n:ℤ)) n).sigma fun c => F n b c).card from by
    refine card_nbij' (fun x => ⟨x 1, x 2, x 0, x 3⟩) (fun z => ![z.2.2.1, z.1, z.2.1, z.2.2.2]) ?_ ?_
      (fun x _ => FinVec.etaExpand_eq x) fun _ _ => rfl
    all_goals
      intro x hx
      simp [mem_box, F, E, diff, Fin.forall_fin_succ, -filter_const] at hx ⊢
      omega]
  simp only [card_sigma, Nat.cast_sum]
  change ∑ b ∈ Icc (-(n:ℤ)) n, ∑ c ∈ Icc (-(n:ℤ)) n, W n b c = _
  have h1 (b c : ℤ) : W n b (-c) = W n (-b) c := by rw [← W_neg n (-b), neg_neg]
  have h0 (b : ℤ) : W n b 0 = W n 0 b := W_swap ..
  have h00 : W n 0 0 = (M n)^2 := by rw [W_pos n 0 0 le_rfl le_rfl (by omega)]; simp [sq]
  have hq : ∑ u ∈ range (n+1), ∑ v ∈ range (n+1), W n (-u) v
      = ∑ c ∈ range (n+1), ∑ u ∈ range (c+1), W n (-u) ((c-u : ℕ)) := by
    rw [sum_range_diag_flip (n+1) fun u v => W n (-u) v]
    refine sum_congr rfl fun u _ => (sum_subset (range_mono (by omega)) fun v _ hv => ?_).symm
    rw [mem_range] at hv
    rw [W, F, filter_false_of_mem fun _ _ => by omega]
    rfl
  simp only [sum_Icc_sym, sum_add_distrib, sum_sub_distrib, h1, h0, neg_neg, neg_zero, h00]
  simp only [hq, tri_sq, row, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

end A201089Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a201089.main := by
  intro n _
  constructor
  · rintro ⟨k, hk⟩
    obtain rfl : n = 2*k := by omega
    have h := A201089Proof.tri (2*k) k le_rfl
    rw [eq_div_iff (by norm_num)]
    norm_cast
    zify
    rw [A201089Proof.a_eq]
    unfold A201089Proof.M at h ⊢
    push_cast at h ⊢
    linear_combination 8*h
  · rintro ⟨k, rfl⟩
    have h := A201089Proof.tri (2*k+1) k (by omega)
    have h' := A201089Proof.row_formula (2*k+1) (2*k+1) k le_rfl (by omega) le_rfl
    rw [eq_div_iff (by norm_num)]
    norm_cast
    zify
    rw [A201089Proof.a_eq, Finset.sum_range_succ]
    unfold A201089Proof.M at h h' ⊢
    push_cast at h h' ⊢
    linear_combination 8*h+8*h'
