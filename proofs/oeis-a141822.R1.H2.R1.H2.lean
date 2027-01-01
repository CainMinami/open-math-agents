import OMAReductions.R_oeis_a141822_R1_H2_R1
import Mathlib

open OMA.S_oeis_a141822

private theorem euclid_strip {n : ℕ} (x : ZMod n) (b a q r : ℕ) (z : ZMod n)
    (sign : z = 1 ∨ z = -1) (ab : b ≤ a) (hq : 0 < q) (sum : q*a + r*b = n)
    (fst : (q : ZMod n)*x = z*b) (snd : (r : ZMod n)*x = -z*a)
    (bad : 5 < cfMax b a) :
    ∃ t s : ℕ, 0 < t ∧ 0 < s ∧ 6*t*s ≤ n ∧
      ((t : ZMod n)*x = s ∨ (t : ZMod n)*x = -s) := by
  induction b using Nat.strong_induction_on generalizing a q r z with
  | h b ih =>
    cases b with
    | zero => rw [cfMax] at bad; omega
    | succ b =>
      rw [cfMax,lt_max_iff] at bad
      rcases bad with big | tail
      · have le : 6 * (b+1) ≤ a :=
          (Nat.le_div_iff_mul_le (by omega)).mp big
        refine ⟨q,b+1,hq,by omega,?_,?_⟩
        · rw [← sum, mul_comm 6, mul_assoc]
          exact (Nat.mul_le_mul_left q le).trans (Nat.le_add_right _ _)
        · rcases sign with rfl | rfl
          · exact Or.inl (by simpa using fst)
          · exact Or.inr (by simpa using fst)
      have div : a % (b+1) + (b+1)*(a/(b+1)) = a := Nat.mod_add_div _ _
      have dp : 1 ≤ a/(b+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      refine ih _ (Nat.mod_lt a (Nat.succ_pos b)) (b+1) (q*(a/(b+1))+r) q (-z)
        (by rcases sign with rfl|rfl <;> simp) (Nat.mod_lt _ (Nat.succ_pos _)).le
        (by have : 0 < a/(b+1) := dp; positivity) ?_ ?_ (by simpa using fst) tail
      · rw [← sum]
        calc
          _ = q*(a%(b+1)+(b+1)*(a/(b+1))) + r*(b+1) := by ring
          _ = _ := by rw [div]
      · have dc := congrArg (fun v : ℕ => (v : ZMod n)) div
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at dc
        simp only [Nat.cast_add,Nat.cast_mul,add_mul,mul_right_comm (q : ZMod n) _ x]
        rw [fst,snd,← dc]
        push_cast
        ring

theorem OMA.solution : OMA.R_oeis_a141822_R1_H2_R1.H2 := by
  intro n k lt bad
  exact euclid_strip (n := n) k k n 1 0 1 (Or.inl rfl) lt.le (by decide)
    (by simp) (by simp) (by simp) bad
