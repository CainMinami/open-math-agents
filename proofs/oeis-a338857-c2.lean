import OMAStatements.S_oeis_a338857_c2
import Mathlib.Init

open OMA.S_oeis_a338857_c2

private theorem combineLe {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr g)

private theorem appendSum (n m k : Nat) :
    sum n (m+k) = sum n m + sum (n+m) k := by
  induction k with
  | zero => simp [sum,Rat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ,sum,ih,sum]
    rw [Nat.add_assoc n m k, Rat.add_assoc]

private theorem lower (n k : Nat) (hk : k ≤ n) :
    (k : Rat) ≤ sum n k * ((4*n : Nat) : Rat) := by
  induction k with
  | zero => simp [sum,Rat.add_zero]
  | succ k ih =>
    let d := 2*(n+k)+1
    have hp : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr (by unfold d; omega)
    have hb : (d : Rat) ≤ ((4*n : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by unfold d; omega)
    have hc : (0 : Rat) ≤ 1/(d : Rat) := by
      rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr hp)
    have hm := Rat.mul_le_mul_of_nonneg_left hb hc
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at hm
    rw [sum,Rat.add_mul,Rat.natCast_add]
    exact combineLe (ih (by omega)) hm

private theorem quarter (n : Nat) (hn : 0 < n) : 1/4 ≤ sum n n := by
  have h := lower n n (Nat.le_refl _)
  rw [Rat.natCast_mul] at h
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hn)
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0 : Rat) < 4)
  have e : (1/4:Rat)*4 = 1 := by decide +kernel
  change (n : Rat) ≤ sum n n * (4 * n) at h
  rw [Rat.mul_comm (1/4:Rat), Rat.mul_assoc, e, Rat.mul_one,
    Rat.mul_assoc, Rat.mul_comm (n : Rat) 4]
  exact h

private theorem bound (n : Nat) (hn : 0 < n) : 1 ≤ sum n (15*n) := by
  have h := combineLe (combineLe (combineLe (quarter n hn) (quarter (2*n) (by omega)))
    (quarter (4*n) (by omega))) (quarter (8*n) (by omega))
  rw [show 15*n = 7*n + 8*n by omega, appendSum, show n+7*n = 8*n by omega,
    show 7*n = 3*n + 4*n by omega, appendSum n, show n+3*n = 4*n by omega,
    show 3*n = n+2*n by omega, appendSum n, show n+n = 2*n by omega]
  rw [show (1/4+1/4+1/4+1/4 : Rat) = 1 by decide +kernel] at h
  exact h

private theorem earliest (n m : Nat) (h : 1 ≤ sum n m) :
    ∃ j, j ≤ m ∧ 1 ≤ sum n j ∧ ∀ i, i < j → sum n i < 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : ∀ i, i < m → sum n i < 1
    · exact ⟨m,Nat.le_refl _,h,he⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp he
    have him : i < m := Classical.byContradiction (fun g => hi (fun e => False.elim (g e)))
    have hge := Rat.not_lt.mp (show ¬ sum n i < 1 from fun e => hi (fun _ => e))
    obtain ⟨j,hj,h₁,h₂⟩ := ih i him hge
    exact ⟨j,by omega,h₁,h₂⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a338857_c2.main := by
  intro n hn
  obtain ⟨i,hi,h,he⟩ := earliest n _ (bound n hn)
  refine ⟨n+i,⟨i,rfl,h,he⟩,by omega,?_⟩
  rintro b ⟨j,rfl,hj,hj'⟩
  have h₁ : ¬ j < i := fun g => Rat.not_lt.mpr hj (he j g)
  have h₂ : ¬ i < j := fun g => Rat.not_lt.mpr h (hj' i g)
  omega
