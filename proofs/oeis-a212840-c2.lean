import OMAStatements.S_oeis_a212840_c2
import Mathlib

/-
Proof of the completing edition oeis-a212840-c2. Part (2) is the parent's proof (from the upstream
default branch), copied with credit into the namespace Parent below (its lemma qP and its proof,
assembled as parent_main). Part (1) is new: arrays with the adjacency condition are the admissible
sequences V, counted by their last entry (c, c_succ); grouped into the classes 0, n and the rest,
the counts satisfy Z' = T - N, N' = T - Z, T' = (n + 1) T - Z - N (Z_succ, N_succ, T_succ), which
after six steps is the polynomial of the parent's lemma qP.
-/

namespace OMA.P_oeis_a212840_c2.Parent

open OMA.S_oeis_a212840_c2 PowerSeries

theorem qP (m : ℕ) : a (m+1) = m^7 + 14*m^6 + 72*m^5 + 170*m^4 + 192*m^3 + 102*m^2 + 24*m + 2 := by
  simp [a, words, choices, Function.comp_def]
  ring

theorem parent_main :
    (∀ m : ℕ, let n : ℤ := (m : ℤ) + 1
        (a (m+1) : ℤ) = n^7 + 7*n^6 + 9*n^5 - 15*n^4 - 13*n^3 + 15*n^2 - n - 1) ∧
      (∀ m : ℕ, (a (m+9) : ℤ) = 8*a (m+8) - 28*a (m+7) + 56*a (m+6) - 70*a (m+5)
        + 56*a (m+4) - 28*a (m+3) + 8*a (m+2) - a (m+1)) ∧
      (1-X)^8 * PowerSeries.mk (fun n => (a n : ℤ)) = PowerSeries.mk numerator := by
  refine ⟨fun m => ?_, fun m => ?_, ?_⟩
  iterate 2 (push_cast [qP]; ring)
  ext n
  rcases n with _|_|_|_|_|_|_|_|_|m <;> simp [pow_succ', mul_assoc, sub_mul, numerator, qP, a.eq_1]
  ring

end OMA.P_oeis_a212840_c2.Parent

namespace OMA.P_oeis_a212840_c2
open Finset OMA.S_oeis_a212840_c2

section
variable (n : ℕ)

/-- Entry `u` may be followed by entry `v`. -/
def ok (u v : Fin (n + 1)) : Prop := ¬ (u.val = 0 ∧ v.val = n) ∧ ¬ (u.val = n ∧ v.val = 0)

instance (u v : Fin (n + 1)) : Decidable (ok n u v) := by unfold ok; infer_instance

/-- Admissible sequences of `k + 1` entries. -/
def V (k : ℕ) (F : Fin (k + 1) → Fin (n + 1)) : Prop := ∀ j : Fin k, ok n (F j.castSucc) (F j.succ)

instance (k : ℕ) (F : Fin (k + 1) → Fin (n + 1)) : Decidable (V n k F) := by
  unfold V; infer_instance

lemma V_snoc (k : ℕ) (G : Fin (k + 1) → Fin (n + 1)) (y : Fin (n + 1)) :
    V n (k + 1) (Fin.snoc G y) ↔ V n k G ∧ ok n (G (Fin.last k)) y := by
  unfold V
  rw [Fin.forall_fin_succ']
  have h1 : ∀ i : Fin k, (Fin.snoc G y : Fin (k + 2) → Fin (n + 1)) i.castSucc.castSucc =
      G i.castSucc := fun i => Fin.snoc_castSucc (α := fun _ => Fin (n + 1)) ..
  have h2 : ∀ i : Fin k, (Fin.snoc G y : Fin (k + 2) → Fin (n + 1)) i.castSucc.succ = G i.succ := by
    intro i; rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  have h3 : (Fin.snoc G y : Fin (k + 2) → Fin (n + 1)) (Fin.last k).castSucc = G (Fin.last k) :=
    Fin.snoc_castSucc (α := fun _ => Fin (n + 1)) ..
  have h4 : (Fin.snoc G y : Fin (k + 2) → Fin (n + 1)) (Fin.last k).succ = y := by
    rw [Fin.succ_last, Fin.snoc_last]
  simp only [h1, h2, h3, h4]

/-- The admissible sequences of `k + 1` entries ending in `x`. -/
def c (k : ℕ) (x : Fin (n + 1)) : ℤ :=
  ∑ F : Fin (k + 1) → Fin (n + 1), if V n k F ∧ F (Fin.last k) = x then 1 else 0

lemma c_succ (k : ℕ) (x : Fin (n + 1)) :
    c n (k + 1) x = ∑ y : Fin (n + 1), if ok n y x then c n k y else 0 := by
  rw [c, ← (Fin.snocEquiv (fun _ => Fin (n + 1))).sum_comp, Fintype.sum_prod_type]
  have e1 : ∀ (y : Fin (n + 1)) (G : Fin (k + 1) → Fin (n + 1)),
      (if V n (k + 1) ((Fin.snocEquiv (fun _ => Fin (n + 1))) (y, G)) ∧
        (Fin.snocEquiv (fun _ => Fin (n + 1))) (y, G) (Fin.last (k + 1)) = x then (1 : ℤ)
        else 0) =
      (if (V n k G ∧ ok n (G (Fin.last k)) y) ∧ y = x then 1 else 0) := by
    intro y G
    have hs : (Fin.snocEquiv (fun _ => Fin (n + 1))) (y, G) = Fin.snoc G y := rfl
    rw [hs]; simp only [V_snoc, Fin.snoc_last]
  simp only [e1]
  simp only [c]
  have e2 : ∀ y : Fin (n + 1), (if ok n y x then ∑ F : Fin (k + 1) → Fin (n + 1),
      (if V n k F ∧ F (Fin.last k) = y then (1 : ℤ) else 0) else 0) =
      ∑ F : Fin (k + 1) → Fin (n + 1), if ok n y x ∧ V n k F ∧ F (Fin.last k) = y then 1 else 0 := by
    intro y; split_ifs with h
    · refine sum_congr rfl fun F _ => ?_; simp [h]
    · simp [h]
  simp only [e2]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [Fintype.sum_eq_single x (fun y hy => by simp [hy]),
    Fintype.sum_eq_single (G (Fin.last k)) (fun y hy => by simp [Ne.symm hy])]
  simp only [and_true]
  congr 1
  exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma c_zero (x : Fin (n + 1)) : c n 0 x = 1 := by
  rw [c, ← (Equiv.funUnique (Fin 1) (Fin (n + 1))).symm.sum_comp, Fintype.sum_eq_single x]
  · simp [V, Equiv.funUnique]
  · intro y hy
    simp [V, Equiv.funUnique, hy]

def T (k : ℕ) : ℤ := ∑ x : Fin (n + 1), c n k x

lemma sum_single (f : Fin (n + 1) → ℤ) (a : Fin (n + 1)) (P : Fin (n + 1) → Prop)
    [DecidablePred P] (hP : ∀ y, P y ↔ y = a) : (∑ y, if P y then f y else 0) = f a := by
  rw [Fintype.sum_eq_single a]
  · simp [hP]
  · intro y hy; simp [hP, hy]

lemma val_zero_iff (y : Fin (n + 1)) : y.val = 0 ↔ y = 0 :=
  ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
lemma val_n_iff (y : Fin (n + 1)) : y.val = n ↔ y = Fin.last n :=
  ⟨fun h => Fin.ext (by simp [h]), fun h => by simp [h]⟩

variable {n}

lemma ok_ind (hn : 1 ≤ n) (y x : Fin (n + 1)) (v : ℤ) :
    (if ok n y x then v else 0) =
      v - (if y.val = 0 then (if x.val = n then v else 0) else 0)
        - (if y.val = n then (if x.val = 0 then v else 0) else 0) := by
  unfold ok; split_ifs <;> omega

lemma Z_succ (hn : 1 ≤ n) (k : ℕ) : c n (k + 1) 0 = T n k - c n k (Fin.last n) := by
  rw [c_succ, T, ← sum_single n (c n k) (Fin.last n) (fun y => y.val = n) (val_n_iff n),
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [ok_ind hn]
  have h0 : (0 = n) = False := by simp; omega
  simp [h0]

lemma N_succ (hn : 1 ≤ n) (k : ℕ) : c n (k + 1) (Fin.last n) = T n k - c n k 0 := by
  rw [c_succ, T, ← sum_single n (c n k) 0 (fun y => y.val = 0) (val_zero_iff n),
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [ok_ind hn]
  have h0 : (n = 0) = False := by simp; omega
  simp [h0]

lemma T_succ (hn : 1 ≤ n) (k : ℕ) :
    T n (k + 1) = (n + 1) * T n k - c n k 0 - c n k (Fin.last n) := by
  rw [T]
  simp only [c_succ, ok_ind hn, sum_sub_distrib]
  have e1 : ∀ x : Fin (n + 1), (∑ y : Fin (n + 1),
      if y.val = 0 then (if x.val = n then c n k y else 0) else 0) =
      if x.val = n then c n k 0 else 0 := fun x =>
    sum_single n (fun y => if x.val = n then c n k y else 0) 0 _ (val_zero_iff n)
  have e2 : ∀ x : Fin (n + 1), (∑ y : Fin (n + 1),
      if y.val = n then (if x.val = 0 then c n k y else 0) else 0) =
      if x.val = 0 then c n k (Fin.last n) else 0 := fun x =>
    sum_single n (fun y => if x.val = 0 then c n k y else 0) (Fin.last n) _ (val_n_iff n)
  simp only [e1, e2]
  rw [sum_single n (fun _ => c n k 0) (Fin.last n) (fun x => x.val = n) (val_n_iff n),
    sum_single n (fun _ => c n k (Fin.last n)) 0 (fun x => x.val = 0) (val_zero_iff n)]
  simp [T, Finset.mul_sum]

end

lemma count_eq (n : ℕ) : (count n : ℤ) = T n 6 := by
  rw [count]
  have hP : ∀ x : Fin 7 → Fin (n + 1), (∀ i j : Fin 7, j.val = i.val + 1 →
      ¬ ((x i).val = 0 ∧ (x j).val = n) ∧ ¬ ((x i).val = n ∧ (x j).val = 0)) ↔ V n 6 x := by
    intro x
    constructor
    · intro h j; exact h j.castSucc j.succ (by simp)
    · intro h i j hij
      have := h ⟨i.val, by omega⟩
      have e1 : (⟨i.val, by omega⟩ : Fin 6).castSucc = i := Fin.ext rfl
      have e2 : (⟨i.val, by omega⟩ : Fin 6).succ = j := Fin.ext (by simp [hij])
      rw [e1, e2] at this; exact this
  rw [Nat.card_congr (Equiv.subtypeEquivRight hP), Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_filter, T]
  push_cast
  simp only [c]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [Fintype.sum_eq_single (F (Fin.last 6)) (fun y hy => if_neg (fun h => hy h.2.symm))]
  simp

theorem count_eq_a : ∀ n : ℕ, count n = a n
  | 0 => by
    have : IsEmpty {x : Fin 7 → Fin (0 + 1) // ∀ i j : Fin 7, j.val = i.val + 1 →
        ¬ ((x i).val = 0 ∧ (x j).val = 0) ∧ ¬ ((x i).val = 0 ∧ (x j).val = 0)} :=
      ⟨fun ⟨x, h⟩ => (h 0 1 rfl).1 ⟨by omega, by omega⟩⟩
    rw [count, Nat.card_of_isEmpty, a]
  | m + 1 => by
    have hn : 1 ≤ m + 1 := by omega
    have h := count_eq (m + 1)
    have h6 : T (m + 1) 6 = ((m : ℤ) + 1) ^ 7 + 7 * ((m : ℤ) + 1) ^ 6 + 9 * ((m : ℤ) + 1) ^ 5
        - 15 * ((m : ℤ) + 1) ^ 4 - 13 * ((m : ℤ) + 1) ^ 3 + 15 * ((m : ℤ) + 1) ^ 2
        - ((m : ℤ) + 1) - 1 := by
      simp only [show (6 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, T_succ hn, Z_succ hn,
        N_succ hn]
      simp only [T, c_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hq := Parent.qP m
    have : (count (m + 1) : ℤ) = (a (m + 1) : ℤ) := by
      rw [h, h6, hq]; push_cast; ring
    exact_mod_cast this

end OMA.P_oeis_a212840_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a212840_c2.main :=
  ⟨OMA.P_oeis_a212840_c2.count_eq_a, OMA.P_oeis_a212840_c2.Parent.parent_main⟩
