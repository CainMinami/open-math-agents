import OMAStatements.S_oeis_a288429_c2
import Mathlib

namespace OMA.OEISA288429C2

open OMA.S_oeis_a288429_c2

open OMA.S_oeis_a288429_c2

def blk : ℕ → List Bool
  | 0 => [true]
  | 1 => [true, false]
  | 2 => [true, false, false]
  | _ => [true, false, false, false]

def img : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | 2 => [3]
  | _ => [3, 1, 0]

def flat : List ℕ → List Bool
  | [] => []
  | k :: l => blk k ++ flat l

def sig : List ℕ → List ℕ
  | [] => []
  | k :: l => img k ++ sig l

def ws (p : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | k :: l => p k + ws p l

def L : ℕ → List ℕ
  | 0 => [1, 0]
  | n + 1 => sig (L n)

def P : ℕ → ℕ → ℤ
  | 0, k => ((blk k).length : ℤ)
  | n + 1, k => ws (P n) (img k)

theorem flat_app (l1 l2 : List ℕ) : flat (l1 ++ l2) = flat l1 ++ flat l2 := by
  induction l1 with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append, flat, ih, List.append_assoc]

theorem ws_app (p : ℕ → ℤ) (l1 l2 : List ℕ) : ws p (l1 ++ l2) = ws p l1 + ws p l2 := by
  induction l1 with
  | nil => simp [ws]
  | cons k l ih =>
    simp only [List.cons_append, ws, ih]
    ring

theorem hd_flat (l : List ℕ) : flat l = [] ∨ ∃ r, flat l = true :: r := by
  cases l with
  | nil => exact Or.inl rfl
  | cons k l =>
    right
    match k with
    | 0 => exact ⟨_, rfl⟩
    | 1 => exact ⟨_, rfl⟩
    | 2 => exact ⟨_, rfl⟩
    | k + 3 => exact ⟨_, rfl⟩

theorem rw_tf (r : List Bool) :
    rewrite (true :: false :: r) = [true, false, false] ++ rewrite r := rfl

theorem A0 (s : List Bool) (h : s = [] ∨ ∃ r, s = true :: r) :
    rewrite (true :: s) = true :: rewrite s := by
  rcases h with rfl | ⟨r, rfl⟩
  · rfl
  · rfl

theorem A1 (s : List Bool) (h : s = [] ∨ ∃ r, s = true :: r) :
    rewrite (false :: s) = false :: rewrite s := by
  rcases h with rfl | ⟨r, rfl⟩
  · rfl
  · rfl

theorem key (l : List ℕ) : rewrite (flat l) = flat (sig l) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have hh := hd_flat l
    have e : flat (sig (k :: l)) = flat (img k) ++ flat (sig l) := flat_app (img k) (sig l)
    rw [e, ← ih]
    match k with
    | 0 => exact A0 (flat l) hh
    | 1 => rfl
    | 2 =>
      exact (rw_tf (false :: flat l)).trans
        (congrArg (fun t => [true, false, false] ++ t) (A1 (flat l) hh))
    | k + 3 => rfl

theorem W (n : ℕ) : word (n + 1) = false :: flat (L n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show rewrite (word (n + 1)) = false :: flat (sig (L n))
    rw [ih, A1 (flat (L n)) (hd_flat (L n)), key]

theorem len_flat (l : List ℕ) : ((flat l).length : ℤ) = ws (P 0) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    show (((blk k ++ flat l).length : ℕ) : ℤ) = ((blk k).length : ℤ) + ws (P 0) l
    rw [List.length_append, Nat.cast_add, ih]

theorem ws_sig (p : ℕ → ℤ) (l : List ℕ) : ws p (sig l) = ws (fun k => ws p (img k)) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    show ws p (img k ++ sig l) = ws p (img k) + ws (fun k => ws p (img k)) l
    rw [ws_app, ih]

theorem shift (n m : ℕ) : ws (P m) (L n) = ws (P (n + m)) (L 0) := by
  induction n generalizing m with
  | zero => rw [Nat.zero_add]
  | succ n ih =>
    show ws (P m) (sig (L n)) = ws (P (n + 1 + m)) (L 0)
    rw [ws_sig, show n + 1 + m = n + (m + 1) by omega]
    exact ih (m + 1)

theorem dres (n : ℕ) : reference (n + 3) = reference (n + 2) + reference n - 1 := by
  induction n with
  | zero => norm_num [reference]
  | succ n ih =>
    have h : reference (n + 4)
        = 2 * reference (n + 3) - reference (n + 2) + reference (n + 1) - reference n := by
      simp only [reference]
    show reference (n + 4) = reference (n + 3) + reference (n + 1) - 1
    linarith

theorem Pval (n : ℕ) :
    P n 0 = 1 ∧ P n 1 = reference (n + 1) - 2 ∧ P n 2 = reference (n + 2) - 2 ∧
      P n 3 = reference (n + 3) - 2 := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [P, blk, reference]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have d : reference (n + 4) = reference (n + 3) + reference (n + 1) - 1 := dres (n + 1)
    have e0 : P (n + 1) 0 = P n 0 + 0 := rfl
    have e1 : P (n + 1) 1 = P n 2 + 0 := rfl
    have e2 : P (n + 1) 2 = P n 3 + 0 := rfl
    have e3 : P (n + 1) 3 = P n 3 + (P n 1 + (P n 0 + 0)) := rfl
    show P (n + 1) 0 = 1 ∧ P (n + 1) 1 = reference (n + 2) - 2 ∧
      P (n + 1) 2 = reference (n + 3) - 2 ∧ P (n + 1) 3 = reference (n + 4) - 2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem main' : 
    ∀ n : ℕ, ((word n).length : ℤ) = reference n
    := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    rw [W n]
    have h1 := len_flat (L n)
    have h2 : ws (P 0) (L n) = ws (P n) (L 0) := shift n 0
    obtain ⟨p0, p1, -, -⟩ := Pval n
    have h3 : ws (P n) (L 0) = P n 1 + (P n 0 + 0) := rfl
    have h4 : (((false :: flat (L n)).length : ℕ) : ℤ) = ((flat (L n)).length : ℤ) + 1 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end OMA.OEISA288429C2

theorem OMA.solution : type_of% @OMA.S_oeis_a288429_c2.main := by
  exact OMA.OEISA288429C2.main'
