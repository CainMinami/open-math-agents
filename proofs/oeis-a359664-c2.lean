import OMAStatements.S_oeis_a359664_c2

open OMA.S_oeis_a359664_c2

namespace Maze

def bits (n : ℕ) : ℕ :=
  if n = 0 then 0 else (bits (n / 2) + n % 2) % 2
termination_by n
decreasing_by omega

lemma recBits (n : ℕ) : bits n = (bits (n / 2) + n % 2) % 2 := by
  by_cases h : n = 0
  · subst n
    decide +kernel
  rw [bits, if_neg h]

lemma toggle (p i : ℕ) :
    bits (flipBit p i) + bits p = 1 ∧ flipBit p i % 3 ≠ p % 3 := by
  induction i generalizing p with
  | zero =>
    rw [recBits (flipBit p 0), recBits p, flipBit]
    have e : (2 * (p / 2) + 1 - p % 2) / 2 = p / 2 := by omega
    rw [e]
    omega
  | succ i ih =>
    specialize ih (p / 2)
    rw [recBits (flipBit p (i+1)), recBits p, flipBit]
    have e : (2 * flipBit (p / 2) i + p % 2) / 2 = flipBit (p / 2) i := by omega
    rw [e]
    omega

abbrev good (p : ℕ) := bits p + p % 3 = 2

lemma nz {p : ℕ} (hp : p.Prime) (h : p ≠ 3) : p % 3 ≠ 0 := by
  intro e
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e)
  omega

lemma preserve {p i : ℕ} (hp : p.Prime) (hq : (flipBit p i).Prime)
    (a : p ≠ 3) (b : flipBit p i ≠ 3) : good (flipBit p i) ↔ good p := by
  have := toggle p i
  have x := nz hp a
  have y := nz hq b
  unfold good
  omega

lemma directed {q : ℕ} (h : Relation.ReflTransGen Move 2 q) :
    q = 2 ∨ q = 3 ∨ good q := by
  induction h with
  | refl => simp
  | @tail p q _ m ih =>
    obtain ⟨hp,hq,lt,i,rfl⟩ := m
    by_cases b : flipBit p i = 3
    · exact Or.inr (Or.inl b)
    by_cases a : p = 2 ∨ p = 3
    · have lo := hq.two_le
      have small : ∀ n : ℕ, n < 9 → Nat.Prime n → n = 2 ∨ n = 3 ∨ good n := by
        intro n hn
        interval_cases n <;> decide +kernel
      exact small _ (by omega) hq
    exact Or.inr (Or.inr ((preserve hp hq (by omega) b).mpr (by tauto)))

def left : List ℕ → Prop
  | [] => False
  | p :: s => (p = 2 ∧ s = []) ∨ (p = 3 ∧ s = [2]) ∨
      (p.Prime ∧ p ≠ 3 ∧ good p ∧ 3 ∈ s)

lemma firstWalk {l} (w : Walk [2] l) : left l := by
  induction w with
  | start => simp [left]
  | @step p past i _ hq fresh least ih =>
    rw [left] at ih ⊢
    rcases ih with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hp,a,g,m⟩
    · have z : i = 0 := by
        by_contra e
        exact (by decide +kernel : flipBit 2 0 ∉ [2]) (least 0 (by omega) (by decide +kernel))
      subst i
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · have z : i ≤ 2 := by
        by_contra e
        exact (by decide +kernel : flipBit 3 2 ∉ [3,2]) (least 2 (by omega) (by decide +kernel))
      interval_cases i
      · exact False.elim (fresh (by decide +kernel))
      · exact False.elim ((by decide +kernel : ¬ (flipBit 3 1).Prime) hq)
      · exact Or.inr (Or.inr ⟨hq, by decide +kernel, by decide +kernel, by decide +kernel⟩)
    · have b : flipBit p i ≠ 3 := fun e => fresh (e.symm ▸ List.mem_cons_of_mem p m)
      exact Or.inr (Or.inr ⟨hq,b,(preserve hp hq a b).mpr g,List.mem_cons_of_mem p m⟩)

def right : List ℕ → Prop
  | [] => False
  | p :: s => p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ ¬ good p ∧ 2 ∈ s ∧ 3 ∈ s

lemma second {l} (w : Walk [11,2,3] l) : right l := by
  induction w with
  | start => rw [right]; decide +kernel
  | @step p past i _ hq fresh _ ih =>
    rw [right] at ih ⊢
    obtain ⟨hp,_,a,g,u,v⟩ := ih
    have x := List.mem_cons_of_mem p u
    have y := List.mem_cons_of_mem p v
    have b : flipBit p i ≠ 3 := fun e => fresh (e.symm ▸ y)
    exact ⟨hq,fun e => fresh (e.symm ▸ x),b,mt (preserve hp hq a b).mp g,x,y⟩

end Maze

open Maze

theorem OMA.solution : type_of% @OMA.S_oeis_a359664_c2.main := by
  constructor
  · intro h
    exact (by decide +kernel : ¬ (11 = 2 ∨ 11 = 3 ∨ good 11)) (directed h)
  · intro q s t w v
    have a := firstWalk w
    have b := second v
    rw [left] at a
    rw [right] at b
    tauto
