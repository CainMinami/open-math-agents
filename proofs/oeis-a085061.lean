import OMAStatements.S_oeis_a085061

open OMA.S_oeis_a085061

instance (x p y : ℕ) : Decidable (Cand x p y) := by unfold Cand; infer_instance

-- Only the two points at distance p need to be tested.
instance (x : ℕ) (l : List ℕ) (p : ℕ) : Decidable (Good x l p) := by
  unfold Good
  have h : (∃ y, Cand x p y) ↔ Cand x p (x+p) ∨ Cand x p (x-p) := by
    constructor
    · rintro ⟨y,h⟩
      rcases h.2.1 with e | e
      · exact .inl (e ▸ h)
      · exact .inr ((show y = x-p by omega) ▸ h)
    · rintro (h | h) <;> exact ⟨_,h⟩
  letI := decidable_of_iff _ h.symm
  infer_instance

def diff (i : ℕ) := [2,3,13,5,7,17,19,11,23,29,31,41,37,43,47,53,59,61,67,71,83,73,79,89,
  97,101,103,107].getD i 0

def run : ℕ → ℕ × List ℕ
  | 0 => (1, [])
  | i+1 =>
    let (x,l) := run i
    let p := diff i
    (if Cand x p (x+p) then x+p else x-p, p :: l)

lemma agree (n : ℕ) (hn : n ≤ 28) : st n = run n := by
  have ok : ∀ i < 28, Good (run i).1 (run i).2 (diff i) ∧
      ∀ q < diff i, ¬Good (run i).1 (run i).2 q := by decide +kernel
  induction n with
  | zero => rfl
  | succ i ih =>
    have h := ok i hn
    have ex := Exists.intro _ h.1
    rw [st, ih (by omega), step, dif_pos ex, run]
    have hf (D : DecidablePred (Good (run i).1 (run i).2)) :
        @Nat.find _ D ex = diff i := (Nat.find_eq_iff ex).mpr h
    rw [hf]
    congr 1
    split <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085061.main) := by
  intro h
  apply (by decide : (24 : ℕ) ≠ 28)
  apply h.2
  rw [a, a, agree 24 (by decide), agree 28 (by decide)]
  decide +kernel
