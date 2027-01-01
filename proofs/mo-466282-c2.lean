import OMAStatements.S_mo_466282_c2

open OMA.S_mo_466282_c2

namespace JointRanks

variable {f g : ℕ → ℕ} {n a b : ℕ}

private theorem optimum (f g : ℕ → ℕ) (n : ℕ) : ∃ a b, Optimal f g n a b := by
  classical
  have hc : ∃ c, ∃ x y, x + y = n ∧ cost f g x y = c :=
    ⟨_, n, 0, rfl, rfl⟩
  have hb : ∃ y, ∃ x, x + y = n ∧ cost f g x y = Nat.find hc := by
    obtain ⟨x, y, h⟩ := Nat.find_spec hc
    exact ⟨y, x, h⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hb
  refine ⟨x, Nat.find hb, hx, ?_⟩
  intro u v huv
  rw [he]
  exact ⟨Nat.find_min' hc ⟨u, v, huv, rfl⟩, fun h => Nat.find_min' hb ⟨u, huv, h.symm⟩⟩

private theorem leftBound (h : Optimal f g n a b) (ha : 0 < a) :
    f a ≤ g (b+1) := by
  cases a with
  | zero => omega
  | succ a =>
    have e := h.1
    have t := (h.2 a (b+1) (by omega)).1
    simp only [cost, Finset.sum_range_succ] at t
    omega

private theorem rightBound (h : Optimal f g n a b) (hb : 0 < b) :
    g b < f (a+1) := by
  cases b with
  | zero => omega
  | succ b =>
    have e := h.1
    obtain ⟨hle, ht⟩ := h.2 (a+1) b (by omega)
    simp only [cost, Finset.sum_range_succ] at hle ht
    omega

private theorem step (hf : StrictMono f) (hg : StrictMono g)
    {x y : ℕ} (h : Optimal f g n a b) (k : Optimal f g (n+1) x y) :
    (x,y) = if f (a+1) ≤ g (b+1) then (a+1,b) else (a,b+1) := by
  have e := h.1
  have d := k.1
  have hx : a ≤ x := by
    by_contra! lt
    exact (rightBound k (by omega)).not_ge
      ((hf.monotone (by omega : x+1 ≤ a)).trans
        ((leftBound h (by omega)).trans (hg.monotone (by omega))))
  have hy : b ≤ y := by
    by_contra! lt
    exact (rightBound h (by omega)).not_ge
      ((hf.monotone (by omega : a+1 ≤ x)).trans
        ((leftBound k (by omega)).trans (hg.monotone (by omega))))
  split
  · rename_i le
    have eq : y = b := by
      by_contra ne
      exact (rightBound k (by omega)).not_ge
        ((hf.monotone (by omega : x+1 ≤ a+1)).trans (le.trans (hg.monotone (by omega))))
    exact Prod.ext (by change x = a+1; omega) eq
  · rename_i lt
    have eq : x = a := by
      by_contra ne
      exact lt ((hf.monotone (by omega : a+1 ≤ x)).trans
        ((leftBound k (by omega)).trans (hg.monotone (by omega))))
    exact Prod.ext eq (by change y = b+1; omega)

private theorem triMono : StrictMono triangular := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold triangular
  have : (j+1)*(j+1+1) = j*(j+1) + 2*j + 2 := by ring
  omega

private theorem ranks (h : Optimal linearCost triangular n a b) (j : ℕ) (hj : 0 < j) :
    j ≤ b ↔ j + j * (j+1) / 6 ≤ n := by
  have e := h.1
  constructor
  · intro le
    have t := lt_of_le_of_lt (triMono.monotone le) (rightBound h (by omega))
    unfold triangular linearCost at t
    omega
  · intro le
    by_contra! lt
    have t : linearCost a ≤ triangular j := by
      by_cases ha : 0 < a
      · exact (leftBound h ha).trans (triMono.monotone lt)
      · unfold linearCost
        omega
    unfold triangular linearCost at t
    omega

end JointRanks

open JointRanks

theorem OMA.solution : type_of% @OMA.S_mo_466282_c2.main := by
  constructor
  · intro f g hf hg
    choose A B h using optimum f g
    exact ⟨A, B, h, fun n => step hf hg (h n) (h (n+1))⟩
  · intro n a b
    constructor
    · exact fun h => ⟨h.1, ranks h⟩
    · rintro ⟨e, r⟩
      obtain ⟨x, y, h⟩ := optimum linearCost triangular n
      have d := h.1
      have eq : b = y := by
        have same : ∀ j, 0 < j → (j ≤ b ↔ j ≤ y) :=
          fun j hj => (r j hj).trans (ranks h j hj).symm
        have := same (b+1) (by omega)
        have := same (y+1) (by omega)
        omega
      have ex : a = x := by omega
      exact ex.symm ▸ eq.symm ▸ h
