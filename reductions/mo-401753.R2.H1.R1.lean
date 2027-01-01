import OMAReductions.R_mo_401753_R2

-- Reduction mo-401753.R2.H1.R1 of step mo-401753.R2.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_401753_R2_H1_R1

open OMA.S_mo_401753 Multiset

theorem decrease {p q : Multiset ℕ} (h : Move p q) : q.sum < p.sum := by
  obtain ⟨a,b,hab,hb,hba,rfl⟩ := h
  have ha : a ∈ p := mem_of_le hab (by simp)
  have eq := congrArg Multiset.sum (cons_erase ha)
  rw [sum_cons] at eq
  split
  · omega
  · rw [sum_cons]
    omega

/-- The table need not contain every losing position. It need only
contain a reply to each possible move from each of its entries. -/
theorem certified (W : Finset (Multiset ℕ))
    (defend : ∀ p ∈ W, ∀ q, Move p q → ∃ r ∈ W, Move q r)
    (L : Set (Multiset ℕ)) (hL : IsPSet L) (p : Multiset ℕ) (hp : p ∈ W) : p ∈ L := by
  induction p using (measure (fun v : Multiset ℕ => v.sum)).wf.induction with
  | h p ih =>
    apply (hL p).mpr
    intro q hq hqL
    obtain ⟨r,hr,hm⟩ := defend p hp q hq
    exact (hL q).mp hqL r hm (ih r (show r.sum < p.sum from
      (decrease hm).trans (decrease hq)) hr)

/-- Each row has finite arithmetic witnesses and a finite reply table.
For a fixed k, the cutoff B k for finding k entries is uniform in n. -/
def H1 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, ∃ (A : Finset ℕ) (W : Finset (Multiset ℕ)),
    (∀ k ≤ n, k ≤ (A.filter (· ≤ B k)).card) ∧
    (∀ x ∈ A, 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → ∃ g a b c d : ℕ, 0 < g ∧
      x = g*(a+b) ∧ y = g*(c+d) ∧ a*d = b*c+1 ∧
      (((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (1,1,0,1) ∨
       ((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (1,0,1,1) ∨
       ((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (0,1,1,0))) ∧
    (∀ T : Finset ℕ, 3 ≤ T.card → T ⊆ A → T.val ∈ W) ∧
    ∀ p ∈ W, ∀ q, Move p q → ∃ r ∈ W, Move q r

/-- Compactness for rows of integers. There is no game or arithmetic
restriction on the rows, and they need not be nested. -/
def H2 : Prop :=
  ∀ A : ℕ → Finset ℕ, (∀ k : ℕ, ∃ b : ℕ, ∀ n ≥ k, k ≤ ((A n).filter (· ≤ b)).card) →
    ∃ S : Set ℕ, S.Infinite ∧ ∀ T : Finset ℕ, (T : Set ℕ) ⊆ S → ∃ n, T ⊆ A n

theorem main : H1 → H2 → OMA.R_mo_401753_R2.H1 := by
  rintro ⟨B,hB⟩ compact
  choose A W hcut hpos hpair htab hdef using hB
  obtain ⟨S,hinf,hit⟩ := compact A (fun k => ⟨B k,fun n hn => hcut n k hn⟩)
  refine ⟨S,hinf,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := hit {x} (by simpa using hx)
    exact hpos n x (hn (by simp))
  · intro x hx y hy hxy
    have sub : (↑({x,y} : Finset ℕ) : Set ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨n,hn⟩ := hit _ sub
    exact hpair n x (hn (by simp)) y (hn (by simp)) hxy
  · intro L hL T hc hs
    obtain ⟨n,hn⟩ := hit T hs
    exact certified (W n) (hdef n) L hL T.val (htab n T hc hn)

end OMA.R_mo_401753_R2_H1_R1
