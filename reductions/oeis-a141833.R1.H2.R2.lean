import OMAReductions.R_oeis_a141833_R1
import Mathlib

/-! Represent the denominator as a dot product of two continuant columns.
One starts at (1,0), and the other starts with a final quotient from 2 to 5.
The square bounds in H4 allow a search with both leading coordinates at
most six times the square root of the desired denominator. H3 joins the
two columns by moving steps from the left factor to the right factor. -/

open OMA.S_oeis_a141833

namespace OMA.R_oeis_a141833_R1_H2_R2

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 2 ≤ zar n

def H2 : Prop :=
    ∀ u v q : ℕ, 1 ≤ v → v < u → Nat.Coprime v u →
    (quots u v).foldr max 0 ≤ 5 → 1 ≤ q → q ≤ 5 →
    1 ≤ u ∧ u < q*u+v ∧ Nat.Coprime u (q*u+v) ∧
      (quots (q*u+v) u).foldr max 0 ≤ 5

def H3 : Prop :=
    ∀ P : ℕ → ℕ → Prop,
    (∀ c : ℕ, 2 ≤ c → c ≤ 5 → P c 1) →
    (∀ u v q : ℕ, P u v → 1 ≤ q → q ≤ 5 → P (q*u+v) u) →
    let R := fun (s t : ℕ × ℕ) =>
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ 5 ∧ t = (q*s.1+s.2, s.1)
    ∀ c : ℕ, 2 ≤ c → c ≤ 5 → ∀ s t : ℕ × ℕ,
    Relation.ReflTransGen R (1,0) s → Relation.ReflTransGen R (c,1) t →
    ∃ z : ℕ, P (s.1*t.1 + s.2*t.2) z

def H4 : Prop :=
    let R := fun (s t : ℕ × ℕ) =>
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ 5 ∧ t = (q*s.1+s.2, s.1)
    ∀ n : ℕ, 200 < n → ∃ (c : ℕ) (s t : ℕ × ℕ), 2 ≤ c ∧ c ≤ 5 ∧
      Relation.ReflTransGen R (1,0) s ∧ Relation.ReflTransGen R (c,1) t ∧
      s.1^2 ≤ n ∧ n < 36*s.1^2 ∧ n = s.1*t.1 + s.2*t.2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a141833_R1.H2 := by
  intro lower extend join cover n hn hlo
  let P (u v : ℕ) := 1 ≤ v ∧ v < u ∧ Nat.Coprime v u ∧ (quots u v).foldr max 0 ≤ 5
  have seed (c : ℕ) (h : 2 ≤ c) (hc : c ≤ 5) : P c 1 := by
    refine ⟨le_rfl,h,Nat.coprime_one_left c,?_⟩
    simpa [quots, quotsAux] using hc
  have step (u v q : ℕ) (h : P u v) (h1 : 1 ≤ q) (h5 : q ≤ 5) : P (q*u+v) u :=
    extend u v q h.1 h.2.1 h.2.2.1 h.2.2.2 h1 h5
  obtain ⟨c,s,t,hc,hc',hs,ht,_,_,he⟩ := cover n hlo
  obtain ⟨z,hz⟩ := join P seed step c hc hc' s t hs ht
  rw [← he] at hz
  refine ⟨lower n hn, le_trans ?_ hz.2.2.2⟩
  unfold zar
  apply Nat.sInf_le
  exact ⟨z,hz.1,hz.2.1,hz.2.2.1,rfl⟩

end OMA.R_oeis_a141833_R1_H2_R2
