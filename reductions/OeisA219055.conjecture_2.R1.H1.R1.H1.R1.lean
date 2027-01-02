import OMAReductions.R_OeisA219055_conjecture_2_R1_H1_R1
import Mathlib

/-!
The four forms in the summation variable q have forbidden residues
0, -b, n and n+a. The first three hypotheses bound proper prime
powers, control all four exceptional sets together, and prove local
admissibility. The remaining estimate only counts prime powers
and only uses nonnegative shifts. For a negative second shift,
translate the even input by the absolute value of that shift.
-/

namespace OMA.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1

def H1 : Prop := ∀ m : ℕ, ∃ B : Finset ℕ, B.card ≤ (m.sqrt+1)*(Nat.log 2 m+1) ∧
  ∀ x ≤ m, IsPrimePow x → x ∉ B → Nat.Prime x

def H2 : Prop :=
  ∀ n a b : ℕ, ∀ S B : Finset ℕ, (∀ q ∈ S, q ≤ n) → 4*B.card < S.card →
    ∃ q ∈ S, q ∉ B ∧ q+b ∉ B ∧ n-q ∉ B ∧ n-q+a ∉ B

def H3 : Prop := ∀ a b : ℕ, 6 ∣ a → 6 ∣ b → ∀ n : ℕ, Even n → ∀ p : ℕ, p.Prime →
      ∃ t : ℕ, t < p ∧ t ∉ ({0,(p-b%p)%p,n%p,(n+a)%p} : Finset ℕ)

def H4 : Prop :=
  ∀ a b : ℕ, (∀ n : ℕ, Even n → ∀ p : ℕ, p.Prime →
      ∃ t : ℕ, t < p ∧ t ∉ ({0,(p-b%p)%p,n%p,(n+a)%p} : Finset ℕ)) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∃ S : Finset ℕ,
      4*((Nat.sqrt (n+a)+1)*(Nat.log 2 (n+a)+1)) < S.card ∧
      ∀ q ∈ S, q+b < n-q ∧ IsPrimePow q ∧ IsPrimePow (q+b) ∧
        IsPrimePow (n-q) ∧ IsPrimePow (n-q+a)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA219055_conjecture_2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 d₁ d₂ hd ha hb
  let a := (-d₁).toNat
  let b := d₂.natAbs
  let c := (-d₂).toNat
  have ea : (a : ℤ) = -d₁ := by unfold a; omega
  have eb : (b : ℤ) = d₂ ∨ (b : ℤ) = -d₂ := by unfold b; omega
  have h6a : 6 ∣ a := by omega
  have h6b : 6 ∣ b := by omega
  have h6c : 6 ∣ c := by unfold c; omega
  obtain ⟨N,hN⟩ := h4 a b (h3 a b h6a h6b)
  refine ⟨N+c, ?_⟩
  intro n hn he
  let m := n-c
  have em : m+c=n := by unfold m; omega
  have hem : Even m := by rw [Nat.even_iff] at he ⊢; omega
  obtain ⟨S,hsize,hS⟩ := hN m (by omega) hem
  obtain ⟨B,hcard,hB⟩ := h1 (m+a)
  have hsm (q : ℕ) (hq : q ∈ S) : q ≤ m := by have := (hS q hq).1; omega
  obtain ⟨q,hq,hq₁,hq₂,hp₁,hp₂⟩ := h2 m a b S B hsm (by omega)
  obtain ⟨hlt,u,v,w,z⟩ := hS q hq
  have pq := hB q (by omega) u hq₁
  have pq' := hB (q+b) (by omega) v hq₂
  have pp := hB (m-q) (by omega) w hp₁
  have pp' := hB (m-q+a) (by omega) z hp₂
  rw [Nat.even_iff] at he
  rw [he,add_zero]
  rcases le_total 0 d₂ with h | h
  · have hc : c = 0 := by unfold c; omega
    exact ⟨m-q,q,m-q+a,q+b,by omega,pp,pq,pp',pq',by omega,by omega,by omega⟩
  · have hc : c = b := by unfold c; omega
    exact ⟨m-q,q+b,m-q+a,q,hlt,pp,pq',pp',pq,by omega,by omega,by omega⟩

end OMA.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1
