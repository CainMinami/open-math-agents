import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1

/-!
Translate a tuple to start at zero. For each prime at most k, choose a
residue to omit. A diameter is minimal when some sieve leaves at least k
points and every sieve on the interval shortened by one leaves fewer.
-/

namespace OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a227156

def H1 : Prop :=
  ∀ k d : ℕ, (∃ f : (p : {p : Fin (k+1) // p.val.Prime}) → Fin p.val.val,
    k ≤ ((Finset.Icc (0 : ℤ) ↑(d : ℕ)).filter fun z =>
       ∀ p : {p : Fin (k+1) // p.val.Prime}, ¬ (p.val.val : ℤ) ∣ z - ↑(f p).val).card) →
    ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ≤ d

def H2 : Prop :=
  ∀ k d : ℕ, 0 < k → ∀ H : Finset ℤ, H.card = k → Admissible H →
    (∀ x ∈ H, ∀ y ∈ H, x - y ≤ d) →
    ∃ f : (p : {p : Fin (k+1) // p.val.Prime}) → Fin p.val.val,
    k ≤ ((Finset.Icc (0 : ℤ) ↑(d : ℕ)).filter fun z =>
       ∀ p : {p : Fin (k+1) // p.val.Prime}, ¬ (p.val.val : ℤ) ∣ z - ↑(f p).val).card

def H3 : Prop :=
  ∀ n : ℕ, 154 < n → n ≤ 304 →
  ∃ x y k : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ 0 < k ∧ k ≤ x*y+1 ∧
    (∃ f : (p : {p : Fin (k+1) // p.val.Prime}) → Fin p.val.val,
    k ≤ ((Finset.Icc (0 : ℤ) ↑(x*y : ℕ)).filter fun z =>
       ∀ p : {p : Fin (k+1) // p.val.Prime}, ¬ (p.val.val : ℤ) ∣ z - ↑(f p).val).card) ∧
    ∀ f : (p : {p : Fin (k+1) // p.val.Prime}) → Fin p.val.val,
    ((Finset.Icc (0 : ℤ) ↑(x*y-1 : ℕ)).filter fun z =>
       ∀ p : {p : Fin (k+1) // p.val.Prime}, ¬ (p.val.val : ℤ) ∣ z - ↑(f p).val).card < k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro build cover cert n hn _ hn'
  obtain ⟨x,y,k,hx,hy,hs,hk,_,hlarge,hsmall⟩ := cert n hn hn'
  refine ⟨x,y,hx,hy,hs,k,?_⟩
  let D := {d : ℕ | ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧
    ∀ a ∈ H, ∀ b ∈ H, a - b ≤ d}
  have good : x * y ∈ D := build k (x*y) hlarge
  change x*y = sInf D
  refine le_antisymm ?_ (Nat.sInf_le good)
  by_contra! hlt
  obtain ⟨H,hc,ha,hd⟩ := Nat.sInf_mem (show D.Nonempty from ⟨_,good⟩)
  have hb : sInf D ≤ x*y-1 := by omega
  obtain ⟨f,hf⟩ := cover k (x*y-1) hk H hc ha
    (fun a h b h' => le_trans (hd a h b h') (Int.ofNat_le.mpr hb))
  exact (Nat.not_le_of_gt (hsmall f)) hf

end OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1_H1_R1
