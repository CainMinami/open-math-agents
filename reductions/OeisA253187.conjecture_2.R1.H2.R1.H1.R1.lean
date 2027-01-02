import OMAReductions.R_OeisA253187_conjecture_2_R1_H2_R1

/-!
Use the sum of two squares theorem for the first two polygonal terms.
For k from 5 to 7 the square residues force the needed congruences
up to sign. Only the choice of the final index remains.
-/

namespace OMA.R_OeisA253187_conjecture_2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ z : ℤ,
    z.natAbs ≤ Nat.generalizedPolygonalNumber k z ∧
    2 * (Nat.generalizedPolygonalNumber k z : ℤ) =
      ((k : ℤ) - 2) * z^2 - ((k : ℤ) - 4) * z ∧
    (0 ≤ z → Nat.generalizedPolygonalNumber k z = Nat.polygonalNumber k z.toNat)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 7 → ∀ N : ℕ,
    let T := 8 * (k-2)*N + 2*(k-4)^2
    (∀ q ∈ T.primeFactors, q % 4 = 3 → Even (padicValNat q T)) →
    ∃ x y : ℤ, (2*((k : ℤ)-2)*x - ((k : ℤ)-4))^2 +
      (2*((k : ℤ)-2)*y - ((k : ℤ)-4))^2 = 8*((k : ℤ)-2)*N + 2*((k : ℤ)-4)^2

def H3 : Prop :=
  ∀ k m : ℕ, (k,m) ∈ OeisA253187.cPairs → ∀ n : ℕ, 3000 < n →
    ∃ z : ℤ, Nat.generalizedPolygonalNumber m z ≤ n ∧
      let T := 8 * (k-2) * (n - Nat.generalizedPolygonalNumber m z) + 2*(k-4)^2
      ∀ q ∈ T.primeFactors, q % 4 = 3 → Even (padicValNat q T)

theorem main : H1 → H2 → H3 → OMA.R_OeisA253187_conjecture_2_R1_H2_R1.H1 := by
  intro poly lift chooseZ k m hkm n hn
  obtain ⟨hk, hk', hm⟩ : 5 ≤ k ∧ k ≤ 7 ∧ 5 ≤ m := by
    simp [OeisA253187.cPairs] at hkm
    omega
  obtain ⟨z,hz,hT⟩ := chooseZ k m hkm n hn
  let N := n - Nat.generalizedPolygonalNumber m z
  obtain ⟨x,y,he⟩ := lift k hk hk' N hT
  obtain ⟨hx,hx',px⟩ := poly k hk x
  obtain ⟨hy,hy',py⟩ := poly k hk y
  have hab := (poly m hm z).1.trans hz
  have hsum : Nat.generalizedPolygonalNumber k x + Nat.generalizedPolygonalNumber k y +
      Nat.generalizedPolygonalNumber m z = n := by
    have hh : 8*((k : ℤ)-2) * ((Nat.generalizedPolygonalNumber k x : ℤ) +
        Nat.generalizedPolygonalNumber k y) = 8*((k : ℤ)-2)*N := by
      linear_combination he + 4*((k : ℤ)-2)*hx' + 4*((k : ℤ)-2)*hy'
    have h := mul_left_cancel₀ (show 8*((k : ℤ)-2) ≠ 0 by omega) hh
    unfold N at h
    omega
  have hi : z ∈ Icc (-(n : ℤ)) (n : ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hxr : x.natAbs ∈ range (n+1) := mem_range.mpr (by omega)
  have hyr : y.natAbs ∈ range (n+1) := mem_range.mpr (by omega)
  have xp (h : 0 ≤ x) : Nat.polygonalNumber k x.natAbs = Nat.generalizedPolygonalNumber k x := by
    rw [show x.natAbs = x.toNat by omega, ← px h]
  have yp (h : 0 ≤ y) : Nat.polygonalNumber k y.natAbs = Nat.generalizedPolygonalNumber k y := by
    rw [show y.natAbs = y.toNat by omega, ← py h]
  rcases le_total 0 x with h | h
  · refine ⟨((x.natAbs,y.natAbs),z),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hxr,hyr⟩,hi⟩,?_⟩⟩
    dsimp only
    rcases le_total 0 y with h' | h'
    · exact Or.inl (by rw [xp h, yp h']; exact hsum)
    · exact Or.inr (Or.inr (by rw [xp h, show -(y.natAbs : ℤ) = y by omega]; exact hsum))
  · refine ⟨((y.natAbs,x.natAbs),z),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hyr,hxr⟩,hi⟩,?_⟩⟩
    dsimp only
    rcases le_total 0 y with h' | h'
    · exact Or.inr (Or.inr (by rw [yp h', show -(x.natAbs : ℤ) = x by omega, add_comm
        (Nat.generalizedPolygonalNumber k y)]; exact hsum))
    · exact Or.inr (Or.inl (by
        rw [show -(x.natAbs : ℤ) = x by omega, show -(y.natAbs : ℤ) = y by omega,
          add_comm (Nat.generalizedPolygonalNumber k y)]
        exact hsum))

end OMA.R_OeisA253187_conjecture_2_R1_H2_R1_H1_R1
