import OMAReductions.R_OeisA253187_conjecture_2_R2

/-!
# A one-variable test by small prime valuations

After choosing the third index, the other two indices correspond
to a sum of two squares. Dividing the target by two, or by eight
for hexagonal numbers, leaves a number congruent to one modulo four.
For that number, only the primes through its square root need to be
tested. The open step selects the third index from the local data.
-/

namespace OMA.R_OeisA253187_conjecture_2_R2_H2_R2
open OeisA253187

def H1 : Prop := ∀ M : ℕ, M%4=1 →
  (∀ q ∈ M.primeFactors, q%4=3 → q^2 ≤ M → Even (padicValNat q M)) →
  ∃ a b : ℕ, M=a^2+b^2

def H2 : Prop := ∀ k : ℤ, 5 ≤ k → k ≤ 7 → ∀ u v N : ℤ,
  u^2+v^2 = 4*(k-2)*N+2*(k-4)^2 →
  ∃ x : ℤ, (2*(k-2)*x-(k-4))^2 = u^2

def H3 : Prop := ∀ k m : ℕ, (k,m) ∈ cPairs → ∀ n : ℕ,
  let D := fun z : ℤ =>
    4*((k:ℤ)-2)*(2*(n:ℤ)-(((m:ℤ)-2)*z^2-((m:ℤ)-4)*z)) + 2*((k:ℤ)-4)^2
  (∀ q : ℕ, 0 < q → ∃ u v z : ℤ, Int.ModEq (q:ℤ) (u^2+v^2) (D z)) →
  ∃ z : ℤ, ∃ M : ℕ, D z = 2*(if k=6 then (2:ℤ) else 1)^2*M ∧ M%4=1 ∧
    ∀ q ∈ M.primeFactors, q%4=3 → q^2 ≤ M → Even (padicValNat q M)

theorem main : H1 → H2 → H3 → OMA.R_OeisA253187_conjecture_2_R2.H2 := by
  intro h₁ h₂ h₃ k m hkm n F hloc
  have hk : 5 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 7 := by
    simp [cPairs] at hkm
    omega
  let D := fun z : ℤ => 4*((k:ℤ)-2)*(2*(n:ℤ)-F m z) + 2*((k:ℤ)-4)^2
  have loc (q : ℕ) (hq : 0 < q) : ∃ u v z : ℤ, Int.ModEq (q:ℤ) (u^2+v^2) (D z) := by
    obtain ⟨x,y,z,hh⟩ := hloc q hq
    refine ⟨2*((k:ℤ)-2)*x-((k:ℤ)-4),2*((k:ℤ)-2)*y-((k:ℤ)-4),z,?_⟩
    apply Int.modEq_iff_dvd.mpr
    have hd := Int.modEq_iff_dvd.mp hh
    obtain ⟨r,hr⟩ := hd
    refine ⟨4*((k:ℤ)-2)*r,?_⟩
    unfold D F
    unfold F at hr
    linear_combination 4*((k:ℤ)-2)*hr
  obtain ⟨z,M,hM,h4,hp⟩ := h₃ k m hkm n loc
  obtain ⟨a,b,he⟩ := h₁ M h4 hp
  let t := if k=6 then (2:ℤ) else 1
  let u := t*((a:ℤ)+b)
  let v := t*((a:ℤ)-b)
  let N := 2*(n:ℤ)-F m z
  have hsum : u^2+v^2 = 4*((k:ℤ)-2)*N + 2*((k:ℤ)-4)^2 := by
    change D z = 2*t^2*(M:ℤ) at hM
    change u^2+v^2 = D z
    rw [hM,he]
    unfold u v
    push_cast
    ring
  obtain ⟨x,hx⟩ := h₂ _ hk.1 hk.2 u v N hsum
  obtain ⟨y,hy⟩ := h₂ _ hk.1 hk.2 v u N ((add_comm _ _).trans hsum)
  refine ⟨x,y,z,?_⟩
  have hxy : F k x + F k y = N := by
    apply mul_left_cancel₀ (by omega : 4*((k:ℤ)-2) ≠ 0)
    unfold F
    linear_combination hx + hy + hsum
  unfold N at hxy
  omega

end OMA.R_OeisA253187_conjecture_2_R2_H2_R2
