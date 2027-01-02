import OMAReductions.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a273404

/-! If two admissible first-coordinate pairs have the same square norm, a common
second-coordinate pair gives two distinct four-square representations. Conversely,
two distinct ordered second-coordinate pairs of the same norm can share the same
admissible first-coordinate pair. Both sufficient conditions remove entire
families of inputs before splitting the remaining primitive inputs by divisibility by eight. -/

private lemma finite_reps (m : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,h⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

private theorem share_tail (n:ℕ) (h: ∃ x y u v z w : ℕ, (x,y) ≠ (u,v) ∧ z ≤ w ∧ IsSquare (x+24*y) ∧ IsSquare (u+24*v) ∧ x^2+y^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2) : 1 < a n := by
  obtain ⟨x,y,u,v,z,w,ne,hzw,hxy,huv,heq,hn⟩ := h
  apply (Set.one_lt_ncard_iff (finite_reps n)).mpr
  refine ⟨(x,y,z,w),(u,v,z,w),?_,?_,?_⟩
  · exact ⟨hzw,hxy,hn.symm⟩
  · exact ⟨hzw,huv,by change u^2+v^2+z^2+w^2=n; omega⟩
  · intro e
    exact ne (congrArg (fun t : ℕ×ℕ×ℕ×ℕ => (t.1,t.2.1)) e)

private theorem share_head (n:ℕ) (h: ∃ x y z w u v : ℕ, (z,w) ≠ (u,v) ∧ z ≤ w ∧ u ≤ v ∧ IsSquare (x+24*y) ∧ z^2+w^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2) : 1 < a n := by
  obtain ⟨x,y,z,w,u,v,ne,hzw,huv,hxy,heq,hn⟩ := h
  apply (Set.one_lt_ncard_iff (finite_reps n)).mpr
  refine ⟨(x,y,z,w),(x,y,u,v),?_,?_,?_⟩
  · exact ⟨hzw,hxy,hn.symm⟩
  · exact ⟨huv,hxy,by change x^2+y^2+u^2+v^2=n; omega⟩
  · intro e
    exact ne (congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.2) e)

def H1 : Prop := ∀ n : ℕ, 632 < n → ¬16∣n →
  (∀ q : ℕ, 2 ≤ q → ¬q^4∣n) → n%8≠0 →
  (¬(∃ x y u v z w : ℕ, (x,y) ≠ (u,v) ∧ z ≤ w ∧ IsSquare (x+24*y) ∧ IsSquare (u+24*v) ∧ x^2+y^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2)) → (¬(∃ x y z w u v : ℕ, (z,w) ≠ (u,v) ∧ z ≤ w ∧ u ≤ v ∧ IsSquare (x+24*y) ∧ z^2+w^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2)) → 1 < a n

def H2 : Prop := ∀ n : ℕ, 632 < n → ¬16∣n →
  (∀ q : ℕ, 2 ≤ q → ¬q^4∣n) → n%8=0 →
  (¬(∃ x y u v z w : ℕ, (x,y) ≠ (u,v) ∧ z ≤ w ∧ IsSquare (x+24*y) ∧ IsSquare (u+24*v) ∧ x^2+y^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2)) → (¬(∃ x y z w u v : ℕ, (z,w) ≠ (u,v) ∧ z ≤ w ∧ u ≤ v ∧ IsSquare (x+24*y) ∧ z^2+w^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2)) → 1 < a n

theorem main : H1 → H2 → OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hodd heven n hn h16 hfree
  by_cases hA : ∃ x y u v z w : ℕ, (x,y) ≠ (u,v) ∧ z ≤ w ∧ IsSquare (x+24*y) ∧ IsSquare (u+24*v) ∧ x^2+y^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2
  · exact share_tail n hA
  by_cases hB : ∃ x y z w u v : ℕ, (z,w) ≠ (u,v) ∧ z ≤ w ∧ u ≤ v ∧ IsSquare (x+24*y) ∧ z^2+w^2=u^2+v^2 ∧ n=x^2+y^2+z^2+w^2
  · exact share_head n hB
  by_cases h : n%8=0
  · exact heven n hn h16 hfree h hA hB
  · exact hodd n hn h16 hfree h hA hB

end OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1_H1_R1
