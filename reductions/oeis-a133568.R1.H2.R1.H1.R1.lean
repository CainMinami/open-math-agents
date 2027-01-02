import OMAReductions.R_oeis_a133568_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a133568_R1_H2_R1_H1_R1
open OMA.S_oeis_a133568 Finset

/-- A value at a maximizing row determines exactly which inputs were used. -/
def H1 : Prop := ∀ n : ℕ, ∀ r : Fin n → ℕ, IsRow r →
    ∀ s t x, Evaluates r s x → Evaluates r t x → s = t

/-- The remaining equation has a small additive factor. Neither side of
    the reciprocal pair admits a quotient decomposition on its support. -/
def H2 : Prop := ∀ n ≥ 5, ∀ r : Fin n → ℕ, IsRow r →
    let ratio := fun (s : Finset (Fin n)) (x : ℚ) =>
      ∃ u v a b, Disjoint u v ∧ Evaluates r u a ∧ Evaluates r v b ∧ b ≠ 0 ∧
        s = u ∪ v ∧ x = a/b
    ∀ u v w t p q z y d, Disjoint u v → Disjoint (u ∪ v) w →
      Evaluates r u p → Evaluates r v q → (d = p+q ∨ d = p-q) → |d| < 1 →
      ((w = ∅ ∧ z = 1) ∨ Evaluates r w z) → Evaluates r t y →
      u ∪ v ∪ w ∪ t = univ → |d*z| < 1 → 1 < |y| →
      ¬ ratio (u ∪ v ∪ w) (d*z) → ¬ ratio t y →
      d*z*y = 1 → Evaluates r (u ∪ v ∪ w) y ∨ Evaluates r t (d*z)

variable {n : ℕ} {r : Fin n → ℕ} {s t : Finset (Fin n)} {x y : ℚ}

/-- A subunit expression is either a quotient or has a small additive
    factor. Products preserve quotients by absorbing the other factor
    into the numerator. -/
theorem extract_factor (hr : IsRow r) (e : Evaluates r s x) (hx : |x| < 1) :
    (∃ u v a b, Disjoint u v ∧ Evaluates r u a ∧ Evaluates r v b ∧ b ≠ 0 ∧
        s = u ∪ v ∧ x = a/b) ∨
    ∃ u v w p q z d, Disjoint u v ∧ Disjoint (u ∪ v) w ∧
      Evaluates r u p ∧ Evaluates r v q ∧ (d = p+q ∨ d = p-q) ∧ |d| < 1 ∧
      ((w = ∅ ∧ z = 1) ∨ Evaluates r w z) ∧ s = u ∪ v ∪ w ∧ x = d*z := by
  let P := fun (s : Finset (Fin n)) (x : ℚ) =>
    (∃ u v a b, Disjoint u v ∧ Evaluates r u a ∧ Evaluates r v b ∧ b ≠ 0 ∧
        s = u ∪ v ∧ x = a/b) ∨
    ∃ u v w p q z d, Disjoint u v ∧ Disjoint (u ∪ v) w ∧
      Evaluates r u p ∧ Evaluates r v q ∧ (d = p+q ∨ d = p-q) ∧ |d| < 1 ∧
      ((w = ∅ ∧ z = 1) ∨ Evaluates r w z) ∧ s = u ∪ v ∪ w ∧ x = d*z
  have extend {s t x y} (a : P s x) (b : Evaluates r t y) (hd : Disjoint s t) :
      P (s ∪ t) (x*y) := by
    rcases a with ⟨u,v,p,q,h,ep,eq,hq,rfl,rfl⟩|⟨u,v,w,p,q,z,d,h,hw,ep,eq,he,hl,ew,rfl,rfl⟩
    · obtain ⟨hu,hv⟩ := disjoint_union_left.mp hd
      exact Or.inl ⟨u ∪ t,v,p*y,q,disjoint_union_left.mpr ⟨h,hv.symm⟩,
        Evaluates.mul hu ep b,eq,hq,by rw [union_right_comm],by ring⟩
    · obtain ⟨hu,hv⟩ := disjoint_union_left.mp hd
      refine Or.inr ⟨u,v,w ∪ t,p,q,z*y,d,h,disjoint_union_right.mpr ⟨hw,hu⟩,
        ep,eq,he,hl,Or.inr ?_,union_assoc _ _ _,mul_assoc _ _ _⟩
      rcases ew with ⟨rfl,rfl⟩|ew
      · simpa using b
      · exact Evaluates.mul hv ew b
  change P s x
  induction e with
  | input i =>
    have hi : (1 : ℚ) ≤ r i := by exact_mod_cast (show 1 ≤ r i from hr.1 i)
    exact (hx.not_ge (hi.trans (le_abs_self _))).elim
  | add hd ex ey _ _ =>
    exact Or.inr ⟨_,_,∅,_,_,1,_,hd,by simp,ex,ey,Or.inl rfl,hx,
      Or.inl ⟨rfl,rfl⟩,by simp,by simp⟩
  | sub hd ex ey _ _ =>
    exact Or.inr ⟨_,_,∅,_,_,1,_,hd,by simp,ex,ey,Or.inr rfl,hx,
      Or.inl ⟨rfl,rfl⟩,by simp,by simp⟩
  | @mul s t x y hd ex ey a b =>
    by_cases h : |x| < 1
    · exact extend (a h) ey hd
    have hy : |y| < 1 := by
      by_contra! hn
      rw [abs_mul] at hx
      exact hx.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt h) hn)
    rw [union_comm, mul_comm]
    exact extend (b hy) ex hd.symm
  | div hd h ex ey _ _ => exact Or.inl ⟨_,_,_,_,hd,ex,ey,h,rfl,rfl⟩

theorem ratio_invert (a : ∃ u v p q, Disjoint u v ∧ Evaluates r u p ∧ Evaluates r v q ∧
    q ≠ 0 ∧ s = u ∪ v ∧ x = p/q) (h : x*y = 1) : Evaluates r s y := by
  obtain ⟨u,v,p,q,hd,ep,eq,hq,rfl,rfl⟩ := a
  have hp : p ≠ 0 := by intro he; simp [he] at h
  have he : y = q/p := by
    rw [eq_div_iff hp, mul_comm]
    rwa [div_mul_eq_mul_div, div_eq_iff hq, one_mul] at h
  rw [he, union_comm]
  exact Evaluates.div hd.symm hp eq ep

theorem ordered (h₁ : H1) (h₂ : H2) (hn : n ≥ 5) (hr : IsRow r)
    (ex : Evaluates r s x) (ey : Evaluates r t y) (cov : s ∪ t = univ)
    (inv : x*y = 1) (le : |x| ≤ |y|) : s = t := by
  have h : |x| * |y| = 1 := by rw [← abs_mul,inv,abs_one]
  by_cases he : |x| = |y|
  · have hx : x^2 = 1 := by
      rw [← he,← sq,sq_abs] at h
      exact h
    have hnz : x ≠ 0 := by intro hz; simp [hz] at inv
    have heq : x = y := mul_left_cancel₀ hnz ((pow_two x).symm.trans (hx.trans inv.symm))
    subst y
    exact h₁ n r hr _ _ _ ex ey
  have hlt := lt_of_le_of_ne le he
  have lo : |x| < 1 := by
    by_contra! h'
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : 0 < |x|)]
  have hi : 1 < |y| := by
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_left h' (abs_nonneg x)]
  by_cases qx : ∃ u v a b, Disjoint u v ∧ Evaluates r u a ∧ Evaluates r v b ∧
      b ≠ 0 ∧ s = u ∪ v ∧ x = a/b
  · exact h₁ n r hr _ _ _ (ratio_invert qx inv) ey
  by_cases qy : ∃ u v a b, Disjoint u v ∧ Evaluates r u a ∧ Evaluates r v b ∧
      b ≠ 0 ∧ t = u ∪ v ∧ y = a/b
  · exact h₁ n r hr _ _ _ ex (ratio_invert qy ((mul_comm _ _).trans inv))
  obtain ⟨i,j,w,p,q,z,d,hij,hw,ep,eq,hadd,hl,ew,rfl,rfl⟩ :=
    (extract_factor hr ex lo).resolve_left qx
  rcases h₂ n hn r hr i j w t p q z y d hij hw ep eq hadd hl ew ey cov lo hi qx qy inv with u|v
  · exact h₁ n r hr _ _ _ u ey
  · exact h₁ n r hr _ _ _ ex v

theorem main : H1 → H2 → OMA.R_oeis_a133568_R1_H2_R1.H1 := by
  intro a b n hn r hr s t x y ex ey cov inv
  rcases le_total |x| |y| with h|h
  · exact ordered a b hn hr ex ey cov inv h
  · exact (ordered a b hn hr ey ex ((union_comm _ _).trans cov)
      ((mul_comm _ _).trans inv) h).symm

end OMA.R_oeis_a133568_R1_H2_R1_H1_R1
