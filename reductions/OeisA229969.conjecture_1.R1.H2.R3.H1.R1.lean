import OMAReductions.R_OeisA229969_conjecture_1_R1_H2_R3

/-!
Count ordered representations by pairs from each of the five rows.
The additive convolution of the two-prime rows gives A, before any
quadratic test. Bound the subset B lost to small prime divisors, then
forget the order. The logarithmic budgets in H3 and H4 are unproved.
-/

namespace OMA.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1

open Finset

/-- Forgetting order costs at most a factor two, including the diagonal. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T S : Finset (ℕ × ℕ)),
    (∀ a ∈ S, a ∈ T ∨ ((a.1, n-a.1-a.2) ∈ T ∧ a.2 ≤ n-a.1)) →
    S.card ≤ 2 * T.card

/-- A rejected quadratic is detected by a prime with cube at most its value. -/
def H2 : Prop :=
  ∀ (A : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ), (∀ a ∈ A, 1 < f a) →
    A.card ≤ (A.filter (fun a => ∃ p ∈ (f a).primeFactors, p^3 ≤ f a)).card +
      (A.filter (fun a => f a < (f a).minFac^3)).card

/-- A convolution lower bound involving only the linear forms. -/
def H3 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let A := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
      let x := a.1
      let y := a.2
      let z := n-x-y
      x ≤ y ∧ x ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
        (2*x*y-1).Prime ∧ (2*x*z-1).Prime
    (Real.log n)^3 ≤ 9*(A.card:ℝ)

/-- Relative loss from sieving out the small prime divisors. -/
def H4 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let A := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
      let x := a.1
      let y := a.2
      let z := n-x-y
      x ≤ y ∧ x ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
        (2*x*y-1).Prime ∧ (2*x*z-1).Prime
    let f := fun a : ℕ × ℕ => 2*a.2*(n-a.1-a.2)-1
    let B := A.filter fun a => ∃ p ∈ (f a).primeFactors, p^3 ≤ f a
    (Real.log n)^2*(B.card:ℝ) ≤ ((Real.log n)^2-9)*(A.card:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA229969_conjecture_1_R1_H2_R3.H1 := by
  intro symmetry detect mass loss n hn _
  let A := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
      let x := a.1
      let y := a.2
      let z := n-x-y
      x ≤ y ∧ x ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
        (2*x*y-1).Prime ∧ (2*x*z-1).Prime
  let f := fun a : ℕ × ℕ => 2*a.2*(n-a.1-a.2)-1
  let B := A.filter fun a => ∃ p ∈ (f a).primeFactors, p^3 ≤ f a
  let S := A.filter fun a => f a < (f a).minFac^3
  let T := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
      let x := a.1
      let y := a.2
      let z := n-x-y
      let m := 2*y*z-1
      x ≤ y ∧ y ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
        (2*x*y-1).Prime ∧ (2*x*z-1).Prime ∧ m < m.minFac^3
  have hbig : ∀ a ∈ A, 1 < f a := by
    rintro ⟨x,y⟩ ha
    obtain ⟨_,_,_,hy,hz,_,_⟩ := mem_filter.mp ha
    have hy' : 2 ≤ y := by have := hy.two_le; change 2 ≤ 2*y-1 at this; omega
    have hz' : 2 ≤ n-x-y := by have := hz.two_le; change 2 ≤ 2*(n-x-y)-1 at this; omega
    have := Nat.mul_le_mul (show 4 ≤ 2*y by omega) hz'
    change 1 < 2*y*(n-x-y)-1
    omega
  have hc : A.card ≤ B.card + S.card := detect A f hbig
  have ht : S.card ≤ 2*T.card := by
    apply symmetry n T S
    rintro ⟨x,y⟩ h
    obtain ⟨ha,hr⟩ := mem_filter.mp h
    obtain ⟨hp,hxy,hxz,hy,hz,hu,hv⟩ := mem_filter.mp ha
    obtain ⟨hx,hy'⟩ := mem_product.mp hp
    change x ≤ n-x-y at hxz
    have xp : 0 < x := by
      change x ∈ ({4,6,10,15,21} : Finset ℕ) at hx
      simp only [mem_insert,mem_singleton] at hx
      omega
    change 2*y*(n-x-y)-1 < (2*y*(n-x-y)-1).minFac^3 at hr
    by_cases hle : y ≤ n-x-y
    · exact Or.inl (mem_filter.mpr ⟨hp,hxy,hle,hy,hz,hu,hv,hr⟩)
    right
    have hsub : y ≤ n-x := by omega
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_Icc.mpr ?_⟩,?_⟩,hsub⟩
    · change 1 ≤ n-x-y ∧ n-x-y ≤ n
      omega
    · dsimp only
      rw [Nat.sub_sub_self hsub, mul_right_comm 2 (n-x-y) y]
      exact ⟨hxz, by omega,hz,hy,hv,hu,hr⟩
  have ha : (Real.log n)^3 ≤ 9*(A.card:ℝ) := mass n hn
  have hb : (Real.log n)^2*(B.card:ℝ) ≤ ((Real.log n)^2-9)*(A.card:ℝ) := loss n hn
  have hu : (A.card:ℝ) ≤ B.card + 2*(T.card:ℝ) := by
    exact_mod_cast hc.trans (Nat.add_le_add_left ht _)
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change Real.log n ≤ 2*(T.card:ℝ)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hu (sq_nonneg (Real.log n))]

end OMA.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1
