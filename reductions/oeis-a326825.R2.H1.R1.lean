import OMAReductions.R_oeis_a326825_R2

namespace OMA.R_oeis_a326825_R2_H1_R1

open OMA.S_oeis_a326825


/-- Characterize invariant sets by doubling and arithmetic square windows. -/
def H1 : Prop :=
  ∀ C : ℕ → Prop, (∀ x, C (f x) ↔ C x) ↔
    (∀ x, C (2*x) ↔ C x) ∧
    (∀ v j : ℕ, j^2 ≤ v → v < j*(j+1) → (v+j*(j+1)/2)%2 = 1 →
      0 < v - j*(j+1)/2 ∧ 2*(v - j*(j+1)/2) < v ∧ (C v ↔ C (v - j*(j+1)/2)))

/-- A successful inverse chain forces descent within any such set. -/
def H2 : Prop :=
  ∀ C : ℕ → Prop, ((∀ x, C (2*x) ↔ C x) ∧
    (∀ v j : ℕ, j^2 ≤ v → v < j*(j+1) → (v+j*(j+1)/2)%2 = 1 →
      0 < v - j*(j+1)/2 ∧ 2*(v - j*(j+1)/2) < v ∧ (C v ↔ C (v - j*(j+1)/2)))) →
    ∀ z : ℕ, C z → ∀ d r : ℕ, 0 < d → r ≤ d → ∀ a b : ℕ → ℕ, a 0 = 2^r * z →
      (∀ i, i < d → (b i)^2 ≤ a i ∧ a i < b i*(b i+1) ∧
        (a i + b i*(b i+1)/2)%2 = 1 ∧ a (i+1) = a i - b i*(b i+1)/2) →
      ∃ m : ℕ, 0 < m ∧ m < z ∧ C m

/-- Only cuts through the band with no such chain at the lower end remain. -/
def H3 : Prop :=
  ∀ p n L : ℕ, 10 ≤ p → p % 4 = 2 →
    p*(p+1)/2 ≤ n → n < (p+2)*(p+3)/2 →
    (∀ j : ℕ, j^2 ≤ n → n < j*(j+1) → j*(j+1)%4 = 2) →
    2 ≤ L → L ≤ 5 → (∀ i, i < L → f^[i] n % 2 = 1) →
    let y := f^[L] n
    y%2 = 0 → ¬ 2^L ∣ y → 2^L*n < y → y < 2^L*((p+4)*(p+5)/2) →
    ∀ z, p*(p+1)/2 ≤ z → z ≤ n → z%2 = 1 →
    (∀ d r : ℕ, 0 < d → r ≤ d → ∀ a b : ℕ → ℕ, a 0 = 2^r * z →
      (∀ i, i < d → (b i)^2 ≤ a i ∧ a i < b i*(b i+1) ∧
        (a i + b i*(b i+1)/2)%2 = 1 ∧ a (i+1) = a i - b i*(b i+1)/2) → False) →
    ∀ C : ℕ → Prop, C n → C z → ((∀ x, C (2*x) ↔ C x) ∧
    (∀ v j : ℕ, j^2 ≤ v → v < j*(j+1) → (v+j*(j+1)/2)%2 = 1 →
      0 < v - j*(j+1)/2 ∧ 2*(v - j*(j+1)/2) < v ∧ (C v ↔ C (v - j*(j+1)/2)))) →
    ∃ m, 0 < m ∧ C m ∧ (m < z ∨ (n < m ∧ m < (p+4)*(p+5)/2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326825_R2.H1 := by
  classical
  intro cut descent escape p n L hp hr hl hu hw hL hU ho y he hd ha hb
  let C := fun m : ℕ => ∃ j k : ℕ, f^[j] y = f^[k] m
  have hC : ∀ x, C (f x) ↔ C x := by
    intro x
    constructor
    · rintro ⟨j,k,h⟩
      exact ⟨j,k+1,h⟩
    · rintro ⟨j,k,h⟩
      refine ⟨j+1,k,?_⟩
      rw [Function.iterate_succ_apply',h,← Function.iterate_succ_apply,
        Function.iterate_succ_apply']
  have cn : C n := ⟨0,L,rfl⟩
  have hn : 0 < n := by have := ho 0 (by omega); simp only [Function.iterate_zero_apply] at this; omega
  have ex : ∃ m, 0 < m ∧ C m := ⟨n,hn,cn⟩
  let z := Nat.find ex
  have hz : 0 < z ∧ C z := Nat.find_spec ex
  have small : ∀ m, 0 < m → C m → z ≤ m := fun m hm hc => Nat.find_min' ex ⟨hm,hc⟩
  have zn := small n hn cn
  have cc := (cut C).mp hC
  by_cases h : z < p*(p+1)/2
  · obtain ⟨j,k,hjk⟩ := hz.2
    exact ⟨j,k,z,hz.1,Or.inl h,hjk⟩
  have odd : z%2 = 1 := by
    by_contra hodd
    have hhalf : C (z/2) := (cc.1 _).mp (by rw [show 2*(z/2) = z by omega]; exact hz.2)
    have := small _ (by omega) hhalf
    omega
  have hm := escape p n L hp hr hl hu hw hL hU ho he hd ha hb z (by omega) zn odd
  have ans : ∃ m, 0 < m ∧ C m ∧ (m < z ∨ (n < m ∧ m < (p+4)*(p+5)/2)) := by
    refine hm ?_ C cn hz.2 cc
    intro d r h1 h2 a b h3 h4
    obtain ⟨m,mp,ml,mc⟩ := descent C cc z hz.2 d r h1 h2 a b h3 h4
    exact ml.not_ge (small m mp mc)
  obtain ⟨m,mp,mc,ms⟩ := ans
  obtain ⟨j,k,hjk⟩ := mc
  exact ⟨j,k,m,mp,Or.inr (ms.resolve_left (small m mp ⟨j,k,hjk⟩).not_gt),hjk⟩

end OMA.R_oeis_a326825_R2_H1_R1

