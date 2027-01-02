import OMAReductions.R_arxiv_2209_09843_R2_H1_R2

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2209.09843, Conjecture 1.2

namespace OMA.R_arxiv_2209_09843_R2_H1_R2_H2_R1

open Finset

/-- Only two families of rows are needed for this arithmetic constraint.
There is no sign condition on any coefficient. -/
def H1 : Prop :=
  ∀ (L B : Finset ℕ) (l i : ℕ), l ∈ L → i ∈ L → l < i → (∀ a ∈ L, l ≤ a) →
    ∀ (t : ℝ) (w : ℕ → ℝ), (∃ b ∈ B, w b = 1) →
    (∀ a ∈ L, a = l ∨ a = i → ∀ b ∈ B,
      ∑ p ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
        (if p.1 = i then t else 1) * w p.2 = 1) →
    Submodule.span ℤ (w '' (↑B : Set ℕ)) = (Algebra.adjoin ℤ {t}).toSubmodule

/-- The outstanding case has integral exceptional weight, and the right
coefficients generate the entire order additively. -/
def H2 : Prop :=
  ∀ (left right holes : Finset ℕ) (i : ℕ), i ∈ left → holes ⊆ right → 2 ≤ holes.card →
    (∀ a ∈ left, ∀ b ∈ right, (∀ u ∈ left, ∀ v ∈ right, u + v = a + b → u = a) ↔ a ≠ i ∧ b ∉ holes) →
    ∀ l u : ℕ, l ∈ left → u ∈ left → l < i → i < u →
    (∀ x ∈ left, l ≤ x ∧ x ≤ u) →
    (∀ x ∈ left, ∀ y ∈ left, y ≠ i → y + l ≠ x + i ∧ y + u ≠ x + i) →
    2 * left.card < u - l + 4 →
    (∃ x ∈ left, x ≠ l ∧ x ≠ i ∧ x ≠ u) →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ weight : ℕ → ℝ,
    (∀ b ∈ right, (b ∈ holes → 0 < weight b ∧ weight b < 1) ∧ (b ∉ holes → weight b = 1)) →
    IsIntegral ℤ t →
    Submodule.span ℤ (weight '' (↑right : Set ℕ)) = (Algebra.adjoin ℤ {t}).toSubmodule →
    ¬ ∀ a ∈ left, ∀ b ∈ right,
      ∑ pair ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right),
        (if pair.1 = i then t else 1) * weight pair.2 = 1

/-- Remove one specified summand from its convolution row. -/
theorem isolate {L B : Finset ℕ} {a b i : ℕ} {t : ℝ} {w : ℕ → ℝ}
    (ha : a ∈ L) (hb : b ∈ B)
    (row : ∑ p ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
      (if p.1 = i then t else 1) * w p.2 = 1)
    (N : Submodule ℤ ℝ) (one : (1 : ℝ) ∈ N)
    (other : ∀ x ∈ L, ∀ y ∈ B, x + y = a + b → x ≠ a →
      (if x = i then t else 1) * w y ∈ N) :
    (if a = i then t else 1) * w b ∈ N := by
  let D := (antidiagonal (a + b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B)
  let f := fun p : ℕ × ℕ => (if p.1 = i then t else 1) * w p.2
  have ab : (a,b) ∈ D := mem_filter.mpr ⟨mem_antidiagonal.mpr rfl, ha, hb⟩
  have rest : ∑ p ∈ D.erase (a,b), f p ∈ N := by
    apply N.sum_mem
    rintro ⟨x,y⟩ h
    obtain ⟨ne, mem⟩ := mem_erase.mp h
    obtain ⟨eq,hx,hy⟩ := mem_filter.mp mem
    have e : x + y = a + b := mem_antidiagonal.mp eq
    exact other x hx y hy e (by intro hxa; exact ne (Prod.ext hxa (by change y = b; omega)))
  have total : f (a,b) + ∑ p ∈ D.erase (a,b), f p = 1 :=
    (add_sum_erase D f ab).trans row
  change f (a,b) ∈ N
  rw [eq_sub_of_add_eq total]
  exact N.sub_mem one rest

theorem order_span : H1 := by
  intro L B l i hl hi li low t w unit rows
  let N := Submodule.span ℤ (w '' (↑B : Set ℕ))
  let A := Algebra.adjoin ℤ ({t} : Set ℝ)
  have gen : ∀ b ∈ B, w b ∈ N := fun b hb => Submodule.subset_span ⟨b,hb,rfl⟩
  obtain ⟨b₀,h₀,e₀⟩ := unit
  have one : (1 : ℝ) ∈ N := e₀ ▸ gen b₀ h₀
  have ta : t ∈ A := Algebra.subset_adjoin (Set.mem_singleton t)
  -- At the least left label all other terms come from earlier right labels.
  have wa : ∀ b ∈ B, w b ∈ A := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro hb
      have m := isolate hl hb (rows l hl (.inl rfl) b hb) A.toSubmodule A.one_mem
        (fun x hx y hy e ne => by
          have lt := low x hx
          exact A.mul_mem (by split; exact ta; exact A.one_mem) (ih y (by omega) hy))
      rw [if_neg li.ne, one_mul] at m
      exact m
  -- At the exceptional label all other terms are unscaled generators.
  have stable : ∀ z ∈ N, t * z ∈ N := by
    intro z hz
    refine Submodule.span_induction (p := fun x _ => t * x ∈ N) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨b,hb,rfl⟩
      have m := isolate hi hb (rows i hi (.inr rfl) b hb) N one
        (fun x _ y hy _ ne => by simpa only [if_neg ne, one_mul] using gen y hy)
      rw [if_pos rfl] at m
      exact m
    · rw [mul_zero]
      exact N.zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact N.add_mem hx hy
    · intro r x _ hx
      rw [mul_smul_comm]
      exact N.smul_mem r hx
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact wa b hb
  · intro x hx
    have preserves : ∀ z ∈ N, x * z ∈ N := by
      refine Algebra.adjoin_induction (p := fun y _ => ∀ z ∈ N, y * z ∈ N)
        ?_ ?_ ?_ ?_ (show x ∈ Algebra.adjoin ℤ ({t} : Set ℝ) from hx)
      · intro y hy
        obtain rfl : y = t := Set.mem_singleton_iff.mp hy
        exact stable
      · intro r z hz
        rw [← Algebra.smul_def]
        exact N.smul_mem r hz
      · intro u v _ _ hu hv z hz
        rw [add_mul]
        exact N.add_mem (hu z hz) (hv z hz)
      · intro u v _ _ hu hv z hz
        rw [mul_assoc]
        exact hu _ (hv z hz)
    simpa only [mul_one] using preserves 1 one

theorem main : H1 → H2 → OMA.R_arxiv_2209_09843_R2_H1_R2.H2 := by
  intro span_rule obstruction L B H i hi sub size unique l u hl hu li iu bounds avoid pack extra
    t pos lt w weights rows
  have nonempty : H.Nonempty := card_pos.mp (by omega)
  have ne : B.Nonempty := nonempty.mono sub
  let b := B.min' ne
  have hb : b ∈ B := min'_mem B ne
  have ordinary : b ∉ H := ((unique l hl b hb).mp (by
    intro x hx y hy eq
    have := (bounds x hx).1
    have : b ≤ y := min'_le B y hy
    omega)).2
  have span_eq := span_rule L B l i hl hi li (fun x hx => (bounds x hx).1) t w
    ⟨b,hb,(weights b hb).2 ordinary⟩ (fun a ha _ => rows a ha)
  have integral : IsIntegral ℤ t := by
    apply IsIntegral.of_mem_of_fg (Algebra.adjoin ℤ {t}) _ t (Algebra.subset_adjoin (Set.mem_singleton t))
    rw [← span_eq]
    exact Submodule.fg_span (B.finite_toSet.image w)
  exact obstruction L B H i hi sub size unique l u hl hu li iu bounds avoid pack extra
    t pos lt w weights integral span_eq rows

end OMA.R_arxiv_2209_09843_R2_H1_R2_H2_R1
