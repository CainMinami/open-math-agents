import OMAReductions.R_oeis_a360931_c2_R2_H2_R1

-- Reduction oeis-a360931-c2.R2.H2.R1.H2.R1 of step oeis-a360931-c2.R2.H2.R1.H2
-- Credit: @al5ar8

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H2_R1


/-!
A signed count of high sums at prime sources in A360931.

Separate the parity bias of the adjacent inputs from the loss due
to history. Use only even sums whose second input is at most D above
the first. If the downward candidate is at least two and has not
appeared, it is legal and the next output is at most D. Injectivity
therefore pays for every such failure with D labels in all.

For any positive cutoff T and any D this gives
    P ≤ G + E + D,     Q ≤ M + E.
The only infinite inputs below concern the two adjacent sums and
an eventual estimate for E. Neither test needs the downward history.

Source: https://oeis.org/A360931. The parent orbit lemmas use work
of @PythonProgrammer77 and @samyycX.
-/
open Finset OMA.S_oeis_a360931_c2
open OMA.R_oeis_a360931_c2_R2_H2_R1 (orbit_facts)

/-- Compare even and odd sums at arbitrarily large cutoffs.
This test uses no prefix membership queries. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ n ≥ b,
    let T := 2*n
    let D := 3*(Nat.log 2 T+1)
    let f := fun i => a (i+1)
    let A := (range (T-2)).filter fun i => (f i).Prime
    let P := A.filter fun i => T < f i + f (i+1) ∧ Even (f i + f (i+1)) ∧
      f (i+1) < 2*f i+2 ∧ f (i+1) ≤ f i+D
    let M := A.filter fun i => T < f i + f (i+1) ∧ Odd (f i + f (i+1))
    (T:ℝ)+20*((M.card:ℝ)+D)*Real.log (T+1:ℕ) ≤
      20*(P.card:ℝ)*Real.log (T+1:ℕ)

/-- Positive candidate already used or very large second input.
No parity filter on the source sum is required. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ T ≥ b,
    let f := fun i => a (i+1)
    let E := (range T).filter fun i => (f i).Prime ∧
      (f i+f (i+1) ∈ (range (i+2)).image f ∨ T+f i < f (i+1))
    40*(E.card:ℝ)*Real.log (T+1:ℕ) ≤ T

theorem small_outputs {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (T D : ℕ) :
    ((range (T-2)).filter fun i => f (i+2) ≤ D).card ≤ D := by
  let g := fun i => f (i+2)
  let L := (range (T-2)).filter fun i => g i ≤ D
  have hi : Function.Injective g := fun i j he => Nat.add_right_cancel (inj he)
  have hs : L.image g ⊆ Icc 1 D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.le_of_succ_le (pos _),(mem_filter.mp hi).2⟩
  have h := card_le_card hs
  rw [card_image_of_injective _ hi,Nat.card_Icc] at h
  change L.card ≤ D
  omega

theorem gap_test {f : ℕ → ℕ}
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {i D : ℕ} (hp : (f i).Prime) (hd : f (i+1) ≤ f i+D)
    (high : ¬ f (i+2) ≤ D) :
    f (i+1)-f i ≤ 1 ∨ f (i+1)-f i ∈ (range (i+2)).image f := by
  by_contra! h
  obtain ⟨hl,hm⟩ := h
  apply high
  apply le_trans (b:=f (i+1)-f i) _ (by omega)
  apply choose i _ (by omega)
  · intro j hj he
    exact hm (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩)
  refine ⟨f i,hp,dvd_refl _,?_⟩
  show f (i+1) % f i = (f (i+1)-f i) % f i
  have hle : f i ≤ f (i+1) := by omega
  have hmod := Nat.add_mod_right (f (i+1)-f i) (f i)
  rwa [Nat.sub_add_cancel hle] at hmod

set_option maxHeartbeats 1400000 in
theorem finite_counts {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (T D : ℕ) :
    let A := (range (T-2)).filter fun i => (f i).Prime
    let seen := fun i => (range (i+2)).image f
    let Q := A.filter fun i => f i + f (i+1) ∈ seen i ∨
      (T < f i + f (i+1) ∧ Odd (f i + f (i+1))) ∨ T + f i < f (i+1)
    let G := A.filter fun i => T < f i + f (i+1) ∧ Even (f i + f (i+1)) ∧
      f i + f (i+1) ∉ seen i ∧ f (i+1) < 2*f i+2 ∧
        (f (i+1)-f i ≤ 1 ∨ f (i+1)-f i ∈ seen i)
    let P := A.filter fun i => T < f i + f (i+1) ∧ Even (f i + f (i+1)) ∧
      f (i+1) < 2*f i+2 ∧ f (i+1) ≤ f i+D
    let M := A.filter fun i => T < f i + f (i+1) ∧ Odd (f i + f (i+1))
    let E := (range T).filter fun i => (f i).Prime ∧
      (f i+f (i+1) ∈ seen i ∨ T+f i < f (i+1))
    P.card ≤ G.card+E.card+D ∧ Q.card ≤ M.card+E.card := by
  intro A seen Q G P M E
  let L := (range (T-2)).filter fun i => f (i+2) ≤ D
  have ht {i : ℕ} (hi : i ∈ A) : i ∈ range T :=
    range_mono (Nat.sub_le T 2) (mem_filter.mp hi).1
  have hs : P ⊆ (G ∪ E) ∪ L := by
    intro i hi
    obtain ⟨ha,hg,he,hu,hd⟩ := mem_filter.mp hi
    obtain ⟨hr,hp⟩ := mem_filter.mp ha
    by_cases hl : f (i+2) ≤ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,hl⟩)
    apply mem_union_left
    by_cases h : f i+f (i+1) ∈ seen i
    · exact mem_union_right _ (mem_filter.mpr ⟨ht ha,hp,Or.inl h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨ha,hg,he,h,hu,gap_test choose hp hd hl⟩)
  have hq : Q ⊆ M ∪ E := by
    intro i hi
    obtain ⟨ha,hh⟩ := mem_filter.mp hi
    have hp := (mem_filter.mp ha).2
    rcases hh with h|h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨ht ha,hp,Or.inl h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht ha,hp,Or.inr h⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hv := card_union_le G E
  have hl : L.card ≤ D := small_outputs inj pos T D
  exact ⟨by omega,(card_le_card hq).trans (card_union_le _ _)⟩

theorem combine {P M Q G D E T : ℕ} (ht : 1 ≤ T)
    (hb : (T:ℝ)+20*((M:ℝ)+D)*Real.log (T+1:ℕ) ≤ 20*(P:ℝ)*Real.log (T+1:ℕ))
    (he : 40*(E:ℝ)*Real.log (T+1:ℕ) ≤ T)
    (hc : P ≤ G+E+D ∧ Q ≤ M+E) : Q ≤ G := by
  have hl : 0 < Real.log (T+1:ℕ) := Real.log_pos (by exact_mod_cast (show 1 < T+1 by omega))
  have h₁ : (P:ℝ) ≤ (G:ℝ)+E+D := by exact_mod_cast hc.1
  have h₂ : (Q:ℝ) ≤ (M:ℝ)+E := by exact_mod_cast hc.2
  have h : (Q:ℝ) ≤ G := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hb,he,mul_le_mul_of_nonneg_right h₁ hl.le,mul_le_mul_of_nonneg_right h₂ hl.le]
  exact_mod_cast h

theorem main : H1 → H2 → OMA.R_oeis_a360931_c2_R2_H2_R1.H2 := by
  rintro h₁ ⟨b₀,h₂⟩ b
  obtain ⟨n,hn,hbias⟩ := h₁ (b+b₀+1)
  refine ⟨n,by omega,?_⟩
  obtain ⟨inj,pos,choose,_⟩ := orbit_facts
  have he := h₂ (2*n) (by omega)
  have hc := finite_counts inj pos choose (2*n) (3*(Nat.log 2 (2*n)+1))
  dsimp only at hbias he hc ⊢
  exact combine (T:=2*n) (by omega) hbias he hc

end OMA.R_oeis_a360931_c2_R2_H2_R1_H2_R1
