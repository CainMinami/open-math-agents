import OMAReductions.R_oeis_a269513_R1_H2_R1_H2_R1

/-!
For a finite list of records it suffices to use the zero function.
Otherwise work with finite systems of linear inequalities on nonnegative
errors. Compactness retains all prefix bounds, and an infimum of cones
interpolates the resulting error intervals with the required slope.
-/

namespace OMA.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1

open Filter Finset OMA.S_oeis_a269513
open scoped Topology

def H1 : Prop :=
  ∀ (D T E : ℕ → ℝ) (L : ℝ), 0 ≤ L →
    (∀ i j, |D i - D j| ≤ E i + E j + L * |T i - T j|) →
    ∃ f : ℝ → ℝ, (∀ x y, |f x - f y| ≤ L * |x - y|) ∧
      ∀ i, |D i - f (T i)| ≤ E i

def H2 : Prop :=
  ∀ (D T : ℕ → ℝ) (L A : ℝ), 0 ≤ A →
    (∀ n : ℕ, ∃ e : ℕ → ℝ,
      (∀ i < n, 0 ≤ e i) ∧
      (∀ m ≤ n, ∑ i ∈ range m, e i ≤ A * m) ∧
      ∀ i < n, ∀ j < n, |D i - D j| ≤ e i + e j + L * |T i - T j|) →
    ∃ E : ℕ → ℝ, (∀ m : ℕ, ∑ i ∈ range m, E i ≤ A * m) ∧
      ∀ i j, |D i - D j| ≤ E i + E j + L * |T i - T j|

def H3 : Prop :=
  (Set.ofPred RecordEnding).Finite →
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  ∃ A : ℝ, ∀ n : ℕ, ∑ i ∈ range n, |D i| ≤ A * n

def H4 : Prop :=
  (Set.ofPred RecordEnding).Infinite →
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  let T := fun i : ℕ => Real.log (Real.log (endpoint i))
  ∃ L A : ℝ, 0 ≤ L ∧ 0 ≤ A ∧
    ∀ n : ℕ, ∃ e : ℕ → ℝ,
      (∀ i < n, 0 ≤ e i) ∧
      (∀ m ≤ n, ∑ i ∈ range m, e i ≤ A * m) ∧
      ∀ i < n, ∀ j < n, |D i - D j| ≤ e i + e j + L * |T i - T j|

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a269513_R1_H2_R1_H2_R1.H1 := by
  classical
  intro extend compact finiteCase linear
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  let T := fun i : ℕ => Real.log (Real.log (endpoint i))
  by_cases hf : (Set.ofPred RecordEnding).Finite
  · obtain ⟨A,hA⟩ := finiteCase hf
    refine ⟨fun _ => 0, 0, A, le_rfl, fun _ _ => by simp, ?_⟩
    exact Eventually.of_forall fun n => by simpa only [sub_zero] using hA n
  obtain ⟨L,A,hL,hA,h⟩ := linear hf
  obtain ⟨E,hs,he⟩ := compact D T L A hA h
  obtain ⟨f,hlip,hr⟩ := extend D T E L hL he
  exact ⟨f,L,A,hL,hlip,Eventually.of_forall fun n =>
    (sum_le_sum fun i _ => hr i).trans (hs n)⟩

end OMA.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1
