import OMAReductions.R_oeis_a307087_R1_H2_R1

/-!
# An estimate using the first and second moments of the remainder

The positive weight b+2a+1 has increment 2r-b-a when the remainder
is r. Its relative increment d lies in (-1,1]. A logarithmic bound
charges at least d²/6 against the first moment. Repetitions give
bounded returns outright, so the moment estimate is needed only for
trajectories which never repeat.
-/
namespace OMA.R_oeis_a307087_R1_H2_R1_H1_R1
open OMA.S_oeis_a307087 Filter Finset

def H1 : Prop := ∀ d : ℝ, -1 < d → d ≤ 1 → Real.log (1+d) ≤ d - d^2/6

def H2 : Prop := ∀ v : ℕ → ℝ, ∀ d : ℕ → ℝ, (∀ i, 0 < v i) →
  (∀ i, v (i+1) = v i * (1+d i)) → ∀ m : ℕ,
  Real.log (v m) = Real.log (v 0) + ∑ i ∈ range m, Real.log (1+d i)

def H3 : Prop := ∀ k : ℕ, k % 2 = 0 →
  k % 4563 ≠ 1306 → k % 3978 ≠ 1672 → k % 59163 ≠ 7141 →
  k % 21450 ≠ 17152 → k % 59163 ≠ 27343 →
  let u := fun i : ℕ => step^[i] (3*k+3,6*k+6)
  let d := fun i : ℕ =>
    (2*((u (i+1)).2:ℝ) - (u i).1 - (u i).2) /
      (((u i).1:ℝ)+2*(u i).2+1)
  Function.Injective u →
  ∃ ε : ℝ, 0 < ε ∧ (∀ᶠ m : ℕ in atTop, 6*ε*m ≤ ∑ i ∈ range m, d i ^ 2) ∧
    (∃ᶠ m : ℕ in atTop, (∑ i ∈ range m, d i) ≤ ε*m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307087_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ k hk c1 c2 c3 c4 c5
  let u := fun i : ℕ => step^[i] (3*k+3,6*k+6)
  let d := fun i : ℕ =>
    (2*((u (i+1)).2:ℝ) - (u i).1 - (u i).2) /
      (((u i).1:ℝ)+2*(u i).2+1)
  let v := fun i : ℕ => ((u i).1:ℝ)+2*(u i).2+1
  have hv (i : ℕ) : 0 < v i := by unfold v; positivity
  have hu (i : ℕ) : u (i+1) = step (u i) := Function.iterate_succ_apply' _ _ _
  have he (i : ℕ) : v (i+1) = v i * (1+d i) := by
    have hf : (u (i+1)).1 = (u i).2 := by rw [hu]; rfl
    have hp := hv i
    unfold d v at *
    rw [hf]
    field_simp
    ring
  have hb (i : ℕ) : -1 < d i ∧ d i ≤ 1 := by
    have hr : (u (i+1)).2 ≤ (u i).2+(u i).1 := by
      rw [hu]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hrr : ((u (i+1)).2:ℝ) ≤ (u i).2 + ((u i).1:ℝ) := by exact_mod_cast hr
    have hp := hv i
    constructor
    · apply (lt_div_iff₀ hp).mpr
      unfold v
      linarith [show (0:ℝ) ≤ (u i).2 by positivity,show (0:ℝ) ≤ (u (i+1)).2 by positivity]
    · apply (div_le_iff₀ hp).mpr
      unfold v
      linarith [show (0:ℝ) ≤ (u i).2 by positivity]
  by_cases hinj : Function.Injective u
  · obtain ⟨ε,_,hlo,hhi⟩ := h₃ k hk c1 c2 c3 c4 c5 hinj
    refine ⟨(u 0).1+2*(u 0).2,?_⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 hlo
    obtain ⟨m,hm,h1⟩ := Filter.frequently_atTop.1 hhi (max M N)
    have h2 := hM m (by omega)
    have hl : Real.log (v m) ≤ Real.log (v 0) := by
      rw [h₂ v d hv he m]
      have hs : (∑ i ∈ range m, Real.log (1+d i)) ≤
          ∑ i ∈ range m, (d i - d i^2/6) :=
        sum_le_sum fun i _ => h₁ _ (hb i).1 (hb i).2
      rw [sum_sub_distrib,← Finset.sum_div] at hs
      change (∑ i ∈ range m, d i) ≤ ε*m at h1
      change 6*ε*m ≤ ∑ i ∈ range m, d i ^ 2 at h2
      linarith
    have hvm := (Real.log_le_log_iff (hv m) (hv 0)).mp hl
    have hn : (u m).1 + 2*(u m).2 + 1 ≤ (u 0).1 + 2*(u 0).2 + 1 := by
      unfold v at hvm
      exact_mod_cast hvm
    refine ⟨m,by omega,?_⟩
    change (u m).1 + (u m).2 ≤ _
    omega
  · have rep : ∃ i j : ℕ, i < j ∧ u i = u j := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i,j,heq,hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i,j,h,heq⟩
      · exact ⟨j,i,h,heq.symm⟩
    obtain ⟨i,j,hij,heq⟩ := rep
    have ht : step^[j-i] (u i) = u i := by
      unfold u at *
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
      exact heq.symm
    have hp : Function.IsPeriodicPt step (j-i) (u i) := ht
    refine ⟨(u i).1+(u i).2,?_⟩
    rw [Filter.frequently_atTop]
    intro N
    have hN := Nat.mul_le_mul_right N (show 1 ≤ j-i by omega)
    rw [one_mul] at hN
    refine ⟨(j-i)*N+i,by omega,?_⟩
    rw [Function.iterate_add_apply]
    have hf : step^[(j-i)*N] (u i) = u i := hp.mul_const N
    change (step^[(j-i)*N] (u i)).1 + (step^[(j-i)*N] (u i)).2 ≤ _
    rw [hf]

end OMA.R_oeis_a307087_R1_H2_R1_H1_R1
