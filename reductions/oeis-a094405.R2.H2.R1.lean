import OMAReductions.R_oeis_a094405_R2
import Mathlib

open OMA.S_oeis_a094405

namespace OMA.R_oeis_a094405_R2_H2_R1

/-- The two possible doubled remainders of a predecessor. -/
def H1 : Prop :=
  let pre := fun i y : ℕ =>
    (({y%i, y%i+i} : Finset ℕ).filter (fun r => r%2 = 0 ∧ r ≤ y)).image (fun r => y - r/2)
  ∀ i y x : ℕ, 2 ≤ i → (x ∈ pre i y ↔ y = x + x%i)

/-- At odd indices only even sums can occur. Discarding other sums at
each stage of the reverse search preserves every trajectory. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, (∀ i ≥ 2, s (i+1) = s i + s i % i) →
    ∀ pre : ℕ → ℕ → Finset ℕ, (∀ i y x : ℕ, 2 ≤ i → (x ∈ pre i y ↔ y = x + x%i)) →
    ∀ (n : ℕ) (T : Finset ℕ), s 3 ∈
      (List.range' 3 n).foldr (fun i (A : Finset ℕ) =>
        (A.biUnion (pre i)).filter (fun x => i%2 = 0 ∨ x%2 = 0)) T ↔
      s (3+n) ∈ T

/-- Terminal states on the lines s = c + ic are trapped. -/
def H3 : Prop :=
  ∀ s : ℕ → ℕ, (∀ i ≥ 2, s (i+1) = s i + s i % i) →
    ∀ N c : ℕ, 2 ≤ N → c < N → s N = c + N*c → ∀ i ≥ N, s i / i = c

/-- Finite covering problem. From all terminal states at a single level,
recover an arbitrarily long initial interval of even numbers at level 3. -/
def H4 : Prop :=
  let pre := fun i y : ℕ =>
    (({y%i, y%i+i} : Finset ℕ).filter (fun r => r%2 = 0 ∧ r ≤ y)).image (fun r => y - r/2)
  ∀ B : ℕ, ∃ n : ℕ,
    let T := (Finset.range (3+n)).image (fun c => c + (3+n)*c)
    (Finset.Icc 1 B).image (fun x => 2*x) ⊆
      (List.range' 3 n).foldr (fun i (A : Finset ℕ) =>
        (A.biUnion (pre i)).filter (fun x => i%2 = 0 ∨ x%2 = 0)) T

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a094405_R2.H2 := by
  intro inverse trace lock cover m hm
  let s (n : ℕ) := (step m (n-1)).2
  let pre := fun i y : ℕ =>
    (({y%i, y%i+i} : Finset ℕ).filter (fun r => r%2 = 0 ∧ r ≤ y)).image (fun r => y - r/2)
  have h (i : ℕ) (hi : 2 ≤ i) : s (i+1) = s i + s i % i := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    rfl
  obtain ⟨n,hn⟩ := cover m
  let T := (Finset.range (3+n)).image (fun c => c + (3+n)*c)
  have h3 : s 3 ∈ (Finset.Icc 1 m).image (fun x => 2*x) := by
    change m + m%2 ∈ _
    exact Finset.mem_image.mpr ⟨(m+m%2)/2, Finset.mem_Icc.mpr (by omega), by omega⟩
  have ht := (trace s h pre inverse n T).mp (hn h3)
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp ht
  have eq := lock s h (3+n) c (by omega) (Finset.mem_range.mp hc) he.symm
  refine ⟨3+n,1,by omega,by decide,?_⟩
  let funs := fun i : ℕ => fun j : Fin 1 =>
    decide (s (3+n+i+j.val+1)/(3+n+i+j.val+1) < s (3+n+i+j.val)/(3+n+i+j.val))
  have heq : funs = fun _ _ => false := by
    funext i j
    unfold funs
    rw [eq _ (by omega),eq _ (by omega)]
    simp
  change (Set.range funs).ncard ≤ 1
  simp [heq]

end OMA.R_oeis_a094405_R2_H2_R1

