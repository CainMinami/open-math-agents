import OMAReductions.R_oeis_a000928_R2
import Mathlib

/-!
Truncated inclusion-exclusion for the exact number of hits. Weight
the r-th frequency by r! so the adjacent-bin comparison is independent
of the bin. Falling factorial moments then suffice: their fixed order
limits cancel in pairs and their geometric decay controls the error.
-/

namespace OMA.R_oeis_a000928_R2_H1_R1

open Filter Topology Finset

def H1 : Prop :=
  ∀ n r t : ℕ,
    |(if n = r then (r.factorial:ℝ) else 0) -
      ∑ i ∈ range (t+1), ((-1:ℝ)^i / i.factorial) * n.descFactorial (r+i)| ≤
    n.descFactorial (r+t)

def H2 : Prop :=
  ∀ (P : Finset ℕ) (h : ℕ → ℕ) (r t d : ℕ),
    (∀ n : ℕ, |(if n = r then (r.factorial:ℝ) else 0) -
      ∑ i ∈ range (t+1), ((-1:ℝ)^i / i.factorial) * n.descFactorial (r+i)| ≤
    n.descFactorial (r+t)) →
    |(r.factorial:ℝ) * (((P.filter fun p => h p = r).card:ℝ)/d) -
      ∑ i ∈ range (t+1), ((-1:ℝ)^i / i.factorial) *
        ((∑ p ∈ P, ((h p).descFactorial (r+i):ℝ))/d)| ≤
      (∑ p ∈ P, ((h p).descFactorial (r+t):ℝ))/d

def H3 : Prop :=
  ∀ (F M : ℕ → ℕ → ℝ) (c : ℕ → ℝ),
    (∀ r t x : ℕ, |F x r - ∑ i ∈ range (t+1), c i * M x (r+i)| ≤ M x (r+t)) →
    (∀ k : ℕ, Tendsto (fun x => M x k) atTop (𝓝 ((1/2:ℝ)^k))) →
    ∀ r : ℕ, Tendsto (fun x => 2*F x (r+1) - F x r) atTop (𝓝 0)

def H4 : Prop :=
  let hits := fun p : ℕ => ((Icc 2 (p-3)).filter fun k =>
    Even k ∧ p^2 ∣ ∑ a ∈ range p, a^k).card
  let P := fun x : ℕ => (range (x+1)).filter Nat.Prime
  ∀ k : ℕ, Tendsto (fun x =>
    (∑ p ∈ P x, ((hits p).descFactorial k:ℝ)) / Nat.primeCounting x)
    atTop (𝓝 ((1/2:ℝ)^k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000928_R2.H1 := by
  intro point avg compare moments
  let hits := fun p : ℕ => ((Icc 2 (p-3)).filter fun k =>
    Even k ∧ p^2 ∣ ∑ a ∈ range p, a^k).card
  let P := fun x : ℕ => (range (x+1)).filter Nat.Prime
  let freq := fun x r : ℕ =>
    (((P x).filter fun p => hits p = r).card:ℝ) / Nat.primeCounting x
  let F := fun x r => (Nat.factorial r:ℝ) * freq x r
  let M := fun x k => (∑ p ∈ P x, ((hits p).descFactorial k:ℝ)) / Nat.primeCounting x
  let c := fun i : ℕ => (-1:ℝ)^i / i.factorial
  have h := compare F M c (fun r t x =>
    avg (P x) hits r t (Nat.primeCounting x) (fun n => point n r t)) moments
  change ∀ r : ℕ, Tendsto (fun x => 2*((r:ℝ)+1)*freq x (r+1)-freq x r) atTop (𝓝 0)
  intro r
  have he : (fun x => 2*((r:ℝ)+1)*freq x (r+1)-freq x r) =
      fun x => (2*F x (r+1)-F x r) / r.factorial := by
    funext x
    have hpos : (r.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
    unfold F
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [he]
  simpa only [zero_div] using (h r).div_const (r.factorial:ℝ)

end OMA.R_oeis_a000928_R2_H1_R1
