import OMAStatements.S_oeis_a097590
import Mathlib
open OMA.S_oeis_a097590 Finset Filter Topology
open scoped Classical
namespace OMA.R_oeis_a097590_R1

def H1 : Prop :=
  ∀ i : ℕ, 2 ≤ i →
    let P := Nat.nth Nat.Prime i
    let B := P + primeSum (i+1)
    min (fortunate (i+1)) B = P +
      ((Ico P B).filter fun m =>
        ∀ t ∈ Ioc P m, t.Prime → ¬ (primorialN (i+1)-t).Prime).card

def H2 : Prop :=
  ∀ (A F G : ℕ → ℕ) (L : ℝ), L < 1 →
    (∀ᶠ i : ℕ in atTop, A (i+1) = A i + F i ∧
      min (F i) (Nat.nth Nat.Prime i + primeSum (i+1)) = Nat.nth Nat.Prime i + G i) →
    Tendsto (fun n => ((∑ i ∈ range n, G i : ℕ):ℝ) / primeSum n) atTop (𝓝 L) →
    Tendsto (fun n => (A n:ℝ) / primeSum n) atTop (𝓝 (1+L))

def H3 : Prop :=
  let G := fun i : ℕ =>
    let P := Nat.nth Nat.Prime i
    let B := P + primeSum (i+1)
    ((Ico P B).filter fun m =>
      ∀ t ∈ Ioc P m, t.Prime → ¬ (primorialN (i+1)-t).Prime).card
  Tendsto (fun n => ((∑ i ∈ range n, G i : ℕ):ℝ) / primeSum n)
    atTop (𝓝 (Real.pi/2-1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a097590.main := by
  intro hf ht hg
  let G := fun i : ℕ =>
    let P := Nat.nth Nat.Prime i
    let B := P + primeSum (i+1)
    ((Ico P B).filter fun m =>
      ∀ t ∈ Ioc P m, t.Prime → ¬ (primorialN (i+1)-t).Prime).card
  have hh := ht a (fun i => fortunate (i+1)) G (Real.pi/2-1)
    (by linarith [Real.pi_lt_four])
  have he : Real.pi/2 = 1+(Real.pi/2-1) := by ring
  rw [he]
  refine hh ?_ hg
  filter_upwards [eventually_ge_atTop 2] with i hi
  refine ⟨?_,hf i hi⟩
  unfold a
  have h : Icc 2 (i+1) = insert (i+1) (Icc 2 i) := by
    ext k
    simp only [mem_insert,mem_Icc]
    omega
  rw [h,sum_insert (by simp),add_comm]

end OMA.R_oeis_a097590_R1
