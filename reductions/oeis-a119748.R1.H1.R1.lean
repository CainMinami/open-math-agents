import OMAReductions.R_oeis_a119748_R1
import Mathlib

/-!
Use an exact Moebius sum on the prime product for each cutoff.
The square roots of m modulo d supply a periodic count, including
the partial last period. This leaves a comparison of two explicit
signed sums without any unknown auxiliary finite sets.
-/

namespace OMA.R_oeis_a119748_R1_H1_R1

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ m D : ℕ, 2 ≤ m → D ≠ 0 →
    let hits := fun m d B : ℕ => ((range B).filter fun i => (i+1)^2 % d = m % d).card
    let B := Nat.sqrt (m-2)
    let mass := fun D : ℕ => ∑ d ∈ D.divisors, μ d *
      (((B/d)*hits m d d + hits m d (B%d) : ℕ) : ℤ)
    mass D = (((range (Nat.sqrt (m-2))).filter fun i =>
      D.Coprime (m-(i+1)^2)).card : ℤ)

def H2 : Prop :=
  ∀ m k : ℕ, 0 < k →
    let D := ∏ p ∈ (Icc 2 m).filter (fun p => p.Prime ∧ p^k ≤ m), p
    D ≠ 0 ∧
    ∀ v : ℕ, 1 < v → (D.Coprime v ↔ m < v.minFac^k)

def H3 : Prop :=
  ∀ (m : ℕ) (P : ℕ → Prop) [DecidablePred P], 2 ≤ m →
    ((range (Nat.sqrt (m-2))).filter fun i => P (m-(i+1)^2)).card =
    ((Icc 2 m).filter fun v => P v ∧ ∃ b : ℕ, 1 ≤ b ∧ v+b^2=m).card

def H4 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, (¬ ∃ s : ℕ, s*s=m) →
    let hits := fun m d B : ℕ => ((range B).filter fun i => (i+1)^2 % d = m % d).card
    let B := Nat.sqrt (m-2)
    let mass := fun D : ℕ => ∑ d ∈ D.divisors, μ d *
      (((B/d)*hits m d d + hits m d (B%d) : ℕ) : ℤ)
    let cut := fun k : ℕ => ∏ p ∈ (Icc 2 m).filter (fun p => p.Prime ∧ p^k ≤ m), p
    mass (cut 4) < 2*mass (cut 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a119748_R1.H1 := by
  rintro inversion thresh bij ⟨M,bound⟩
  refine ⟨M+2,?_⟩
  intro m hm ns
  have low : 2 ≤ m := by omega
  obtain ⟨d3,e3⟩ := thresh m 3 (by decide)
  obtain ⟨d4,e4⟩ := thresh m 4 (by decide)
  let cut := fun k : ℕ => ∏ p ∈ (Icc 2 m).filter (fun p => p.Prime ∧ p^k ≤ m), p
  let V := fun D : ℕ => (Icc 2 m).filter fun v => D.Coprime v ∧ ∃ b : ℕ, 1 ≤ b ∧ v+b^2=m
  refine ⟨V (cut 4),V (cut 3),?_,?_,?_⟩
  · have est := bound m (by omega) ns
    have i4 := inversion m (cut 4) low d4
    have i3 := inversion m (cut 3) low d3
    dsimp only [cut] at est i4 i3
    rw [i4,i3,
      bij m (cut 4).Coprime low,bij m (cut 3).Coprime low] at est
    unfold V cut
    exact_mod_cast est
  · rintro v hv r ⟨b,hb,eq⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,by omega⟩,(e4 v hv).mpr r,b,hb,eq⟩
  · intro v hv
    obtain ⟨l,c,b⟩ := mem_filter.mp hv
    have vl : 1 < v := (mem_Icc.mp l).1
    exact ⟨vl,(e3 v vl).mp c,b⟩

end OMA.R_oeis_a119748_R1_H1_R1
