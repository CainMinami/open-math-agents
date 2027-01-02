import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A small proportional subsequence forced by a reset

Write m = N+x+2 and s = (d x).val. Starting at a flat residue class,
the deficit sm - T a is bounded above by 6T. At a reset the deficit
is zero. Working backwards by i steps on which every term divides
makes the deficit exactly -is. An addition within the first 24
backwards steps would require R ≤ 6 + 24·6.

Thus the reset slope is at most 6T/2²⁴. Taking each prime distance
p ≤ 24 from the reset and using the determinant support lemma shows
that all those primes divide T. H2 only asks that a single arithmetic
progression cannot stay on such a ray. It has no hypotheses about
the behavior of the other residue classes.
-/

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u T N : ℕ, 150 < R → 0 < u → 0 < T → ∀ (d : ℕ → Fin (6*T+1)),
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    ∀ x₀ x : ℕ, (d x₀).val = 0 → 0 < (d x).val → (d (x+1)).val = 0 →
    T * sequence R u (N+x) = (d x).val * (N+x+2) →
    (∀ p : ℕ, p.Prime → p ≤ 24 → p ∣ T) ∧
      ∃ z b : ℕ, 0 < b ∧ 2^24*b ≤ 6*T ∧
        ∀ k : ℕ, T * sequence R u (z+k*T) = b * (z+k*T+2)

def H2 : Prop :=
  ∀ R u T : ℕ, 150 < R → R ≤ 300 → 0 < u → 0 < T →
    (∀ p : ℕ, p.Prime → p ≤ 24 → p ∣ T) →
    ∀ z b : ℕ, 0 < b → 2^24*b ≤ 6*T →
    ∃ k : ℕ, T * sequence R u (z+k*T) ≠ b * (z+k*T+2)

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro restrict escape R u T N hr hs _ d _ hu hT hper haff _ hreset hflat _
  obtain ⟨x₀,hz,_⟩ := hflat
  obtain ⟨x,hp,hn,he,_⟩ := hreset.2
  obtain ⟨hpr,z,b,hb,hsmall,hline⟩ := restrict R u T N hr hu hT d hper haff x₀ x hz hp hn he
  obtain ⟨k,hk⟩ := escape R u T hr hs hu hT hpr z b hb hsmall
  exact hk (hline k)

end OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

