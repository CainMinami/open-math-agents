import OMAReductions.R_oeis_a213525_R1_H2_R1_H4_R1
import Mathlib

/-!
# A213525. An obstruction at every one of the first levels

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A213525, statement by Sudharsan Rajendiran.
The level test is from @retiredrats, receipt 175202, following
@pankajarm, receipt 103745.

Use s = u - 7j. Throughout 42j ≤ u the positivity bound holds
automatically. Failure forces the squarefree kernel at every such
level to have a prime divisor congruent to two modulo three.
The finite check isolates a candidate exceptional pair. We handle
that pair here at j = 68, beyond the automatic window.
-/

namespace OMA.R_oeis_a213525_R1_H2_R1_H4_R1_H3_R1

private lemma level (u q j : ℤ) (hu : 1800 ≤ u) (hq : 0 ≤ q)
    (top : q < 7*u+17) (hj : 0 ≤ j) (endj : 42*j ≤ u) :
    ∃ z : ℤ, 0 ≤ z ∧ 2*q+14*u*j-49*j^2-15*j = 2*z ∧ 4*z ≤ (u-7*j)^2 := by
  obtain ⟨z,eq⟩ : ∃ z : ℤ, 2*q+14*u*j-49*j^2-15*j = 2*z := by
    rcases Int.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨q+14*u*k-98*k^2-15*k, by ring⟩
    · exact ⟨q+14*u*k+7*u-98*k^2-113*k-32, by ring⟩
  refine ⟨z,?_,eq,?_⟩
  · have := mul_nonneg hj (show 0 ≤ 14*u-49*j-15 by omega)
    nlinarith
  · have h := mul_nonneg (show 0 ≤ u-42*j by omega) (show 0 ≤ u by omega)
    have h' := mul_nonneg (show 0 ≤ u-1800 by omega) (show 0 ≤ u by omega)
    have square := sq_nonneg (u-42*j)
    have extra := mul_nonneg (show 0 ≤ u-42*j by omega) hj
    nlinarith [sq_nonneg j]

private lemma kernel (z : ℤ) (hz : 0 ≤ z)
    (bad : ¬ ∃ d t : ℕ, 0 < t ∧ z = (d:ℤ)^2*t ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2) :
    ∃ d t p : ℕ, z = (d:ℤ)^2*t ∧ Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2 := by
  obtain ⟨t,d,e,sq⟩ := Nat.sq_mul_squarefree z.toNat
  have eq : z = (d:ℤ)^2*t := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) e
    simpa only [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hz] using h.symm
  by_contra! h
  exact bad ⟨d,t,Nat.pos_of_ne_zero sq.ne_zero,eq,fun p hp ht => h d t p eq sq hp ht⟩

/-- Finite classification of completely obstructed windows. -/
def H1 : Prop :=
  ∀ u q : ℤ, 1800 ≤ u → u ≤ 2600 → 0 ≤ q → q < 7*u+17 →
    6 * 4194304 ≤ 7*u^2+14*q-15*u → 6 ∣ 7*u^2+14*q-15*u →
    (∀ j : ℤ, 0 ≤ j → 42*j ≤ u →
      ∃ d t p : ℕ, 2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧
        Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2) →
    u = 2371 ∧ q = 9550

/-- For larger tops, only obstructed windows need a deeper level. -/
def H2 : Prop :=
  ∀ u q : ℤ, 2600 < u → 0 ≤ q → q < 7*u+17 → 6 ∣ 7*u^2+14*q-15*u →
    (∀ j : ℤ, 0 ≤ j → 42*j ≤ u →
      ∃ d t p : ℕ, 2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧
        Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2) →
    (∃ j : ℤ, ∃ d t : ℕ, u < 42*j ∧ 7*j ≤ u ∧ 0 < t ∧
      (∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2) ∧
      2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧ 4*(d:ℤ)^2*t ≤ (u-7*j)^2) ∨
    (∃ j v w : ℤ, u < 42*j ∧ 7*j ≤ u ∧
      2*q+14*u*j-49*j^2-15*j = 2*(v^2+v*w+w^2) ∧
      3 ∣ u-7*j-v-2*w ∧ 0 ≤ u-7*j+2*v+w ∧ 0 ≤ u-7*j-v+w ∧ 0 ≤ u-7*j-v-2*w ∧
      (u-7*j)^2 < 4*(v^2+v*w+w^2))

theorem main : H1 → H2 → OMA.R_oeis_a213525_R1_H2_R1_H4_R1.H3 := by
  intro small large n hn u q hu hq eq last no
  have lower : (4194304:ℤ) ≤ n := by exact_mod_cast hn
  have top : q < 7*u+17 := by nlinarith
  have bound : 1800 ≤ u := by
    by_contra! low
    nlinarith [mul_nonneg hu (show 0 ≤ 1800-u by omega)]
  have div : 6 ∣ 7*u^2+14*q-15*u := ⟨n, by linarith⟩
  by_contra fail
  have cover : ∀ j : ℤ, 0 ≤ j → 42*j ≤ u →
      ∃ d t p : ℕ, 2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧
        Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2 := by
    intro j hj lim
    obtain ⟨z,hz,e,b⟩ := level u q j bound hq top hj lim
    have bad : ¬ ∃ d t : ℕ, 0 < t ∧ z = (d:ℤ)^2*t ∧
        ∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2 := by
      rintro ⟨d,t,ht,h,hp⟩
      by_cases zero : j = 0
      · subst j
        have hq' : q = (d:ℤ)^2*t := by nlinarith
        apply no
        refine ⟨d,t,ht,?_,hp⟩
        have cast : (q.toNat : ℤ) = ((d^2*t:ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hq, Nat.cast_mul, Nat.cast_pow, hq']
        exact_mod_cast cast
      · apply fail
        left
        refine ⟨u-7*j,d,t,by omega,by omega,ht,hp,?_,?_⟩
        · nlinarith
        · nlinarith
    obtain ⟨d,t,p,h,rest⟩ := kernel z hz bad
    exact ⟨d,t,p,by rw [e,h]; ring,rest⟩
  rcases le_or_gt u 2600 with le | gt
  · obtain ⟨rfl,rfl⟩ := small u q bound le hq top (by linarith) div cover
    apply fail
    right
    refine ⟨1895,292,-1126,by decide,by decide,?_,by decide,by decide,by decide,by decide,by decide⟩
    linarith
  · apply fail
    rcases large u q gt hq top div cover with
      ⟨j,d,t,hj,he,ht,hp,h,b⟩ | ⟨j,v,w,hj,he,h,rest⟩
    · exact Or.inl ⟨u-7*j,d,t,by omega,by omega,ht,hp,by nlinarith,b⟩
    · exact Or.inr ⟨u-7*j,v,w,by omega,by omega,by nlinarith,rest⟩

end OMA.R_oeis_a213525_R1_H2_R1_H4_R1_H3_R1
