import OMAReductions.R_oeis_a088503_R1
import Mathlib

/-!
For squarefree moduli the local count factors over primes. Its prime
values come from nontrivial cube roots of unity, except at three where
the quadratic has a double root. Nonsquarefree terms vanish identically.
-/
namespace OMA.R_oeis_a088503_R1_H1_R1
open Finset ArithmeticFunction

lemma root_card (d : ℕ) [NeZero d] :
    (∑ r ∈ range d, if d ∣ r^2+r+1 then 1 else 0 : ℕ) =
      (univ.filter (fun z : ZMod d => z^2+z+1=0)).card := by
  have ht (r : ℕ) : d ∣ r^2+r+1 ↔ (r : ZMod d)^2+r+1=0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  rw [sum_boole, Nat.cast_id]
  apply card_bij' (fun (r : ℕ) _ => (r : ZMod d)) (fun z _ => z.val)
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _, (ht r).mp (mem_filter.mp hr).2⟩
  · intro z hz
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z), (ht _).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact (mem_filter.mp hz).2
  · intro r hr
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hr).1)
  · intro z _
    exact ZMod.natCast_zmod_val z

/-- Multiplicativity of the local counts. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∑ r ∈ range (a*b), if a*b ∣ r^2+r+1 then 1 else 0 : ℕ) =
      (∑ r ∈ range a, if a ∣ r^2+r+1 then 1 else 0 : ℕ) *
      (∑ r ∈ range b, if b ∣ r^2+r+1 then 1 else 0 : ℕ)

/-- The prime local factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    (∑ r ∈ range p, if p ∣ r^2+r+1 then 1 else 0 : ℕ) =
      if p = 3 then 1 else if p%3 = 1 then 2 else 0

/-- Analytic estimate for the explicitly weighted Möbius sum. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ D ≥ K,
    (∑ d ∈ Icc 1 D, ((moebius d : ℝ) * Real.log d) *
      (((∏ p ∈ d.primeFactors, if p = 3 then 1 else if p%3 = 1 then 2 else 0 : ℕ) : ℝ) / d)) < -1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088503_R1.H1 := by
  intro h1 h2 h3
  have hf (d : ℕ) (hs : Squarefree d) :
      (∑ r ∈ range d, if d ∣ r^2+r+1 then 1 else 0 : ℕ) =
        ∏ p ∈ d.primeFactors, if p = 3 then 1 else if p%3 = 1 then 2 else 0 := by
    induction d using Nat.recOnPrimePow with
    | zero => exact (hs.ne_zero rfl).elim
    | one => simp
    | prime_pow_mul a p n hp hnd hn ih =>
      have hen : n = 1 := by
        by_contra h
        have hd : p*p ∣ p^n*a := by
          rw [← sq]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) a
        exact hp.ne_one (Nat.isUnit_iff.mp (hs p hd))
      subst n
      rw [pow_one] at hs ⊢
      have hc := hp.coprime_iff_not_dvd.mpr hnd
      have ha := ((Nat.squarefree_mul hc).mp hs).2
      have hmem : p ∉ a.primeFactors := fun h => hnd (Nat.dvd_of_mem_primeFactors h)
      rw [h1 p a hp.pos (Nat.pos_of_ne_zero ha.ne_zero) hc, h2 p hp, ih ha,
        Nat.primeFactors_mul hp.ne_zero ha.ne_zero, hp.primeFactors,
        singleton_union, prod_insert hmem]
  obtain ⟨K,hK⟩ := h3
  refine ⟨K,fun D hD => ?_⟩
  refine lt_of_eq_of_lt ?_ (hK D hD)
  refine sum_congr rfl fun d _ => ?_
  by_cases hs : Squarefree d
  · rw [hf d hs]
  · simp [moebius_eq_zero_of_not_squarefree hs]

end OMA.R_oeis_a088503_R1_H1_R1
