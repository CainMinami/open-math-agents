import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
# Constraints on a collision of prime-power products

Discard all unchanged factors and orient by the least prime power.
The reciprocal tail bound puts the two minima in a short interval.
Divide the two numerators at each prime by their gcd and cancel the
unchanged part of the denominators. The resulting denominators have
disjoint prime supports and the reduced products must share a cofactor.
-/

namespace OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1
open Finset

/-- An integer equation on the changed primes with a gap restriction. -/
def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r.Prime → r ≠ 2 → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
    ∀ u v : ℕ → ℕ, (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∀ p ∈ s, u p ≠ v p) → ∀ p ∈ s, ∀ q ∈ s,
    (∀ i ∈ s, p^(u p) ≤ i^(u i)) → (∀ i ∈ s, q^(v q) ≤ i^(v i)) →
    r ≤ p^(u p) → p^(u p) < q^(v q) → (r-1)*(q^(v q)-1)^(r-1) < (p^(u p))^r →
    let D := fun p : ℕ => Nat.gcd ((p^r)^(u p)-1) ((p^r)^(v p)-1)
    let P := fun w : ℕ → ℕ => ∏ p ∈ s, (((p^r)^(w p)-1) / D p)
    let A := fun w z : ℕ → ℕ => ∏ p ∈ s, (p^r)^(w p-z p)
    ¬ ∃ c : ℕ, P u = A u v * c ∧ P v = A v u * c

/-- The missing mass at one prime is bounded by a reciprocal power tail. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * v p))) →
    ∀ p ∈ s, ∀ y : ℕ, 0 < y → (∀ q ∈ s, y < q^(v q)) →
      (r-1)*y^(r-1) < (p^(u p))^r

/-- The normalized numerators must have a common integer cofactor. -/
def H3 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * v p))) →
    let D := fun p : ℕ => Nat.gcd ((p^r)^(u p)-1) ((p^r)^(v p)-1)
    let P := fun w : ℕ → ℕ => ∏ p ∈ s, (((p^r)^(w p)-1) / D p)
    let A := fun w z : ℕ → ℕ => ∏ p ∈ s, (p^r)^(w p-z p)
    ∃ c : ℕ, P u = A u v * c ∧ P v = A v u * c

section

private theorem bound {r x y : ℕ} (hr : 3 ≤ r) (lt : x < y)
    (g : (r-1)*(y-1)^(r-1) < x^r) : r ≤ x := by
  have h : (r-1)*x^(r-1) < x*x^(r-1) := by
    have le := Nat.pow_le_pow_left (by omega : x ≤ y-1) (r-1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) g
  have := lt_of_mul_lt_mul_right h (Nat.zero_le _)
  omega

private theorem oriented (h1 : H1) (h2 : H2) (h3 : H3)
    (r : ℕ) (br : r ≤ 300) (pr : r.Prime) (ne : r ≠ 2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (u v : ℕ → ℕ)
    (hu : ∀ p ∈ s, 2 ≤ u p) (hv : ∀ p ∈ s, 2 ≤ v p)
    (diff : ∀ p ∈ s, u p ≠ v p)
    (p : ℕ) (mp : p ∈ s) (q : ℕ) (mq : q ∈ s)
    (lo : ∀ i ∈ s, p^(u p) ≤ i^(u i)) (lo' : ∀ i ∈ s, q^(v q) ≤ i^(v i))
    (lt : p^(u p) ≤ q^(v q))
    (e : (∏ i ∈ s, (1 - 1 / (i : ℚ) ^ (r * u i))) =
      ∏ i ∈ s, (1 - 1 / (i : ℚ) ^ (r * v i))) : False := by
  have hr : 3 ≤ r := by have := pr.two_le; omega
  have strict : p^(u p) < q^(v q) := by
    refine lt_of_le_of_ne lt ?_
    intro he
    have h : p^(u p-1+1) = q^(v q-1+1) := by
      rw [Nat.sub_add_cancel (by have := hu p mp; omega : 1 ≤ u p),
          Nat.sub_add_cancel (by have := hv q mq; omega : 1 ≤ v q),he]
    obtain ⟨rfl,h'⟩ := (hs p mp).pow_inj (hs q mq) h
    exact diff p mp (by have := hu p mp; have := hv p mq; omega)
  have hp := pow_pos (hs p mp).pos (u p)
  have gap := h2 r hr s hs u v hu hv e p mp (q^(v q)-1) (by omega)
    (fun i m => by have := lo' i m; omega)
  exact h1 r br pr ne s hs u v hu hv diff p mp q mq lo lo' (bound hr strict gap)
    strict gap (h3 r hr s hs u v hu hv e)

theorem main : H1 → H2 → H3 → OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 r br pr ne s hs u v hu hv diff e
  let t := s.filter fun i => u i ≠ v i
  let f := fun (w : ℕ → ℕ) (q : ℕ) => 1 - 1 / (q:ℚ)^(r*w q)
  have sub : t ⊆ s := filter_subset _ _
  have nt : t.Nonempty := by
    obtain ⟨p,m,d⟩ := diff
    exact ⟨p,mem_filter.mpr ⟨m,d⟩⟩
  have d (q) (m : q ∈ t) : u q ≠ v q := (mem_filter.mp m).2
  have same : (∏ q ∈ s \ t, f v q) = ∏ q ∈ s \ t, f u q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨m,n⟩ := mem_sdiff.mp hq
    have eq : u q = v q := Classical.byContradiction fun a => n (mem_filter.mpr ⟨m,a⟩)
    simp [f,eq]
  have nz : 0 < ∏ q ∈ s \ t, f u q := by
    apply prod_pos
    intro q hq
    have m := (mem_sdiff.mp hq).1
    have hg : (1:ℚ) < q := by exact_mod_cast (hs q m).one_lt
    have h := hu q m
    have hp := one_lt_pow₀ hg (mul_ne_zero pr.ne_zero (by omega : u q ≠ 0))
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (q:ℚ)^(r*u q))).mpr (by simpa using hp))
  change (∏ q ∈ s, f u q) = ∏ q ∈ s, f v q at e
  rw [← prod_sdiff sub,← prod_sdiff sub,same] at e
  have et := mul_left_cancel₀ nz.ne' e
  have ht (q) (hq : q ∈ t) := hs q (sub hq)
  have ut (q) (hq : q ∈ t) := hu q (sub hq)
  have vt (q) (hq : q ∈ t) := hv q (sub hq)
  obtain ⟨p,mp,hp⟩ := t.exists_min_image (fun i => i^u i) nt
  obtain ⟨q,mq,hq⟩ := t.exists_min_image (fun i => i^v i) nt
  rcases le_total (p^u p) (q^v q) with lt|lt
  · exact oriented h1 h2 h3 r br pr ne t ht u v ut vt d p mp q mq hp hq lt et
  · exact oriented h1 h2 h3 r br pr ne t ht v u vt ut (fun i m => (d i m).symm)
      q mq p mp hq hp lt et.symm

end
end OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1