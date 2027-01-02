import OMAReductions.R_oeis_a054906_R1
import Mathlib
open OMA.S_oeis_a054906 Finset ArithmeticFunction

namespace OMA.R_oeis_a054906_R1_H2_R2

/-- Each cofactor is bounded by the aliquot sum of the larger endpoint. -/
def H1 : Prop :=
  ∀ y : ℕ, 1 < y → ¬ y.Prime →
    ∃ q r : ℕ, q.Prime ∧ 1 < r ∧ q ≤ r.minFac ∧ y = q*r ∧
      sigma 1 r ≤ ∑ d ∈ y.properDivisors, d

/-- With the cofactor fixed, the least prime is one of two explicit values. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → 1 < r → q ≤ r.minFac →
    q = r.minFac ∨ q = ((∑ d ∈ (q*r).properDivisors, d) - sigma 1 r) / (sigma 1 r-r)

/-- A small prime pair for the candidate even gaps reconstructed from x and r. -/
def H3 : Prop :=
  ∀ x r : ℕ, 1 < x → ¬ x.Prime → 1 < r →
    let D := ∑ d ∈ x.properDivisors, d
    sigma 1 r ≤ D →
    ∀ q ∈ ({r.minFac, (D - sigma 1 r) / (sigma 1 r-r)} : Finset ℕ),
      q.Prime → q ≤ r.minFac → x < q*r → Even (q*r-x) →
      ∃ p ≤ x, p.Prime ∧ (p + (q*r-x)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a054906_R1.H2 := by
  intro hfac hrec hpairs n hn
  let A := {x : ℕ | 0 < x ∧ sigma 1 (x+2*n) = sigma 1 x + 2*n}
  let B := {p : ℕ | p.Prime ∧ (p+2*n).Prime}
  have val (x : ℕ) : sigma 1 x = (∑ d ∈ x.properDivisors, d) + x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have sub : B ⊆ A := by
    rintro p ⟨hp,hq⟩
    refine ⟨hp.pos,?_⟩
    rw [val,val,Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hq]
    omega
  have below (x : ℕ) (hx : x ∈ A) : ∃ p ∈ B, p ≤ x := by
    obtain ⟨hx,he⟩ := hx
    rw [val,val] at he
    have hh : (∑ d ∈ (x+2*n).properDivisors, d) = ∑ d ∈ x.properDivisors, d := by omega
    by_cases h : (x+2*n).Prime
    · exact ⟨x,⟨Nat.sum_properDivisors_eq_one_iff_prime.mp
        (hh.symm.trans (Nat.sum_properDivisors_eq_one_iff_prime.mpr h)),h⟩,le_rfl⟩
    obtain ⟨q,r,hp,hr,hl,hy,hu⟩ := hfac (x+2*n) (by omega) h
    have hxc : ¬ x.Prime := fun ht => h (Nat.sum_properDivisors_eq_one_iff_prime.mp
      (hh.trans (Nat.sum_properDivisors_eq_one_iff_prime.mpr ht)))
    rw [hh] at hu
    have h1 : 1 < x := by
      by_contra! hb
      have hs : r ≤ sigma 1 r := by rw [val];omega
      rw [show x = 1 by omega] at hu
      simp at hu
      omega
    have hm := hrec q r hp hr hl
    rw [← hy,hh] at hm
    have hd : q*r-x = 2*n := by omega
    obtain ⟨p,hle,hp',hp''⟩ := hpairs x r h1 hxc hr hu q
      (by simpa only [mem_insert,mem_singleton] using hm) hp hl (by omega)
      (by rw [hd];exact even_two_mul _)
    rw [hd] at hp''
    exact ⟨p,⟨hp',hp''⟩,hle⟩
  change sInf A = sInf B
  by_cases h : A.Nonempty
  · obtain ⟨p,hp,hp'⟩ := below _ (Nat.sInf_mem h)
    exact le_antisymm (Nat.sInf_le (sub (Nat.sInf_mem ⟨p,hp⟩))) ((Nat.sInf_le hp).trans hp')
  · have ha := Set.not_nonempty_iff_eq_empty.mp h
    have hb : B = ∅ := Set.eq_empty_of_subset_empty (ha ▸ sub)
    rw [ha,hb]

end OMA.R_oeis_a054906_R1_H2_R2
