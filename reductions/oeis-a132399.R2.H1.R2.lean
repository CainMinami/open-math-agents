import OMAReductions.R_oeis_a132399_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A132399
-- Source: https://arxiv.org/abs/0803.3737 (Zhi-Wei Sun)
/-
After treating zero and small prime summands separately, remove all
divisors up to the cube root by testing a quadratic congruence. Among
survivors every composite is a product of two primes. The smaller factor,
including for a square, is the unique incidence counted below. Thus the
two estimates give a lower bound of one fifth of the survivors for the
number of prime representations.
-/

namespace OMA.R_oeis_a132399_R2_H1_R2

open OMA.S_oeis_a132399 Finset
open scoped Classical

private theorem triangle_square (k : ℕ) : (2*k+1)^2 = 8*T k+1 := by
  have he : 2 ∣ k*(k+1) := by
    rcases Nat.even_or_odd k with e|e
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) _
    · obtain ⟨a,ha⟩ := e
      exact dvd_mul_of_dvd_right (by omega : 2 ∣ k+1) _
  have h : 2*T k = k*(k+1) := Nat.mul_div_cancel' he
  nlinarith

private theorem root_test {n k : ℕ} (p : ℕ) (h : T k ≤ n) :
    (2*k+1)^2 ≡ 8*n+1 [MOD 8*p] ↔ p ∣ n-T k := by
  rw [triangle_square,Nat.modEq_iff_dvd' (by omega),show 8*n+1-(8*T k+1) = 8*(n-T k) by omega]
  constructor
  · rintro ⟨d,hd⟩
    rw [mul_assoc] at hd
    exact ⟨d,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hd⟩
  · exact fun h => Nat.mul_dvd_mul_left _ h

private theorem unique_factor {x p : ℕ} (hx : 1 < x) (rough : x < x.minFac^3)
    (pr : p.Prime) (hd : p ∣ x) (small : p^2 ≤ x) : x.minFac = p := by
  let d := x.minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  change x = d*q at hq
  have qp : q.Prime ∨ q = 1 := by
    by_cases q1 : q = 1
    · exact Or.inr q1
    left
    by_contra bad
    have qpos : 0 < q := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hq; omega)
    have le : d ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime q1).two_le
      ((Nat.minFac_dvd q).trans (show q ∣ x by rw [hq]; exact dvd_mul_left _ _))
    have low : d^2 ≤ q := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self qpos bad)
    apply not_le_of_gt rough
    change d^3 ≤ x
    rw [hq,show d^3 = d*d^2 by ring]
    exact Nat.mul_le_mul_left d low
  have pd := pr.dvd_mul.mp (show p ∣ d*q by rwa [← hq])
  rcases pd with left | right
  · exact le_antisymm (Nat.minFac_le_of_dvd pr.two_le hd) (Nat.le_of_dvd dp.pos left)
  · rcases qp with qp | rfl
    · have eq : p = q := ((Nat.dvd_prime qp).mp right).resolve_left pr.ne_one
      have lo := Nat.minFac_le_of_dvd pr.two_le hd
      change d = p
      rw [← eq] at hq
      rw [hq,sq] at small
      exact le_antisymm lo (Nat.le_of_mul_le_mul_right small pr.pos)
    · exact (pr.ne_one (Nat.eq_one_of_dvd_one right)).elim

theorem count_hits (n : ℕ) (S : Finset ℕ)
    (hs : ∀ k ∈ S, 1 < n-T k ∧ n < (n-T k).minFac^3) :
    (∑ p ∈ (range (n+1)).filter (fun p => p.Prime ∧ n < p^3),
      (S.filter fun k => p^2 ≤ n-T k ∧ (2*k+1)^2 ≡ 8*n+1 [MOD 8*p]).card) =
      (S.filter fun k => ¬ (n-T k).Prime).card := by
  let P := (range (n+1)).filter (fun p => p.Prime ∧ n < p^3)
  let C := S.filter fun k => ¬ (n-T k).Prime
  let g := fun k => (n-T k).minFac
  have sub : ∀ k ∈ C, g k ∈ P := by
    intro k hk
    have mem := (mem_filter.mp hk).1
    obtain ⟨pos,rough⟩ := hs k mem
    have pr := Nat.minFac_prime (show n-T k ≠ 1 by omega)
    have le := Nat.le_of_dvd (show 0 < n-T k by omega) (Nat.minFac_dvd (n-T k))
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold g; omega),pr,rough⟩
  have fiber (p : ℕ) (hp : p ∈ P) :
      (S.filter fun k => p^2 ≤ n-T k ∧ (2*k+1)^2 ≡ 8*n+1 [MOD 8*p]) =
      C.filter fun k => g k = p := by
    have pr := (mem_filter.mp hp).2.1
    ext k
    simp only [C,mem_filter]
    constructor
    · rintro ⟨mem,small,root⟩
      obtain ⟨pos,rough⟩ := hs k mem
      have dv := (root_test p (by omega : T k ≤ n)).mp root
      have eq := unique_factor pos ((Nat.sub_le n (T k)).trans_lt rough) pr dv small
      refine ⟨⟨mem,?_⟩,eq⟩
      apply (Nat.not_prime_iff_minFac_lt pos).mpr
      rw [eq]
      have := pr.two_le
      nlinarith
    · rintro ⟨⟨mem,bad⟩,eq⟩
      have pos := (hs k mem).1
      subst p
      exact ⟨mem,Nat.minFac_sq_le_self (by omega) bad,
        (root_test _ (by omega : T k ≤ n)).mpr (Nat.minFac_dvd _)⟩
  have allC : (C.filter fun k => g k ∈ P) = C := filter_true_of_mem sub
  exact (sum_congr rfl (fun p hp => congrArg Finset.card (fiber p hp))).trans
    ((sum_card_fiberwise_eq_card_filter C P g).trans (congrArg Finset.card allC))

/-- At least one index survives the small-prime congruences. -/
def H1 : Prop :=
  ∀ n : ℕ, 216 < n → Even n → (∀ k, T k ≠ n) →
    (∀ p k : ℕ, p.Prime → p^3 ≤ n → p + T k ≠ n) →
    let S := (range (n+1)).filter fun k =>
      1 < n-T k ∧ ∀ p : ℕ, p.Prime → p^3 ≤ n →
        ¬ (2*k+1)^2 ≡ 8*n+1 [MOD 8*p]
    S.Nonempty

/-- Bound the total number of hits by the remaining prime moduli. -/
def H2 : Prop :=
  ∀ n : ℕ, 216 < n → Even n → (∀ k, T k ≠ n) →
    (∀ p k : ℕ, p.Prime → p^3 ≤ n → p + T k ≠ n) →
    let S := (range (n+1)).filter fun k =>
      1 < n-T k ∧ ∀ p : ℕ, p.Prime → p^3 ≤ n →
        ¬ (2*k+1)^2 ≡ 8*n+1 [MOD 8*p]
    5 * (∑ p ∈ (range (n+1)).filter (fun p => p.Prime ∧ n < p^3),
      (S.filter fun k => p^2 ≤ n-T k ∧ (2*k+1)^2 ≡ 8*n+1 [MOD 8*p]).card) ≤
      4 * S.card

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2.H1 := by
  intro lower upper n hn he
  by_cases tri : ∃ k, T k = n
  · obtain ⟨k,hk⟩ := tri
    exact ⟨0,k,Or.inl rfl,by omega⟩
  by_cases tiny : ∃ p k : ℕ, p.Prime ∧ p^3 ≤ n ∧ p + T k = n
  · obtain ⟨p,k,pr,_,h⟩ := tiny
    exact ⟨p,k,Or.inr pr,h⟩
  push Not at tri tiny
  let S := (range (n+1)).filter fun k =>
      1 < n-T k ∧ ∀ p : ℕ, p.Prime → p^3 ≤ n →
        ¬ (2*k+1)^2 ≡ 8*n+1 [MOD 8*p]
  have hlo : S.Nonempty := lower n hn he tri tiny
  have hhi := upper n hn he tri tiny
  have hs (k : ℕ) (hk : k ∈ S) : 1 < n-T k ∧ n < (n-T k).minFac^3 := by
    obtain ⟨_,pos,h⟩ := mem_filter.mp hk
    refine ⟨pos,?_⟩
    by_contra! le
    exact h _ (Nat.minFac_prime (by omega)) le
      ((root_test _ (by omega : T k ≤ n)).mpr (Nat.minFac_dvd _))
  have bound : 5 * (S.filter fun k => ¬ (n-T k).Prime).card ≤ 4 * S.card := by
    rw [← count_hits n S hs]
    exact hhi
  have part := card_filter_add_card_filter_not (s := S) (fun k => (n-T k).Prime)
  have size := card_pos.mpr hlo
  have good : S.card ≤ 5 * (S.filter fun k => (n-T k).Prime).card := by omega
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S.filter fun k => (n-T k).Prime).card by omega)
  obtain ⟨mem,pr⟩ := mem_filter.mp hk
  have := (hs k mem).1
  exact ⟨n-T k,k,Or.inr pr,by omega⟩

end OMA.R_oeis_a132399_R2_H1_R2
