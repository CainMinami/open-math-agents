import OMAReductions.R_oeis_a064114_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A064114
/-!
Look for a cofactor subsum j such that q(D+j) is another cofactor
subsum. Complement the latter to get e-qj. Count each set of candidates
separately on prefixes and suffixes of [0,e/q]. If any two counts add
up to more than the length, a representation follows. Only instances
sparse on every such interval remain, separated by the scaling factor.
-/

namespace OMA.R_oeis_a064114_R2_H2_R2
open Finset OMA.S_oeis_a064114

theorem overlap (S I : Finset ℕ) (f : ℕ → ℕ)
    (h : I.card < (I.filter (· ∈ S)).card + (I.filter (fun j => f j ∈ S)).card) :
    ∃ j ∈ I, j ∈ S ∧ f j ∈ S := by
  let A := I.filter (· ∈ S)
  let B := I.filter (fun j => f j ∈ S)
  have sub : A ∪ B ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  have cap := card_le_card sub
  have eq := card_union_add_card_inter A B
  change I.card < A.card + B.card at h
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp hj
  exact ⟨j, (mem_filter.mp ha).1, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩

-- With scale 2 only odd cofactors coprime to 5 need be considered.
def H1 : Prop :=
  ∀ m D e : ℕ, 0 < m → ¬ 2 ∣ m → ¬ 5 ∣ m →
    0 < D → usigma m + D = 2 * m → usigma m = 2 * D + e → 2 ≤ e →
    let S := (unitaryDivisors m).powerset.image (fun U => ∑ d ∈ U, d)
    let u := e / 2
    (∀ l r : ℕ, l ≤ r → r ≤ u → l = 0 ∨ r = u →
      ((Icc l r).filter (· ∈ S)).card +
        ((Icc l r).filter (fun j => 2 * (D+j) ∈ S)).card ≤ (Icc l r).card) →
    ∃ j ≤ u, j ∈ S ∧ 2 * (D+j) ∈ S

-- Higher prime powers and odd primes.
def H2 : Prop :=
  ∀ m p a q D e : ℕ, 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    usigma m = q * D + e → q ≤ e → 3 ≤ q →
    let S := (unitaryDivisors m).powerset.image (fun U => ∑ d ∈ U, d)
    let u := e / q
    (∀ l r : ℕ, l ≤ r → r ≤ u → l = 0 ∨ r = u →
      ((Icc l r).filter (· ∈ S)).card +
        ((Icc l r).filter (fun j => q * (D+j) ∈ S)).card ≤ (Icc l r).card) →
    ∃ j ≤ u, j ∈ S ∧ q * (D+j) ∈ S

theorem main : H1 → H2 → OMA.R_oeis_a064114_R2.H2 := by
  intro small large m p a q D e hm hp ha hq hpm hten hd hs he hle
  let U := unitaryDivisors m
  let S := U.powerset.image (fun V => ∑ d ∈ V, d)
  let u := e / q
  have hit : ∃ j ≤ u, j ∈ S ∧ q * (D+j) ∈ S := by
    by_cases sparse : ∀ l r : ℕ, l ≤ r → r ≤ u → l = 0 ∨ r = u →
        ((Icc l r).filter (· ∈ S)).card +
          ((Icc l r).filter (fun j => q * (D+j) ∈ S)).card ≤ (Icc l r).card
    · have hpq : p ≤ q := hq.symm ▸ Nat.le_self_pow ha.ne' p
      have hp2 := hp.two_le
      by_cases h : q = 2
      · have pe : p = 2 := by omega
        subst p
        rw [h] at hten he hle
        have hf : ¬ 5 ∣ m := by omega
        simp only [u,h] at sparse ⊢
        exact small m D e hm hpm hf hd hs he hle sparse
      · exact large m p a q D e hm hp ha hq hpm hten hd hs he hle (by omega) sparse
    · push Not at sparse
      obtain ⟨l,r,_,hr,_,h⟩ := sparse
      obtain ⟨j,hj,h1,h2⟩ := overlap S (Icc l r) (fun j => q * (D+j)) h
      exact ⟨j,(mem_Icc.mp hj).2.trans hr,h1,h2⟩
  obtain ⟨j,_,hj,hx⟩ := hit
  obtain ⟨T,ht,et⟩ := mem_image.mp hj
  obtain ⟨X,hx,ex⟩ := mem_image.mp hx
  have hsub : X ⊆ U := mem_powerset.mp hx
  refine ⟨U \ X, sdiff_subset, T, mem_powerset.mp ht, ?_⟩
  have eq : (∑ d ∈ U \ X, d) + (∑ d ∈ X, d) = usigma m := sum_sdiff hsub
  change (∑ d ∈ T, d) = j at et
  change (∑ d ∈ X, d) = q * (D+j) at ex
  rw [ex, Nat.mul_add, he] at eq
  rw [et]
  omega

end OMA.R_oeis_a064114_R2_H2_R2
