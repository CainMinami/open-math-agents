import OMAReductions.R_oeis_a242213_R1

/-
Source: https://oeis.org/A242213
Credit: @djinyus. Builds on @MonMothma1ABY's first-moment reduction.

An odd prime index r above 4√(q−1) is unique if present. For this
index replace the subgroup discrepancy by a bound on the largest
multiplicity of any one sampled value. Only (q−1)/(2r) different
values can contribute, since all the samples are nonsquares.

Reserve one third of MD for this multiplicity estimate when needed.
The remaining estimate only tests small prime indices. For example
at q=43 both indices are small and the discrepancy is 5MD/8.
-/

namespace OMA.R_oeis_a242213_R1_H2_R1

open Finset Polynomial

theorem unique_large {N r s : ℕ} (hN : 0 < N) (hr : r ∈ N.primeFactors)
    (hs : s ∈ N.primeFactors) (br : 16*N < r^2) (bs : 16*N < s^2) : r = s := by
  obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨ps,ds,_⟩ := Nat.mem_primeFactors.mp hs
  by_contra ne
  have cop := (Nat.coprime_primes pr ps).mpr ne
  have le := Nat.le_of_dvd hN (cop.mul_dvd_of_dvd_of_dvd dr ds)
  rcases le_total r s with h|h
  · nlinarith
  · nlinarith

theorem count_hits {q r : ℕ} [hq : Fact q.Prime] (hq5 : 5 ≤ q)
    (hr : r ∈ (q-1).primeFactors.erase 2) (x : ℕ → ZMod q) (P : Finset ℕ)
    (hn : ∀ p ∈ P, x p ^ ((q-1)/2) ≠ 1)
    (T : ℕ) (ht : ∀ z, (P.filter fun p => x p = z).card ≤ T) :
    (P.filter fun p => x p ^ ((q-1)/r) = 1).card ≤ (q-1)/r/2 * T := by
  obtain ⟨hne,hr'⟩ := mem_erase.mp hr
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr'
  have odd := hq.out.eq_two_or_odd.resolve_left (by omega)
  have he : 2 ∣ (q-1)/r := by
    apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ r*((q-1)/r) by
      rw [Nat.mul_div_cancel' hd]; omega)).resolve_left
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm
  let k := (q-1)/r/2
  have eq : k*2 = (q-1)/r := Nat.div_mul_cancel he
  have fac : k*2*r = q-1 := by rw [eq, Nat.div_mul_cancel hd]
  have kp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega, zero_mul, zero_mul] at fac
    omega
  have half : k*r = (q-1)/2 := by
    rw [show k*2*r = k*r*2 by ring] at fac
    omega
  let S := P.filter fun p => x p ^ ((q-1)/r) = 1
  let U := nthRootsFinset k (-1 : ZMod q)
  have maps (p : ℕ) (hp : p ∈ S) : x p ∈ U := by
    obtain ⟨hP,hx⟩ := mem_filter.mp hp
    apply (mem_nthRootsFinset kp _).mpr
    apply (sq_eq_one_iff.mp (show (x p ^ k)^2 = 1 by rw [← pow_mul,eq,hx])).resolve_left
    intro h
    apply hn p hP
    rw [← half,pow_mul,h,one_pow]
  have bound : U.card ≤ k := by
    unfold U
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  calc
    S.card = ∑ z ∈ U, (S.filter fun p => x p = z).card := by
      simpa using (sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))).symm
    _ ≤ ∑ _z ∈ U, T := sum_le_sum fun z _ =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (ht z)
    _ = U.card*T := by rw [sum_const, smul_eq_mul]
    _ ≤ k*T := Nat.mul_le_mul_right _ bound

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q →
    let R := (q - 1).primeFactors.erase 2
    let x : ℕ → ZMod q := fun p => (((∑ i ∈ Finset.range q, i ^ (p - 1)) / q : ℕ) : ZMod q)
    let P := (Finset.range q).filter fun p => p.Prime ∧ x p ≠ 0 ∧ x p ^ ((q - 1) / 2) ≠ 1
    let M : ℚ := P.card
    let A : ℕ → ℚ := fun d => (P.filter fun p => x p ^ ((q - 1) / d) = 1).card
    let D := ∏ r ∈ R, (1 - 1 / (r : ℚ))
    (∃ r ∈ R, 4 < (q - 1) / r) →
    ∑ r ∈ R with r^2 ≤ 16*(q-1), (A r - M / r) ≤
      (if ∃ r ∈ R, 16*(q-1) < r^2 then (1/3 : ℚ) else 2/3) * (M * D)

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q →
    let R := (q - 1).primeFactors.erase 2
    let x : ℕ → ZMod q := fun p => (((∑ i ∈ Finset.range q, i ^ (p - 1)) / q : ℕ) : ZMod q)
    let P := (Finset.range q).filter fun p => p.Prime ∧ x p ≠ 0 ∧ x p ^ ((q - 1) / 2) ≠ 1
    let M : ℚ := P.card
    let D := ∏ r ∈ R, (1 - 1 / (r : ℚ))
    (∃ r ∈ R, 4 < (q - 1) / r) →
    ∀ r ∈ R, 16*(q-1) < r^2 → ∃ T : ℕ,
      (∀ z : ZMod q, (P.filter fun p => x p = z).card ≤ T) ∧
      (((q-1)/r/2 * T : ℕ) : ℚ) ≤ (1/3 : ℚ) * (M * D)

theorem main : H1 → H2 → OMA.R_oeis_a242213_R1.H2 := by
  intro small mult q hq hq5 R x P M A D hex
  let : Fact q.Prime := ⟨hq⟩
  let E := fun r : ℕ => A r - M/r
  have sm : ∑ r ∈ R with r^2 ≤ 16*(q-1), E r ≤
      (if ∃ r ∈ R, 16*(q-1) < r^2 then (1/3 : ℚ) else 2/3) * (M*D) :=
    small q hq hq5 hex
  change ∑ r ∈ R, E r ≤ _
  by_cases ex : ∃ r ∈ R, 16*(q-1) < r^2
  · rw [if_pos ex] at sm
    obtain ⟨r,hr,hlarge⟩ := ex
    have eq : R.filter (fun i => i^2 ≤ 16*(q-1)) = R.erase r := by
      ext i
      rw [mem_filter, show i ∈ R.erase r ↔ i ≠ r ∧ i ∈ R from mem_erase]
      constructor
      · rintro ⟨hi,h⟩
        exact ⟨by rintro rfl; omega, hi⟩
      · rintro ⟨hne,hi⟩
        refine ⟨hi,le_of_not_gt fun h => hne ?_⟩
        exact unique_large (by omega : 0 < q-1) (mem_erase.mp hi).2
          (mem_erase.mp hr).2 h hlarge
    obtain ⟨T,ht,hb⟩ := mult q hq hq5 hex r hr hlarge
    have hn (p : ℕ) (hp : p ∈ P) : x p ^ ((q-1)/2) ≠ 1 :=
      (mem_filter.mp hp).2.2.2
    have mass : A r ≤ (1/3 : ℚ)*(M*D) := by
      apply le_trans _ hb
      unfold A
      exact_mod_cast count_hits hq5 hr x P hn T ht
    have nn : 0 ≤ M/r := by unfold M; positivity
    rw [eq] at sm
    rw [← sum_erase_add _ E hr]
    have tail : E r ≤ (1/3 : ℚ)*(M*D) := (sub_le_self _ nn).trans mass
    linarith
  · rw [if_neg ex] at sm
    have eq : R.filter (fun i => i^2 ≤ 16*(q-1)) = R :=
      filter_true_of_mem fun i hi => le_of_not_gt fun h => ex ⟨i,hi,h⟩
    rwa [eq] at sm

end OMA.R_oeis_a242213_R1_H2_R1
