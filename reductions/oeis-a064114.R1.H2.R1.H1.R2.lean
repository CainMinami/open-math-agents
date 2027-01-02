import OMAReductions.R_oeis_a064114_R1_H2_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A064114
/-!
Use a central interval of subset sums of the small proper unitary divisors.
If its lower endpoint is b, adding the next divisor d preserves that endpoint
provided d + 2b ≤ 1 + the sum of all earlier divisors. We need this only until
we reach the smaller of n and its abundance excess. Complementation converts
a representation of the excess to a representation of n.
-/

namespace OMA.R_oeis_a064114_R1_H2_R1_H1_R2
open Finset OMA.S_oeis_a064114

/-- Either a chosen subsum is attained, or an explicit jump occurs
before its value is covered. No divisibility hypotheses are needed. -/
theorem propagate (D : Finset ℕ) (m b z : ℕ) (bz : b ≤ z)
    (base : ∀ x : ℕ, b ≤ x → x + b ≤ ∑ t ∈ D.filter (· ≤ m), t →
      ∃ U ⊆ D.filter (· ≤ m), ∑ t ∈ U, t = x)
    (enough : z + b ≤ ∑ t ∈ D, t)
    (miss : ¬ ∃ U ⊆ D, ∑ t ∈ U, t = z) :
    ∃ d ∈ D, m < d ∧
      let R := ∑ t ∈ D.filter (· < d), t
      R + 1 < d + 2*b ∧ R < z+b := by
  classical
  by_contra no
  let F (k : ℕ) := D.filter (· ≤ k)
  have covers (k : ℕ) (hk : m ≤ k) :
      ∀ x : ℕ, b ≤ x → x ≤ z → x + b ≤ ∑ t ∈ F k, t →
        ∃ U ⊆ F k, ∑ t ∈ U, t = x := by
    induction k, hk using Nat.le_induction with
    | base => exact fun x hx _ hs => base x hx hs
    | succ k hk ih =>
      intro x hx xz hs
      have sub : F k ⊆ F (k+1) := by
        intro t ht
        obtain ⟨hd,hl⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨hd,by omega⟩
      by_cases good : x + b ≤ ∑ t ∈ F k, t
      · obtain ⟨U,hu,eq⟩ := ih x hx xz good
        exact ⟨U,hu.trans sub,eq⟩
      have hd : k+1 ∈ D := by
        by_contra h
        have eq : F (k+1) = F k := by
          ext t
          simp only [F,mem_filter]
          have : t ∈ D → t ≠ k+1 := by rintro ht rfl; contradiction
          grind
        exact good (eq ▸ hs)
      have eq : F (k+1) = insert (k+1) (F k) := by
        ext t
        simp only [F,mem_insert,mem_filter]
        grind
      have fresh : k+1 ∉ F k := by simp [F]
      rw [eq,sum_insert fresh] at hs
      have link : (k+1) + 2*b ≤ (∑ t ∈ F k, t) + 1 := by
        by_contra! h
        apply no
        refine ⟨k+1,hd,by omega,?_⟩
        rw [show D.filter (· < k+1) = F k by
          ext t
          simp only [F,mem_filter,Nat.lt_succ_iff]]
        exact ⟨h,by omega⟩
      obtain ⟨U,hu,hx'⟩ := ih (x-(k+1)) (by omega) (by omega) (by omega)
      refine ⟨insert (k+1) U, eq.symm ▸ insert_subset_insert _ hu, ?_⟩
      rw [sum_insert (fun h => fresh (hu h)),hx']
      omega
  let K := m + ∑ t ∈ D, t
  have full : F K = D := by
    refine filter_true_of_mem ?_
    intro x hx
    have le : x ≤ ∑ t ∈ D, t := single_le_sum (f := fun t => t) (by intros; omega) hx
    exact le.trans (Nat.le_add_left _ _)
  have h := covers K (by unfold K; omega) z bz le_rfl
  rw [full] at h
  exact miss (h enough)

theorem by_excess {n : ℕ} (hn : 0 < n) (ha : IsUnitaryAbundant n) :
    let D := (unitaryDivisors n).erase n
    let z := min n (usigma n - 2*n)
    2*z ≤ (∑ t ∈ D, t) ∧
      ((∃ U ⊆ D, ∑ t ∈ U, t = z) → IsUnitaryPseudoperfect n) := by
  intro D z
  have mem : n ∈ unitaryDivisors n := mem_filter.mpr
    ⟨Nat.mem_divisors_self _ hn.ne', by simp [Nat.div_self hn]⟩
  have total : (∑ t ∈ D, t) + n = usigma n := sum_erase_add _ (fun t => t) mem
  have proper : D ⊆ (unitaryDivisors n).filter (· < n) := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨hx,lt_of_le_of_ne
      (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (mem_filter.mp hx).1)) ne⟩
  unfold IsUnitaryAbundant at ha
  constructor
  · unfold z
    omega
  rintro ⟨U,hu,hz⟩
  by_cases e : z = n
  · exact ⟨U,hu.trans proper,hz.trans e⟩
  refine ⟨D \ U, sdiff_subset.trans proper, ?_⟩
  have h := sum_sdiff (f := fun t => t) hu
  unfold z at *
  omega

-- No nonempty central interval starting at or below z is attainable
-- using only proper unitary divisors up to 256.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card →
    let D := (unitaryDivisors n).erase n
    let S := D.filter (· ≤ 256)
    let z := min n (usigma n - 2*n)
    (¬ ∃ b ≤ z, 2*b ≤ (∑ t ∈ S, t) ∧
      ∀ x : ℕ, b ≤ x → x+b ≤ (∑ t ∈ S, t) →
        ∃ U ⊆ S, ∑ t ∈ U, t = x) → IsUnitaryPseudoperfect n

-- A later jump even for the widest such interval. A single divisor d
-- must work simultaneously for all attainable central intervals.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card →
    let D := (unitaryDivisors n).erase n
    let S := D.filter (· ≤ 256)
    let z := min n (usigma n - 2*n)
    (∃ b ≤ z, 2*b ≤ (∑ t ∈ S, t) ∧
      ∀ x : ℕ, b ≤ x → x+b ≤ (∑ t ∈ S, t) →
        ∃ U ⊆ S, ∑ t ∈ U, t = x) →
    (∃ d ∈ D, 256 < d ∧ ∀ b ≤ z, 2*b ≤ (∑ t ∈ S, t) →
      (∀ x : ℕ, b ≤ x → x+b ≤ (∑ t ∈ S, t) →
        ∃ U ⊆ S, ∑ t ∈ U, t = x) →
      let R := ∑ t ∈ D.filter (· < d), t
      R+1 < d+2*b ∧ R < z+b) → IsUnitaryPseudoperfect n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1_H2_R1.H1 := by
  classical
  intro first second n hn even four five six ha hd size
  let D := (unitaryDivisors n).erase n
  let S := D.filter (· ≤ 256)
  let z := min n (usigma n - 2*n)
  let ready (b : ℕ) := b ≤ z ∧ 2*b ≤ (∑ t ∈ S, t) ∧
    ∀ x : ℕ, b ≤ x → x+b ≤ (∑ t ∈ S, t) → ∃ U ⊆ S, ∑ t ∈ U, t = x
  by_cases start : ∃ b, ready b
  · obtain ⟨enough,convertible⟩ := by_excess hn ha
    by_contra miss
    let b := Nat.find start
    obtain ⟨bz,_,base⟩ := (show ready b from Nat.find_spec start)
    have cap : z+b ≤ ∑ t ∈ D, t := by
      change 2*z ≤ (∑ t ∈ D, t) at enough
      omega
    obtain ⟨d,hD,gt,gap⟩ := propagate D 256 b z bz base cap (mt convertible miss)
    apply miss
    apply second n hn even four five six ha hd size start
    refine ⟨d,hD,gt,?_⟩
    intro c cz ch cs
    have le : b ≤ c := Nat.find_min' start (show ready c from ⟨cz,ch,cs⟩)
    exact ⟨gap.1.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) d),
      gap.2.trans_le (Nat.add_le_add_left le z)⟩
  · exact first n hn even four five six ha hd size start

end OMA.R_oeis_a064114_R1_H2_R1_H1_R2
