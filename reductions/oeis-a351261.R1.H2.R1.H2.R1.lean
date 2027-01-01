import OMAReductions.R_oeis_a351261_R1_H2_R1

-- Credit: @PythonProgrammer77
/-!
# A351261. Finite sieves and the remaining large factors

We first show that no fixed prime cutoff can obstruct these affine
forms, even when the input is required to be prime and arbitrarily
large. We use the coprime Leibniz rule from the ancestor reduction.
-/

namespace OMA.R_oeis_a351261_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a351261

theorem self_coprime_derivative {M : ℕ} (hs : Squarefree M) : M.Coprime (ad M) := by
  apply Nat.coprime_of_dvd'
  intro p hp hpm hpd
  obtain ⟨r, rfl⟩ := hpm
  have hr : r ≠ 0 := right_ne_zero_of_mul hs.ne_zero
  have hpr : ¬p ∣ r := by
    intro h
    exact hp.ne_one (Nat.isUnit_iff.mp (hs p (mul_dvd_mul_left p h)))
  have hd : ad p = 1 := by
    simp [ad, hp.primeFactors, hp.factorization_self, Nat.div_self hp.pos]
  rw [OMA.R_oeis_a351261_R1.ad_mul_of_coprime hp.ne_zero hr
    (hp.coprime_iff_not_dvd.mpr hpr), hd, one_mul] at hpd
  exact (hpr ((Nat.dvd_add_iff_left (dvd_mul_right p (ad r))).mpr hpd)).elim

/-- Choose residues 1 and 2. Switching to 2 is necessary only at
primes dividing A + M, and those primes are all odd. -/
theorem avoid_finite {M A : ℕ} (h : M.Coprime A) (he : 2 ∣ M)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (B : ℕ) :
    ∃ q > B, Nat.Prime q ∧ ∀ p ∈ s, ¬p ∣ A*q + M := by
  let r (p : ℕ) := if p ∣ A+M then 2 else 1
  have loc (p : ℕ) (hp : p.Prime) : ¬p ∣ r p ∧ ¬p ∣ A*r p + M := by
    dsimp [r]
    split
    · next hb =>
      have hna : ¬ p ∣ A := by
        intro ha
        have hm := (Nat.dvd_add_iff_right ha).mpr hb
        exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hm ha)
      constructor
      · intro h2
        exact hna ((Nat.dvd_add_iff_left (h2.trans he)).mpr hb)
      · rw [show A*2+M = A+(A+M) by omega]
        exact fun hh => hna ((Nat.dvd_add_iff_left hb).mpr hh)
    · next hb => simpa only [mul_one] using And.intro hp.not_dvd_one hb
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset r id s
    (fun p hp => (hs p hp).ne_zero)
    (fun i hi j hj hne => (Nat.coprime_primes (hs i hi) (hs j hj)).mpr hne)
  have hc : Nat.Coprime u (∏ p ∈ s, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.symm
    apply (hs p hp).coprime_iff_not_dvd.mpr
    exact fun hd => (loc p (hs p hp)).1 (((hu p hp).dvd_iff (dvd_refl p)).mp hd)
  obtain ⟨q, hq, hqp, hqu⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero) hc
  refine ⟨q, hq, hqp, ?_⟩
  intro p hp hd
  have hqr : q ≡ r p [MOD p] :=
    (hqu.of_dvd (Finset.dvd_prod_of_mem id hp)).trans (hu p hp)
  exact (loc p (hs p hp)).2 ((((hqr.mul_left A).add_right M).dvd_iff (dvd_refl p)).mp hd)

/-- For each fixed cutoff, the candidates surviving it are unbounded.
This does not assert that q can be taken small compared with the cutoff. -/
theorem rough_input (M : ℕ) (hM : 300 < M) (hs : Squarefree M) (he : 2 ∣ M)
    (K B : ℕ) : ∃ q > B, q.Prime ∧ ¬q ∣ M ∧ K < (ad M*q+M).minFac := by
  obtain ⟨q, hq, hp, hn⟩ := avoid_finite (self_coprime_derivative hs) he
    ((range (K+1)).filter Nat.Prime) (fun _ h => (mem_filter.mp h).2) (max M B)
  refine ⟨q, by omega, hp, fun hd => ?_, ?_⟩
  · have := Nat.le_of_dvd (show 0 < M by omega) hd
    omega
  · by_contra! h
    refine hn _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),
      Nat.minFac_prime (by omega)⟩) (Nat.minFac_dvd _)

/-- Above the cube-root threshold a composite is a product of two
primes, with the larger one strictly below the square of the smaller.
The case of a prime square is included. -/
theorem two_large_factors {y : ℕ} (hy : 1 < y) (hc : y < y.minFac^3)
    (hn : ¬y.Prime) :
    ∃ p ≤ y, ∃ r ≤ y, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r < p^2 ∧ y = p*r := by
  have hp := Nat.minFac_prime (show y ≠ 1 by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd y
  have hpos : 0 < y := by omega
  have hge : y.minFac ≤ r := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [← sq, ← hr]
    exact Nat.minFac_sq_le_self hpos hn
  have hlt : r < y.minFac^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le y.minFac)
    rw [← hr, ← pow_succ']
    exact hc
  have hrp : r.Prime := by
    by_contra h
    have h2 := hp.two_le.trans hge
    have hrd : r ∣ y := ⟨y.minFac, hr.trans (mul_comm _ _)⟩
    have hf := Nat.minFac_le_of_dvd (Nat.minFac_prime (show r ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd r).trans hrd)
    have hh := (Nat.pow_le_pow_left hf 2).trans (Nat.minFac_sq_le_self (by omega) h)
    exact (not_lt_of_ge hh) hlt
  exact ⟨_, Nat.le_of_dvd hpos (Nat.minFac_dvd y), r,
    Nat.le_of_dvd hpos ⟨_, hr.trans (mul_comm _ _)⟩, hp, hrp, hge, hlt, hr⟩

/-- Amplify fixed-cutoff survival to a lower bound at a moving
cutoff. At arbitrarily late stages the cube-root sieve should keep
more than one third of the sixth-root survivors. -/
def H1 : Prop :=
  ∀ M : ℕ, 300 < M → Squarefree M → 2 ∣ M →
  let Y := fun q => ad M*q+M
  (∀ K B : ℕ, ∃ q > B, q.Prime ∧ ¬q ∣ M ∧ K < (Y q).minFac) →
  ∀ B : ℕ, ∃ N ≥ B,
    let S := (range N).filter fun q => q.Prime ∧ ¬q ∣ M
    (S.filter fun q => Y q < (Y q).minFac^6).card <
      3 * (S.filter fun q => Y q < (Y q).minFac^3).card

/-- An upper estimate for prime inputs producing balanced semiprimes,
including squares. This counts inputs, not ordered factorizations. -/
def H2 : Prop :=
  ∀ M : ℕ, 300 < M → Squarefree M → 2 ∣ M →
  let Y := fun q => ad M*q+M
  ∃ B : ℕ, ∀ N ≥ B,
    let S := (range N).filter fun q => q.Prime ∧ ¬q ∣ M
    3 * (S.filter fun q => ∃ p ≤ Y q, ∃ r ≤ Y q,
      p.Prime ∧ r.Prime ∧ p ≤ r ∧ r < p^2 ∧ Y q = p*r).card ≤
      (S.filter fun q => Y q < (Y q).minFac^6).card

theorem main : H1 → H2 → OMA.R_oeis_a351261_R1_H2_R1.H2 := by
  intro h₁ h₂ M hM hs he
  obtain ⟨B, hB⟩ := h₂ M hM hs he
  obtain ⟨N, hN, h⟩ := h₁ M hM hs he (rough_input M hM hs he) B
  by_contra hn
  apply (not_le_of_gt h)
  refine (Nat.mul_le_mul_left 3 (card_le_card ?_)).trans (hB N hN)
  intro q hq
  obtain ⟨hq, hcube⟩ := mem_filter.mp hq
  obtain ⟨hp, hd⟩ := (mem_filter.mp hq).2
  exact mem_filter.mpr ⟨hq, two_large_factors (show 1 < ad M*q+M by omega) hcube
    (fun hy => hn ⟨q, hp, hd, hy⟩)⟩

end OMA.R_oeis_a351261_R1_H2_R1_H2_R1
