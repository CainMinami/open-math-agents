import OMAReductions.R_four_light_primitive_elements_cyclotomic_field_R1

-- Credit: @Qwert-ly
-- Split the large-prime step into two quantitative estimates.
-- Work with supports containing zero and omitting p - 1, so a one-step
-- translate is always available. For N = (2^m - 1)(2^m + 1) and D = N/p
-- we test only primes of D. This retains p itself whenever p divides D.
-- The cutoff grows with p. Both estimates use the same explicit benchmark,
-- half the size of the family times the Euler product over the small primes.
-- This is a sufficient criterion. No independence of tests is assumed.

namespace OMA.R_four_light_primitive_elements_cyclotomic_field_R1_H2_R1

open scoped Classical

-- Density after the small-prime sieve.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 563 < p → (p % 8 = 3 ∨ p % 8 = 5) →
    orderOf (2 : ZMod p) = p - 1 →
    let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
    let Q : ℕ := 2 ^ ((p - 1) / 2)
    let N := (Q - 1) * (Q + 1)
    let F := (N / p).primeFactors
    let B := F.filter (fun q => q ≤ p)
    let A := ((Finset.range (p - 1)).powersetCard 4).filter (fun s => 0 ∈ s)
    let bad := fun (s : Finset ℕ) (q : ℕ) => (∑ i ∈ s, ζ ^ i) ^ (N / q) = 1
    let G := A.filter (fun s => ∀ q ∈ B, ¬ bad s q)
    A.card * (∏ q ∈ B, (q - 1)) < G.card * (2 * ∏ q ∈ B, q)

-- Conditional large-prime loss. Each q may subtract its overlap with
-- one smaller tail prime. Choosing f q = q gives the plain union bound.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 563 < p → (p % 8 = 3 ∨ p % 8 = 5) →
    orderOf (2 : ZMod p) = p - 1 →
    let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
    let Q : ℕ := 2 ^ ((p - 1) / 2)
    let N := (Q - 1) * (Q + 1)
    let F := (N / p).primeFactors
    let B := F.filter (fun q => q ≤ p)
    let A := ((Finset.range (p - 1)).powersetCard 4).filter (fun s => 0 ∈ s)
    let bad := fun (s : Finset ℕ) (q : ℕ) => (∑ i ∈ s, ζ ^ i) ^ (N / q) = 1
    let G := A.filter (fun s => ∀ q ∈ B, ¬ bad s q)
    let T := F.filter (fun q => p < q)
    ∃ f : ℕ → ℕ,
      (∑ q ∈ T, (G.filter (fun s => bad s q ∧
        ¬ (f q ∈ T ∧ f q < q ∧ bad s (f q)))).card) * (2 * ∏ q ∈ B, q) ≤
        A.card * (∏ q ∈ B, (q - 1))

section Helpers

-- The least failed prime of any lost row is always charged.
private lemma sieve {ι : Type} (G : Finset ι) (T : Finset ℕ)
    (bad : ι → ℕ → Prop) (f : ℕ → ℕ) (w : ℕ)
    (h : (∑ q ∈ T, (G.filter (fun s => bad s q ∧
      ¬ (f q ∈ T ∧ f q < q ∧ bad s (f q)))).card) * w < G.card * w) :
    ∃ s ∈ G, ∀ q ∈ T, ¬ bad s q := by
  classical
  let E := fun q => G.filter (fun s => bad s q ∧ ¬ (f q ∈ T ∧ f q < q ∧ bad s (f q)))
  by_contra hn
  have hsub : G ⊆ T.biUnion E := by
    intro s hs
    let J := T.filter (bad s)
    have hj : J.Nonempty := by
      by_contra hem
      exact hn ⟨s, hs, fun q hq hbad => hem ⟨q, Finset.mem_filter.mpr ⟨hq, hbad⟩⟩⟩
    let q := J.min' hj
    obtain ⟨hq, hb⟩ := Finset.mem_filter.mp (J.min'_mem hj)
    refine Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hs, hb, ?_⟩⟩
    rintro ⟨hr, hlt, hbr⟩
    exact (not_le_of_gt hlt) (J.min'_le (f q) (Finset.mem_filter.mpr ⟨hr, hbr⟩))
  have hc : G.card ≤ ∑ q ∈ T, (E q).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact (not_le_of_gt h) (Nat.mul_le_mul_right w hc)

-- The half-power and conjugation computations are adapted from the parent
-- reduction. The characteristic-two calculation needs only 2 = 0 here.
private lemma pow_half_eq_neg_one {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hm_eq : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hm_pos : 0 < (p - 1) / 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsq : ((2 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hm_eq]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf (2 : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd hm_pos hdvd
    omega
  · exact hm1

private lemma sum_sq_char2 {R : Type*} [CommRing R] (hchar : (2 : R) = 0)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → R) :
    (∑ a ∈ S, g a) ^ 2 = ∑ a ∈ S, (g a) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rw [add_sq]
    have hzero : 2 * g a * ∑ x ∈ s, g x = 0 := by rw [hchar, zero_mul, zero_mul]
    rw [hzero, add_zero]

private lemma sum_pow_two_pow {R : Type*} [CommRing R] (hchar : (2 : R) = 0)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → R) :
    ∀ k : ℕ, (∑ a ∈ S, g a) ^ (2 ^ k) = ∑ a ∈ S, (g a) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sum_sq_char2 hchar]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← pow_mul]

private lemma zeta_order {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    orderOf (AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))) = p := by
  let g := Polynomial.cyclotomic p (ZMod 2)
  let ζ := AdjoinRoot.root g
  have hζp : ζ ^ p = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr
      (Polynomial.cyclotomic.dvd_X_pow_sub_one p (ZMod 2))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
    exact h
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hζp) with h | h
  · have hn : AdjoinRoot.mk g (Polynomial.X - 1) ≠ 0 := by
      apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (Polynomial.cyclotomic.monic p (ZMod 2))
      · intro h
        have hx := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
        simp at hx
      · rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
        have hu := Polynomial.natDegree_sub_le (Polynomial.X : Polynomial (ZMod 2)) 1
        simp only [Polynomial.natDegree_X, Polynomial.natDegree_one] at hu
        omega
    rw [map_sub, AdjoinRoot.mk_X, map_one] at hn
    exact (hn (sub_eq_zero.mpr (orderOf_eq_one_iff.mp h))).elim
  · exact h

private lemma root_pow_two_half_eq_conj {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.range p) :
    let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
    let m := (p - 1) / 2
    (∑ a ∈ S, ζ ^ a) ^ (2 ^ m) = ∑ a ∈ S, ζ ^ ((p - a) % p) := by
  intro ζ m
  let K := AdjoinRoot (Polynomial.cyclotomic p (ZMod 2))
  have hc : (2 : K) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 from rfl)
    rw [map_ofNat, map_zero] at h
    exact h
  have hζp : ζ ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (zeta_order hp h5))
  have hζ_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % p) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζp, one_pow, one_mul]
  rw [sum_pow_two_pow hc S (fun a => ζ ^ a) m]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hap : a < p := Finset.mem_range.mp (hSsub ha)
  rw [← pow_mul, hζ_mod (a * 2 ^ m)]
  congr 1
  have h2m : (2 : ZMod p) ^ m = -1 := pow_half_eq_neg_one hp h5 hord
  have hzmod : ((a * 2 ^ m : ℕ) : ZMod p) = (((p - a) % p : ℕ) : ZMod p) := by
    push_cast
    rw [h2m, mul_neg_one]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hlt : p - a < p := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (by omega : a ≤ p), ZMod.natCast_self, zero_sub]
  have hval := congrArg ZMod.val hzmod
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod] at hval
  exact hval


-- If the omitted p-test fails then p does not divide D. Multiplication
-- by ζ repairs that test, and leaves every other test value unchanged.
private lemma lift_translate {R : Type*} [CommMonoid R] {p N : ℕ} (ζ a : R)
    (hp : p.Prime) (hz : orderOf ζ = p) (hn : N ≠ 0) (hpn : p ∣ N)
    (ha : ∀ q ∈ (N / p).primeFactors, a ^ (N / q) ≠ 1) :
    (∀ q : ℕ, q.Prime → q ∣ N → a ^ (N / q) ≠ 1) ∨
    (∀ q : ℕ, q.Prime → q ∣ N → (ζ * a) ^ (N / q) ≠ 1) := by
  have he : N = p * (N / p) := (Nat.mul_div_cancel' hpn).symm
  have hd : N / p ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hn he
  have hrest : ∀ q : ℕ, q.Prime → q ∣ N → q ≠ p → q ∣ N / p := by
    intro q hq hqN hne
    rw [he] at hqN
    rcases hq.dvd_mul.mp hqN with h | h
    · exact (hne ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one)).elim
    · exact h
  by_cases h : a ^ (N / p) = 1
  · right
    intro q hq hqN
    rw [mul_pow]
    by_cases heq : q = p
    · subst q
      rw [h, mul_one]
      intro hb
      have hpd := orderOf_dvd_of_pow_eq_one hb
      rw [hz] at hpd
      exact ha p (hp.mem_primeFactors hpd hd) h
    · have hr := hrest q hq hqN heq
      have hzq : ζ ^ (N / q) = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.mp
        rw [hz, he, Nat.mul_div_assoc _ hr]
        exact dvd_mul_right _ _
      rw [hzq, one_mul]
      exact ha q (hq.mem_primeFactors hr hd)
  · left
    intro q hq hqN
    by_cases heq : q = p
    · subst q
      exact h
    · exact ha q (hq.mem_primeFactors (hrest q hq hqN heq) hd)

end Helpers

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_four_light_primitive_elements_cyclotomic_field_R1.H2 := by
  intro h₁ h₂ p hp hsize hmod hord
  have h5 : 5 < p := by omega
  let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
  let m := (p - 1) / 2
  let Q : ℕ := 2 ^ m
  let N := (Q - 1) * (Q + 1)
  let F := (N / p).primeFactors
  let B := F.filter (fun q => q ≤ p)
  let T := F.filter (fun q => p < q)
  let A := ((Finset.range (p - 1)).powersetCard 4).filter (fun s => 0 ∈ s)
  let bad := fun (s : Finset ℕ) (q : ℕ) => (∑ i ∈ s, ζ ^ i) ^ (N / q) = 1
  let G := A.filter (fun s => ∀ q ∈ B, ¬ bad s q)
  have lower := h₁ p hp hsize hmod hord
  obtain ⟨f, upper⟩ := h₂ p hp hsize hmod hord
  obtain ⟨s, hs, ht⟩ := sieve G T bad f (2 * ∏ q ∈ B, q) (lt_of_le_of_lt upper lower)
  obtain ⟨hsA, hb⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsA).1
  have hall : ∀ q ∈ F, (∑ i ∈ s, ζ ^ i) ^ (N / q) ≠ 1 := by
    intro q hq
    rcases le_or_gt q p with h | h
    · exact hb q (Finset.mem_filter.mpr ⟨hq, h⟩)
    · exact ht q (Finset.mem_filter.mpr ⟨hq, h⟩)
  have hQ : 1 < Q := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by unfold m; omega)
  have hn : N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hpC : p ∣ Q + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Q, m, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      pow_half_eq_neg_one hp h5 hord, neg_add_cancel]
  have hpn : p ∣ N := dvd_mul_of_dvd_right hpC _
  obtain ⟨u, hu, hcu, huall⟩ :
      ∃ u : Finset ℕ, u ⊆ Finset.range p ∧ u.card = 4 ∧
        ∀ q : ℕ, q.Prime → q ∣ N → (∑ i ∈ u, ζ ^ i) ^ (N / q) ≠ 1 := by
    rcases lift_translate ζ (∑ i ∈ s, ζ ^ i) hp (zeta_order hp h5) hn hpn hall with h | h
    · exact ⟨s, hsub.trans (Finset.range_mono (Nat.sub_le p 1)), hcard, h⟩
    · refine ⟨s.image Nat.succ, ?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hjp := Finset.mem_range.mp (hsub hj)
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injective _ Nat.succ_injective, hcard]
      · have he : (∑ i ∈ s.image Nat.succ, ζ ^ i) = ζ * ∑ i ∈ s, ζ ^ i := by
          rw [Finset.sum_image Nat.succ_injective.injOn, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => pow_succ' ζ i)
        rw [he]
        exact h
  have hconj : (∑ i ∈ u, ζ ^ i) ^ Q = ∑ i ∈ u, ζ ^ ((p - i) % p) :=
    root_pow_two_half_eq_conj hp h5 hord hu
  refine ⟨u, hu, hcu, ?_, ?_⟩
  · intro q hq hdiv
    have h := huall q hq (dvd_mul_of_dvd_left hdiv (Q + 1))
    have he : N / q = (Q + 1) * ((Q - 1) / q) := by
      unfold N
      rw [mul_comm, Nat.mul_div_assoc _ hdiv]
    rw [he, pow_mul, pow_succ', hconj] at h
    exact h
  · intro q hq hdiv
    have h := huall q hq (dvd_mul_of_dvd_right hdiv (Q - 1))
    have he : N / q = (Q - 1) * ((Q + 1) / q) := Nat.mul_div_assoc _ hdiv
    rw [he, pow_mul] at h
    exact h

end OMA.R_four_light_primitive_elements_cyclotomic_field_R1_H2_R1
