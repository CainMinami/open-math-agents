import OMAReductions.R_oeis_a005259_R2_H2_R1

-- Credit: @timosachsenberg

/-!
Apéry polynomials of degree 1093^(r+1).
The first hypothesis is a single finite binomial sum modulo 1093³.
The second concerns primes in short intervals, only for exponents at least 65.
A direct comparison of coefficients replaces both Newton polygon arguments.

The modular scaling and base-case lemmas below are adapted from the R3
reduction by @teamwong111. The statement originated with @niclorusso.
-/

namespace OMA.R_oeis_a005259_R2_H2_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  (∑ i ∈ range (1093+1), ((1093 : ℕ).choose i : ZMod (1093^3))^2 *
    ((1093+i).choose i : ZMod (1093^3))^2 * ((1270210549 : ℕ) : ZMod (1093^3))^i) ≠ 0

def H2 : Prop :=
  ∀ r : ℕ, 64 ≤ r → ∃ q : ℕ, q.Prime ∧ 1093^(r+1) < q ∧ q ≤ 1093^(r+1) + 1093^r

-- From @teamwong111, open-math-agents, reductions/oeis-a005259.R3.lean
lemma prime_dvd_sparse_choose {p : ℕ} (hp : p.Prime) (r a k : ℕ) (hk : ¬ p^r ∣ k) :
    p ∣ (a*p^r).choose k := by
  by_contra hc
  apply hk
  have hcop := (hp.coprime_iff_not_dvd.mpr hc).pow_left r
  apply hcop.dvd_of_dvd_mul_left
  have hn : a*p^r ≠ 0 := by
    intro h
    simp [h, Nat.choose_eq_zero_of_lt (show 0 < k by by_contra! H; simp_all)] at hc
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; exact hk (dvd_zero _))
  rw [ht, ← Nat.add_one_mul_choose_eq]
  have hd : p^r ∣ t.succ := by rw [← ht]; exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_left hd _

/-- Vandermonde at a multiple of a prime power has just two terms modulo the square
of the prime, since each interior term contains two binomial multiples of the prime. -/
lemma choose_scaled {p : ℕ} (hp : p.Prime) (r a b : ℕ) :
    (((a*p^r).choose (b*p^r) : ℕ) : ZMod (p^2)) = a.choose b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      have hbp : 0 < (b+1)*p^r := Nat.mul_pos (by omega) (pow_pos hp.pos _)
      simp [Nat.choose_eq_zero_of_lt hbp]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      let P := p^r
      have hP : 0 < P := pow_pos hp.pos _
      change (((((a+1)*P).choose ((b+1)*P)) : ℕ) : ZMod (p^2)) = (a+1).choose (b+1)
      rw [Nat.succ_mul a, add_comm (a*P) P, Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      have hle : P ≤ (b+1)*P := by rw [Nat.succ_mul]; omega
      have he : (b+1)*P-P=b*P := by rw [Nat.succ_mul]; omega
      calc
        _ = ∑ k ∈ range ((b+1)*P+1),
            ((if k=0 then ((a*P).choose ((b+1)*P) : ZMod (p^2)) else 0) +
            (if k=P then ((a*P).choose (b*P) : ZMod (p^2)) else 0)) := by
          apply sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          by_cases h0 : k = 0
          · subst k; simp [Ne.symm (Nat.ne_of_gt hP)]
          by_cases heq : k = P
          · subst k; simp [hP.ne', he]
          simp only [if_neg h0, if_neg heq, add_zero]
          by_cases hkP : k < P
          · have h1 : p ∣ P.choose k := hp.dvd_choose_pow h0 heq
            have h2 : ¬ P ∣ (b+1)*P-k := by
              intro h
              have h3 : P ∣ k := by
                simpa [Nat.sub_sub_self (by omega : k ≤ (b+1)*P)] using
                  Nat.dvd_sub (dvd_mul_left P (b+1)) h
              exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hkP) h3
            apply (ZMod.natCast_eq_zero_iff ..).mpr
            simpa [pow_two] using mul_dvd_mul h1 (prime_dvd_sparse_choose hp r a _ h2)
          · simp [Nat.choose_eq_zero_of_lt (by omega : P < k)]
        _ = _ := by
          rw [sum_add_distrib]
          have hlt : p^r < 1 + (b+1)*p^r := by change P < 1 + (b+1)*P; omega
          simp [P, ih, Nat.choose_succ_succ, add_comm, hlt]

lemma scaled_coeff {p : ℕ} (hp : p.Prime) (r a b : ℕ) :
    ((((a * p^r).choose (b * p^r))^2 * ((a*p^r+b*p^r).choose (b*p^r))^2 : ℕ) :
      ZMod (p^2)) = (a.choose b : ZMod (p^2))^2 * ((a+b).choose b : ZMod (p^2))^2 := by
  simp only [Nat.cast_mul, Nat.cast_pow, ← add_mul, choose_scaled hp]

theorem poly_scaled {p : ℕ} (hp : p.Prime) (r a : ℕ) :
    (∑ k ∈ range (a*p^r+1), C (((a*p^r).choose k ^ 2 * (a*p^r+k).choose k ^ 2 : ℕ) : ZMod (p^2)) * X^k) =
      expand (ZMod (p^2)) (p^r)
        (∑ k ∈ range (a+1), C ((a.choose k ^ 2 * (a+k).choose k ^ 2 : ℕ) : ZMod (p^2)) * X^k) := by
  let A (n : ℕ) := ∑ k ∈ range (n+1), C ((n.choose k^2 * (n+k).choose k^2 : ℕ) : ZMod (p^2)) * X^k
  have hc (n k : ℕ) : (A n).coeff k = ((n.choose k^2 * (n+k).choose k^2 : ℕ) : ZMod (p^2)) := by
    simp only [A, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  change A (a*p^r) = expand (ZMod (p^2)) (p^r) (A a)
  ext k
  by_cases hk : p^r ∣ k
  · obtain ⟨t,rfl⟩ := hk
    rw [mul_comm (p^r) t, coeff_expand_mul (pow_pos hp.pos _), hc, hc]
    simpa using scaled_coeff hp r a t
  · rw [coeff_expand (pow_pos hp.pos _), if_neg hk, hc]
    exact (ZMod.natCast_eq_zero_iff ..).mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (prime_dvd_sparse_choose hp r a k hk) 2) _)

-- Adapted from @teamwong111, open-math-agents, reductions/oeis-a005259.R3.lean
private theorem derivative_eisenstein_of_no_root {p : ℕ} (hp : p.Prime)
    (f : ℤ[X]) (t : ℤ) (hdeg : 0 < f.natDegree) (hprim : f.IsPrimitive)
    (hlead : (f.leadingCoeff : ZMod p) ≠ 0)
    (hshape : f.map (Int.castRingHom (ZMod p)) =
      C (f.leadingCoeff : ZMod p) * (X-C (t : ZMod p))^f.natDegree)
    (hder : ¬ (p : ℤ)^2 ∣ f.derivative.eval t)
    (hno : ∀ x : ℚ, ¬ (f.map (Int.castRingHom ℚ)).IsRoot x) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let L : (ZMod p)[X] := X - C (t : ZMod p)
  have hLin : Irreducible L := irreducible_X_sub_C _
  have hdivs {g : ℤ[X]} (hgd : g ∣ f) (hunit : ¬ IsUnit g) :
      (p : ℤ) ∣ g.eval t ∧ (p : ℤ) ∣ g.derivative.eval t := by
    have hg2 : 2 ≤ g.natDegree := by
      by_contra! h
      by_cases h0 : g.natDegree = 0
      · obtain ⟨b, he⟩ := natDegree_eq_zero.mp h0
        rw [← he] at hgd hunit
        exact hunit (IsUnit.map _ ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) b hgd))
      · have hdeg1 : (g.map (Int.castRingHom ℚ)).degree = 1 := by
          rw [degree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
          rw [← Nat.cast_one, degree_eq_iff_natDegree_eq_of_pos (by decide)]
          omega
        obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one hdeg1
        exact hno x (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans (Polynomial.map_dvd _ hgd)))
    have hgl : φ g.leadingCoeff ≠ 0 := by
      obtain ⟨k,hk⟩ := hgd
      rw [hk, leadingCoeff_mul, Int.cast_mul] at hlead
      exact (mul_ne_zero_iff.mp hlead).1
    have hpow : g.map φ ∣ L^f.natDegree := by
      have hC : IsUnit (C (f.leadingCoeff : ZMod p)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlead)
      apply hC.dvd_mul_left.mp
      rw [← hshape]
      exact Polynomial.map_dvd _ hgd
    obtain ⟨m, _, hm⟩ := (dvd_prime_pow hLin.prime _).mp hpow
    have hmg : (g.map φ).natDegree = m := by
      simpa only [natDegree_pow, show L.natDegree = 1 from natDegree_X_sub_C _, mul_one] using natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hm)
    have hgm : (g.map φ).natDegree = g.natDegree := natDegree_map_eq_iff.mpr (Or.inl hgl)
    have hm2 : 2 ≤ m := by omega
    have hL2 : L^2 ∣ g.map φ := (pow_dvd_pow L hm2).trans hm.symm.dvd
    have hD := pow_sub_one_dvd_derivative_of_pow_dvd hL2
    have hval (k : ℤ[X]) (hk : L ∣ k.map φ) : (p : ℤ) ∣ k.eval t := by
      have he := dvd_iff_isRoot.mp hk
      change (k.map φ).eval (φ t) = 0 at he
      rw [eval_map_apply] at he
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
    exact ⟨hval g ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hL2),
      hval _ (by simpa [derivative_map] using hD)⟩
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨not_isUnit_of_natDegree_pos _ hdeg, ?_⟩
  intro g h eq
  by_contra! hu
  obtain ⟨hg,hg'⟩ := hdivs (eq ▸ dvd_mul_right g h) hu.1
  obtain ⟨hh,hh'⟩ := hdivs (eq ▸ dvd_mul_left h g) hu.2
  apply hder
  rw [eq, derivative_mul, eval_add, eval_mul, eval_mul, pow_two]
  exact dvd_add (mul_dvd_mul hg' hh) (mul_dvd_mul hg hh')

private theorem apery_prime_of_no_root {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hSparse : (∑ k ∈ Finset.range (p+1),
       C (((p.choose k)^2 * ((p+k).choose k)^2 : ℕ) : ZMod (p^2)) * X^k)
          = 1 + C 4 * X^p)
    (hno : ∀ x : ℚ, ¬ (∑ k ∈ Finset.range (p+1),
       C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k).IsRoot x) :
    Irreducible (∑ k ∈ Finset.range (p+1),
       C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a (k : ℕ) := p.choose k ^ 2 * (p+k).choose k ^ 2
  let f : ℤ[X] := ∑ k ∈ Finset.range (p+1), C (a k : ℤ) * X^k
  have hcoeff (k : ℕ) : f.coeff k = if k ≤ p then (a k : ℤ) else 0 := by
    simp [f, finsetSum_coeff, coeff_X_pow]
  have hconst : f.coeff 0 = 1 := by simp [hcoeff, a]
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hconst] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  have hdeg : f.natDegree = p := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [hcoeff, not_le.mpr hk]
    · simp only [hcoeff, le_refl, if_true, a, Nat.choose_self, one_pow, one_mul, Nat.cast_ne_zero]
      exact pow_ne_zero _ (Nat.choose_pos (by omega)).ne'
  have hsq : f.map (Int.castRingHom (ZMod (p^2))) = 1 + C 4 * X^p := by
    simpa [f, a, Polynomial.map_sum] using hSparse
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hπ4 : π 4 = 4 := map_natCast π 4
  have hpmap : f.map (Int.castRingHom (ZMod p)) = 1 + C 4 * X^p := by
    have h := congrArg (Polynomial.map π) hsq
    rw [Polynomial.map_map, show π.comp (Int.castRingHom (ZMod (p^2))) =
      Int.castRingHom (ZMod p) from Subsingleton.elim _ _] at h
    simpa [hπ4] using h
  have hlead : (f.leadingCoeff : ZMod p) = 4 := by
    rw [← coeff_natDegree, hdeg]
    change (Int.castRingHom (ZMod p)) (f.coeff p) = 4
    rw [← coeff_map, hpmap]
    simp [coeff_one, coeff_C_mul, coeff_X_pow, hp.ne_zero]
  have hcop : (4:ℕ).Coprime p := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 2
  let u := ZMod.unitOfCoprime 4 (hcop.pow_right 2)
  have hu : (u : ZMod (p^2)) = 4 := by simp [u]
  let t : ℤ := ((-u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)).val
  have ht : (t : ZMod (p^2)) = ((-u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) := by simp [t]
  have htunit : IsUnit (t : ZMod (p^2)) := ht ▸ (-u⁻¹).isUnit
  have ht4 : (4: ZMod (p^2)) * t = -1 := by rw [ht, ← hu]; simp
  have ht4' : (4 : ZMod p) * t = -1 := by simpa [hπ4] using congrArg π ht4
  have hn4 : (4 : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at ht4'
  have hRat : f.map (Int.castRingHom ℚ) = ∑ k ∈ Finset.range (p+1),
      C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k := by
    simp [f, a, Polynomial.map_sum]
  rw [← hRat] at hno ⊢
  apply derivative_eisenstein_of_no_root hp f t (hdeg ▸ hp.pos) hprim (hlead ▸ hn4) _ _ hno
  · rw [hpmap, hlead, hdeg, sub_pow_char, ← C_pow, ZMod.pow_card, mul_sub, ← C_mul, ht4']
    simp; ring
  · intro hd
    have hz : ((f.derivative.eval t : ℤ) : ZMod (p^2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast hd)
    change (Int.castRingHom (ZMod (p^2))) (f.derivative.eval t) = 0 at hz
    rw [← eval_map_apply, ← derivative_map, hsq, derivative_add, derivative_one, zero_add,
      derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X] at hz
    have hfin : (p : ZMod (p^2)) = 0 := by
      apply (hu ▸ u.isUnit).mul_left_inj.mp
      apply (htunit.pow (p-1)).mul_right_inj.mp
      simpa [mul_assoc, mul_comm, mul_left_comm] using hz
    have hdvd := (ZMod.natCast_eq_zero_iff ..).mp hfin
    exact (Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le])) hdvd

private theorem one_sparse_apery {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.range (p+1), C (((p.choose k)^2 * ((p+k).choose k)^2 : ℕ) : ZMod (p^2)) * X^k) =
      1 + C 4 * X^p := by
  have h := poly_scaled hp 1 1
  simp only [pow_one, one_mul] at h
  rw [h]
  norm_num [Finset.sum_range_succ, Nat.choose, expand_X]
  simp only [map_ofNat]

private theorem choose_lucas_pair {q : ℕ} (hq : q.Prime) (d e i j : ℕ) (he : e < q) (hj : j < q) :
      ((d*q+e).choose (i*q+j) : ZMod q) = e.choose j * d.choose i := by
    let : Fact q.Prime := ⟨hq⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := d*q+e) (k := i*q+j) (p := q)
    have A := (ZMod.natCast_eq_natCast_iff ..).mpr h
    simpa [Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt he, Nat.div_eq_of_lt hj,
      Nat.add_comm (_*q), Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hj] using A

private theorem field_digit_eval {q : ℕ} (hq : q.Prime) (a b : ℕ) (hb : 2*b < q)
    (x : ZMod q) :
    let T (n k : ℕ) := (n.choose k : ZMod q)^2 * ((n+k).choose k : ZMod q)^2 * x^k
    (∑ k ∈ range (a*q+b+1), T (a*q+b) k) =
      (∑ i ∈ range (a+1), T a i) * (∑ j ∈ range (b+1), T b j) := by
  let : Fact q.Prime := ⟨hq⟩
  intro T
  have ht (i j : ℕ) (hj : j < q) : T (a*q+b) (i*q+j) = T a i * T b j := by
    dsimp [T]
    rw [choose_lucas_pair hq _ _ _ _ (by omega) hj]
    by_cases h : j ≤ b
    · rw [show a*q+b+(i*q+j) = (a+i)*q+(b+j) by ring, choose_lucas_pair hq _ _ _ _ (by omega) hj]
      rw [pow_add, mul_comm i q, pow_mul, ZMod.pow_card]
      ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : b < j)]
  have blocks (z : ℕ) : (∑ k ∈ range (z*q), T (a*q+b) k) =
      ∑ i ∈ range z, ∑ j ∈ range q, T (a*q+b) (i*q+j) := by
    induction z with
    | zero => simp
    | succ z ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
  have trunc (d m : ℕ) (hle : d+1 ≤ m) :
      (∑ k ∈ range m, T d k) = ∑ k ∈ range (d+1), T d k := by
    symm
    apply sum_subset (range_mono hle)
    intro i _ hi
    have hdi : d < i := by simpa [Finset.mem_range] using hi
    simp [T, Nat.choose_eq_zero_of_lt hdi]
  rw [← trunc (a*q+b) ((a+1)*q) (by rw [Nat.succ_mul]; omega), blocks]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← trunc b q (by omega), mul_sum]
  apply sum_congr rfl
  intro j hj
  exact ht _ _ (mem_range.mp hj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem no_residue_1093 : ∀ x : ZMod 151,
    (∑ k ∈ range (7+1), ((7 : ℕ).choose k : ZMod 151)^2 * ((7+k).choose k : ZMod 151)^2 * x^k) *
    (∑ k ∈ range (36+1), ((36 : ℕ).choose k : ZMod 151)^2 * ((36+k).choose k : ZMod 151)^2 * x^k) ≠ 0 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

private theorem no_rational_root_of_mod {q : ℕ} (hq : q.Prime) (f : ℤ[X])
    (hl : (f.leadingCoeff : ZMod q) ≠ 0)
    (hn : ∀ y : ZMod q, ¬ (f.map (Int.castRingHom (ZMod q))).IsRoot y) :
    ∀ x : ℚ, ¬ (f.map (Int.castRingHom ℚ)).IsRoot x := by
  let : Fact q.Prime := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  intro x hx
  have h₀ : aeval x f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hx
  let d : ℤ := IsFractionRing.den ℤ x
  let n : ℤ := IsFractionRing.num ℤ x
  have hd : φ d ≠ 0 := by
    intro hh
    obtain ⟨c,hc⟩ := den_dvd_of_is_root h₀
    apply hl
    change φ f.leadingCoeff = 0
    rw [hc, map_mul, show φ (IsFractionRing.den ℤ x : ℤ) = 0 from hh, zero_mul]
  have hx' : (f.scaleRoots d).eval n = 0 := num_isRoot_scaleRoots_of_aeval_eq_zero h₀
  have h := congrArg φ hx'
  rw [← eval_map_apply, map_scaleRoots _ _ _ hl, map_zero] at h
  let y := φ n / φ d
  have hy : φ n = φ d * y := by dsimp [y]; field_simp
  rw [hy, scaleRoots_eval_mul] at h
  exact hn y ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd))

private theorem no_root_from_digits {q : ℕ} (hq : q.Prime) (a b : ℕ) (hb : 2*b < q)
    (hcoef : ((2*a).choose a : ZMod q) * ((2*b).choose b : ZMod q) ≠ 0)
    (hne : ∀ x : ZMod q,
      (∑ k ∈ range (a+1), (a.choose k : ZMod q)^2 * ((a+k).choose k : ZMod q)^2 * x^k) *
      (∑ k ∈ range (b+1), (b.choose k : ZMod q)^2 * ((b+k).choose k : ZMod q)^2 * x^k) ≠ 0) :
    let n := a*q+b
    ∀ x : ℚ, ¬ (∑ k ∈ range (n+1), C ((n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)^2) * X^k).IsRoot x := by
  let : Fact q.Prime := ⟨hq⟩
  intro n
  let f : ℤ[X] := ∑ k ∈ range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k
  have hc (k : ℕ) : f.coeff k = if k ≤ n then (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2 else 0 := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  have hdeg : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk; simp [hc, not_le.mpr hk]
    · simp only [hc, le_refl, if_true, Nat.choose_self, Nat.cast_one, one_pow, one_mul]
      apply pow_ne_zero
      exact_mod_cast (Nat.choose_pos (n := n+n) (k := n) (by omega)).ne'
  have hl : (f.leadingCoeff : ZMod q) ≠ 0 := by
    rw [← coeff_natDegree, hdeg, hc, if_pos le_rfl]
    have hluc := choose_lucas_pair hq (2*a) (2*b) a b hb (by omega)
    rw [show n+n=(2*a)*q+2*b by dsimp [n]; ring]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [show n=a*q+b from rfl, hluc]
    exact pow_ne_zero _ (by simpa only [mul_comm] using hcoef)
  have hQ : f.map (Int.castRingHom ℚ) = ∑ k ∈ range (n+1), C ((n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)^2) * X^k := by
    simp [f, Polynomial.map_sum]
  rw [← hQ]
  apply no_rational_root_of_mod hq f hl
  intro y hy
  apply hne y
  rw [← field_digit_eval hq a b hb y]
  simpa [f, IsRoot, Polynomial.map_sum, eval_finsetSum, n] using hy

private theorem no_rat_1093 :
    ∀ x : ℚ, ¬ (∑ k ∈ range (1093+1), C (((1093 : ℕ).choose k : ℚ)^2 * ((1093+k).choose k : ℚ)^2) * X^k).IsRoot x :=
  no_root_from_digits (q := 151) (by decide) 7 36 (by decide) (by rw [Nat.choose_eq_fast_choose]; decide) no_residue_1093

theorem base1093 : Irreducible (aperyPoly 1093) :=
  apery_prime_of_no_root (by norm_num) (by decide) (one_sparse_apery (by norm_num)) no_rat_1093

/-- Isolate a single term in a product coefficient. -/
theorem one_term {g h : ℤ[X]} {a b : ℕ} {D : ℤ}
    (hs : D ∣ (g*h).coeff (a+b))
    (hrest : ∀ i j : ℕ, i + j = a+b → i ≠ a → D ∣ g.coeff i * h.coeff j) :
    D ∣ g.coeff a * h.coeff b := by
  have hm : (a,b) ∈ antidiagonal (a+b) := mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← add_sum_erase _ _ hm] at hs
  refine (dvd_add_left (dvd_sum ?_)).mp hs
  rintro ⟨i,j⟩ hij
  obtain ⟨hne,he⟩ := mem_erase.mp hij
  have heq : i+j = a+b := mem_antidiagonal.mp he
  apply hrest i j heq
  intro hi
  exact hne (Prod.ext hi (show j=b by omega))

theorem below_degree {p : ℕ} (hp : p.Prime) {f g : ℤ[X]} {c : ZMod p}
    (hc : c ≠ 0) (hshape : f.map (Int.castRingHom (ZMod p)) = C c * X^f.natDegree)
    (hl : (f.leadingCoeff : ZMod p) ≠ 0) (hgd : g ∣ f) :
    (¬ (p : ℤ) ∣ g.leadingCoeff) ∧ ∀ i < g.natDegree, (p : ℤ) ∣ g.coeff i := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have hgl : φ g.leadingCoeff ≠ 0 := by
    obtain ⟨k,hk⟩ := hgd
    rw [hk, leadingCoeff_mul, Int.cast_mul] at hl
    exact (mul_ne_zero_iff.mp hl).1
  have hpow : g.map φ ∣ X^f.natDegree := by
    have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    apply hu.dvd_mul_left.mp
    rw [← hshape]
    exact Polynomial.map_dvd _ hgd
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow prime_X _).mp hpow
  have hmg : (g.map φ).natDegree = m := by
    simpa only [natDegree_pow, natDegree_X, mul_one] using
      natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hm)
  have hgm : (g.map φ).natDegree = g.natDegree := natDegree_map_eq_iff.mpr (Or.inl hgl)
  refine ⟨fun hd => hgl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd), ?_⟩
  intro i hi
  have hz := X_pow_dvd_iff.mp hm.symm.dvd i (by omega)
  rw [coeff_map] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz

/-- If the translated polynomial has the indicated divisibility pattern,
the smaller nonconstant factor has degree exactly m. -/
theorem primary {p m : ℕ} (hp : p.Prime) (g h : ℤ[X]) {c : ZMod p}
    (hg : 0 < g.natDegree) (hm : m < h.natDegree)
    (hc : c ≠ 0) (hshape : (g*h).map (Int.castRingHom (ZMod p)) =
      C c * X^(g*h).natDegree)
    (hcube : ¬ (p : ℤ)^3 ∣ (g*h).coeff 0)
    (hlow : ∀ i : ℕ, 0 < i → i < m → (p : ℤ)^2 ∣ (g*h).coeff i)
    (hedge : ¬ (p : ℤ)^2 ∣ (g*h).coeff m) :
    g.natDegree = m := by
  have hl : ((g*h).leadingCoeff : ZMod p) ≠ 0 := by
    rw [← coeff_natDegree]
    change (Int.castRingHom (ZMod p)) _ ≠ 0
    rw [← coeff_map, hshape, coeff_C_mul_X_pow, if_pos rfl]
    exact hc
  obtain ⟨hgu, hgd⟩ := below_degree hp hc hshape hl (dvd_mul_right g h)
  obtain ⟨_, hhd⟩ := below_degree hp hc hshape hl (dvd_mul_left h g)
  rcases lt_trichotomy g.natDegree m with hlt | he | hgt
  · have hs : (p : ℤ)^2 ∣ g.leadingCoeff * h.coeff 0 := by
      rw [← coeff_natDegree]
      apply one_term (hlow _ hg hlt)
      intro i j hij hi
      by_cases hl' : g.natDegree < i
      · simp [coeff_eq_zero_of_natDegree_lt hl']
      rw [pow_two]
      exact mul_dvd_mul (hgd _ (by omega)) (hhd _ (by omega))
    have hh := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left 2 hgu hs
    apply False.elim
    apply hcube
    rw [mul_coeff_zero, show (p : ℤ)^3 = p * (p : ℤ)^2 by ring]
    exact mul_dvd_mul (hgd _ hg) hh
  · exact he
  · exfalso
    apply hedge
    rw [coeff_mul, pow_two]
    apply dvd_sum
    rintro ⟨i,j⟩ hij
    have he : i+j=m := mem_antidiagonal.mp hij
    exact mul_dvd_mul (hgd _ (by omega)) (hhd _ (by omega))


/-- A second prime forbids a small factor whose degree exceeds the degree
of the reduced product. -/
theorem secondary {q d : ℕ} (hq : q.Prime) (g h : ℤ[X])
    (hconst : (g*h).coeff 0 = 1)
    (htail : ∀ i : ℕ, d < i → (q : ℤ)^2 ∣ (g*h).coeff i)
    (htop : ¬ (q : ℤ)^3 ∣ (g*h).leadingCoeff)
    (hdk : d < g.natDegree) (hkl : g.natDegree + d < h.natDegree) : False := by
  let : Fact q.Prime := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  have hn : (g*h).map φ ≠ 0 := by
    intro hz
    have hc := congrArg (fun u : (ZMod q)[X] => u.coeff 0) hz
    simp only [coeff_map, hconst, map_one, coeff_zero] at hc
    exact one_ne_zero hc
  have hd : ((g*h).map φ).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (htail i hi))
  rw [Polynomial.map_mul] at hn hd
  obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul hg hh] at hd
  have above (u : ℤ[X]) (i : ℕ) (hi : (u.map φ).natDegree < i) :
      (q : ℤ) ∣ u.coeff i := by
    have hz := coeff_eq_zero_of_natDegree_lt hi
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
  let a := (g.map φ).natDegree
  have ha : ¬ (q : ℤ) ∣ g.coeff a := by
    intro h
    have hz : φ (g.coeff a) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
    rw [← coeff_map, show a = (g.map φ).natDegree from rfl, coeff_natDegree] at hz
    exact hg (leadingCoeff_eq_zero.mp hz)
  have hs : (q : ℤ)^2 ∣ g.coeff a * h.leadingCoeff := by
    rw [← coeff_natDegree]
    apply one_term (htail _ (by omega))
    intro i j hij hi
    by_cases h1 : i < a
    · simp [coeff_eq_zero_of_natDegree_lt (show h.natDegree < j by omega)]
    by_cases h2 : g.natDegree < i
    · simp [coeff_eq_zero_of_natDegree_lt h2]
    rw [pow_two]
    exact mul_dvd_mul (above g i (show a < i by omega)) (above h j (by omega))
  have hh2 := (Nat.prime_iff_prime_int.mp hq).pow_dvd_of_dvd_mul_left 2 ha hs
  apply htop
  rw [leadingCoeff_mul, show (q : ℤ)^3 = q * (q : ℤ)^2 by ring, ← coeff_natDegree]
  exact mul_dvd_mul (above g _ (by omega)) hh2

theorem coeff_F (n k : ℕ) :
    ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).coeff k = if k ≤ n then ((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ℤ) else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]

theorem const_F (n : ℕ) : ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).coeff 0 = 1 := by rw [coeff_F]; simp

theorem prim_F (n : ℕ) : ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro b hb
  apply isUnit_iff_dvd_one.mpr
  simpa only [const_F] using (C_dvd_iff_dvd_coeff _ _).mp hb 0

theorem degree_F (n : ℕ) : ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_F, if_neg (not_le.mpr hk)]
  · simp only [coeff_F, le_refl, if_true, Nat.choose_self, one_pow, one_mul, Nat.cast_ne_zero]
    exact pow_ne_zero _ (Nat.choose_pos (by omega)).ne'

theorem rat_F (n : ℕ) : ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).map (Int.castRingHom ℚ) = aperyPoly n := by
  simp [aperyPoly, Polynomial.map_sum]

theorem tail_F {n q : ℕ} (hq : q.Prime) (hn : n < q) (i : ℕ) (hi : q-n-1 < i) :
    (q : ℤ)^2 ∣ ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).coeff i := by
  rw [coeff_F]
  split_ifs with h
  · have hd : q ∣ (n+i).factorial := Nat.dvd_factorial hq.pos (by omega)
    rw [← Nat.choose_mul_factorial_mul_factorial (show i ≤ n+i by omega),
      Nat.add_sub_cancel, hq.dvd_mul, hq.dvd_mul, hq.dvd_factorial, hq.dvd_factorial] at hd
    have hc : q ∣ (n+i).choose i :=
      (hd.resolve_right (by omega)).resolve_right (by omega)
    exact_mod_cast dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc 2) (n.choose i ^ 2)
  · exact dvd_zero _

theorem top_F {n q : ℕ} (hq : q.Prime) (hn : n < q) :
    ¬ (q : ℤ)^3 ∣ ((∑ j ∈ range (n+1), C ((n.choose j ^ 2 * (n+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).leadingCoeff := by
  rw [← coeff_natDegree, degree_F, coeff_F, if_pos le_rfl, Nat.choose_self, one_pow, one_mul]
  have hpos := (Nat.choose_pos (show n ≤ n+n by omega)).ne'
  have hl : n+n < q^2 := by nlinarith [hq.two_le]
  have hbound := Nat.factorization_choose_le_one (k := n) hl
  intro h
  have hd : q^3 ∣ ((n+n).choose n)^2 := by exact_mod_cast h
  rw [hq.pow_dvd_iff_le_factorization (pow_ne_zero _ hpos),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd
  omega

theorem deep {p r k : ℕ} (hp : p.Prime) (hk : k ≤ p^(r+1)) (h : ¬ p^r ∣ k) :
    p^2 ∣ (p^(r+1)).choose k := by
  have hn : k ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization hn] at h
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne',
    Nat.factorization_choose_prime_pow hp hk hn]
  omega

/-- Two multiples of p agreeing modulo p² have equal squares modulo p³. -/
theorem lift_square {p a b : ℕ} (he : (a : ZMod (p^2)) = (b : ZMod (p^2))) (hb : p ∣ b) :
    (a : ZMod (p^3))^2 = (b : ZMod (p^3))^2 := by
  have he' := (ZMod.natCast_eq_natCast_iff ..).mp he
  have ha := (he'.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr hb
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
  have h := mul_dvd_mul he'.dvd (Int.natCast_dvd_natCast.mpr (dvd_add hb ha))
  push_cast at h ⊢
  rw [pow_succ (p : ℤ) 2, sq_sub_sq, mul_comm ((b : ℤ) + a)]
  exact h

theorem scaled_sum {p r : ℕ} (hp : p.Prime) (f g : ℕ → ZMod (p^3))
    (hoff : ∀ k ≤ p*p^r, ¬ p^r ∣ k → f k = 0)
    (hon : ∀ i ≤ p, f (i*p^r) = g i) :
    (∑ k ∈ range (p*p^r+1), f k) = ∑ i ∈ range (p+1), g i := by
  have hpos := pow_pos hp.pos r
  let S := (range (p+1)).image (fun i => i*p^r)
  have hsub : S ⊆ range (p*p^r+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [mem_range, Nat.lt_succ_iff] at hi ⊢
    exact Nat.mul_le_mul_right _ hi
  have hsum : (∑ k ∈ S, f k) = ∑ k ∈ range (p*p^r+1), f k := by
    apply sum_subset hsub
    intro k hk hnot
    have hle : k ≤ p*p^r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    apply hoff k hle
    rintro ⟨i,rfl⟩
    rw [mul_comm (p^r) i] at hle
    apply hnot
    exact mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.le_of_mul_le_mul_right hle hpos)), mul_comm _ _⟩
  rw [← hsum]
  unfold S
  rw [sum_image (fun _ _ _ _ hij => Nat.mul_right_cancel hpos hij)]
  exact sum_congr rfl fun i hi => hon i (Nat.lt_succ_iff.mp (mem_range.mp hi))

theorem off_square {p r k : ℕ} (hp : p.Prime) (hk : k ≤ p*p^r) (h : ¬ p^r ∣ k) :
    ((p*p^r).choose k : ZMod (p^3))^2 = 0 := by
  rw [← pow_succ' p r] at hk ⊢
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  apply (pow_dvd_pow p (by decide : 3 ≤ 2*2)).trans
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (deep hp hk h) 2

/-- Vandermonde upgrades the central binomial congruence to p³. -/
theorem center {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ((2*(p*p^r)).choose (p*p^r) : ZMod (p^3)) = ((2*p).choose p : ZMod (p^3)) := by
  rw [← Nat.sum_range_choose_sq, ← Nat.sum_range_choose_sq, Nat.cast_sum, Nat.cast_sum]
  apply scaled_sum hp
  · intro k hk h
    rw [Nat.cast_pow]
    exact off_square hp hk h
  intro i hi
  rw [Nat.cast_pow, Nat.cast_pow]
  by_cases h0 : i = 0
  · simp [h0]
  by_cases he : i = p
  · simp [he]
  have hd : p ∣ p.choose i := by
    simpa using hp.dvd_choose_pow (n := 1) h0 (by simpa using he)
  exact lift_square (choose_scaled hp r p i) hd


theorem scale_term {p : ℕ} (hp : p.Prime) (r i : ℕ) :
    ((p*p^r).choose (i*p^r) : ZMod (p^3))^2 *
    ((p*p^r+i*p^r).choose (i*p^r) : ZMod (p^3))^2 =
    (p.choose i : ZMod (p^3))^2 * ((p+i).choose i : ZMod (p^3))^2 := by
  by_cases h0 : i = 0
  · simp [h0]
  by_cases he : i = p
  · subst i
    simp only [Nat.choose_self, Nat.cast_one, one_pow, one_mul, ← two_mul]
    rw [center hp]
  have hd : p ∣ p.choose i := by
    simpa using hp.dvd_choose_pow (n := 1) h0 (by simpa using he)
  have heq :
      (((p*p^r).choose (i*p^r) * (p*p^r+i*p^r).choose (i*p^r) : ℕ) : ZMod (p^2)) =
      ((p.choose i * (p+i).choose i : ℕ) : ZMod (p^2)) := by
    simp only [Nat.cast_mul, ← add_mul, choose_scaled hp]
  simpa only [Nat.cast_mul, mul_pow] using lift_square heq (dvd_mul_of_dvd_left hd _)

theorem iter_pow {R : Type*} [Monoid R] {p : ℕ} {t : R} (ht : t^p = t) (r : ℕ) :
    t^(p^r) = t := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, ht]

theorem cubic_stability {p t : ℕ} (hp : p.Prime)
    (ht : (t : ZMod (p^3))^p = t) (r : ℕ) :
    ((((∑ j ∈ range ((p^(r+1))+1), C (((p^(r+1)).choose j ^ 2 * ((p^(r+1))+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).eval (t : ℤ) : ℤ) : ZMod (p^3)) =
      ∑ i ∈ range (p+1), (p.choose i : ZMod (p^3))^2 *
        ((p+i).choose i : ZMod (p^3))^2 * (t : ZMod (p^3))^i := by
  rw [pow_succ' p r]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Int.cast_pow]
  apply scaled_sum hp
  · intro k hk h
    rw [off_square hp hk h, zero_mul, zero_mul]
  · intro i _
    rw [scale_term hp r i, mul_comm i (p^r), pow_mul, iter_pow ht]

theorem sparse {p : ℕ} (hp : p.Prime) (s : ℕ) :
    ((∑ j ∈ range ((p^s)+1), C (((p^s).choose j ^ 2 * ((p^s)+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).map (Int.castRingHom (ZMod (p^2))) = 1 + C 4 * X^(p^s) := by
  have he := poly_scaled hp s 1
  rw [one_mul] at he
  have h : (∑ k ∈ range (p^s + 1),
      C ((((p^s).choose k)^2 * ((p^s+k).choose k)^2 : ℕ) : ZMod (p^2)) * X^k) =
      1 + C 4 * X^(p^s) := by
    rw [he]
    norm_num [Finset.sum_range_succ, Nat.choose, expand_X]
    rw [show expand (ZMod (p^2)) (p^s) 4 = 4 from map_natCast _ 4,
      show (C (4 : ZMod (p^2))) = 4 from map_natCast _ 4]
  simpa [Polynomial.map_sum] using h

theorem shape {p t : ℕ} (hp : p.Prime) (s : ℕ) (ht : 4 * (t : ZMod p) = -1) :
    (taylor (t : ℤ) ((∑ j ∈ range ((p^s)+1), C (((p^s).choose j ^ 2 * ((p^s)+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X]))).map (Int.castRingHom (ZMod p)) =
      C 4 * X^(taylor (t : ℤ) ((∑ j ∈ range ((p^s)+1), C (((p^s).choose j ^ 2 * ((p^s)+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X]))).natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hπ4 : π 4 = 4 := map_natCast π 4
  have hmap : ((∑ j ∈ range ((p^s)+1), C (((p^s).choose j ^ 2 * ((p^s)+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).map (Int.castRingHom (ZMod p)) = 1 + C 4 * X^(p^s) := by
    have h := congrArg (Polynomial.map π) (sparse hp s)
    rw [Polynomial.map_map, show π.comp (Int.castRingHom (ZMod (p^2))) =
      Int.castRingHom (ZMod p) from Subsingleton.elim _ _] at h
    simpa [hπ4] using h
  rw [map_taylor, hmap, natDegree_taylor, degree_F, map_add, taylor_one,
    taylor_mul, taylor_C, taylor_pow, taylor_X, add_pow_char_pow, ← C_pow]
  simp only [Int.coe_castRingHom, Int.cast_natCast, iter_pow (ZMod.pow_card _) s]
  rw [mul_add, ← C_mul, ht]
  simp

theorem shift_coeff {p t : ℕ} (hp : p.Prime) (s i : ℕ) (hi : 0 < i)
    (ht : t.Coprime p) (h4 : Nat.Coprime 4 p) :
    (p : ℤ)^2 ∣ (taylor (t : ℤ) ((∑ j ∈ range ((p^s)+1), C (((p^s).choose j ^ 2 * ((p^s)+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X]))).coeff i ↔ p^2 ∣ (p^s).choose i := by
  let φ := Int.castRingHom (ZMod (p^2))
  have hu : IsUnit (4 : ZMod (p^2)) := by
    simpa using (ZMod.isUnit_iff_coprime 4 (p^2)).mpr (h4.pow_right 2)
  have hv := (ZMod.isUnit_iff_coprime t (p^2)).mpr (ht.pow_right 2)
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  change φ _ = 0 ↔ _
  rw [← coeff_map, map_taylor, sparse hp s, map_add, taylor_one,
    taylor_mul, taylor_C, taylor_pow, taylor_X, coeff_add, coeff_C, if_neg hi.ne',
    zero_add, coeff_C_mul, coeff_X_add_C_pow]
  have hw : IsUnit (4 * φ (t : ℤ) ^ (p^s-i)) := by
    simpa [φ] using hu.mul (hv.pow (p^s-i))
  rw [← mul_assoc]
  exact ⟨fun h => hw.mul_right_inj.mp (by rw [h, mul_zero]), fun h => by rw [h, mul_zero]⟩

theorem smaller_degree {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ)
    (ht : 4 * (t : ZMod p) = -1)
    (hcube : ¬ (p : ℤ)^3 ∣ ((∑ j ∈ range ((p^(r+1))+1), C (((p^(r+1)).choose j ^ 2 * ((p^(r+1))+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).eval (t : ℤ))
    {g h : ℤ[X]} (he : (∑ j ∈ range ((p^(r+1))+1), C (((p^(r+1)).choose j ^ 2 * ((p^(r+1))+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X]) = g*h)
    (hg : 0 < g.natDegree) (ho : g.natDegree ≤ h.natDegree) :
    g.natDegree = p^r := by
  let : Fact p.Prime := ⟨hp⟩
  have hn4 : (4 : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at ht
  have hnt : (t : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at ht
  have h4 : Nat.Coprime 4 p := by
    apply (ZMod.isUnit_iff_coprime ..).mp
    simpa using isUnit_iff_ne_zero.mpr hn4
  have htc := (ZMod.isUnit_iff_coprime ..).mp (isUnit_iff_ne_zero.mpr hnt)
  have hedeg := degree_F (p^(r+1))
  rw [he, natDegree_mul (ne_zero_of_natDegree_gt hg)
    (ne_zero_of_natDegree_gt (lt_of_lt_of_le hg ho))] at hedeg
  have hm := pow_pos hp.pos r
  have hn : 5 * p^r ≤ p^(r+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hp5
  have hle : p^r ≤ p^(r+1) := by omega
  have hs := shape hp (r+1) ht
  rw [he, taylor_mul] at hs
  rw [← natDegree_taylor g (t : ℤ)]
  apply primary hp _ (taylor (t : ℤ) h) (by rwa [natDegree_taylor])
    (by rw [natDegree_taylor]; omega) hn4 hs
  · rw [← taylor_mul, ← he, taylor_coeff_zero]
    exact hcube
  · intro i hi hlt
    rw [← taylor_mul, ← he, shift_coeff hp _ _ hi htc h4]
    exact deep hp (by omega) (Nat.not_dvd_of_pos_of_lt hi hlt)
  · rw [← taylor_mul, ← he, shift_coeff hp _ _ hm htc h4]
    rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hle).ne',
      Nat.factorization_choose_prime_pow hp hle hm.ne', Nat.factorization_pow_self hp]
    omega

/-- A short prime interval and one evaluation modulo p³ suffice. -/
theorem criterion {p t q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ)
    (ht : 4 * (t : ZMod p) = -1)
    (hcube : ¬ (p : ℤ)^3 ∣ ((∑ j ∈ range ((p^(r+1))+1), C (((p^(r+1)).choose j ^ 2 * ((p^(r+1))+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])).eval (t : ℤ))
    (hq : q.Prime) (hlo : p^(r+1) < q) (hhi : q ≤ p^(r+1) + p^r) :
    Irreducible (aperyPoly (p^(r+1))) := by
  have hn := pow_pos hp.pos (r+1)
  have hb : 5 * p^r ≤ p^(r+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hp5
  have hdeg := degree_F (p^(r+1))
  have hprim := prim_F (p^(r+1))
  have pos {g : ℤ[X]} (hd : g ∣ (∑ j ∈ range ((p^(r+1))+1), C (((p^(r+1)).choose j ^ 2 * ((p^(r+1))+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X])) (hu : ¬ IsUnit g) : 0 < g.natDegree := by
    by_contra! h
    obtain ⟨b,he⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [← he] at hd hu
    exact hu (IsUnit.map _ ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) b hd))
  have rule (g h : ℤ[X]) (he : (∑ j ∈ range ((p^(r+1))+1), C (((p^(r+1)).choose j ^ 2 * ((p^(r+1))+j).choose j ^ 2 : ℕ) : ℤ) * X^j : ℤ[X]) = g*h)
      (hg : 0 < g.natDegree) (ho : g.natDegree ≤ h.natDegree) : False := by
    have hm := smaller_degree hp hp5 r ht hcube he hg ho
    have hsum := hdeg
    rw [he, natDegree_mul (ne_zero_of_natDegree_gt hg)
      (ne_zero_of_natDegree_gt (lt_of_lt_of_le hg ho))] at hsum
    apply secondary (d := q-p^(r+1)-1) hq g h
    · rw [← he, const_F]
    · rw [← he]; exact tail_F hq hlo
    · rw [← he]; exact top_F hq hlo
    · omega
    · omega
  rw [← rat_F, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  refine ⟨not_isUnit_of_natDegree_pos _ (by omega), ?_⟩
  intro g h he
  by_contra! hu
  rcases le_total g.natDegree h.natDegree with ho | ho
  · exact rule g h he (pos (he ▸ dvd_mul_right g h) hu.1) ho
  · exact rule h g (he.trans (mul_comm _ _)) (pos (he ▸ dvd_mul_left h g) hu.2) ho


theorem conditional (h1 : H1) (r : ℕ)
    (hq : ∃ q : ℕ, q.Prime ∧ 1093^(r+1) < q ∧ q ≤ 1093^(r+1) + 1093^r) :
    Irreducible (aperyPoly (1093^(r+1))) := by
  obtain ⟨q,hq,hl,hu⟩ := hq
  have hp : Nat.Prime 1093 := by norm_num
  have ht : 1270210549 ^ 1093 % (1093^3) = 1270210549 := by decide +kernel
  have he : ((1270210549 : ℕ) : ZMod (1093^3))^1093 = (1270210549 : ℕ) := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ht]
  apply criterion (t := 1270210549) hp (by decide) r (by decide +kernel) _ hq hl hu
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, cubic_stability hp he r]
  exact h1

theorem sqMod_eq (q b j : ℕ) : (Nat.rec (motive := fun _ => ℕ) (b % q) (fun _ x => x^2 % q) j) = b^(2^j) % q := by
  induction j with
  | zero => simp
  | succ j ih =>
    change (Nat.rec (motive := fun _ => ℕ) (b % q) (fun _ x => x^2 % q) j)^2 % q = _
    rw [ih, ← Nat.pow_mod, pow_succ 2 j, pow_mul]

/-- A Proth certificate. The witness b already absorbs the odd part k of q-1. -/
theorem proth {q k j b : ℕ} (he : q = k*2^(j+1)+1) (hk : 0 < k) (hle : k < 2^(j+1))
    (hcert : (Nat.rec (motive := fun _ => ℕ) (b % q) (fun _ x => x^2 % q) j) = q-1) : q.Prime := by
  have hq : 1 < q := by
    rw [he]
    have : 0 < k*2^(j+1) := by positivity
    omega
  by_contra hn
  let d := q.minFac
  have hd : d.Prime := Nat.minFac_prime hq.ne'
  have hdd : d ∣ q := Nat.minFac_dvd _
  have hs : d^2 ≤ q := Nat.minFac_sq_le_self (by omega) hn
  have hodd : ¬ 2 ∣ q := by rw [he, pow_succ, ← mul_assoc]; omega
  have hd2 : 2 < d := by
    have := hd.two_le
    by_contra! h
    exact hodd ((show d = 2 by omega) ▸ hdd)
  let : Fact d.Prime := ⟨hd⟩
  have heq : b^(2^j) ≡ q-1 [MOD q] := by
    rw [Nat.ModEq, ← sqMod_eq, Nat.mod_eq_of_lt (by omega : q-1 < q)]
    exact hcert
  have hz : (q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hdd
  have hm : (b : ZMod d)^(2^j) = -1 := by
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr (heq.of_dvd hdd)
    rw [Nat.cast_pow, Nat.cast_sub (by omega), hz, Nat.cast_one, zero_sub] at h
    exact h
  have hb : (b : ZMod d) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hm
    exact neg_ne_zero.mpr one_ne_zero hm.symm
  have ho : orderOf (b : ZMod d) ∣ 2^(j+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, pow_mul, hm]
    norm_num
  obtain ⟨l,hl,hol⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho
  have hl' : l = j+1 := by
    by_contra hne
    obtain ⟨c,hc⟩ := pow_dvd_pow 2 (show l ≤ j by omega)
    rw [← hol] at hc
    rw [hc, pow_mul, pow_orderOf_eq_one, one_pow] at hm
    have hdv : d ∣ 2 := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast
      linear_combination hm
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hd2) hdv
  have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb)
  rw [hol, hl'] at hdvd
  have hdgt : 2^(j+1) ≤ d-1 := Nat.le_of_dvd (by omega) hdvd
  have hlt : k*2^(j+1) < 2^(j+1) * 2^(j+1) := Nat.mul_lt_mul_of_pos_right hle (by positivity)
  have he' : (2^(j+1))^2 < d^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  rw [pow_two (2^(j+1))] at he'
  omega


theorem witness (p r k j b : ℕ)
    (h : let q := k*2^(j+1)+1
         0 < k ∧ k < 2^(j+1) ∧ (Nat.rec (motive := fun _ => ℕ) (b % q) (fun _ x => x^2 % q) j) = q-1 ∧ p^(r+1) < q ∧ q ≤ p^(r+1) + p^r) :
    ∃ q : ℕ, q.Prime ∧ p^(r+1) < q ∧ q ≤ p^(r+1)+p^r := by
  dsimp only at h
  exact ⟨_, proth (k := k) (j := j) rfl h.1 h.2.1 h.2.2.1, h.2.2.2⟩

set_option maxRecDepth 8000 in
private theorem cert_4 (h1 : H1) : Irreducible (aperyPoly (1093^4)) :=
  conditional h1 3 (witness 1093 3 10637 26 1171857713507 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_5 (h1 : H1) : Irreducible (aperyPoly (1093^5)) :=
  conditional h1 4 (witness 1093 4 22705 35 283293894608809 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_6 (h1 : H1) : Irreducible (aperyPoly (1093^6)) :=
  conditional h1 5 (witness 1093 5 24243 45 1042670989099634049 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_7 (h1 : H1) : Irreducible (aperyPoly (1093^7)) :=
  conditional h1 6 (witness 1093 6 25875 55 1757377767288457333972 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_8 (h1 : H1) : Irreducible (aperyPoly (1093^8)) :=
  conditional h1 7 (witness 1093 7 110433 63 1015492306327990994673953 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_9 (h1 : H1) : Irreducible (aperyPoly (1093^9)) :=
  conditional h1 8 (witness 1093 8 7369 77 1569738405566971614161957967 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_10 (h1 : H1) : Irreducible (aperyPoly (1093^10)) :=
  conditional h1 9 (witness 1093 9 62951 84 2048152619196675414239611446524 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_11 (h1 : H1) : Irreducible (aperyPoly (1093^11)) :=
  conditional h1 10 (witness 1093 10 33597 95 1665657636949604597545126781289127 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_12 (h1 : H1) : Irreducible (aperyPoly (1093^12)) :=
  conditional h1 11 (witness 1093 11 35845 105 2438927449276888890725017252349518583 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_13 (h1 : H1) : Irreducible (aperyPoly (1093^13)) :=
  conditional h1 12 (witness 1093 12 76545 114 874512790353932550587495566342560368557 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_14 (h1 : H1) : Irreducible (aperyPoly (1093^14)) :=
  conditional h1 13 (witness 1093 13 163311 123 654355480438362067887284336490367979568312 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_15 (h1 : H1) : Irreducible (aperyPoly (1093^15)) :=
  conditional h1 14 (witness 1093 14 348639 132 3143153264380999730877751664863189673104354500 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_16 (h1 : H1) : Irreducible (aperyPoly (1093^16)) :=
  conditional h1 15 (witness 1093 15 93081 144 628307108547004531490938941647951387274797734252 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_17 (h1 : H1) : Irreducible (aperyPoly (1093^17)) :=
  conditional h1 16 (witness 1093 16 198609 153 2916094327762712313267036697117319680386121574882245 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_18 (h1 : H1) : Irreducible (aperyPoly (1093^18)) :=
  conditional h1 17 (witness 1093 17 6629 168 3284266127414068659634277757103409640636726153050455199 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_19 (h1 : H1) : Irreducible (aperyPoly (1093^19)) :=
  conditional h1 18 (witness 1093 18 113171 174 1868275161456853356089228254263460470350771757422750701544 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_20 (h1 : H1) : Irreducible (aperyPoly (1093^20)) :=
  conditional h1 19 (witness 1093 19 7553 188 4591473679906850538202672704699056138822049839959227606175573 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_21 (h1 : H1) : Irreducible (aperyPoly (1093^21)) :=
  conditional h1 20 (witness 1093 20 128979 194 364097084281316583220981523328677602795016491846928837964946061 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_22 (h1 : H1) : Irreducible (aperyPoly (1093^22)) :=
  conditional h1 21 (witness 1093 21 275191 203 732671208874535715370320407282218998449799946463862629053572070615 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_23 (h1 : H1) : Irreducible (aperyPoly (1093^23)) :=
  conditional h1 22 (witness 1093 22 36729 216 5728014316571423193139549346429124364602945769887831371507855606504954 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_24 (h1 : H1) : Irreducible (aperyPoly (1093^24)) :=
  conditional h1 23 (witness 1093 23 313503 223 4079969991111513645294428788071881894042292624809225256195140534086299053 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_25 (h1 : H1) : Irreducible (aperyPoly (1093^25)) :=
  conditional h1 24 (witness 1093 24 167385 234 6070229568291483257625004074386700469814341926428405974328466072024930628935 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_26 (h1 : H1) : Irreducible (aperyPoly (1093^26)) :=
  conditional h1 25 (witness 1093 25 178593 244 3522243601612278285306130623641377209567052741191603332545710385852917166466368 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_27 (h1 : H1) : Irreducible (aperyPoly (1093^27)) :=
  conditional h1 26 (witness 1093 26 11921 258 9137290740339951305794412874508313968797981348923854379694500649865813247361814970 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_28 (h1 : H1) : Irreducible (aperyPoly (1093^28)) :=
  conditional h1 27 (witness 1093 27 813815 262 7616525105385509023402270302432717464947010367404705403349222837208784900499907584046 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_29 (h1 : H1) : Irreducible (aperyPoly (1093^29)) :=
  conditional h1 28 (witness 1093 28 217277 274 9704907446248595603058509667070324562445573820076286916239003531164342013582672891926415 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_30 (h1 : H1) : Irreducible (aperyPoly (1093^30)) :=
  conditional h1 29 (witness 1093 29 28975 287 4463494069673510046471885235389484385119395101424229778488724003018219677487814686594507128 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_31 (h1 : H1) : Irreducible (aperyPoly (1093^31)) :=
  conditional h1 30 (witness 1093 30 123721 295 9537748414904853096707297032459318915651280175002776945651815864554205995572823454269331886306 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_32 (h1 : H1) : Irreducible (aperyPoly (1093^32)) :=
  conditional h1 31 (witness 1093 31 264093 304 11710035063070505219218235106590259640873373571721695076707003631046293740283152459918161396737521 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_33 (h1 : H1) : Irreducible (aperyPoly (1093^33)) :=
  conditional h1 32 (witness 1093 32 282035 314 11353389515836386161841898715427556305454507989757751911827116166928786758058581045755245523460322450 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_34 (h1 : H1) : Irreducible (aperyPoly (1093^34)) :=
  conditional h1 33 (witness 1093 33 300861 324 17381865175468627639687105046866162578057324773221541611102900114689716556526948187417436341101476186760 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_35 (h1 : H1) : Irreducible (aperyPoly (1093^35)) :=
  conditional h1 34 (witness 1093 34 80309 336 7868029560029409855413507647648957590624413214377868115818884354005136835501683189947478282564170183609822 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_36 (h1 : H1) : Irreducible (aperyPoly (1093^36)) :=
  conditional h1 35 (witness 1093 35 685693 343 14747835821220127594429293844337374765580006468318536484533871985450376575991268686053262880841530472033948451 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_37 (h1 : H1) : Irreducible (aperyPoly (1093^37)) :=
  conditional h1 36 (witness 1093 36 11443 359 17257175778670034569348462945997278043917983326153482122986206394656514299407542495140670325239732242768866077557 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_38 (h1 : H1) : Irreducible (aperyPoly (1093^38)) :=
  conditional h1 37 (witness 1093 37 48853 367 17787960575479084410069431932470088173276441816043378657358008669388547080864951814388618896730276639825562475449180 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_39 (h1 : H1) : Irreducible (aperyPoly (1093^39)) :=
  conditional h1 38 (witness 1093 38 52119 377 16363073141502336279561794506503537844547161177145890933671295387240518873316338435452336870785014779020576272114298458 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_40 (h1 : H1) : Irreducible (aperyPoly (1093^40)) :=
  conditional h1 39 (witness 1093 39 222495 385 24828956620455028920928950699159604568294670572501612185930283967851787932100022624792784995918250983115908962641907047961 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_41 (h1 : H1) : Irreducible (aperyPoly (1093^41)) :=
  conditional h1 40 (witness 1093 40 474975 394 22866944703860278343744472003153739346582106160951768501657760849859624472947967250248921545335732887442702289490829711732094 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_42 (h1 : H1) : Irreducible (aperyPoly (1093^42)) :=
  conditional h1 41 (witness 1093 41 63417 407 10644307715973450754266178863583620972430020489610650405940465503869212213558851928472968339386728258583017897356524765031213106 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_43 (h1 : H1) : Irreducible (aperyPoly (1093^43)) :=
  conditional h1 42 (witness 1093 42 270633 415 476988658590418280247354370728725885452150846924772279393862058529924035244621343476435499100027953691096751906429875319984127085 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_44 (h1 : H1) : Irreducible (aperyPoly (1093^44)) :=
  conditional h1 43 (witness 1093 43 72235 427 10971543758773167176910452096545132893316655075839060271339552014369415086691237662813010672500912442146421093068393994618916318018059 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_45 (h1 : H1) : Irreducible (aperyPoly (1093^45)) :=
  conditional h1 44 (witness 1093 44 154109 436 40132220158175388857898570189889598775060700838729929973698860124006512678790218295580810859678262728284640367208654684769217680190600057 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_46 (h1 : H1) : Irreducible (aperyPoly (1093^46)) :=
  conditional h1 45 (witness 1093 45 164565 446 55752739976997555375452992460655256660173751871814782296489181229933991316868753321000355925125448863419740824816097881725290049411285518132 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_47 (h1 : H1) : Irreducible (aperyPoly (1093^47)) :=
  conditional h1 46 (witness 1093 46 2745 462 14931816634922317681141888394457718655765173708059581246250201454009312183064940668177101052477051867770102864966622765807089830571692212602607 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_48 (h1 : H1) : Irreducible (aperyPoly (1093^48)) :=
  conditional h1 47 (witness 1093 47 93723 467 64750082029948870574241733707725888429463244227464560712921685158637150119552925385613671627720623733471908523399527684870716902764020288998871419 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_49 (h1 : H1) : Irreducible (aperyPoly (1093^49)) :=
  conditional h1 48 (witness 1093 48 50049 478 75107670825550127595394509518728502267422922263323678859891557790689713615703643393262608681263888705439104760818164579779916172774501710262884495150 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_50 (h1 : H1) : Irreducible (aperyPoly (1093^50)) :=
  conditional h1 49 (witness 1093 49 427047 485 40431242165758154735905302361143756286211204100502311416257826873190770997236535937505417645151569824926763080028592364939220413810899077517506012160417 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_51 (h1 : H1) : Irreducible (aperyPoly (1093^51)) :=
  conditional h1 50 (witness 1093 50 455907 495 60481594199424900887860014581339771125077095029334333939337437591714275813001825887173487459256977683022908127618011478754169271449108692197847362224752094 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_52 (h1 : H1) : Irreducible (aperyPoly (1093^52)) :=
  conditional h1 51 (witness 1093 51 486643 505 6549909695501931566201996072576430431827644487509645986155509242068403905729015138599551855072515275432069350797381940436403586355343072058449270438960892731 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_53 (h1 : H1) : Irreducible (aperyPoly (1093^53)) :=
  conditional h1 52 (witness 1093 52 519537 515 68629439605877211766638792607569163287673042628155056171578515760381813101284281150111082248950392841828837915143573093746049922827437816312892780247641611410402 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_54 (h1 : H1) : Irreducible (aperyPoly (1093^54)) :=
  conditional h1 53 (witness 1093 53 277187 526 66755903770524270457078807833017506254748278705423387721385452033538442122738383189202004315666990966519324600346102957996278756791742557922934019571735289866625835 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_55 (h1 : H1) : Irreducible (aperyPoly (1093^55)) :=
  conditional h1 54 (witness 1093 54 148029 537 82340344065018707153168167831474672869326461677713460934227047286096737183416400880253828255637518374150796241706546613921465318823200000095133121635217580525975711447 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_56 (h1 : H1) : Irreducible (aperyPoly (1093^56)) :=
  conditional h1 55 (witness 1093 55 631519 545 35689604292128130536365511693241754042948701261869139413078355105930060230574382350846056501065854384373317358883629556185339338066783380425118762510237982050063320111563 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_57 (h1 : H1) : Irreducible (aperyPoly (1093^57)) :=
  conditional h1 56 (witness 1093 56 10533 561 38450019585248358415959404702380922823028799514827280664104483559941777616014330865921713230491753964845818183772079631614051544798538584789879692212841174043060399078402069 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_58 (h1 : H1) : Irreducible (aperyPoly (1093^58)) :=
  conditional h1 57 (witness 1093 57 719715 565 120351715950008119172346768726227630599637637724289585160244932780494046134751106509736892723179098002674539907338503377352488547387463946292241946419781988723847910552978382601 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_59 (h1 : H1) : Irreducible (aperyPoly (1093^59)) :=
  conditional h1 58 (witness 1093 58 384179 576 9965876729683514559035405874002964964036216180158906959256231876152258772438657775478387807276011180156317375400811667709873308886211708546690036564101357350585199309548314169410 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_60 (h1 : H1) : Irreducible (aperyPoly (1093^60)) :=
  conditional h1 59 (witness 1093 59 819853 585 97690193811909339093316189265905337537323123270685968865861086507020470348562513471912609242686500550118925617435622646223734292984990595332846717901554178254787706671356321124666511 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_61 (h1 : H1) : Irreducible (aperyPoly (1093^61)) :=
  conditional h1 60 (witness 1093 60 54681 599 2987490707094837733153802512496685175138448521966723319466931736006843427317232336808491914393180467000847355023080897694564743650216640593368675200598369650680412988966183947428954376 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_62 (h1 : H1) : Irreducible (aperyPoly (1093^62)) :=
  conditional h1 61 (witness 1093 61 934167 605 54844544081022321510473901653594434784709604092255495960219682025683997928787909070893766481325272567575276917796091016715951623335175490548774358169187780469900686863611853149088931714015 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_63 (h1 : H1) : Irreducible (aperyPoly (1093^63)) :=
  conditional h1 62 (witness 1093 62 62335 619 222479696289007508684337588449947126414259916064878006249922415998864470604491037732379074383016470387226630029149488305142035741095477906088430773577971214637520840983285882137083859854796719 (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem cert_64 (h1 : H1) : Irreducible (aperyPoly (1093^64)) :=
  conditional h1 63 (witness 1093 63 66543 629 141451641455679483679328587013242745033997355260624389768671840851907257040735234431304601733418640047689394408434295675927721696309909533247162479180713342144633010871176479072277334544581239880 (by decide +kernel))


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a005259_R2_H2_R1.H1 := by
  intro h1 h2 r
  by_cases hr : r < 64
  · interval_cases r
    · simpa only [zero_add, pow_one] using base1093
    · apply conditional h1 1
      exact ⟨1194659, by norm_num, by decide +kernel, by decide +kernel⟩
    · apply conditional h1 2
      exact ⟨1305751367, by norm_num, by decide +kernel, by decide +kernel⟩
    · exact cert_4 h1
    · exact cert_5 h1
    · exact cert_6 h1
    · exact cert_7 h1
    · exact cert_8 h1
    · exact cert_9 h1
    · exact cert_10 h1
    · exact cert_11 h1
    · exact cert_12 h1
    · exact cert_13 h1
    · exact cert_14 h1
    · exact cert_15 h1
    · exact cert_16 h1
    · exact cert_17 h1
    · exact cert_18 h1
    · exact cert_19 h1
    · exact cert_20 h1
    · exact cert_21 h1
    · exact cert_22 h1
    · exact cert_23 h1
    · exact cert_24 h1
    · exact cert_25 h1
    · exact cert_26 h1
    · exact cert_27 h1
    · exact cert_28 h1
    · exact cert_29 h1
    · exact cert_30 h1
    · exact cert_31 h1
    · exact cert_32 h1
    · exact cert_33 h1
    · exact cert_34 h1
    · exact cert_35 h1
    · exact cert_36 h1
    · exact cert_37 h1
    · exact cert_38 h1
    · exact cert_39 h1
    · exact cert_40 h1
    · exact cert_41 h1
    · exact cert_42 h1
    · exact cert_43 h1
    · exact cert_44 h1
    · exact cert_45 h1
    · exact cert_46 h1
    · exact cert_47 h1
    · exact cert_48 h1
    · exact cert_49 h1
    · exact cert_50 h1
    · exact cert_51 h1
    · exact cert_52 h1
    · exact cert_53 h1
    · exact cert_54 h1
    · exact cert_55 h1
    · exact cert_56 h1
    · exact cert_57 h1
    · exact cert_58 h1
    · exact cert_59 h1
    · exact cert_60 h1
    · exact cert_61 h1
    · exact cert_62 h1
    · exact cert_63 h1
    · exact cert_64 h1
  exact conditional h1 r (h2 r (by omega))

end OMA.R_oeis_a005259_R2_H2_R1_H1_R1
