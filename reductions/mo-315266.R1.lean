import OMAStatements.S_mo_315266
import Mathlib

/-!
First reduction of MathOverflow 315266 (rational cuspidal divisor classes of `J_0(N)`).

`H1` (published: Manin, Parabolic points and zeta functions of modular curves, 1972,
Cor. 3.6; Drinfeld 1973) is Manin--Drinfeld finiteness: every degree-zero cuspidal divisor
has a nonzero principal multiple.  `H2` is the open bad-primary case: if the class of `D`
is fixed by `(Z/N)^x` and killed by some `n > 0` whose prime factors all divide `phi(N)`,
then `D` is congruent modulo principal divisors to a divisor fixed by `(Z/N)^x` of the
same degree.  They give the target by writing `n = a b` (`a` supported on primes dividing
`phi(N)`, `gcd(b, phi(N)) = 1`): Bezout gives `D = (v b) D + (u a) D`; `H2` handles
`(v b) D`, and the averaging step proved in this file, `R = x * sum_g (g D)` with
`x phi(N) = 1 mod b`, handles `(u a) D`.  Also proved: principal divisors form a subgroup.
-/

namespace OMA.R_mo_315266_R1

open OMA.S_mo_315266
open Filter
open scoped UpperHalfPlane Topology

/-- Manin--Drinfeld finiteness: every degree-zero cuspidal divisor has a nonzero principal
multiple. -/
def H1 : Prop :=
  ∀ (N : ℕ+) (D : CuspDivisor N),
    D.sum (fun _ m => m) = 0 →
    ∃ n : ℕ, 0 < n ∧ IsCuspidalPrincipal N (n • D)

/-- The open bad-primary case: `n D` principal with every prime factor of `n` dividing
`phi(N)`, the order of `(Z/N)^x`. -/
def H2 : Prop :=
  ∀ (N : ℕ+) (D : CuspDivisor N),
    D.sum (fun _ m => m) = 0 →
    (∀ u : (ZMod (N : ℕ))ˣ, IsCuspidalPrincipal N (conjugateDivisor N u D - D)) →
    (∃ n : ℕ, 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.totient (N : ℕ)) ∧
      IsCuspidalPrincipal N (n • D)) →
    ∃ R : CuspDivisor N,
      R.sum (fun _ m => m) = 0 ∧
      (∀ u : (ZMod (N : ℕ))ˣ, conjugateDivisor N u R = R) ∧
      IsCuspidalPrincipal N (D - R)

/-! ### Principal divisors form a subgroup -/

lemma principal_zero (N : ℕ+) : IsCuspidalPrincipal N 0 := by
  refine ⟨fun _ => (1 : ℂ), differentiableOn_const 1, fun z => one_ne_zero,
    fun γ z => rfl, fun p γ _ => ⟨1, one_ne_zero, ?_⟩⟩
  have h : (fun z : ℍ => (fun _ : ℂ => (1 : ℂ)) ((γ • z : ℍ) : ℂ) *
      Function.Periodic.qParam (cuspWidth N p.1 : ℝ) (z : ℂ) ^
        (-((0 : CuspDivisor N) p))) = fun _ : ℍ => (1 : ℂ) := by
    funext z
    simp
  rw [h]
  exact tendsto_const_nhds

lemma principal_add {N : ℕ+} {D₁ D₂ : CuspDivisor N}
    (h₁ : IsCuspidalPrincipal N D₁) (h₂ : IsCuspidalPrincipal N D₂) :
    IsCuspidalPrincipal N (D₁ + D₂) := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h₁
  obtain ⟨g, g1, g2, g3, g4⟩ := h₂
  refine ⟨fun z => f z * g z, f1.mul g1, fun z => mul_ne_zero (f2 z) (g2 z),
    fun γ z => ?_, fun p γ hrep => ?_⟩
  · simp only [f3 γ z, g3 γ z]
  · obtain ⟨b₁, hb₁, hl₁⟩ := f4 p γ hrep
    obtain ⟨b₂, hb₂, hl₂⟩ := g4 p γ hrep
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    refine Tendsto.congr (fun z => ?_) (hl₁.mul hl₂)
    have hq : Function.Periodic.qParam (cuspWidth N p.1 : ℝ) (z : ℂ) ≠ 0 :=
      Function.Periodic.qParam_ne_zero _
    have hexp : -((D₁ + D₂) p) = -(D₁ p) + -(D₂ p) := by
      rw [Finsupp.add_apply]; ring
    rw [hexp, zpow_add₀ hq]
    ring

lemma principal_neg {N : ℕ+} {D : CuspDivisor N} (h : IsCuspidalPrincipal N D) :
    IsCuspidalPrincipal N (-D) := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h
  refine ⟨fun z => (f z)⁻¹, ?_, ?_, ?_, ?_⟩
  · exact DifferentiableOn.inv f1 (fun z hz => f2 ⟨z, hz⟩)
  · intro z
    exact inv_ne_zero (f2 z)
  · intro γ z
    simp only [f3 γ z]
  · intro p γ hrep
    obtain ⟨b, hb, hl⟩ := f4 p γ hrep
    refine ⟨b⁻¹, inv_ne_zero hb, ?_⟩
    refine Tendsto.congr (fun z => ?_) (hl.inv₀ hb)
    simp only [Finsupp.neg_apply, neg_neg, mul_inv, zpow_neg, inv_inv]

lemma principal_sub {N : ℕ+} {D₁ D₂ : CuspDivisor N}
    (h₁ : IsCuspidalPrincipal N D₁) (h₂ : IsCuspidalPrincipal N D₂) :
    IsCuspidalPrincipal N (D₁ - D₂) := by
  have h := principal_add h₁ (principal_neg h₂)
  rwa [sub_eq_add_neg]

lemma principal_nsmul {N : ℕ+} {D : CuspDivisor N} (h : IsCuspidalPrincipal N D) (n : ℕ) :
    IsCuspidalPrincipal N (n • D) := by
  induction n with
  | zero => simpa using principal_zero N
  | succ n ih =>
    rw [succ_nsmul']
    exact principal_add h ih

lemma principal_zsmul {N : ℕ+} {D : CuspDivisor N} (h : IsCuspidalPrincipal N D) (k : ℤ) :
    IsCuspidalPrincipal N (k • D) := by
  rcases le_total 0 k with hk | hk
  · have hk' : k = ((k.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hk]
    rw [hk', natCast_zsmul]
    exact principal_nsmul h k.toNat
  · have hk' : k = -(((-k).toNat : ℕ) : ℤ) := by
      have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega)
      omega
    rw [hk', neg_zsmul, natCast_zsmul]
    exact principal_neg (principal_nsmul h (-k).toNat)

lemma principal_finset_sum {N : ℕ+} {ι : Type*} (s : Finset ι) (E : ι → CuspDivisor N)
    (h : ∀ i ∈ s, IsCuspidalPrincipal N (E i)) :
    IsCuspidalPrincipal N (∑ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using principal_zero N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact principal_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Conjugation by `(Z/N)^x` -/

lemma conjugateCusp_one (N : ℕ+) (p : Cusp N) : conjugateCusp N 1 p = p := by
  obtain ⟨d, x⟩ := p
  refine Sigma.ext rfl (heq_of_eq ?_)
  show (ZMod.unitsMap _ (1 : (ZMod (N : ℕ))ˣ))⁻¹ * x = x
  simp

lemma conjugateCusp_mul (N : ℕ+) (u v : (ZMod (N : ℕ))ˣ) (p : Cusp N) :
    conjugateCusp N u (conjugateCusp N v p) = conjugateCusp N (u * v) p := by
  obtain ⟨d, x⟩ := p
  let hd : cuspModulus N d ∣ (N : ℕ) :=
    dvd_trans (Nat.gcd_dvd_left d.val ((N : ℕ) / d.val)) d.property
  refine Sigma.ext rfl (heq_of_eq ?_)
  show (ZMod.unitsMap hd u)⁻¹ * ((ZMod.unitsMap hd v)⁻¹ * x) =
    (ZMod.unitsMap hd (u * v))⁻¹ * x
  rw [map_mul, mul_inv_rev]
  ac_rfl

lemma conjugateCusp_injective (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) :
    Function.Injective (conjugateCusp N u) := by
  intro p q h
  have h1 := congrArg (conjugateCusp N u⁻¹) h
  simpa [conjugateCusp_mul, conjugateCusp_one] using h1

lemma conjugateDivisor_add (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) (D₁ D₂ : CuspDivisor N) :
    conjugateDivisor N u (D₁ + D₂) =
      conjugateDivisor N u D₁ + conjugateDivisor N u D₂ :=
  Finsupp.mapDomain_add

lemma conjugateDivisor_neg (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) (D : CuspDivisor N) :
    conjugateDivisor N u (-D) = -conjugateDivisor N u D :=
  map_neg (Finsupp.mapDomain.addMonoidHom (conjugateCusp N u)) D

lemma conjugateDivisor_zsmul (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) (k : ℤ) (D : CuspDivisor N) :
    conjugateDivisor N u (k • D) = k • conjugateDivisor N u D :=
  map_zsmul (Finsupp.mapDomain.addMonoidHom (conjugateCusp N u)) k D

lemma conjugateDivisor_sum (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) {ι : Type*} (s : Finset ι)
    (E : ι → CuspDivisor N) :
    conjugateDivisor N u (∑ i ∈ s, E i) = ∑ i ∈ s, conjugateDivisor N u (E i) :=
  map_sum (Finsupp.mapDomain.addMonoidHom (conjugateCusp N u)) E s

lemma conjugateDivisor_mul (N : ℕ+) (u v : (ZMod (N : ℕ))ˣ) (D : CuspDivisor N) :
    conjugateDivisor N u (conjugateDivisor N v D) = conjugateDivisor N (u * v) D := by
  simp only [conjugateDivisor]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr (fun p _ => conjugateCusp_mul N u v p)

lemma conjugateDivisor_one (N : ℕ+) (D : CuspDivisor N) :
    conjugateDivisor N 1 D = D := by
  simp only [conjugateDivisor]
  have h : conjugateCusp N 1 = id := funext (conjugateCusp_one N)
  rw [h, Finsupp.mapDomain_id]

/-! ### The degree functional -/

lemma deg_add (N : ℕ+) (D₁ D₂ : CuspDivisor N) :
    (D₁ + D₂).sum (fun _ m => m) = D₁.sum (fun _ m => m) + D₂.sum (fun _ m => m) := by
  let dg : CuspDivisor N →+ ℤ := Finsupp.liftAddHom (fun _ : Cusp N => AddMonoidHom.id ℤ)
  change dg (D₁ + D₂) = dg D₁ + dg D₂
  exact map_add dg D₁ D₂

lemma deg_zsmul (N : ℕ+) (k : ℤ) (D : CuspDivisor N) :
    (k • D).sum (fun _ m => m) = k * D.sum (fun _ m => m) := by
  let dg : CuspDivisor N →+ ℤ := Finsupp.liftAddHom (fun _ : Cusp N => AddMonoidHom.id ℤ)
  change dg (k • D) = k * dg D
  exact map_zsmul dg k D

lemma deg_finset_sum (N : ℕ+) {ι : Type*} (s : Finset ι) (E : ι → CuspDivisor N) :
    (∑ i ∈ s, E i).sum (fun _ m => m) = ∑ i ∈ s, (E i).sum (fun _ m => m) := by
  let dg : CuspDivisor N →+ ℤ := Finsupp.liftAddHom (fun _ : Cusp N => AddMonoidHom.id ℤ)
  change dg (∑ i ∈ s, E i) = ∑ i ∈ s, dg (E i)
  exact map_sum dg E s

lemma deg_conj (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) (D : CuspDivisor N) :
    (conjugateDivisor N u D).sum (fun _ m => m) = D.sum (fun _ m => m) :=
  Finsupp.sum_mapDomain_index_addMonoidHom (fun _ : Cusp N => AddMonoidHom.id ℤ)

/-! ### The averaging (central idempotent) step -/

lemma conjugateDivisor_sum_univ (N : ℕ+) (u : (ZMod (N : ℕ))ˣ) (D : CuspDivisor N) :
    conjugateDivisor N u (∑ g : (ZMod (N : ℕ))ˣ, conjugateDivisor N g D) =
      ∑ g : (ZMod (N : ℕ))ˣ, conjugateDivisor N g D := by
  rw [conjugateDivisor_sum]
  simp only [conjugateDivisor_mul]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun g => conjugateDivisor N g D)

lemma nsmul_totient_eq_sum (N : ℕ+) (D : CuspDivisor N) :
    Nat.totient (N : ℕ) • D = ∑ g : (ZMod (N : ℕ))ˣ, D := by
  haveI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  rw [← ZMod.card_units_eq_totient (N : ℕ), ← Finset.card_univ, ← Finset.sum_const]

lemma averaging (N : ℕ+) (D : CuspDivisor N)
    (hdeg : D.sum (fun _ m => m) = 0)
    (hfix : ∀ u : (ZMod (N : ℕ))ˣ, IsCuspidalPrincipal N (conjugateDivisor N u D - D))
    (b : ℕ) (hb : Nat.Coprime b (Nat.totient (N : ℕ)))
    (hbD : IsCuspidalPrincipal N (b • D)) :
    ∃ R : CuspDivisor N,
      R.sum (fun _ m => m) = 0 ∧
      (∀ u : (ZMod (N : ℕ))ˣ, conjugateDivisor N u R = R) ∧
      IsCuspidalPrincipal N (D - R) := by
  classical
  haveI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  set M : ℕ := Nat.totient (N : ℕ) with hM
  have hgcd : Nat.gcd b M = 1 := Nat.coprime_iff_gcd_eq_one.mp hb
  have hbez0 := Nat.gcd_eq_gcd_ab b M
  rw [hgcd] at hbez0
  simp only [Nat.cast_one] at hbez0
  -- hbez0 : 1 = b * Nat.gcdA b M + M * Nat.gcdB b M  (in ℤ)
  set y0 : ℤ := Nat.gcdA b M with hy0
  set x0 : ℤ := Nat.gcdB b M with hx0
  set S : CuspDivisor N := ∑ g : (ZMod (N : ℕ))ˣ, conjugateDivisor N g D with hS
  refine ⟨x0 • S, ?_, ?_, ?_⟩
  · -- degree zero
    rw [deg_zsmul]
    have hS0 : S.sum (fun _ m => m) = 0 := by
      rw [hS, deg_finset_sum]
      simp only [deg_conj, hdeg]
      simp
    rw [hS0, mul_zero]
  · -- invariant
    intro u
    rw [conjugateDivisor_zsmul]
    have := conjugateDivisor_sum_univ N u D
    rw [← hS] at this
    rw [this]
  · -- D - x0 • S is principal
    have hP0 : IsCuspidalPrincipal N (S - M • D) := by
      have hsum : S - M • D =
          ∑ g : (ZMod (N : ℕ))ˣ, (conjugateDivisor N g D - D) := by
        rw [Finset.sum_sub_distrib, hS, hM, nsmul_totient_eq_sum]
      rw [hsum]
      exact principal_finset_sum Finset.univ
        (fun g => conjugateDivisor N g D - D) (fun g _ => hfix g)
    have hbD' : IsCuspidalPrincipal N ((b : ℤ) • D) := by
      rwa [natCast_zsmul]
    have h1 : IsCuspidalPrincipal N ((y0 * (b : ℤ)) • D) := by
      rw [mul_zsmul]
      exact principal_zsmul hbD' y0
    have h2 : IsCuspidalPrincipal N (x0 • (M • D - S)) := by
      have hneg : M • D - S = -(S - M • D) := (neg_sub S (M • D)).symm
      rw [hneg]
      exact principal_zsmul (principal_neg hP0) x0
    have hsplit : D - x0 • S = (y0 * (b : ℤ)) • D + x0 • (M • D - S) := by
      have hcoef : (1 : ℤ) - x0 * (M : ℤ) = y0 * (b : ℤ) := by
        have hbz : (1 : ℤ) = y0 * (b : ℤ) + x0 * (M : ℤ) := by
          rw [hbez0]; ring
        linarith [hbz]
      have e1 : x0 • (M • D - S) = (x0 * (M : ℤ)) • D - x0 • S := by
        rw [zsmul_sub, ← natCast_zsmul, ← mul_zsmul]
      have e2 : ((1 : ℤ) - x0 * (M : ℤ)) • D + (x0 * (M : ℤ)) • D = D := by
        rw [← add_zsmul]
        rw [show (1 : ℤ) - x0 * (M : ℤ) + x0 * (M : ℤ) = 1 by ring, one_zsmul]
      rw [e1, ← hcoef]
      conv_lhs => rw [← e2]
      exact add_sub_assoc _ _ _
    rw [hsplit]
    exact principal_add h1 h2

/-! ### Splitting `n = a b` -/

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

lemma split_primes (n M : ℕ) (hn : n ≠ 0) :
    ∃ a b : ℕ, a * b = n ∧ 0 < a ∧ 0 < b ∧
      (∀ p : ℕ, p.Prime → p ∣ a → p ∣ M) ∧ Nat.Coprime b M := by
  classical
  let S := n.primeFactors
  let F : ℕ → Prop := fun p => p ∣ M
  let a : ℕ := ∏ p ∈ S.filter F, p ^ n.factorization p
  let b : ℕ := ∏ p ∈ S.filter (fun p => ¬ F p), p ^ n.factorization p
  have hnprod : ∏ p ∈ S, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (f := fun p k => p ^ k)]
    exact Nat.prod_factorization_pow_eq_self hn
  have hab : a * b = n := by
    dsimp only [a, b]
    rw [Finset.prod_filter_mul_prod_filter_not, hnprod]
  refine ⟨a, b, hab, ?_, ?_, ?_, ?_⟩
  · have h : a ≠ 0 := fun h0 => hn (by rw [← hab, h0, zero_mul])
    omega
  · have h : b ≠ 0 := fun h0 => hn (by rw [← hab, h0, mul_zero])
    omega
  · intro p hp hpa
    dsimp only [a] at hpa
    obtain ⟨q, hqmem, hpq⟩ := prime_dvd_finset_prod hp (S.filter F) (fun q => q ^ n.factorization q) hpa
    have hqmem' : q ∈ S.filter F := hqmem
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqmem').1
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow hpq)
    rw [hpq']
    exact (Finset.mem_filter.mp hqmem').2
  · apply Nat.coprime_of_dvd
    intro p hp hpb hpM
    dsimp only [b] at hpb
    obtain ⟨q, hqmem, hpq⟩ := prime_dvd_finset_prod hp (S.filter (fun p => ¬ F p)) (fun q => q ^ n.factorization q) hpb
    have hqmem' : q ∈ S.filter (fun p => ¬ F p) := hqmem
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqmem').1
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow hpq)
    exact (Finset.mem_filter.mp hqmem').2 (hpq' ▸ hpM)

theorem main : H1 → H2 → type_of% @OMA.S_mo_315266.main := by
  intro h1 h2 N D hdeg hfix
  obtain ⟨n, hnpos, hnD⟩ := h1 N D hdeg
  obtain ⟨a, b, hab, hapos, hbpos, hprimea, hcopb⟩ :=
    split_primes n (Nat.totient (N : ℕ)) (by omega)
  have hcopab : Nat.Coprime a b := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have hpM : p ∣ Nat.totient (N : ℕ) := hprimea p hp hpa
    have hg : Nat.gcd b (Nat.totient (N : ℕ)) = 1 :=
      Nat.coprime_iff_gcd_eq_one.mp hcopb
    have hdvd : p ∣ 1 := by
      rw [← hg]
      exact dvd_gcd hpb hpM
    have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have h2 := hp.two_le
    omega
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [Nat.coprime_iff_gcd_eq_one.mp hcopab] at hbez
  simp only [Nat.cast_one] at hbez
  set u : ℤ := Nat.gcdA a b with hu
  set v : ℤ := Nat.gcdB a b with hv
  set D₁ : CuspDivisor N := (v * (b : ℤ)) • D with hD1
  set D₂ : CuspDivisor N := (u * (a : ℤ)) • D with hD2
  have hDs : D = D₂ + D₁ := by
    have h1 : (1 : ℤ) = (a : ℤ) * u + (b : ℤ) * v := hbez
    calc D = (1 : ℤ) • D := by rw [one_zsmul]
      _ = ((a : ℤ) * u + (b : ℤ) * v) • D := by rw [← h1]
      _ = ((a : ℤ) * u) • D + ((b : ℤ) * v) • D := by rw [add_zsmul]
      _ = D₂ + D₁ := by
        rw [hD1, hD2, show (a : ℤ) * u = u * (a : ℤ) by ring,
          show (b : ℤ) * v = v * (b : ℤ) by ring]
  have hdeg1 : D₁.sum (fun _ m => m) = 0 := by
    rw [hD1, deg_zsmul, hdeg, mul_zero]
  have hdeg2 : D₂.sum (fun _ m => m) = 0 := by
    rw [hD2, deg_zsmul, hdeg, mul_zero]
  have hfix1 : ∀ w : (ZMod (N : ℕ))ˣ,
      IsCuspidalPrincipal N (conjugateDivisor N w D₁ - D₁) := by
    intro w
    have heq : conjugateDivisor N w D₁ - D₁ =
        (v * (b : ℤ)) • (conjugateDivisor N w D - D) := by
      rw [hD1, conjugateDivisor_zsmul, zsmul_sub]
    rw [heq]
    exact principal_zsmul (hfix w) _
  have hfix2 : ∀ w : (ZMod (N : ℕ))ˣ,
      IsCuspidalPrincipal N (conjugateDivisor N w D₂ - D₂) := by
    intro w
    have heq : conjugateDivisor N w D₂ - D₂ =
        (u * (a : ℤ)) • (conjugateDivisor N w D - D) := by
      rw [hD2, conjugateDivisor_zsmul, zsmul_sub]
    rw [heq]
    exact principal_zsmul (hfix w) _
  have hD1a : a • D₁ = v • (n • D) := by
    have hc : (a : ℤ) * (v * (b : ℤ)) = v * (n : ℤ) := by
      have hn' : (n : ℤ) = (a : ℤ) * (b : ℤ) := by
        rw [← hab]; push_cast; ring
      rw [hn']; ring
    calc a • D₁ = (a : ℤ) • D₁ := by rw [natCast_zsmul]
      _ = (a : ℤ) • ((v * (b : ℤ)) • D) := by rw [hD1]
      _ = ((a : ℤ) * (v * (b : ℤ))) • D := by rw [← mul_zsmul]
      _ = (v * (n : ℤ)) • D := by rw [hc]
      _ = v • ((n : ℤ) • D) := by rw [← mul_zsmul]
      _ = v • (n • D) := by rw [natCast_zsmul]
  have hD2b : b • D₂ = u • (n • D) := by
    have hc : (b : ℤ) * (u * (a : ℤ)) = u * (n : ℤ) := by
      have hn' : (n : ℤ) = (a : ℤ) * (b : ℤ) := by
        rw [← hab]; push_cast; ring
      rw [hn']; ring
    calc b • D₂ = (b : ℤ) • D₂ := by rw [natCast_zsmul]
      _ = (b : ℤ) • ((u * (a : ℤ)) • D) := by rw [hD2]
      _ = ((b : ℤ) * (u * (a : ℤ))) • D := by rw [← mul_zsmul]
      _ = (u * (n : ℤ)) • D := by rw [hc]
      _ = u • ((n : ℤ) • D) := by rw [← mul_zsmul]
      _ = u • (n • D) := by rw [natCast_zsmul]
  obtain ⟨R₁, hR1deg, hR1inv, hR1⟩ :=
    h2 N D₁ hdeg1 hfix1
      ⟨a, hapos, hprimea, by rw [hD1a]; exact principal_zsmul hnD v⟩
  obtain ⟨R₂, hR2deg, hR2inv, hR2⟩ :=
    averaging N D₂ hdeg2 hfix2 b hcopb
      (by rw [hD2b]; exact principal_zsmul hnD u)
  refine ⟨R₁ + R₂, ?_, ?_, ?_⟩
  · rw [deg_add, hR1deg, hR2deg, add_zero]
  · intro w
    rw [conjugateDivisor_add, hR1inv w, hR2inv w]
  · have hsub : D - (R₁ + R₂) = (D₁ - R₁) + (D₂ - R₂) := by
      rw [hDs]; abel
    rw [hsub]
    exact principal_add hR1 hR2

end OMA.R_mo_315266_R1
