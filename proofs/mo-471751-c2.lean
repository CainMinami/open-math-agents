import OMAStatements.S_mo_471751_c2
import Mathlib

/-!
Proof of mo-471751-c2 (https://mathoverflow.net/questions/471751). Source of the argument: written for this
edition; the thread has no posted answer. It uses only standard facts of almost mathematics.

Outline. R is an increasing union of the polynomial rings F_p[t^(1/p^n)], so it is a Bezout domain in which every
divisor of a power of t is a unit times a power of t. Let K be its fraction field and J(r) the submodule of K spanned
by the t^a with a > r.
1. J(r) tensor J(s) is J(r + s), J(0) is almost R, and multiplication by t^g maps J(r) onto J(r + g). This gives a
   homomorphism from the real numbers to the Picard group which kills Z[1/p].
2. If J(r) is almost isomorphic to R, a roof J(r) <- Q -> R gives c in K with t^e c in J(r) and t^e J(r) in R c for
   all e > 0. Then c is a unit times t^g, and r = g is in Z[1/p].
3. Let M tensor N be almost isomorphic to R. Then K tensor M has dimension one, which gives a map from M to K; its
   kernel is torsion, hence almost zero, and by the Bezout property its image A satisfies: for every e > 0 there is
   d_e in A with t^e A contained in R d_e. Comparing the d_e with one another shows that A is almost d J(r).
-/

open OMA.S_mo_471751_c2 CategoryTheory MonoidalCategory

namespace P471751
section A
variable {p : ℕ} [Fact p.Prime]

lemma ppos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

/-- `p^(-n)` as an exponent. -/
noncomputable def en (p : ℕ) [Fact p.Prime] (n : ℕ) : expMonoid p :=
  ⟨1 / (p : ℝ) ^ n, ⟨n, 1, by have := pow_pos (ppos (p := p)) n; field_simp; simp⟩, by
    have := pow_pos (ppos (p := p)) n; positivity⟩

lemma en_pos (n : ℕ) : 0 < (en p n : ℝ) := by
  have := pow_pos (ppos (p := p)) n
  change 0 < 1 / (p : ℝ) ^ n
  positivity

lemma coe_nsmul_en (n m : ℕ) : ((m • en p n : expMonoid p) : ℝ) = m / (p : ℝ) ^ n := by
  rw [AddSubmonoidClass.coe_nsmul]
  change m • (1 / (p : ℝ) ^ n) = _
  rw [nsmul_eq_mul]; ring

lemma tpow_add (a b : expMonoid p) : tpow p (a + b) = tpow p a * tpow p b := by
  rw [tpow, tpow, tpow, AddMonoidAlgebra.single_mul_single, one_mul]

lemma tpow_zero : tpow p 0 = 1 := rfl

/-- `F_p[X] → R`, `X ↦ t^(1/p^n)`. -/
noncomputable def iota (p : ℕ) [Fact p.Prime] (n : ℕ) : Polynomial (ZMod p) →+* PerfPoly p :=
  (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (multiplesHom (expMonoid p) (en p n))).comp
    (Polynomial.toFinsuppIso (ZMod p)).toRingHom

lemma iota_inj (n : ℕ) : Function.Injective (iota p n) := by
  have key : Function.Injective (multiplesHom (expMonoid p) (en p n)) := ?_
  · exact (AddMonoidAlgebra.mapDomain_injective (R := ZMod p) key).comp
      (Polynomial.toFinsuppIso (ZMod p)).injective
  intro a b h
  have h2 := congrArg (Subtype.val) h
  simp only [multiplesHom_apply] at h2
  rw [coe_nsmul_en, coe_nsmul_en] at h2
  have := pow_pos (ppos (p := p)) n
  field_simp at h2
  exact_mod_cast h2

lemma iota_monomial (n m : ℕ) (c : ZMod p) :
    iota p n (Polynomial.monomial m c) = AddMonoidAlgebra.single (m • en p n) c := by
  simp [iota]

lemma iota_X_pow (n m : ℕ) : iota p n (Polynomial.X ^ m) = tpow p (m • en p n) := by
  rw [Polynomial.X_pow_eq_monomial, iota_monomial]; rfl

lemma exp_eq (a : expMonoid p) : ∃ N, ∀ n ≥ N, ∃ m : ℕ, a = m • en p n := by
  obtain ⟨N, m, hm⟩ := a.2.1
  have hp := ppos (p := p)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := by rw [← hm]; exact mul_nonneg a.2.2 (by positivity)
    exact_mod_cast this
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  refine ⟨m' * p ^ k, Subtype.ext ?_⟩
  rw [coe_nsmul_en]
  push_cast at hm ⊢
  rw [← hm, pow_add]
  field_simp

lemma mem_range (x : PerfPoly p) : ∃ N, ∀ n ≥ N, ∃ f, iota p n f = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun n _ => ⟨0, map_zero _⟩⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun n hn => ?_⟩
    obtain ⟨f, hf⟩ := hN n (le_trans (le_max_left _ _) hn)
    obtain ⟨g, hg⟩ := hN' n (le_trans (le_max_right _ _) hn)
    exact ⟨f + g, by rw [map_add, hf, hg]⟩
  | single a c =>
    obtain ⟨N, hN⟩ := exp_eq a
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ := hN n hn
    exact ⟨Polynomial.monomial m c, by rw [iota_monomial, hm]⟩

lemma mem_range₂ (x y : PerfPoly p) : ∃ n f g, iota p n f = x ∧ iota p n g = y := by
  obtain ⟨N, hN⟩ := mem_range x
  obtain ⟨N', hN'⟩ := mem_range y
  obtain ⟨f, hf⟩ := hN _ (le_max_left N N')
  obtain ⟨g, hg⟩ := hN' _ (le_max_right N N')
  exact ⟨_, f, g, hf, hg⟩

instance : Nontrivial (PerfPoly p) := (iota_inj (p := p) 0).nontrivial

instance : IsDomain (PerfPoly p) :=
  have : NoZeroDivisors (PerfPoly p) := ⟨fun {x y} h => by
    obtain ⟨n, f, g, rfl, rfl⟩ := mem_range₂ x y
    rw [← map_mul] at h
    have h2 := (map_eq_zero_iff _ (iota_inj n)).1 h
    rcases mul_eq_zero.1 h2 with h | h
    · left; rw [h, map_zero]
    · right; rw [h, map_zero]⟩
  NoZeroDivisors.to_isDomain _

lemma bezoutR (x y : PerfPoly p) : ∃ d a b r s, d = a * x + b * y ∧ x = r * d ∧ y = s * d := by
  obtain ⟨n, f, g, rfl, rfl⟩ := mem_range₂ x y
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨s, hs⟩ := EuclideanDomain.gcd_dvd_right f g
  refine ⟨iota p n (EuclideanDomain.gcd f g), iota p n (EuclideanDomain.gcdA f g),
    iota p n (EuclideanDomain.gcdB f g), iota p n r, iota p n s, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, EuclideanDomain.gcd_eq_gcd_ab]
    congr 1; ring
  · rw [← map_mul, mul_comm, ← hr]
  · rw [← map_mul, mul_comm, ← hs]

lemma dvd_tpow (x y : PerfPoly p) (a : expMonoid p) (h : x * y = tpow p a) :
    ∃ (u : PerfPoly p) (b : expMonoid p), IsUnit u ∧ x = u * tpow p b := by
  obtain ⟨N, hN⟩ := mem_range x
  obtain ⟨N', hN'⟩ := mem_range y
  obtain ⟨N'', hN''⟩ := exp_eq a
  let n := max (max N N') N''
  obtain ⟨f, hf⟩ := hN n (le_trans (le_max_left N N') (le_max_left _ _))
  obtain ⟨g, hg⟩ := hN' n (le_trans (le_max_right N N') (le_max_left _ _))
  obtain ⟨m, hm⟩ := hN'' n (le_max_right _ _)
  rw [← hf, ← hg, hm, ← iota_X_pow, ← map_mul] at h
  have h2 := iota_inj n h
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow Polynomial.prime_X m).1 ⟨g, h2.symm⟩
  obtain ⟨u, hu⟩ := hi.symm
  refine ⟨iota p n u, i • en p n, u.isUnit.map _, ?_⟩
  rw [← iota_X_pow, ← map_mul, ← hf, ← hu, mul_comm]

lemma tpow_unit (a : expMonoid p) (y : PerfPoly p) (h : tpow p a * y = 1) : (a : ℝ) = 0 := by
  obtain ⟨N, hN⟩ := mem_range y
  obtain ⟨N', hN'⟩ := exp_eq a
  obtain ⟨g, hg⟩ := hN _ (le_max_left N N')
  obtain ⟨m, hm⟩ := hN' _ (le_max_right N N')
  rw [← hg, hm, ← iota_X_pow, ← map_mul, ← map_one (iota p _)] at h
  have h2 := iota_inj _ h
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [hm, h0, zero_smul]; rfl
  · exfalso
    have h3 : IsUnit (Polynomial.X ^ m : Polynomial (ZMod p)) := IsUnit.of_mul_eq_one _ h2
    exact Polynomial.not_isUnit_X ((isUnit_pow_iff h0.ne').1 h3)

lemma tpow_ne (a : expMonoid p) : tpow p a ≠ 0 := by
  intro h
  have := congrArg (fun f => f.coeff a) h
  simp [tpow] at this

end A
end P471751

namespace P471751
section B
variable {p : ℕ} [Fact p.Prime]

abbrev KK (p : ℕ) [Fact p.Prime] := FractionRing (PerfPoly p)

open Classical in
/-- The power `t^x` in the fraction field, for `x ∈ ℤ[1/p]` (and `0` otherwise). -/
noncomputable def T (p : ℕ) [Fact p.Prime] (x : ℝ) : KK p :=
  if h : x ∈ expGroup p then
    algebraMap (PerfPoly p) (KK p) (tpow p ⟨max x 0, by
      rcases max_choice x 0 with h' | h' <;> rw [h']
      exacts [h, (expGroup p).zero_mem], le_max_right _ _⟩) /
    algebraMap (PerfPoly p) (KK p) (tpow p ⟨max (-x) 0, by
      rcases max_choice (-x) 0 with h' | h' <;> rw [h']
      exacts [(expGroup p).neg_mem h, (expGroup p).zero_mem], le_max_right _ _⟩)
  else 0

lemma am_ne (a : expMonoid p) : algebraMap (PerfPoly p) (KK p) (tpow p a) ≠ 0 := by
  rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact tpow_ne a

lemma T_eq (a b : expMonoid p) : T p ((a : ℝ) - b) =
    algebraMap (PerfPoly p) (KK p) (tpow p a) / algebraMap (PerfPoly p) (KK p) (tpow p b) := by
  have h : (a : ℝ) - b ∈ expGroup p := (expGroup p).sub_mem a.2.1 b.2.1
  rw [T, dif_pos h, div_eq_div_iff (am_ne _) (am_ne _), ← map_mul, ← map_mul, ← tpow_add, ← tpow_add]
  congr 2
  refine Subtype.ext ?_
  change max ((a : ℝ) - b) 0 + b = a + max (-((a : ℝ) - b)) 0
  rcases le_total (a : ℝ) b with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma exists_sub {x : ℝ} (h : x ∈ expGroup p) : ∃ a b : expMonoid p, x = a - b := by
  rcases le_total 0 x with h0 | h0
  · exact ⟨⟨x, h, h0⟩, 0, by simp⟩
  · exact ⟨0, ⟨-x, (expGroup p).neg_mem h, by linarith⟩, by simp⟩

lemma T_coe (a : expMonoid p) : T p a = algebraMap (PerfPoly p) (KK p) (tpow p a) := by
  have := T_eq a 0
  rwa [tpow_zero, map_one, div_one, show (a : ℝ) - ((0 : expMonoid p) : ℝ) = a by simp] at this

lemma T_add {x y : ℝ} (hx : x ∈ expGroup p) (hy : y ∈ expGroup p) : T p (x + y) = T p x * T p y := by
  obtain ⟨a, b, rfl⟩ := exists_sub hx
  obtain ⟨c, d, rfl⟩ := exists_sub hy
  rw [show (a : ℝ) - b + (c - d) = ((a + c : expMonoid p) : ℝ) - ((b + d : expMonoid p) : ℝ) by
    push_cast; ring, T_eq, T_eq, T_eq, tpow_add, tpow_add, map_mul, map_mul, div_mul_div_comm]

lemma T_zero : T p 0 = 1 := by
  have := T_coe (0 : expMonoid p)
  rwa [tpow_zero, map_one] at this

lemma T_ne {x : ℝ} (hx : x ∈ expGroup p) : T p x ≠ 0 := by
  obtain ⟨a, b, rfl⟩ := exists_sub hx
  rw [T_eq]
  exact div_ne_zero (am_ne _) (am_ne _)

lemma T_neg {x : ℝ} (hx : x ∈ expGroup p) : T p x * T p (-x) = 1 := by
  rw [← T_add hx ((expGroup p).neg_mem hx), add_neg_cancel, T_zero]

lemma T_ge {x y : ℝ} (hx : x ∈ expGroup p) (hy : y ∈ expGroup p) (h : y ≤ x) :
    T p x = tpow p ⟨x - y, (expGroup p).sub_mem hx hy, sub_nonneg.2 h⟩ • T p y := by
  rw [Algebra.smul_def, ← T_coe, ← T_add ((expGroup p).sub_mem hx hy) hy]
  congr 1; simp

lemma T_le_of {x y : ℝ} (hx : x ∈ expGroup p) (hy : y ∈ expGroup p) (ρ : PerfPoly p)
    (h : T p x = ρ • T p y) : y ≤ x := by
  by_contra hlt
  push Not at hlt
  rw [T_ge hy hx hlt.le, smul_smul, Algebra.smul_def] at h
  have h1 : algebraMap (PerfPoly p) (KK p) (ρ * tpow p ⟨y - x, (expGroup p).sub_mem hy hx, sub_nonneg.2 hlt.le⟩) = 1 := by
    have h2 := T_ne hx
    exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h.symm)
  rw [← map_one (algebraMap (PerfPoly p) (KK p))] at h1
  have h3 := FaithfulSMul.algebraMap_injective _ _ h1
  have h4 := tpow_unit _ ρ (by rw [mul_comm]; exact h3)
  change y - x = 0 at h4
  linarith

lemma T_dvd {x : ℝ} (hx : x ∈ expGroup p) (ρ σ : PerfPoly p)
    (h : algebraMap (PerfPoly p) (KK p) ρ * algebraMap (PerfPoly p) (KK p) σ = T p x) :
    ∃ s ∈ expGroup p, ∃ u : PerfPoly p, IsUnit u ∧ algebraMap (PerfPoly p) (KK p) ρ = u • T p s := by
  have h0 : 0 ≤ x := T_le_of hx (expGroup p).zero_mem (ρ * σ) (by
    rw [T_zero, Algebra.smul_def, mul_one, map_mul, h])
  have h1 := T_coe (p := p) ⟨x, hx, h0⟩
  change T p x = _ at h1
  rw [h1, ← map_mul] at h
  obtain ⟨u, b, hu, hb⟩ := dvd_tpow _ _ _ (FaithfulSMul.algebraMap_injective _ _ h)
  exact ⟨b, b.2.1, u, hu, by rw [hb, map_mul, T_coe, Algebra.smul_def]⟩

/-- density -/
lemma dense {x y : ℝ} (h : x < y) : ∃ z ∈ expGroup p, x < z ∧ z < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (y - x)) hp1
  have hpos : 0 < y - x := sub_pos.2 h
  have hpn : 0 < (p : ℝ) ^ n := pow_pos ppos n
  rw [div_lt_iff₀ hpos] at hn
  refine ⟨(⌊x * p ^ n⌋ + 1 : ℤ) / (p : ℝ) ^ n, ⟨n, _, div_mul_cancel₀ _ hpn.ne'⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hpn]
    push_cast
    exact Int.lt_floor_add_one _
  · rw [div_lt_iff₀ hpn]
    push_cast
    have := Int.floor_le (x * (p : ℝ) ^ n)
    nlinarith

/-- The submodule of the fraction field spanned by the `t^a` with `a > r`. -/
noncomputable def J (p : ℕ) [Fact p.Prime] (r : ℝ) : Submodule (PerfPoly p) (KK p) :=
  Submodule.span _ {x | ∃ a ∈ expGroup p, r < a ∧ x = T p a}

lemma T_mem_J {r a : ℝ} (ha : a ∈ expGroup p) (h : r < a) : T p a ∈ J p r :=
  Submodule.subset_span ⟨a, ha, h, rfl⟩

lemma mem_J {r : ℝ} {x : KK p} (h : x ∈ J p r) : ∃ a ∈ expGroup p, r < a ∧ ∃ ρ : PerfPoly p, x = ρ • T p a := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨a, ha, h, rfl⟩ := h; exact ⟨a, ha, h, 1, (one_smul _ _).symm⟩
  | zero =>
    obtain ⟨z, hz, h1, _⟩ := dense (p := p) (lt_add_one r)
    exact ⟨z, hz, h1, 0, by rw [zero_smul]⟩
  | smul c x _ h => obtain ⟨a, ha, h, ρ, rfl⟩ := h; exact ⟨a, ha, h, c * ρ, smul_smul _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, h, ρ, rfl⟩ := hx
    obtain ⟨b, hb, h', σ, rfl⟩ := hy
    rcases le_total a b with hab | hab
    · rw [T_ge hb ha hab, smul_smul, ← add_smul]
      exact ⟨a, ha, h, _, rfl⟩
    · rw [T_ge ha hb hab, smul_smul, ← add_smul]
      exact ⟨b, hb, h', _, rfl⟩

lemma T_mem_J_iff {r a : ℝ} (ha : a ∈ expGroup p) : T p a ∈ J p r ↔ r < a :=
  ⟨fun h => by
    obtain ⟨b, hb, h1, ρ, h2⟩ := mem_J h
    exact h1.trans_le (T_le_of ha hb ρ h2), T_mem_J ha⟩

lemma bezoutK (x y : KK p) : ∃ (d : KK p) (a b r s : PerfPoly p), d = a • x + b • y ∧ x = r • d ∧ y = s • d := by
  obtain ⟨x1, z1, hz1, rfl⟩ := IsFractionRing.div_surjective (A := PerfPoly p) x
  obtain ⟨x2, z2, hz2, rfl⟩ := IsFractionRing.div_surjective (A := PerfPoly p) y
  have h1 : algebraMap (PerfPoly p) (KK p) z1 ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero hz1
  have h2 : algebraMap (PerfPoly p) (KK p) z2 ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero hz2
  obtain ⟨d, a, b, r, s, hd, hr, hs⟩ := bezoutR (x1 * z2) (x2 * z1)
  refine ⟨algebraMap _ _ d / (algebraMap _ _ z1 * algebraMap _ _ z2), a, b, r, s, ?_, ?_, ?_⟩
  · rw [hd, Algebra.smul_def, Algebra.smul_def]
    simp only [map_add, map_mul]
    field_simp
  · rw [Algebra.smul_def, ← mul_div_assoc, ← map_mul, ← hr, map_mul]
    field_simp
  · rw [Algebra.smul_def, ← mul_div_assoc, ← map_mul, ← hs, map_mul]
    field_simp

end B
end P471751

namespace P471751
section C
variable {p : ℕ} [Fact p.Prime]

lemma classify (𝔞 : Submodule (PerfPoly p) (KK p))
    (h : ∀ a : expMonoid p, 0 < (a : ℝ) → ∃ d ∈ 𝔞, d ≠ 0 ∧ ∀ x ∈ 𝔞, ∃ ρ : PerfPoly p, tpow p a • x = ρ • d) :
    ∃ (d : KK p) (r : ℝ), d ≠ 0 ∧ (∀ x ∈ J p r, d * x ∈ 𝔞) ∧
      ∀ a : expMonoid p, 0 < (a : ℝ) → ∀ x ∈ 𝔞, ∃ y ∈ J p r, tpow p a • x = d * y := by
  have h1Γ : (1 : ℝ) ∈ expGroup p := ⟨0, 1, by simp⟩
  let o : expMonoid p := ⟨1, h1Γ, zero_le_one⟩
  have ho : (o : ℝ) = 1 := rfl
  obtain ⟨d, hd, hd0, hdo⟩ := h o (by rw [ho]; exact one_pos)
  have smT : ∀ (a : expMonoid p) (x : KK p), tpow p a • x = T p a * x := fun a x => by
    rw [Algebra.smul_def, T_coe]
  have claim : ∀ a : expMonoid p, 0 < (a : ℝ) → ∃ γ ∈ expGroup p, d * T p γ ∈ 𝔞 ∧
      ∀ x ∈ 𝔞, ∃ ρ : PerfPoly p, tpow p a • x = ρ • (d * T p γ) := by
    intro a ha
    obtain ⟨e, he, he0, hea⟩ := h a ha
    obtain ⟨ρ, hρ⟩ := hdo e he
    obtain ⟨σ, hσ⟩ := hea d hd
    have h2 : algebraMap (PerfPoly p) (KK p) ρ * algebraMap (PerfPoly p) (KK p) σ = T p (1 + a) := by
      rw [T_add h1Γ a.2.1]
      apply mul_right_cancel₀ hd0
      rw [smT, Algebra.smul_def] at hρ hσ
      rw [ho] at hρ
      linear_combination (-(algebraMap (PerfPoly p) (KK p) σ)) * hρ - T p 1 * hσ
    obtain ⟨s, hs, u, hu, hus⟩ := T_dvd ((expGroup p).add_mem h1Γ a.2.1) ρ σ h2
    obtain ⟨u, rfl⟩ := hu
    have h3 : e = (u : PerfPoly p) • (d * T p (s - 1)) := by
      apply mul_left_cancel₀ (T_ne h1Γ)
      rw [← ho, ← smT, hρ, Algebra.smul_def, hus, Algebra.smul_def, Algebra.smul_def, ho]
      have h4 : T p s = T p 1 * T p (s - 1) := by
        rw [← T_add h1Γ ((expGroup p).sub_mem hs h1Γ)]; congr 1; ring
      rw [h4]; ring
    have h5 : d * T p (s - 1) = ((u⁻¹ : (PerfPoly p)ˣ) : PerfPoly p) • e := by
      rw [h3, smul_smul, Units.inv_mul, one_smul]
    refine ⟨s - 1, (expGroup p).sub_mem hs h1Γ, by rw [h5]; exact 𝔞.smul_mem _ he, fun x hx => ?_⟩
    obtain ⟨τ, hτ⟩ := hea x hx
    exact ⟨τ * u, by rw [hτ, mul_smul, ← h3]⟩
  let S : Set ℝ := {γ | γ ∈ expGroup p ∧ d * T p γ ∈ 𝔞}
  have hSb : ∀ γ ∈ S, -1 ≤ γ := by
    rintro γ ⟨hγ, hγ'⟩
    obtain ⟨ρ, hρ⟩ := hdo _ hγ'
    have h2 : T p (1 + γ) = ρ • T p 0 := by
      apply mul_left_cancel₀ hd0
      rw [T_add h1Γ hγ, T_zero, Algebra.smul_def]
      rw [smT, ho, Algebra.smul_def] at hρ
      linear_combination hρ
    have := T_le_of ((expGroup p).add_mem h1Γ hγ) (expGroup p).zero_mem ρ h2
    linarith
  have hSn : S.Nonempty := by
    obtain ⟨γ, h1, h2, _⟩ := claim o (by rw [ho]; exact one_pos)
    exact ⟨γ, h1, h2⟩
  refine ⟨d, sInf S, hd0, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hlt, ρ, rfl⟩ := mem_J hx
    obtain ⟨γ, ⟨hγ, hγ'⟩, hγa⟩ := exists_lt_of_csInf_lt hSn hlt
    rw [T_ge ha hγ hγa.le, smul_smul, mul_smul_comm]
    exact 𝔞.smul_mem _ hγ'
  · intro a ha x hx
    obtain ⟨ε, hε, h0, h1⟩ := dense (p := p) ha
    obtain ⟨γ, hγ, hγ', hγx⟩ := claim ⟨ε, hε, h0.le⟩ h0
    obtain ⟨ρ, hρ⟩ := hγx x hx
    have haε := (expGroup p).sub_mem a.2.1 hε
    refine ⟨ρ • T p (γ + (a - ε)), Submodule.smul_mem _ _ (T_mem_J ((expGroup p).add_mem hγ haε) ?_), ?_⟩
    · have := csInf_le ⟨-1, hSb⟩ (show γ ∈ S from ⟨hγ, hγ'⟩)
      linarith
    · rw [smT] at hρ ⊢
      change T p ε * x = _ at hρ
      have h4 : T p (a : ℝ) = T p (a - ε) * T p ε := by
        rw [← T_add haε hε]; congr 1; ring
      rw [h4, T_add hγ haε, mul_assoc, hρ, Algebra.smul_def, Algebra.smul_def]
      ring

lemma halve (a : expMonoid p) (ha : 0 < (a : ℝ)) :
    ∃ b c : expMonoid p, 0 < (b : ℝ) ∧ 0 < (c : ℝ) ∧ a = b + c := by
  obtain ⟨ε, hε, h0, h1⟩ := dense (p := p) ha
  exact ⟨⟨ε, hε, h0.le⟩, ⟨a - ε, (expGroup p).sub_mem a.2.1 hε, by linarith⟩, h0, sub_pos.2 h1,
    Subtype.ext (by change (a : ℝ) = ε + (a - ε); ring)⟩

variable {M N Q : Type} [AddCommGroup M] [Module (PerfPoly p) M] [AddCommGroup N] [Module (PerfPoly p) N]
  [AddCommGroup Q] [Module (PerfPoly p) Q]

/-- Almost isomorphism, in terms of the powers of `t`. -/
def AI (f : M →ₗ[PerfPoly p] N) : Prop :=
  (∀ a : expMonoid p, 0 < (a : ℝ) → ∀ x, f x = 0 → tpow p a • x = 0) ∧
  (∀ a : expMonoid p, 0 < (a : ℝ) → ∀ y, ∃ x, f x = tpow p a • y)

lemma AI.inv {f : M →ₗ[PerfPoly p] N} (hf : AI f) (a : expMonoid p) (ha : 0 < (a : ℝ)) :
    ∃ g : N →ₗ[PerfPoly p] M, (∀ x, g (f x) = tpow p a • x) ∧ ∀ y, f (g y) = tpow p a • y := by
  obtain ⟨b, c, hb, hc, rfl⟩ := halve a ha
  refine ⟨(almostInverse f (tpow p b) (tpow p c) (hf.1 c hc) (hf.2 b hb)).1, fun x => ?_, fun y => ?_⟩
  · rw [(almostInverse f (tpow p b) (tpow p c) (hf.1 c hc) (hf.2 b hb)).2, tpow_add]
  · change f (tpow p c • (hf.2 b hb y).choose) = _
    rw [map_smul, (hf.2 b hb y).choose_spec, smul_smul, tpow_add, mul_comm]

lemma roof {f : Q →ₗ[PerfPoly p] M} {g : Q →ₗ[PerfPoly p] N} (hf : AI f) (hg : AI g)
    (a : expMonoid p) (ha : 0 < (a : ℝ)) :
    ∃ (φ : M →ₗ[PerfPoly p] N) (ψ : N →ₗ[PerfPoly p] M), (∀ x, ψ (φ x) = tpow p a • x) ∧
      ∀ y, φ (ψ y) = tpow p a • y := by
  obtain ⟨b, c, hb, hc, rfl⟩ := halve a ha
  obtain ⟨f', h1, h2⟩ := hf.inv b hb
  obtain ⟨g', h3, h4⟩ := hg.inv c hc
  refine ⟨g ∘ₗ f', f ∘ₗ g', fun x => ?_, fun y => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [h3, map_smul, h2, smul_smul, tpow_add, mul_comm]
  · simp only [LinearMap.comp_apply]
    rw [h1, map_smul, h4, smul_smul, tpow_add]

open TensorProduct

/-- the map to the fraction field -/
lemma exists_functional (h : Module.finrank (KK p) (KK p ⊗[PerfPoly p] M) = 1) :
    ∃ l : M →ₗ[PerfPoly p] KK p, (∀ x, l x = 0 → ∃ r : PerfPoly p, r ≠ 0 ∧ r • x = 0) ∧ ∃ x, l x ≠ 0 := by
  have hfin : Module.Finite (KK p) (KK p ⊗[PerfPoly p] M) := Module.finite_of_finrank_eq_succ h
  let e : (KK p ⊗[PerfPoly p] M) ≃ₗ[KK p] KK p := LinearEquiv.ofFinrankEq _ _ (by
    rw [h, Module.finrank_self])
  refine ⟨(e.toLinearMap.restrictScalars (PerfPoly p)) ∘ₗ TensorProduct.mk (PerfPoly p) (KK p) M 1, ?_, ?_⟩
  · intro x hx
    have h1 : TensorProduct.mk (PerfPoly p) (KK p) M 1 x = 0 := by
      apply e.injective
      rw [map_zero]; exact hx
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (PerfPoly p))
      (TensorProduct.mk (PerfPoly p) (KK p) M 1)).1 h1
    exact ⟨c, nonZeroDivisors.ne_zero c.2, hc⟩
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ z : KK p ⊗[PerfPoly p] M, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul k m =>
        have h2 : (1 : KK p) ⊗ₜ[PerfPoly p] m = 0 := by
          apply e.injective
          rw [map_zero]; exact hcon m
        rw [show k ⊗ₜ[PerfPoly p] m = k • ((1 : KK p) ⊗ₜ[PerfPoly p] m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], h2, smul_zero]
    have : Subsingleton (KK p ⊗[PerfPoly p] M) := ⟨fun a b => by rw [h1 a, h1 b]⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h

lemma rank_one (φ : M ⊗[PerfPoly p] N →ₗ[PerfPoly p] PerfPoly p) (ψ : PerfPoly p →ₗ[PerfPoly p] M ⊗[PerfPoly p] N)
    (a : expMonoid p) (h1 : ∀ x, ψ (φ x) = tpow p a • x) (h2 : ∀ y, φ (ψ y) = tpow p a • y) :
    Module.finrank (KK p) (KK p ⊗[PerfPoly p] M) = 1 ∧ Module.finrank (KK p) (KK p ⊗[PerfPoly p] N) = 1 := by
  have ha := am_ne (p := p) a
  have h1' : ψ ∘ₗ φ = tpow p a • LinearMap.id := LinearMap.ext h1
  have h2' : φ ∘ₗ ψ = tpow p a • LinearMap.id := LinearMap.ext h2
  have e1 : (KK p ⊗[PerfPoly p] (M ⊗[PerfPoly p] N)) ≃ₗ[KK p] (KK p ⊗[PerfPoly p] PerfPoly p) := by
    refine LinearEquiv.ofBijective (φ.baseChange (KK p)) ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      have h3 : (ψ.baseChange (KK p)) (φ.baseChange (KK p) z) = tpow p a • z := by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h1', LinearMap.baseChange_smul,
          LinearMap.baseChange_id]; rfl
      rw [hz, map_zero, ← algebraMap_smul (KK p)] at h3
      rw [← one_smul (KK p) z, ← inv_mul_cancel₀ ha, mul_smul, ← h3, smul_zero]
    · intro z
      have h3 : ∀ z, (φ.baseChange (KK p)) (ψ.baseChange (KK p) z) = tpow p a • z := by
        intro z
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h2', LinearMap.baseChange_smul,
          LinearMap.baseChange_id]; rfl
      refine ⟨ψ.baseChange (KK p) ((algebraMap (PerfPoly p) (KK p) (tpow p a))⁻¹ • z), ?_⟩
      rw [h3, ← algebraMap_smul (KK p), smul_smul, mul_inv_cancel₀ ha, one_smul]
  have h3 := (AlgebraTensorModule.distribBaseChange (PerfPoly p) (KK p) M N).symm.finrank_eq
  rw [Module.finrank_tensorProduct, e1.finrank_eq,
    (AlgebraTensorModule.rid (PerfPoly p) (KK p) (KK p)).finrank_eq, Module.finrank_self] at h3
  exact ⟨Nat.eq_one_of_mul_eq_one_right h3, Nat.eq_one_of_mul_eq_one_left h3⟩

lemma toK {f : Q →ₗ[PerfPoly p] M ⊗[PerfPoly p] N} {g : Q →ₗ[PerfPoly p] PerfPoly p} (hf : AI f) (hg : AI g) :
    ∃ l : M →ₗ[PerfPoly p] KK p, (∀ a : expMonoid p, 0 < (a : ℝ) → ∀ x, l x = 0 → tpow p a • x = 0) ∧
      ∀ a : expMonoid p, 0 < (a : ℝ) → ∃ d ∈ LinearMap.range l, d ≠ 0 ∧
        ∀ x ∈ LinearMap.range l, ∃ ρ : PerfPoly p, tpow p a • x = ρ • d := by
  have hr : Module.finrank (KK p) (KK p ⊗[PerfPoly p] M) = 1 ∧
      Module.finrank (KK p) (KK p ⊗[PerfPoly p] N) = 1 := by
    obtain ⟨φ, ψ, h1, h2⟩ := roof hf hg (en p 0) (en_pos 0)
    exact rank_one φ ψ _ h1 h2
  obtain ⟨l, hl, m0, hm0⟩ := exists_functional hr.1
  obtain ⟨l', _, n0, hn0⟩ := exists_functional hr.2
  refine ⟨l, ?_, ?_⟩
  · intro a ha x hx
    obtain ⟨r, hr0, hrx⟩ := hl x hx
    obtain ⟨b, c, hb, hc, rfl⟩ := halve a ha
    obtain ⟨φ, ψ, h1, h2⟩ := roof hf hg b hb
    obtain ⟨φ', ψ', h1', h2'⟩ := roof hf hg c hc
    have h3 : ∀ n : N, tpow p c • (x ⊗ₜ[PerfPoly p] n) = 0 := by
      intro n
      have h4 : φ' (x ⊗ₜ n) = 0 := by
        have h5 : r • φ' (x ⊗ₜ n) = 0 := by
          rw [← map_smul, TensorProduct.smul_tmul', hrx, TensorProduct.zero_tmul, map_zero]
        exact (smul_eq_zero.1 h5).resolve_left hr0
      rw [← h1', h4, map_zero]
    have h6 : ∀ z : M ⊗[PerfPoly p] N, φ z • (tpow p c • x) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, zero_smul]
      | add x y hx hy => rw [map_add, add_smul, hx, hy, add_zero]
      | tmul y n =>
        let B : M ⊗[PerfPoly p] N →ₗ[PerfPoly p] M :=
          TensorProduct.lift (LinearMap.mk₂ (PerfPoly p) (fun x n => φ (y ⊗ₜ n) • x)
            (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)
            (fun _ _ _ => by rw [TensorProduct.tmul_add, map_add, add_smul])
            (fun _ _ _ => by rw [TensorProduct.tmul_smul, map_smul, smul_assoc]))
        have h7 := congrArg B (h3 n)
        rw [map_smul, map_zero] at h7
        rw [smul_comm]
        exact h7
    have h8 := h6 (ψ 1)
    rw [h2, smul_eq_mul, mul_one, smul_smul, ← tpow_add] at h8
    exact h8
  · intro a ha
    obtain ⟨φ, ψ, h1, h2⟩ := roof hf hg a ha
    let μ : M ⊗[PerfPoly p] N →ₗ[PerfPoly p] KK p :=
      TensorProduct.lift ((LinearMap.mul (PerfPoly p) (KK p)).compl₁₂ l l')
    have hμ : ∀ m n, μ (m ⊗ₜ n) = l m * l' n := fun m n => rfl
    have hprod : ∀ z, ∃ m n, μ z = l m * l' n := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | tmul m n => exact ⟨m, n, rfl⟩
      | add z w hz hw =>
        obtain ⟨m, n, h⟩ := hz
        obtain ⟨m', n', h'⟩ := hw
        obtain ⟨d, a, b, r, s, hd, hr, hs⟩ := bezoutK (l m) (l m')
        refine ⟨a • m + b • m', r • n + s • n', ?_⟩
        rw [map_add, h, h', map_add, map_smul, map_smul, ← hd, map_add, map_smul, map_smul, mul_add,
          mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc, ← hr, ← hs]
    have hφ : ∀ z, tpow p a • μ z = φ z • μ (ψ 1) := fun z => by
      rw [← map_smul, ← h1, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    obtain ⟨m, n, hmn⟩ := hprod (ψ 1)
    have hne : μ (ψ 1) ≠ 0 := by
      intro h0
      have h3 := hφ (m0 ⊗ₜ n0)
      rw [h0, smul_zero, hμ] at h3
      rcases smul_eq_zero.1 h3 with h | h
      · exact tpow_ne a h
      · exact mul_ne_zero hm0 hn0 h
    rw [hmn] at hne
    refine ⟨l m, ⟨m, rfl⟩, left_ne_zero_of_mul hne, ?_⟩
    rintro _ ⟨m', rfl⟩
    refine ⟨φ (m' ⊗ₜ n), ?_⟩
    have h3 := hφ (m' ⊗ₜ n)
    rw [hmn, hμ, ← smul_mul_assoc, ← smul_mul_assoc] at h3
    exact mul_right_cancel₀ (right_ne_zero_of_mul hne) h3

end C
end P471751

namespace P471751
section D
variable {p : ℕ} [Fact p.Prime]

lemma almostIso_iff {M N : ModuleCat.{0} (PerfPoly p)} (f : M ⟶ N) : almostIso p f ↔ AI f.hom := by
  constructor
  · intro h
    exact ⟨fun a ha x hx => h.1 _ (Ideal.subset_span ⟨a, ha, rfl⟩) x hx,
      fun a ha y => h.2 _ (Ideal.subset_span ⟨a, ha, rfl⟩) y⟩
  · intro h
    constructor
    · intro a ha x hx
      have h1 : almostIdeal p ≤ LinearMap.ker (LinearMap.toSpanSingleton (PerfPoly p) M x) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        exact h.1 a ha x hx
      exact h1 ha
    · intro a ha y
      have h1 : almostIdeal p ≤ Submodule.comap (LinearMap.toSpanSingleton (PerfPoly p) N y)
          (LinearMap.range f.hom) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        exact h.2 a ha y
      exact h1 ha

/-- The modules killed by the positive powers of `t`. -/
def Pz (p : ℕ) : ObjectProperty (ModuleCat.{0} (PerfPoly p)) := fun M =>
  ∀ a : expMonoid p, 0 < (a : ℝ) → ∀ m : M, tpow p a • m = 0

instance : (Pz p).IsSerreClass where
  exists_zero := ⟨ModuleCat.of _ PUnit, ModuleCat.isZero_of_subsingleton _, fun _ _ _ => rfl⟩
  prop_of_mono f _ h a ha x := by
    apply (ModuleCat.mono_iff_injective f).1 inferInstance
    rw [map_zero, map_smul]
    exact h a ha _
  prop_of_epi f _ h a ha y := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 inferInstance y
    rw [← map_smul, h a ha, map_zero]
  prop_X₂_of_shortExact {S} hS h1 h3 a ha x := by
    obtain ⟨b, c, hb, hc, rfl⟩ := halve a ha
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS.exact (tpow p c • x) (by
      rw [map_smul]; exact h3 c hc _)
    rw [tpow_add, mul_smul, ← hy, ← map_smul, h1 b hb, map_zero]

lemma W_eq : almostIso p = (Pz p).isoModSerre := by
  ext M N f
  rw [almostIso_iff, ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff, (Pz p).prop_iff_of_iso (ModuleCat.kernelIsoKer f),
    (Pz p).prop_iff_of_iso (ModuleCat.cokernelIsoRangeQuotient f)]
  refine and_congr ⟨fun h a ha x => Subtype.ext (h a ha x.1 x.2), fun h a ha x hx =>
    congrArg Subtype.val (h a ha ⟨x, hx⟩)⟩ ⟨fun h a ha y => ?_, fun h a ha y => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (h a ha y)
  · exact (Submodule.Quotient.mk_eq_zero _).1 (h a ha (Submodule.Quotient.mk y))

lemma roof_gen {C : Type*} [Category C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]
    (W : MorphismProperty C) (hW : W = P.isoModSerre) (M N : C) (e : W.Q.obj M ≅ W.Q.obj N) :
    ∃ (Q : C) (s : Q ⟶ M) (u : Q ⟶ N), W s ∧ W u := by
  subst hW
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction P.isoModSerre.Q P.isoModSerre e.hom
  refine ⟨_, φ.s, φ.f, φ.hs, ?_⟩
  have h1 := Localization.inverts P.isoModSerre.Q P.isoModSerre φ.s φ.hs
  have h2 : P.isoModSerre.Q.map φ.f = P.isoModSerre.Q.map φ.s ≫ e.hom := by
    rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
  have h3 : IsIso (P.isoModSerre.Q.map φ.f) := by rw [h2]; infer_instance
  exact (ObjectProperty.SerreClassLocalization.isIso_map_iff P.isoModSerre.Q P φ.f).1 h3

instance : (almostify p).IsLocalization (almostIso p) :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory (almostIso p).Q (almostIso p)
    (Iso.refl _)).IsLocalization (almostIso p))

/-- The class of an almost module. -/
noncomputable def cls (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PerfPoly p) M] :
    Skeleton (AlmostMod p) :=
  toSkeleton ((almostify p).obj (ModuleCat.of (PerfPoly p) M))

variable {M N : Type} [AddCommGroup M] [Module (PerfPoly p) M] [AddCommGroup N] [Module (PerfPoly p) N]

lemma cls_eq {f : M →ₗ[PerfPoly p] N} (hf : AI f) : cls p M = cls p N := by
  have h1 : almostIso p (ModuleCat.ofHom f) := (almostIso_iff _).2 hf
  have h2 := Localization.inverts (almostify p) (almostIso p) _ h1
  exact Quotient.sound ⟨asIso ((almostify p).map (ModuleCat.ofHom f))⟩

lemma cls_roof (h : cls p M = cls p N) : ∃ (Q : ModuleCat.{0} (PerfPoly p)) (f : Q →ₗ[PerfPoly p] M)
    (g : Q →ₗ[PerfPoly p] N), AI f ∧ AI g := by
  obtain ⟨e⟩ := Quotient.exact h
  obtain ⟨Q, s, u, hs, hu⟩ := roof_gen (Pz p) (almostIso p) W_eq (ModuleCat.of (PerfPoly p) M)
    (ModuleCat.of (PerfPoly p) N) e
  exact ⟨Q, s.hom, u.hom, (almostIso_iff _).1 hs, (almostIso_iff _).1 hu⟩

lemma cls_tensor : cls p (TensorProduct (PerfPoly p) M N) = cls p M * cls p N := by
  rw [cls, cls, cls, ← Skeleton.toSkeleton_tensorObj]
  exact Quotient.sound ⟨(Localization.Monoidal.μ (almostIso p).Q (almostIso p) (Iso.refl _)
    (ModuleCat.of (PerfPoly p) M) (ModuleCat.of (PerfPoly p) N)).symm⟩

lemma cls_one : cls p (PerfPoly p) = 1 := rfl

lemma cls_surj (X : Skeleton (AlmostMod p)) : ∃ M : ModuleCat.{0} (PerfPoly p), X = cls p M := by
  have := Localization.essSurj (almostify p) (almostIso p)
  induction X using Quotient.inductionOn with
  | h X => exact ⟨(almostify p).objPreimage X, Quotient.sound ⟨((almostify p).objObjPreimageIso X).symm⟩⟩

lemma AI_of_bij {f : M →ₗ[PerfPoly p] N} (h1 : ∀ x, f x = 0 → x = 0) (h2 : ∀ y, ∃ x, f x = y) : AI f :=
  ⟨fun a _ x hx => by rw [h1 x hx, smul_zero], fun a _ y => h2 _⟩

lemma cls_J_scale (𝔞 : Submodule (PerfPoly p) (KK p)) (d : KK p) (r : ℝ) (hd : d ≠ 0)
    (h1 : ∀ x ∈ J p r, d * x ∈ 𝔞)
    (h2 : ∀ a : expMonoid p, 0 < (a : ℝ) → ∀ x ∈ 𝔞, ∃ y ∈ J p r, tpow p a • x = d * y) :
    cls p (J p r) = cls p 𝔞 := by
  refine cls_eq (f := (LinearMap.mulLeft (PerfPoly p) d).restrict h1) ⟨fun a _ x hx => ?_, fun a ha y => ?_⟩
  · have h3 : d * (x : KK p) = 0 := congrArg Subtype.val hx
    have h4 : x = 0 := Subtype.ext ((mul_eq_zero.1 h3).resolve_left hd)
    rw [h4, smul_zero]
  · obtain ⟨z, hz, h⟩ := h2 a ha y y.2
    exact ⟨⟨z, hz⟩, Subtype.ext h.symm⟩

open TensorProduct

lemma tensor_form (r s : ℝ) (z : J p r ⊗[PerfPoly p] J p s) : ∃ (a b : ℝ) (ha : a ∈ expGroup p)
    (hb : b ∈ expGroup p) (hra : r < a) (hsb : s < b) (ρ : PerfPoly p),
    z = ρ • ((⟨T p a, T_mem_J ha hra⟩ : J p r) ⊗ₜ[PerfPoly p] (⟨T p b, T_mem_J hb hsb⟩ : J p s)) := by
  have hT : ∀ (r : ℝ) (a b : ℝ) (ha : a ∈ expGroup p) (hb : b ∈ expGroup p) (hra : r < a) (hrb : r < b),
      b ≤ a → ∃ σ : PerfPoly p, (⟨T p a, T_mem_J ha hra⟩ : J p r) = σ • (⟨T p b, T_mem_J hb hrb⟩ : J p r) :=
    fun r a b ha hb hra hrb h => ⟨_, Subtype.ext (T_ge ha hb h)⟩
  induction z using TensorProduct.induction_on with
  | zero =>
    obtain ⟨a, ha, h1, _⟩ := dense (p := p) (lt_add_one r)
    obtain ⟨b, hb, h2, _⟩ := dense (p := p) (lt_add_one s)
    exact ⟨a, b, ha, hb, h1, h2, 0, by rw [zero_smul]⟩
  | tmul x y =>
    obtain ⟨a, ha, h1, ρ, hx⟩ := mem_J x.2
    obtain ⟨b, hb, h2, σ, hy⟩ := mem_J y.2
    refine ⟨a, b, ha, hb, h1, h2, ρ * σ, ?_⟩
    have hx' : x = ρ • (⟨T p a, T_mem_J ha h1⟩ : J p r) := Subtype.ext hx
    have hy' : y = σ • (⟨T p b, T_mem_J hb h2⟩ : J p s) := Subtype.ext hy
    rw [hx', hy', ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  | add x y hx hy =>
    obtain ⟨a, b, ha, hb, h1, h2, ρ, rfl⟩ := hx
    obtain ⟨a', b', ha', hb', h1', h2', σ, rfl⟩ := hy
    have hm : min a a' ∈ expGroup p := by rcases min_choice a a' with h | h <;> rw [h] <;> assumption
    have hm' : min b b' ∈ expGroup p := by rcases min_choice b b' with h | h <;> rw [h] <;> assumption
    have hl := lt_min h1 h1'
    have hl' := lt_min h2 h2'
    obtain ⟨c1, e1⟩ := hT r a _ ha hm h1 hl (min_le_left _ _)
    obtain ⟨c2, e2⟩ := hT r a' _ ha' hm h1' hl (min_le_right _ _)
    obtain ⟨c3, e3⟩ := hT s b _ hb hm' h2 hl' (min_le_left _ _)
    obtain ⟨c4, e4⟩ := hT s b' _ hb' hm' h2' hl' (min_le_right _ _)
    refine ⟨_, _, hm, hm', hl, hl', ρ * (c3 * c1) + σ * (c4 * c2), ?_⟩
    rw [e1, e2, e3, e4]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, add_smul]

lemma cls_J_add (r s : ℝ) : cls p (J p (r + s)) = cls p (J p r) * cls p (J p s) := by
  rw [← cls_tensor]
  symm
  let m : J p r ⊗[PerfPoly p] J p s →ₗ[PerfPoly p] KK p :=
    TensorProduct.lift ((LinearMap.mul (PerfPoly p) (KK p)).compl₁₂ (J p r).subtype (J p s).subtype)
  have hm : ∀ x y, m (x ⊗ₜ y) = x.1 * y.1 := fun _ _ => rfl
  have hmem : ∀ z, m z ∈ J p (r + s) := by
    intro z
    obtain ⟨a, b, ha, hb, h1, h2, ρ, rfl⟩ := tensor_form r s z
    rw [map_smul, hm, ← T_add ha hb]
    exact Submodule.smul_mem _ _ (T_mem_J ((expGroup p).add_mem ha hb) (by linarith))
  refine cls_eq (f := m.codRestrict _ hmem) (AI_of_bij (fun z hz => ?_) fun y => ?_)
  · have hz' : m z = 0 := congrArg Subtype.val hz
    obtain ⟨a, b, ha, hb, h1, h2, ρ, rfl⟩ := tensor_form r s z
    rw [map_smul, hm] at hz'
    have h3 := (smul_eq_zero.1 hz').resolve_right (mul_ne_zero (T_ne ha) (T_ne hb))
    rw [h3, zero_smul]
  · obtain ⟨c, hc, h1, ρ, hy⟩ := mem_J y.2
    obtain ⟨a, ha, h2, h3⟩ := dense (p := p) (show r < c - s by linarith)
    have hca := (expGroup p).sub_mem hc ha
    refine ⟨ρ • ((⟨T p a, T_mem_J ha h2⟩ : J p r) ⊗ₜ (⟨T p (c - a), T_mem_J hca (by linarith)⟩ : J p s)),
      Subtype.ext ?_⟩
    change m _ = _
    rw [map_smul, hm, ← T_add ha hca, hy]
    congr 2; ring

lemma cls_ideal {r : ℝ} (hr : 0 ≤ r) : cls p (idealAbove p r) = cls p (J p r) := by
  have hmem : ∀ x ∈ idealAbove p r, Algebra.linearMap (PerfPoly p) (KK p) x ∈ J p r := by
    have : idealAbove p r ≤ (J p r).comap (Algebra.linearMap (PerfPoly p) (KK p)) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      change algebraMap (PerfPoly p) (KK p) (tpow p a) ∈ J p r
      rw [← T_coe]
      exact T_mem_J a.2.1 ha
    exact this
  refine cls_eq (f := (Algebra.linearMap (PerfPoly p) (KK p)).restrict hmem)
    (AI_of_bij (fun z hz => ?_) fun y => ?_)
  · have hz' : algebraMap (PerfPoly p) (KK p) z = 0 := congrArg Subtype.val hz
    exact Subtype.ext ((FaithfulSMul.algebraMap_eq_zero_iff _ _).1 hz')
  · obtain ⟨c, hc, h1, ρ, hy⟩ := mem_J y.2
    refine ⟨⟨ρ * tpow p ⟨c, hc, by linarith⟩, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, h1, rfl⟩)⟩,
      Subtype.ext ?_⟩
    change algebraMap (PerfPoly p) (KK p) (ρ * tpow p _) = _
    rw [map_mul, ← T_coe, hy, Algebra.smul_def]

lemma cls_J_zero : cls p (J p 0) = 1 := by
  rw [← cls_ideal le_rfl, ← cls_one]
  refine cls_eq (f := (idealAbove p 0).subtype) ⟨fun a _ x hx => ?_, fun a ha y => ?_⟩
  · have : x = 0 := Subtype.ext hx
    rw [this, smul_zero]
  · exact ⟨⟨y * tpow p a, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ha, rfl⟩)⟩, mul_comm _ _⟩

lemma cls_J_of_mem {γ : ℝ} (hγ : γ ∈ expGroup p) : cls p (J p γ) = 1 := by
  rw [← cls_J_zero]
  symm
  refine cls_J_scale _ (T p γ) _ (T_ne hγ) (fun x hx => ?_) fun a ha x hx => ?_
  · obtain ⟨b, hb, h, ρ, rfl⟩ := mem_J hx
    rw [mul_smul_comm, ← T_add hγ hb]
    exact Submodule.smul_mem _ _ (T_mem_J ((expGroup p).add_mem hγ hb) (by linarith))
  · obtain ⟨b, hb, h, ρ, rfl⟩ := mem_J hx
    have hbg := (expGroup p).sub_mem hb hγ
    refine ⟨tpow p a • ρ • T p (b - γ), Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (T_mem_J hbg (by linarith))), ?_⟩
    rw [mul_smul_comm, mul_smul_comm, ← T_add hγ hbg]
    congr 3; ring

lemma mem_of_cls {r : ℝ} (h : cls p (J p r) = 1) : r ∈ expGroup p := by
  obtain ⟨Q, s, u, hs, hu⟩ := cls_roof (h.trans cls_one.symm)
  have h1Γ : (1 : ℝ) ∈ expGroup p := ⟨0, 1, by simp⟩
  let o : expMonoid p := ⟨1, h1Γ, zero_le_one⟩
  have ho : (0 : ℝ) < o := one_pos
  have smT : ∀ (a : expMonoid p) (x : KK p), tpow p a • x = T p a * x := fun a x => by
    rw [Algebra.smul_def, T_coe]
  obtain ⟨z0, hz0⟩ := hu.2 o ho 1
  rw [smul_eq_mul, mul_one] at hz0
  have key : ∀ z, T p 1 * (s z : KK p) = u z • (s z0 : KK p) := by
    intro z
    have h1 : u (u z0 • z - u z • z0) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have h2 := congrArg (fun q => ((s q : J p r) : KK p)) (hu.1 o ho _ h1)
    simp only [map_smul, map_sub, map_zero, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_zero] at h2
    have h3 := (smul_eq_zero.1 h2).resolve_left (tpow_ne o)
    rw [hz0, smT] at h3
    exact sub_eq_zero.1 h3
  have hT1 := T_ne (p := p) h1Γ
  obtain ⟨c, hc⟩ : ∃ c : KK p, (s z0 : KK p) = T p 1 * c := ⟨(T p 1)⁻¹ * s z0, by
    rw [mul_inv_cancel_left₀ hT1]⟩
  have key2 : ∀ z, (s z : KK p) = u z • c := fun z => by
    apply mul_left_cancel₀ hT1
    rw [key, hc, mul_smul_comm]
  have k1 : ∀ ε ∈ expGroup p, 0 < ε → T p ε * c ∈ J p r := by
    intro ε hε h0
    obtain ⟨z, hz⟩ := hu.2 ⟨ε, hε, h0.le⟩ h0 1
    rw [smul_eq_mul, mul_one] at hz
    have h2 := key2 z
    rw [hz, smT] at h2
    change _ = T p ε * c at h2
    rw [← h2]
    exact (s z).2
  have k2 : ∀ ε ∈ expGroup p, 0 < ε → ∀ a ∈ expGroup p, r < a → ∃ ρ : PerfPoly p, T p (ε + a) = ρ • c := by
    intro ε hε h0 a ha hra
    obtain ⟨z, hz⟩ := hs.2 ⟨ε, hε, h0.le⟩ h0 ⟨T p a, T_mem_J ha hra⟩
    have h2 := key2 z
    rw [hz, Submodule.coe_smul, smT] at h2
    exact ⟨u z, by rw [T_add hε ha]; exact h2⟩
  obtain ⟨a', ha', hra', _⟩ := dense (p := p) (lt_add_one r)
  obtain ⟨σ, hσ⟩ := k2 1 h1Γ one_pos a' ha' hra'
  obtain ⟨a, ha, hra, ρ, hρ⟩ := mem_J (k1 1 h1Γ one_pos)
  have hx : 1 + (1 + a') - a ∈ expGroup p :=
    (expGroup p).sub_mem ((expGroup p).add_mem h1Γ ((expGroup p).add_mem h1Γ ha')) ha
  have h2 : algebraMap (PerfPoly p) (KK p) ρ * algebraMap (PerfPoly p) (KK p) σ = T p (1 + (1 + a') - a) := by
    apply mul_right_cancel₀ (T_ne ha)
    rw [← T_add hx ha, sub_add_cancel, T_add h1Γ ((expGroup p).add_mem h1Γ ha'), hσ]
    rw [Algebra.smul_def] at hρ ⊢
    linear_combination (-(algebraMap (PerfPoly p) (KK p) σ)) * hρ
  obtain ⟨t, ht, v, hv, hvt⟩ := T_dvd hx ρ σ h2
  obtain ⟨v, rfl⟩ := hv
  have hγ : t + a - 1 ∈ expGroup p := (expGroup p).sub_mem ((expGroup p).add_mem ht ha) h1Γ
  have hcγ : c = (v : PerfPoly p) • T p (t + a - 1) := by
    apply mul_left_cancel₀ hT1
    rw [hρ, mul_smul_comm, ← T_add h1Γ hγ, Algebra.smul_def, hvt, smul_mul_assoc, ← T_add ht ha]
    congr 2; ring
  have hcγ' : T p (t + a - 1) = ((v⁻¹ : (PerfPoly p)ˣ) : PerfPoly p) • c := by
    rw [hcγ, smul_smul, Units.inv_mul, one_smul]
  have hfin : r = t + a - 1 := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨ε, hε, h0, h1⟩ := dense (p := p) (sub_pos.2 hlt)
      have h3 : T p (ε + (t + a - 1)) ∈ J p r := by
        rw [T_add hε hγ, hcγ', mul_smul_comm]
        exact Submodule.smul_mem _ _ (k1 ε hε h0)
      have := (T_mem_J_iff ((expGroup p).add_mem hε hγ)).1 h3
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, hb, h0, h1⟩ := dense (p := p) hlt
      obtain ⟨ε, hε, h0', h1'⟩ := dense (p := p) (sub_pos.2 h1)
      obtain ⟨τ, hτ⟩ := k2 ε hε h0' b hb h0
      rw [hcγ, smul_smul] at hτ
      have := T_le_of ((expGroup p).add_mem hε hb) hγ _ hτ
      linarith
  rw [hfin]; exact hγ

lemma exists_J (h : cls p M * cls p N = 1) : ∃ r : ℝ, cls p (J p r) = cls p M := by
  rw [← cls_tensor, ← cls_one] at h
  obtain ⟨Q, f, g, hf, hg⟩ := cls_roof h
  obtain ⟨l, h1, h2⟩ := toK hf hg
  obtain ⟨d, r, hd, h3, h4⟩ := classify _ h2
  refine ⟨r, (cls_J_scale _ d r hd h3 h4).trans (cls_eq (f := l.rangeRestrict) ⟨fun a ha x hx =>
    h1 a ha x (congrArg Subtype.val hx), fun a ha y => ?_⟩).symm⟩
  obtain ⟨x, hx⟩ := l.surjective_rangeRestrict (tpow p a • y)
  exact ⟨x, hx⟩

end D
end P471751

open P471751 in
theorem OMA.solution : type_of% @OMA.S_mo_471751_c2.main := by
  intro p _
  let f : Multiplicative ℝ →* Skeleton (AlmostMod p) :=
    { toFun := fun r => cls p (J p r.toAdd)
      map_one' := cls_J_zero
      map_mul' := fun r s => cls_J_add _ _ }
  let F : ℝ →+ Additive (AlmostPic p) := MonoidHom.toAdditiveRight f.toHomUnits
  have hF : ∀ r : ℝ, (((F r).toMul : AlmostPic p) : Skeleton (AlmostMod p)) = cls p (J p r) := fun r => rfl
  have hker : F.ker = expGroup p := by
    ext r
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h
      apply mem_of_cls
      rw [← hF, h]; rfl
    · intro h
      apply Additive.toMul.injective
      apply Units.ext
      rw [hF, cls_J_of_mem h]; rfl
  let G : ℝ ⧸ expGroup p →+ Additive (AlmostPic p) := QuotientAddGroup.lift (expGroup p) F hker.ge
  have hG : ∀ r : ℝ, G (r : ℝ ⧸ expGroup p) = F r := fun r => rfl
  have hinj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [hG] at hx
      rw [QuotientAddGroup.eq_zero_iff, ← hker]
      exact hx
  have hsurj : Function.Surjective G := by
    intro x
    obtain ⟨M, hM⟩ := cls_surj (x.toMul : Skeleton (AlmostMod p))
    obtain ⟨N, hN⟩ := cls_surj ((x.toMul⁻¹ : AlmostPic p) : Skeleton (AlmostMod p))
    obtain ⟨r, hr⟩ := exists_J (M := M) (N := N) (by rw [← hM, ← hN, Units.mul_inv])
    refine ⟨(r : ℝ ⧸ expGroup p), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    rw [hG, hF, hr, hM]
  refine ⟨MulEquiv.ofBijective (AddMonoidHom.toMultiplicativeLeft G) ⟨hinj, hsurj⟩, fun r hr => ?_⟩
  exact (cls_ideal hr).symm
