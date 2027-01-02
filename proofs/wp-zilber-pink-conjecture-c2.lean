import OMAStatements.S_wp_zilber_pink_conjecture_c2
import Mathlib

namespace OMAProof.S_wp_zilber_pink_conjecture_c2

open OMA.S_wp_zilber_pink_conjecture_c2
open Polynomial

theorem torsion_norm {p : ℂ × ℂ} (h : p ∈ torsion) : ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 := by
  obtain ⟨m, hm, h1, h2⟩ := h
  exact ⟨Complex.norm_eq_one_of_pow_eq_one h1 hm.ne', Complex.norm_eq_one_of_pow_eq_one h2 hm.ne'⟩

/-- The reflected equation in one variable. -/
theorem refl_one (f : ℂ[X]) : ∃ (g : ℂ[X]) (a : ℕ), ∀ x : ℂ, x ≠ 0 →
    g.eval x = x ^ a * starRingEnd ℂ (f.eval (starRingEnd ℂ x)⁻¹) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, a, hg⟩ := hp
    obtain ⟨k, b, hk⟩ := hq
    refine ⟨g * X ^ b + k * X ^ a, a + b, fun x hx => ?_⟩
    simp only [eval_add, eval_mul, eval_pow, eval_X, map_add, hg x hx, hk x hx]
    ring
  | monomial n c =>
    refine ⟨C (starRingEnd ℂ c), n, fun x hx => ?_⟩
    simp only [eval_C, eval_monomial, map_mul, map_pow, map_inv₀, Complex.conj_conj]
    have : x ^ n * x⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination (-(starRingEnd ℂ) c) * this

theorem refl_two (f : Polynomial (Polynomial ℂ)) : ∃ (g : Polynomial (Polynomial ℂ)) (a b : ℕ), ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
    g.evalEval x y = x ^ a * y ^ b * starRingEnd ℂ (f.evalEval (starRingEnd ℂ x)⁻¹ (starRingEnd ℂ y)⁻¹) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, a, b, hg⟩ := hp
    obtain ⟨k, a', b', hk⟩ := hq
    refine ⟨g * (C (X ^ a') * X ^ b') + k * (C (X ^ a) * X ^ b), a + a', b + b', fun x y hx hy => ?_⟩
    simp only [evalEval_add, evalEval_mul, evalEval_pow, evalEval_X, evalEval_C, eval_pow, eval_X, map_add,
      hg x y hx hy, hk x y hx hy]
    ring
  | monomial n c =>
    obtain ⟨g, a, hg⟩ := refl_one c
    refine ⟨C g, a, n, fun x y hx hy => ?_⟩
    have h1 : (monomial n c).evalEval (starRingEnd ℂ x)⁻¹ (starRingEnd ℂ y)⁻¹ =
        c.eval (starRingEnd ℂ x)⁻¹ * (starRingEnd ℂ y)⁻¹ ^ n := by
      rw [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
    rw [evalEval_C, hg x hx, h1]
    simp only [map_mul, map_pow, map_inv₀, Complex.conj_conj]
    have : y ^ n * y⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
    linear_combination (-(x ^ a * starRingEnd ℂ (c.eval (starRingEnd ℂ x)⁻¹))) * this

/-- A curve and another polynomial without common factor: finitely many first coordinates. -/
theorem first_coord {f g : Polynomial (Polynomial ℂ)} (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    ∃ r : ℂ[X], r ≠ 0 ∧ ∀ x y, f.evalEval x y = 0 → g.evalEval x y = 0 → r.eval x = 0 := by
  by_cases hd : f.natDegree = 0
  · obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hd
    refine ⟨r, ?_, fun x y h _ => by rwa [evalEval_C] at h⟩
    rintro rfl
    exact hf.ne_zero (by simp)
  · have hp := hf.isPrimitive hd
    have hirr := (hp.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℂ[X])).1 hf
    have hnd : ¬ f.map (algebraMap ℂ[X] (FractionRing ℂ[X])) ∣ g.map (algebraMap ℂ[X] (FractionRing ℂ[X])) :=
      fun h => hfg (hp.dvd_of_fraction_map_dvd_fraction_map h)
    have hc := (hirr.coprime_iff_not_dvd).2 hnd
    have hinj : Function.Injective (algebraMap ℂ[X] (FractionRing ℂ[X])) := IsFractionRing.injective _ _
    refine ⟨resultant f g, ?_, ?_⟩
    · intro h0
      have h1 : resultant (f.map (algebraMap ℂ[X] (FractionRing ℂ[X]))) (g.map (algebraMap ℂ[X] (FractionRing ℂ[X]))) = 0 := by
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map, h0, map_zero]
      exact (resultant_eq_zero_iff.1 h1).2 hc
    · intro x y h1 h2
      obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hd)
      have := congrArg (evalEval x y) e
      rw [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, evalEval_C] at this
      rw [← this]; ring

theorem common {f g : Polynomial (Polynomial ℂ)} (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    {p : ℂ × ℂ | f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0}.Finite := by
  obtain ⟨r, hr, h⟩ := first_coord hf hfg
  have hfib : ∀ x : ℂ, {y : ℂ | f.evalEval x y = 0 ∧ g.evalEval x y = 0}.Finite := by
    intro x
    have key : ∀ q : Polynomial (Polynomial ℂ), q.map (evalRingHom x) = 0 → C (X - C x) ∣ q := by
      intro q hq
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [dvd_iff_isRoot, IsRoot.def]
      have := congrArg (fun q => coeff q i) hq
      simpa using this
    have hev : ∀ (q : Polynomial (Polynomial ℂ)) (y : ℂ), q.evalEval x y = (q.map (evalRingHom x)).eval y := by
      intro q y
      rw [eval_map, eval₂_evalRingHom]
    by_cases h1 : f.map (evalRingHom x) = 0
    · have hg : g.map (evalRingHom x) ≠ 0 := by
        intro h2
        obtain ⟨u, hu⟩ := key f h1
        rcases hf.isUnit_or_isUnit hu with h3 | h3
        · rw [isUnit_C] at h3
          exact (irreducible_X_sub_C x).not_isUnit h3
        · apply hfg
          rw [hu]
          exact (h3.mul_right_dvd).2 (key g h2)
      refine (finite_setOfPred_isRoot hg).subset fun y hy => ?_
      have := hy.2
      rw [hev] at this; exact this
    · refine (finite_setOfPred_isRoot h1).subset fun y hy => ?_
      have := hy.1
      rw [hev] at this; exact this
  refine ((finite_setOfPred_isRoot hr).biUnion fun x _ => (hfib x).image fun y => (x, y)).subset ?_
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  simp only [Set.mem_iUnion]
  exact ⟨x, h x y h1 h2, y, ⟨h1, h2⟩, rfl⟩

theorem refl_refl (p : ℂ × ℂ) : circleInv (circleInv p) = p := by
  ext <;> simp [circleInv]

theorem partOne (f : Polynomial (Polynomial ℂ)) (hf : Irreducible f) (hV : circleInv '' curve f ≠ curve f) :
    {p ∈ curve f | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}.Finite ∧ (curve f ∩ torsion).Finite := by
  obtain ⟨g, a, b, hg⟩ := refl_two f
  have hmem : ∀ p : ℂ × ℂ, p.1 ≠ 0 → p.2 ≠ 0 → (g.evalEval p.1 p.2 = 0 ↔ circleInv p ∈ curve f) := by
    intro p h1 h2
    rw [hg _ _ h1 h2]
    simp [curve, circleInv, h1, h2]
  have hfg : ¬ f ∣ g := by
    rintro ⟨u, hu⟩
    have hsub : ∀ p ∈ curve f, circleInv p ∈ curve f := by
      intro p hp
      rw [← hmem p hp.1 hp.2.1, hu, evalEval_mul, hp.2.2, zero_mul]
    apply hV
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hsub q hq
    · intro hp; exact ⟨circleInv p, hsub p hp, refl_refl p⟩
  have h1 : {p ∈ curve f | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}.Finite := by
    refine (common hf hfg).subset ?_
    rintro p ⟨hp, n1, n2⟩
    refine ⟨hp.2.2, (hmem p hp.1 hp.2.1).2 ?_⟩
    have e : ∀ z : ℂ, ‖z‖ = 1 → (starRingEnd ℂ z)⁻¹ = z := by
      intro z hz
      have h1 : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
      exact inv_eq_of_mul_eq_one_left h1
    have : circleInv p = p := by
      ext1
      · exact e _ n1
      · exact e _ n2
    rw [this]; exact hp
  exact ⟨h1, h1.subset fun p hp => ⟨hp.1, torsion_norm hp.2⟩⟩

theorem line {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : ∃ p q : ℂ × ℂ,
    {p : ℂ × ℂ | a * p.1 + b * p.2 = c} ∩ torsion ⊆ {p, q} := by
  rcases ({p : ℂ × ℂ | a * p.1 + b * p.2 = c} ∩ torsion).eq_empty_or_nonempty with h | ⟨p, hp, hpt⟩
  · exact ⟨0, 0, by rw [h]; exact Set.empty_subset _⟩
  have hcc : starRingEnd ℂ c ≠ 0 := by simpa using hc
  let u' : ℂ := starRingEnd ℂ (a * p.1 * starRingEnd ℂ c) / starRingEnd ℂ c
  refine ⟨p, (u' / a, (c - u') / b), ?_⟩
  rintro q ⟨hq, hqt⟩
  simp only [Set.mem_ofPred_eq] at hp hq
  have hsnd : ∀ {r s : ℂ × ℂ}, a * r.1 + b * r.2 = c → a * s.1 + b * s.2 = c → r.1 = s.1 → r = s := by
    intro r s hr hs h
    ext1
    · exact h
    · apply mul_left_cancel₀ hb
      rw [h] at hr
      linear_combination hr - hs
  have key : ∀ {r : ℂ × ℂ}, a * r.1 + b * r.2 = c → r ∈ torsion →
      Complex.normSq (a * r.1 * starRingEnd ℂ c) = Complex.normSq a * Complex.normSq c ∧
      2 * (a * r.1 * starRingEnd ℂ c).re = Complex.normSq a + Complex.normSq c - Complex.normSq b := by
    intro r hr ht
    obtain ⟨n1, n2⟩ := torsion_norm ht
    have e1 : Complex.normSq r.1 = 1 := by rw [Complex.normSq_eq_norm_sq, n1]; norm_num
    have e2 : Complex.normSq r.2 = 1 := by rw [Complex.normSq_eq_norm_sq, n2]; norm_num
    constructor
    · rw [map_mul, map_mul, e1, Complex.normSq_conj]; ring
    · have h1 : b * r.2 = c - a * r.1 := by linear_combination hr
      have h2 := congrArg Complex.normSq h1
      rw [map_mul, e2, Complex.normSq_sub, map_mul, e1] at h2
      have h3 : (c * starRingEnd ℂ (a * r.1)).re = (a * r.1 * starRingEnd ℂ c).re := by
        rw [← Complex.conj_re]; simp [mul_comm]
      rw [h3] at h2
      linarith
  obtain ⟨n1, r1⟩ := key hp hpt
  obtain ⟨n2, r2⟩ := key hq hqt
  set z := a * p.1 * starRingEnd ℂ c with hz
  set w := a * q.1 * starRingEnd ℂ c with hw
  have hre : w.re = z.re := by linarith
  have him : (w.im - z.im) * (w.im + z.im) = 0 := by
    rw [← n2, Complex.normSq_apply, Complex.normSq_apply, hre] at n1
    linear_combination -n1
  rcases mul_eq_zero.1 him with h | h
  · left
    have h1 : w = z := Complex.ext hre (by linarith)
    have h2 : a * q.1 = a * p.1 := mul_right_cancel₀ hcc h1
    exact hsnd hq hp (mul_left_cancel₀ ha h2)
  · right
    have h1 : w = starRingEnd ℂ z := Complex.ext (by simpa using hre) (by simp; linarith)
    have h2 : a * q.1 = u' := by
      rw [eq_div_iff hcc]; exact h1
    refine hsnd hq ?_ ?_
    · simp only; field_simp; ring
    · simp only; rw [← h2]; field_simp

theorem pair_card (p q : ℂ × ℂ) : ({p, q} : Set (ℂ × ℂ)).ncard ≤ 2 := by
  refine (Set.ncard_insert_le p {q}).trans ?_
  simp

theorem partTwo (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ({p : ℂ × ℂ | a * p.1 + b * p.2 = c} ∩ torsion).Finite ∧
      ({p : ℂ × ℂ | a * p.1 + b * p.2 = c} ∩ torsion).ncard ≤ 2 := by
  obtain ⟨p, q, h⟩ := line ha hb hc
  have hf : ({p, q} : Set (ℂ × ℂ)).Finite := by simp
  exact ⟨hf.subset h, (Set.ncard_le_ncard h hf).trans (pair_card p q)⟩

end OMAProof.S_wp_zilber_pink_conjecture_c2

theorem OMA.solution : type_of% @OMA.S_wp_zilber_pink_conjecture_c2.main :=
  ⟨OMAProof.S_wp_zilber_pink_conjecture_c2.partOne, OMAProof.S_wp_zilber_pink_conjecture_c2.partTwo⟩
