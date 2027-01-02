import OMAReductions.R_mo_430934_c2_R1
import Mathlib

open OMA.S_mo_430934_c2 MvPolynomial

namespace OMA.P_mo_430934_c2_R1

lemma eval_scale {n d : ℕ} {f : Forms n} (hf : f.IsHomogeneous d)
    (x : Vec n) (t : ℂ) : eval (t • x) f = t ^ d * eval x f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [eval_monomial, eval_monomial]
  have hd := hf (mem_support_iff.mp hm)
  have hp : ∏ i ∈ m.support, t ^ m i = t ^ d := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hd
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, hp]
  ring

noncomputable def translate {n : ℕ} (v : Vec n) : Forms n →+* Forms n :=
  eval₂Hom C (fun i => X i + C (v i))

lemma eval_translate {n : ℕ} (u v : Vec n) (f : Forms n) :
    eval u (translate v f) = eval (u + v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    simp [translate]

lemma secant_prime {n : ℕ} {S : Set (Vec n)} (hS : ProjectiveCone S)
    {f g : Forms n} (h : SecantEquation S (f * g)) :
    SecantEquation S f ∨ SecantEquation S g := by
  have hp := hS.2.2.2
  by_cases hf : SecantEquation S f
  · exact Or.inl hf
  right
  unfold SecantEquation at hf ⊢
  push Not at hf
  obtain ⟨a, ha, b, hb, hab⟩ := hf
  intro u hu v hv
  have hrow : ∀ x ∈ S, eval (x + b) f ≠ 0 → eval (x + v) g = 0 := by
    intro x hx hxb
    have hh : VanishesOn S (translate x f * translate x g) := by
      intro y hy
      rw [← map_mul, eval_translate]
      exact h y hy x hx
    rcases hp _ _ hh with hfx | hgx
    · exact (hxb (by rw [add_comm x b, ← eval_translate]; exact hfx b hb)).elim
    · rw [add_comm x v, ← eval_translate]
      exact hgx v hv
  have hh : VanishesOn S (translate b f * translate v g) := by
    intro x hx
    rw [map_mul, eval_translate, eval_translate]
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hrow x hx))
  rcases hp _ _ hh with hfb | hgv
  · exact (hab (by rw [← eval_translate]; exact hfb a ha)).elim
  · rw [← eval_translate]
    exact hgv u hu

noncomputable def linePoly {n : ℕ} (u v : Vec n) : Forms n →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))

lemma linePoly_X {n : ℕ} (u v : Vec n) (i : Fin (n + 1)) :
    linePoly u v (X i) = Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i) := by
  unfold linePoly
  exact eval₂Hom_X' _ _ _

lemma eval_linePoly {n : ℕ} (u v : Vec n) (f : Forms n) (t : ℂ) :
    Polynomial.eval t (linePoly u v f) = eval (u + t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hf, linePoly_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma linePoly_zero {n : ℕ} (u v : Vec n) (f : Forms n)
    (h : ∀ t : ℂ, eval (u + t • v) f = 0) : linePoly u v f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_linePoly, h, Polynomial.eval_zero]

lemma deriv_linePoly {n : ℕ} (u v : Vec n) (f : Forms n) :
    Polynomial.eval 0 (Polynomial.derivative (linePoly u v f)) =
      ∑ i, v i * eval u (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add f g hf hg =>
    simp only [map_add, Polynomial.eval_add, hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f j hf =>
    have hd : Polynomial.eval 0 (Polynomial.derivative (linePoly u v (X j))) = v j := by
      rw [linePoly_X]
      simp
    have h0 : Polynomial.eval 0 (linePoly u v (X j)) = u j := by
      rw [linePoly_X]
      simp
    have h0f : Polynomial.eval 0 (linePoly u v f) = eval u f := by
      rw [eval_linePoly, zero_smul, add_zero]
    have hR : ∑ i, v i * eval u (pderiv i (f * X j)) =
        (∑ i, v i * eval u (pderiv i f)) * u j + eval u f * v j := by
      simp only [pderiv_mul, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      · rw [Finset.sum_eq_single j]
        · rw [pderiv_X_self, map_one]
          ring
        · intro i _ hij
          rw [pderiv_X_of_ne (Ne.symm hij), map_zero]
          ring
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hf, hd, h0, h0f, hR]

noncomputable def dir {n : ℕ} (p : Vec n) (g : Forms n) : Forms n :=
  ∑ i, C (p i) * pderiv i g

lemma eval_dir {n : ℕ} (p x : Vec n) (g : Forms n) :
    eval x (dir p g) = ∑ i, p i * eval x (pderiv i g) := by
  simp [dir]

lemma dir_zero_of_line {n : ℕ} (p x : Vec n) (g : Forms n)
    (h : ∀ s : ℂ, eval (x + s • p) g = 0) : eval x (dir p g) = 0 := by
  rw [eval_dir, ← deriv_linePoly, linePoly_zero _ _ _ h]
  simp

lemma dir_mul {n : ℕ} (p : Vec n) (a b : Forms n) :
    dir p (a * b) = dir p a * b + a * dir p b := by
  unfold dir
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pderiv_mul]
  ring

lemma dir_pow {n : ℕ} (p : Vec n) (a : Forms n) (k : ℕ) :
    dir p (a ^ (k + 1)) = ((k + 1 : ℕ) : Forms n) * a ^ k * dir p a := by
  unfold dir
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(pderiv i).leibniz_pow]
  simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
  ring

lemma pderiv_deg {n : ℕ} (i : Fin (n + 1)) (g : Forms n) :
    (pderiv i g).totalDegree ≤ g.totalDegree - 1 := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le (fun m hm => ?_)
  rw [pderiv_monomial]
  by_cases h : m i = 0
  · simp [h]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
    have e : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    have hs := le_totalDegree hm
    rw [← e, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at hs
    exact Nat.le_sub_of_add_le hs

lemma dir_deg {n : ℕ} (p : Vec n) (g : Forms n) (h : dir p g ≠ 0) :
    (dir p g).totalDegree < g.totalDegree := by
  have hpos : g.totalDegree ≠ 0 := by
    intro h0
    apply h
    rw [totalDegree_eq_zero_iff_eq_C.mp h0]
    simp [dir]
  have hle : (dir p g).totalDegree ≤ g.totalDegree - 1 := by
    refine totalDegree_finsetSum_le (fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact pderiv_deg i g
  omega

lemma low_dvd {n : ℕ} {f L : Forms n} (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0)
    (hd : L.totalDegree < 3) (h : f ∣ L) : L = 0 := by
  by_contra hL
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := right_ne_zero_of_mul hL
  rw [totalDegree_mul_of_isDomain hf0 hc, hf.totalDegree hf0] at hd
  omega

lemma sum_comp {n d : ℕ} (g : Forms n) (h : g.totalDegree ≤ d) :
    ∑ j ∈ Finset.range (d + 1), homogeneousComponent j g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  apply homogeneousComponent_eq_zero
  simp only [Finset.mem_range] at hj
  omega

lemma comp_van {n : ℕ} {S : Set (Vec n)} (hS : ProjectiveCone S) {g : Forms n}
    (hg : VanishesOn S g) (j : ℕ) : VanishesOn S (homogeneousComponent j g) := by
  intro x hx
  by_cases hj : j ∈ Finset.range (g.totalDegree + 1)
  · have hQ : (∑ k ∈ Finset.range (g.totalDegree + 1),
        Polynomial.C (eval x (homogeneousComponent k g)) * Polynomial.X ^ k) = 0 := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
      have h1 : eval (t • x) g = 0 := hg _ (hS.2.1 x hx t)
      rw [← sum_comp g le_rfl, map_sum] at h1
      refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) h1
      rw [eval_scale (homogeneousComponent_isHomogeneous k g)]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_comm _ _
    have hc := congrArg (fun q => Polynomial.coeff q j) hQ
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rwa [Finset.sum_ite_eq, if_pos hj] at hc
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range] at hj
    omega

lemma low_van {n : ℕ} {S : Set (Vec n)} (hS : ProjectiveCone S)
    (hlin : ∀ L : Forms n, L.IsHomogeneous 1 → VanishesOn S L → L = 0)
    {g : Forms n} (hg : VanishesOn S g) (j : ℕ) (hj : j ≤ 1) :
    homogeneousComponent j g = 0 := by
  have hv := comp_van hS hg j
  have hh := homogeneousComponent_isHomogeneous j g
  interval_cases j
  · have h0 : (homogeneousComponent 0 g).totalDegree = 0 := Nat.le_zero.mp hh.totalDegree_le
    have e := totalDegree_eq_zero_iff_eq_C.mp h0
    obtain ⟨x, hx, _⟩ := hS.1
    have := hv x hx
    rw [e, eval_C] at this
    rw [e, this, map_zero]
  · exact hlin _ hh hv

lemma lin_add {n : ℕ} {L : Forms n} (hL : L.IsHomogeneous 1) (x y : Vec n) :
    eval (x + y) L = eval x L + eval y L := by
  have e := hL.sum_X_mul_pderiv
  rw [one_smul] at e
  have hc : ∀ i, ∃ c : ℂ, pderiv i L = C c := by
    intro i
    have h0 : (pderiv i L).totalDegree = 0 := by
      have := pderiv_deg i L
      have := hL.totalDegree_le
      omega
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp h0⟩
  choose c hc using hc
  rw [← e]
  simp [hc, add_mul, Finset.sum_add_distrib]

lemma line_deg {n : ℕ} (u v : Vec n) (f : Forms n) :
    (linePoly u v f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  have e : linePoly u v (monomial m (coeff m f)) = Polynomial.C (coeff m f) *
      ∏ i ∈ m.support, (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ (m i) := by
    unfold linePoly
    rw [coe_eval₂Hom, eval₂_monomial]
    rfl
  rw [e]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_totalDegree hm)
  refine Polynomial.natDegree_pow_le.trans ?_
  have h1 : (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ 1 := by
    compute_degree
  exact (Nat.mul_le_mul_left _ h1).trans (by simp)

lemma cubic_secant {n : ℕ} {S : Set (Vec n)} {f : Forms n} (hf : f.IsHomogeneous 3)
    (hs : ∀ i, VanishesOn S (pderiv i f)) : SecantEquation S f := by
  have hv : VanishesOn S f := by
    intro x hx
    have e := congrArg (eval x) hf.sum_X_mul_pderiv
    rw [map_sum, map_nsmul] at e
    have z : ∑ i, eval x (X i * pderiv i f) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [map_mul, hs i x hx, mul_zero])
    rw [z, nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  intro u hu v hv'
  have p0 : ∀ a ∈ S, ∀ b : Vec n, Polynomial.eval 0 (linePoly a b f) = 0 := by
    intro a ha b
    rw [eval_linePoly, zero_smul, add_zero]
    exact hv a ha
  have p1 : ∀ a ∈ S, ∀ b : Vec n,
      Polynomial.eval 0 (Polynomial.derivative (linePoly a b f)) = 0 := by
    intro a ha b
    rw [deriv_linePoly]
    exact Finset.sum_eq_zero (fun i _ => by rw [hs i a ha, mul_zero])
  have c0 : (linePoly u v f).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact p0 u hu v
  have c1 : (linePoly u v f).coeff 1 = 0 := by
    have := p1 u hu v
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at this
    simpa using this
  have hd : (linePoly u v f).natDegree < 4 :=
    Nat.lt_succ_of_le ((line_deg u v f).trans hf.totalDegree_le)
  have ex : ∀ t : ℂ, eval (u + t • v) f =
      (linePoly u v f).coeff 2 * t ^ 2 + (linePoly u v f).coeff 3 * t ^ 3 := by
    intro t
    rw [← eval_linePoly, Polynomial.eval_eq_sum_range' hd]
    simp [Finset.sum_range_succ, c0, c1]
  have hq : linePoly v u f = Polynomial.C ((linePoly u v f).coeff 2) * Polynomial.X
      + Polynomial.C ((linePoly u v f).coeff 3) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs0
    have hs' : s ≠ 0 := by simpa using hs0
    have e : v + s • u = s • (u + s⁻¹ • v) := by
      rw [smul_add, smul_inv_smul₀ hs', add_comm]
    show Polynomial.eval s _ = Polynomial.eval s _
    rw [eval_linePoly, e, eval_scale hf, ex]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
  have c3 : (linePoly u v f).coeff 3 = 0 := by
    have := p0 v hv' u
    rw [hq] at this
    simpa using this
  have c2 : (linePoly u v f).coeff 2 = 0 := by
    have := p1 v hv' u
    rw [hq] at this
    simpa using this
  have := ex 1
  rw [one_smul, c2, c3] at this
  simpa using this

noncomputable def shift {n : ℕ} (p : Vec n) : Forms n →+* Polynomial (Forms n) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (p i)))

lemma eval_shift {n : ℕ} (p z : Vec n) (s : ℂ) (f : Forms n) :
    Polynomial.eval₂RingHom (eval z) s (shift p f) = eval (z + s • p) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    congr 1
    simp [shift]
    ring

noncomputable def sig {n : ℕ} (p : Vec n) : Polynomial (Forms n) →+* Polynomial (Forms n) :=
  Polynomial.eval₂RingHom (shift p) Polynomial.X

lemma sig_inv {n : ℕ} (p q : Vec n) (h : ∀ i, q i = -p i) :
    (sig q).comp (sig p) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [sig, shift]
    · intro i
      simp [sig, shift, h]
      ring
  · simp [sig]

noncomputable def sigE {n : ℕ} (p : Vec n) : Polynomial (Forms n) ≃+* Polynomial (Forms n) :=
  RingEquiv.ofRingHom (sig p) (sig (-p)) (sig_inv (-p) p (fun i => by simp))
    (sig_inv p (-p) (fun i => by simp))

lemma sigE_C {n : ℕ} (p : Vec n) (f : Forms n) : sigE p (Polynomial.C f) = shift p f := by
  show sig p (Polynomial.C f) = shift p f
  simp [sig]

lemma full_dvd {n : ℕ} {S : Set (Vec n)} {p : Vec n} (hfull : FullInnerProjection S p)
    {f g : Forms n} (hirr : Irreducible f) (hf : SecantEquation S f)
    (hg : SecantEquation S g) : f ∣ g := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hF : Irreducible (shift p f) := by
    rw [← sigE_C]
    exact (MulEquiv.irreducible_iff (sigE p)).mpr (Polynomial.prime_C_iff.mpr hirr.prime).irreducible
  have hdeg : (shift p f).natDegree ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    have key : ∀ (z : Vec n) (s : ℂ), eval (z + s • p) f = eval z c := by
      intro z s
      rw [← eval_shift, ← hc]
      simp
    apply hirr.ne_zero
    apply hfull
    intro u hu v hv t
    have k0 := key (u + v) 0
    rw [zero_smul, add_zero] at k0
    rw [key, ← k0]
    exact hf u hu v hv
  have hprim := hF.isPrimitive hdeg
  letI : NormalizedGCDMonoid (Forms n) := Classical.choice inferInstance
  have hFK := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (Forms n))).mp hF
  have hG0 : shift p g ≠ 0 := by
    rw [← sigE_C]
    intro h
    apply hg0
    have := (sigE p).injective (h.trans (map_zero (sigE p)).symm)
    exact Polynomial.C_eq_zero.mp this
  have hdvd : shift p f ∣ shift p g := by
    by_cases hK : (shift p f).map (algebraMap (Forms n) (FractionRing (Forms n))) ∣
        (shift p g).map (algebraMap (Forms n) (FractionRing (Forms n)))
    · have e := (shift p g).eq_C_content_mul_primPart
      have hc : (shift p g).content ≠ 0 := by
        rwa [Ne, Polynomial.content_eq_zero_iff]
      have hu : IsUnit (Polynomial.C (algebraMap (Forms n) (FractionRing (Forms n))
          (shift p g).content)) := by
        apply Polynomial.isUnit_C.mpr
        apply isUnit_iff_ne_zero.mpr
        exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
      rw [e, Polynomial.map_mul, Polynomial.map_C, hu.dvd_mul_left] at hK
      have := (hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Forms n))).mpr hK
      rw [e]
      exact dvd_mul_of_dvd_right this _
    · exfalso
      obtain ⟨a, b, hab⟩ := hFK.coprime_iff_not_dvd.mpr hK
      obtain ⟨da, hA⟩ := IsLocalization.integerNormalization_map_to_map
        (nonZeroDivisors (Forms n)) a
      obtain ⟨db, hB⟩ := IsLocalization.integerNormalization_map_to_map
        (nonZeroDivisors (Forms n)) b
      set A := IsLocalization.integerNormalization (nonZeroDivisors (Forms n)) a
      set B := IsLocalization.integerNormalization (nonZeroDivisors (Forms n)) b
      have key : Polynomial.C (db : Forms n) * A * shift p f
          + Polynomial.C (da : Forms n) * B * shift p g
          = Polynomial.C ((da : Forms n) * (db : Forms n)) := by
        apply Polynomial.map_injective (algebraMap (Forms n) (FractionRing (Forms n)))
          (IsFractionRing.injective _ _)
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, map_mul]
        simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
        linear_combination (Polynomial.C (algebraMap (Forms n) (FractionRing (Forms n)) da) *
          Polynomial.C (algebraMap (Forms n) (FractionRing (Forms n)) db)) * hab
      have hd : (da : Forms n) * (db : Forms n) = 0 := by
        apply hfull
        intro u hu v hv t
        have e := congrArg (Polynomial.eval₂RingHom (eval (u + v + t • p)) (-t)) key
        have back : u + v + t • p + (-t) • p = u + v := by
          rw [neg_smul, add_neg_cancel_right]
        rw [map_add, map_mul, map_mul (Polynomial.eval₂RingHom (eval (u + v + t • p)) (-t))
          (Polynomial.C (da : Forms n) * B), eval_shift, eval_shift, back,
          hf u hu v hv, hg u hu v hv, mul_zero, mul_zero, add_zero] at e
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at e
        exact e.symm
      exact mul_ne_zero (nonZeroDivisors.coe_ne_zero da) (nonZeroDivisors.coe_ne_zero db) hd
  rw [← sigE_C, ← sigE_C, map_dvd_iff] at hdvd
  simpa using map_dvd (Polynomial.evalRingHom (0 : Forms n)) hdvd

end OMA.P_mo_430934_c2_R1

open OMA.P_mo_430934_c2_R1 in
theorem OMA.solution : OMA.R_mo_430934_c2_R1.H2 := by
  unfold OMA.R_mo_430934_c2_R1.H2
  intro n S hn hS
  have zS : (0 : Vec n) ∈ S := by
    obtain ⟨x, hx, _⟩ := hS.1
    have := hS.2.1 x hx 0
    rwa [zero_smul] at this
  have sv : ∀ g : Forms n, SecantEquation S g → VanishesOn S g := by
    intro g hg x hx
    have := hg x hx 0 zS
    rwa [add_zero] at this
  constructor
  · rintro ⟨f, hf, hirr, heq⟩
    have hsec : SecantEquation S f := (heq f).mpr dvd_rfl
    have lin : ∀ c : Fin (n + 1) → ℂ, (∀ x ∈ S, ∑ i, c i * x i = 0) → ∀ i, c i = 0 := by
      intro c hc i
      set L : Forms n := ∑ i, C (c i) * X i with hLdef
      have hL : L.IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X (c i) i)
      have hLs : SecantEquation S L := by
        intro u hu v hv
        simp [hLdef, mul_add, Finset.sum_add_distrib, hc u hu, hc v hv]
      have hL0 : L = 0 := low_dvd hf hirr.ne_zero
        (lt_of_le_of_lt hL.totalDegree_le (by norm_num)) ((heq L).mp hLs)
      have := congrArg (eval (Pi.single i (1 : ℂ))) hL0
      simpa [hLdef, Pi.single_apply] using this
    have hsing : ∀ i, VanishesOn S (pderiv i f) := by
      intro i u hu
      refine lin (fun i => eval u (pderiv i f)) (fun v hv => ?_) i
      have h0 : ∀ t : ℂ, eval (u + t • v) f = 0 := fun t => hsec u hu _ (hS.2.1 v hv t)
      have := dir_zero_of_line v u f h0
      rw [eval_dir] at this
      simpa [mul_comm] using this
    have hex : ∃ p ∈ S, dir p f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hz : ∀ i, pderiv i f = 0 := by
        intro i
        apply MvPolynomial.funext
        intro x
        rw [map_zero]
        refine lin (fun i => eval x (pderiv i f)) (fun v hv => ?_) i
        have := congrArg (eval x) (hcon v hv)
        rw [eval_dir, map_zero] at this
        simpa [mul_comm] using this
      have e := hf.sum_X_mul_pderiv
      simp only [hz, mul_zero, Finset.sum_const_zero] at e
      exact hirr.ne_zero ((smul_eq_zero.mp e.symm).resolve_left (by norm_num))
    obtain ⟨p, hp, hDf⟩ := hex
    refine ⟨⟨f, hf, hirr.ne_zero, hsing⟩, p, hp, ?_, ?_⟩
    · intro h
      apply hDf
      simp [dir, h]
    · intro g hg
      induction hd : g.totalDegree using Nat.strong_induction_on generalizing g with
      | _ d ih =>
        by_contra hg0
        have hDg : dir p g = 0 := by
          by_contra hne
          refine hne (ih _ (hd ▸ dir_deg p g hne) (dir p g) ?_ rfl)
          intro u hu v hv t
          apply dir_zero_of_line
          intro s
          rw [add_assoc, ← add_smul]
          exact hg u hu v hv (t + s)
        have hgs : SecantEquation S g := by
          intro u hu v hv
          simpa using hg u hu v hv 0
        have hfg : f ∣ g := (heq g).mp hgs
        obtain ⟨m, h, hnd, e⟩ := WfDvdMonoid.max_power_factor hg0 hirr
        cases m with
        | zero =>
          rw [pow_zero, one_mul] at e
          exact hnd (e ▸ hfg)
        | succ k =>
          rw [e, dir_mul, dir_pow] at hDg
          have h2 : f ^ k * (((k + 1 : ℕ) : Forms n) * (h * dir p f) + f * dir p h) = 0 := by
            rw [← hDg]
            ring
          have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hirr.ne_zero)
          have h4 : f ∣ ((k + 1 : ℕ) : Forms n) * (h * dir p f) := by
            rw [eq_neg_of_add_eq_zero_left h3]
            exact (dvd_mul_right _ _).neg_right
          have hu : IsUnit (((k + 1 : ℕ) : Forms n)) := by
            rw [← map_natCast (C : ℂ →+* Forms n)]
            exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).map C
          rw [hu.dvd_mul_left] at h4
          rcases hirr.prime.dvd_or_dvd h4 with h5 | h5
          · exact hnd h5
          · have hDh : (dir p f).IsHomogeneous 2 := by
              refine IsHomogeneous.sum _ _ _ (fun i _ => ?_)
              exact IsHomogeneous.C_mul (hf.pderiv (i := i)) _
            exact hDf (low_dvd hf hirr.ne_zero
              (lt_of_le_of_lt hDh.totalDegree_le (by norm_num)) h5)
  · rintro ⟨⟨f, hf, hne, hsing⟩, p, hp, hp0, hfull⟩
    have hsec : SecantEquation S f := cubic_secant hf hsing
    have hlin : ∀ L : Forms n, L.IsHomogeneous 1 → VanishesOn S L → L = 0 := by
      intro L hL hv
      apply hfull
      intro u hu v hv' t
      rw [lin_add hL, lin_add hL, hv u hu, hv v hv', hv _ (hS.2.1 p hp t)]
      simp
    have key : ∀ a b : Forms n, f = a * b → SecantEquation S a → IsUnit b := by
      intro a b hab ha
      have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
      have hdeg : a.totalDegree + b.totalDegree = 3 := by
        rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab]
        exact hf.totalDegree hne
      by_cases hb : b.totalDegree = 0
      · have e := totalDegree_eq_zero_iff_eq_C.mp hb
        have hc : coeff 0 b ≠ 0 := by
          intro h
          apply hb0
          rw [e, h, map_zero]
        rw [e]
        exact (isUnit_iff_ne_zero.mpr hc).map C
      exfalso
      have hav := sv a ha
      have ea : a = homogeneousComponent 2 a := by
        conv_lhs => rw [← sum_comp a (d := 2) (by omega)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          low_van hS hlin hav 0 (by omega), low_van hS hlin hav 1 le_rfl, zero_add, zero_add]
      have hah : a.IsHomogeneous 2 := ea ▸ homogeneousComponent_isHomogeneous 2 a
      have had : a.totalDegree = 2 := hah.totalDegree ha0
      have hex : ∃ i, pderiv i a ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have e := hah.sum_X_mul_pderiv
        simp only [hcon, mul_zero, Finset.sum_const_zero] at e
        exact ha0 ((smul_eq_zero.mp e.symm).resolve_left (by norm_num))
      obtain ⟨i, hi⟩ := hex
      have hprod : VanishesOn S (pderiv i a * b) := by
        intro x hx
        have := hsing i x hx
        rw [hab, pderiv_mul, map_add, map_mul (eval x) a, hav x hx, zero_mul, add_zero] at this
        exact this
      rcases hS.2.2.2 _ _ hprod with h1 | h1
      · exact hi (hlin _ (hah.pderiv (i := i)) h1)
      · apply hb0
        rw [← sum_comp b (d := 1) (by omega), Finset.sum_range_succ, Finset.sum_range_one,
          low_van hS hlin h1 0 (by omega), low_van hS hlin h1 1 le_rfl, add_zero]
    have hirr : Irreducible f := by
      refine ⟨?_, ?_⟩
      · intro hu
        obtain ⟨g, hg⟩ := hu.exists_right_inv
        have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ one_ne_zero)
        have := congrArg totalDegree hg
        rw [totalDegree_mul_of_isDomain hne hg0, hf.totalDegree hne, totalDegree_one] at this
        omega
      · intro a b hab
        rcases secant_prime hS (hab ▸ hsec) with h | h
        · exact Or.inr (key a b hab h)
        · exact Or.inl (key b a (by rw [hab, mul_comm]) h)
    refine ⟨f, hf, hirr, fun g => ⟨fun hg => full_dvd hfull hirr hsec hg, ?_⟩⟩
    rintro ⟨c, rfl⟩ u hu v hv
    rw [map_mul, hsec u hu v hv, zero_mul]
