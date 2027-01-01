import OMAStatements.S_mo_371405

/-
Credit: @connoranderson
Max Alekseyev observed the squared-geometric-sum formula,
and Sil suggested using the trace criterion of Cafure and Cesaratto.
Here we evaluate directly at u² with u + 1/u = X. Taking norms gives
(Sₙ² + 2)², and specializing X = 0 excludes a factor of norm Sₙ² + 2.

The Euclidean division for ℤ[√−2] follows the Gaussian integer construction
in Mathlib.NumberTheory.Zsqrtd.GaussianInt (Chris Hughes, Apache 2.0). -/

open Polynomial Finset OMA.S_mo_371405
open scoped QuadraticAlgebra
private abbrev A := QuadraticAlgebra ℤ[X] (-1) X
private noncomputable abbrev w : A := QuadraticAlgebra.omega
private noncomputable def subP : ℤ[X] →+* A := eval₂RingHom (Int.castRingHom A) (w^2)

private lemma squareAtZero (g : ℤ[X]) :
    ((subP g).norm).eval 0 = g.eval (-1) ^ 2 := by
  have e : (subP g).re.eval 0 = g.eval (-1) ∧ (subP g).im.eval 0 = 0 := by
    induction g using Polynomial.induction_on with
    | add p q hp hq => simp [hp,hq]
    | C a => simp [subP]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,eval_mul]
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,eval_add,eval_mul,show subP X = ⟨-1,X⟩ by simp [subP,w,pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk],
        ih.1,ih.2]
      simp
  simp [QuadraticAlgebra.norm_def,e.1,e.2,pow_two]

private noncomputable def specP {R : Type*} [CommRing R] (y u : R)
    (hu : u*u = -1+y*u) : A →+* R := by
  let e : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) y
  have hex : e X = y := by simp [e]
  exact {
    toFun := fun a => e a.re + e a.im * u
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intro a b; simp; ring
    map_mul' := by
      intro a b
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_neg,
        map_one, hex]
      linear_combination -(e a.im * e b.im) * hu }

private lemma toUnit {g : ℤ[X]} (hg0 : IsUnit (g.coeff 0)) (hn : IsUnit (subP g).norm) :
    IsUnit g := by
  have hm := hn.map (algebraMap ℤ[X] A)
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hm
  by_cases hd : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]
    exact isUnit_C.mpr hg0
  let e := Int.castRingHom ℂ
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (g.map e) (by
    rw [degree_map_eq_of_injective (show Function.Injective e from Int.cast_injective)]
    exact (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne')
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have hu : u ≠ 0 := by
    rintro rfl
    apply hg0.ne_zero
    simpa [IsRoot,coeff_zero_eq_eval_zero,e] using hz
  let f := specP (u+u⁻¹) u (by field_simp; ring)
  have eq : f.comp subP = eval₂RingHom e (u^2) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [e]
    rw [RingHom.comp_apply,show subP X=w^2 by simp [subP],map_pow]
    simp [w,specP,f]
  have h := (isUnit_of_mul_isUnit_left hm).map f
  change IsUnit ((f.comp subP) g) at h
  rw [eq] at h
  exact (h.ne_zero (by simpa [IsRoot,eval_map] using hz)).elim

private lemma normCriterion (p q : ℤ[X]) (hp : p.coeff 0=1)
    (hq : Irreducible q) (hsq : ¬IsSquare (q.eval 0).natAbs)
    (h : (subP p).norm = q^2) : Irreducible p := by
  have step (a b : ℤ[X]) (e : p = a*b) (d : q ∣ (subP a).norm) : IsUnit b := by
    have u : IsUnit (a.coeff 0 * b.coeff 0) := by rw [← mul_coeff_zero,← e,hp];exact isUnit_one
    apply toUnit (isUnit_of_mul_isUnit_right u)
    obtain ⟨v,hv⟩ := d
    rw [e,map_mul,map_mul,hv,mul_assoc,pow_two] at h
    apply (hq.isUnit_or_isUnit (mul_left_cancel₀ hq.ne_zero h.symm)).resolve_left
    intro hu
    apply hsq
    have ev : (v.eval 0).natAbs=1 := Int.isUnit_iff_natAbs_eq.mp (hu.map (evalRingHom (0:ℤ)))
    have t := congrArg (fun r : ℤ[X] => (r.eval 0).natAbs) hv
    simp only [squareAtZero,eval_mul,Int.natAbs_mul,Int.natAbs_pow,ev,mul_one] at t
    exact ⟨_,t.symm.trans (pow_two _)⟩
  constructor
  · intro hu
    have t := (hu.map subP).map QuadraticAlgebra.norm
    rw [h,pow_two] at t
    exact hq.not_isUnit (isUnit_of_mul_isUnit_left t)
  intro a b e
  rw [e,map_mul,map_mul,pow_two] at h
  rcases hq.prime.dvd_mul.mp (h.symm ▸ dvd_mul_right q q : q ∣ (subP a).norm * (subP b).norm) with d|d
  · exact Or.inr (step a b e d)
  exact Or.inl (step b a (e.trans (mul_comm _ _)) d)

namespace Descent
open Polynomial Zsqrtd

private abbrev S := Zsqrtd (-2)

private noncomputable def quot (x y : S) : S :=
  ⟨round ((x * star y).re / (y.norm : ℚ)), round ((x * star y).im / (y.norm : ℚ))⟩

private lemma roundBound (a d : ℤ) (hd : 0 < d) :
    4 * (a - d * round (a / (d : ℚ))) ^ 2 ≤ d ^ 2 := by
  let q : ℚ := a / (d : ℚ)
  have hr := abs_sub_round q
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h : |(a : ℚ) - d * round q| ≤ (d : ℚ)/2 := by
    have he : (a : ℚ) - d * round q = (q - round q) * d := by
      dsimp [q]
      field_simp
    rw [he, abs_mul, abs_of_pos hd']
    nlinarith [mul_le_mul_of_nonneg_right hr hd'.le]
  have h' : ((a : ℚ) - d * round q)^2 ≤ ((d : ℚ)/2)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ d/2)]
    exact h
  change 4 * (a - d * round q)^2 ≤ d^2
  generalize round q = t at *
  exact_mod_cast (show 4 * ((a : ℚ) - d * t)^2 ≤ (d : ℚ)^2 by linarith)

private lemma normPositive {x : S} (hx : x ≠ 0) : 0 < x.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) x) (Ne.symm (mt (Zsqrtd.norm_eq_zero_iff (by decide) x).mp hx))

private lemma remainder_lt (x y : S) (hy : y ≠ 0) :
    (x - y * quot x y).norm.natAbs < y.norm.natAbs := by
  have hy' := normPositive hy
  let v := x * star y
  let q := quot x y
  have h1 := roundBound v.re y.norm hy'
  have h2 := roundBound v.im y.norm hy'
  have hmul : (x - y * q) * star y = v - (y.norm : S) * q := by
    rw [norm_eq_mul_conj]
    dsimp [v]
    ring
  have hnorm := congrArg Zsqrtd.norm hmul
  rw [norm_mul, norm_conj] at hnorm
  have hh : (v - (y.norm : S) * q).norm < y.norm ^ 2 := by
    rw [Zsqrtd.norm_def (v - (y.norm : S) * q)]
    simp only [sub_eq_add_neg, re_add, im_add, re_neg, im_neg, re_mul, im_mul,
      re_intCast, im_intCast, zero_mul, mul_zero, add_zero] 
    change (v.re + -(y.norm * round ((v.re : ℚ) / y.norm))) * _ + _ < y.norm ^ 2
    dsimp only [q, quot] 
    change 4 * (v.re - y.norm * round ((v.re : ℚ) / y.norm)) ^ 2 ≤ y.norm ^ 2 at h1
    change 4 * (v.im - y.norm * round ((v.im : ℚ) / y.norm)) ^ 2 ≤ y.norm ^ 2 at h2
    nlinarith [sq_pos_of_pos hy']
  have hh' : (x - y * q).norm < y.norm := by
    rw [← hnorm] at hh
    rw [pow_two] at hh
    exact lt_of_mul_lt_mul_right hh hy'.le
  apply Int.ofNat_lt.mp
  rw [Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (show (-2:ℤ) ≤ 0 by decide) _),
    Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (show (-2:ℤ) ≤ 0 by decide) _)]
  exact hh' 

private noncomputable abbrev euclidean : EuclideanDomain S :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := quot
    quotient_zero := by intro a; simp [quot]; rfl
    remainder := fun a b => a - b * quot a b
    quotient_mul_add_remainder_eq := by intros; ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := remainder_lt
    mul_left_not_lt := by
      intro a b hb
      have hh : 1 ≤ b.norm.natAbs := Nat.one_le_iff_ne_zero.mpr
        (by simpa using (normPositive hb).ne')
      simpa [Function.comp_apply, Zsqrtd.norm_mul, Int.natAbs_mul] using
        not_lt_of_ge (Nat.le_mul_of_pos_right a.norm.natAbs hh) }


private abbrev rad : S := Zsqrtd.sqrtd

private noncomputable def pack (A B : ℤ[X]) : S[X] :=
  A.map (Int.castRingHom S) + C rad * B.map (Int.castRingHom S)

private lemma packCoeff (A B : ℤ[X]) (k : ℕ) :
    (pack A B).coeff k = ⟨A.coeff k, B.coeff k⟩ := by
  ext <;> simp [pack, coeff_C_mul, rad]

private lemma packInj {A B C D : ℤ[X]} (h : pack A B = pack C D) : A = C ∧ B = D := by
  constructor
  · ext k
    simpa only [packCoeff] using congrArg (fun p : S[X] => (p.coeff k).re) h
  · ext k
    simpa only [packCoeff] using congrArg (fun p : S[X] => (p.coeff k).im) h

private lemma radSquare : rad^2 = -2 := by
  apply Zsqrtd.ext <;> norm_num [rad, pow_two]

private lemma packMul (A B C D : ℤ[X]) :
    pack A B * pack C D = pack (A*C-2*B*D) (A*D+B*C) := by
  have h : (Polynomial.C rad)^2 = (-2 : S[X]) := by rw [← map_pow, radSquare, map_neg, Polynomial.C_ofNat]
  simp only [pack, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat]
  linear_combination B.map (Int.castRingHom S) * D.map (Int.castRingHom S) * h

private noncomputable def realP (p : S[X]) : ℤ[X] :=
  ⟨.ofCoeff (p.toFinsupp.coeff.mapRange Zsqrtd.re rfl)⟩

private noncomputable def imagP (p : S[X]) : ℤ[X] :=
  ⟨.ofCoeff (p.toFinsupp.coeff.mapRange Zsqrtd.im rfl)⟩

private lemma repack (p : S[X]) : pack (realP p) (imagP p) = p := by
  apply Polynomial.ext
  intro k
  rw [packCoeff]
  rfl

private lemma imagDegree {p : S[X]} (hp : p.Monic) (hpd : 0 < p.natDegree) :
    (imagP p).natDegree < p.natDegree := by
  by_contra! h
  have hz : (imagP p).coeff (imagP p).natDegree = 0 := by
    change (p.coeff (imagP p).natDegree).im = 0
    rcases h.eq_or_lt with he|hg
    · rw [← he, hp.coeff_natDegree, im_one]
    · rw [coeff_eq_zero_of_natDegree_lt hg, im_zero]
  have he := leadingCoeff_eq_zero.mp hz
  simp [he] at h
  omega


private lemma realDegree {p : S[X]} (hp : p.Monic) : p.natDegree ≤ (realP p).natDegree := by
  apply le_natDegree_of_ne_zero
  change (p.coeff p.natDegree).re ≠ 0
  rw [hp.coeff_natDegree, re_one]
  decide

private lemma packZero (a : ℤ[X]) : pack a 0 = a.map (Int.castRingHom S) := by
  simp [pack]

private lemma packOne (a : ℤ[X]) : pack a 1 = a.map (Int.castRingHom S) + C rad := by
  simp [pack]

private lemma normDivides {f g : ℤ[X]} (h : pack f 1 ∣ pack g 0) :
    f^2 + 2 ∣ g := by
  obtain ⟨t, ht⟩ := h
  rw [← repack t, packMul] at ht
  obtain ⟨hre, him⟩ := packInj ht
  refine ⟨-imagP t, ?_⟩
  linear_combination hre - f * him


private lemma irredLift (f : ℤ[X]) (hf : f.Monic) (hpos : 0 < f.natDegree)
    (hvan : ∀ a b c d : ℤ[X], (b*d).natDegree < f.natDegree →
      a*c - 2*b*d = f → a*d+b*c = 1 → b*d = 0) :
    Irreducible (pack f 1) := by
  let _ : EuclideanDomain S := euclidean
  have hdeg : (pack f 1).natDegree = f.natDegree := by
    rw [packOne, natDegree_add_C, hf.natDegree_map]
  have hm : (pack f 1).Monic := by
    rw [packOne]
    apply (hf.map _).add_of_left
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (by rwa [hf.natDegree_map]))
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, natDegree_one] at hdeg
    omega
  · intro g t hg ht hprod
    by_contra! hn
    have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero hn.1
    have htpos : 0 < t.natDegree := Nat.pos_of_ne_zero hn.2
    have hds : g.natDegree + t.natDegree = f.natDegree := by
      rw [← hdeg, ← hprod, hg.natDegree_mul ht]
    have hd : (imagP g * imagP t).natDegree < f.natDegree := by
      apply lt_of_le_of_lt natDegree_mul_le
      have := imagDegree hg hgpos
      have := imagDegree ht htpos
      omega
    have he := hprod
    rw [← repack g, ← repack t, packMul] at he
    obtain ⟨hr, hi⟩ := packInj he
    rcases mul_eq_zero.mp (hvan _ _ _ _ hd hr hi) with hb|hd
    · rw [hb, zero_mul, add_zero] at hi
      have hz := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hi)
      have := realDegree hg
      omega
    · rw [hd, mul_zero, zero_add] at hi
      have hz := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ (mul_comm _ _ |>.trans hi))
      have := realDegree ht
      omega

private lemma irreducible_sq_add_two (f : ℤ[X]) (hf : f.Monic) (hpos : 0 < f.natDegree)
    (hvan : ∀ a b c d : ℤ[X], (b*d).natDegree < f.natDegree →
      a*c - 2*b*d = f → a*d+b*c = 1 → b*d = 0) :
    Irreducible (f^2 + 2) := by
  let _ : EuclideanDomain S := euclidean
  have hpr := (irredLift f hf hpos hvan).prime
  have fact : pack f 1 * pack f (-1) = pack (f^2+2) 0 := by
    rw [packMul]
    congr 1 <;> ring
  have hdeg : (f^2+2).natDegree = f.natDegree * 2 := by
    change (f^2 + C (2:ℤ)).natDegree = _
    rw [natDegree_add_C, natDegree_pow]; omega
  have hN : f^2 + 2 ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  refine irreducible_iff.mpr ⟨not_isUnit_of_natDegree_pos _ (by omega), ?_⟩
  intro a b hab
  have hx : pack f 1 ∣ pack a 0 * pack b 0 := by
    rw [packZero,packZero, ← Polynomial.map_mul, ← hab, ← packZero, ← fact]
    exact dvd_mul_right .. 
  have hcancel (u v : ℤ[X]) (huv : f^2 + 2 = u*v) (hu : f^2+2 ∣ u) : IsUnit v := by
    apply isUnit_of_dvd_one
    apply (mul_dvd_mul_iff_left (left_ne_zero_of_mul (huv ▸ hN : u*v ≠ 0))).mp
    rwa [mul_one, ← huv]
  rcases hpr.dvd_or_dvd hx with ha|hb
  · exact Or.inr (hcancel a b hab (normDivides ha))
  · exact Or.inl (hcancel b a (hab.trans (mul_comm _ _)) (normDivides hb))

end Descent

open Polynomial Finset NumberField IntermediateField
open scoped NumberField

private lemma pushEval {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (x : K) (f : ℤ[X]) : aeval (φ x) f = φ (aeval x f) :=
  aeval_algHom_apply φ.toIntAlgHom x f

/-- An integral polynomial value at a real algebraic integer vanishes if every
complex conjugate has modulus strictly less than one. -/
private lemma smallZero (f g : ℤ[X]) (hf : f.Monic) (r : ℝ) (hr : aeval r f = 0)
    (hsmall : ∀ z : ℂ, aeval z f = 0 → ‖aeval z g‖ < 1) : aeval r g = 0 := by
  classical
  let K := ℚ⟮r⟯
  have hi : IsIntegral ℤ r := ⟨f,hf,hr⟩
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (hi.tower_top (A := ℚ))
  let : NumberField K := {}
  let x : K := ⟨r,IntermediateField.mem_adjoin_simple_self ℚ r⟩
  let ι : K →+* ℝ := (algebraMap K ℝ)
  have hx : ι x = r := rfl
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero,← pushEval,hx,hr]
  let u : 𝓞 K := ⟨x,show IsIntegral ℤ x from ⟨f,hf,hxf⟩⟩
  let v : 𝓞 K := aeval u g
  let j : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hev : j v = aeval x g := (pushEval j u g).symm
  suffices hv : v = 0 by
    rw [← hx,pushEval,← hev,hv,map_zero,map_zero]
  by_contra hne
  obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm (K := K) hne
  have hroot : aeval (σ x) f = 0 := by rw [pushEval,hxf,map_zero]
  have h := hsmall (σ x) hroot
  change 1 ≤ ‖σ (j v)‖ at hσ
  rw [hev,← pushEval] at hσ
  exact h.not_ge hσ

private lemma allRoots (f : ℤ[X]) (hf : f.Monic) (r : Fin f.natDegree → ℝ)
    (hinj : Function.Injective r) (hr : ∀ i, aeval (r i) f = 0) :
    ∀ z : ℂ, aeval z f = 0 → ∃ i, (r i : ℂ) = z := by
  classical
  let p := f.map (algebraMap ℤ ℂ)
  let c : Fin f.natDegree → ℂ := fun i => (r i : ℂ)
  have hci : Function.Injective c := Complex.ofReal_injective.comp hinj
  have hp : p ≠ 0 := (hf.map _).ne_zero
  have he (i) : p.eval (c i) = 0 := by
    rw [show p.eval (c i) = aeval (Complex.ofRealHom (r i)) f from eval_map_algebraMap ..,
      pushEval,hr,map_zero]
  let s := univ.image c
  have hcard : p.natDegree ≤ s.card := by simp [s,p,hf.natDegree_map,card_image_of_injective _ hci]
  have hs : p.roots = s.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun z hz => by obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact he i) hcard hp
  intro z hz
  have hz' : z ∈ p.roots := (mem_roots hp).mpr (by change (f.map (algebraMap ℤ ℂ)).eval z = 0; rw [eval_map_algebraMap]; exact hz)
  rw [hs] at hz'
  obtain ⟨i,_,e⟩ := mem_image.mp (show z ∈ s from hz')
  exact ⟨i,e⟩

private lemma smallPoly (f g : ℤ[X]) (hf : f.Monic) (r : Fin f.natDegree → ℝ)
    (hinj : Function.Injective r) (hr : ∀ i, aeval (r i) f = 0) (hdeg : g.natDegree < f.natDegree)
    (hsmall : ∀ i, |aeval (r i) g| < 1) : g = 0 := by
  have hh (z : ℂ) (hz : aeval z f = 0) : ‖aeval z g‖ < 1 := by
    obtain ⟨i,rfl⟩ := allRoots f hf r hinj hr z hz
    rw [show aeval ((r i : ℝ) : ℂ) g = Complex.ofRealHom (aeval (r i) g) from
      pushEval Complex.ofRealHom (r i) g]
    simpa using hsmall i
  have ha : g.map (algebraMap ℤ ℝ) = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
      (fun i => (eval_map_algebraMap ..).trans (smallZero f g hf _ (hr i) hh))
      (by rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ),Fintype.card_fin]; exact hdeg)
  by_contra h
  exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr h ha

/-- Imaginary parts of two monic factors over the integers with √(-2)
cannot both be nonzero. At each real zero their product has square at most one half. -/
private lemma zeroProduct (f a b c d : ℤ[X]) (hf : f.Monic) (r : Fin f.natDegree → ℝ)
    (hinj : Function.Injective r) (hr : ∀ i, aeval (r i) f = 0)
    (hd : (b*d).natDegree < f.natDegree)
    (hre : a*c-2*b*d = f) (him : a*d+b*c = 1) : b*d = 0 := by
  apply smallPoly f (b*d) hf r hinj hr hd
  intro i
  let v := aeval (r i) (R := ℤ)
  have he := congrArg v hre
  have hi := congrArg v him
  simp only [v,map_sub,map_mul,map_add,map_ofNat,map_one,hr] at he hi
  rw [map_mul,abs_lt]
  have H : (aeval (r i) a * aeval (r i) d - aeval (r i) b * aeval (r i) c)^2 +
      8*(aeval (r i) b * aeval (r i) d)^2 = 1 := by
    linear_combination (aeval (r i) a * aeval (r i) d + aeval (r i) b * aeval (r i) c + 1)*hi -
      4 * aeval (r i) b * aeval (r i) d * he
  constructor <;> nlinarith [sq_nonneg (aeval (r i) a * aeval (r i) d - aeval (r i) b * aeval (r i) c),
    sq_nonneg (aeval (r i) b * aeval (r i) d - 1),sq_nonneg (aeval (r i) b * aeval (r i) d + 1)]

/-- The square of a monic positive-degree integer polynomial plus two is
irreducible when the polynomial has as many distinct real zeros as its degree. -/
private lemma irredReal (f : ℤ[X]) (hf : f.Monic)
    (hn : 0 < f.natDegree) (r : Fin f.natDegree → ℝ) (hinj : Function.Injective r)
    (hr : ∀ i, aeval (r i) f = 0) : Irreducible (f^2+2) := by
  apply Descent.irreducible_sq_add_two f hf hn
  intro a b c d hd hre him
  exact zeroProduct f a b c d hf r hinj hr hd hre him

private noncomputable def F (n : ℕ) : ℤ[X] := Chebyshev.S ℤ n

private lemma f_rec (n : ℕ) : F (n+2) = X*F (n+1)-F n := by
  simpa only [F,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using Chebyshev.S_add_two ℤ n

private lemma monicF (n : ℕ) : (F n).Monic ∧ (F n).natDegree=n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [F]
  | one => simp [F]
  | more n ih ih' =>
    have hh : (X*F (n+1)).Monic := monic_X.mul ih'.1
    have hd : (X*F (n+1)).natDegree=n+2 := by rw [natDegree_mul monic_X.ne_zero ih'.1.ne_zero,natDegree_X,ih'.2]; omega
    have hlt : (F n).natDegree < (X*F (n+1)).natDegree := by rw [ih.2,hd]; omega
    exact f_rec n ▸ ⟨hh.sub_of_left (degree_lt_degree hlt),(natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

private noncomputable def zeroF (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.cos (((i:ℝ)+1)*Real.pi/(n+1))

private lemma zerosInj (n : ℕ) : Function.Injective (zeroF n) := by
  intro i j h
  apply Fin.ext
  apply (range n).nodup_map_iff_injOn.mp (Chebyshev.roots_U_real_nodup n)
    (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
  unfold zeroF at h
  linarith

private lemma evalF (n : ℕ) (i : Fin n) : aeval (zeroF n i) (F n) = 0 := by
  unfold F zeroF
  rw [Chebyshev.aeval_S]
  have hθ : 0 < ((i:ℝ)+1)*Real.pi/(n+1) := by positivity
  have hθ' : ((i:ℝ)+1)*Real.pi/(n+1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hi : (i:ℝ)<n := by exact_mod_cast i.isLt
    nlinarith [mul_pos (sub_pos.mpr hi) Real.pi_pos]
  apply (mul_eq_zero_iff_right (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne').mp
  rw [Chebyshev.S_two_mul_real_cos, Real.sin_eq_zero_iff]
  use (i:ℤ)+1
  push_cast
  field_simp


private lemma recurrenceNorm (n : ℕ) : subP (geometric n) = w^n * algebraMap ℤ[X] A (F n) := by
  have h : w*algebraMap ℤ[X] A X = w^2+1 := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [w];ring
  have e : subP X=w^2 := by simp [subP]
  induction n using Nat.twoStepInduction with
  | zero => simp [geometric,F]
  | one => simp [geometric,F,e,sum_range_succ,h,add_comm]
  | more n ih ih' =>
    have step (i : ℕ) : subP (geometric (i+1))=subP (geometric i)+(w^2)^(i+1) := by
      rw [geometric,sum_range_succ,map_add,map_pow,e]; rfl
    have k := step n
    rw [ih,ih'] at k
    rw [step,ih',f_rec,map_sub,map_mul]
    linear_combination -w^(n+1)*algebraMap ℤ[X] A (F (n+1))*h - w^2*k

theorem OMA.solution : type_of% @OMA.S_mo_371405.main := by
  intro n hn
  apply normCriterion _ (F n^2+2)
  · simp [coeff_zero_eq_eval_zero,geometric,palindromic,hn.ne']
  · obtain ⟨hmon,hdeg⟩ := monicF n
    let e := finCongr hdeg
    apply irredReal (F n) hmon (by rw [hdeg]; exact hn)
      (fun i => zeroF n (e i)) ((zerosInj n).comp e.injective)
    exact fun i => evalF n (e i)
  · have hb (i : ℕ) : ((F i).eval 0)^2 ≤ 1 := by
      induction i using Nat.twoStepInduction with
      | zero | one => simp [F]
      | more n ih _ => simpa [f_rec] using ih
    rintro ⟨k,hk⟩
    simp only [eval_add,eval_pow,eval_ofNat] at hk
    have he := Int.natAbs_of_nonneg (show 0 ≤ ((F n).eval 0)^2+2 by positivity)
    rw [hk] at he
    push_cast at he
    rcases le_or_gt k 1 with h|h
    · interval_cases k <;> norm_num at he <;> nlinarith
    have : 2 ≤ (k:ℤ) := by omega
    nlinarith [hb n]
  have t : subP (palindromic n) = (w^2)^n * algebraMap ℤ[X] A (F n^2+2) := by
    simp only [palindromic,map_add,map_pow,map_mul,recurrenceNorm,map_ofNat]
    rw [show subP X=w^2 by simp [subP]]
    ring
  rw [t,map_mul,map_pow,map_pow,QuadraticAlgebra.norm_algebraMap]
  simp [w,QuadraticAlgebra.norm_def]
