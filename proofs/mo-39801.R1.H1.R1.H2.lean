import OMAReductions.R_mo_39801_R1_H1_R1

/-!
# MO 39801 — local points on the cubic norm surface

This proves H2 of the reduction mo-39801.R1.H1.R1.
Credit to @RGerhardt-Pressmind for statements/mo-39801.lean and
reductions/mo-39801.R1.lean, and to @para1lel for reductions/mo-39801.R1.H1.R1.lean
and the quadratic norm argument adapted below.

For an ideal cube (u), choose g in the ideal with g³ = u q so that q and
its conjugate are units at the chosen place. Do the same for v. Scaling
by cubes now leaves two eighth powers of units with cubical integer norms.

Away from three, Chevalley–Warning gives a point after homogenization.
A point at infinity forces the first coefficient to be a cube. Above three
we reduce the quadratic order modulo nine. Two finite calculations give
four possible congruences, one of which runs in the reverse direction
and can give fractional coordinates. A contraction lifts the resulting
cube class in either residue characteristic.
-/

namespace MO39801

/-! Scaling and elementary properties of the cubic norm form. -/

def phi {R : Type*} [CommRing R] (a x y z : R) : R :=
  x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z

def Sol {K : Type*} [Field K] (a b : K) : Prop := ∃ x y z : K, phi a x y z = b

lemma mapPhi {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (a x y z : R) :
    f (phi a x y z) = phi (f a) (f x) (f y) (f z) := by
  simp [phi,map_ofNat]

section Algebra

variable {K : Type*} [Field K] {a b : K}

lemma scale {c d : K} (hc : c ≠ 0) (h : Sol a b) :
    Sol (a * c ^ 3) (b * d ^ 3) := by
  obtain ⟨x,y,z,rfl⟩ := h
  refine ⟨d*x, d*y/c, d*z/c^2, ?_⟩
  unfold phi
  field_simp

lemma descaling {x y z h : K} (hn : h ≠ 0) (e : phi a x y z = b * h ^ 3) :
    Sol a b := by
  refine ⟨x/h, y/h, z/h, ?_⟩
  unfold phi at e ⊢
  field_simp
  linear_combination e

lemma ofCube (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) {r : K} (hr : r ^ 3 = a) :
    Sol a b := by
  have hn : r ≠ 0 := fun h => ha (by rw [← hr, h]; simp)
  have h : Sol (1 : K) b := by
    refine ⟨(b+2)/3, (b-1)/3, (b-1)/3, ?_⟩
    unfold phi
    field_simp
    ring
  simpa [hr] using scale (d := 1) hn h

/-- A nontrivial zero gives a cube root even when the obvious denominator vanishes. -/
lemma cubeOfZero (x y z : K) (hn : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (h : phi a x y z = 0) : ∃ r, r ^ 3 = a := by
  have eq : (a*z^2 - x*y)^3 = a * (y^2 - x*z)^3 := by
    unfold phi at h
    linear_combination (a*z^3 - y^3) * h
  by_cases hd : y^2 - x*z = 0
  · rw [hd, zero_pow (by decide), mul_zero] at eq
    have he := sub_eq_zero.mp (eq_zero_of_pow_eq_zero eq)
    have hy := sub_eq_zero.mp hd
    have hz : z ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hy
      have h0 := eq_zero_of_pow_eq_zero hy
      rw [h0, hz] at h
      simp [phi] at h
      exact hn ⟨h, h0, hz⟩
    refine ⟨y/z, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero _ hz)]
    linear_combination y * hy - z * he
  · refine ⟨(a*z^2 - x*y)/(y^2 - x*z), ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero _ hd)]
    exact eq

/-- Removing the cube of the denominator leaves an eighth power in the order. -/
lemma coefficient {u v g h q r : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (eg : g ^ 3 = u * q) (eh : h ^ 3 = v * r) :
    ∃ c : K, c ≠ 0 ∧ v / u = (q ^ 2 * r) ^ 8 * c ^ 3 := by
  have ng : g ≠ 0 := fun e => mul_ne_zero hu hq (by rw [← eg, e]; simp)
  have nh : h ≠ 0 := fun e => mul_ne_zero hv hr (by rw [← eh, e]; simp)
  refine ⟨h / (g * q ^ 5 * r ^ 3), by positivity, ?_⟩
  rw [div_pow, eh, mul_pow, mul_pow, mul_pow, eg]
  field_simp

end Algebra

section Residue

open MvPolynomial

variable {k : Type*} [Field k] [Finite k]

/-- Chevalley–Warning gives a nonzero point on the homogenized surface. -/
lemma nonzeroPoint (a b : k) :
    ∃ v : Fin 4 → k, v ≠ 0 ∧ phi a (v 0) (v 1) (v 2) = b * v 3 ^ 3 := by
  classical
  let := Fintype.ofFinite k
  let P : MvPolynomial (Fin 4) k :=
    X 0 ^ 3 + C a * X 1 ^ 3 + C (a ^ 2) * X 2 ^ 3 -
      C (3*a) * X 0 * X 1 * X 2 - C b * X 3 ^ 3
  have deg : P.totalDegree < Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ (show 3 < 4 by decide)
    unfold P
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · simp
          · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow])
        · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow])
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        simp only [totalDegree_C, totalDegree_X]
        decide
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow])
  have ev (v : Fin 4 → k) :
      eval v P = 0 ↔ phi a (v 0) (v 1) (v 2) = b * v 3 ^ 3 := by
    simp only [P, phi, map_sub, map_add, map_mul, map_pow, eval_X, eval_C, sub_eq_zero]
  by_contra! hf
  obtain ⟨p,hp⟩ := CharP.exists k
  have hd := char_dvd_card_solutions p deg
  have h0 : eval (0 : Fin 4 → k) P = 0 := (ev _).mpr (by simp [phi])
  have hc : Fintype.card {v : Fin 4 → k // eval v P = 0} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨0,h0⟩, ?_⟩
    intro v
    exact Subtype.ext (Classical.byContradiction fun ne => hf v.val ne ((ev v.val).mp v.property))
  rw [hc] at hd
  exact CharP.char_ne_one k p (Nat.eq_one_of_dvd_one hd)

lemma finiteSol {a b : k} (h3 : (3 : k) ≠ 0) (ha : a ≠ 0) : Sol a b := by
  obtain ⟨v,hv,he⟩ := nonzeroPoint a b
  by_cases ht : v 3 = 0
  · rw [ht, zero_pow (by decide), mul_zero] at he
    have hn : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := by
      rintro ⟨h0,h1,h2⟩
      apply hv
      funext i
      fin_cases i <;> assumption
    obtain ⟨r,hr⟩ := cubeOfZero _ _ _ hn he
    exact ofCube h3 ha hr
  · exact descaling ht he

end Residue

/-! One contraction for both sorts of finite place. -/

section Lifting

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma smallAdd {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

omit [IsUltrametricDist E] in
lemma smallMul {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

variable [CompleteSpace E]

lemma cubeLift {r : E} (hr : ‖r‖ ≤ 1) (hlt : ‖3 * r‖ < 1) :
    ∃ h : E, h ≠ 0 ∧ h ^ 3 = 1 + 9*r := by
  let U := {x : E | ‖x‖ ≤ 1}
  have : CompleteSpace U := (show IsClosed U from
    isClosed_le continuous_norm continuous_const).isComplete.completeSpace_coe
  have : Nonempty U := ⟨⟨0, by show ‖(0 : E)‖ ≤ 1; simp⟩⟩
  let T (x : E) := 1 - 3*r*x^2*(1 + r*x)
  have step (x : E) (hx : ‖x‖ ≤ 1) : ‖T x‖ ≤ 1 := by
    unfold T
    rw [sub_eq_add_neg, sq]
    apply smallAdd (norm_one.le)
    rw [norm_neg]
    exact smallMul (smallMul hlt.le (smallMul hx hx)) (smallAdd norm_one.le (smallMul hr hx))
  let f : U → U := fun x => ⟨T x, step x x.property⟩
  have contract : ContractingWith ‖3*r‖₊ f := by
    refine ⟨hlt, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (T x) (T y) ≤ ‖3*r‖ * dist (x : E) (y : E)
    rw [dist_eq_norm, dist_eq_norm]
    have hx : ‖(x : E)‖ ≤ 1 := x.property
    have hy : ‖(y : E)‖ ≤ 1 := y.property
    have diff (u v : E) :
        T u - T v = -(3*r)*(u-v)*(u+v + r*(u*u + u*v + v*v)) := by
      unfold T
      ring
    rw [diff, norm_mul, norm_mul, norm_neg]
    apply mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact smallAdd (smallAdd hx hy) (smallMul hr
      (smallAdd (smallAdd (smallMul hx hx) (smallMul hx hy)) (smallMul hy hy)))
  let w := ContractingWith.fixedPoint f contract
  let x : E := w.val
  have hx : ‖x‖ ≤ 1 := w.property
  have he : T x = x := congrArg Subtype.val contract.fixedPoint_isFixedPt
  refine ⟨1+3*r*x, ?_, ?_⟩
  · intro h
    have hs : ‖3*r*x‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hlt
    have hz : 3*r*x = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    rw [hz, norm_neg, norm_one] at hs
    exact lt_irrefl _ hs
  · unfold T at he
    linear_combination (-9*r) * he

lemma tameLift {b c : E} (h3 : ‖(3 : E)‖ = 1) (hb : ‖b‖ = 1) (h : ‖c-b‖ < 1) :
    ∃ t : E, t ≠ 0 ∧ c = b * t ^ 3 := by
  have h9 : ‖(9 : E)‖ = 1 := by
    rw [show (9 : E) = 3*3 by ring, norm_mul, h3, one_mul]
  have bn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have nn : (9 : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [h9]; exact one_ne_zero)
  let r := (c-b) / (9*b)
  have hr : ‖r‖ < 1 := by simpa [r,norm_div,norm_mul,h9,hb] using h
  obtain ⟨t,ht,et⟩ := cubeLift hr.le (by rw [norm_mul,h3,one_mul]; exact hr)
  refine ⟨t,ht,?_⟩
  rw [et]
  unfold r
  field_simp
  ring

lemma wildLift {b c z : E} (h3 : ‖(3 : E)‖ < 1) (hb : ‖b‖ = 1)
    (hz : ‖z‖ ≤ 1) (h : c - b = 9 * z) : ∃ t : E, t ≠ 0 ∧ c = b * t ^ 3 := by
  have hr : ‖z/b‖ ≤ 1 := by simpa [norm_div,hb] using hz
  have lt : ‖3*(z/b)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans_lt h3
  obtain ⟨t,ht,et⟩ := cubeLift hr lt
  refine ⟨t,ht,?_⟩
  rw [et]
  have bn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  rw [sub_eq_iff_eq_add.mp h]
  field_simp
  ring

end Lifting

section Tame

variable {O k E : Type*} [CommRing O] [Field k] [Finite k]
  [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

/-- Lift three residue coordinates arbitrarily, then correct by a common scalar. -/
lemma tameSol (ρ : O →+* k) (j : O →+* E) (sur : Function.Surjective ρ)
    (unit : ∀ x, ρ x ≠ 0 → ‖j x‖ = 1) (small : ∀ x, ρ x = 0 → ‖j x‖ < 1)
    (h3 : (3 : k) ≠ 0) {a b : O} (ha : ρ a ≠ 0) (hb : ρ b ≠ 0) :
    Sol (j a) (j b) := by
  obtain ⟨u,v,w,he⟩ := finiteSol (b := ρ b) h3 ha
  obtain ⟨x,rfl⟩ := sur u
  obtain ⟨y,rfl⟩ := sur v
  obtain ⟨z,rfl⟩ := sur w
  have h3' : ‖(3 : E)‖ = 1 := by simpa only [map_ofNat] using unit 3 (by simpa only [map_ofNat] using h3)
  have h : ‖j (phi a x y z) - j b‖ < 1 := by
    rw [← map_sub]
    apply small
    rw [map_sub, mapPhi, he, sub_self]
  obtain ⟨t,ht,et⟩ := tameLift h3' (unit b hb) h
  rw [mapPhi] at et
  exact descaling ht et

end Tame

/-! Selection of a generator modulo cubes simultaneously at two residue maps. -/

section Selection
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
  {I : Ideal R} {u : R}

lemma single (hu : u ≠ 0) (hI : I ^ 3 = Ideal.span {u}) (f : R →+* k) :
    ∃ g ∈ I, ∃ q : R, g ^ 3 = u * q ∧ f q ≠ 0 := by
  by_contra! bad
  have e : I * I ^ 2 = Ideal.span {u} := by rw [← pow_succ', hI]
  have inc : I * I ^ 2 ≤ Ideal.span {u} * RingHom.ker f := by
    refine Ideal.mul_le.mpr ?_
    intro g hg h hh
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (hI ▸ Ideal.pow_mem_pow hg 3 :
      g ^ 3 ∈ Ideal.span {u})
    have hh3 : h ^ 3 ∈ Ideal.span {u ^ 2} := by
      have hh' := Ideal.pow_mem_pow hh 3
      rw [← pow_mul, Nat.mul_comm, pow_mul, hI, Ideal.span_singleton_pow] at hh'
      exact hh'
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hh3
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (e ▸ Ideal.mul_mem_mul hg hh :
      g * h ∈ Ideal.span {u})
    have er : r ^ 3 = q * t := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hu)
      rw [← mul_pow, ← hr, mul_pow, hq, ht]
      ring
    refine Ideal.mem_span_singleton_mul.mpr ⟨r, ?_, hr.symm⟩
    change f r = 0
    apply eq_zero_of_pow_eq_zero (n := 3)
    rw [← map_pow, er, map_mul, bad g hg q hq, zero_mul]
  rw [e] at inc
  obtain ⟨z,hz,ez⟩ := Ideal.mem_span_singleton_mul.mp (inc (Ideal.mem_span_singleton_self u))
  have ez' : z = 1 := mul_left_cancel₀ hu (ez.trans (mul_one u).symm)
  change f z = 0 at hz
  exact one_ne_zero ((map_one f).symm.trans (ez' ▸ hz : f 1 = 0))

lemma simultaneous (hu : u ≠ 0) (hI : I ^ 3 = Ideal.span {u}) (f l : R →+* k) :
    ∃ g q : R, g ^ 3 = u * q ∧ f q ≠ 0 ∧ l q ≠ 0 := by
  obtain ⟨x,hx,p,hp,hf⟩ := single hu hI f
  obtain ⟨y,hy,q,hq,hl⟩ := single hu hI l
  by_cases hp0 : l p = 0
  · by_cases hq0 : f q = 0
    · have hxy : x * y * (x+y) ∈ Ideal.span {u} := by
        rw [← hI, show I ^ 3 = I * I * I by ring]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) (I.add_mem hx hy)
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hxy
      let s := p + q + 3 * r
      have hs : (x+y)^3 = u * s := by
        calc
          _ = x^3 + y^3 + 3 * (x*y*(x+y)) := by ring
          _ = u * s := by rw [hp,hq,hr]; unfold s; ring
      have er : r^3 = p*q*s := by
        apply mul_left_cancel₀ (pow_ne_zero 3 hu)
        rw [← mul_pow, ← hr, mul_pow, mul_pow, hp, hq, hs]
        ring
      have fr : f r = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 3)
        rw [← map_pow, er, map_mul, map_mul, hq0, mul_zero, zero_mul]
      have lr : l r = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 3)
        rw [← map_pow, er, map_mul, map_mul, hp0, zero_mul, zero_mul]
      exact ⟨x+y,s,hs,by simpa [s,hq0,fr] using hf,by simpa [s,hp0,lr] using hl⟩
    · exact ⟨y,q,hq,hq0,hl⟩
  · exact ⟨x,p,hp,hf,hp0⟩

end Selection

/-! Norms of generators. We extend the ideal to the full integer ring.
The determinant computation follows the argument in the second reduction. -/

section Norms

open scoped QuadraticAlgebra

variable {D : ℤ}

abbrev QD (D : ℤ) := QuadraticAlgebra ℚ (D : ℚ) 0

def toQ (D : ℤ) : Zsqrtd D →+* QD D where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma toQIntegral (z : Zsqrtd D) : IsIntegral ℤ (toQ D z) := by
  let s : QD D := ⟨0,1⟩
  have hs : s ^ 2 = (D : QD D) := by ext <;> simp [s, sq]
  have hi : IsIntegral ℤ s := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hs]; exact isIntegral_intCast _)
  have hz : toQ D z = (z.re : QD D) + (z.im : QD D) * s := by
    ext <;> simp [s,toQ]
  rw [hz]
  exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul hi)

lemma normCube (hD : D < 0) {I : Ideal (Zsqrtd D)} {u : Zsqrtd D}
    (hI : I ^ 3 = Ideal.span {u}) : ∃ m : ℤ, u.norm = m ^ 3 := by
  have : Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r) := by
    refine ⟨fun r hr => ?_⟩
    have hD' : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD
    nlinarith [sq_nonneg r]
  have : FiniteDimensional ℚ (QD D) :=
    Module.Finite.of_basis (QuadraticAlgebra.basis (R := ℚ) (D : ℚ) 0)
  have : CharZero (QD D) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (QD D)).injective
  have : NumberField (QD D) := {}
  let f : Zsqrtd D →+* NumberField.RingOfIntegers (QD D) :=
    { toFun := fun z => ⟨toQ D z, toQIntegral z⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have he : (I.map f) ^ 3 = Ideal.span {f u} := by
    rw [← Ideal.map_pow, hI, Ideal.map_span, Set.image_singleton]
  have habs : (Ideal.absNorm (I.map f)) ^ 3 = (Algebra.norm ℤ (f u)).natAbs := by
    rw [← map_pow, he, Ideal.absNorm_span_singleton]
  have hrat : (Algebra.norm ℤ (f u) : ℚ) = (u.norm : ℚ) := by
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (toQ D u) = (u.norm : ℚ)
    rw [Algebra.norm_apply]
    change (DistribSMul.toLinearMap ℚ (QD D) (toQ D u)).det = (u.norm : ℚ)
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
    simp [QuadraticAlgebra.norm, toQ, Zsqrtd.norm]
  have heq : Algebra.norm ℤ (f u) = u.norm := by exact_mod_cast hrat
  refine ⟨Ideal.absNorm (I.map f), ?_⟩
  rw [← Nat.cast_pow, habs, heq, Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg hD.le _)]

lemma normPower (x : Zsqrtd D) (n : ℕ) : (x ^ n).norm = x.norm ^ n :=
  map_pow Zsqrtd.normMonoidHom x n

lemma quotientNorm (hD : D < 0) {I : Ideal (Zsqrtd D)} {u g q : Zsqrtd D}
    (hu : u ≠ 0) (hI : I ^ 3 = Ideal.span {u}) (hg : g ^ 3 = u * q) :
    ∃ n : ℤ, q.norm = n ^ 3 := by
  obtain ⟨m,hm⟩ := normCube hD hI
  have hn : m ^ 3 ≠ 0 := hm ▸ (Zsqrtd.norm_eq_zero_iff hD u).not.mpr hu
  have h : g.norm ^ 3 = m ^ 3 * q.norm := by
    rw [← normPower, hg, Zsqrtd.norm_mul, hm]
  obtain ⟨n,hn'⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (show m ^ 3 ∣ g.norm ^ 3 from ⟨_,h⟩)
  refine ⟨n, mul_left_cancel₀ hn ?_⟩
  rw [← h, hn', mul_pow]

end Norms

/-! Arithmetic of the quadratic order modulo nine. -/

abbrev Digit := ZMod 9
abbrev Pair := Digit × Digit

def prod (d : Digit) (x y : Pair) : Pair :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def square (d : Digit) (x : Pair) : Pair := prod d x x

def eighth (d : Digit) (x : Pair) : Pair :=
  square d (square d (square d x))

def rep (d i : Digit) : Pair := (1 - d * i * i, i)

def rule (d : Digit) (a b t : Pair) : Prop :=
  b = (1, 0) + prod d a t ∨ b = a + t ∨ b = square d a + t ∨
    a = (1, 0) + prod d b t

instance (d : Digit) (a b t : Pair) : Decidable (rule d a b t) := by
  unfold rule
  infer_instance

set_option maxHeartbeats 4000000 in
lemma tableOne : ∀ d a b : Digit, d ≠ 0 → (a * a - d * b * b) ^ 2 = 1 →
    let z := eighth d (a,b)
    z = rep d z.2 ∧ 3 * d * z.2 = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma tableTwo : ∀ d i j : Digit, d ≠ 0 → 3 * d * i = 0 → 3 * d * j = 0 →
    let a := rep d i
    let b := rep d j
    rule d a b (0, 0) ∨ rule d a b (0, d) ∨ rule d a b (0, -d) := by
  decide +kernel

lemma tableSix : ∀ n : Digit, 3 * n ≠ 0 → (n ^ 3) ^ 2 = 1 := by
  decide +kernel

/-! Transport the finite calculation back to divisibility in the order. -/

section Reduction

variable {D : ℤ}

def red (x : Zsqrtd D) : Pair := (x.re, x.im)

lemma redAdd (x y : Zsqrtd D) : red (x+y) = red x + red y := by
  simp [red, Prod.mk_add_mk]

lemma redMul (x y : Zsqrtd D) : red (x*y) = prod D (red x) (red y) := by
  simp [red,prod,Zsqrtd.re_mul,Zsqrtd.im_mul]

lemma redSq (x : Zsqrtd D) : red (x^2) = square D (red x) := by
  rw [sq,redMul]
  rfl

lemma redOne : red (1 : Zsqrtd D) = (1,0) := by simp [red]

lemma redEight (x : Zsqrtd D) : red (x^8) = eighth D (red x) := by
  rw [show x^8 = ((x^2)^2)^2 by ring,redSq,redSq,redSq]
  rfl

lemma divides {x y : Zsqrtd D} (he : red x = red y) : (9 : Zsqrtd D) ∣ y - x := by
  have hr := ZMod.intCast_eq_intCast_iff_dvd_sub x.re y.re 9 |>.mp (congrArg Prod.fst he)
  have hi := ZMod.intCast_eq_intCast_iff_dvd_sub x.im y.im 9 |>.mp (congrArg Prod.snd he)
  have h : ((9 : ℤ) : Zsqrtd D) ∣ y - x :=
    (Zsqrtd.intCast_dvd _ _).mpr ⟨hr,hi⟩
  simpa using h

lemma allowed (hD : (D : Digit) ≠ 0) (x : Zsqrtd D)
    (hx : (x.norm : Digit)^2 = 1) :
    ∃ i, red (x^8) = rep D i ∧ 3 * (D : Digit) * i = 0 := by
  rw [redEight]
  refine ⟨(eighth D (red x)).2, tableOne D x.re x.im hD ?_⟩
  simpa [Zsqrtd.norm_def] using hx

/-- A congruence allowing a direct solution or a solution of the reverse equation. -/
lemma fourRules (hD : Squarefree D) {x y : Zsqrtd D} (hx : (x.norm : Digit)^2 = 1)
    (hy : (y.norm : Digit)^2 = 1) :
    ∃ t : Zsqrtd D,
      (9 : Zsqrtd D) ∣ (1+x^8*t^3) - y^8 ∨
      (9 : Zsqrtd D) ∣ (x^8+t^3) - y^8 ∨
      (9 : Zsqrtd D) ∣ ((x^8)^2+t^3) - y^8 ∨
      (9 : Zsqrtd D) ∣ (1+y^8*t^3) - x^8 := by
  have hd : (D : Digit) ≠ 0 := by
    intro he
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd D 9).mp he
    have hunit := hD 3 (by norm_num; exact hdvd)
    norm_num [Int.isUnit_iff_natAbs_eq] at hunit
  obtain ⟨i,hi,hi'⟩ := allowed hd x hx
  obtain ⟨j,hj,hj'⟩ := allowed hd y hy
  have ht : ∃ t : Zsqrtd D, rule D (red (x^8)) (red (y^8)) (red (t^3)) := by
    rw [hi,hj]
    rcases tableTwo D i j hd hi' hj' with h | h | h
    · exact ⟨0,by simpa [red] using h⟩
    · refine ⟨Zsqrtd.sqrtd, ?_⟩
      rw [show red ((Zsqrtd.sqrtd : Zsqrtd D)^3) = (0,(D : Digit)) by
        simp [red, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.sqrtd]]
      exact h
    · refine ⟨-Zsqrtd.sqrtd, ?_⟩
      rw [show red ((-Zsqrtd.sqrtd : Zsqrtd D)^3) = (0,-(D : Digit)) by
        simp [red, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.sqrtd]]
      exact h
  obtain ⟨t,ht⟩ := ht
  refine ⟨t, ?_⟩
  rcases ht with h | h | h | h
  · exact Or.inl (divides (by rw [redAdd,redOne,redMul]; exact h))
  · exact Or.inr (Or.inl (divides (by rw [redAdd]; exact h)))
  · exact Or.inr (Or.inr (Or.inl (divides (by rw [redAdd,redSq]; exact h))))
  · exact Or.inr (Or.inr (Or.inr (divides (by rw [redAdd,redOne,redMul]; exact h))))

end Reduction

/-! The ramified and unramified cases above three. -/

section Wild

variable {E : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  {D : ℤ}

/-- A congruence modulo nine determines a cube class at a place above three. -/
lemma fromNine (f : Zsqrtd D →+* E) (hint : ∀ x, ‖f x‖ ≤ 1)
    (h3 : ‖(3 : E)‖ < 1) {b c : Zsqrtd D} (hb : ‖f b‖ = 1)
    (he : (9 : Zsqrtd D) ∣ c - b) : ∃ t : E, t ≠ 0 ∧ f c = f b * t ^ 3 := by
  obtain ⟨z,hz⟩ := he
  refine wildLift h3 hb (hint z) ?_
  simpa only [map_sub, map_mul, map_ofNat] using congrArg f hz

omit [IsUltrametricDist E] [CompleteSpace E] in
/-- The reversed congruence may require denominators in the local field. -/
lemma reverseCase {a b t h : E} (h3 : (3 : E) ≠ 0) (ha : a ≠ 0)
    (hh : h ≠ 0) (he : 1 + b * t ^ 3 = a * h ^ 3) : Sol a b := by
  by_cases ht : t = 0
  · apply ofCube h3 ha (r := h⁻¹)
    simp [ht] at he
    rw [inv_pow, ← one_div, div_eq_iff (pow_ne_zero _ hh)]
    exact he
  · refine ⟨-1/t, h/t, 0, ?_⟩
    unfold phi
    field_simp
    linear_combination -he

lemma wildSol [CharZero E] (hD : Squarefree D) (f : Zsqrtd D →+* E)
    (hint : ∀ x, ‖f x‖ ≤ 1) (h3 : ‖(3 : E)‖ < 1)
    (x y : Zsqrtd D) (hx : (x.norm : Digit)^2 = 1) (hy : (y.norm : Digit)^2 = 1)
    (ha : ‖f (x^8)‖ = 1) (hb : ‖f (y^8)‖ = 1) : Sol (f (x^8)) (f (y^8)) := by
  obtain ⟨t,ht | ht | ht | ht⟩ := fourRules hD hx hy
  · obtain ⟨h,hh,he⟩ := fromNine f hint h3 hb ht
    refine descaling (x := 1) (y := f t) (z := 0) hh ?_
    rw [← he]
    simp [phi]
  · obtain ⟨h,hh,he⟩ := fromNine f hint h3 hb ht
    refine descaling (x := f t) (y := 1) (z := 0) hh ?_
    rw [← he]
    simp [phi,add_comm]
  · obtain ⟨h,hh,he⟩ := fromNine f hint h3 hb ht
    refine descaling (x := f t) (y := 0) (z := 1) hh ?_
    rw [← he]
    simp [phi,add_comm]
  · obtain ⟨h,hh,he⟩ := fromNine f hint h3 ha ht
    have hn : f (x^8) ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
    refine reverseCase (t := f t) (by norm_num) hn hh ?_
    rw [← he, map_add, map_one, map_mul, map_pow, map_pow]

end Wild

/-! Combine the two local arguments and undo the scaling. -/

section Units

variable {D : ℤ} {O k E : Type*} [CommRing O] [Field k]
  [NormedField E]

/-- In residue characteristic three the norm of a simultaneous unit, if a cube,
has square one modulo nine. -/
lemma normResidue (l : Zsqrtd D →+* k) (h3 : (3 : k) = 0) {q : Zsqrtd D}
    (hq : l q ≠ 0) (hq' : l (star q) ≠ 0) (hc : ∃ m : ℤ, q.norm = m ^ 3) :
    (q.norm : Digit) ^ 2 = 1 := by
  obtain ⟨m,hm⟩ := hc
  have hn : (m : k) ^ 3 ≠ 0 := by
    rw [← Int.cast_pow, ← hm, ← map_intCast l, Zsqrtd.norm_eq_mul_conj, map_mul]
    exact mul_ne_zero hq hq'
  rw [hm,Int.cast_pow]
  apply tableSix
  intro he
  have h : (9 : ℤ) ∣ 3 * m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact he)
  obtain ⟨n,hn'⟩ := show (3 : ℤ) ∣ m by omega
  rw [hn',Int.cast_mul,Int.cast_ofNat,h3,zero_mul,zero_pow (by decide)] at hn
  exact hn rfl

/-- Normalize two simultaneous units by taking eighth powers.
The sign on the second generator is handled during the final scaling. -/
lemma unitSol [Finite k] [IsUltrametricDist E] [CompleteSpace E] [CharZero E]
    (hD : Squarefree D) (i : Zsqrtd D →+* O) (ρ : O →+* k) (j : O →+* E)
    (sur : Function.Surjective ρ) (hint : ∀ x, ‖j x‖ ≤ 1)
    (unit : ∀ x, ρ x ≠ 0 → ‖j x‖ = 1) (small : ∀ x, ρ x = 0 → ‖j x‖ < 1)
    {q r : Zsqrtd D} (hq : ρ (i q) ≠ 0) (hq' : ρ (i (star q)) ≠ 0)
    (hr : ρ (i r) ≠ 0) (hr' : ρ (i (star r)) ≠ 0)
    (cq : ∃ m : ℤ, q.norm = m ^ 3) (cr : ∃ n : ℤ, r.norm = n ^ 3) :
    Sol (j (i ((q^2*r)^8))) (j (i ((q^2*star r)^8))) := by
  have ha : ρ (i ((q^2*r)^8)) ≠ 0 := by
    simp only [map_pow,map_mul]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hq) hr)
  have hb : ρ (i ((q^2*star r)^8)) ≠ 0 := by
    simp only [map_pow,map_mul]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hq) hr')
  by_cases h3 : (3 : k) = 0
  · have h3' : ‖(3 : E)‖ < 1 := by
      simpa only [map_ofNat] using small 3 (by simpa only [map_ofNat] using h3)
    have eq := normResidue (ρ.comp i) h3 (q := q) hq hq' cq
    have er := normResidue (ρ.comp i) h3 (q := r) hr hr' cr
    refine wildSol hD (j.comp i) (fun x => hint (i x)) h3' _ _ ?_ ?_
      (unit _ ha) (unit _ hb)
    · rw [Zsqrtd.norm_mul, normPower, Int.cast_mul, Int.cast_pow, eq, one_mul, er]
    · rw [Zsqrtd.norm_mul, normPower, Zsqrtd.norm_conj, Int.cast_mul, Int.cast_pow, eq,
        one_mul, er]
  · exact tameSol ρ j sur unit small h3 ha hb

/-- Apply scaling to both generators, with conjugation in the quadratic order. -/
lemma rescale (f : Zsqrtd D →+* E) (inj : Function.Injective f)
    {u v g h q r : Zsqrtd D} (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (eg : g ^ 3 = u * q) (eh : h ^ 3 = v * r)
    (sol : Sol (f ((q^2*r)^8)) (f ((q^2*star r)^8))) :
    Sol (f v / f u) (-f (star v) / f u) := by
  have nz {x : Zsqrtd D} (hx : x ≠ 0) : f x ≠ 0 := fun e => hx (inj (e.trans (map_zero f).symm))
  have hv' : -f (star v) ≠ 0 := neg_ne_zero.mpr (nz (star_ne_zero.mpr hv))
  have hr' : f (star r) ≠ 0 := nz (star_ne_zero.mpr hr)
  have eg' : (f g)^3 = f u * f q := by rw [← map_pow, eg, map_mul]
  have eh' : (f h)^3 = f v * f r := by rw [← map_pow, eh, map_mul]
  have eh'' : (-f (star h))^3 = -f (star v) * f (star r) := by
    rw [show (-f (star h))^3 = -(f (star h)^3) by ring, ← map_pow, ← star_pow, eh, star_mul, map_mul]
    ring
  obtain ⟨c,hc,ec⟩ := coefficient (nz hu) (nz hv) (nz hq) (nz hr) eg' eh'
  obtain ⟨d,_,ed⟩ := coefficient (nz hu) hv' (nz hq) hr' eg' eh''
  rw [ec,ed]
  simp only [map_pow,map_mul] at sol
  exact scale hc sol

end Units

end MO39801

/-! Application to the two residue maps at a finite place of the given field. -/

open MO39801 NumberField

theorem OMA.solution : OMA.R_mo_39801_R1_H1_R1.H2 := by
  intro D hD hsf _ I J u v hu hv hI hJ F _ _ s hs
  dsimp only
  intro w
  let O := RingOfIntegers F
  let E := w.adicCompletion F
  let emb := algebraMap F E
  have : CharZero E := charZero_of_injective_algebraMap emb.injective
  let j : O →+* E := emb.comp (algebraMap O F)
  have hj : Function.Injective j :=
    emb.injective.comp (FaithfulSMul.algebraMap_injective O F)
  have hs0 : IsIntegral ℤ s := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hs]; exact isIntegral_intCast _)
  let s0 : O := ⟨s,hs0⟩
  have hs1 : s0 * s0 = (D : O) := by
    apply FaithfulSMul.algebraMap_injective O F
    rw [map_mul, map_intCast]
    exact (sq s).symm.trans hs
  let i : Zsqrtd D →+* O := Zsqrtd.lift ⟨s0,hs1⟩
  have hi : Function.Injective i :=
    Zsqrtd.lift_injective ⟨s0,hs1⟩ (fun n => ne_of_lt (hD.trans_le (mul_self_nonneg n)))
  have : IsDomain (Zsqrtd D) := hi.isDomain i
  let f := j.comp i
  have hf : Function.Injective f := hj.comp hi
  let k := O ⧸ w.asIdeal
  let _ : Field k := Ideal.Quotient.field w.asIdeal
  let ρ : O →+* k := Ideal.Quotient.mk w.asIdeal
  let l := ρ.comp i
  let l' := l.comp (starRingEnd (Zsqrtd D))
  obtain ⟨g,q,eg,hq,hq'⟩ := simultaneous hu hI l l'
  obtain ⟨h,r,eh,hr,hr'⟩ := simultaneous hv hJ l l'
  have hint (x : O) : ‖j x‖ ≤ 1 := FinitePlace.norm_le_one F w x
  have unit (x : O) (hx : ρ x ≠ 0) : ‖j x‖ = 1 :=
    (FinitePlace.norm_eq_one_iff_notMem F w x).mpr
      (fun hmem => hx (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  have small (x : O) (hx : ρ x = 0) : ‖j x‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem F w x).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have sol := unitSol hsf i ρ j (Ideal.Quotient.mk_surjective) hint unit small
    (q := q) (r := r) hq hq' hr hr' (quotientNorm hD hu hI eg) (quotientNorm hD hv hJ eh)
  have nq : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  have nr : r ≠ 0 := fun e => hr (by rw [e,map_zero])
  have result := rescale f hf hu hv nq nr eg eh sol
  have evalF (x : Zsqrtd D) : f x = emb ((x.re : F) + (x.im : F)*s) := by
    change emb (algebraMap O F (i x)) = _
    unfold i
    rw [Zsqrtd.lift_apply_apply, map_add, map_mul, map_intCast, map_intCast]
    rfl
  rw [evalF,evalF,evalF,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg,neg_mul,
    ← sub_eq_add_neg] at result
  change Sol (emb (((v.re : F) + (v.im : F)*s) / ((u.re : F) + (u.im : F)*s)))
    (emb (-((v.re : F) - (v.im : F)*s) / ((u.re : F) + (u.im : F)*s)))
  rw [map_div₀, map_div₀, map_neg]
  exact result
