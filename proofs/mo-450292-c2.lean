import OMAStatements.S_mo_450292_c2

namespace OMA.S_mo_450292_c2
open Polynomial
open scoped KaehlerDifferential
variable {R : Type} [CommRing R] {t s : R}

lemma forms (R : Type) [CommRing R] : NerveForms R := by
  intro n
  refine ⟨(KaehlerDifferential.mvPolynomialBasis R (Fin n)).repr, ?_, ?_⟩
  · intro i
    exact KaehlerDifferential.mvPolynomialBasis_repr_D_X R _ i
  · intro i j
    simp only [map_add, KaehlerDifferential.mvPolynomialBasis_repr_D_X]

lemma coLie_calc (s : R) : CoLie s := by
  intro A a
  let e := KaehlerDifferential.polynomialEquiv R
  let l : Ω[R[X]⁄R] →+ A :=
    { toFun := fun w => A.base ((e w).eval 0) * a
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }
  constructor
  · intro ha
    refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p w
      change A.base ((e (p • w)).eval 0) * a = A.base (p.eval 0) * (A.base ((e w).eval 0) * a)
      rw [map_smul, smul_eq_mul, eval_mul, map_mul, mul_assoc]
    · intro w
      exact dvd_mul_of_dvd_right ha _
    · simp [l, e]
    · rintro l' ⟨hp, _, hx⟩
      apply AddMonoidHom.ext
      intro w
      obtain ⟨p, rfl⟩ := e.symm.surjective w
      change l' (p • KaehlerDifferential.D R R[X] X) = A.base ((e (e.symm p)).eval 0) * a
      rw [hp, hx, e.apply_symm_apply]
  · rintro ⟨l', ⟨_, h, rfl⟩, _⟩
    exact h _

lemma complex_calc (s : R) : BarComplex s := by
  constructor
  · rintro u ⟨hu, hs⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro A B f hf x y
      simp only [d1, map_sub, hu A B f hf, map_add]
    · intro A x y
      exact dvd_sub (dvd_sub (hs A _) (hs A _)) (hs A _)
    · funext A x y z
      change d2 (d1 u) A x y z = 0
      simp only [d2, d1, add_assoc]
      abel
  · rintro c ⟨hc, hs⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro A B f hf x y z
      simp only [d2, map_sub, map_add, hc A B f hf]
    · intro A x y z
      exact dvd_sub (dvd_sub (dvd_add (hs A _ _) (hs A _ _)) (hs A _ _)) (hs A _ _)
    · funext A x y z w
      change d3 (d2 c) A x y z w = 0
      simp only [d3, d2, add_assoc]
      abel

lemma poly_calc (s : R) : PolynomialCoefficients s := by
  intro n c
  constructor
  · rintro ⟨hn, hd⟩
    let P : Test R := ⟨MvPolynomial (Fin n) R, MvPolynomial.C⟩
    obtain ⟨p, hp⟩ := hd P MvPolynomial.X
    refine ⟨p, ?_⟩
    intro A x
    let f := MvPolynomial.eval₂Hom A.base x
    have hf : f.comp P.base = A.base := by
      ext r
      exact MvPolynomial.eval₂Hom_C A.base x r
    have hx : f ∘ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) = x := by
      funext i
      simp [f]
    have h := hn P A f hf MvPolynomial.X
    rw [hp, map_mul, hx] at h
    rw [← h]
    exact congrArg (fun z => z * f p) (MvPolynomial.eval₂Hom_C A.base x s)
  · rintro ⟨p, hp⟩
    constructor
    · intro A B f hf x
      have h : f.comp (MvPolynomial.eval₂Hom A.base x) =
          MvPolynomial.eval₂Hom B.base (f ∘ x) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
          exact DFunLike.congr_fun hf r
        · intro i
          simp
      rw [hp, hp, map_mul, show f (A.base s) = B.base s from DFunLike.congr_fun hf s]
      exact congrArg (fun z => B.base s * z) (DFunLike.congr_fun h p)
    · intro A x
      exact ⟨_, hp A x⟩

/- 在同余对构成的测试代数上使用自然性，同时记录系数理想与自变量的同余。
   这样即使 A 在 R 上不平坦，也无需约去幂零因子。 -/
def pairs {B : Type} [CommRing B] (a : B) : Subring (B × B) where
  carrier := {p | a ∣ p.1 - p.2}
  zero_mem' := by change a ∣ (0:B) - 0; simp
  one_mem' := by change a ∣ (1:B) - 1; simp
  add_mem' := by
    intro p q hp hq
    change a ∣ (p.1 + q.1) - (p.2 + q.2)
    rw [add_sub_add_comm]
    exact dvd_add hp hq
  neg_mem' := by
    intro p hp
    change a ∣ -p.1 - -p.2
    rw [← neg_sub_neg, neg_neg, neg_neg, ← neg_sub]
    exact dvd_neg.mpr hp
  mul_mem' := by
    intro p q hp hq
    change a ∣ p.1 * q.1 - p.2 * q.2
    rw [show p.1 * q.1 - p.2 * q.2 =
      (p.1-p.2) * q.1 + p.2 * (q.1-q.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hq _)

def pairTest (A : Test R) (a : A) : Test R :=
  ⟨↥(pairs a), (A.base.prod A.base).codRestrict (pairs a) (by
    intro r
    change a ∣ A.base r - A.base r
    simp)⟩

lemma pair_dvd (A : Test R) (a : A) (s : R) (z : pairTest A a)
    (h : (pairTest A a).base s ∣ z) :
    A.base s * a ∣ z.val.1 - z.val.2 := by
  obtain ⟨w, rfl⟩ := h
  change A.base s * a ∣ A.base s * w.val.1 - A.base s * w.val.2
  rw [← mul_sub]
  exact mul_dvd_mul_left _ w.property

lemma congr2 {c : Binary R} (hc : C2 s c) (A : Test R) {a x y x' y' : A}
    (hx : a ∣ x - x') (hy : a ∣ y - y') :
    A.base s * a ∣ c A x y - c A x' y' := by
  let P := pairTest A a
  let X : P := ⟨(x,x'), hx⟩
  let Y : P := ⟨(y,y'), hy⟩
  let f : P →+* A := (RingHom.fst A A).comp (pairs a).subtype
  let g : P →+* A := (RingHom.snd A A).comp (pairs a).subtype
  have h := pair_dvd A a s _ (hc.2 P X Y)
  change A.base s * a ∣ f (c P X Y) - g (c P X Y) at h
  rw [hc.1 P A f rfl, hc.1 P A g rfl] at h
  exact h

lemma const1 {u : Unary R} (hu : C1 s u) (hts : t*s = 0)
    (A : Test R) {x y : A} (hx : A.base t ∣ x - y) : u A x = u A y := by
  let a := A.base t
  let P := pairTest A a
  let X : P := ⟨(x,y), hx⟩
  let f : P →+* A := (RingHom.fst A A).comp (pairs a).subtype
  let g : P →+* A := (RingHom.snd A A).comp (pairs a).subtype
  have h := pair_dvd A a s _ (hu.2 P X)
  change A.base s * A.base t ∣ f (u P X) - g (u P X) at h
  rw [hu.1 P A f rfl, hu.1 P A g rfl, mul_comm, ← map_mul, hts, map_zero,
      zero_dvd_iff, sub_eq_zero] at h
  exact h

lemma const3 {b : Ternary R} (hb : C3 s b) (hts : t*s = 0) (A : Test R)
    {x y z x' y' z' : A} (hx : A.base t ∣ x - x') (hy : A.base t ∣ y - y')
    (hz : A.base t ∣ z - z') : b A x y z = b A x' y' z' := by
  let a := A.base t
  let P := pairTest A a
  let X : P := ⟨(x,x'), hx⟩
  let Y : P := ⟨(y,y'), hy⟩
  let Z : P := ⟨(z,z'), hz⟩
  let f : P →+* A := (RingHom.fst A A).comp (pairs a).subtype
  let g : P →+* A := (RingHom.snd A A).comp (pairs a).subtype
  have h := pair_dvd A a s _ (hb.2 P X Y Z)
  change A.base s * A.base t ∣ f (b P X Y Z) - g (b P X Y Z) at h
  rw [hb.1 P A f rfl, hb.1 P A g rfl, mul_comm, ← map_mul, hts, map_zero,
      zero_dvd_iff, sub_eq_zero] at h
  exact h

lemma zeroDiff {B : Type} [CommRing B] {a : B} (x : B) : a ∣ x-x := by simp

lemma fixed {B : Type} [CommRing B] (a : B) (ha : IsNilpotent a) (f : B → B)
    (hf : ∀ (n : ℕ) (x y : B), a^n ∣ x-y → a^(n+1) ∣ f x - f y) :
    ∃! x, f x = x := by
  obtain ⟨n, hn⟩ := ha
  have approx : ∀ i : ℕ, ∃ x, a^i ∣ f x - x := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i hi =>
      obtain ⟨x, hx⟩ := hi
      exact ⟨f x, hf i _ _ hx⟩
  obtain ⟨x, hx⟩ := approx n
  rw [hn, zero_dvd_iff, sub_eq_zero] at hx
  refine ⟨x, hx, ?_⟩
  intro y hy
  have close : ∀ i : ℕ, a^i ∣ y-x := by
    intro i
    induction i with
    | zero => simp
    | succ i hi =>
      simpa only [hy, hx] using hf i _ _ hi
  simpa only [hn, zero_dvd_iff, sub_eq_zero] using close n

lemma translates {F : Binary R} (hF : C2 t (F - ga R)) (ht : IsNilpotent t)
    (A : Test R) (x z : A) : ∃! y, F A x y = z := by
  let f : A → A := fun y => z - x - (F A x y - (x+y))
  have h : ∀ y, F A x y = z ↔ f y = y := by
    intro y
    dsimp [f]
    constructor <;> intro e <;> linear_combination -e
  simp_rw [h]
  apply fixed (A.base t) (ht.map A.base)
  intro i y w hy
  have hd := congr2 hF A (zeroDiff x) hy
  change A.base t * A.base t ^ i ∣
    (F A x y - (x+y)) - (F A x w - (x+w)) at hd
  rw [pow_succ']
  rw [show f y - f w = -((F A x y - (x+y)) - (F A x w - (x+w))) by
        dsimp [f]; abel]
  exact dvd_neg.mpr hd

lemma nat_of_close {F : Binary R} (hF : C2 t (F - ga R)) : Natural F := by
  intro A B f hf x y
  have h := hF.1 A B f hf x y
  change f (F A x y - (x+y)) = F B (f x) (f y) - (f x + f y) at h
  rw [map_sub, map_add] at h
  exact sub_left_inj.mp h


lemma law_iff {F : Binary R} (hF : C2 t (F - ga R)) (ht : IsNilpotent t) :
    GroupLaw F ↔ defect F = 0 := by
  constructor
  · intro h
    funext A x y z
    exact sub_eq_zero.mpr ((h.2 A).1 x y z)
  intro h
  have hn := nat_of_close hF
  refine ⟨hn, ?_⟩
  intro A
  have assoc : ∀ x y z, F A (F A x y) z = F A x (F A y z) := by
    intro x y z
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun (congrFun h A) x) y) z)
  let op : Binary R := fun B x y => F B y x
  have ho : C2 t (op - ga R) := by
    constructor
    · intro B C f hf x y
      change f (F B y x - (x+y)) = F C (f y) (f x) - (f x + f y)
      rw [map_sub, map_add, hn B C f hf]
    · intro B x y
      change B.base t ∣ F B y x - (x+y)
      rw [add_comm x y]
      exact hF.2 B y x
  have left : ∀ x z : A, ∃! y, F A x y = z := translates hF ht A
  have right : ∀ x z : A, ∃! y, F A y x = z := translates ho ht A
  obtain ⟨e, he, _⟩ := left 0 0
  obtain ⟨e', he', _⟩ := right 0 0
  have le : ∀ x, F A e x = x := by
    intro x
    apply (left 0 (F A 0 x)).unique _ rfl
    rw [← assoc, he]
  have re' : ∀ x, F A x e' = x := by
    intro x
    apply (right 0 (F A x 0)).unique _ rfl
    rw [assoc, he']
  have ee : e' = e := (le e').symm.trans (re' e)
  subst e'
  refine ⟨assoc, e, fun x => ⟨le x, re' x⟩, ?_⟩
  intro x
  obtain ⟨y, hy, _⟩ := left x e
  refine ⟨y, hy, (left x x).unique ?_ (re' x)⟩
  rw [← assoc, hy, le]


lemma constant2 {c : Binary R} (hc : C2 s c) (hts : t*s = 0)
    (A : Test R) {x y x' y' : A}
    (hx : A.base t ∣ x - x') (hy : A.base t ∣ y - y') :
    c A x y = c A x' y' := by
  have h := congr2 hc A hx hy
  rw [mul_comm, ← map_mul, hts, map_zero, zero_dvd_iff, sub_eq_zero] at h
  exact h

lemma linear_part {F : Binary R} (hF : C2 t (F - ga R)) (hts : t*s = 0)
    (A : Test R) {x y x' y' : A}
    (hx : A.base s ∣ x - x') (hy : A.base s ∣ y - y') :
    F A x y - F A x' y' = (x-x') + (y-y') := by
  have h := constant2 hF (mul_comm s t |>.trans hts) A hx hy
  change F A x y - (x+y) = F A x' y' - (x'+y') at h
  linear_combination h

lemma pentagon {F : Binary R} (hF : C2 t (F - ga R)) (hts : t*s = 0)
    (hd : C3 s (defect F)) : d3 (defect F) = 0 := by
  funext A x y z w
  have ht : ∀ u v, A.base t ∣ F A u v - (u+v) := hF.2 A
  have h₁ := const3 hd hts A (ht x y) (zeroDiff z) (zeroDiff w)
  have h₂ := const3 hd hts A (zeroDiff x) (ht y z) (zeroDiff w)
  have h₃ := const3 hd hts A (zeroDiff x) (zeroDiff y) (ht z w)
  have h₄ := linear_part hF hts A (zeroDiff x)
    (show A.base s ∣ F A (F A y z) w - F A y (F A z w) from hd.2 A y z w)
  have h₅ := linear_part hF hts A
    (show A.base s ∣ F A (F A x y) z - F A x (F A y z) from hd.2 A x y z) (zeroDiff w)
  change d3 (defect F) A x y z w = 0
  unfold d3
  rw [← h₁, ← h₂, ← h₃]
  unfold defect
  linear_combination -h₄ - h₅


lemma change_defect {F c : Binary R} (hF : C2 t (F - ga R)) (hts : t*s = 0)
    (hd : t ∣ s) (hc : C2 s c) : defect (F + c) = defect F + d2 c := by
  funext A x y z
  have ht : ∀ u v, A.base t ∣ F A u v - (u+v) := hF.2 A
  have hs : ∀ u v, A.base s ∣ (F A u v + c A u v) - F A u v := by
    intro u v
    rw [add_sub_cancel_left]
    exact hc.2 A _ _
  have hp : ∀ u v, A.base t ∣ (F A u v + c A u v) - (u+v) := by
    intro u v
    rw [add_sub_right_comm]
    exact dvd_add (ht u v) ((map_dvd A.base hd).trans (hc.2 A u v))
  have h₁ := linear_part hF hts A (hs x y) (zeroDiff z)
  have h₂ := linear_part hF hts A (zeroDiff x) (hs y z)
  simp only [defect, d2, Pi.add_apply]
  rw [constant2 hc hts A (hp x y) (zeroDiff z),
      constant2 hc hts A (zeroDiff x) (hp y z)]
  linear_combination h₁ - h₂

lemma cadd {c b : Binary R} (hc : C2 s c) (hb : C2 s b) : C2 s (c+b) := by
  constructor
  · intro A B f hf x y
    simp only [Pi.add_apply, map_add, hc.1 A B f hf, hb.1 A B f hf]
  · intro A x y
    exact dvd_add (hc.2 A x y) (hb.2 A x y)

lemma cneg {c : Binary R} (hc : C2 s c) : C2 s (-c) := by
  constructor
  · intro A B f hf x y
    simp only [Pi.neg_apply, map_neg, hc.1 A B f hf]
  · intro A x y
    exact dvd_neg.mpr (hc.2 A x y)

lemma nearby {F G : Binary R} (hF : C2 t (F - ga R)) (hd : t ∣ s)
    (hc : C2 s (G-F)) : C2 t (G - ga R) := by
  have h : C2 t (G-F) :=
    ⟨hc.1, fun A x y => (map_dvd A.base hd).trans (hc.2 A x y)⟩
  simpa only [sub_add_sub_cancel] using cadd h hF


lemma gauge {G H : Binary R} (hG : C2 t (G - ga R)) (hH : C2 t (H - ga R))
    (hts : t*s = 0) (hd : t ∣ s) {u : Unary R} (hu : C1 s u) :
    Intertwines G H u ↔ H - G = d1 u := by
  have eq : ∀ (A : Test R) (x y : A),
      (G A x y + u A (G A x y) = H A (x + u A x) (y + u A y)) ↔
      H A x y - G A x y = d1 u A x y := by
    intro A x y
    have hs : ∀ a, A.base s ∣ a + u A a - a := by
      intro a
      rw [add_sub_cancel_left]
      exact hu.2 A a
    have h := linear_part hH hts A (hs x) (hs y)
    rw [const1 hu hts A (show A.base t ∣ G A x y - (x+y) from hG.2 A x y)]
    unfold d1
    constructor <;> intro e <;> linear_combination -e - h
  constructor
  · intro h
    funext A x y
    exact (eq A x y).mp ((h A).2 x y)
  intro h A
  refine ⟨?_, fun x y => (eq A x y).mpr ?_⟩
  · have hi : Function.LeftInverse (fun a => a - u A a) (fun a => a + u A a) := by
      intro a
      have hx : A.base t ∣ a + u A a - a := by
        rw [add_sub_cancel_left]
        exact (map_dvd A.base hd).trans (hu.2 A a)
      change a + u A a - u A (a + u A a) = a
      rw [const1 hu hts A hx, add_sub_cancel_right]
    refine ⟨hi.injective, ?_⟩
    intro a
    refine ⟨a - u A a, ?_⟩
    have hx : A.base t ∣ a - u A a - a := by
      rw [sub_right_comm, sub_self, zero_sub]
      exact dvd_neg.mpr ((map_dvd A.base hd).trans (hu.2 A a))
    change a - u A a + u A (a - u A a) = a
    rw [const1 hu hts A hx, sub_add_cancel]
  · exact congrFun (congrFun (congrFun h A) x) y

lemma classify (ht : IsNilpotent t) (hd : t ∣ s) (hts : t*s = 0) : Classification t s := by
  intro F hF hb
  refine ⟨pentagon hF hts hb, fun _ => change_defect hF hts hd, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨G, hc, hg⟩
      have he := change_defect hF hts hd hc
      rw [add_sub_cancel, (law_iff (nearby hF hd hc) ht).mp hg] at he
      refine ⟨-(G-F), cneg hc, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he.symm]
      funext A x y z
      simp only [Pi.neg_apply, d2]
      abel
    · rintro ⟨c, hc, he⟩
      have h : C2 s ((F + -c) - F) := by
        rw [add_sub_cancel_left]
        exact cneg hc
      refine ⟨F + -c, h, (law_iff (nearby hF hd h) ht).mpr ?_⟩
      rw [change_defect hF hts hd (cneg hc), he]
      funext A x y z
      simp only [Pi.add_apply, Pi.neg_apply, d2, Pi.zero_apply]
      abel
  · rintro G ⟨hg, lg⟩ H
    have hG := nearby hF hd hg
    have gd := (law_iff hG ht).mp lg
    constructor
    · rintro ⟨hh, lh⟩
      have hc : C2 s (H-G) := by
        simpa only [neg_sub, sub_add_sub_cancel] using cadd hh (cneg hg)
      refine ⟨hc, ?_⟩
      have he := change_defect hG hts hd hc
      rw [add_sub_cancel, gd, zero_add, (law_iff (nearby hF hd hh) ht).mp lh] at he
      exact he.symm
    · rintro ⟨hc, he⟩
      have hh : C2 s (H-F) := by
        simpa only [sub_add_sub_cancel] using cadd hc hg
      refine ⟨hh, (law_iff (nearby hF hd hh) ht).mpr ?_⟩
      have e := change_defect hG hts hd hc
      rw [add_sub_cancel, gd, he, zero_add] at e
      exact e
  · intro G H hg hh u hu
    exact gauge (nearby hF hd hg.1) (nearby hF hd hh.1) hts hd hu


lemma example_close (t : R) : C2 t (exampleLaw t - ga R) := by
  constructor
  · intro A B f hf x y
    simp only [Pi.sub_apply, exampleLaw, ga, map_sub, map_add, map_mul, map_pow,
      show f (A.base t) = B.base t from DFunLike.congr_fun hf t]
  · intro A x y
    simp only [Pi.sub_apply, exampleLaw, ga, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma twoMap {B : Type} [CommRing B] (f : R →+* B) (h : (2:R) = 0) : (2:B) = 0 := by
  rw [← one_add_one_eq_two] at h ⊢
  simpa only [map_add, map_one, map_zero] using congrArg f h

lemma obstruction_formula (h2 : (2:R) = 0) (h3 : t^3 = 0)
    (A : Test R) (x y z : A) :
    defect (exampleLaw t) A x y z = -(A.base t ^ 2 * x^2 * y^2 * z) := by
  have h : (2:A) = 0 := twoMap A.base h2
  have k : A.base t ^ 3 = 0 := by rw [← map_pow, h3, map_zero]
  unfold defect exampleLaw
  linear_combination (A.base t * x * y * z + A.base t ^ 2 * x^2 * y * (x+y) * z) * h +
    x^4 * y^2 * z * k

lemma obstruction (h2 : (2:R) = 0) (h3 : t^3 = 0) (hne : t^2 ≠ 0) :
    Obstructed t := by
  have he := obstruction_formula h2 h3
  have hf := example_close t
  have hc : C3 (t^2) (defect (exampleLaw t)) := by
    constructor
    · intro A B f h x y z
      simp only [he, map_neg, map_mul, map_pow,
        show f (A.base t) = B.base t from DFunLike.congr_fun h t]
    · intro A x y z
      rw [he, map_pow]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have ht : IsNilpotent t := ⟨3,h3⟩
  have hts : t * t^2 = 0 := by rw [← pow_succ']; exact h3
  have cl := classify ht (dvd_pow_self t (by decide : 2 ≠ 0)) hts _ hf hc
  have hn : ¬ ∃ c, C2 (t^2) c ∧ defect (exampleLaw t) = d2 c := by
    rintro ⟨c, _, h⟩
    let A : Test R := ⟨R, RingHom.id R⟩
    have hv (x y z : A) : d2 c A x y z = -(A.base t ^ 2 * x^2 * y^2 * z) := by
      rw [← h, he]
    have h₁ := hv 1 1 1
    have h₀ := hv 1 0 1
    have h11 : (1:A) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    simp only [d2, h11, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0),
      mul_zero, neg_zero, zero_add, add_zero] at h₁ h₀
    apply hne
    change A.base t ^ 2 = 0
    linear_combination h₁ + h₀
  exact ⟨hf, hc, cl.1, hn, fun h => hn (cl.2.2.1.mp h)⟩

lemma witness : ∃ (R : Type) (_ : CommRing R) (t : R),
    (2 : R) = 0 ∧ t^3 = 0 ∧ t^2 ≠ 0 := by
  let I : Ideal (ZMod 2)[X] := Ideal.span {X^3}
  let q := Ideal.Quotient.mk I
  refine ⟨_, inferInstanceAs (CommRing ((ZMod 2)[X] ⧸ I)), q X, ?_, ?_, ?_⟩
  · have h : (2 : (ZMod 2)[X]) = 0 := by
      have hz : (2 : ZMod 2) = 0 := by decide
      exact twoMap C hz
    exact twoMap q h
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  · rw [← map_pow]
    intro h
    have hd : (X : (ZMod 2)[X]) ^ 3 ∣ X ^ 2 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have h0 := X_pow_dvd_iff.mp hd 2 (by decide)
    simp at h0


/- 模 t 的双射提升。由平坦性的关系判据，t 消去的元素可以提升到同样被
   t 消去的多项式，所以坐标映射的核 K 满足 K=tK。 -/
lemma coordinates (R : Type) [CommRing R] : FlatCoordinates R := by
  intro t ht B _ _ _ x hs hi
  let f : R[X] →ₐ[R] B := aeval x
  obtain ⟨n, hn⟩ := ht
  have surj : Function.Surjective f := by
    have approx : ∀ i : ℕ, ∀ b : B, ∃ (p : R[X]) (y : B), b = f p + t^i • y := by
      intro i
      induction i with
      | zero =>
        intro b
        exact ⟨0, b, by simp⟩
      | succ i ih =>
        intro b
        obtain ⟨p,y,hp⟩ := ih b
        obtain ⟨q,z,hq⟩ := hs y
        change y = f q + t • z at hq
        refine ⟨p + t^i • q, z, ?_⟩
        rw [hp, hq, smul_add, map_add, map_smul, pow_succ, mul_smul, add_assoc]
    intro b
    obtain ⟨p,y,hp⟩ := approx n b
    exact ⟨p, by simpa only [hn, zero_smul, add_zero] using hp.symm⟩
  have divKer : ∀ p, f p = 0 → ∃ q, f q = 0 ∧ p = t • q := by
    intro p hp
    obtain ⟨q,hq⟩ := hi p ⟨0, hp.trans (smul_zero _).symm⟩
    rw [hq, map_smul] at hp
    obtain ⟨k,a,y,ha,hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (f := fun _ : Unit => t) (x := fun _ => f q) (by simpa using hp)
    choose r hr using fun j => surj (y j)
    let w : R[X] := ∑ j, a () j • r j
    have hw : f w = f q := by
      simpa only [w, map_sum, map_smul, hr] using (ha ()).symm
    have ht : t • w = 0 := by
      unfold w
      rw [Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hj : t * a () j = 0 := by simpa using hy j
      rw [← mul_smul, hj, zero_smul]
    exact ⟨q-w, by rw [map_sub, hw, sub_self], by rw [smul_sub, ht, sub_zero, hq]⟩
  have zero : ∀ p, f p = 0 → p = 0 := by
    intro p hp
    have aux : ∀ i : ℕ, ∃ q, f q = 0 ∧ p = t^i • q := by
      intro i
      induction i with
      | zero => exact ⟨p, hp, by simp⟩
      | succ i ih =>
        obtain ⟨q,hq,he⟩ := ih
        obtain ⟨r,hr,eq⟩ := divKer q hq
        exact ⟨r, hr, by rw [he, eq, pow_succ, mul_smul]⟩
    obtain ⟨q,_,he⟩ := aux n
    simpa only [hn, zero_smul] using he
  refine ⟨?_, surj⟩
  intro p q hp
  apply sub_eq_zero.mp
  apply zero
  rw [map_sub, hp, sub_self]


lemma dual_iff {n : ℕ} (c : Family R n) (s : R) : Regular s c ↔ DualSections s c := by
  constructor
  · rintro ⟨hn, hd⟩
    have existsL := fun (A : Test R) (x : Fin n → A) =>
      (coLie_calc s A (c A x)).mp (hd A x)
    choose l h using fun A x => (existsL A x).exists
    refine ⟨l, ⟨fun A x => (h A x).1, fun A x => (h A x).2.1, ?_,
      fun A x => (h A x).2.2⟩, ?_⟩
    · intro A B f hf x w
      obtain ⟨p,rfl⟩ := (KaehlerDifferential.polynomialEquiv R).symm.surjective w
      rw [KaehlerDifferential.polynomialEquiv_symm, (h A x).1, (h B _).1,
        (h A x).2.2, (h B _).2.2, map_mul, hn A B f hf]
      exact congrArg (fun a => a * c B (f ∘ x)) (DFunLike.congr_fun hf (p.eval 0))
    · rintro m ⟨hm,hs,_,hx⟩
      funext A x
      exact (existsL A x).unique ⟨hm A x,hs A x,hx A x⟩ (h A x)
  · rintro ⟨l, ⟨_,hd,hn,hx⟩, _⟩
    constructor
    · intro A B f hf x
      rw [← hx, ← hx, hn A B f hf]
    · intro A x
      rw [← hx]
      exact hd _ _ _

lemma bar_regular {n : ℕ} {c : Family R n} (hc : Regular s c) : Regular s (bar c) := by
  constructor
  · intro A B f hf x
    unfold bar
    rw [map_add, map_sum, hc.1 A B f hf]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul, hc.1 A B f hf, Fin.comp_contractNth (· + ·) (· + ·) (map_add f)]
  · intro A x
    apply dvd_add (hc.2 A _)
    apply Finset.dvd_sum
    intro j _
    rw [zsmul_eq_mul]
    exact dvd_mul_of_dvd_right (hc.2 A _) _

lemma bar_squared {n : ℕ} (c : Family R n) : bar (bar c) = 0 := by
  funext A x
  let V := Rep.trivial ℤ (Multiplicative A) A
  let u : (Fin n → Multiplicative A) → V := c A
  have h := groupCohomology.inhomogeneousCochains.d_comp_d (n := n) (A := V)
  have he := congrArg (fun f => (f.hom u) x) h
  exact he

lemma model (s : R) : CotangentModel s := by
  refine ⟨fun n c => ⟨dual_iff c s, bar_regular, bar_squared c⟩, ?_, ?_, ?_⟩
  · intro u A x y
    simp only [bar, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change u A y + ((-1:ℤ)^1 • u A (x+y) + (-1:ℤ)^2 • u A x) = _
    norm_num [d1]
    abel
  · intro c A x y z
    simp only [bar, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change c A y z + ((-1:ℤ)^1 • c A (x+y) z + ((-1:ℤ)^2 • c A x (y+z) +
      (-1:ℤ)^3 • c A x y)) = _
    norm_num [d2]
    abel
  · intro b A x y z w
    simp only [bar, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change b A y z w + ((-1:ℤ)^1 • b A (x+y) z w + ((-1:ℤ)^2 • b A x (y+z) w +
      ((-1:ℤ)^3 • b A x y (z+w) + (-1:ℤ)^4 • b A x y z))) = _
    norm_num [d3]
    abel


/- 即使基域只有两个元素，在多项式测试代数上仍能检测到不交换性。 -/
lemma first_order (h2 : (2 : R) = 0) (ht : t^2 = 0) (hne : t ≠ 0) :
    Lifts t (ga R) (exampleLaw t) ∧
      ¬ ∃ u, C1 t u ∧ Intertwines (ga R) (exampleLaw t) u := by
  have hf := example_close t
  have h3 : t^3 = 0 := by rw [pow_succ, ht, zero_mul]
  constructor
  · refine ⟨hf, (law_iff hf ⟨2,ht⟩).mpr ?_⟩
    funext A x y z
    rw [obstruction_formula h2 h3, ← map_pow, ht, map_zero]
    simp
  · rintro ⟨u,hu,hi⟩
    let A : Test R := ⟨R[X], C⟩
    have hg : C2 t (ga R - ga R) := by
      rw [sub_self]
      constructor
      · intro B D f _ x y
        exact map_zero f
      · intro B x y
        exact dvd_zero _
    have he := (gauge hg hf (by rw [← sq, ht]) (dvd_refl _) hu).mp hi
    have hxy (x y : A) : A.base t * x^2 * y = d1 u A x y := by
      have h := congrFun (congrFun (congrFun he A) x) y
      simpa only [Pi.sub_apply, exampleLaw, ga, add_sub_cancel_left] using h
    have h : (C t * X^2 * 1 : R[X]) = C t * 1^2 * X := by
      change A.base t * (X : R[X])^2 * 1 = A.base t * 1^2 * (X : R[X])
      rw [hxy, hxy]
      unfold d1
      rw [add_comm (X : R[X]) 1, sub_right_comm]
    have hh := congrArg (fun p : R[X] => p.coeff 2) h
    apply hne
    simpa [coeff_C_mul, coeff_X_pow, coeff_X] using hh

end OMA.S_mo_450292_c2

open OMA.S_mo_450292_c2

theorem OMA.solution : type_of% @OMA.S_mo_450292_c2.main := by
  refine ⟨?_, ?_, ?_, witness⟩
  · intro R _inst
    exact ⟨coordinates R, forms R, fun s => ⟨coLie_calc s, poly_calc s, model s, complex_calc s,
      fun _ ht hd hts => classify ht hd hts⟩⟩
  · intro R _inst t h2 ht hne
    exact first_order h2 ht hne
  · intro R _inst t h2 h3 hne
    exact obstruction h2 h3 hne
