import OMAStatements.S_mo_371607_c2

-- Problem: Amitsur cohomology and limits
-- Upstream: open-math-agents statements/mo-371607-c2.lean (declaration OMA.S_mo_371607_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory OMA.S_mo_371607_c2
open scoped Polynomial
namespace AmLim

variable {R : Type} [CommRing R]

/-- A set of equations whose zero locus is an additive subgroup in every algebra. -/
def IsAdd (P : Set R[X]) : Prop := ∀ (A : Type) [CommRing A] [Algebra R A],
  (∀ p ∈ P, Polynomial.aeval (0 : A) p = 0) ∧
  (∀ a b : A, (∀ p ∈ P, Polynomial.aeval a p = 0) → (∀ p ∈ P, Polynomial.aeval b p = 0) →
    ∀ p ∈ P, Polynomial.aeval (a + b) p = 0) ∧
  (∀ a : A, (∀ p ∈ P, Polynomial.aeval a p = 0) → ∀ p ∈ P, Polynomial.aeval (-a) p = 0)

/-- The zero locus. -/
def V (P : Set R[X]) (hP : IsAdd P) (A : Type) [CommRing A] [Algebra R A] : AddSubgroup A where
  carrier := {a | ∀ p ∈ P, Polynomial.aeval a p = 0}
  zero_mem' := (hP A).1
  add_mem' := fun {a b} ha hb => (hP A).2.1 a b ha hb
  neg_mem' := fun {a} ha => (hP A).2.2 a ha

/-- Maps out of the coordinate ring are points of the zero locus. -/
noncomputable def repV (P : Set R[X]) (hP : IsAdd P) (A : Type) [CommRing A] [Algebra R A] :
    ((R[X] ⧸ Ideal.span P) →ₐ[R] A) ≃ Multiplicative (V P hP A) where
  toFun φ := Multiplicative.ofAdd ⟨φ (Ideal.Quotient.mk _ Polynomial.X), fun p hp => by
    have h1 : Polynomial.aeval (φ (Ideal.Quotient.mk _ Polynomial.X)) p
        = (φ.comp (Ideal.Quotient.mkₐ R (Ideal.span P))) p := by
      have : Polynomial.aeval (φ (Ideal.Quotient.mk _ Polynomial.X))
        = (φ.comp (Ideal.Quotient.mkₐ R (Ideal.span P))) := by
        ext; simp
      rw [this]
    rw [h1]
    have h2 : Ideal.Quotient.mk (Ideal.span P) p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
    simp [h2]⟩
  invFun a := Ideal.Quotient.liftₐ (Ideal.span P) (Polynomial.aeval (a.toAdd : A)) (by
    intro p hp
    have : Ideal.span P ≤ RingHom.ker (Polynomial.aeval (R := R) (a.toAdd : A)) :=
      Ideal.span_le.mpr fun p hp => a.toAdd.2 p hp
    exact this hp)
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change Polynomial.aeval (φ (Ideal.Quotient.mk _ Polynomial.X)) Polynomial.X = _
    rw [Polynomial.aeval_X]
    rfl
  right_inv a := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change Polynomial.aeval (a.toAdd : A) Polynomial.X = _
    rw [Polynomial.aeval_X]

/-- Pushforward of points. -/
def pushV (P : Set R[X]) (hP : IsAdd P) {A B : Type} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) :
    Multiplicative (V P hP A) →* Multiplicative (V P hP B) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun a => ⟨f a.1, fun p hp => by
        rw [Polynomial.aeval_algHom_apply, a.2 p hp, map_zero]⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1) }

/-- The affine group of a zero locus. -/
noncomputable def grp (P : Set R[X]) (hP : IsAdd P) : AffineGroup R where
  coord := CommAlgCat.of R (R[X] ⧸ Ideal.span P)
  pt A := GrpCat.of (Multiplicative (V P hP A))
  push f := pushV P hP f
  rep A := repV P hP A
  natural f x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rfl

theorem ftgrp (P : Set R[X]) (hP : IsAdd P) : Algebra.FiniteType R (grp P hP).coord :=
  (inferInstance : Algebra.FiniteType R (R[X] ⧸ Ideal.span P))

/-- The quadratic algebra `w^2 + w + r = 0`. -/
abbrev Q (r : R) : Type := AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C r : R[X])

theorem monicQ (r : R) :
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C r : R[X]).Monic := by
  nontriviality R
  monicity!

theorem degQ [Nontrivial R] (r : R) :
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C r : R[X]).natDegree = 2 := by
  compute_degree!

theorem freeQ (r : R) : Module.Free R (Q r) := (monicQ r).free_adjoinRoot

theorem nontrivialQ [Nontrivial R] (r : R) : Nontrivial (Q r) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  have := (monicQ r).eq_one_of_isUnit h
  have h2 := degQ r
  rw [this] at h2
  simp at h2

theorem ffQ [Nontrivial R] (r : R) : Module.FaithfullyFlat R (Q r) := by
  have := freeQ r
  have := nontrivialQ r
  infer_instance

theorem injQ [Nontrivial R] (r : R) : Function.Injective (algebraMap R (Q r)) := by
  have := ffQ r
  exact FaithfulSMul.algebraMap_injective R (Q r)

/-- The root. -/
noncomputable def w (r : R) : Q r := AdjoinRoot.root _

theorem w_eq (r : R) : w r ^ 2 + w r + algebraMap R (Q r) r = 0 := by
  have := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C r : R[X])
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at this
  exact this

theorem repQ [Nontrivial R] (r : R) (b : Q r) :
    ∃ b0 b1 : R, b = algebraMap R (Q r) b0 + algebraMap R (Q r) b1 * w r := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  set g := (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C r : R[X]) with hg
  have h1 : AdjoinRoot.mk g p = AdjoinRoot.mk g (p %ₘ g) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ g, by rw [Polynomial.modByMonic_eq_sub_mul_div p g]; ring⟩
  have h2 : (p %ₘ g).natDegree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt p (monicQ r) (by
      intro h; have := degQ r; rw [h] at this; simp at this)
    rw [degQ r, ← hg] at this
    omega
  rw [h1, Polynomial.eq_X_add_C_of_natDegree_le_one h2]
  refine ⟨(p %ₘ g).coeff 0, (p %ₘ g).coeff 1, ?_⟩
  rw [map_add, map_mul, add_comm]
  rfl

/-- The conjugation `w ↦ w + 1` in characteristic two. -/
theorem exists_sigma (r : R) (h2 : (2 : R) = 0) :
    ∃ σ : Q r →ₐ[R] Q r, σ (w r) = w r + 1 := by
  have h2' : (2 : Q r) = 0 := by
    have := congrArg (algebraMap R (Q r)) h2
    rwa [map_ofNat, map_zero] at this
  refine ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId R (Q r)) (w r + 1) ?_, ?_⟩
  · have := w_eq r
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change (w r + 1) ^ 2 + (w r + 1) + algebraMap R (Q r) r = 0
    linear_combination this + (w r + 1) * h2'
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _


theorem alg_two {A : Type} [CommRing A] [Algebra R A] (h2 : (2 : R) = 0) : (2 : A) = 0 := by
  have := congrArg (algebraMap R A) h2
  rwa [map_ofNat, map_zero] at this

theorem root_map (r : R) {A : Type} [CommRing A] [Algebra R A] (f : Q r →ₐ[R] A) :
    f (w r) ^ 2 + f (w r) + algebraMap R A r = 0 := by
  have := congrArg f (w_eq r)
  simpa only [map_add, map_pow, map_zero, AlgHom.commutes] using this

theorem ptext {P : Set R[X]} {hP : IsAdd P} {A : Type} [CommRing A] [Algebra R A]
    {a b : Multiplicative (V P hP A)} (h : (a.toAdd : A) = (b.toAdd : A)) : a = b :=
  Multiplicative.toAdd.injective (Subtype.ext h)

/-- The cocycle `g s - f s`. -/
noncomputable def cob (P : Set R[X]) (hP : IsAdd P) (S : CommAlgCat.{0} R) (s : S)
    (h : ∀ (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A), ∀ p ∈ P, Polynomial.aeval (g s - f s) p = 0) :
    Z S (grp P hP) :=
  ⟨fun A f g => Multiplicative.ofAdd (⟨g s - f s, h A f g⟩ : V P hP A), by
    constructor
    · intro A B k f g
      apply ptext
      exact map_sub k (g s) (f s)
    · intro A f g k
      apply ptext
      change (g s - f s) + (k s - g s) = k s - f s
      ring⟩

/-- The element underlying a point. -/
def ptv (P : Set R[X]) (hP : IsAdd P) (A : CommAlgCat.{0} R) (a : (grp P hP).pt A) : A :=
  (Multiplicative.toAdd (show Multiplicative (V P hP A) from a)).1

theorem gauge_cob (P : Set R[X]) (hP : IsAdd P) (S : CommAlgCat.{0} R) (x y : Z S (grp P hP))
    (b : (grp P hP).pt S)
    (h : ∀ (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A),
      ptv P hP A (y.val A f g) =
        -(f (ptv P hP S b)) + ptv P hP A (x.val A f g) + g (ptv P hP S b)) :
    Gauge x y b := by
  intro A f g
  exact ptext (h A f g)

theorem of_gauge (P : Set R[X]) (hP : IsAdd P) (S : CommAlgCat.{0} R) (x y : Z S (grp P hP))
    (b : (grp P hP).pt S) (h : Gauge x y b)
    (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A) :
      ptv P hP A (y.val A f g) =
        -(f (ptv P hP S b)) + ptv P hP A (x.val A f g) + g (ptv P hP S b) :=
  congrArg (ptv P hP A) (h A f g)

/-! ### First part -/

theorem add_pow_two_pow {A : Type} [CommRing A] (h2 : (2 : A) = 0) (a b : A) (n : ℕ) :
    (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    linear_combination (a ^ 2 ^ n * b ^ 2 ^ n) * h2

theorem isAdd_empty : IsAdd (∅ : Set R[X]) := by
  intro A _ _
  simp

/-- Iterated Frobenius on the additive group. -/
def frob (h2 : (2 : R) = 0) (n : ℕ) (A : Type) [CommRing A] [Algebra R A] :
    Multiplicative (V (∅ : Set R[X]) isAdd_empty A) →*
      Multiplicative (V (∅ : Set R[X]) isAdd_empty A) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun a => ⟨a.1 ^ (2 ^ n), fun p hp => absurd hp (Set.notMem_empty p)⟩
      map_zero' := Subtype.ext (zero_pow (by positivity))
      map_add' := fun a b => Subtype.ext (add_pow_two_pow (alg_two h2) a.1 b.1 n) }

/-- The tower of additive groups with Frobenius transition maps. -/
noncomputable def D1 (h2 : (2 : R) = 0) : Diagram R ℕᵒᵈ where
  G _ := grp ∅ isAdd_empty
  res {i j} _ A := frob h2 (OrderDual.ofDual i - OrderDual.ofDual j) A
  ident i A x := by
    apply ptext
    change (x.toAdd.1) ^ (2 ^ (OrderDual.ofDual i - OrderDual.ofDual i)) = x.toAdd.1
    rw [Nat.sub_self, pow_zero, pow_one]
  comp {i j k} u v A x := by
    apply ptext
    change (x.toAdd.1) ^ (2 ^ (OrderDual.ofDual i - OrderDual.ofDual k)) =
      ((x.toAdd.1) ^ (2 ^ (OrderDual.ofDual i - OrderDual.ofDual j))) ^
        (2 ^ (OrderDual.ofDual j - OrderDual.ofDual k))
    have h1 : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom u
    have h3 : OrderDual.ofDual k ≤ OrderDual.ofDual j := leOfHom v
    rw [← pow_mul, ← pow_add]
    congr 2
    omega
  natural {i j} u A B f x := by
    apply ptext
    exact (map_pow f _ _).symm

theorem idem_pow {A : Type} [CommRing A] (a : A) (h : a ^ 2 = a) (n : ℕ) : a ^ (2 ^ n) = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, h]

theorem no_poly (r : ℕ → (ZMod 2)[X]) (h : ∀ n, r (n + 1) ^ 2 + Polynomial.X = r n) : False := by
  have hpos : ∀ n, 1 ≤ (r n).natDegree := by
    intro n
    by_contra hn
    have h0 : (r n).natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    have h1 : r (n + 1) ^ 2 = -Polynomial.X + Polynomial.C c := by
      rw [hc, ← h n]; ring
    have h2 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_add_C, Polynomial.natDegree_neg,
      Polynomial.natDegree_X] at h2
    omega
  have hdeg : ∀ n, (r n).natDegree = 2 * (r (n + 1)).natDegree := by
    intro n
    rw [← h n, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_pow]
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X]
    have := hpos (n + 1)
    omega
  have hall : ∀ n, (r 0).natDegree = 2 ^ n * (r n).natDegree := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hdeg n]; ring
  have h1 := hall (r 0).natDegree
  have h2 := hpos (r 0).natDegree
  have h3 : (r 0).natDegree < 2 ^ (r 0).natDegree := Nat.lt_two_pow_self
  nlinarith

theorem sigma_rep [Nontrivial R] (r : R) (σ : Q r →ₐ[R] Q r) (hσ : σ (w r) = w r + 1) (b0 b1 : R) :
    σ (algebraMap R (Q r) b0 + algebraMap R (Q r) b1 * w r) -
      (algebraMap R (Q r) b0 + algebraMap R (Q r) b1 * w r) = algebraMap R (Q r) b1 := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hσ]
  ring

theorem part1_alg [Nontrivial R] (h2R : (2 : R) = 0) (r : R) (c : ℕ → Q r)
    (hc : ∀ n, c (n + 1) ^ 2 = c n) (σ : Q r →ₐ[R] Q r)
    (hσ : σ (w r) = w r + 1) (h : ∀ n, σ (c n) - c n = 1) :
    ∃ b : ℕ → R, ∀ n, b (n + 1) ^ 2 + r = b n := by
  have h2 := alg_two (A := Q r) h2R
  choose b0 b1 hb using fun n => repQ _ (c n)
  have h1 : ∀ n, b1 n = 1 := by
    intro n
    apply injQ r
    rw [map_one, ← h n, hb n, sigma_rep _ σ hσ]
  refine ⟨b0, fun n => injQ r ?_⟩
  have e := hc n
  rw [hb n, hb (n + 1), h1, h1, map_one] at e
  have e2 := w_eq r
  rw [map_add, map_pow]
  linear_combination e - e2 - (algebraMap R (Q r) (b0 (n+1)) * w r - w r - algebraMap R (Q r) r) * h2

theorem two_poly : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  have := congrArg (Polynomial.C) this
  rwa [map_ofNat, map_zero] at this

theorem idem_diff (h2R : (2 : R) = 0) (r : R) {A : Type} [CommRing A] [Algebra R A]
    (f g : Q r →ₐ[R] A) : (g (w r) - f (w r)) ^ 2 = g (w r) - f (w r) := by
  have h2A := alg_two (A := A) h2R
  have e1 := root_map r f
  have e2 := root_map r g
  linear_combination e1 + e2 - (g (w r) * f (w r) + algebraMap R A r + g (w r)) * h2A

theorem part1_gen [Nontrivial R] (h2R : (2 : R) = 0) (r : R)
    (hr : ¬ ∃ b : ℕ → R, ∀ n, b (n + 1) ^ 2 + r = b n) :
    ¬ Function.Injective (comparison (CommAlgCat.of R (Q r)) (D1 h2R)) := by
  intro hinj
  set S : CommAlgCat.{0} R := CommAlgCat.of R (Q r) with hS
  have hemp : ∀ (s : S) (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A), ∀ p ∈ (∅ : Set R[X]),
      Polynomial.aeval (g s - f s) p = 0 := fun s A f g p hp => absurd hp (Set.notMem_empty p)
  let x : LimitZ S (D1 h2R) := ⟨fun n => cob ∅ isAdd_empty S 0 (hemp 0), by
    intro i j u
    apply Subtype.ext
    funext A f g
    apply ptext
    change (g 0 - f 0) ^ (2 ^ (OrderDual.ofDual i - OrderDual.ofDual j)) = g 0 - f 0
    apply idem_pow
    rw [map_zero, map_zero]; ring⟩
  let y : LimitZ S (D1 h2R) := ⟨fun n => cob ∅ isAdd_empty S (w r) (hemp (w r)), by
    intro i j u
    apply Subtype.ext
    funext A f g
    apply ptext
    change (g (w r) - f (w r)) ^ (2 ^ (OrderDual.ofDual i - OrderDual.ofDual j)) =
      g (w r) - f (w r)
    exact idem_pow _ (idem_diff h2R r f g) _⟩
  have hxy : comparison S (D1 h2R) (Quotient.mk _ x) = comparison S (D1 h2R) (Quotient.mk _ y) := by
    apply Subtype.ext
    funext i
    apply Quotient.sound
    refine ⟨Multiplicative.ofAdd
      (⟨w r, fun p hp => absurd hp (Set.notMem_empty p)⟩ : V (∅ : Set R[X]) isAdd_empty S), ?_⟩
    apply gauge_cob ∅ isAdd_empty S
    intro A f g
    change g (w r) - f (w r) = - f (w r) + (g 0 - f 0) + g (w r)
    rw [map_zero, map_zero]; ring
  have hex := hinj hxy
  obtain ⟨b, hb, hg⟩ := Quotient.exact hex
  obtain ⟨σ, hσ⟩ := exists_sigma r h2R
  apply hr
  refine part1_alg h2R r (fun n => ptv ∅ isAdd_empty S (b (OrderDual.toDual n))) ?_ σ hσ ?_
  · intro n
    have hu : (OrderDual.toDual (n + 1) : ℕᵒᵈ) ≤ OrderDual.toDual n := Nat.le_succ n
    have := congrArg (ptv ∅ isAdd_empty S) (hb _ _ (homOfLE hu))
    change (ptv ∅ isAdd_empty S (b (OrderDual.toDual (n+1)))) ^ (2 ^ (n + 1 - n)) = _ at this
    rw [Nat.add_sub_cancel_left, pow_one] at this
    exact this
  · intro n
    have := of_gauge ∅ isAdd_empty S _ _ _ (hg (OrderDual.toDual n)) S (AlgHom.id _ _) σ
    change σ (w r) - w r = - _ + (σ 0 - 0) + _ at this
    rw [hσ, map_zero] at this
    change _ = -(ptv ∅ isAdd_empty S (b (OrderDual.toDual n))) + _ + _ at this
    linear_combination -this

theorem part1 : ∃ (R : Type) (_ : CommRing R) (S : CommAlgCat.{0} R),
      Module.FaithfullyFlat R S ∧
      ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (D : Diagram R I),
        (∀ i, Algebra.FiniteType R (D.G i).coord) ∧ ¬ Function.Injective (comparison S D) :=
  ⟨(ZMod 2)[X], inferInstance, CommAlgCat.of _ (Q Polynomial.X), ffQ Polynomial.X,
    ℕᵒᵈ, inferInstance, inferInstance, D1 two_poly, fun _ => ftgrp ∅ isAdd_empty,
    part1_gen two_poly Polynomial.X (fun ⟨b, hb⟩ => no_poly b hb)⟩

/-! ### Second part -/

/-- Idempotents supported on `p`. -/
def Pd (p : R) : Set R[X] :=
  {Polynomial.X ^ 2 - Polynomial.X, Polynomial.C p * Polynomial.X - Polynomial.X}

theorem mem_Pd (p : R) {A : Type} [CommRing A] [Algebra R A] (a : A) :
    (∀ q ∈ Pd p, Polynomial.aeval a q = 0) ↔ a ^ 2 = a ∧ algebraMap R A p * a = a := by
  simp [Pd, sub_eq_zero]

theorem isAdd_Pd (h2 : (2 : R) = 0) (p : R) : IsAdd (Pd p) := by
  intro A _ _
  have h2A := alg_two (A := A) h2
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_Pd]; simp
  · intro a b ha hb
    rw [mem_Pd] at ha hb ⊢
    refine ⟨?_, ?_⟩
    · linear_combination ha.1 + hb.1 + a * b * h2A
    · linear_combination ha.2 + hb.2
  · intro a ha
    rw [mem_Pd] at ha ⊢
    refine ⟨?_, ?_⟩
    · linear_combination ha.1 + a * h2A
    · linear_combination -ha.2

/-- Inclusion of zero loci. -/
def incl (P P' : Set R[X]) (hP : IsAdd P) (hP' : IsAdd P') (A : Type) [CommRing A] [Algebra R A]
    (h : V P hP A ≤ V P' hP' A) :
    Multiplicative (V P hP A) →* Multiplicative (V P' hP' A) :=
  AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h)

/-- The tower of a decreasing sequence of zero loci. -/
noncomputable def Dg (P : ℕ → Set R[X]) (hP : ∀ n, IsAdd (P n))
    (h : ∀ n m, n ≤ m → ∀ (A : Type) [CommRing A] [Algebra R A], V (P m) (hP m) A ≤ V (P n) (hP n) A) :
    Diagram R ℕᵒᵈ where
  G n := grp (P (OrderDual.ofDual n)) (hP _)
  res {_ _} u A := incl _ _ _ _ A (h _ _ (leOfHom u) A)
  ident _ _ _ := rfl
  comp _ _ _ _ := rfl
  natural _ _ _ _ _ := rfl

theorem down_val (P : ℕ → Set R[X]) (hP : ∀ n, IsAdd (P n))
    (h : ∀ n m, n ≤ m → ∀ (A : Type) [CommRing A] [Algebra R A], V (P m) (hP m) A ≤ V (P n) (hP n) A)
    (S : CommAlgCat.{0} R) (i j : ℕᵒᵈ) (u : i ⟶ j) (x : Z S ((Dg P hP h).G i))
    (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A) :
    ptv (P (OrderDual.ofDual j)) (hP _) A ((down (Dg P hP h) u x).val A f g) =
      ptv (P (OrderDual.ofDual i)) (hP _) A (x.val A f g) := rfl

theorem cob_val (P : Set R[X]) (hP : IsAdd P) (S : CommAlgCat.{0} R) (s : S)
    (h : ∀ (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A), ∀ p ∈ P, Polynomial.aeval (g s - f s) p = 0)
    (A : CommAlgCat.{0} R) (f g : S →ₐ[R] A) :
    ptv P hP A ((cob P hP S s h).val A f g) = g s - f s := rfl

theorem ptv_mem (P : Set R[X]) (hP : IsAdd P) (A : CommAlgCat.{0} R) (a : (grp P hP).pt A) :
    ∀ q ∈ P, Polynomial.aeval (ptv P hP A a) q = 0 :=
  (Multiplicative.toAdd (show Multiplicative (V P hP A) from a)).2

/-- The point with a given underlying element. -/
def mkpt (P : Set R[X]) (hP : IsAdd P) (A : CommAlgCat.{0} R) (a : A)
    (h : ∀ q ∈ P, Polynomial.aeval a q = 0) : (grp P hP).pt A :=
  Multiplicative.ofAdd (⟨a, h⟩ : V P hP A)

theorem mkpt_val (P : Set R[X]) (hP : IsAdd P) (A : CommAlgCat.{0} R) (a : A)
    (h : ∀ q ∈ P, Polynomial.aeval a q = 0) : ptv P hP A (mkpt P hP A a h) = a := rfl

theorem le_Pd (h2 : (2 : R) = 0) (p : ℕ → R) (hp : ∀ n m, n ≤ m → p n * p m = p m) :
    ∀ n m, n ≤ m → ∀ (A : Type) [CommRing A] [Algebra R A],
      V (Pd (p m)) (isAdd_Pd h2 (p m)) A ≤ V (Pd (p n)) (isAdd_Pd h2 (p n)) A := by
  intro n m hnm A _ _ a ha
  have h := (mem_Pd (p m) a).mp ha
  refine (mem_Pd (p n) a).mpr ⟨h.1, ?_⟩
  have e := congrArg (algebraMap R A) (hp n m hnm)
  rw [map_mul] at e
  linear_combination (1 - algebraMap R A (p n)) * h.2 + a * e

/-- The decreasing tower of groups of idempotents. -/
noncomputable def D2 (h2 : (2 : R) = 0) (p : ℕ → R) (hp : ∀ n m, n ≤ m → p n * p m = p m) :
    Diagram R ℕᵒᵈ := Dg (fun n => Pd (p n)) (fun n => isAdd_Pd h2 (p n)) (le_Pd h2 p hp)

theorem idem_mem (h2R : (2 : R) = 0) (r p : R) (hp : p * p = p) {A : Type} [CommRing A]
    [Algebra R A] (f g : Q r →ₐ[R] A) : ∀ q ∈ Pd p, Polynomial.aeval
      (g (algebraMap R (Q r) p * w r) - f (algebraMap R (Q r) p * w r)) q = 0 := by
  rw [mem_Pd, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  have e := congrArg (algebraMap R A) hp
  rw [map_mul] at e
  have e2 := idem_diff h2R r f g
  constructor
  · linear_combination (algebraMap R A p) ^ 2 * e2 + (g (w r) - f (w r)) * e
  · linear_combination (g (w r) - f (w r)) * e

theorem part2_gen [Nontrivial R] (h2R : (2 : R) = 0) (p : ℕ → R)
    (hp : ∀ n m, n ≤ m → p n * p m = p m) (hp0 : p 0 = 1)
    (hW : ∀ n m, n ≤ m → ∃ W : R, W ^ 2 = W + (p n - p m) ∧ p n * W = W)
    (hlim : ∀ a : R, (∀ n, p n * a = a) → a = 0)
    (hno : ∀ a : R, a ^ 2 ≠ a + 1) :
    ¬ Function.Surjective (comparison (CommAlgCat.of R (Q (1 : R))) (D2 h2R p hp)) := by
  intro hsurj
  set S : CommAlgCat.{0} R := CommAlgCat.of R (Q (1 : R)) with hS
  let x : ∀ n : ℕᵒᵈ, Z S ((D2 h2R p hp).G n) := fun n =>
    cob (Pd (p (OrderDual.ofDual n))) (isAdd_Pd h2R _) S
      (algebraMap R (Q (1 : R)) (p (OrderDual.ofDual n)) * w 1)
      (fun A f g => idem_mem h2R 1 _ (hp _ _ le_rfl) f g)
  have hx : ∀ i j (u : i ⟶ j), downH (D2 h2R p hp) u (Quotient.mk _ (x i)) =
      (Quotient.mk _ (x j) : H S ((D2 h2R p hp).G j)) := by
    intro i j u
    have hji : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom u
    obtain ⟨W, hW1, hW2⟩ := hW _ _ hji
    have h2S := alg_two (A := Q (1 : R)) h2R
    apply Quotient.sound
    have hb : ∀ q ∈ Pd (p (OrderDual.ofDual j)), Polynomial.aeval
        (algebraMap R (Q (1 : R)) (p (OrderDual.ofDual j) - p (OrderDual.ofDual i)) * w 1
          + algebraMap R (Q (1 : R)) W) q = 0 := by
      rw [mem_Pd]
      have e1 := congrArg (algebraMap R (Q (1 : R))) hW1
      have e2 := congrArg (algebraMap R (Q (1 : R))) hW2
      have e3 := congrArg (algebraMap R (Q (1 : R))) (hp _ _ hji)
      have e4 := congrArg (algebraMap R (Q (1 : R))) (hp _ _ (le_refl (OrderDual.ofDual j)))
      have e5 := congrArg (algebraMap R (Q (1 : R))) (hp _ _ (le_refl (OrderDual.ofDual i)))
      have e6 := w_eq (1 : R)
      simp only [map_mul, map_add, map_sub, map_pow, map_one] at e1 e2 e3 e4 e5 e6 ⊢
      generalize algebraMap R (Q (1 : R)) (p (OrderDual.ofDual j)) = P at *
      generalize algebraMap R (Q (1 : R)) (p (OrderDual.ofDual i)) = T at *
      generalize algebraMap R (Q (1 : R)) W = U at *
      generalize w (1 : R) = v at *
      constructor
      · have hd : (P - T) ^ 2 = P - T := by linear_combination e4 + e5 - 2 * e3 + (T - T) * h2S
        linear_combination v ^ 2 * hd + (P - T) * e6 + e1 + ((P - T) * v * U - (P - T) * v) * h2S
      · linear_combination v * e4 - v * e3 + e2
    refine ⟨mkpt (Pd (p (OrderDual.ofDual j))) (isAdd_Pd h2R _) S _ hb, ?_⟩
    apply gauge_cob (Pd (p (OrderDual.ofDual j))) (isAdd_Pd h2R _) S
    intro A f g
    rw [mkpt_val]
    refine (cob_val _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => - f _ + t + g _)
      ((down_val (fun n => Pd (p n)) (fun n => isAdd_Pd h2R (p n)) (le_Pd h2R p hp) S i j u (x i)
        A f g).trans (cob_val _ _ _ _ _ _ _ _)).symm)
    have cf : ∀ a, f (algebraMap R (Q (1 : R)) a) = algebraMap R A a := fun a => AlgHom.commutes f a
    have cg : ∀ a, g (algebraMap R (Q (1 : R)) a) = algebraMap R A a := fun a => AlgHom.commutes g a
    simp only [map_add, map_mul, cf, cg, map_sub]
    ring
  obtain ⟨z, hz⟩ := hsurj ⟨fun i => Quotient.mk _ (x i), hx⟩
  induction z using Quotient.inductionOn with | _ z => ?_
  have hz0 : (Quotient.mk _ (z.val (OrderDual.toDual 0)) : H S _) =
      Quotient.mk _ (x (OrderDual.toDual 0)) := congrFun (congrArg Subtype.val hz) _
  obtain ⟨b, hb⟩ := Quotient.exact hz0.symm
  obtain ⟨σ, hσ⟩ := exists_sigma (1 : R) h2R
  have hbv := (mem_Pd _ _).mp (ptv_mem (Pd (p 0)) (isAdd_Pd h2R _) S b)
  have hg := of_gauge (Pd (p 0)) (isAdd_Pd h2R _) S _ _ b hb S (AlgHom.id _ _) σ
  set β : Q (1 : R) := ptv (Pd (p 0)) (isAdd_Pd h2R _) S b with hβ
  have hb2 : β ^ 2 = β := hbv.1
  set ζ : Q (1 : R) := ptv (Pd (p 0)) (isAdd_Pd h2R _) S
    ((z.val (OrderDual.toDual 0)).val S (AlgHom.id _ _) σ) with hζ
  have hζn : ∀ n, algebraMap R (Q (1 : R)) (p n) * ζ = ζ := by
    intro n
    have hu : (OrderDual.toDual n : ℕᵒᵈ) ≤ OrderDual.toDual 0 := Nat.zero_le n
    have h1 := z.2 _ _ (homOfLE hu)
    have h3 : ζ = ptv (Pd (p n)) (isAdd_Pd h2R _) S
        ((z.val (OrderDual.toDual n)).val S (AlgHom.id _ _) σ) := by
      rw [hζ, ← h1]
      exact down_val (fun n => Pd (p n)) (fun n => isAdd_Pd h2R (p n)) (le_Pd h2R p hp) S
        (OrderDual.toDual n) (OrderDual.toDual 0) (homOfLE hu) _ S _ _
    rw [h3]
    exact ((mem_Pd _ _).mp (ptv_mem (Pd (p n)) (isAdd_Pd h2R _) S _)).2
  obtain ⟨b0, b1, hb01⟩ := repQ (1 : R) β
  have hσβ : σ β - β = algebraMap R (Q (1 : R)) b1 := by
    rw [hb01]; exact sigma_rep _ σ hσ b0 b1
  have hζ1 : ζ = algebraMap R (Q (1 : R)) (b1 + 1) := by
    replace hg := hg.trans (congrArg (fun t => -β + t + σ β) (cob_val _ _ _ _ _ _ _ _))
    change ζ = -β + (σ (algebraMap R (Q (1 : R)) (p 0) * w 1) -
      algebraMap R (Q (1 : R)) (p 0) * w 1) + σ β at hg
    rw [hp0, map_mul, AlgHom.commutes, hσ] at hg
    rw [map_add, ← hσβ, hg]
    ring
  have hb1 : b1 + 1 = 0 := by
    apply hlim
    intro n
    apply injQ (1 : R)
    rw [map_mul, ← hζ1, hζn n]
  have hb1' : b1 = 1 := by linear_combination hb1 - h2R
  apply hno b0
  apply injQ (1 : R)
  have h2S := alg_two (A := Q (1 : R)) h2R
  have m1 : algebraMap R (Q (1 : R)) 1 = 1 := map_one _
  rw [hb01, hb1'] at hb2
  have e6 := w_eq (1 : R)
  rw [map_add, map_pow]
  generalize algebraMap R (Q (1 : R)) 1 = o at *
  subst m1
  linear_combination hb2 - e6 + (w 1 - algebraMap R (Q (1 : R)) b0 * w 1) * h2S

/-! ### The base ring for the second part -/

/-- Sequences in `K` whose entries are eventually idempotent. -/
def evIdem (K : Type) [CommRing K] (h2 : (2 : K) = 0) : Subring (ℕ → K) where
  carrier := {a | ∃ N, ∀ i, N ≤ i → a i ^ 2 = a i}
  zero_mem' := ⟨0, fun i _ => by simp⟩
  one_mem' := ⟨0, fun i _ => by simp⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun i hi => ?_⟩
    have h1 := hN i (le_trans (le_max_left _ _) hi)
    have h3 := hM i (le_trans (le_max_right _ _) hi)
    rw [Pi.add_apply]
    linear_combination h1 + h3 + a i * b i * h2
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun i hi => ?_⟩
    have h1 := hN i (le_trans (le_max_left _ _) hi)
    have h3 := hM i (le_trans (le_max_right _ _) hi)
    rw [Pi.mul_apply, mul_pow, h1, h3]
  neg_mem' := by
    rintro a ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    have h1 := hN i hi
    rw [Pi.neg_apply]
    linear_combination h1 + a i * h2

theorem part2_ring (K : Type) [CommRing K] [Nontrivial K] (h2 : (2 : K) = 0) (v : K)
    (hv : v ^ 2 = v + 1) : ∃ (R : Type) (_ : CommRing R) (S : CommAlgCat.{0} R),
      Module.FaithfullyFlat R S ∧
      ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (D : Diagram R I),
        (∀ i, Algebra.FiniteType R (D.G i).coord) ∧ ¬ Function.Surjective (comparison S D) := by
  let p : ℕ → evIdem K h2 := fun n => ⟨fun i => if n ≤ i then 1 else 0, 0, fun i _ => by
    dsimp only; split_ifs <;> simp⟩
  have h2R : (2 : evIdem K h2) = 0 := by
    apply Subtype.ext
    funext i
    exact h2
  have hp : ∀ n m, n ≤ m → p n * p m = p m := by
    intro n m hnm
    apply Subtype.ext
    funext i
    change (if n ≤ i then (1 : K) else 0) * (if m ≤ i then 1 else 0) = if m ≤ i then 1 else 0
    split_ifs <;> first | (exfalso; omega) | simp
  refine ⟨evIdem K h2, inferInstance, CommAlgCat.of _ (Q 1), ffQ 1,
    ℕᵒᵈ, inferInstance, inferInstance, D2 h2R p hp, fun _ => ftgrp _ _,
    part2_gen h2R p hp ?_ ?_ ?_ ?_⟩
  · apply Subtype.ext
    funext i
    change (if 0 ≤ i then (1 : K) else 0) = 1
    simp
  · intro n m hnm
    refine ⟨⟨fun i => if n ≤ i ∧ i < m then v else 0, m, fun i hi => ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega)]; simp
    · apply Subtype.ext
      funext i
      change (if n ≤ i ∧ i < m then v else 0) ^ 2 = (if n ≤ i ∧ i < m then v else 0) +
        ((if n ≤ i then (1 : K) else 0) - (if m ≤ i then 1 else 0))
      split_ifs <;> first | (exfalso; omega) | simp [hv]
    · apply Subtype.ext
      funext i
      change (if n ≤ i then (1 : K) else 0) * (if n ≤ i ∧ i < m then v else 0) =
        (if n ≤ i ∧ i < m then v else 0)
      split_ifs <;> first | (exfalso; omega) | simp
  · intro a ha
    apply Subtype.ext
    funext i
    have := congrFun (congrArg Subtype.val (ha (i + 1))) i
    change (if i + 1 ≤ i then (1 : K) else 0) * a.1 i = a.1 i at this
    rw [if_neg (by omega), zero_mul] at this
    exact this.symm
  · intro a ha
    obtain ⟨N, hN⟩ := a.2
    have h1 := hN N le_rfl
    have h3 : a.1 N ^ 2 = a.1 N + 1 := congrFun (congrArg Subtype.val ha) N
    apply one_ne_zero (α := K)
    linear_combination h1 - h3

theorem part2 : ∃ (R : Type) (_ : CommRing R) (S : CommAlgCat.{0} R),
      Module.FaithfullyFlat R S ∧
      ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (D : Diagram R I),
        (∀ i, Algebra.FiniteType R (D.G i).coord) ∧ ¬ Function.Surjective (comparison S D) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h2K := alg_two (A := Q (1 : ZMod 2)) h2
  have := nontrivialQ (1 : ZMod 2)
  refine part2_ring (Q (1 : ZMod 2)) h2K (w 1) ?_
  have e := w_eq (1 : ZMod 2)
  have m1 : algebraMap (ZMod 2) (Q (1 : ZMod 2)) 1 = 1 := map_one _
  linear_combination e - m1 - (w 1 + 1) * h2K

/-! ### Third part -/

theorem down_id (S : CommAlgCat.{0} R) {I : Type} [SmallCategory I] (D : Diagram R I) (i : I)
    (x : Z S (D.G i)) : down D (𝟙 i) x = x := by
  apply Subtype.ext
  funext A f g
  exact D.ident i A _

theorem down_comp (S : CommAlgCat.{0} R) {I : Type} [SmallCategory I] (D : Diagram R I)
    {i j k : I} (u : i ⟶ j) (v : j ⟶ k)
    (x : Z S (D.G i)) : down D (u ≫ v) x = down D v (down D u x) := by
  apply Subtype.ext
  funext A f g
  exact D.comp u v A _

theorem gauge_res (S : CommAlgCat.{0} R) {I : Type} [SmallCategory I] (D : Diagram R I)
    {i j : I} (u : i ⟶ j) (x y : Z S (D.G i)) (b : (D.G i).pt S) (h : Gauge x y b) :
    Gauge (down D u x) (down D u y) (D.res u S b) := by
  intro A f g
  simp only [down, h A f g, map_mul, map_inv, D.natural]

/-- The gauges between two compatible cocycles. -/
def gaugeF (S : CommAlgCat.{0} R) {I : Type} [SmallCategory I] (D : Diagram R I)
    (x y : LimitZ S D) : I ⥤ Type where
  obj i := {b : (D.G i).pt S // Gauge (x.val i) (y.val i) b}
  map {i j} u := ↾fun b => ⟨D.res u S b.1, by
    have := gauge_res S D u _ _ b.1 b.2
    rwa [x.2 i j u, y.2 i j u] at this⟩
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro b
    apply Subtype.ext
    exact D.ident i S b.1
  map_comp u v := by
    apply ConcreteCategory.hom_ext
    intro b
    apply Subtype.ext
    exact D.comp u v S b.1

/-- The cocycles in a given compatible family of classes. -/
def classF (S : CommAlgCat.{0} R) {I : Type} [SmallCategory I] (D : Diagram R I)
    (q : LimitH S D) : I ⥤ Type 1 where
  obj i := {z : Z S (D.G i) // (Quotient.mk _ z : H S (D.G i)) = q.1 i}
  map {i j} u := ↾fun z => ⟨down D u z.1, 
    (congrArg (downH D u) z.2).trans (q.2 i j u)⟩
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro b
    apply Subtype.ext
    exact down_id S D i b.1
  map_comp u v := by
    apply ConcreteCategory.hom_ext
    intro b
    apply Subtype.ext
    exact down_comp S D u v b.1

theorem part3 (S : CommAlgCat.{0} R)
      {I : Type} [SmallCategory I] [IsCofiltered I] (D : Diagram R I)
      (hfin : ∀ i, Finite ((D.G i).pt S)) : Function.Bijective (comparison S D) := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | _ x => ?_
    induction b using Quotient.inductionOn with | _ y => ?_
    have h : ∀ i, ∃ b, Gauge (x.val i) (y.val i) b := by
      intro i
      exact Quotient.exact (congrFun (congrArg Subtype.val hab) i)
    have : ∀ i, Finite ((gaugeF S D x y).obj i) := fun i => by
      have := hfin i
      exact (inferInstance : Finite {b : (D.G i).pt S // Gauge (x.val i) (y.val i) b})
    have : ∀ i, Nonempty ((gaugeF S D x y).obj i) := fun i =>
      let ⟨b, hb⟩ := h i; ⟨⟨b, hb⟩⟩
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (gaugeF S D x y)
    apply Quotient.sound
    exact ⟨fun i => (s i).1, fun i j u => congrArg Subtype.val (hs u), fun i => (s i).2⟩
  · intro q
    have : ∀ i, Nonempty ((classF S D q).obj i) := fun i =>
      let ⟨z, hz⟩ := Quotient.exists_rep (q.1 i); ⟨⟨z, hz⟩⟩
    have : ∀ i, Finite ((classF S D q).obj i) := fun i => by
      have := hfin i
      obtain ⟨z, hz⟩ := Quotient.exists_rep (q.1 i)
      have key : ∀ w : {z : Z S (D.G i) // (Quotient.mk _ z : H S (D.G i)) = q.1 i},
          ∃ b, Gauge z w.1 b := fun w => Quotient.exact (hz.trans w.2.symm)
      choose b hb using key
      refine Finite.of_injective b ?_
      intro w w' hw
      apply Subtype.ext
      apply Subtype.ext
      funext A f g
      rw [hb w A f g, hb w' A f g, hw]
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (classF S D q)
    refine ⟨Quotient.mk _ ⟨fun i => (s i).1, fun i j u => congrArg Subtype.val (hs u)⟩, ?_⟩
    exact Subtype.ext (funext fun i => (s i).2)

end AmLim

theorem OMA.solution : type_of% @OMA.S_mo_371607_c2.main := by
  refine ⟨AmLim.part1, AmLim.part2, ?_⟩
  intro R _ S _ I _ _ D h
  exact AmLim.part3 S D h
