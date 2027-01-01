import OMAStatements.S_mo_333346_c2

open CategoryTheory
namespace OMA.S_mo_333346_c2

noncomputable section
variable {X Y Z : Site}

def arrow (φ : Coord X →ₐ[ℂ] Coord Y) : Y ⟶ X :=
  (ObjectProperty.homMk (P := fp) (X := X.unop) (Y := Y.unop) (CommAlgCat.ofHom φ)).op

lemma arrow_ext {f g : Y ⟶ X} (h : res f = res g) : f = g :=
  Quiver.Hom.unop_inj (ObjectProperty.hom_ext fp (CommAlgCat.hom_ext h))

lemma comp_res (g : Z ⟶ Y) (f : Y ⟶ X) (a : Coord X) :
    res (g ≫ f) a = res g (res f a) := rfl

def point (a : Coord X) : X ⟶ line :=
  arrow (X := line) (Y := X) (Polynomial.aeval a)

lemma point_X (a : Coord X) : res (point a) Polynomial.X = a :=
  Polynomial.aeval_X a

lemma line_ext {f g : Y ⟶ line} (h : res f Polynomial.X = res g Polynomial.X) :
    f = g := arrow_ext (Polynomial.algHom_ext h)

lemma element_gluing {S : Sieve X} (hs : Presieve.IsSheafFor (yoneda.obj line) S.arrows) :
    Glues S := by
  intro x hx
  let t : Presieve.FamilyOfElements (yoneda.obj line) S.arrows :=
    fun _ f hf => point (x f hf)
  have ht : t.Compatible := by
    intro Y Z W g h u v hu hv e
    change g ≫ point (x u hu) = h ≫ point (x v hv)
    apply line_ext
    rw [comp_res, comp_res, point_X, point_X]
    exact hx g h hu hv e
  obtain ⟨p, hp, hu⟩ := hs t ht
  change X ⟶ line at p
  refine ⟨res p Polynomial.X, ?_, ?_⟩
  · intro Y f hf
    have e : f ≫ p = point (x f hf) := hp f hf
    rw [← comp_res, e, point_X]
  · intro a ha
    have e : point a = p := by
      apply hu
      intro Y f hf
      change f ≫ point a = point (x f hf)
      apply line_ext
      rw [comp_res, point_X, point_X, ha f hf]
    rw [← e, point_X]

lemma separated {S : Sieve X} (hs : Glues S) {a b : Coord X}
    (h : ∀ ⦃Y : Site⦄ (f : Y ⟶ X), S f → res f a = res f b) : a = b := by
  have hc : ∀ ⦃Y Z W : Site⦄ (g : W ⟶ Y) (k : W ⟶ Z) ⦃u : Y ⟶ X⦄ ⦃v : Z ⟶ X⦄
      (_ : S u) (_ : S v), g ≫ u = k ≫ v → res g (res u b) = res k (res v b) := by
    intro Y Z W g k u v _ _ e
    rw [← comp_res, ← comp_res, e]
  exact (hs (fun _ f _ => res f b) hc).unique h (fun _ _ _ => rfl)

lemma representable_gluing {S : Sieve X} (hs : Glues S) (T : Site) :
    Presieve.IsSheafFor (yoneda.obj T) S.arrows := by
  intro x hx
  let t : ∀ ⦃Y : Site⦄ (f : Y ⟶ X), S f → (Y ⟶ T) := fun _ f hf => x f hf
  have glue (a : Coord T) : ∃ b : Coord X, ∀ ⦃Y : Site⦄ (f : Y ⟶ X) (hf : S f),
      res f b = res (t f hf) a := by
    apply ExistsUnique.exists
    apply hs (fun _ f hf => res (t f hf) a)
    intro Y Z W g k u v hu hv e
    have eq : g ≫ t u hu = k ≫ t v hv := hx g k hu hv e
    rw [← comp_res, ← comp_res, eq]
  choose b hb using glue
  let φ : Coord T →ₐ[ℂ] Coord X :=
    { toFun := b
      map_zero' := by
        apply separated hs
        intro Y f hf
        rw [hb _ f hf, map_zero, map_zero]
      map_one' := by
        apply separated hs
        intro Y f hf
        rw [hb _ f hf, map_one, map_one]
      map_add' := by
        intro a c
        apply separated hs
        intro Y f hf
        rw [hb _ f hf, map_add, map_add, hb _ f hf, hb _ f hf]
      map_mul' := by
        intro a c
        apply separated hs
        intro Y f hf
        rw [hb _ f hf, map_mul, map_mul, hb _ f hf, hb _ f hf]
      commutes' := by
        intro r
        apply separated hs
        intro Y f hf
        rw [hb _ f hf, AlgHom.commutes, AlgHom.commutes] }
  refine ⟨arrow (X := T) (Y := X) φ, ?_, ?_⟩
  · intro Y f hf
    change f ≫ arrow φ = t f hf
    exact arrow_ext (AlgHom.ext fun a => hb a f hf)
  · intro q hq
    change X ⟶ T at q
    apply arrow_ext
    apply AlgHom.ext
    intro a
    apply separated hs
    intro Y f hf
    have e : f ≫ q = t f hf := hq f hf
    change res f (res q a) = res f (b a)
    rw [← comp_res, e, hb _ f hf]

def largest : GrothendieckTopology Site where
  sieves X := {S | S ∈ Sheaf.canonicalTopology Site X ∧
    ∀ L : Site, IsLocalRing (Coord L) → ∀ f : L ⟶ X, S f}
  top_mem' X := ⟨(Sheaf.canonicalTopology Site).top_mem X, fun _ _ _ => trivial⟩
  pullback_stable' _ _ _ f h :=
    ⟨(Sheaf.canonicalTopology Site).pullback_stable f h.1, fun L hl g => h.2 L hl (g ≫ f)⟩
  transitive' X S hs R hr := by
    refine ⟨(Sheaf.canonicalTopology Site).transitive hs.1 R (fun _ _ h => (hr h).1), ?_⟩
    intro L hl f
    have e : R (𝟙 L ≫ f) := (hr (hs.2 L hl f)).2 L hl (𝟙 L)
    rwa [Category.id_comp] at e

lemma greatest : IsGreatest {K | Admissible K} largest := by
  refine ⟨⟨⟨fun _ _ h => h.1⟩, fun L hl S h =>
    Sieve.id_mem_iff_eq_top.mp (h.2 L hl (𝟙 L))⟩, ?_⟩
  intro K hk X S h
  change Admissible K at hk
  refine ⟨hk.1.le_canonical X h, fun L hl f => ?_⟩
  exact (Sieve.mem_iff_pullback_eq_top f).mpr (hk.2 L hl _ (K.pullback_stable f h))

lemma criterion (X : Site) (S : Sieve X) : S ∈ largest X ↔
    (∀ (Y : Site) (f : Y ⟶ X), Glues (S.pullback f)) ∧
    (∀ (L : Site), IsLocalRing (Coord L) → ∀ f : L ⟶ X, S f) := by
  constructor
  · intro h
    exact ⟨fun _ f => element_gluing (Sheaf.isSheaf_yoneda_obj line _
      ((Sheaf.canonicalTopology Site).pullback_stable f h.1)), h.2⟩
  · rintro ⟨hg, hl⟩
    refine ⟨?_, hl⟩
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    rintro _ ⟨T, rfl⟩ Y f
    exact representable_gluing (hg Y f) T


/- 二次扩张在任意基变换下都可用两个坐标描述。 -/
abbrev Quad {R : Type} [CommRing R] (a : R) := QuadraticAlgebra R a 0

lemma quad_fp (a : Coord X) : Algebra.FinitePresentation ℂ (Quad a) := by
  have : Algebra.FinitePresentation ℂ (Coord X) := X.unop.property
  exact Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ (Coord X))
      (inferInstance : Algebra.FiniteType (Coord X) (Quad a)))

abbrev double (a : Coord X) : Site :=
  Opposite.op (⟨CommAlgCat.of ℂ (Quad a), quad_fp a⟩ : fp.FullSubcategory)

def proj (a : Coord X) : double a ⟶ X :=
  arrow (X := X) (Y := double a) (IsScalarTower.toAlgHom ℂ (Coord X) (Quad a))

lemma proj_apply (a b : Coord X) : res (proj a) b = (⟨b, 0⟩ : Quad a) := rfl

lemma proj_inj (a : Coord X) : Function.Injective (res (proj a)) :=
  fun _ _ h => congrArg (QuadraticAlgebra.re (a := a) (b := 0)) h

def flipAlg {R : Type} [CommRing R] [Algebra ℂ R] (a : R) : Quad a →ₐ[ℂ] Quad a where
  toFun z := ⟨z.re, -z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by apply QuadraticAlgebra.ext <;> simp [add_comm]
  map_mul' z w := by apply QuadraticAlgebra.ext <;> simp [add_comm]
  commutes' r := by
    change (⟨algebraMap ℂ R r, -(0 : R)⟩ : Quad a) = ⟨algebraMap ℂ R r, 0⟩
    rw [neg_zero]

def baseAlg {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    (a : R) (φ : R →ₐ[ℂ] T) : Quad a →ₐ[ℂ] Quad (φ a) where
  toFun z := ⟨φ z.re, φ z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by apply QuadraticAlgebra.ext <;> simp
  map_mul' z w := by apply QuadraticAlgebra.ext <;> simp
  commutes' r := by
    change (⟨φ (algebraMap ℂ R r), φ 0⟩ : Quad (φ a)) = ⟨algebraMap ℂ T r, 0⟩
    rw [AlgHom.commutes, map_zero]

def flipQ (a : Coord X) : double a ⟶ double a :=
  arrow (X := double a) (Y := double a) (flipAlg a)

def baseQ (a : Coord X) (f : Y ⟶ X) : double (res f a) ⟶ double a :=
  arrow (X := double a) (Y := double (res f a)) (baseAlg a (res f))

lemma flip_proj (a : Coord X) : flipQ a ≫ proj a = 𝟙 _ ≫ proj a := by
  apply arrow_ext
  apply AlgHom.ext
  intro b
  exact QuadraticAlgebra.ext rfl (neg_zero)

lemma base_proj (a : Coord X) (f : Y ⟶ X) :
    baseQ a f ≫ proj a = proj (res f a) ≫ f := by
  apply arrow_ext
  apply AlgHom.ext
  intro b
  exact QuadraticAlgebra.ext rfl (map_zero (res f))

lemma fixed_descends (a : Coord X) (z : Coord (double a)) (hz : res (flipQ a) z = z) :
    ∃ b : Coord X, res (proj a) b = z := by
  change Quad a at z
  have h : -z.im = z.im := congrArg (QuadraticAlgebra.im (a := a) (b := 0)) hz
  have hu : IsUnit (2 : Coord X) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map (algebraMap ℂ (Coord X))
  have h0 : z.im = 0 := hu.mul_right_eq_zero.mp (by rw [two_mul]; exact (congrArg (· + z.im) h.symm).trans (neg_add_cancel _))
  exact ⟨z.re, QuadraticAlgebra.ext rfl h0.symm⟩

lemma quad_glues (S : Sieve X) (a : Coord X) (hp : S (proj a)) : Glues S := by
  intro x hx
  have hz : res (flipQ a) (x (proj a) hp) = x (proj a) hp :=
    hx (flipQ a) (𝟙 _) hp hp (flip_proj a)
  obtain ⟨b, hb⟩ := fixed_descends a _ hz
  refine ⟨b, ?_, fun c hc => proj_inj a ((hc _ hp).trans hb.symm)⟩
  intro Y f hf
  apply proj_inj (res f a)
  rw [← comp_res, ← base_proj, comp_res, hb]
  exact hx _ _ hp hf (base_proj a f)

def testSieve : Sieve line where
  arrows _ f := IsSquare (res f Polynomial.X) ∨ IsUnit (res f Polynomial.X) ∨
    IsNilpotent (res f Polynomial.X)
  downward_closed := by
    intro Y Z f h g
    rw [comp_res]
    exact h.imp (IsSquare.map (res g)) (Or.imp (fun hu => hu.map (res g))
      (fun hn => hn.map (res g)))

lemma local_dichotomy (L : Site) (hl : IsLocalRing (Coord L)) (a : Coord L) :
    IsUnit a ∨ IsNilpotent a := by
  have : Algebra.FinitePresentation ℂ (Coord L) := L.unop.property
  have : IsJacobsonRing (Coord L) := isJacobsonRing_of_finiteType (A := ℂ)
  by_cases ha : IsUnit a
  · exact Or.inl ha
  right
  have h : a ∈ (⊥ : Ideal (Coord L)).radical := by
    rw [Ideal.radical_eq_jacobson, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ha
  obtain ⟨n, hn⟩ := h
  exact ⟨n, Ideal.mem_bot.mp hn⟩

lemma cover : testSieve ∈ largest line := by
  apply (criterion _ _).mpr
  refine ⟨?_, fun L hl f => Or.inr (local_dichotomy L hl _)⟩
  intro Y f
  apply quad_glues _ (res f Polynomial.X)
  exact Or.inl ⟨QuadraticAlgebra.omega, QuadraticAlgebra.omega_mul_omega_eq_mk.symm⟩


/- 反复给幂零元开平方，得到幂零阶无界的局部有限表示代数。 -/
section
variable {R : Type} [CommRing R] {a : R}

lemma root_nil (ha : IsNilpotent a) : IsNilpotent (QuadraticAlgebra.omega : Quad a) := by
  apply IsNilpotent.of_pow (m := 2)
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
  exact ha.map (algebraMap R (Quad a))

lemma nil_times {T : Type} [CommRing T] {x : T} (hx : IsNilpotent x) (y : T) :
    IsNilpotent (x * y) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

lemma quad_local [IsLocalRing R] (ha : IsNilpotent a) : IsLocalRing (Quad a) := by
  have lift (z : Quad a) (h : IsUnit z.re) : IsUnit z := by
    have hn := nil_times (root_nil ha) (algebraMap R (Quad a) z.im)
    have hu := hn.isUnit_add_left_of_commute (h.map (algebraMap R (Quad a))) (Commute.all _ _)
    have e : algebraMap R (Quad a) z.re +
        QuadraticAlgebra.omega * algebraMap R (Quad a) z.im = z := by
      apply QuadraticAlgebra.ext <;> simp
    rwa [e] at hu
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro z w e
  have he : z.re + w.re = 1 := congrArg (QuadraticAlgebra.re (a := a) (b := 0)) e
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one he).imp (lift z) (lift w)

lemma root_nonsquare [Nontrivial R] (ha : IsNilpotent a) :
    ¬ IsSquare (QuadraticAlgebra.omega : Quad a) := by
  rintro ⟨z, hz⟩
  have hi := congrArg (QuadraticAlgebra.im (a := a) (b := 0)) hz.symm
  have hr := congrArg (QuadraticAlgebra.re (a := a) (b := 0)) hz.symm
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_im, zero_mul, add_zero] at hi
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.omega_re] at hr
  have hu : IsUnit z.re := IsUnit.of_mul_eq_one (z.im + z.im) (by
    rw [mul_add, ← hi, mul_comm z.im z.re])
  have hn := nil_times (nil_times ha z.im) z.im
  exact hn.not_isUnit (by rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hr)]
                          exact (hu.mul hu).neg)

lemma root_high {n : ℕ} (h : a ^ n ≠ 0) :
    (QuadraticAlgebra.omega : Quad a) ^ (n + 1) ≠ 0 := by
  intro e
  have e' := pow_eq_zero_of_le (show n + 1 ≤ 2 * n + 1 by omega) e
  rw [pow_succ, pow_mul, sq, QuadraticAlgebra.omega_mul_omega_eq_mk] at e'
  change (algebraMap R (Quad a) a) ^ n * QuadraticAlgebra.omega = 0 at e'
  rw [← map_pow] at e'
  apply h
  simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_im,
    QuadraticAlgebra.omega_re, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.im_zero,
    mul_one, mul_zero, zero_mul, add_zero] using congrArg (QuadraticAlgebra.im (a := a) (b := 0)) e'
end

lemma high (n : ℕ) : ∃ (L : Site) (a : Coord L),
    IsLocalRing (Coord L) ∧ IsNilpotent a ∧ a ^ n ≠ 0 := by
  induction n with
  | zero =>
    let L : Site := Opposite.op (⟨CommAlgCat.of ℂ ℂ,
      Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType ℂ ℂ)⟩ :
        fp.FullSubcategory)
    exact ⟨L, 0, inferInstanceAs (IsLocalRing ℂ), ⟨1, pow_one _⟩,
      show (0 : ℂ) ^ 0 ≠ 0 by simp⟩
  | succ n ih =>
    obtain ⟨L, a, hl, ha, hn⟩ := ih
    exact ⟨double a, QuadraticAlgebra.omega, quad_local ha, root_nil ha, root_high hn⟩


lemma no_finite_cover (n : ℕ) (Y : Fin n → Site) (f : ∀ i, Y i ⟶ line)
    (hf : ∀ i, testSieve (f i)) : Sieve.ofArrows Y f ∉ largest line := by
  intro hcover
  have bounded (i : Fin n) : ∃ k : ℕ, IsSquare (res (f i) Polynomial.X) ∨
      IsUnit (res (f i) Polynomial.X) ∨ (res (f i) Polynomial.X) ^ k = 0 := by
    rcases hf i with hs | hu | ⟨k, hk⟩
    · exact ⟨0, Or.inl hs⟩
    · exact ⟨0, Or.inr (Or.inl hu)⟩
    · exact ⟨k, Or.inr (Or.inr hk)⟩
  choose k hk using bounded
  let N := Finset.univ.sup k
  obtain ⟨L, a, hl, ha, hn⟩ := high N
  let w : Coord (double a) := QuadraticAlgebra.omega
  have hw : IsNilpotent w := root_nil ha
  have hnw : w ^ (N + 1) ≠ 0 := root_high hn
  have hns : ¬ IsSquare w := root_nonsquare ha
  have hloc : IsLocalRing (Coord (double a)) := quad_local ha
  have hp : Sieve.ofArrows Y f (point w) :=
    ((criterion _ _).mp hcover).2 _ hloc _
  obtain ⟨i, g, hg⟩ := (Sieve.mem_ofArrows_iff Y f _).mp hp
  have eq : res g (res (f i) Polynomial.X) = w := by
    rw [← comp_res, ← hg, point_X]
  rcases hk i with hs | hu | he
  · exact hns (eq ▸ IsSquare.map (res g) hs)
  · exact hw.not_isUnit (eq ▸ hu.map (res g))
  · have hle : k i ≤ N := Finset.le_sup (f := k) (Finset.mem_univ i)
    apply hnw
    apply pow_eq_zero_of_le (hle.trans (Nat.le_succ N))
    rw [← eq, ← map_pow, he, map_zero]

end
end OMA.S_mo_333346_c2

open OMA.S_mo_333346_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_333346_c2.main :=
  ⟨largest, greatest, criterion, testSieve, cover, fun _ _ => Iff.rfl, no_finite_cover⟩
