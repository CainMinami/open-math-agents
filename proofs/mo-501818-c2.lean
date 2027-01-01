import OMAStatements.S_mo_501818_c2

open OMA.S_mo_501818_c2 AlgebraicGeometry

namespace PicardProof

variable {X : Scheme.{0}} {A : AlgSheaf X} {M N K : Bi A}

def reflIso (M : Bi A) : LeftIso M M where
  e _ := AddEquiv.refl _
  nat := by intros; rfl
  lin := by intros; rfl

def inverseIso (g : LeftIso M N) : LeftIso N M where
  e U := (g.e U).symm
  nat := by
    intro U V i x
    apply (g.e V).injective
    rw [← g.nat, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  lin := by
    intro U a x
    apply (g.e U).injective
    rw [g.lin, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

def chainIso (g : LeftIso M N) (f : LeftIso N K) : LeftIso M K where
  e U := (g.e U).trans (f.e U)
  nat := by intros; simp only [AddEquiv.trans_apply, f.nat, g.nat]
  lin := by intros; simp only [AddEquiv.trans_apply, g.lin, f.lin]

lemma sameLeft : leftClass M = leftClass N ↔ Nonempty (LeftIso M N) := by
  constructor
  · intro h
    change N ∈ leftClass M
    rw [h]
    exact ⟨reflIso N⟩
  · rintro ⟨g⟩
    ext P
    exact ⟨fun ⟨f⟩ => ⟨chainIso (inverseIso g) f⟩, fun ⟨f⟩ => ⟨chainIso g f⟩⟩

lemma sameBi : isoClass M = isoClass N ↔ N ∈ isoClass M := by
  constructor
  · intro h
    rw [h]
    exact ⟨reflIso N, fun _ _ _ => rfl⟩
  · rintro ⟨g, hg⟩
    have hi : ∀ U (x : N.D.S U) a, (g.e U).symm (N.r x a) = M.r ((g.e U).symm x) a := by
      intro U x a
      apply (g.e U).injective
      rw [hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    ext P
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨chainIso (inverseIso g) f, ?_⟩
      intro U x a
      change f.e U ((g.e U).symm (N.r x a)) = _
      rw [hi, hf]
      rfl
    · rintro ⟨f, hf⟩
      refine ⟨chainIso g f, ?_⟩
      intro U x a
      change f.e U (g.e U (M.r x a)) = _
      rw [hg, hf]
      rfl


/- Tensoring with a twisted copy of the algebra changes the right action. -/
def tensorTwist (M : Bi A) (α : AlgAut A) :
    Tensor M (twist (regular A) α) (twist M α) where
  t x a := M.r x a
  add₁ := M.ar
  add₂ := M.ra
  bal := fun {_} x a b => (M.rr x a b).symm
  nat := M.rn
  left := M.lr
  right := fun {_} x a b => M.rr x a (α.e _ b)
  lift := by
    intro W D b
    let f : LocalMap W M.D D :=
      { f := fun U h x => b.b U h x (1 : A.R U)
        add := fun U h x y => b.add₁ U h x y _
        nat := by
          intro U V h i x
          rw [b.nat]
          change b.b V _ _ (A.res i 1) = _
          rw [map_one] }
    refine ⟨f, ?_⟩
    intro U h x a
    change b.b U h (M.r x a) (1 : A.R U) = _
    rw [b.bal]
    change b.b U h x (a * (1 : A.R U)) = _
    rw [mul_one]
  detect := by
    intro W D f g he U h x
    have e := he U h x (1 : A.R U)
    rw [M.ru] at e
    exact e

def invAut (α : AlgAut A) : AlgAut A where
  e U := (α.e U).symm
  nat := by
    intro U V i a
    apply (α.e V).injective
    rw [← α.nat, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  fix := by
    intro U c
    apply (α.e U).injective
    rw [RingEquiv.apply_symm_apply, α.fix]

lemma twistInv (α : AlgAut A) : InvertibleBi (twist (regular A) α) := by
  have p : compose (invAut α) α = identity A := by
    have he : (compose (invAut α) α).e = (identity A).e := by
      funext U
      apply RingEquiv.ext
      exact fun a => (α.e U).symm_apply_apply a
    cases α
    simp only [compose, invAut, identity] at he ⊢
    congr
  have q : compose α (invAut α) = identity A := by
    have he : (compose α (invAut α)).e = (identity A).e := by
      funext U
      apply RingEquiv.ext
      exact fun a => (α.e U).apply_symm_apply a
    cases α
    simp only [compose, invAut, identity] at he ⊢
    congr
  refine ⟨twist (regular A) (invAut α), ?_, ?_⟩
  · have t : Tensor (twist (regular A) (invAut α)) (twist (regular A) α)
        (twist (regular A) (compose (invAut α) α)) := tensorTwist _ _
    rw [p] at t
    exact ⟨t⟩
  · have t : Tensor (twist (regular A) α) (twist (regular A) (invAut α))
        (twist (regular A) (compose α (invAut α))) := tensorTwist _ _
    rw [q] at t
    exact ⟨t⟩


variable {W : X.Opens}

def leftEval (M : Bi A) (x : M.D.S W) : LocalMap W A.ab M.D where
  f _ h a := M.l a (M.D.res h x)
  add := fun _ _ _ _ => M.la _ _ _
  nat := by
    intro U V h i a
    rw [M.ln, M.D.comp]
    rfl

def rightMul (A : AlgSheaf X) {W : X.Opens} (a : A.R W) : LocalMap W A.ab A.ab where
  f U h b := (b : A.R U) * A.res h a
  add := fun _ _ _ _ => add_mul _ _ _
  nat := by
    intro U V h i b
    change A.res i ((b : A.R U) * A.res h a) = A.res i b * A.res _ a
    rw [map_mul, A.comp]

lemma faithful (hm : InvertibleBi M) {a b : A.R W}
    (hab : ∀ U (h : U ≤ W) (x : M.D.S U), M.r x (A.res h a) = M.r x (A.res h b)) :
    a = b := by
  obtain ⟨K, ⟨q⟩, _⟩ := hm
  have e := q.detect (rightMul A a) (rightMul A b) (by
    intro U h k x
    change (regular A).r (q.t k x) (A.res h a) = (regular A).r (q.t k x) (A.res h b)
    rw [← q.right, ← q.right, hab]) W le_rfl (1 : A.R W)
  change 1 * A.res le_rfl a = 1 * A.res le_rfl b at e
  simpa only [one_mul, A.ident] using e

/- If q kills the difference of two sections, first use q to factor
   (k,z) ↦ p(y,k)z, then use p to test the two maps out of A. -/
lemma separates (q : Tensor K M (regular A)) (p : Tensor M K (regular A))
    {x z : M.D.S W} (hz : ∀ U (h : U ≤ W) (k : K.D.S U),
      q.t k (M.D.res h x) = q.t k (M.D.res h z)) : x = z := by
  have e := p.detect (leftEval M x) (leftEval M z) (by
    intro U h y k
    let b : Balanced U K M M.D :=
      { b := fun _ i k' m => M.l (p.t (M.D.res i y) k') m
        add₁ := by intros; rw [p.add₂, M.la]
        add₂ := by intros; rw [M.al]
        bal := by
          intro V i k' a m
          rw [p.right]
          exact M.ll _ _ _
        nat := by
          intro V T i j k' m
          erw [M.ln, p.nat, M.D.comp] }
    obtain ⟨f, hf⟩ := q.lift b
    have he := congrArg (f.f U le_rfl) (hz U h k)
    rw [hf, hf] at he
    change M.l (p.t (M.D.res le_rfl y) k) _ = M.l (p.t (M.D.res le_rfl y) k) _ at he
    rw [M.D.ident] at he
    exact he) W le_rfl (1 : A.R W)
  change M.l 1 (M.D.res le_rfl x) = M.l 1 (M.D.res le_rfl z) at e
  simpa only [M.lu, M.D.ident] using e


/-- An additive map descended from a left-linear pairing is itself left-linear. -/
lemma descLin (q : Tensor K M (regular A)) (f : LocalMap W A.ab A.ab)
    (hf : ∀ U (h : U ≤ W) (a : A.R U) k x,
      f.f U h (q.t (K.l a k) x) = a * (f.f U h (q.t k x) : A.R U))
    (U : X.Opens) (h : U ≤ W) (a z : A.R U) :
    f.f U h (a * z) = a * (f.f U h z : A.R U) := by
  let g : LocalMap U A.ab A.ab :=
    { f := fun V i b => f.f V (i.trans h) (A.res i a * (b : A.R V))
      add := by
        intro V i b c
        change f.f V _ (A.res i a * ((b : A.R V) + c)) = _
        rw [mul_add, f.add]
      nat := by
        intro V T i j b
        rw [f.nat]
        change f.f T _ (A.res j (A.res i a * (b : A.R V))) = _
        rw [map_mul, A.comp]
        rfl }
  let g' : LocalMap U A.ab A.ab :=
    { f := fun V i b => A.res i a * (f.f V (i.trans h) b : A.R V)
      add := by
        intro V i b c
        rw [f.add]
        exact mul_add _ _ _
      nat := by
        intro V T i j b
        change A.res j (A.res i a * (f.f V _ b : A.R V)) = _
        rw [map_mul, A.comp]
        exact congrArg (fun t : A.R T => A.res (j.trans i) a * t) (f.nat (i.trans h) j b) }
  have eq := q.detect g g' (by
    intro V i k x
    change f.f V _ ((regular A).l (A.res i a) (q.t k x)) = _
    rw [← q.left]
    exact hf _ _ _ _ _) U le_rfl z
  change f.f U h (A.res le_rfl a * z) = A.res le_rfl a * (f.f U h z : A.R U) at eq
  rwa [A.ident] at eq

lemma represent (hm : InvertibleBi M) (d : LocalMap W M.D M.D)
    (hd : ∀ U h a x, d.f U h (M.l a x) = M.l a (d.f U h x)) :
    ∃ b : A.R W, ∀ U (h : U ≤ W) x, d.f U h x = M.r x (A.res h b) := by
  obtain ⟨K, ⟨q⟩, ⟨p⟩⟩ := hm
  let B : Balanced W K M A.ab :=
    { b := fun U h k x => q.t k (d.f U h x)
      add₁ := by intros; rw [q.add₁]
      add₂ := by intros; rw [d.add, q.add₂]
      bal := by intros; rw [q.bal, hd]
      nat := by intros; erw [q.nat, d.nat] }
  obtain ⟨f, hf⟩ := q.lift B
  have ht : ∀ U h k x, f.f U h (q.t k x) = q.t k (d.f U h x) := hf
  have hl := descLin q f (by
    intro U h a k x
    rw [ht, ht]
    exact q.left a k _)
  refine ⟨f.f W le_rfl (1 : A.R W), ?_⟩
  intro U h x
  apply separates q p
  intro V i k
  rw [d.nat, M.rn, A.comp, q.right, ← ht]
  have hn : A.res (i.trans h) (f.f W le_rfl (1 : A.R W)) =
      f.f V (i.trans h) (1 : A.R V) := by
    have e := f.nat le_rfl (i.trans h) (1 : A.R W)
    change _ = f.f V _ (A.res (i.trans h) 1) at e
    rwa [map_one] at e
  rw [hn]
  have e := hl V (i.trans h) (q.t k (M.D.res i x)) 1
  rw [mul_one] at e
  exact e


/-- Transporting a right multiplication on N through a left-module isomorphism. -/
def Matches (g : LeftIso M N) {U : X.Opens} (a b : A.R U) : Prop :=
  ∀ V (h : V ≤ U) x, g.e V (M.r x (A.res h b)) = N.r (g.e V x) (A.res h a)

lemma transport (hm : InvertibleBi M) (g : LeftIso M N) (a : A.R W) :
    ∃ b, Matches g a b := by
  let d : LocalMap W M.D M.D :=
    { f := fun U h x => (inverseIso g).e U (N.r (g.e U x) (A.res h a))
      add := by intros; rw [map_add, N.ar, map_add]
      nat := by intros; rw [(inverseIso g).nat, N.rn, A.comp, g.nat] }
  obtain ⟨b, hb⟩ := represent hm d (by
    intro U h c x
    dsimp only [d]
    rw [g.lin, N.lr, (inverseIso g).lin])
  refine ⟨b, ?_⟩
  intro V h x
  rw [← hb]
  exact (g.e V).apply_symm_apply _

lemma matches_unique (hm : InvertibleBi M) {g : LeftIso M N} {a b c : A.R W}
    (hb : Matches g a b) (hc : Matches g a c) : b = c :=
  faithful hm fun V i x => (g.e V).injective ((hb V i x).trans (hc V i x).symm)

lemma reverseMatch {g : LeftIso M N} {a b : A.R W} (h : Matches g a b) :
    Matches (inverseIso g) b a := by
  intro V i x
  apply (g.e V).injective
  change g.e V ((g.e V).symm _) = g.e V (M.r ((g.e V).symm x) _)
  rw [h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma autOfIso (hm : InvertibleBi M) (hn : InvertibleBi N) (g : LeftIso M N) :
    ∃ α : AlgAut A, ∀ U (a : A.R U), Matches g a (α.e U a) := by
  choose t ht using fun (U : X.Opens) (a : A.R U) => transport hm g a
  have bij (U : X.Opens) : Function.Bijective (t U) := by
    constructor
    · intro a b e
      have ha := reverseMatch (ht U a)
      rw [e] at ha
      exact matches_unique hn ha (reverseMatch (ht U b))
    · intro b
      obtain ⟨a, ha⟩ := transport hn (inverseIso g) b
      refine ⟨a, matches_unique hm (ht U a) ?_⟩
      intro V i x
      have e := ha V i (g.e V x)
      change (g.e V).symm (N.r _ _) = M.r ((g.e V).symm _) _ at e
      rw [AddEquiv.symm_apply_apply] at e
      exact (g.e V).eq_symm_apply.mp e.symm
  let e : ∀ U, A.R U ≃+* A.R U := fun U =>
    { Equiv.ofBijective (t U) (bij U) with
      map_add' := by
        intro a b
        change t U (a + b) = t U a + t U b
        apply matches_unique hm (ht U _)
        intro V i x
        rw [map_add, M.ra, map_add, ht U a, ht U b, map_add, N.ra]
      map_mul' := by
        intro a b
        change t U (a * b) = t U a * t U b
        apply matches_unique hm (ht U _)
        intro V i x
        rw [map_mul, M.rr, ht U b, ht U a, map_mul, N.rr] }
  refine ⟨⟨e, ?_, ?_⟩, ht⟩
  · intro U V i a
    change A.res i (t U a) = t V (A.res i a)
    symm
    apply matches_unique hm (ht V _)
    intro T j x
    rw [A.comp, A.comp]
    exact ht U a _ _ _
  · intro U c
    change t U (A.base U c) = _
    apply matches_unique hm (ht U _)
    intro V i x
    rw [A.base_res, ← M.scal, g.lin, N.scal]


lemma fibres (hm : InvertibleBi M) (hn : InvertibleBi N) :
    leftClass M = leftClass N ↔ ∃ α : AlgAut A, isoClass (twist M α) = isoClass N := by
  rw [sameLeft]
  constructor
  · rintro ⟨g⟩
    obtain ⟨α, hα⟩ := autOfIso hm hn g
    refine ⟨α, sameBi.mpr ⟨⟨g.e, g.nat, g.lin⟩, ?_⟩⟩
    intro U x a
    have e := hα U a U le_rfl x
    rw [A.ident, A.ident] at e
    exact e
  · rintro ⟨α, ha⟩
    obtain ⟨g, _⟩ := sameBi.mp ha
    exact ⟨⟨g.e, g.nat, g.lin⟩⟩

def byUnit (u : (A.R ⊤)ˣ) : LeftIso (regular A) (regular A) where
  e U := AddAut.mulRight (Units.map (A.res (le_top : U ≤ ⊤)).toMonoidHom u)
  nat := by
    intro U V i x
    change A.res i ((x : A.R U) * A.res le_top (u : A.R ⊤)) =
      A.res i x * A.res le_top (u : A.R ⊤)
    rw [map_mul, A.comp]
  lin := by
    intro U a x
    exact mul_assoc a (x : A.R U) (A.res le_top (u : A.R ⊤))

lemma innerUnique (u : (A.R ⊤)ˣ) : ∃! α : AlgAut A, innerBy u α := by
  have h : InvertibleBi (regular A) := twistInv (identity A)
  obtain ⟨α, ha⟩ := autOfIso h h (byUnit u)
  have hi : innerBy u α := by
    intro U a
    have e := ha U a U le_rfl (1 : A.R U)
    rw [A.ident, A.ident] at e
    change 1 * α.e U a * A.res le_top (u : A.R ⊤) =
      1 * A.res le_top (u : A.R ⊤) * a at e
    simpa only [one_mul] using e
  refine ⟨α, hi, ?_⟩
  intro β hb
  have he : β.e = α.e := by
    funext U
    apply RingEquiv.ext
    intro a
    apply ((byUnit u).e U).injective
    exact (hb U a).trans (hi U a).symm
  cases β
  cases α
  congr


/- Twist the left action on the inverse by the same automorphism. -/
abbrev leftTwist (K : Bi A) (α : AlgAut A) : Bi A where
  D := K.D
  l {U} a k := K.l (α.e U a) k
  r := K.r
  la := by intros; rw [map_add, K.la]
  al := fun {_} a x y => K.al (α.e _ a) x y
  ra := K.ra
  ar := K.ar
  lu := by intros; rw [map_one, K.lu]
  ru := K.ru
  ll := by intros; rw [map_mul, K.ll]
  rr := K.rr
  lr := fun {_} a x b => K.lr (α.e _ a) x b
  scal := by intros; rw [α.fix, K.scal]
  ln := by intros; rw [K.ln, α.nat]
  rn := K.rn

def innerTwists (p : Tensor M K (regular A)) (α : AlgAut A) :
    Tensor (twist M α) (leftTwist K α) (regular A) where
  t := p.t
  add₁ := p.add₁
  add₂ := p.add₂
  bal := fun {U} x a y => p.bal x (α.e U a) y
  nat := p.nat
  left := p.left
  right := p.right
  lift := by
    intro W D b
    let c : Balanced W M K D :=
      { b := b.b
        add₁ := b.add₁
        add₂ := b.add₂
        nat := b.nat
        bal := by
          intro U h x a y
          obtain ⟨a', rfl⟩ := (α.e U).surjective a
          exact b.bal U h x a' y }
    exact p.lift c
  detect := p.detect

def outerTwists (q : Tensor K M (regular A)) (α : AlgAut A) :
    Tensor (leftTwist K α) (twist M α) (regular A) where
  t {U} k x := (α.e U).symm (q.t k x)
  add₁ := by intros; rw [q.add₁, map_add]
  add₂ := by intros; rw [q.add₂, map_add]
  bal := by intros; rw [q.bal]
  nat := by
    intro U V i k x
    exact ((invAut α).nat i (q.t k x)).trans (congrArg (α.e V).symm (q.nat i k x))
  left := by
    intro U a k x
    change (α.e U).symm (q.t (K.l (α.e U a) k) x) = a * (α.e U).symm (q.t k x)
    rw [q.left]
    exact (map_mul (α.e U).symm (α.e U a) (q.t k x)).trans
      (by rw [RingEquiv.symm_apply_apply])
  right := by
    intro U k x a
    change (α.e U).symm (q.t k (M.r x (α.e U a))) = (α.e U).symm (q.t k x) * a
    rw [q.right]
    exact (map_mul (α.e U).symm (q.t k x) (α.e U a)).trans
      (by rw [RingEquiv.symm_apply_apply])
  lift := by
    intro W D b
    let c : Balanced W K M D := ⟨b.b, b.add₁, b.add₂, b.bal, b.nat⟩
    obtain ⟨f, hf⟩ := q.lift c
    refine ⟨⟨fun U h a => f.f U h (α.e U a), ?_, ?_⟩, ?_⟩
    · intro U h a b
      change f.f U h (α.e U ((a : A.R U) + b)) = _
      rw [map_add, f.add]
    · intro U V h i a
      rw [f.nat]
      exact congrArg (f.f V (i.trans h)) (α.nat i a)
    · intro U h k x
      change f.f U h (α.e U ((α.e U).symm (q.t k x))) = _
      rw [RingEquiv.apply_symm_apply]
      exact hf U h k x
  detect := by
    intro W D f g he U h a
    let pre (F : LocalMap W A.ab D) : LocalMap W A.ab D :=
      { f := fun V i b => F.f V i ((α.e V).symm b)
        add := by
          intro V i b c
          change F.f V i ((α.e V).symm ((b : A.R V) + c)) = _
          rw [map_add, F.add]
        nat := by
          intro V T i j b
          rw [F.nat]
          exact congrArg (F.f T (j.trans i)) ((invAut α).nat j b) }
    have e := q.detect (pre f) (pre g) he U h (α.e U a)
    change f.f U h ((α.e U).symm (α.e U a)) = g.f U h ((α.e U).symm (α.e U a)) at e
    rwa [RingEquiv.symm_apply_apply] at e

lemma twistClosed (hm : InvertibleBi M) (α : AlgAut A) : InvertibleBi (twist M α) := by
  obtain ⟨K, ⟨q⟩, ⟨p⟩⟩ := hm
  exact ⟨leftTwist K α, ⟨outerTwists q α⟩, ⟨innerTwists p α⟩⟩

lemma forgetIso (M : Bi A) : forgetLeft (isoClass M) = leftClass M := by
  ext N
  constructor
  · rintro ⟨K, ⟨g, _⟩, ⟨f⟩⟩
    exact ⟨chainIso g f⟩
  · intro h
    exact ⟨M, sameBi.mp rfl, h⟩

lemma fibreRange (hm : InvertibleBi M) :
    Set.range (fun α : AlgAut A => isoClass (twist M α)) =
      {c ∈ Pic A | forgetLeft c = leftClass M} := by
  ext c
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨⟨_, twistClosed hm α, rfl⟩, ?_⟩
    rw [forgetIso]
    exact sameLeft.mpr ⟨⟨fun _ => AddEquiv.refl _, by intros; rfl, by intros; rfl⟩⟩
  · rintro ⟨⟨N, hn, rfl⟩, h⟩
    rw [forgetIso] at h
    exact (fibres hm hn).mp h.symm


lemma rightSection (hm : InvertibleBi M) (g : LeftIso M M) :
    ∃ a : A.R ⊤, ∀ U (x : M.D.S U), g.e U x = M.r x (A.res le_top a) := by
  let d : LocalMap ⊤ M.D M.D :=
    { f := fun U _ => g.e U
      add := fun U _ => map_add (g.e U)
      nat := fun {_ _} _ i x => g.nat i x }
  obtain ⟨a, ha⟩ := represent hm d (fun _ _ c x => g.lin c x)
  exact ⟨a, fun U => ha U le_top⟩

lemma globalUnit (hm : InvertibleBi M) (g : LeftIso M M) :
    ∃ u : (A.R ⊤)ˣ, ∀ U (x : M.D.S U), g.e U x = M.r x (A.res le_top (u : A.R ⊤)) := by
  obtain ⟨a, ha⟩ := rightSection hm g
  obtain ⟨b, hb⟩ := rightSection hm (inverseIso g)
  have ab : a * b = 1 := by
    apply faithful hm
    intro U h x
    rw [map_mul, M.rr, map_one, M.ru, ← ha, ← hb]
    exact (g.e U).symm_apply_apply _
  have ba : b * a = 1 := by
    apply faithful hm
    intro U h x
    rw [map_mul, M.rr, map_one, M.ru, ← hb, ← ha]
    exact (g.e U).apply_symm_apply _
  exact ⟨⟨a, b, ab, ba⟩, ha⟩

def unitAction (M : Bi A) (u : (A.R ⊤)ˣ) : LeftIso M M where
  e U :=
    { toFun := fun x => M.r x (A.res le_top (u : A.R ⊤))
      invFun := fun x => M.r x (A.res le_top (↑(u⁻¹) : A.R ⊤))
      left_inv := by
        intro x
        dsimp only
        rw [← M.rr, ← map_mul, Units.mul_inv, map_one, M.ru]
      right_inv := by
        intro x
        dsimp only
        rw [← M.rr, ← map_mul, Units.inv_mul, map_one, M.ru]
      map_add' := fun x y => M.ar x y _ }
  nat := by
    intro U V i x
    change M.D.res i (M.r x (A.res le_top (u : A.R ⊤))) = _
    rw [M.rn, A.comp]
    rfl
  lin := fun {_} a x => M.lr a x _

lemma sameParameter (hm : InvertibleBi M) (α β : AlgAut A) :
    isoClass (twist M α) = isoClass (twist M β) ↔
    ∃ u : (A.R ⊤)ˣ, ∀ U (a : A.R U),
      α.e U a * A.res le_top (u : A.R ⊤) = A.res le_top (u : A.R ⊤) * β.e U a := by
  rw [sameBi]
  constructor
  · rintro ⟨f, hf⟩
    let g : LeftIso M M := ⟨f.e, f.nat, f.lin⟩
    obtain ⟨u, hu⟩ := globalUnit hm g
    refine ⟨u, ?_⟩
    intro U a
    apply faithful hm
    intro V i x
    have e := hf V x (A.res i a)
    change g.e V (M.r x (α.e V (A.res i a))) = M.r (g.e V x) (β.e V (A.res i a)) at e
    rw [hu, hu] at e
    rw [map_mul, map_mul, α.nat, β.nat, A.comp, M.rr, M.rr]
    exact e
  · rintro ⟨u, hu⟩
    let g := unitAction M u
    refine ⟨⟨g.e, g.nat, g.lin⟩, ?_⟩
    intro U x a
    change M.r (M.r x (α.e U a)) (A.res le_top (u : A.R ⊤)) =
      M.r (M.r x (A.res le_top (u : A.R ⊤))) (β.e U a)
    rw [← M.rr, ← M.rr, hu]


end PicardProof

open PicardProof

theorem OMA.solution : type_of% @OMA.S_mo_501818_c2.main := by
  intro X A
  have hr : InvertibleBi (regular A) := twistInv (identity A)
  refine ⟨?_, fun α => ⟨_, twistInv α, rfl⟩,
    fun α β => ⟨tensorTwist (twist (regular A) α) β⟩, fibreRange hr,
    fun M hm => ⟨fun α => ⟨tensorTwist M α⟩, fibreRange hm, sameParameter hm⟩⟩
  choose conj hc using fun u : (A.R ⊤)ˣ => (innerUnique u).exists
  refine ⟨conj, hc, ?_, ?_, ?_⟩
  · intro u v
    apply (innerUnique (u * v)).unique (hc _)
    intro U a
    change (conj u).e U ((conj v).e U a) * A.res le_top ((u : A.R ⊤) * (v : A.R ⊤)) =
      A.res le_top ((u : A.R ⊤) * (v : A.R ⊤)) * a
    rw [map_mul, ← mul_assoc, hc u, mul_assoc, hc v, mul_assoc]
  · ext u
    constructor
    · intro h
      change conj u = identity A at h
      have hi := hc u
      rw [h] at hi
      exact fun U a => (hi U a).symm
    · intro h
      exact (innerUnique u).unique (hc _) (fun U a => (h U a).symm)
  · ext α
    have h : twistClass α = isoClass (regular A) ↔ ∃ u, innerBy u α :=
      sameParameter hr α (identity A)
    change (∃ u, conj u = α) ↔ twistClass α = isoClass (regular A)
    rw [h]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, hc u⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (innerUnique u).unique (hc u) hu⟩

