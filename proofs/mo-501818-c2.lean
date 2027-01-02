import OMAStatements.S_mo_501818_c2

namespace PicardProof

open OMA.S_mo_501818_c2 AlgebraicGeometry

variable {X : Scheme.{0}} {A : AlgSheaf X} {M N K : Bi A}

def reflIso (M : Bi A) : LeftIso M M := ⟨fun _ => .refl _, fun _ _ => rfl, fun _ _ => rfl⟩

def inverseIso (g : LeftIso M N) : LeftIso N M where
  e U := (g.e U).symm
  nat _ _ := (g.e _).injective (by simp [← g.nat])
  lin _ _ := (g.e _).injective (by simp [g.lin])

def chainIso (g : LeftIso M N) (f : LeftIso N K) : LeftIso M K where
  e U := (g.e U).trans (f.e U)
  nat := by simp [f.nat, g.nat]
  lin := by simp [g.lin, f.lin]

lemma sameLeft : leftClass M = leftClass N ↔ Nonempty (LeftIso M N) :=
  ⟨fun h => by
    change N ∈ leftClass M
    rw [h]
    exact ⟨reflIso N⟩,
  fun ⟨g⟩ => Set.ext fun _ => ⟨fun ⟨f⟩ => ⟨chainIso (inverseIso g) f⟩, fun ⟨f⟩ => ⟨chainIso g f⟩⟩⟩

lemma sameBi : isoClass M = isoClass N ↔ N ∈ isoClass M := by
  refine ⟨fun h => h ▸ ⟨reflIso N, fun _ _ _ => rfl⟩, fun ⟨g, hg⟩ => Set.ext fun _ => ?_⟩
  have hi : ∀ U (x : N.D.S U) a, (g.e U).symm (N.r x a) = M.r ((g.e U).symm x) a :=
    fun U x a => (g.e U).injective (by simp [hg])
  exact ⟨fun ⟨f, hf⟩ => ⟨chainIso (inverseIso g) f, fun U x a => (congrArg (f.e U) (hi U x a)).trans (hf U _ a)⟩,
    fun ⟨f, hf⟩ => ⟨chainIso g f, fun U x a => (congrArg (f.e U) (hg U x a)).trans (hf U _ a)⟩⟩

/- Tensoring with a twisted copy of the algebra changes the right action. -/
def tensorTwist (M : Bi A) (α : AlgAut A) :
    Tensor M (twist (regular A) α) (twist M α) where
  t x a := M.r x a
  add₁ := M.ar
  add₂ := M.ra
  bal x a b := (M.rr x a b).symm
  nat := M.rn
  left := M.lr
  right x a b := M.rr x a (α.e _ b)
  lift b := ⟨⟨fun U h x => b.b U h x (1 : A.R U), fun _ _ _ _ => b.add₁ _ _ _ _ _,
      fun h i x => (b.nat h i x _).trans (congrArg _ (map_one (A.res i)))⟩,
    fun U h x a => (b.bal U h x a _).trans (congrArg _ (mul_one (M := A.R U) a))⟩
  detect f g he U h x := by simpa only [M.ru] using he U h x (1 : A.R U)

def invAut (α : AlgAut A) : AlgAut A where
  e U := (α.e U).symm
  nat _ _ := (α.e _).injective (by simp [← α.nat])
  fix U _ := (α.e U).injective (by simp [α.fix])

lemma autExt {α β : AlgAut A} (h : ∀ U a, α.e U a = β.e U a) : α = β := by
  cases α
  cases β
  congr
  exact funext fun U => RingEquiv.ext (h U)

lemma twistInv (α : AlgAut A) : InvertibleBi (twist (regular A) α) := by
  have h (β γ : AlgAut A) (h : ∀ U a, β.e U (γ.e U a) = a) :
      Nonempty (Tensor (twist (regular A) β) (twist (regular A) γ) (regular A)) :=
    ⟨{ tensorTwist (twist (regular A) β) γ with
      right := fun x y a => by
        change (x : A.R _) * β.e _ ((y : A.R _) * γ.e _ a) = x * β.e _ y * a
        rw [map_mul, h, mul_assoc] }⟩
  exact ⟨_, h (invAut α) α fun U => (α.e U).symm_apply_apply,
    h α (invAut α) fun U => (α.e U).apply_symm_apply⟩

variable {W : X.Opens}

def leftEval (M : Bi A) (x : M.D.S W) : LocalMap W A.ab M.D where
  f _ h a := M.l a (M.D.res h x)
  add _ _ _ _ := M.la _ _ _
  nat _ _ _ := by rw [M.ln, M.D.comp]; rfl

lemma faithful (hm : InvertibleBi M) {a b : A.R W}
    (hab : ∀ U (h : U ≤ W) (x : M.D.S U), M.r x (A.res h a) = M.r x (A.res h b)) :
    a = b := by
  obtain ⟨K, ⟨q⟩, _⟩ := hm
  have e := q.detect (leftEval (regular A) a) (leftEval (regular A) b) (fun U h k x =>
    (q.right k x _).symm.trans ((congrArg (q.t k) (hab U h x)).trans (q.right k x _))) W le_rfl (1 : A.R W)
  change 1 * A.res le_rfl a = 1 * A.res le_rfl b at e
  simpa only [one_mul, A.ident] using e

/- If q kills the difference of two sections, first use q to factor
   (k,z) ↦ p(y,k)z, then use p to test the two maps out of A. -/
lemma separates (q : Tensor K M (regular A)) (p : Tensor M K (regular A))
    {x z : M.D.S W} (hz : ∀ U (h : U ≤ W) (k : K.D.S U),
      q.t k (M.D.res h x) = q.t k (M.D.res h z)) : x = z := by
  have e := p.detect (leftEval M x) (leftEval M z) (fun U h y k => by
    obtain ⟨f, hf⟩ := q.lift (W := U) ⟨fun _ i k' m => M.l (p.t (M.D.res i y) k') m,
      fun _ _ _ _ _ => by simp only [p.add₂, M.la], fun _ _ _ _ _ => M.al _ _ _,
      fun _ _ _ _ _ => by rw [p.right]; exact M.ll _ _ _,
      fun _ _ _ _ => by erw [M.ln, p.nat, M.D.comp]⟩
    have he := congrArg (f.f U le_rfl) (hz U h k)
    simp only [hf, M.D.ident] at he
    exact he) W le_rfl (1 : A.R W)
  change M.l 1 (M.D.res le_rfl x) = M.l 1 (M.D.res le_rfl z) at e
  simpa only [M.lu, M.D.ident] using e

/- A left-linear local endomorphism of an invertible bimodule is a right multiplication. -/
lemma represent (hm : InvertibleBi M) (d : LocalMap W M.D M.D)
    (hd : ∀ U h a x, d.f U h (M.l a x) = M.l a (d.f U h x)) :
    ∃ b : A.R W, ∀ U (h : U ≤ W) x, d.f U h x = M.r x (A.res h b) := by
  obtain ⟨K, ⟨q⟩, ⟨p⟩⟩ := hm
  obtain ⟨f, (ht : ∀ U h k x, f.f U h (q.t k x) = q.t k (d.f U h x))⟩ :=
    q.lift (D := A.ab) ⟨fun U h k x => q.t k (d.f U h x),
      fun _ _ _ _ _ => q.add₁ _ _ _, fun _ _ _ _ _ => by rw [d.add, q.add₂],
      fun _ _ _ _ _ => by rw [q.bal, hd], fun _ _ _ _ => by erw [q.nat, d.nat]⟩
  refine ⟨f.f W le_rfl (1 : A.R W), fun U h x => separates q p fun V i k => ?_⟩
  rw [d.nat, M.rn, A.comp, q.right, ← ht]
  /- The map f descended from a left-linear pairing is itself left-linear. -/
  let a : A.R V := q.t k (M.D.res i x)
  have eq := q.detect (W := V)
    ⟨fun T j b => f.f T (j.trans (i.trans h)) (A.res j a * (b : A.R T)),
      fun _ _ _ _ => (congrArg (f.f _ _) (mul_add _ _ _)).trans (f.add _ _ _ _),
      fun _ l _ => (f.nat _ l _).trans (congrArg (f.f _ _)
        ((map_mul (A.res l) _ _).trans (congrArg (· * _) (A.comp _ _ _))))⟩
    ⟨fun T j b => A.res j a * (f.f T (j.trans (i.trans h)) b : A.R T),
      fun _ _ _ _ => (congrArg (_ * ·) (f.add _ _ _ _)).trans (mul_add _ _ _),
      fun _ _ _ => (map_mul (A.res _) _ _).trans (congrArg₂ (· * ·) (A.comp _ _ _) (f.nat _ _ _))⟩
    (fun T j k' x' => by
      change f.f T _ ((regular A).l (A.res j a) (q.t k' x')) = (regular A).l (A.res j a) (f.f T _ (q.t k' x'))
      rw [← q.left, ht, ht, q.left]) V le_rfl (1 : A.R V)
  change f.f V _ (A.res le_rfl a * 1) = A.res le_rfl a * (f.f V _ (1 : A.R V) : A.R V) at eq
  rw [A.ident, mul_one] at eq
  exact eq.trans (congrArg (a * ·)
    ((f.nat le_rfl (i.trans h) (1 : A.R W)).trans (congrArg _ (map_one (A.res _)))).symm)

/-- Transporting a right multiplication on N through a left-module isomorphism. -/
def Matches (g : LeftIso M N) {U : X.Opens} (a b : A.R U) : Prop :=
  ∀ V (h : V ≤ U) x, g.e V (M.r x (A.res h b)) = N.r (g.e V x) (A.res h a)

lemma transport (hm : InvertibleBi M) (g : LeftIso M N) (a : A.R W) :
    ∃ b, Matches g a b := by
  obtain ⟨b, hb⟩ := represent hm ⟨fun U h x => (g.e U).symm (N.r (g.e U x) (A.res h a)),
      fun _ _ _ _ => by simp [N.ar],
      fun _ _ _ => (g.e _).injective (by simp [← g.nat, N.rn, A.comp])⟩
    fun _ _ _ _ => (g.e _).injective (by simp [g.lin, N.lr])
  exact ⟨b, fun V h x => by rw [← hb]; exact (g.e V).apply_symm_apply _⟩

lemma matches_unique (hm : InvertibleBi M) {g : LeftIso M N} {a b c : A.R W}
    (hb : Matches g a b) (hc : Matches g a c) : b = c :=
  faithful hm fun V i x => (g.e V).injective ((hb V i x).trans (hc V i x).symm)

lemma reverseMatch {g : LeftIso M N} {a b : A.R W} (h : Matches g a b) :
    Matches (inverseIso g) b a := fun V _ _ =>
  (g.e V).symm_apply_eq.mpr (by rw [h]; simp [inverseIso])

lemma autOfIso (hm : InvertibleBi M) (hn : InvertibleBi N) (g : LeftIso M N) :
    ∃ α : AlgAut A, ∀ U (a : A.R U), Matches g a (α.e U a) := by
  choose t ht using fun (U : X.Opens) (a : A.R U) => transport hm g a
  choose s hs using fun (U : X.Opens) (a : A.R U) => transport hn (inverseIso g) a
  let e U : A.R U ≃+* A.R U :=
    { toFun := t U
      invFun := s U
      left_inv := fun a => matches_unique hn (hs U _) (reverseMatch (ht U a))
      right_inv := fun b => matches_unique hm (ht U _) (reverseMatch (hs U b))
      map_add' := fun a b => matches_unique hm (ht U _) fun _ _ _ => by
        rw [map_add, M.ra, map_add, ht U a, ht U b, map_add, N.ra]
      map_mul' := fun a b => matches_unique hm (ht U _) fun _ _ _ => by
        rw [map_mul, M.rr, ht U b, ht U a, map_mul, N.rr] }
  refine ⟨⟨e, fun _ a => matches_unique hm (fun _ _ _ => by rw [A.comp, A.comp]; exact ht _ a _ _ _) (ht _ _),
    fun U c => matches_unique hm (ht U _) fun _ _ _ => ?_⟩, ht⟩
  rw [A.base_res, ← M.scal, g.lin, N.scal]

/- Twist the left action on the inverse by the same automorphism. -/
abbrev leftTwist (K : Bi A) (α : AlgAut A) : Bi A :=
  { K with
    l := fun a k => K.l (α.e _ a) k
    la := by simp [K.la]
    al := fun _ => K.al _
    lu := by simp [K.lu]
    ll := by simp [K.ll]
    lr := fun _ => K.lr _
    scal := by simp [α.fix, K.scal]
    ln := by simp [K.ln, α.nat] }

def pre {D : AbSheaf X} (α : AlgAut A) (F : LocalMap W A.ab D) : LocalMap W A.ab D where
  f V i b := F.f V i (α.e V b)
  add _ _ _ _ := (congrArg (F.f _ _) (map_add (α.e _) _ _)).trans (F.add _ _ _ _)
  nat _ _ _ := (F.nat _ _ _).trans (congrArg _ (α.nat _ _))

def outerTwists (q : Tensor K M (regular A)) (α : AlgAut A) :
    Tensor (leftTwist K α) (twist M α) (regular A) where
  t {U} k x := (α.e U).symm (q.t k x)
  add₁ _ _ _ := by rw [q.add₁, map_add]
  add₂ _ _ _ := by rw [q.add₂, map_add]
  bal _ _ _ := by rw [q.bal]
  nat i k x := ((invAut α).nat i (q.t k x)).trans (congrArg (α.e _).symm (q.nat i k x))
  left {U} a k x := by
    change (α.e U).symm (q.t (K.l (α.e U a) k) x) = a * (α.e U).symm (q.t k x)
    erw [q.left, map_mul, RingEquiv.symm_apply_apply]
  right {U} k x a := by
    change (α.e U).symm (q.t k (M.r x (α.e U a))) = (α.e U).symm (q.t k x) * a
    erw [q.right, map_mul, RingEquiv.symm_apply_apply]
  lift b := by
    obtain ⟨f, hf⟩ := q.lift {b with}
    exact ⟨pre α f, fun U h k x => (congrArg (f.f U h) ((α.e U).apply_symm_apply _)).trans (hf U h k x)⟩
  detect f g he U h a := by
    simpa [pre, invAut] using q.detect (pre (invAut α) f) (pre (invAut α) g) he U h (α.e U a)

lemma twistClosed (hm : InvertibleBi M) (α : AlgAut A) : InvertibleBi (twist M α) := by
  obtain ⟨K, ⟨q⟩, ⟨p⟩⟩ := hm
  exact ⟨leftTwist K α, ⟨outerTwists q α⟩, ⟨{ p with
    bal := fun x a y => p.bal x (α.e _ a) y
    lift := fun b => p.lift { b with
      bal := fun U h x a y => by simpa using b.bal U h x ((α.e U).symm a) y } }⟩⟩

lemma forgetIso (M : Bi A) : forgetLeft (isoClass M) = leftClass M :=
  Set.ext fun _ => ⟨fun ⟨_, ⟨g, _⟩, ⟨f⟩⟩ => ⟨chainIso g f⟩, fun h => ⟨M, sameBi.mp rfl, h⟩⟩

lemma fibreRange (hm : InvertibleBi M) :
    Set.range (fun α : AlgAut A => isoClass (twist M α)) =
      {c ∈ Pic A | forgetLeft c = leftClass M} := by
  ext c
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨⟨_, twistClosed hm α, rfl⟩,
      (forgetIso _).trans (sameLeft.mpr ⟨⟨fun _ => .refl _, fun _ _ => rfl, fun _ _ => rfl⟩⟩)⟩
  · rintro ⟨⟨N, hn, rfl⟩, h⟩
    rw [forgetIso] at h
    obtain ⟨g⟩ := sameLeft.mp h.symm
    obtain ⟨α, hα⟩ := autOfIso hm hn g
    exact ⟨α, sameBi.mpr ⟨⟨g.e, g.nat, g.lin⟩, fun U x a => by simpa [A.ident] using hα U a U le_rfl x⟩⟩

lemma sameParameter (hm : InvertibleBi M) (α β : AlgAut A) :
    isoClass (twist M α) = isoClass (twist M β) ↔
    ∃ u : (A.R ⊤)ˣ, ∀ U (a : A.R U),
      α.e U a * A.res le_top (u : A.R ⊤) = A.res le_top (u : A.R ⊤) * β.e U a := by
  rw [sameBi]
  constructor
  · rintro ⟨f, hf⟩
    have h (g : LeftIso M M) : ∃ a : A.R ⊤, ∀ U (x : M.D.S U), g.e U x = M.r x (A.res le_top a) :=
      (represent hm ⟨fun U _ => g.e U, fun U _ => map_add (g.e U), fun _ i x => g.nat i x⟩
        fun _ _ c x => g.lin c x).imp fun _ ha U => ha U le_top
    obtain ⟨a, ha⟩ := h ⟨f.e, f.nat, f.lin⟩
    obtain ⟨b, hb⟩ := h (inverseIso ⟨f.e, f.nat, f.lin⟩)
    refine ⟨⟨a, b, faithful hm fun U _ x => ?_, faithful hm fun U _ x => ?_⟩, fun _ c => faithful hm fun V i x => ?_⟩
    · rw [map_mul, M.rr, map_one, M.ru, ← ha, ← hb]
      exact (f.e U).symm_apply_apply _
    · rw [map_mul, M.rr, map_one, M.ru, ← hb, ← ha]
      exact (f.e U).apply_symm_apply _
    · have e := hf V x (A.res i c)
      change f.e V (M.r x (α.e V (A.res i c))) = M.r (f.e V x) (β.e V (A.res i c)) at e
      rw [ha, ha] at e
      rwa [map_mul, map_mul, α.nat, β.nat, A.comp, M.rr, M.rr]
  · rintro ⟨u, hu⟩
    refine ⟨⟨fun U => {
        toFun := fun x => M.r x (A.res le_top (u : A.R ⊤)),
        invFun := fun x => M.r x (A.res le_top (↑u⁻¹ : A.R ⊤)),
        left_inv := fun _ => by simp [← M.rr, ← map_mul, M.ru],
        right_inv := fun _ => by simp [← M.rr, ← map_mul, M.ru],
        map_add' := fun _ _ => M.ar _ _ _ }, fun _ _ => by simp [M.rn, A.comp], fun _ _ => M.lr _ _ _⟩,
      fun U x a => ?_⟩
    change M.r (M.r x (α.e U a)) _ = M.r (M.r x _) (β.e U a)
    rw [← M.rr, ← M.rr, hu]

/- Conjugation by a global unit. -/
def conjAut (u : (A.R ⊤)ˣ) : AlgAut A where
  e U := MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct (Units.map (A.res (le_top : U ≤ ⊤)).toMonoidHom u))
  nat _ _ := by simp [ConjAct.units_smul_def, A.comp]
  fix _ _ := by simp [ConjAct.units_smul_def, ← A.central, mul_assoc, ← map_mul]

lemma innerUnique {u : (A.R ⊤)ˣ} {α β : AlgAut A} (ha : innerBy u α) (hb : innerBy u β) : α = β :=
  autExt fun U a => (u.isUnit.map (A.res le_top)).mul_right_cancel ((ha U a).trans (hb U a).symm)

end PicardProof

section

open PicardProof OMA.S_mo_501818_c2

theorem OMA.solution : type_of% @OMA.S_mo_501818_c2.main := by
  intro X A
  have hr : InvertibleBi (regular A) := twistInv (identity A)
  have hc (u : (A.R ⊤)ˣ) : innerBy u (conjAut u) := fun _ _ => Units.inv_mul_cancel_right _ (Units.map (A.res le_top).toMonoidHom u)
  refine ⟨⟨conjAut, hc, fun _ _ => autExt fun _ _ => by simp [conjAut, compose],
      Set.ext fun u => ⟨fun (h : _ = _) U a => ((h ▸ hc u : innerBy u (identity A)) U a).symm,
        fun h => innerUnique (hc u) fun U a => (h U a).symm⟩,
      Set.ext fun α => Iff.trans ⟨fun ⟨u, h⟩ => ⟨u, h ▸ hc u⟩, fun ⟨u, hu⟩ => ⟨u, innerUnique (hc u) hu⟩⟩
        (sameParameter hr α (identity A)).symm⟩,
    fun α => ⟨_, twistInv α, rfl⟩, fun α β => ⟨tensorTwist (twist (regular A) α) β⟩,
    fibreRange hr,
    fun M hm => ⟨fun α => ⟨tensorTwist M α⟩, fibreRange hm, sameParameter hm⟩⟩

end
