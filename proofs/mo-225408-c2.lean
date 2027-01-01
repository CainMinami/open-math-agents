import OMAStatements.S_mo_225408_c2
/-
# Proof sketch

Category: `TopAlg` (Hausdorff topological vector spaces over `ℂ` with a unital associative
separately continuous multiplication; continuous unital algebra homomorphisms). Concrete
constructions used below, all objects of `TopAlg`: subalgebras with the subspace topology,
binary products, the equalizer subalgebra `{x | f x = g x}` of two morphisms (its inclusion is a
regular monomorphism), the concrete pullback `{(a, e) | φ a = p e}` (it is a pullback), the dual
numbers `B[ε] = TrivSqZeroExt B B`, and the quotient by a closed two-sided ideal.

(dense ⇒ CatDense). Let `φ(A)` be dense and take `p, s, P, r : R ⟶ P, t` as in `CatDense`, with
`r` the equalizer of `f, g : P ⟶ H`. Comparing `P` with the concrete pullback shows that a point
of `P` is determined by its two projections and that `P` contains a point `z e` with projections
`(0, e - s (p e))` for every `e ∈ E`; `z` is continuous and additive. Put
`K = {k ∈ E | p k = 0, f (z k) = g (z k)}`. It is closed (the target `H` is Hausdorff), closed
under addition and multiplication, and stable under left and right multiplication by
`s (φ a)`, because `z (s (φ a) * k) = r (t a) * z k` and `r (t a)` is equalized. For fixed
`k ∈ K` the set of `b` with `s b * k ∈ K` is closed and contains `φ(A)`, so by density it is all of
`B`; likewise on the right. Hence `D = {e | e - s (p e) ∈ K} = s(B) + K` is a subalgebra; take
`m` its inclusion (injective, so mono) and `s' = s`. Every point `y` of `P` decomposes as
`y = r (t a) + z e` with `a, e` its projections. So `q = r ≫ pr₂` lands in `D`, and any
`u : X ⟶ P` whose second projection lands in `D` is equalized by `f, g` and lifts through `r`;
this gives the pullback property.

(CatDense ⇒ dense). Let `C` be the closure of `φ(A)`, a closed subalgebra. Take
`E = B[ε]`, `p` the first projection, `s` the inclusion, `P` the concrete pullback
`{(a, b + b' ε) | φ a = b}`. `J = {(0, b' ε) | b' ∈ C}` is a closed two-sided ideal of `P`
(because `φ(A) C ⊆ C` and `C φ(A) ⊆ C`). The equalizer `R` of the quotient map `P → P/J` and its
composite with `(a, e) ↦ (a, φ a)` is `{(a, b + b' ε) | b' ∈ C}`, a regular subobject containing
the section. `CatDense` gives `m : D ⟶ E`, `s'`, `q`. The point `r₀ = (0, ε)` lies in `R` since
`1 ∈ C`, and for `b ∈ B` the point `d = s' b * q r₀` of `D` has `m d = b ε`. The pullback property,
tested on the concrete pullback of `pr₂` and `m`, shows `(0, b ε) ∈ R`, i.e. `b ∈ C`. So `C = B`.

Prior work: none found for this question. The comments on the MathOverflow page by Qiaochu Yuan
and Zhen Lin (density as left orthogonality to closed embeddings in `Top`, given closed
subobjects) and the asker's reply frame the problem; here regular monomorphisms over split
extensions replace closed subobjects.
Proof: @mjkang-estrella with Claude Opus 5.5.
-/
open CategoryTheory CategoryTheory.Limits OMA.S_mo_225408_c2

namespace OMA_mo_225408_c2_aux

@[simp] lemma comp_hom {A B C : TopAlg} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] lemma id_hom (A : TopAlg) : (𝟙 A : A ⟶ A).hom = ContinuousAlgHom.id ℂ A := rfl

lemma hom_ext' {A B : TopAlg} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  congrArg TopAlg.Hom.mk (ContinuousAlgHom.ext h)

lemma mono_of_injective {A B : TopAlg} (m : A ⟶ B) (h : Function.Injective m.hom) : Mono m :=
  ⟨fun u v huv => hom_ext' fun x => h (by
    have := congrArg (fun k : _ ⟶ B => k.hom x) huv
    simpa using this)⟩

/-- Subalgebra with the subspace topology as an object. -/
def sub (X : TopAlg) (S : Subalgebra ℂ X) : TopAlg where
  carrier := S
  isTopologicalAddGroup := Topology.IsInducing.subtypeVal.topologicalAddGroup S.val
  continuousSMul := Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
  separatelyContinuousMul :=
    { continuous_const_mul := fun {a} => Continuous.subtype_mk
        ((continuous_const_mul (a : X)).comp continuous_subtype_val) _
      continuous_mul_const := fun {a} => Continuous.subtype_mk
        ((continuous_mul_const (a : X)).comp continuous_subtype_val) _ }
  t2Space := inferInstanceAs (T2Space S)

/-- The inclusion of a subalgebra. -/
def subι (X : TopAlg) (S : Subalgebra ℂ X) : sub X S ⟶ X :=
  ⟨{ toAlgHom := S.val, cont := continuous_subtype_val }⟩

@[simp] lemma subι_apply (X : TopAlg) (S : Subalgebra ℂ X) (x : sub X S) :
    (subι X S).hom x = (x : S).1 := rfl

lemma subι_injective (X : TopAlg) (S : Subalgebra ℂ X) : Function.Injective (subι X S).hom :=
  Subtype.val_injective

instance (X : TopAlg) (S : Subalgebra ℂ X) : Mono (subι X S) :=
  mono_of_injective _ (subι_injective X S)

/-- Corestriction into a subalgebra. -/
def subLift {Y X : TopAlg} (S : Subalgebra ℂ X) (u : Y ⟶ X) (h : ∀ y, u.hom y ∈ S) :
    Y ⟶ sub X S :=
  ⟨{ toAlgHom := u.hom.toAlgHom.codRestrict S h,
     cont := u.hom.continuous.subtype_mk _ }⟩

@[simp] lemma subLift_apply {Y X : TopAlg} (S : Subalgebra ℂ X) (u : Y ⟶ X)
    (h : ∀ y, u.hom y ∈ S) (y : Y) : ((subLift S u h).hom y : S).1 = u.hom y := rfl

@[simp] lemma subLift_ι {Y X : TopAlg} (S : Subalgebra ℂ X) (u : Y ⟶ X)
    (h : ∀ y, u.hom y ∈ S) : subLift S u h ≫ subι X S = u := hom_ext' fun _ => rfl

/-- Binary product. -/
def prod (X Y : TopAlg) : TopAlg where
  carrier := X × Y
  separatelyContinuousMul :=
    { continuous_const_mul := fun {a} =>
        ((continuous_const_mul a.1).comp continuous_fst).prodMk
          ((continuous_const_mul a.2).comp continuous_snd)
      continuous_mul_const := fun {a} =>
        ((continuous_mul_const a.1).comp continuous_fst).prodMk
          ((continuous_mul_const a.2).comp continuous_snd) }

def pfst (X Y : TopAlg) : prod X Y ⟶ X :=
  ⟨{ toAlgHom := AlgHom.fst ℂ X Y, cont := continuous_fst }⟩
def psnd (X Y : TopAlg) : prod X Y ⟶ Y :=
  ⟨{ toAlgHom := AlgHom.snd ℂ X Y, cont := continuous_snd }⟩
def plift {W X Y : TopAlg} (u : W ⟶ X) (v : W ⟶ Y) : W ⟶ prod X Y :=
  ⟨{ toAlgHom := AlgHom.prod u.hom.toAlgHom v.hom.toAlgHom,
     cont := u.hom.continuous.prodMk v.hom.continuous }⟩

@[simp] lemma pfst_apply (X Y : TopAlg) (z : prod X Y) : (pfst X Y).hom z = (z : X × Y).1 := rfl
@[simp] lemma psnd_apply (X Y : TopAlg) (z : prod X Y) : (psnd X Y).hom z = (z : X × Y).2 := rfl
@[simp] lemma plift_apply {W X Y : TopAlg} (u : W ⟶ X) (v : W ⟶ Y) (w : W) :
    ((plift u v).hom w : X × Y) = (u.hom w, v.hom w) := rfl

/-- The equalizer subalgebra. -/
def eqS {X Y : TopAlg} (f g : X ⟶ Y) : Subalgebra ℂ X :=
  AlgHom.equalizer f.hom.toAlgHom g.hom.toAlgHom

lemma mem_eqS {X Y : TopAlg} (f g : X ⟶ Y) (x : X) : x ∈ eqS f g ↔ f.hom x = g.hom x :=
  Iff.rfl

lemma eqS_w {X Y : TopAlg} (f g : X ⟶ Y) : subι X (eqS f g) ≫ f = subι X (eqS f g) ≫ g :=
  hom_ext' fun x => x.2

/-- The equalizer inclusion is a limit fork. -/
def eqS_isLimit {X Y : TopAlg} (f g : X ⟶ Y) : IsLimit (Fork.ofι (subι X (eqS f g)) (eqS_w f g)) :=
  Fork.IsLimit.mk' _ fun s => ⟨subLift (eqS f g) s.ι (fun y => by
      have := congrArg (fun k : _ ⟶ Y => k.hom y) s.condition
      exact this), subLift_ι _ _ _, fun {m} hm => by
      apply hom_ext'; intro y
      apply subι_injective
      have := congrArg (fun k : _ ⟶ X => k.hom y) hm
      exact this⟩

lemma eqS_isRegularMono {X Y : TopAlg} (f g : X ⟶ Y) : IsRegularMono (subι X (eqS f g)) :=
  ⟨⟨{ Z := Y, left := f, right := g, w := eqS_w f g, isLimit := eqS_isLimit f g }⟩⟩

/-- Concrete pullback. -/
def pb {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : TopAlg :=
  sub (prod X Y) (eqS (pfst X Y ≫ f) (psnd X Y ≫ g))

def pb₁ {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ X := subι _ _ ≫ pfst X Y
def pb₂ {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ Y := subι _ _ ≫ psnd X Y

lemma pb_w {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : pb₁ f g ≫ f = pb₂ f g ≫ g :=
  hom_ext' fun x => x.2

/-- Points of the concrete pullback. -/
def pbPt {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) (x : X) (y : Y) (h : f.hom x = g.hom y) :
    pb f g := ⟨(x, y), h⟩

@[simp] lemma pb₁_pbPt {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) (x : X) (y : Y)
    (h : f.hom x = g.hom y) : (pb₁ f g).hom (pbPt f g x y h) = x := rfl
@[simp] lemma pb₂_pbPt {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) (x : X) (y : Y)
    (h : f.hom x = g.hom y) : (pb₂ f g).hom (pbPt f g x y h) = y := rfl

def pbLift {X Y Z W : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) (u : W ⟶ X) (v : W ⟶ Y)
    (h : u ≫ f = v ≫ g) : W ⟶ pb f g :=
  subLift _ (plift u v) (fun w => by
    have := congrArg (fun k : _ ⟶ Z => k.hom w) h
    exact this)

lemma pb_isPullback {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pb₁ f g) (pb₂ f g) f g :=
  IsPullback.of_isLimit' ⟨pb_w f g⟩ (PullbackCone.IsLimit.mk _
    (fun s => pbLift f g s.fst s.snd s.condition)
    (fun s => hom_ext' fun _ => rfl) (fun s => hom_ext' fun _ => rfl)
    (fun s m h1 h2 => by
      apply hom_ext'; intro w
      apply subι_injective
      have e1 := congrArg (fun k : _ ⟶ X => k.hom w) h1
      have e2 := congrArg (fun k : _ ⟶ Y => k.hom w) h2
      simp only [comp_hom, ContinuousAlgHom.comp_apply] at e1 e2
      exact Prod.ext e1 e2))


section Forward

variable {A B E P : TopAlg} {φ : A ⟶ B} {p : E ⟶ B} {pr₁ : P ⟶ A} {pr₂ : P ⟶ E}

lemma ap {X Y : TopAlg} {u v : X ⟶ Y} (h : u = v) (x : X) : u.hom x = v.hom x := by rw [h]

lemma P_inj (hP : IsPullback pr₁ pr₂ φ p) {x y : P} (h1 : pr₁.hom x = pr₁.hom y)
    (h2 : pr₂.hom x = pr₂.hom y) : x = y := by
  let j : P ⟶ pb φ p := pbLift φ p pr₁ pr₂ hP.w
  let κ : pb φ p ⟶ P := hP.lift (pb₁ φ p) (pb₂ φ p) (pb_w φ p)
  have hjk : j ≫ κ = 𝟙 P := hP.hom_ext
    (by rw [Category.assoc, IsPullback.lift_fst, Category.id_comp]; exact hom_ext' fun _ => rfl)
    (by rw [Category.assoc, IsPullback.lift_snd, Category.id_comp]; exact hom_ext' fun _ => rfl)
  have hx : κ.hom (j.hom x) = x := ap hjk x
  have hy : κ.hom (j.hom y) = y := ap hjk y
  have : j.hom x = j.hom y := Subtype.ext (Prod.ext h1 h2)
  rw [← hx, ← hy, this]

lemma P_w (hP : IsPullback pr₁ pr₂ φ p) (x : P) : φ.hom (pr₁.hom x) = p.hom (pr₂.hom x) :=
  ap hP.w x

lemma ps_apply {s : B ⟶ E} (hs : s ≫ p = 𝟙 B) (b : B) : p.hom (s.hom b) = b := ap hs b

/-- The point `(0, e - s (p e))` of `P`. -/
noncomputable def zz (hP : IsPullback pr₁ pr₂ φ p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (e : E) : P :=
  (hP.lift (pb₁ φ p) (pb₂ φ p) (pb_w φ p)).hom
    (pbPt φ p 0 (e - s.hom (p.hom e)) (by rw [map_zero, map_sub, ps_apply hs, sub_self]))

lemma pr₁_zz (hP : IsPullback pr₁ pr₂ φ p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (e : E) :
    pr₁.hom (zz hP s hs e) = 0 := by
  have := ap (hP.lift_fst (pb₁ φ p) (pb₂ φ p) (pb_w φ p))
    (pbPt φ p 0 (e - s.hom (p.hom e)) (by rw [map_zero, map_sub, ps_apply hs, sub_self]))
  exact this

lemma pr₂_zz (hP : IsPullback pr₁ pr₂ φ p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (e : E) :
    pr₂.hom (zz hP s hs e) = e - s.hom (p.hom e) := by
  have := ap (hP.lift_snd (pb₁ φ p) (pb₂ φ p) (pb_w φ p))
    (pbPt φ p 0 (e - s.hom (p.hom e)) (by rw [map_zero, map_sub, ps_apply hs, sub_self]))
  exact this

lemma continuous_zz (hP : IsPullback pr₁ pr₂ φ p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    Continuous (zz hP s hs) := by
  have hc : Continuous (fun e : E => pbPt φ p 0 (e - s.hom (p.hom e))
      (by rw [map_zero, map_sub, ps_apply hs, sub_self])) :=
    Continuous.subtype_mk (continuous_const.prodMk
      (continuous_id.sub (s.hom.continuous.comp p.hom.continuous))) _
  exact (hP.lift (pb₁ φ p) (pb₂ φ p) (pb_w φ p)).hom.continuous.comp hc

end Forward


theorem forward {A B : TopAlg} (φ : A ⟶ B) (hd : DenseRange φ.hom) : CatDense φ := by
  intro E p s hs P pr₁ pr₂ hP R r hr t ht1 ht2
  obtain ⟨⟨H, f, g, hw, hlim⟩⟩ := hr
  have hps : ∀ b, p.hom (s.hom b) = b := ps_apply hs
  have hinj : ∀ {x y : P}, pr₁.hom x = pr₁.hom y → pr₂.hom x = pr₂.hom y → x = y :=
    fun h1 h2 => P_inj hP h1 h2
  have hPw : ∀ x : P, φ.hom (pr₁.hom x) = p.hom (pr₂.hom x) := P_w hP
  set z := zz hP s hs with hz_def
  have hz1 : ∀ e, pr₁.hom (z e) = 0 := pr₁_zz hP s hs
  have hz2 : ∀ e, pr₂.hom (z e) = e - s.hom (p.hom e) := pr₂_zz hP s hs
  have hzc : Continuous z := continuous_zz hP s hs
  have hrt1 : ∀ a, pr₁.hom (r.hom (t.hom a)) = a := ap ht1
  have hrt2 : ∀ a, pr₂.hom (r.hom (t.hom a)) = s.hom (φ.hom a) := ap ht2
  have hfg : ∀ ρ, f.hom (r.hom ρ) = g.hom (r.hom ρ) := ap hw
  -- the closed ideal-like set K
  let K : E → Prop := fun k => p.hom k = 0 ∧ f.hom (z k) = g.hom (z k)
  have hz0 : z 0 = 0 := hinj (by simp [hz1]) (by simp [hz2])
  have hzadd : ∀ e e', z (e + e') = z e + z e' := fun e e' =>
    hinj (by simp [hz1]) (by simp only [hz2, map_add]; abel)
  have hzmul : ∀ k k', p.hom k = 0 → p.hom k' = 0 → z (k * k') = z k * z k' :=
    fun k k' hk hk' => hinj (by simp [hz1]) (by simp [hz2, hk, hk'])
  have hzl : ∀ a k, p.hom k = 0 → z (s.hom (φ.hom a) * k) = r.hom (t.hom a) * z k :=
    fun a k hk => hinj (by simp [hz1]) (by simp [hz2, hk, hrt2])
  have hzr : ∀ a k, p.hom k = 0 → z (k * s.hom (φ.hom a)) = z k * r.hom (t.hom a) :=
    fun a k hk => hinj (by simp [hz1]) (by simp [hz2, hk, hrt2])
  have K0 : K 0 := ⟨map_zero _, by rw [hz0, map_zero, map_zero]⟩
  have Kadd : ∀ k k', K k → K k' → K (k + k') := fun k k' hk hk' =>
    ⟨by rw [map_add, hk.1, hk'.1, add_zero], by rw [hzadd, map_add, map_add, hk.2, hk'.2]⟩
  have Kmul : ∀ k k', K k → K k' → K (k * k') := fun k k' hk hk' =>
    ⟨by rw [map_mul, hk.1, zero_mul], by rw [hzmul k k' hk.1 hk'.1, map_mul, map_mul, hk.2, hk'.2]⟩
  have KlA : ∀ a k, K k → K (s.hom (φ.hom a) * k) := fun a k hk =>
    ⟨by rw [map_mul, hk.1, mul_zero], by rw [hzl a k hk.1, map_mul, map_mul, hk.2, hfg]⟩
  have KrA : ∀ a k, K k → K (k * s.hom (φ.hom a)) := fun a k hk =>
    ⟨by rw [map_mul, hk.1, zero_mul], by rw [hzr a k hk.1, map_mul, map_mul, hk.2, hfg]⟩
  have Kclosed : IsClosed {k | K k} :=
    (isClosed_eq p.hom.continuous continuous_const).inter
      (isClosed_eq (f.hom.continuous.comp hzc) (g.hom.continuous.comp hzc))
  have KlB : ∀ b k, K k → K (s.hom b * k) := by
    intro b k hk
    have hcl : IsClosed {b | K (s.hom b * k)} :=
      Kclosed.preimage ((continuous_mul_const k).comp s.hom.continuous)
    have hsub : Set.range φ.hom ⊆ {b | K (s.hom b * k)} := by
      rintro _ ⟨a, rfl⟩; exact KlA a k hk
    have := closure_minimal hsub hcl
    rw [hd.closure_range] at this
    exact this (Set.mem_univ b)
  have KrB : ∀ b k, K k → K (k * s.hom b) := by
    intro b k hk
    have hcl : IsClosed {b | K (k * s.hom b)} :=
      Kclosed.preimage ((continuous_const_mul k).comp s.hom.continuous)
    have hsub : Set.range φ.hom ⊆ {b | K (k * s.hom b)} := by
      rintro _ ⟨a, rfl⟩; exact KrA a k hk
    have := closure_minimal hsub hcl
    rw [hd.closure_range] at this
    exact this (Set.mem_univ b)
  -- the subalgebra D
  let D : Subalgebra ℂ E :=
    { carrier := {e | K (e - s.hom (p.hom e))}
      mul_mem' := by
        intro e e' he he'
        have hid : e * e' - s.hom (p.hom (e * e')) =
            s.hom (p.hom e) * (e' - s.hom (p.hom e')) + (e - s.hom (p.hom e)) * s.hom (p.hom e')
              + (e - s.hom (p.hom e)) * (e' - s.hom (p.hom e')) := by
          rw [map_mul, map_mul]; noncomm_ring
        show K _
        rw [hid]
        exact Kadd _ _ (Kadd _ _ (KlB _ _ he') (KrB _ _ he)) (Kmul _ _ he he')
      add_mem' := by
        intro e e' he he'
        show K _
        have hid : e + e' - s.hom (p.hom (e + e')) =
            (e - s.hom (p.hom e)) + (e' - s.hom (p.hom e')) := by
          rw [map_add, map_add]; abel
        rw [hid]; exact Kadd _ _ he he'
      algebraMap_mem' := by
        intro c
        show K _
        rw [AlgHomClass.commutes p.hom, AlgHomClass.commutes s.hom, sub_self]
        exact K0 }
  have hzy : ∀ y : P, z (pr₂.hom y - s.hom (p.hom (pr₂.hom y))) = y - r.hom (t.hom (pr₁.hom y)) :=
    fun y => hinj (by simp [hz1, hrt1]) (by simp [hz2, hrt2, hps, hPw])
  have hgood : ∀ y : P, pr₂.hom y ∈ D → f.hom y = g.hom y := by
    intro y hy
    have h2 := hy.2
    rw [hzy, map_sub, map_sub, hfg, sub_left_inj] at h2
    exact h2
  -- the morphisms
  let m : sub E D ⟶ E := subι E D
  let s' : B ⟶ sub E D := subLift D s (fun b => by
    show K _
    rw [hps, sub_self]; exact K0)
  let q : R ⟶ sub E D := subLift D (r ≫ pr₂) (fun ρ => by
    show K (pr₂.hom (r.hom ρ) - s.hom (p.hom (pr₂.hom (r.hom ρ))))
    refine ⟨by rw [map_sub, hps, sub_self], ?_⟩
    rw [hzy, map_sub, map_sub, hfg, hfg])
  refine ⟨sub E D, m, s', q, inferInstance, subLift_ι _ _ _, ?_⟩
  have hmono : Mono r := Fork.IsLimit.mono hlim
  have key : ∀ (sc : PullbackCone pr₂ m), sc.fst ≫ f = sc.fst ≫ g := fun sc =>
    hom_ext' fun x => hgood _ (by
      have h := ap sc.condition x
      change pr₂.hom (sc.fst.hom x) = (sc.snd.hom x).1 at h
      show pr₂.hom (sc.fst.hom x) ∈ D
      rw [h]; exact (sc.snd.hom x).2)
  let L : ∀ sc : PullbackCone pr₂ m, sc.pt ⟶ R := fun sc =>
    (Fork.IsLimit.lift' hlim sc.fst (key sc)).1
  have hL : ∀ sc, L sc ≫ r = sc.fst := fun sc => (Fork.IsLimit.lift' hlim sc.fst (key sc)).2
  have hqm : q ≫ m = r ≫ pr₂ := subLift_ι _ _ _
  refine IsPullback.of_isLimit' ⟨hqm.symm⟩ (PullbackCone.IsLimit.mk _ L hL ?_ ?_)
  · intro sc
    rw [← cancel_mono m, Category.assoc, hqm, ← Category.assoc, hL]
    exact sc.condition
  · intro sc l h1 _
    rw [← cancel_mono r, h1, hL]


section Backward

/-- The algebra `B[ε] = B ⊕ B ε` of dual numbers over `B`, with the product topology. -/
def dual (B : TopAlg) : TopAlg where
  carrier := TrivSqZeroExt B B
  isTopologicalAddGroup := {}
  separatelyContinuousMul :=
    { continuous_const_mul := fun {x} => by
        change Continuous fun y : B × B => (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
        exact ((continuous_const_mul x.1).comp continuous_fst).prodMk
          (((continuous_const_mul x.1).comp continuous_snd).add
            ((continuous_const_mul x.2).comp continuous_fst))
      continuous_mul_const := fun {x} => by
        change Continuous fun y : B × B => (y.1 * x.1, y.1 * x.2 + y.2 * x.1)
        exact ((continuous_mul_const x.1).comp continuous_fst).prodMk
          (((continuous_mul_const x.2).comp continuous_fst).add
            ((continuous_mul_const x.1).comp continuous_snd)) }

/-- The quotient of an object by a closed two-sided ideal. -/
def quot (X : TopAlg) (J : Ideal X) [J.IsTwoSided] [IsClosed (J : Set X)] : TopAlg where
  carrier := X ⧸ J
  continuousSMul := ⟨by
    rw [← (IsOpenQuotientMap.id.prodMap (Submodule.isOpenQuotientMap_mkQ J)).continuous_comp_iff]
    refine ((Submodule.continuous_mkQ J).comp continuous_smul).congr ?_
    rintro ⟨c, x⟩
    exact map_smul (Ideal.Quotient.mkₐ ℂ J) c x⟩
  separatelyContinuousMul :=
    { continuous_const_mul := fun {a} => by
        obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [(Submodule.isQuotientMap_mkQ J).continuous_iff]
        exact ((Submodule.continuous_mkQ J).comp (continuous_const_mul a0)).congr
          (fun x => (map_mul (Ideal.Quotient.mk J) a0 x))
      continuous_mul_const := fun {a} => by
        obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [(Submodule.isQuotientMap_mkQ J).continuous_iff]
        exact ((Submodule.continuous_mkQ J).comp (continuous_mul_const a0)).congr
          (fun x => (map_mul (Ideal.Quotient.mk J) x a0)) }
  t2Space := inferInstanceAs (T2Space (X ⧸ J))

/-- The quotient morphism. -/
def quotι (X : TopAlg) (J : Ideal X) [J.IsTwoSided] [IsClosed (J : Set X)] : X ⟶ quot X J :=
  ⟨{ toAlgHom := Ideal.Quotient.mkₐ ℂ J, cont := continuous_quot_mk }⟩

lemma quotι_apply (X : TopAlg) (J : Ideal X) [J.IsTwoSided] [IsClosed (J : Set X)] (x : X) :
    (quotι X J).hom x = Ideal.Quotient.mk J x := rfl

end Backward


theorem backward {A B : TopAlg} (φ : A ⟶ B) (hcat : CatDense φ) : DenseRange φ.hom := by
  have : IsSemitopologicalSemiring B := {}
  let C : Subalgebra ℂ B := (φ.hom.toAlgHom.range).topologicalClosure
  have hC : ∀ b, b ∈ C ↔ b ∈ closure (Set.range φ.hom) := fun b => by
    show b ∈ closure (φ.hom.toAlgHom.range : Set B) ↔ _
    rw [AlgHom.coe_range]; rfl
  have hφC : ∀ a, φ.hom a ∈ C := fun a => (hC _).2 (subset_closure ⟨a, rfl⟩)
  let E := dual B
  let p : E ⟶ B := ⟨{ toAlgHom := TrivSqZeroExt.fstHom ℂ B B, cont := TrivSqZeroExt.continuous_fst }⟩
  let s : B ⟶ E := ⟨{ toAlgHom := TrivSqZeroExt.inlAlgHom ℂ B B, cont := TrivSqZeroExt.continuous_inl }⟩
  have hs : s ≫ p = 𝟙 B := hom_ext' fun _ => rfl
  let P := pb φ p
  have hfstw : ∀ w : P, (w.1.2 : TrivSqZeroExt B B).fst = φ.hom w.1.1 := fun w => w.2.symm
  let J : Ideal P :=
    { carrier := {w | w.1.1 = 0 ∧ (w.1.2 : TrivSqZeroExt B B).snd ∈ C}
      add_mem' := fun {a b} ha hb =>
        ⟨by show a.1.1 + b.1.1 = 0; rw [ha.1, hb.1, add_zero],
         by show (a.1.2 : TrivSqZeroExt B B).snd + (b.1.2 : TrivSqZeroExt B B).snd ∈ C
            exact C.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨rfl, C.zero_mem⟩
      smul_mem' := fun c w hw =>
        ⟨by show c.1.1 * w.1.1 = 0; rw [hw.1, mul_zero],
         by
          show (c.1.2 : TrivSqZeroExt B B).fst * (w.1.2 : TrivSqZeroExt B B).snd
            + (c.1.2 : TrivSqZeroExt B B).snd * (w.1.2 : TrivSqZeroExt B B).fst ∈ C
          rw [hfstw w, hw.1, map_zero, mul_zero, add_zero, hfstw c]
          exact C.mul_mem (hφC _) hw.2⟩ }
  have hJ2 : J.IsTwoSided := ⟨fun {a} b ha =>
    ⟨by show a.1.1 * b.1.1 = 0; rw [ha.1, zero_mul],
     by
      show (a.1.2 : TrivSqZeroExt B B).fst * (b.1.2 : TrivSqZeroExt B B).snd
        + (a.1.2 : TrivSqZeroExt B B).snd * (b.1.2 : TrivSqZeroExt B B).fst ∈ C
      rw [hfstw a, ha.1, map_zero, zero_mul, zero_add, hfstw b]
      exact C.mul_mem ha.2 (hφC _)⟩⟩
  have hJc : IsClosed (J : Set P) := by
    have h1 : Continuous fun w : P => w.1.1 := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun w : P => (w.1.2 : TrivSqZeroExt B B).snd :=
      TrivSqZeroExt.continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hCc : IsClosed (C : Set B) := isClosed_closure
    exact (isClosed_eq h1 continuous_const).inter (hCc.preimage h2)
  let fq : P ⟶ quot P J := quotι P J
  let t0 : A ⟶ P := pbLift φ p (𝟙 A) (φ ≫ s)
    (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  let gq : P ⟶ quot P J := pb₁ φ p ≫ t0 ≫ fq
  have hmem : ∀ w : P, w ∈ eqS fq gq ↔ (w.1.2 : TrivSqZeroExt B B).snd ∈ C := by
    intro w
    rw [mem_eqS]
    change Ideal.Quotient.mk J w = Ideal.Quotient.mk J (t0.hom w.1.1) ↔ _
    rw [Ideal.Quotient.eq]
    change (w.1.1 - w.1.1 = 0 ∧ (w.1.2 : TrivSqZeroExt B B).snd - 0 ∈ C) ↔ _
    simp
  let R := sub P (eqS fq gq)
  let r : R ⟶ P := subι P (eqS fq gq)
  have hr : IsRegularMono r := eqS_isRegularMono fq gq
  let t : A ⟶ R := subLift (eqS fq gq) t0 (fun a => (hmem _).2 C.zero_mem)
  have ht1 : t ≫ r ≫ pb₁ φ p = 𝟙 A := hom_ext' fun _ => rfl
  have ht2 : t ≫ r ≫ pb₂ φ p = φ ≫ s := hom_ext' fun _ => rfl
  obtain ⟨D, m, s', q, -, hs', hpb⟩ :=
    hcat E p s hs P (pb₁ φ p) (pb₂ φ p) (pb_isPullback φ p) R r hr t ht1 ht2
  let w1 : P := pbPt φ p 0 (TrivSqZeroExt.inr 1) (by rw [map_zero]; rfl)
  have hw1 : w1 ∈ eqS fq gq := (hmem w1).2 C.one_mem
  let r₀ : R := ⟨w1, hw1⟩
  show ∀ b, b ∈ closure (Set.range φ.hom)
  intro b
  let wb : P := pbPt φ p 0 (TrivSqZeroExt.inr b) (by rw [map_zero]; rfl)
  have hmd : m.hom (s'.hom b * q.hom r₀) = TrivSqZeroExt.inr b := by
    rw [map_mul]
    have e1 : m.hom (s'.hom b) = s.hom b := ap hs' b
    have e2 : m.hom (q.hom r₀) = (pb₂ φ p).hom (r.hom r₀) := (ap hpb.w r₀).symm
    rw [e1, e2]
    have h3 : (TrivSqZeroExt.inl b * TrivSqZeroExt.inr (1 : B) : TrivSqZeroExt B B) =
        TrivSqZeroExt.inr b := by
      rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    exact h3
  let x : pb (pb₂ φ p) m := pbPt (pb₂ φ p) m wb (s'.hom b * q.hom r₀) hmd.symm
  let l := hpb.lift (pb₁ (pb₂ φ p) m) (pb₂ (pb₂ φ p) m) (pb_w _ _)
  have hl : r.hom (l.hom x) = wb := ap (hpb.lift_fst _ _ _) x
  have hwb : wb ∈ eqS fq gq := hl ▸ (l.hom x).2
  exact (hC b).1 ((hmem wb).1 hwb)

end OMA_mo_225408_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_225408_c2.main := by
  intro A B φ
  exact ⟨OMA_mo_225408_c2_aux.forward φ, OMA_mo_225408_c2_aux.backward φ⟩
