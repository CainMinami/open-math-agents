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
`r` the equalizer of `f, g`. Comparing `P` with the concrete pullback gives, continuously in
`x ∈ E`, a point `z x` of `P` with projections `(0, x - s (p x))`, and
`z (pr₂ y) = y - r (t (pr₁ y))` for every `y ∈ P`. Since `f, g` agree on the image of `r`, one has
`f y = g y` if and only if `f (z (pr₂ y)) = g (z (pr₂ y))`. Let `D ⊆ E` be the closure of the
image of `r ≫ pr₂`; it is a subalgebra because multiplication is separately continuous. The set
`{x | f (z x) = g (z x)}` is closed and contains that image, hence `D`. So every `y ∈ P` with
`pr₂ y ∈ D` is equalized by `f, g`, which gives the pullback property. Finally
`s (φ a) = pr₂ (r (t a))` and `φ(A)` is dense, so `s` maps `B` into `D`.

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

namespace OMA_mo_225408_c2_aux

open CategoryTheory CategoryTheory.Limits OMA.S_mo_225408_c2

lemma ap {X Y : TopAlg} {u v : X ⟶ Y} (h : u = v) (x : X) : u.hom x = v.hom x := h ▸ rfl

lemma ext {A B : TopAlg} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  congrArg TopAlg.Hom.mk (ContinuousAlgHom.ext h)

def sub (X : TopAlg) (S : Subalgebra ℂ X) : TopAlg where
  carrier := S
  isTopologicalAddGroup := S.toSubmodule.topologicalAddGroup
  separatelyContinuousMul := S.toSubmonoid.separatelyContinuousMul

def ι (X : TopAlg) (S : Subalgebra ℂ X) : sub X S ⟶ X := ⟨⟨S.val, continuous_subtype_val⟩⟩

instance (X : TopAlg) (S : Subalgebra ℂ X) : Mono (ι X S) :=
  ⟨fun _ _ h => ext fun x => Subtype.val_injective (ap h x)⟩

def co {Y X : TopAlg} (S : Subalgebra ℂ X) (u : Y ⟶ X) (h : ∀ y, u.hom y ∈ S) : Y ⟶ sub X S :=
  ⟨⟨u.hom.toAlgHom.codRestrict S h, u.hom.continuous.subtype_mk _⟩⟩

def eqS {X Y : TopAlg} (f g : X ⟶ Y) : Subalgebra ℂ X :=
  AlgHom.equalizer f.hom.toAlgHom g.hom.toAlgHom

def fst (X Y : TopAlg) : (⟨X × Y⟩ : TopAlg) ⟶ X := ⟨⟨AlgHom.fst ℂ X Y, continuous_fst⟩⟩
def snd (X Y : TopAlg) : (⟨X × Y⟩ : TopAlg) ⟶ Y := ⟨⟨AlgHom.snd ℂ X Y, continuous_snd⟩⟩

abbrev pb {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : TopAlg :=
  sub ⟨X × Y⟩ (eqS (fst X Y ≫ f) (snd X Y ≫ g))

def pb₁ {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ X := ι _ _ ≫ fst X Y
def pb₂ {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ Y := ι _ _ ≫ snd X Y

def pbLift {X Y Z W : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) (u : W ⟶ X) (v : W ⟶ Y)
    (h : u ≫ f = v ≫ g) : W ⟶ pb f g :=
  ⟨⟨(u.hom.toAlgHom.prod v.hom.toAlgHom).codRestrict _ (ap h),
    (u.hom.continuous.prodMk v.hom.continuous).subtype_mk _⟩⟩

lemma isPb {X Y Z : TopAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : IsPullback (pb₁ f g) (pb₂ f g) f g :=
  IsPullback.of_isLimit' ⟨ext fun x => x.2⟩ (PullbackCone.IsLimit.mk _
    (fun s => pbLift f g s.fst s.snd s.condition) (fun _ => rfl) (fun _ => rfl)
    fun _ _ h1 h2 => ext fun w => Subtype.ext (Prod.ext (ap h1 w) (ap h2 w)))

theorem forward {A B : TopAlg} (φ : A ⟶ B) (hd : DenseRange φ.hom) : CatDense φ := by
  intro E p s hs P pr₁ pr₂ hP R r _ t ht1 ht2
  have : IsSemitopologicalSemiring E := {}
  have hps (b) : p.hom (s.hom b) = b := ap hs b
  let j := pbLift φ p pr₁ pr₂ hP.w
  let k := hP.lift (pb₁ φ p) (pb₂ φ p) (isPb φ p).w
  have hjk : j ≫ k = 𝟙 P := hP.hom_ext (by simp [k]; rfl) (by simp [k]; rfl)
  let z (x : E) : P := k.hom ⟨(0, x - s.hom (p.hom x)), show φ.hom 0 = p.hom (x - _) by
    rw [map_zero, map_sub, hps, sub_self]⟩
  have hz : Continuous z := k.hom.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hzy (y : P) : z (pr₂.hom y) = y - r.hom (t.hom (pr₁.hom y)) := by
    refine (congrArg k.hom (Subtype.ext (Prod.ext ?_ ?_) : _ = j.hom (y - _))).trans (ap hjk _)
    · show 0 = pr₁.hom (y - _)
      rw [map_sub, show pr₁.hom (r.hom (t.hom _)) = _ from ap ht1 _]
      exact (sub_self _).symm
    · show _ - _ = pr₂.hom (y - _)
      rw [map_sub, show pr₂.hom (r.hom (t.hom _)) = _ from ap ht2 _,
        show p.hom (pr₂.hom y) = _ from (ap hP.w y).symm]
      rfl
  let f := IsRegularMono.left r
  let g := IsRegularMono.right r
  have hw (ρ) : f.hom (r.hom ρ) = g.hom (r.hom ρ) := ap (IsRegularMono.w r) ρ
  have key (y : P) : f.hom (z (pr₂.hom y)) = g.hom (z (pr₂.hom y)) ↔ f.hom y = g.hom y := by
    rw [hzy, map_sub, map_sub, hw, sub_left_inj]
  let D := (r ≫ pr₂).hom.toAlgHom.range.topologicalClosure
  have hD (y : P) (hy : pr₂.hom y ∈ D) : f.hom y = g.hom y := by
    refine (key y).1 (closure_minimal (t := {x | f.hom (z x) = g.hom (z x)}) ?_
      (isClosed_eq (.comp (map_continuous _) hz) (.comp (map_continuous _) hz)) hy)
    rintro _ ⟨ρ, rfl⟩
    exact (key _).2 (hw ρ)
  refine ⟨sub E D, ι E D, co D s fun b => map_mem_closure s.hom.continuous (hd b) ?_,
    co D (r ≫ pr₂) fun ρ => subset_closure ⟨ρ, rfl⟩, inferInstance, rfl, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨t.hom a, ap ht2 a⟩
  refine IsPullback.of_isLimit' ⟨rfl⟩ (PullbackCone.IsLimit.mk _
    (fun c => IsRegularMono.lift r c.fst (ext fun x => hD _ ?_)) (fun c => IsRegularMono.fac ..)
    (fun c => ?_) fun c l h _ => (cancel_mono r).1 (h.trans (IsRegularMono.fac ..).symm))
  · show (c.fst ≫ pr₂).hom x ∈ D
    rw [c.condition]
    exact (c.snd.hom x).2
  · rw [← cancel_mono (ι E D)]
    exact (IsRegularMono.fac_assoc ..).trans c.condition

def dual (B : TopAlg) : TopAlg where
  carrier := TrivSqZeroExt B B
  isTopologicalAddGroup := {}
  separatelyContinuousMul :=
    { continuous_const_mul := fun {x} =>
        (by fun_prop : Continuous fun y : B × B => (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
      continuous_mul_const := fun {x} =>
        (by fun_prop : Continuous fun y : B × B => (y.1 * x.1, y.1 * x.2 + y.2 * x.1)) }

theorem backward {A B : TopAlg} (φ : A ⟶ B) (hcat : CatDense φ) : DenseRange φ.hom := by
  intro b
  have : IsSemitopologicalSemiring B := {}
  let C := φ.hom.toAlgHom.range.topologicalClosure
  have hφC (a) : φ.hom a ∈ C := subset_closure ⟨a, rfl⟩
  let E := dual B
  let p : E ⟶ B := ⟨⟨TrivSqZeroExt.fstHom ℂ B B, TrivSqZeroExt.continuous_fst⟩⟩
  let s : B ⟶ E := ⟨⟨TrivSqZeroExt.inlAlgHom ℂ B B, TrivSqZeroExt.continuous_inl⟩⟩
  let P := pb φ p
  have hfst (w : P) : w.1.2.1 = φ.hom w.1.1 := w.2.symm
  let J : Ideal P :=
    { carrier := {w | w.1.1 = 0 ∧ (w.1.2 : TrivSqZeroExt B B).snd ∈ C}
      add_mem' := fun ha hb => ⟨show _ + _ = _ by rw [ha.1, hb.1, add_zero], C.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨rfl, C.zero_mem⟩
      smul_mem' := fun c w hw => ⟨show _ * _ = _ by rw [hw.1, mul_zero],
        show c.1.2.1 * w.1.2.2 + c.1.2.2 * w.1.2.1 ∈ C by
        rw [hfst w, hw.1, map_zero, mul_zero, add_zero, hfst c]
        exact C.mul_mem (hφC _) hw.2⟩ }
  have : J.IsTwoSided := ⟨fun {a} b ha => ⟨show _ * _ = _ by rw [ha.1, zero_mul],
    show a.1.2.1 * b.1.2.2 + a.1.2.2 * b.1.2.1 ∈ C by
    rw [hfst a, ha.1, map_zero, zero_mul, zero_add, hfst b]
    exact C.mul_mem ha.2 (hφC _)⟩⟩
  have : IsClosed (J : Set P) :=
    (isClosed_eq (pb₁ φ p).hom.continuous continuous_const).inter
      (isClosed_closure.preimage (TrivSqZeroExt.continuous_snd.comp (pb₂ φ p).hom.continuous))
  let H : TopAlg :=
    { carrier := P ⧸ J
      continuousSMul := inferInstanceAs (ContinuousSMul ℂ (P ⧸ J.restrictScalars ℂ))
      separatelyContinuousMul :=
        { continuous_const_mul := fun {a} => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
            exact (Submodule.isQuotientMap_mkQ J).continuous_iff.2
              (continuous_quot_mk.comp (continuous_const_mul a))
          continuous_mul_const := fun {a} => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
            exact (Submodule.isQuotientMap_mkQ J).continuous_iff.2
              (continuous_quot_mk.comp (continuous_mul_const a)) } }
  let fq : P ⟶ H := ⟨⟨Ideal.Quotient.mkₐ ℂ J, continuous_quot_mk⟩⟩
  let t0 : A ⟶ P := pbLift φ p (𝟙 A) (φ ≫ s) rfl
  let gq := pb₁ φ p ≫ t0 ≫ fq
  have hmem (w : P) : w ∈ eqS fq gq ↔ (w.1.2 : TrivSqZeroExt B B).snd ∈ C := by
    refine Ideal.Quotient.eq.trans ?_
    exact (and_iff_right (sub_self _)).trans (iff_of_eq (congrArg (· ∈ C) (sub_zero _)))
  obtain ⟨D, m, s', q, -, hs', hpb⟩ := hcat E p s rfl P _ _ (isPb φ p) _ (ι P (eqS fq gq))
    ⟨⟨⟨H, fq, gq, ext fun x => x.2, Fork.IsLimit.mk' _ fun c =>
      ⟨co _ c.ι (ap c.condition), rfl, fun h => (cancel_mono (ι _ _)).1 h⟩⟩⟩⟩
    (co _ t0 fun a => (hmem _).2 C.zero_mem) rfl rfl
  let w (c : B) : P := ⟨(0, TrivSqZeroExt.inr c), (map_zero φ.hom :)⟩
  let r₀ : sub P (eqS fq gq) := ⟨w 1, (hmem _).2 C.one_mem⟩
  have hx : (pb₂ φ p).hom (w b) = m.hom (s'.hom b * q.hom r₀) := by
    refine .symm ((map_mul m.hom _ _).trans
      ((congrArg₂ (· * ·) (ap hs' b) (ap hpb.w r₀).symm).trans ?_))
    exact (TrivSqZeroExt.inl_mul_inr b (1 : B)).trans (by rw [smul_eq_mul, mul_one]; rfl)
  let l := hpb.lift (pb₁ _ m) (pb₂ _ m) (isPb _ _).w
  let x : pb (pb₂ φ p) m := ⟨(w b, _), hx⟩
  have hl : (l.hom x).1 = w b := ap (hpb.lift_fst _ _ _) x
  exact (hmem _).1 (hl ▸ (l.hom x).2)

end OMA_mo_225408_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_225408_c2.main := by
  intro A B φ
  exact ⟨OMA_mo_225408_c2_aux.forward φ, OMA_mo_225408_c2_aux.backward φ⟩
