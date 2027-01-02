-- corrects: mo-501818
import Mathlib

namespace OMA.S_mo_501818_c2

open AlgebraicGeometry CategoryTheory

/-!
MO 501818. We give the exact sequence of pointed sets

    1 → Γ(Z(A)ˣ) → Γ(Aˣ) → Aut_{O_X}(A) → Pic(A) → {left A-module sheaves}/≅

and describe all fibres of the last map by twisting. This works on any scheme,
in particular for coherent algebras on smooth projective varieties. All modules
are O_X-central. The centre condition is tested on every open, even for a
global unit. The last map need not take values in a group.

We use the open-set presentation of sheaves. Tensor products are specified by
the universal property for balanced biadditive maps into abelian sheaves
on each open. This allows sections of a tensor product to be locally sums
of pure tensors without requiring a global such expression.
-/

variable {X : Scheme.{0}}

/-- Unique gluing for arbitrary open covers. -/
def Glues (F : X.Opens → Type) (r : ∀ {U V : X.Opens}, V ≤ U → F U → F V) : Prop :=
  ∀ (I : Type) (U : I → X.Opens) (s : ∀ i, F (U i)),
    (∀ i j, r (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      r (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
    ∃! t : F (⨆ i, U i), ∀ i, r (le_iSup U i) t = s i

structure AlgSheaf (X : Scheme.{0}) where
  R : X.Opens → Type
  [ring : ∀ U, Ring (R U)]
  res : ∀ {U V : X.Opens}, V ≤ U → R U →+* R V
  ident : ∀ U (a : R U), res le_rfl a = a
  comp : ∀ {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : R U),
    res k (res h a) = res (k.trans h) a
  glue : Glues (X := X) R (fun h a => res h a)
  base : ∀ U, Γ(X, U) →+* R U
  central : ∀ U c (a : R U), base U c * a = a * base U c
  base_res : ∀ {U V : X.Opens} (h : V ≤ U) c,
    res h (base U c) = base V (X.presheaf.map (homOfLE h).op c)

instance (A : AlgSheaf X) (U : X.Opens) : Ring (A.R U) := A.ring U

structure AbSheaf (X : Scheme.{0}) where
  S : X.Opens → Type
  [add : ∀ U, AddCommGroup (S U)]
  res : ∀ {U V : X.Opens}, V ≤ U → S U →+ S V
  ident : ∀ U (x : S U), res le_rfl x = x
  comp : ∀ {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (x : S U),
    res k (res h x) = res (k.trans h) x
  glue : Glues (X := X) S (fun h x => res h x)

instance (D : AbSheaf X) (U : X.Opens) : AddCommGroup (D.S U) := D.add U

abbrev AlgSheaf.ab (A : AlgSheaf X) : AbSheaf X where
  S := A.R
  res h := (A.res h).toAddMonoidHom
  ident := A.ident
  comp := A.comp
  glue := A.glue

structure Bi (A : AlgSheaf X) where
  D : AbSheaf X
  l : ∀ {U}, A.R U → D.S U → D.S U
  r : ∀ {U}, D.S U → A.R U → D.S U
  la : ∀ {U} (a b : A.R U) x, l (a + b) x = l a x + l b x
  al : ∀ {U} (a : A.R U) x y, l a (x + y) = l a x + l a y
  ra : ∀ {U} x (a b : A.R U), r x (a + b) = r x a + r x b
  ar : ∀ {U} x y (a : A.R U), r (x + y) a = r x a + r y a
  lu : ∀ {U} (x : D.S U), l 1 x = x
  ru : ∀ {U} (x : D.S U), r x 1 = x
  ll : ∀ {U} (a b : A.R U) x, l (a * b) x = l a (l b x)
  rr : ∀ {U} x (a b : A.R U), r x (a * b) = r (r x a) b
  lr : ∀ {U} (a : A.R U) x b, r (l a x) b = l a (r x b)
  scal : ∀ {U} c (x : D.S U), l (A.base U c) x = r x (A.base U c)
  ln : ∀ {U V : X.Opens} (h : V ≤ U) a x, D.res h (l a x) = l (A.res h a) (D.res h x)
  rn : ∀ {U V : X.Opens} (h : V ≤ U) x a, D.res h (r x a) = r (D.res h x) (A.res h a)

abbrev regular (A : AlgSheaf X) : Bi A where
  D := A.ab
  l {U} a x := a * (x : A.R U)
  r {U} x a := (x : A.R U) * a
  la := fun {_} => add_mul
  al := fun {_} => mul_add
  ra := fun {_} => mul_add
  ar := fun {_} => add_mul
  lu := fun {_} => one_mul
  ru := fun {_} => mul_one
  ll := fun {_} => mul_assoc
  rr := fun {_} x a b => (mul_assoc x a b).symm
  lr := fun {_} => mul_assoc
  scal := fun {U} => A.central U
  ln := fun {_ _} h => map_mul (A.res h)
  rn := fun {_ _} h => map_mul (A.res h)

structure AlgAut (A : AlgSheaf X) where
  e : ∀ U, A.R U ≃+* A.R U
  nat : ∀ {U V : X.Opens} (h : V ≤ U) a, A.res h (e U a) = e V (A.res h a)
  fix : ∀ U c, e U (A.base U c) = A.base U c

variable {A : AlgSheaf X}

def identity (A : AlgSheaf X) : AlgAut A where
  e _ := RingEquiv.refl _
  nat := by intros; rfl
  fix := by intros; rfl

def compose (α β : AlgAut A) : AlgAut A where
  e U := (β.e U).trans (α.e U)
  nat := by intros; simp only [RingEquiv.trans_apply, α.nat, β.nat]
  fix := by intros; simp only [RingEquiv.trans_apply, β.fix, α.fix]

abbrev twist (M : Bi A) (α : AlgAut A) : Bi A where
  D := M.D
  l := M.l
  r {U} x a := M.r x (α.e U a)
  la := M.la
  al := M.al
  ra := by intros; rw [map_add, M.ra]
  ar := fun {_} x y a => M.ar x y (α.e _ a)
  lu := M.lu
  ru := by intros; rw [map_one, M.ru]
  ll := M.ll
  rr := by intros; rw [map_mul, M.rr]
  lr := fun {_} a x b => M.lr a x (α.e _ b)
  scal := by intros; rw [α.fix, M.scal]
  ln := M.ln
  rn := by intros; rw [M.rn, α.nat]

/-- Morphisms of abelian sheaves on the open W. -/
structure LocalMap (W : X.Opens) (D E : AbSheaf X) where
  f : ∀ U, U ≤ W → D.S U → E.S U
  add : ∀ U h x y, f U h (x + y) = f U h x + f U h y
  nat : ∀ {U V : X.Opens} (h : U ≤ W) (i : V ≤ U) x,
    E.res i (f U h x) = f V (i.trans h) (D.res i x)

structure Balanced (W : X.Opens) (M N : Bi A) (D : AbSheaf X) where
  b : ∀ U, U ≤ W → M.D.S U → N.D.S U → D.S U
  add₁ : ∀ U h x y z, b U h (x + y) z = b U h x z + b U h y z
  add₂ : ∀ U h x y z, b U h x (y + z) = b U h x y + b U h x z
  bal : ∀ U h x a y, b U h (M.r x a) y = b U h x (N.l a y)
  nat : ∀ {U V : X.Opens} (h : U ≤ W) (i : V ≤ U) x y,
    D.res i (b U h x y) = b V (i.trans h) (M.D.res i x) (N.D.res i y)

/-- A presentation of P as the relative tensor product sheaf M ⊗_A N. -/
structure Tensor (M N P : Bi A) where
  t : ∀ {U}, M.D.S U → N.D.S U → P.D.S U
  add₁ : ∀ {U} (x y : M.D.S U) z, t (x + y) z = t x z + t y z
  add₂ : ∀ {U} (x : M.D.S U) y z, t x (y + z) = t x y + t x z
  bal : ∀ {U} (x : M.D.S U) a y, t (M.r x a) y = t x (N.l a y)
  nat : ∀ {U V : X.Opens} (i : V ≤ U) x y,
    P.D.res i (t x y) = t (M.D.res i x) (N.D.res i y)
  left : ∀ {U} (a : A.R U) x y, t (M.l a x) y = P.l a (t x y)
  right : ∀ {U} (x : M.D.S U) y a, t x (N.r y a) = P.r (t x y) a
  lift : ∀ {W D} (b : Balanced W M N D), ∃ f : LocalMap W P.D D,
    ∀ U h x y, f.f U h (t x y) = b.b U h x y
  detect : ∀ {W D} (f g : LocalMap W P.D D),
    (∀ U h x y, f.f U h (t x y) = g.f U h (t x y)) →
    ∀ U h z, f.f U h z = g.f U h z

def InvertibleBi (M : Bi A) : Prop :=
  ∃ K : Bi A, Nonempty (Tensor K M (regular A)) ∧ Nonempty (Tensor M K (regular A))

structure LeftIso (M N : Bi A) where
  e : ∀ U, M.D.S U ≃+ N.D.S U
  nat : ∀ {U V : X.Opens} (i : V ≤ U) x, N.D.res i (e U x) = e V (M.D.res i x)
  lin : ∀ {U} (a : A.R U) x, e U (M.l a x) = N.l a (e U x)

def isoClass (M : Bi A) : Set (Bi A) :=
  {N | ∃ f : LeftIso M N, ∀ U (x : M.D.S U) a, f.e U (M.r x a) = N.r (f.e U x) a}

def Pic (A : AlgSheaf X) : Set (Set (Bi A)) :=
  {c | ∃ M : Bi A, InvertibleBi M ∧ isoClass M = c}

def leftClass (M : Bi A) : Set (Bi A) := {N | Nonempty (LeftIso M N)}

def innerBy (u : (A.R ⊤)ˣ) (α : AlgAut A) : Prop :=
  ∀ U (a : A.R U), α.e U a * A.res (le_top : U ≤ ⊤) (u : A.R ⊤) =
    A.res (le_top : U ≤ ⊤) (u : A.R ⊤) * a

def twistClass (α : AlgAut A) := isoClass (twist (regular A) α)

/-- Forgetting the right action on an isomorphism class. The codomain uses
left isomorphism classes represented by bimodules. -/
def forgetLeft (c : Set (Bi A)) : Set (Bi A) :=
  {N | ∃ M ∈ c, Nonempty (LeftIso M N)}

def centralUnits (A : AlgSheaf X) : Set (A.R ⊤)ˣ :=
  {u | ∀ U (a : A.R U), A.res (le_top : U ≤ ⊤) (u : A.R ⊤) * a =
    a * A.res (le_top : U ≤ ⊤) (u : A.R ⊤)}

/-- The first three maps are inclusion, conjugation and right twist. Exactness
at Pic is the fibre formula at the regular module. More generally, every
nonempty fibre is parametrized by automorphisms modulo global inner ones. -/
theorem main :
    ∀ (X : Scheme.{0}) (A : AlgSheaf X),
    (∃ conj : (A.R ⊤)ˣ → AlgAut A,
      (∀ u, innerBy u (conj u)) ∧
      (∀ u v, conj (u * v) = compose (conj u) (conj v)) ∧
      {u | conj u = identity A} = centralUnits A ∧
      Set.range conj = {α | twistClass α = isoClass (regular A)}) ∧
    (∀ α : AlgAut A, twistClass α ∈ Pic A) ∧
    (∀ α β : AlgAut A, Nonempty (Tensor (twist (regular A) α) (twist (regular A) β)
      (twist (regular A) (compose α β)))) ∧
    Set.range (twistClass (A := A)) =
      {c ∈ Pic A | forgetLeft c = leftClass (regular A)} ∧
    (∀ M : Bi A, InvertibleBi M →
      (∀ α : AlgAut A, Nonempty (Tensor M (twist (regular A) α) (twist M α))) ∧
      Set.range (fun α : AlgAut A => isoClass (twist M α)) =
        {c ∈ Pic A | forgetLeft c = leftClass M} ∧
      (∀ α β : AlgAut A, isoClass (twist M α) = isoClass (twist M β) ↔
        ∃ u : (A.R ⊤)ˣ, ∀ U (a : A.R U),
          α.e U a * A.res le_top (u : A.R ⊤) = A.res le_top (u : A.R ⊤) * β.e U a)) := by
  sorry

end OMA.S_mo_501818_c2
