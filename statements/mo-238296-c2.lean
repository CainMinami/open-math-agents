-- corrects: mo-238296
import Mathlib

/-!
An explicit answer to https://mathoverflow.net/questions/238296
Stefan Schwede, Global algebraic K-theory, https://doi.org/10.1112/topo.12241
Take the nerve of his injection operad of chaotic categories. An n-simplex
is precisely a list of n+1 objects since each connecting arrow is unique.
We spell out presheaves on the simplex category using finite ordinals.
-/
namespace OMA.S_mo_238296_c2

abbrev V (n : ℕ) := Fin (n+1)

structure Space where
  obj : ℕ → Type
  res : {m n : ℕ} → (V m →o V n) → obj n → obj m
  identity : ∀ n (x : obj n), res (OrderHom.id) x = x
  compose : ∀ {l m n} (g : V l →o V m) (f : V m →o V n) (x : obj n),
    res g (res f x) = res (f.comp g) x

def cylinder (X : Space) : Space where
  obj n := X.obj n × (V n →o V 1)
  res f z := (X.res f z.1, z.2.comp f)
  identity n z := Prod.ext (X.identity n z.1) rfl
  compose g f z := Prod.ext (X.compose g f z.1) rfl

structure MapS (X Y : Space) where
  app : ∀ n, X.obj n → Y.obj n
  natural : ∀ {m n} (f : V m →o V n) (x : X.obj n),
    Y.res f (app n x) = app m (X.res f x)

/-- A simplicial homotopy from the identity to the constant at a vertex. -/
def ContractibleS (X : Space) : Prop :=
  ∃ (v : X.obj 0) (H : MapS (cylinder X) X), ∀ n (x : X.obj n),
    H.app n (x, OrderHom.const _ 0) = x ∧
    H.app n (x, OrderHom.const _ 1) = X.res (OrderHom.const _ 0) v

/-- Indexed substitution, with canonical bijections for iterated sums. -/
structure DataS where
  carrier : Type → Space
  one : ∀ n, (carrier Unit).obj n
  act : ∀ {I K : Type}, (K ≃ I) → MapS (carrier I) (carrier K)
  sub : ∀ {I : Type} {J : I → Type} {n}, (carrier I).obj n →
    (∀ i, (carrier (J i)).obj n) → (carrier (Sigma J)).obj n

def reindex {I L : Type} {J : I → Type} {M : L → Type}
    (f : L ≃ I) (g : ∀ l, M l ≃ J (f l)) : Sigma M ≃ Sigma J :=
  Equiv.sigmaCongr f g

/-- Laws in all arities, hence in particular on the finite sets.
Naturality of sub makes it a morphism out of the degreewise product. -/
structure OperadLaws (P : DataS) : Prop where
  one_nat : ∀ {m n} (f : V m →o V n), (P.carrier Unit).res f (P.one n) = P.one m
  sub_nat : ∀ {I : Type} {J : I → Type} {m n} (f : V m →o V n)
    (a : (P.carrier I).obj n) (b : ∀ i, (P.carrier (J i)).obj n),
    (P.carrier (Sigma J)).res f (P.sub a b) =
      P.sub (J := J) ((P.carrier I).res f a) (fun i => (P.carrier (J i)).res f (b i))
  act_id : ∀ {I n} (a : (P.carrier I).obj n), (P.act (Equiv.refl I)).app n a = a
  act_comp : ∀ {I K L n} (f : K ≃ I) (g : L ≃ K) (a : (P.carrier I).obj n),
    (P.act g).app n ((P.act f).app n a) = (P.act (g.trans f)).app n a
  left : ∀ {I n} (a : (P.carrier I).obj n),
    P.sub (J := fun _ : Unit => I) (P.one n) (fun _ => a) =
      (P.act (show (Σ _ : Unit, I) ≃ I from
        ⟨Sigma.snd, fun i => ⟨(),i⟩, by rintro ⟨⟨⟩,i⟩; rfl, fun _ => rfl⟩)).app n a
  right : ∀ {I n} (a : (P.carrier I).obj n),
    P.sub (J := fun _ => Unit) a (fun _ => P.one n) =
      (P.act (show (Σ _ : I, Unit) ≃ I from
        ⟨Sigma.fst, fun i => ⟨i,()⟩, by rintro ⟨i,⟨⟩⟩; rfl, fun _ => rfl⟩)).app n a
  assoc : ∀ {I : Type} {J : I → Type} {K : Sigma J → Type} {n}
    (a : (P.carrier I).obj n) (b : ∀ i, (P.carrier (J i)).obj n)
    (c : ∀ s, (P.carrier (K s)).obj n),
    P.sub (J := K) (P.sub (J := J) a b) c =
      (P.act (show Sigma K ≃ (Σ i, Σ j : J i, K ⟨i,j⟩) from
        ⟨fun s => ⟨s.1.1,s.1.2,s.2⟩, fun s => ⟨⟨s.1,s.2.1⟩,s.2.2⟩,
          fun _ => rfl, fun _ => rfl⟩)).app n
        (P.sub (J := fun i => Σ j : J i, K ⟨i,j⟩) a
          (fun i => P.sub (J := fun j => K ⟨i,j⟩) (b i) (fun j => c ⟨i,j⟩)))
  equivariant : ∀ {I L : Type} {J : I → Type} {M : L → Type} {n}
    (f : L ≃ I) (g : ∀ l, M l ≃ J (f l))
    (a : (P.carrier I).obj n) (b : ∀ i, (P.carrier (J i)).obj n),
    P.sub (J := M) ((P.act f).app n a) (fun l => (P.act (g l)).app n (b (f l))) =
      (P.act (reindex (J := J) (M := M) f g)).app n (P.sub (J := J) a b)

def EInfinity (P : DataS) : Prop :=
  OperadLaws P ∧ ∀ (I : Type) [Finite I], ContractibleS (P.carrier I) ∧
    ∀ n (x : (P.carrier I).obj n) (f : Equiv.Perm I),
      (P.act f).app n x = x → f = Equiv.refl I

abbrev Op (I : Type) := (I × ℕ) ↪ ℕ
def unit : Op Unit := ⟨Prod.snd, fun _ _ h => Prod.ext (Subsingleton.elim ..) h⟩
def comp {I : Type} {J : I → Type} (a : Op I) (b : (i : I) → Op (J i)) : Op (Sigma J) :=
  ⟨fun x => a (x.1.1, b x.1.1 (x.1.2,x.2)), by
    rintro ⟨⟨i,j⟩,u⟩ ⟨⟨k,l⟩,v⟩ h
    change a (i,b i (j,u)) = a (k,b k (l,v)) at h
    obtain ⟨r,s⟩ := Prod.mk.inj (a.injective h)
    subst k
    obtain ⟨r,s⟩ := Prod.mk.inj ((b i).injective s)
    subst_vars
    rfl⟩
def relabel {I K : Type} (f : K ≃ I) (a : Op I) : Op K :=
  ⟨fun x => a (f x.1,x.2), fun x y h =>
    let e : (f x.1,x.2) = (f y.1,y.2) := a.injective h
    Prod.ext (f.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2⟩

def nerve (I : Type) : Space where
  obj n := V n → Op I
  res f x := x ∘ f
  identity _ _ := rfl
  compose _ _ _ := rfl

def injection : DataS where
  carrier := nerve
  one _ _ := unit
  act f := { app := fun _ x t => relabel f (x t), natural := fun _ _ => rfl }
  sub a b t := comp (a t) (fun i => b i t)

theorem main : EInfinity injection := by sorry
end OMA.S_mo_238296_c2
