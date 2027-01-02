import OMAReductions.R_mo_281303_R1

-- Credit: @Qwert-ly

noncomputable section
namespace Kunneth281303

open CategoryTheory OMA.R_mo_281303_R1
open scoped TensorProduct
open Module (finrank)
open LinearMap (range ker)

abbrev Mod (R : Type) [Ring R] := ModuleCat.{0} R

structure Seq (R : Type) [Ring R] where
  X : ℕ → Mod R
  d : ∀ i, X (i+1) →ₗ[R] X i
  sq : ∀ i x, d i (d (i+1) x) = 0

structure Grid (R : Type) [Ring R] where
  X : ℕ → ℕ → Mod R
  v : ∀ i j, X i (j+1) →ₗ[R] X i j
  h : ∀ i j, X (i+1) j →ₗ[R] X i j
  vv : ∀ i j x, v i j (v i (j+1) x) = 0
  hh : ∀ i j x, h i j (h (i+1) j x) = 0
  vh : ∀ i j x, v i j (h i (j+1) x) = h i j (v (i+1) j x)

namespace Grid
variable {R : Type} [Ring R] (G : Grid R)

-- T n i contains n summands, beginning in column i.
def T : ℕ → ℕ → Mod R
  | 0, _ => ModuleCat.of R PUnit
  | n+1, i => ModuleCat.of R (G.X i n × T n (i+1))

def D : ∀ n i, G.T (n+1) i →ₗ[R] G.T n i
  | 0, _ => 0
  | n+1, i =>
    let a := G.v i n
    let b := (G.h i n).comp (LinearMap.fst R (G.X (i+1) n) (G.T n (i+2)))
    let c := D n (i+1)
    (a.coprod b).prod ((-c).comp (LinearMap.snd R (G.X i (n+1)) (G.T (n+1) (i+1))))

lemma D_pair (n i : ℕ) (x : G.X i (n+1)) (y : G.T (n+1) (i+1)) :
    G.D (n+1) i (x,y) = (G.v i n x + G.h i n y.1, -G.D n (i+1) y) := rfl

lemma DD (n i : ℕ) (x : G.T (n+2) i) : G.D n i (G.D (n+1) i x) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,c⟩ := x
    apply Prod.ext
    · change G.v i n (G.v i (n+1) a + G.h i (n+1) b) +
        G.h i n (-(G.v (i+1) n b + G.h (i+1) n c.1)) = 0
      rw [map_add, G.vv, G.vh, map_neg, map_add, G.hh, add_zero, zero_add, add_neg_cancel]
    · change -G.D n (i+1) (-(G.D (n+1) (i+1) (b,c))) = 0
      rw [map_neg, neg_neg]
      exact ih (i+1) (b,c)

def total : Seq R where
  X n := G.T (n+1) 0
  d n := G.D (n+1) 0
  sq n := G.DD (n+1) 0

lemma finiteT (hf : ∀ i j, Module.Finite R (G.X i j)) (n i : ℕ) :
    Module.Finite R (G.T n i) := by
  induction n generalizing i with
  | zero => change Module.Finite R PUnit; infer_instance
  | succ n ih =>
    have := hf i n
    have := ih (i+1)
    change Module.Finite R (G.X i n × G.T n (i+1))
    infer_instance

lemma projT (hp : ∀ i j, Module.Projective R (G.X i j)) (n i : ℕ) :
    Module.Projective R (G.T n i) := by
  induction n generalizing i with
  | zero =>
    change Module.Projective R PUnit
    apply Module.Projective.of_lifting_property''
    intro f _
    exact ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    have := hp i n
    have := ih (i+1)
    change Module.Projective R (G.X i n × G.T n (i+1))
    infer_instance
end Grid

variable {k : Type} [Field k]

section Rank
variable {U V W Z : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

def rk (f : U →ₗ[k] V) := finrank k (range f)

lemma rk_zero : rk (0 : U →ₗ[k] V) = 0 := by
  rw [rk, LinearMap.range_zero, finrank_bot]

lemma rk_id : rk (LinearMap.id : U →ₗ[k] U) = finrank k U := by
  rw [rk, LinearMap.range_id, finrank_top]

lemma rk_surj (f : U →ₗ[k] V) (hf : Function.Surjective f) : rk f = finrank k V := by
  rw [rk, LinearMap.range_eq_top.mpr hf, finrank_top]

lemma rk_comp (g : V →ₗ[k] W) (f : U →ₗ[k] V) (hf : Function.Surjective f) :
    rk (g.comp f) = rk g := by
  unfold rk
  rw [LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr hf)]

lemma rk_tensor (f : U →ₗ[k] V) (g : W →ₗ[k] Z) :
    rk (TensorProduct.map f g) = rk f * rk g := by
  let a := TensorProduct.map (range f).subtype (range g).subtype
  have ha : Function.Injective a :=
    TensorProduct.map_injective_of_flat_flat _ _ (range f).injective_subtype
      (range g).injective_subtype
  have e : TensorProduct.map f g =
      a.comp (TensorProduct.map f.rangeRestrict g.rangeRestrict) := by
    apply TensorProduct.ext'
    intro x y
    rfl
  rw [e, rk_comp _ _ (TensorProduct.map_surjective f.surjective_rangeRestrict
    g.surjective_rangeRestrict), rk, LinearMap.finrank_range_of_inj ha,
    Module.finrank_tensorProduct]
  rfl

lemma count_map [Module.Finite k U] (D : Submodule k U) (f : U →ₗ[k] V) :
    finrank k D = finrank k (D.map f) + finrank k (D ⊓ ker f : Submodule k U) := by
  have h := (f.domRestrict D).finrank_range_add_finrank_ker
  have e := ((ker (f.domRestrict D)).equivMapOfInjective D.subtype D.injective_subtype).finrank_eq
  have a : (ker (f.domRestrict D)).map D.subtype = D ⊓ ker f := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_comm]
  rw [a] at e
  rw [LinearMap.range_domRestrict, e] at h
  exact h.symm

-- A partial inverse contracts the two-term summand supported on the image.
lemma split_map (f : U →ₗ[k] V) : ∃ g : V →ₗ[k] U, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := LinearMap.exists_extend s
  refine ⟨g, fun x => ?_⟩
  have e : g (f x) = s (f.rangeRestrict x) := DFunLike.congr_fun hg (f.rangeRestrict x)
  rw [e]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))

end Rank

section Block
variable {A B U V W P Q : Type}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup P] [Module k P]
  [AddCommGroup Q] [Module k Q]

lemma tensor_swap (f : B →ₗ[k] A) (g : V →ₗ[k] W) (x : B ⊗[k] V) :
    g.lTensor A (f.rTensor V x) = f.rTensor W (g.lTensor B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul => rfl
  | add _ _ h j => rw [map_add, map_add, map_add, map_add, h, j]

lemma split_cycle (f : B →ₗ[k] A) (g : V →ₗ[k] W) (x : B ⊗[k] V)
    (h : g.lTensor A (f.rTensor V x) = 0) :
    ∃ z : B ⊗[k] V, g.lTensor B z = 0 ∧ f.rTensor V z = f.rTensor V x := by
  obtain ⟨s,hs⟩ := split_map f
  refine ⟨s.rTensor V (f.rTensor V x), by rw [tensor_swap, h, map_zero], ?_⟩
  clear h
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact congrArg (fun w => w ⊗ₜ[k] v) (hs u)
  | add _ _ h j => rw [map_add, map_add, map_add, h, j]

-- After projecting to the shorter diagonal, the remaining rank is the
-- vertical boundary rank plus the horizontal rank on vertical homology.
lemma block_rank [Module.Finite k A] [Module.Finite k V] [Module.Finite k Q]
    (f : B →ₗ[k] A) (a : U →ₗ[k] V) (g : V →ₗ[k] W) (ag : ∀ u, g (a u) = 0)
    (c : ((B ⊗[k] V) × P) →ₗ[k] Q)
    (d : ((A ⊗[k] U) × ((B ⊗[k] V) × P)) →ₗ[k] ((A ⊗[k] V) × Q))
    (hd : ∀ u x p, d (u,x,p) = (a.lTensor A u + f.rTensor V x, -c (x,p)))
    (up : ∀ x p, c (x,p) = 0 → g.lTensor A (f.rTensor V x) = 0)
    (down : ∀ x, g.lTensor B x = 0 → c (x,0) = 0)
    (b : ℕ) (hb : finrank k V = rk a + rk g + b) :
    rk d = rk c + finrank k A * rk a + rk f * b := by
  let I := LinearMap.inl k (A ⊗[k] V) Q
  let J := LinearMap.snd k (A ⊗[k] V) Q
  let S := (range d).comap I
  have dim := span_count I J LinearMap.inl_injective (LinearMap.range_inl _ _ _) (range d)
  have proj : (range d).map J = range c := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨u,x,p⟩, rfl⟩, rfl⟩
      rw [hd]
      exact ⟨-(x,p), map_neg c _⟩
    · rintro ⟨⟨x,p⟩,rfl⟩
      refine ⟨d (0,-x,-p), ⟨_,rfl⟩, ?_⟩
      rw [hd]
      change -c (-(x,p)) = c (x,p)
      rw [map_neg, neg_neg]
  rw [proj] at dim
  let q := (range a).mkQ
  let t := (ker g).subtype
  have eq : ker (q.lTensor A) = range (a.lTensor A) :=
    (Module.Flat.lTensor_exact A a.exact_map_mkQ_range).linearMap_ker_eq
  have inc : ker (q.lTensor A) ≤ S := by
    rw [eq]
    rintro _ ⟨u,rfl⟩
    refine ⟨(u,0,0), ?_⟩
    rw [hd, map_zero, add_zero]
    change (a.lTensor A u, -c 0) = (a.lTensor A u, (0 : Q))
    rw [map_zero, neg_zero]
  have comp (z : B ⊗[k] ker g) :
      q.lTensor A (f.rTensor V (t.lTensor B z)) = TensorProduct.map f (q.comp t) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul => rfl
    | add _ _ h j => rw [map_add, map_add, map_add, map_add, h, j]
  have cyc := Module.Flat.lTensor_exact B g.exact_subtype_ker_map
  have im : S.map (q.lTensor A) = range (TensorProduct.map f (q.comp t)) := by
    ext y
    constructor
    · rintro ⟨w, ⟨⟨u,x,p⟩, hw⟩, rfl⟩
      rw [hd] at hw
      have e : a.lTensor A u + f.rTensor V x = w := congrArg Prod.fst hw
      have zc : -c (x,p) = 0 := congrArg Prod.snd hw
      obtain ⟨z,hz,hx⟩ := split_cycle f g x (up x p (neg_eq_zero.mp zc))
      obtain ⟨l,hl⟩ := (cyc z).mp hz
      have h0 : q.lTensor A (a.lTensor A u) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [eq]
        exact ⟨u,rfl⟩
      refine ⟨l, ?_⟩
      change t.lTensor B l = z at hl
      rw [← comp, hl, hx, ← e, map_add, h0, zero_add]
    · rintro ⟨l,rfl⟩
      let x := t.lTensor B l
      refine ⟨f.rTensor V x, ⟨(0,x,0), ?_⟩, comp l⟩
      rw [hd, map_zero, zero_add, down x ((cyc x).mpr ⟨l,rfl⟩), neg_zero]
      rfl
  have hS := count_map S (q.lTensor A)
  rw [im, inf_eq_right.mpr inc, eq] at hS
  have le : range a ≤ ker g := by rintro _ ⟨u,rfl⟩; exact ag u
  have hq := count_map (ker g) q
  have kerq : ker q = range a := Submodule.ker_mkQ _
  rw [kerq, inf_eq_right.mpr le, ← LinearMap.range_domRestrict] at hq
  change finrank k (ker g) = rk (q.comp t) + rk a at hq
  have hn : rk g + finrank k (ker g) = finrank k V := g.finrank_range_add_finrank_ker
  have he : rk (q.comp t) = b := by omega
  change finrank k S = rk (TensorProduct.map f (q.comp t)) +
    rk (TensorProduct.map (LinearMap.id : A →ₗ[k] A) a) at hS
  rw [rk_tensor, rk_tensor, rk_id, he] at hS
  change rk d = finrank k S + rk c at dim
  omega
end Block

namespace Seq
variable (X Y : Seq k)

def prev : ∀ n, X.X n →ₗ[k] X.X (n-1)
  | 0 => 0
  | n+1 => X.d n

def Fits (f : ℕ → ℕ) (n : ℕ) : Prop :=
  finrank k (X.X n) = rk (X.d n) + rk (X.prev n) + f n

def grid : Grid k where
  X i j := ModuleCat.of k (X.X i ⊗[k] Y.X j)
  v i j := (Y.d j).lTensor (X.X i)
  h i j := (X.d i).rTensor (Y.X j)
  vv i j x := by
    change (Y.d j).lTensor (X.X i) ((Y.d (j+1)).lTensor (X.X i) x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => change a ⊗ₜ[k] Y.d j (Y.d (j+1) b) = 0; rw [Y.sq, TensorProduct.tmul_zero]
    | add _ _ h j => rw [map_add, map_add, h, j, add_zero]
  hh i j x := by
    change (X.d i).rTensor (Y.X j) ((X.d (i+1)).rTensor (Y.X j) x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => change X.d i (X.d (i+1) a) ⊗ₜ[k] b = 0; rw [X.sq, TensorProduct.zero_tmul]
    | add _ _ h j => rw [map_add, map_add, h, j, add_zero]
  vh i j x := tensor_swap (X.d i) (Y.d j) x

def Fin (Z : Seq k) := ∀ i, Module.Finite k (Z.X i)

lemma finite_grid (hx : X.Fin) (hy : Y.Fin) (n i : ℕ) :
    Module.Finite k ((X.grid Y).T n i) := by
  apply Grid.finiteT
  intro a b
  have := hx a
  have := hy b
  change Module.Finite k (X.X a ⊗[k] Y.X b)
  infer_instance

lemma step_rank (hx : X.Fin) (hy : Y.Fin) {g : ℕ → ℕ} (n i : ℕ) (h : Y.Fits g n) :
    rk ((X.grid Y).D (n+1) i) = rk ((X.grid Y).D n (i+1)) +
      finrank k (X.X i) * rk (Y.d n) + rk (X.d i) * g n := by
  have := hx i
  have := hy n
  have := X.finite_grid Y hx hy n (i+1)
  refine block_rank (P := (X.grid Y).T n (i+2)) (Q := (X.grid Y).T n (i+1)) (X.d i) (Y.d n) (Y.prev n)
    ?_ ((X.grid Y).D n (i+1)) ((X.grid Y).D (n+1) i) (fun _ _ _ => rfl) ?_ ?_ _ h
  · cases n with
    | zero => exact fun _ => rfl
    | succ n => exact Y.sq n
  · cases n with
    | zero =>
      intro x _ _
      rw [prev, LinearMap.lTensor_zero, LinearMap.zero_apply]
    | succ n =>
      intro x p hc
      let G := X.grid Y
      have e : G.v (i+1) n x + G.h (i+1) n p.1 = 0 := congrArg Prod.fst hc
      have z := congrArg (G.h i n) e
      rw [map_add, G.hh, add_zero, map_zero] at z
      exact (G.vh i n x).trans z
  · cases n with
    | zero => exact fun _ _ => rfl
    | succ n =>
      intro x ex
      let G := X.grid Y
      change G.v (i+1) n x = 0 at ex
      change G.D (n+1) (i+1) (x,0) = 0
      apply Prod.ext
      · change G.v (i+1) n x + G.h (i+1) n 0 = 0
        rw [ex, map_zero, add_zero]
      · change -G.D n (i+2) 0 = 0
        rw [map_zero, neg_zero]

def conv (f g : ℕ → ℕ) (i n : ℕ) := ∑ j ∈ Finset.range (n+1), f (i+j) * g (n-j)

lemma conv_succ (f g : ℕ → ℕ) (i n : ℕ) :
    conv f g i (n+1) = conv f g (i+1) n + f i * g (n+1) := by
  unfold conv
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show n+1-(j+1) = n-j by omega, show i+(j+1) = i+1+j by omega]

lemma diag_dim (hx : X.Fin) (hy : Y.Fin) (n i : ℕ) :
    finrank k ((X.grid Y).T (n+1) i) =
      finrank k (X.X i) * finrank k (Y.X n) + finrank k ((X.grid Y).T n (i+1)) := by
  have := hx i
  have := hy n
  have := X.finite_grid Y hx hy n (i+1)
  change finrank k ((X.X i ⊗[k] Y.X n) × (X.grid Y).T n (i+1)) = _
  rw [Module.finrank_prod, Module.finrank_tensorProduct]

lemma diagonal (hx : X.Fin) (hy : Y.Fin) (f g : ℕ → ℕ) (n i : ℕ)
    (fx : ∀ a ≤ i+n, X.Fits f a) (fy : ∀ a ≤ n, Y.Fits g a) :
    finrank k ((X.grid Y).T (n+1) i) =
      rk ((X.grid Y).D (n+1) i) + rk ((X.grid Y).D n i) +
        conv f g i n + rk (X.prev i) * g n := by
  induction n generalizing i with
  | zero =>
    have x := fx i (by omega)
    have y := fy 0 le_rfl
    unfold Fits at x y
    rw [prev, rk_zero, add_zero] at y
    have z (j : ℕ) : rk ((X.grid Y).D 0 j) = 0 := rk_zero
    have w : finrank k ((X.grid Y).T 0 (i+1)) = 0 :=
      show finrank k PUnit = 0 from Module.finrank_zero_of_subsingleton
    rw [diag_dim X Y hx hy, step_rank X Y hx hy _ _ (fy 0 le_rfl), z, z, w,
      show conv f g i 0 = f i * g 0 by simp [conv], x, y]
    ring
  | succ n ih =>
    have a := ih (i+1) (fun j hj => fx j (by omega)) (fun j hj => fy j (by omega))
    rw [prev] at a
    have x := fx i (by omega)
    have y := fy (n+1) le_rfl
    unfold Fits at x y
    rw [prev] at y
    rw [diag_dim X Y hx hy, a, step_rank X Y hx hy (n+1) i (fy _ le_rfl),
      step_rank X Y hx hy n i (fy _ (by omega)), conv_succ, x, y]
    ring

lemma kunneth (hx : X.Fin) (hy : Y.Fin) (f g : ℕ → ℕ) (n : ℕ)
    (fx : ∀ a ≤ n, X.Fits f a) (fy : ∀ a ≤ n, Y.Fits g a) :
    (X.grid Y).total.Fits
      (fun m => ∑ j ∈ Finset.range (m+1), f j * g (m-j)) n := by
  have h := X.diagonal Y hx hy f g n 0 (by simpa using fx) fy
  rw [prev, rk_zero, zero_mul, add_zero] at h
  simp only [conv, zero_add] at h
  cases n with
  | zero =>
    unfold Fits
    rw [prev, rk_zero]
    rw [show rk ((X.grid Y).D 0 0) = 0 from rk_zero] at h
    exact h
  | succ n => exact h

end Seq

section Scalars
variable (k) {R : Type} [Ring R] [Algebra k R]

abbrev vec (U : Mod R) : Mod k :=
  letI := Module.compHom U (algebraMap k R)
  ModuleCat.of k U

def res {U V : Mod R} (f : U →ₗ[R] V) : vec k U →ₗ[k] vec k V where
  toFun := f
  map_add' := map_add f
  map_smul' a x := map_smul f (algebraMap k R a) x

lemma vec_fin [Module.Finite k R] (U : Mod R) (h : Module.Finite R U) :
    Module.Finite k (vec k U) := by
  let := Module.compHom U (algebraMap k R)
  have := IsScalarTower.restrictScalars k R U
  exact Module.Finite.trans R U

abbrev pair (U V : Mod R) := ModuleCat.of R (U × V)

structure View (R : Type) [Ring R] [Algebra k R] where
  F : Mod R → Mod k
  q : ∀ U, vec k U →ₗ[k] F U
  onto : ∀ U, Function.Surjective (q U)
  image : ∀ {U V : Mod R} (f : U →ₗ[R] V),
    (ker (q U)).map (res k f) ≤ ker (q V) ∧
    (Function.Surjective f → (ker (q U)).map (res k f) = ker (q V))

def raw : View k R where
  F := vec k
  q _ := LinearMap.id
  onto _ := Function.surjective_id
  image := by
    intro U V f
    simp

variable {k}
namespace View
variable (M : View k R) {U V W : Mod R}

lemma factor (f : U →ₗ[R] V) :
    ∃ j : M.F U →ₗ[k] M.F V, ∀ x, j (M.q U x) = M.q V (f x) := by
  apply through_range (M.q U) ((M.q V).comp (res k f)) (M.onto U)
  exact fun x hx => (M.image f).1 ⟨x,hx,rfl⟩

def map (f : U →ₗ[R] V) := (M.factor f).choose

lemma on_q (f : U →ₗ[R] V) (x : U) : M.map f (M.q U x) = M.q V (f x) :=
  (M.factor f).choose_spec x

lemma finite [Module.Finite k R] (h : Module.Finite R U) : Module.Finite k (M.F U) := by
  have := vec_fin k U h
  exact Module.Finite.of_surjective (M.q U) (M.onto U)

lemma surj (f : U →ₗ[R] V) (h : Function.Surjective f) : Function.Surjective (M.map f) := by
  intro z
  obtain ⟨y,rfl⟩ := M.onto V z
  obtain ⟨x,rfl⟩ := h y
  exact ⟨_,M.on_q f x⟩

lemma exact_map (f : U →ₗ[R] V) (g : V →ₗ[R] W) (h : Function.Exact f g)
    (s : Function.Surjective g) : Function.Exact (M.map f) (M.map g) := by
  intro z
  obtain ⟨y,rfl⟩ := M.onto V z
  rw [M.on_q]
  constructor
  · intro hy
    have mem : g y ∈ ker (M.q W) := hy
    rw [← (M.image g).2 s] at mem
    obtain ⟨v,hv,e⟩ := mem
    change g v = g y at e
    obtain ⟨u,hu⟩ := (h (y-v)).mp (by rw [map_sub, e, sub_self])
    refine ⟨M.q U u, ?_⟩
    change M.q V v = 0 at hv
    rw [M.on_q, hu]
    exact (map_sub (M.q V) y v).trans (by rw [hv, sub_zero])
  · rintro ⟨t,ht⟩
    obtain ⟨x,rfl⟩ := M.onto U t
    rw [← M.on_q, ← ht, M.on_q, M.on_q, (h _).mpr ⟨x,rfl⟩, map_zero]

def push (S : Seq R) : Seq k where
  X i := M.F (S.X i)
  d i := M.map (S.d i)
  sq i x := by
    obtain ⟨y,rfl⟩ := M.onto _ x
    rw [M.on_q, M.on_q, S.sq, map_zero]

lemma pair_zero (x : U) (y : V) :
    M.q (pair U V) (x,y) = 0 ↔ M.q U x = 0 ∧ M.q V y = 0 := by
  constructor
  · intro h
    exact ⟨(M.on_q (U := pair U V) (V := U) (LinearMap.fst R U V) (x,y)).symm.trans
        (by rw [h, map_zero]),
      (M.on_q (U := pair U V) (V := V) (LinearMap.snd R U V) (x,y)).symm.trans
        (by rw [h, map_zero])⟩
  · rintro ⟨a,b⟩
    have e := M.on_q (U := U) (V := pair U V) (LinearMap.inl R U V) x
    have l := M.on_q (U := V) (V := pair U V) (LinearMap.inr R U V) y
    rw [a,map_zero] at e
    rw [b,map_zero] at l
    have z := map_add (M.q (pair U V)) (x,0) (0,y)
    change M.q (pair U V) (x+0,0+y) = M.q (pair U V) (x,0) + M.q (pair U V) (0,y) at z
    change 0 = M.q (pair U V) (x,0) at e
    change 0 = M.q (pair U V) (0,y) at l
    rw [add_zero, zero_add, ← e, ← l, add_zero] at z
    exact z

end View
end Scalars

section Comparison
variable {R : Type} [Ring R] [Algebra k R] {M : View k R}
  {G : Grid R} {H : Grid k}

structure Charts (M : View k R) (G : Grid R) (H : Grid k) where
  p : ∀ i j, vec k (G.X i j) →ₗ[k] H.X i j
  sur : ∀ i j, Function.Surjective (p i j)
  null : ∀ i j x, p i j x = 0 ↔ M.q (G.X i j) x = 0
  v : ∀ i j x, p i j (G.v i j x) = H.v i j (p i (j+1) x)
  h : ∀ i j x, p i j (G.h i j x) = H.h i j (p (i+1) j x)

namespace Charts
variable (C : Charts M G H)

def diag : ∀ n i, vec k (G.T n i) →ₗ[k] H.T n i
  | 0, _ => 0
  | n+1, i => (C.p i n).prodMap (diag n (i+1))

lemma diag_sur (n i : ℕ) : Function.Surjective (C.diag n i) := by
  induction n generalizing i with
  | zero => exact fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
  | succ n ih =>
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := C.sur i n x
    obtain ⟨b,rfl⟩ := ih (i+1) y
    exact ⟨(a,b),rfl⟩

lemma diag_null (n i : ℕ) (x : G.T n i) :
    C.diag n i x = 0 ↔ M.q (G.T n i) x = 0 := by
  induction n generalizing i with
  | zero =>
    have e : x = 0 := Subsingleton.elim (α := PUnit) _ _
    simp [e]
  | succ n ih =>
    obtain ⟨x,y⟩ := x
    change (C.p i n x, C.diag n (i+1) y) = ((0 : H.X i n), (0 : H.T n (i+1))) ↔
      M.q (pair (G.X i n) (G.T n (i+1))) (x,y) = 0
    rw [Prod.mk.injEq, C.null, ih, M.pair_zero]

lemma diag_D (n i : ℕ) (x : G.T (n+1) i) :
    C.diag n i (G.D n i x) = H.D n i (C.diag (n+1) i x) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,y⟩ := x
    change (C.p i n (G.v i n x + G.h i n y.1), C.diag n (i+1) (-G.D n (i+1) y)) =
      H.D (n+1) i (C.p i (n+1) x, C.diag (n+1) (i+1) y)
    exact congrArg₂ Prod.mk
      ((map_add (C.p i n) _ _).trans (congrArg₂ (· + ·) (C.v i n x) (C.h i n y.1)))
      ((map_neg (C.diag n (i+1)) _).trans (congrArg Neg.neg (ih (i+1) y)))

lemma iso (n i : ℕ) : ∃ e : M.F (G.T n i) ≃ₗ[k] H.T n i,
    ∀ x, e (M.q _ x) = C.diag n i x := by
  obtain ⟨f,hf⟩ := through_range (M.q _) (C.diag n i) (M.onto (G.T n i))
    (fun x hx => (C.diag_null n i x).mpr hx)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨y,rfl⟩ := M.onto _ x
    rw [hf] at hx
    exact (C.diag_null n i y).mp hx
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := C.diag_sur n i x
    exact ⟨_, hf y⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,hf⟩

include C in
lemma rank_D (n i : ℕ) : rk (M.map (G.D n i)) = rk (H.D n i) := by
  obtain ⟨e,he⟩ := C.iso n i
  have a : (range (M.map (G.D n i))).map e.toLinearMap = range (H.D n i) := by
    ext x
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      obtain ⟨y,rfl⟩ := M.onto _ z
      refine ⟨C.diag (n+1) i y, ?_⟩
      change _ = e _
      rw [M.on_q, he, C.diag_D]
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := C.diag_sur (n+1) i z
      refine ⟨_,⟨M.q _ y,rfl⟩,?_⟩
      change e _ = _
      rw [M.on_q, he, C.diag_D]
  unfold rk
  rw [← a]
  exact ((range (M.map (G.D n i))).equivMapOfInjective e.toLinearMap e.injective).finrank_eq

include C in
lemma transfer (f : ℕ → ℕ) (n : ℕ) (h : H.total.Fits f n) :
    (M.push G.total).Fits f n := by
  obtain ⟨e,_⟩ := C.iso (n+1) 0
  have a := C.rank_D (n+1) 0
  have b : rk ((M.push G.total).prev n) = rk (H.total.prev n) := by
    cases n with
    | zero => rw [Seq.prev, Seq.prev, rk_zero, rk_zero]
    | succ j => exact C.rank_D (j+1) 0
  unfold Seq.Fits at h ⊢
  rw [b]
  change finrank k (M.F (G.T (n+1) 0)) = rk (M.map (G.D (n+1) 0)) + _ + _
  rw [e.finrank_eq, a]
  exact h
end Charts
end Comparison

section External
variable {R S T : Type} [Ring R] [Ring S] [Ring T] [Algebra k R] [Algebra k S] [Algebra k T]
  (e : T ≃ₐ[k] R ⊗[k] S) {U U' : Mod R} {V V' : Mod S}

def act (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (U : Mod R) :
    R →ₐ[k] Module.End k (vec k U) := by
  let := Module.compHom U (algebraMap k R)
  have := IsScalarTower.restrictScalars k R U
  exact Algebra.lsmul k k U

def action (U : Mod R) (V : Mod S) :
    T →ₐ[k] Module.End k (vec k U ⊗[k] vec k V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := vec k U) (N := vec k V)).comp
    ((Algebra.TensorProduct.map (act k U) (act k V)).comp e.toAlgHom)

-- Keep the module bundled during instance search. Its T-action comes from e.
def box (U : Mod R) (V : Mod S) : Mod T :=
  letI := Module.compHom (vec k U ⊗[k] vec k V) (action e U V).toRingHom
  ModuleCat.of T (vec k U ⊗[k] vec k V)

def pureBox (x : U) (y : V) : box e U V := (x : vec k U) ⊗ₜ[k] (y : vec k V)

lemma box_smul (r : R) (s : S) (x : U) (y : V) :
    e.symm (r ⊗ₜ[k] s) • pureBox e x y = pureBox e (r • x) (s • y) := by
  let a := Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := vec k U) (N := vec k V)
  change a (Algebra.TensorProduct.map (act k U) (act k V) (e (e.symm (r ⊗ₜ[k] s))))
    ((x : vec k U) ⊗ₜ[k] (y : vec k V)) = _
  rw [e.apply_symm_apply]
  rfl

def unpack (U : Mod R) (V : Mod S) : vec k (box e U V) →ₗ[k] (vec k U ⊗[k] vec k V) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x := DFunLike.congr_fun ((action e U V).commutes a) x

lemma box_ind {motive : box e U V → Prop} (w : box e U V) (z : motive 0)
    (t : ∀ (x : U) (y : V), motive (pureBox e x y))
    (a : ∀ x y, motive x → motive y → motive (x+y)) : motive w :=
  TensorProduct.induction_on (M := vec k U) (N := vec k V) (R := k) (motive := motive) w z t a

-- Additivity and equivariance on pure tensors suffice for T-linearity.
def boxLift {W : Mod T} (f : box e U V →+ W)
    (hf : ∀ (r : R) (s : S) (x : U) (y : V),
      f (pureBox e (r • x) (s • y)) = e.symm (r ⊗ₜ[k] s) • f (pureBox e x y)) :
    box e U V →ₗ[T] W where
  toFun := f
  map_add' := map_add f
  map_smul' r w := by
    change f (r • w : box e U V) = r • (f w : W)
    obtain ⟨r,rfl⟩ := e.symm.surjective r
    induction r using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_smul, map_zero, zero_smul]
    | add _ _ h j => rw [map_add, add_smul, map_add, h, j, add_smul]
    | tmul r s =>
      induction w using box_ind e with
      | z => rw [smul_zero, map_zero, smul_zero]
      | t x y => rw [box_smul]; exact hf r s x y
      | a _ _ h j => rw [smul_add, map_add, h, j, map_add, smul_add]

def boxMap (f : U →ₗ[R] U') (g : V →ₗ[S] V') : box e U V →ₗ[T] box e U' V' :=
  boxLift e (U := U) (V := V) (W := box e U' V')
    (TensorProduct.map (res k f) (res k g)).toAddMonoidHom
    (by
      intro r s x y
      change pureBox e (f (r • x)) (g (s • y)) = e.symm (r ⊗ₜ[k] s) • pureBox e (f x) (g y)
      rw [map_smul, map_smul, box_smul])

lemma dual_family (U : Mod R) [Module.Finite R U] [Module.Projective R U] :
    ∃ (n : ℕ) (a : Fin n → U) (p : Fin n → U →ₗ[R] R),
      ∀ x, ∑ i, p i x • a i = x := by
  obtain ⟨n,f,g,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective R U
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, fun i => f (b i), fun i => (LinearMap.proj i).comp g, fun x => ?_⟩
  have a : ∑ i, g x i • b i = g x := b.sum_repr (g x)
  have w := congrArg f a
  rw [map_sum] at w
  simp only [map_smul] at w
  exact w.trans (DFunLike.congr_fun h x)

def scalarForm (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] {U : Mod R}
    (f : U →ₗ[R] R) : vec k U →ₗ[k] R where
  toFun := f
  map_add' := map_add f
  map_smul' a x := (map_smul f (algebraMap k R a) x).trans (Algebra.smul_def a (f x)).symm

def coeff (f : U →ₗ[R] R) (g : V →ₗ[S] S) : box e U V →ₗ[T] T :=
  boxLift e (U := U) (V := V) (W := ModuleCat.of T T)
    (e.symm.toLinearEquiv.toLinearMap.comp
      (TensorProduct.map (scalarForm k f) (scalarForm k g))).toAddMonoidHom
    (by
      intro r s x y
      change e.symm (f (r • x) ⊗ₜ[k] g (s • y)) = e.symm (r ⊗ₜ[k] s) * e.symm (f x ⊗ₜ[k] g y)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul])

lemma box_proj (U : Mod R) (V : Mod S) [Module.Finite R U] [Module.Finite S V]
    [Module.Projective R U] [Module.Projective S V] : Module.Projective T (box e U V) := by
  obtain ⟨n,a,p,hp⟩ := dual_family U
  obtain ⟨m,b,q,hq⟩ := dual_family V
  apply Module.Projective.of_lifting_property''
  intro F hF
  choose w hw using fun i j => hF (pureBox e (a i) (b j))
  let L := ∑ i, ∑ j, (LinearMap.toSpanSingleton T _ (w i j)).comp (coeff e (p i) (q j))
  refine ⟨L, LinearMap.ext fun z => ?_⟩
  change F (L z) = z
  induction z using box_ind e with
  | z => rw [map_zero, map_zero]
  | a _ _ h j => rw [map_add, map_add, h, j]
  | t x y =>
    have step (i : Fin n) (j : Fin m) :
        F (((LinearMap.toSpanSingleton T _ (w i j)).comp (coeff e (p i) (q j))) (pureBox e x y)) =
          pureBox e (p i x • a i) (q j y • b j) := by
      change F (e.symm (p i x ⊗ₜ[k] q j y) • w i j) = _
      rw [map_smul, hw, box_smul]
    simp only [L, LinearMap.sum_apply, map_sum, step]
    have eq : TensorProduct.tmul (M := vec k U) (N := vec k V) k
        (∑ i, p i x • a i : U) (∑ j, q j y • b j : V) =
        TensorProduct.tmul (M := vec k U) (N := vec k V) k x y := by
      rw [hp,hq]
    rw [TensorProduct.sum_tmul] at eq
    simp only [TensorProduct.tmul_sum] at eq
    exact eq

lemma box_fin [Module.Finite k R] [Module.Finite k S] (U : Mod R) (V : Mod S)
    (u : Module.Finite R U) (v : Module.Finite S V) : Module.Finite T (box e U V) := by
  have := vec_fin k U u
  have := vec_fin k V v
  let := Module.compHom (box e U V) (algebraMap k T)
  have := IsScalarTower.restrictScalars k T (box e U V)
  have : Module.Finite k (box e U V) :=
    Module.Finite.of_injective (unpack e U V) (fun _ _ h => h)
  exact Module.Finite.of_restrictScalars_finite k T (box e U V)
end External

section ProductGrid
variable {R S T : Type} [Ring R] [Ring S] [Ring T] [Algebra k R] [Algebra k S] [Algebra k T]
  (e : T ≃ₐ[k] R ⊗[k] S) (X : Seq R) (Y : Seq S)

def external : Grid T where
  X i j := box e (X.X i) (Y.X j)
  v i j := boxMap e (LinearMap.id (M := X.X i)) (Y.d j)
  h i j := boxMap e (X.d i) (LinearMap.id (M := Y.X j))
  vv i j x := by
    induction x using box_ind e (U := X.X i) (V := Y.X (j+2)) with
    | z => rw [map_zero, map_zero]
    | a _ _ h l => rw [map_add, map_add, h, l, add_zero]
    | t u v =>
      exact (congrArg (pureBox e (V := Y.X j) u) (Y.sq j v)).trans
        (TensorProduct.tmul_zero (R := k) (M := vec k (X.X i)) (vec k (Y.X j)) u)
  hh i j x := by
    induction x using box_ind e (U := X.X (i+2)) (V := Y.X j) with
    | z => rw [map_zero, map_zero]
    | a _ _ h l => rw [map_add, map_add, h, l, add_zero]
    | t u v =>
      exact (congrArg (fun z : X.X i => pureBox e z v) (X.sq i u)).trans
        (TensorProduct.zero_tmul (R := k) (N := vec k (Y.X j)) (vec k (X.X i)) v)
  vh i j x := by
    induction x using box_ind e (U := X.X (i+1)) (V := Y.X (j+1)) with
    | z => rw [map_zero, map_zero, map_zero, map_zero]
    | t => rfl
    | a _ _ h l => rw [map_add, map_add, map_add, map_add, h, l]

variable (M : View k R) (N : View k S) (P : View k T)

def projectBox (U : Mod R) (V : Mod S) :
    vec k (box e U V) →ₗ[k] (M.F U ⊗[k] N.F V) :=
  (TensorProduct.map (M.q U) (N.q V)).comp (unpack e U V)

lemma project_v (U : Mod R) {V W : Mod S} (g : V →ₗ[S] W) (x : box e U V) :
    projectBox e M N U W (boxMap e (LinearMap.id (M := U)) g x) =
      (N.map g).lTensor (M.F U) (projectBox e M N U V x) := by
  induction x using box_ind e (U := U) (V := V) with
  | z => rw [map_zero, map_zero, map_zero, map_zero]
  | a _ _ h l => rw [map_add, map_add, map_add, map_add, h, l]
  | t u v =>
    exact congrArg (fun w => M.q U u ⊗ₜ[k] w) (N.on_q g v).symm

lemma project_h {U W : Mod R} (V : Mod S) (f : U →ₗ[R] W) (x : box e U V) :
    projectBox e M N W V (boxMap e f (LinearMap.id (M := V)) x) =
      (M.map f).rTensor (N.F V) (projectBox e M N U V x) := by
  induction x using box_ind e (U := U) (V := V) with
  | z => rw [map_zero, map_zero, map_zero, map_zero]
  | a _ _ h l => rw [map_add, map_add, map_add, map_add, h, l]
  | t u v =>
    exact congrArg (fun w => w ⊗ₜ[k] N.q V v) (M.on_q f u).symm

def makeCharts (h : ∀ (U : Mod R) (V : Mod S) x,
    projectBox e M N U V x = 0 ↔ P.q (box e U V) x = 0) :
    Charts P (external e X Y) ((M.push X).grid (N.push Y)) where
  p i j := projectBox e M N (X.X i) (Y.X j)
  sur i j := (TensorProduct.map_surjective (M.onto (X.X i)) (N.onto (Y.X j))).comp
    (show Function.Surjective (unpack e (X.X i) (Y.X j)) from fun w => ⟨w,rfl⟩)
  null i j := h (X.X i) (Y.X j)
  v i j := project_v e M N (X.X i) (Y.d j)
  h i j := project_h e M N (Y.X j) (X.d i)

lemma product_fits [Module.Finite k R] [Module.Finite k S]
    (hx : ∀ i, Module.Finite R (X.X i)) (hy : ∀ i, Module.Finite S (Y.X i))
    (h : ∀ (U : Mod R) (V : Mod S) x,
      projectBox e M N U V x = 0 ↔ P.q (box e U V) x = 0)
    (f g : ℕ → ℕ) (n : ℕ) (fx : ∀ a ≤ n, (M.push X).Fits f a)
    (fy : ∀ a ≤ n, (N.push Y).Fits g a) :
    (P.push (external e X Y).total).Fits
      (fun m => ∑ j ∈ Finset.range (m+1), f j * g (m-j)) n :=
  (makeCharts e X Y M N P h).transfer _ n
    ((M.push X).kunneth (N.push Y) (fun i => M.finite (hx i)) (fun i => N.finite (hy i))
      f g n fx fy)

lemma raw_null (U : Mod R) (V : Mod S) (x : vec k (box e U V)) :
    projectBox e (raw k) (raw k) U V x = 0 ↔ (raw k).q (box e U V) x = 0 := by
  change TensorProduct.map (LinearMap.id (R := k) (M := vec k U))
    (LinearMap.id (R := k) (M := vec k V)) (unpack e U V x) = 0 ↔ x = 0
  rw [TensorProduct.map_id]
  rfl
end ProductGrid

abbrev Env (k A : Type) [Field k] [Ring A] [Algebra k A] := A ⊗[k] Aᵐᵒᵖ
abbrev BM (k A : Type) [Field k] [Ring A] [Algebra k A] := Mod (Env k A)

section Coin
variable {A B : Type} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

def left (k : Type) [Field k] {A : Type} [Ring A] [Algebra k A] (a : A) : Env k A :=
  a ⊗ₜ[k] (1 : Aᵐᵒᵖ)

def right (k : Type) [Field k] {A : Type} [Ring A] [Algebra k A] (a : A) : Env k A :=
  (1 : A) ⊗ₜ[k] MulOpposite.op a

def comm (U : BM k A) : Submodule k (vec k U) :=
  Submodule.span k {y : vec k U | ∃ a : A, ∃ x : U, left k a • x - right k a • x = y}

def c (U : BM k A) := finrank k (comm U)

def coin (k A : Type) [Field k] [Ring A] [Algebra k A] : View k (Env k A) where
  F U := ModuleCat.of k (vec k U ⧸ comm U)
  q U := (comm U).mkQ
  onto U := (comm U).mkQ_surjective
  image := by
    intro U V f
    rw [Submodule.ker_mkQ, Submodule.ker_mkQ]
    exact comm_image (ModuleCat.ofHom f : U ⟶ V)

lemma coin_zero {U : BM k A} (x : U) :
    (coin k A).q U x = 0 ↔ x ∈ comm U := Submodule.Quotient.mk_eq_zero _

lemma move {U : BM k A} (a : A) (x : U) :
    (coin k A).q U (left k a • x) = (coin k A).q U (right k a • x) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (coin_zero _).mpr (Submodule.subset_span ⟨a,x,rfl⟩)

def shuffle (k A B : Type) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    Env k (A ⊗[k] B) ≃ₐ[k] Env k A ⊗[k] Env k B :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : (A ⊗[k] B) ≃ₐ[k] (A ⊗[k] B))
    (Algebra.TensorProduct.opAlgEquiv k k A B).symm).trans
    (Algebra.TensorProduct.tensorTensorTensorComm k k k k A B Aᵐᵒᵖ Bᵐᵒᵖ)


variable {U : BM k A} {V : BM k B}

lemma left_box (a : A) (b : B) (x : U) (y : V) :
    left k (a ⊗ₜ[k] b) • pureBox (shuffle k A B) x y = pureBox (shuffle k A B) (left k a • x) (left k b • y) := by
  have h : left k (a ⊗ₜ[k] b) = (shuffle k A B).symm (left k a ⊗ₜ[k] left k b) := by
    apply (shuffle k A B).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [h, box_smul]

lemma right_box (a : A) (b : B) (x : U) (y : V) :
    right k (a ⊗ₜ[k] b) • pureBox (shuffle k A B) x y = pureBox (shuffle k A B) (right k a • x) (right k b • y) := by
  have h : right k (a ⊗ₜ[k] b) = (shuffle k A B).symm (right k a ⊗ₜ[k] right k b) := by
    apply (shuffle k A B).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [h, box_smul]

lemma comm_le (U : BM k A) (V : BM k B) :
    comm (box (shuffle k A B) U V) ≤ ker (projectBox (shuffle k A B) (coin k A) (coin k B) U V) := by
  let p := projectBox (shuffle k A B) (coin k A) (coin k B) U V
  apply Submodule.span_le.mpr
  rintro _ ⟨r,x,rfl⟩
  change p (left k r • x - right k r • x) = 0
  rw [map_sub, sub_eq_zero]
  induction r using TensorProduct.induction_on with
  | zero =>
    unfold left right
    rw [MulOpposite.op_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  | add _ _ h j =>
    unfold left right at *
    rw [MulOpposite.op_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
      add_smul, add_smul, map_add, map_add, h, j]
  | tmul a b =>
    induction x using box_ind (shuffle k A B) with
    | z => rw [smul_zero, smul_zero]
    | a _ _ h j => rw [smul_add, smul_add, map_add, map_add, h, j]
    | t x y =>
      rw [left_box, right_box]
      change (coin k A).q U (left k a • x) ⊗ₜ[k] (coin k B).q V (left k b • y) =
        (coin k A).q U (right k a • x) ⊗ₜ[k] (coin k B).q V (right k b • y)
      rw [move, move]

def pack (U : BM k A) (V : BM k B) :
    (vec k U ⊗[k] vec k V) →ₗ[k] vec k (box (shuffle k A B) U V) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x := (LinearMap.map_smul (M := vec k (box (shuffle k A B) U V))
    (unpack (shuffle k A B) U V) a x).symm

lemma coin_box_null (U : BM k A) (V : BM k B) (x : vec k (box (shuffle k A B) U V)) :
    projectBox (shuffle k A B) (coin k A) (coin k B) U V x = 0 ↔
      (coin k (A ⊗[k] B)).q (box (shuffle k A B) U V) x = 0 := by
  rw [coin_zero]
  refine ⟨fun hx => ?_, fun hx => comm_le U V hx⟩
  let q := ((coin k (A ⊗[k] B)).q (box (shuffle k A B) U V)).comp (pack U V)
  have l (a : A) (u : U) (v : V) :
      q ((left k a • u : vec k U) ⊗ₜ[k] (v : vec k V)) =
        q ((right k a • u : vec k U) ⊗ₜ[k] (v : vec k V)) := by
    have h := move (a ⊗ₜ[k] (1 : B)) (pureBox (shuffle k A B) u v)
    rw [left_box, right_box, show left k (1 : B) = 1 from rfl,
      show right k (1 : B) = 1 from rfl, one_smul] at h
    exact h
  have r (b : B) (u : U) (v : V) :
      q ((u : vec k U) ⊗ₜ[k] (left k b • v : vec k V)) =
        q ((u : vec k U) ⊗ₜ[k] (right k b • v : vec k V)) := by
    have h := move ((1 : A) ⊗ₜ[k] b) (pureBox (shuffle k A B) u v)
    rw [left_box, right_box, show left k (1 : A) = 1 from rfl,
      show right k (1 : A) = 1 from rfl, one_smul] at h
    exact h
  have sub : ker (TensorProduct.map (comm U).mkQ (comm V).mkQ) ≤ ker q := by
    rw [TensorProduct.map_ker (hfg := LinearMap.exact_subtype_mkQ (comm U))
      (hg := (comm U).mkQ_surjective) (hfg' := LinearMap.exact_subtype_mkQ (comm V))
      (hg' := (comm V).mkQ_surjective)]
    apply sup_le
    · rintro _ ⟨z,rfl⟩
      rw [LinearMap.mem_ker]
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add _ _ h j => rw [map_add, map_add, h, j, add_zero]
      | tmul u v =>
        change q (u ⊗ₜ[k] v.val) = 0
        have h : comm V ≤ ker (q.comp (TensorProduct.mk k (vec k U) (vec k V) u)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨b,w,rfl⟩
          change q (u ⊗ₜ[k] ((left k b • w - right k b • w : V) : vec k V)) = 0
          rw [TensorProduct.tmul_sub, map_sub, sub_eq_zero]
          exact r b u w
        exact h v.property
    · rintro _ ⟨z,rfl⟩
      rw [LinearMap.mem_ker]
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add _ _ h j => rw [map_add, map_add, h, j, add_zero]
      | tmul u v =>
        change q (u.val ⊗ₜ[k] v) = 0
        have h : comm U ≤ ker (q.comp ((TensorProduct.mk k (vec k U) (vec k V)).flip v)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨a,w,rfl⟩
          change q (((left k a • w - right k a • w : U) : vec k U) ⊗ₜ[k] v) = 0
          rw [TensorProduct.sub_tmul, map_sub, sub_eq_zero]
          exact l a w v
        exact h u.property
  exact (coin_zero x).mp (sub (show unpack (shuffle k A B) U V x ∈ ker
    (TensorProduct.map (comm U).mkQ (comm V).mkQ) from hx))
end Coin

section Splice
variable {R : Type} [Ring R]

structure Resolution (R : Type) [Ring R] where
  K : ℕ → Mod R
  P : ℕ → Mod R
  inc : ∀ i, K (i+1) →ₗ[R] P i
  out : ∀ i, P i →ₗ[R] K i
  inj : ∀ i, Function.Injective (inc i)
  sur : ∀ i, Function.Surjective (out i)
  ex : ∀ i, Function.Exact (inc i) (out i)
  fin : ∀ i, Module.Finite R (P i)
  proj : ∀ i, Module.Projective R (P i)

namespace Resolution
variable (L : Resolution R)

def chain : Seq R where
  X := L.P
  d i := (L.inc i).comp (L.out (i+1))
  sq i x := by
    change L.inc i (L.out (i+1) (L.inc (i+1) (L.out (i+2) x))) = 0
    rw [(L.ex (i+1) _).mpr ⟨L.out (i+2) x,rfl⟩, map_zero]

def short (i : ℕ) : ShortComplex (Mod R) :=
  ShortComplex.mk (ModuleCat.ofHom (L.inc i)) (ModuleCat.ofHom (L.out i)) (by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (L.ex i _).mpr ⟨x,rfl⟩)

lemma ses (i : ℕ) : (L.short i).ShortExact where
  exact := ((L.short i).moduleCat_exact_iff_range_eq_ker).mpr (L.ex i).linearMap_ker_eq.symm
  mono_f := (ModuleCat.mono_iff_injective _).mpr (L.inj i)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (L.sur i)

lemma finiteK (i : ℕ) : Module.Finite R (L.K i) := by
  have := L.fin i
  exact Module.Finite.of_surjective (L.out i) (L.sur i)

variable [Algebra k R] (M : View k R)

lemma rank_d (i : ℕ) : rk ((M.push L.chain).d i) = rk (M.map (L.inc i)) := by
  let d : L.P (i+1) →ₗ[R] L.P i := (L.inc i).comp (L.out (i+1))
  have e : M.map d = (M.map (L.inc i)).comp (M.map (L.out (i+1))) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := M.onto (L.P (i+1)) x
    rw [LinearMap.comp_apply, M.on_q, M.on_q, M.on_q, show d y = L.inc i (L.out (i+1) y) from rfl]
  change rk (M.map d) = _
  rw [e]
  exact rk_comp _ _ (M.surj (L.out (i+1)) (L.sur (i+1)))

variable [Module.Finite k R]

lemma dimP (i : ℕ) :
    finrank k (M.F (L.P i)) = finrank k (M.F (L.K i)) + rk (M.map (L.inc i)) := by
  have := M.finite (L.fin i)
  have h := (M.map (L.out i)).finrank_range_add_finrank_ker
  rw [(M.exact_map (L.inc i) (L.out i) (L.ex i) (L.sur i)).linearMap_ker_eq,
    LinearMap.range_eq_top.mpr (M.surj (L.out i) (L.sur i)), finrank_top] at h
  exact h.symm

lemma at_zero (f : ℕ → ℕ) : (M.push L.chain).Fits f 0 ↔ f 0 = finrank k (M.F (L.K 0)) := by
  unfold Seq.Fits
  rw [Seq.prev, rk_zero, L.rank_d M]
  change finrank k (M.F (L.P 0)) = _ ↔ _
  rw [L.dimP M]
  omega

lemma at_succ (f : ℕ → ℕ) (i : ℕ) :
    (M.push L.chain).Fits f (i+1) ↔
      f (i+1) + rk (M.map (L.inc i)) = finrank k (M.F (L.K (i+1))) := by
  unfold Seq.Fits
  rw [Seq.prev, L.rank_d M, L.rank_d M]
  change finrank k (M.F (L.P (i+1))) = _ ↔ _
  rw [L.dimP M]
  omega

omit [Module.Finite k R] in
lemma raw_rank (i : ℕ) :
    rk ((raw k).map (L.inc i)) = finrank k (vec k (L.K (i+1))) := by
  apply LinearMap.finrank_range_of_inj
  intro x y h
  have e (t : L.K (i+1)) : (raw k).map (L.inc i) t = L.inc i t :=
    (raw k).on_q (L.inc i) t
  exact L.inj i ((e x).symm.trans (h.trans (e y)))

def spike (d n : ℕ) := if n = 0 then d else 0

lemma raw_fits (D : ℕ) (h : finrank k (vec k (L.K 0)) = D) (n : ℕ) :
    ((raw k).push L.chain).Fits (spike D) n := by
  cases n with
  | zero => exact (L.at_zero (raw k) (spike D)).mpr h.symm
  | succ i =>
    apply (L.at_succ (raw k) (spike D) i).mpr
    rw [L.raw_rank, show spike D (i+1) = 0 from if_neg (Nat.succ_ne_zero _), zero_add]
    rfl
end Resolution

abbrev SC (R : Type) [Ring R] := ShortComplex (Mod R)

def Valid (S : ℕ → SC R) (i : ℕ) : Prop :=
  (S i).ShortExact ∧ Projective (S i).X₂ ∧ Module.Finite R (S i).X₂ ∧
    (S i).X₁ = (S (i+1)).X₃

lemma to_resolution (S : ℕ → SC R) (h : ∀ i, Valid S i) :
    ∃ L : Resolution R, L.K = (fun i => (S i).X₃) ∧ L.P = (fun i => (S i).X₂) := by
  have step (i : ℕ) : ∃ f : (S (i+1)).X₃ →ₗ[R] (S i).X₂,
      Function.Injective f ∧ Function.Exact f (S i).g.hom := by
    obtain ⟨a,_,_,e⟩ := h i
    rw [← e]
    exact ⟨(S i).f.hom,a.moduleCat_injective_f,
      LinearMap.exact_iff.mpr a.exact.moduleCat_range_eq_ker.symm⟩
  choose f hf using step
  exact ⟨{
    K := fun i => (S i).X₃
    P := fun i => (S i).X₂
    inc := f
    out := fun i => (S i).g.hom
    inj := fun i => (hf i).1
    sur := fun i => (h i).1.moduleCat_surjective_g
    ex := fun i => (hf i).2
    fin := fun i => (h i).2.2.1
    proj := fun i => by
      have := (h i).2.1
      exact ModuleCat.projective_of_module_projective _
    }, rfl, rfl⟩

lemma free_tail [IsNoetherianRing R] (U : Mod R) (u : Module.Finite R U) :
    ∃ S : ℕ → SC R, (S 0).X₃ = U ∧ ∀ i, Valid S i := by
  let F := {V : Mod R // Module.Finite R V}
  have step (V : F) : ∃ W : SC R, W.X₃ = V.val ∧ W.ShortExact ∧ Projective W.X₂ ∧
      Module.Finite R W.X₂ ∧ Module.Finite R W.X₁ := by
    have := V.property
    obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R V.val
    exact ⟨p.shortComplexKer,rfl,LinearMap.shortExact_shortComplexKer hp,
      ModuleCat.projective_of_free (Pi.basisFun R (Fin n)),
      show Module.Finite R (Fin n → R) by infer_instance,
      show Module.Finite R (ker p) by infer_instance⟩
  choose W hw using step
  let s : ℕ → F := Nat.rec (motive := fun _ => F) ⟨U,u⟩
    fun _ V => ⟨(W V).X₁,(hw V).2.2.2.2⟩
  refine ⟨fun i => W (s i), (hw (s 0)).1, fun i => ?_⟩
  obtain ⟨_,a,b,d,_⟩ := hw (s i)
  exact ⟨a,b,d,(hw (s (i+1))).1.symm⟩

lemma extend_prefix [IsNoetherianRing R] (S : ℕ → SC R) (n : ℕ)
    (u : Module.Finite R (S 0).X₃) (h : ∀ i < n, Valid S i) :
    ∃ L : Resolution R, (∀ i ≤ n, L.K i = (S i).X₃) ∧ (∀ i < n, L.P i = (S i).X₂) := by
  have last : Module.Finite R (S n).X₃ := by
    cases n with
    | zero => exact u
    | succ m =>
      obtain ⟨a,_,b,d⟩ := h m (Nat.lt_succ_self m)
      rw [← d]
      exact Module.Finite.of_injective (S m).f.hom a.moduleCat_injective_f
  obtain ⟨W,w,v⟩ := free_tail _ last
  let Z := fun i => if i < n then S i else W (i-n)
  have eq (i : ℕ) (hi : i ≤ n) : (Z i).X₃ = (S i).X₃ := by
    rcases hi.eq_or_lt with rfl | hl
    · simpa only [Z, if_neg (lt_irrefl _), Nat.sub_self] using w
    · rw [show Z i = S i from if_pos hl]
  have good (i : ℕ) : Valid Z i := by
    unfold Valid
    by_cases hi : i < n
    · rw [eq (i+1) hi, show Z i = S i from if_pos hi]
      exact h i hi
    · rw [show Z i = W (i-n) from if_neg hi, show Z (i+1) = W (i+1-n) from if_neg (by omega),
        show i+1-n = i-n+1 by omega]
      exact v _
  obtain ⟨L,a,b⟩ := to_resolution Z good
  refine ⟨L,by rw [a]; exact eq,?_⟩
  intro i hi
  rw [b]
  change (Z i).X₂ = _
  rw [show Z i = S i from if_pos hi]
end Splice

section Recover
open Resolution
variable {R : Type} [Ring R] [Algebra k R] [Module.Finite k R]

lemma raw_exact {U V W : Mod R} (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hv : Module.Finite R V) (z : ∀ x, g (f x) = 0)
    (h : finrank k (vec k V) = rk ((raw k).map f) + rk ((raw k).map g)) :
    Function.Exact f g := by
  have := vec_fin k V hv
  let a := res k f
  let b := res k g
  have ea : (raw k).map f = a := LinearMap.ext fun x => (raw k).on_q f x
  have eb : (raw k).map g = b := LinearMap.ext fun x => (raw k).on_q g x
  have inc : range a ≤ ker b := by
    rintro _ ⟨x,rfl⟩
    exact z x
  have d : rk b + finrank k (ker b) = finrank k (vec k V) := b.finrank_range_add_finrank_ker
  have h' : finrank k (vec k V) = finrank k (range a) + rk b :=
    h.trans (congrArg₂ Nat.add (congrArg rk ea) (congrArg rk eb))
  have eq := Submodule.eq_of_le_of_finrank_eq inc (by omega)
  exact (show Function.Exact a b from LinearMap.exact_iff.mpr eq.symm)

lemma recover (X : Seq R) (U : Mod R) (p : X.X 0 →ₗ[R] U)
    (sur : Function.Surjective p) (kill : ∀ x, p (X.d 0 x) = 0)
    (fin : ∀ i, Module.Finite R (X.X i)) (proj : ∀ i, Module.Projective R (X.X i))
    (h : ∀ n, ((raw k).push X).Fits (spike (finrank k (vec k U))) n) :
    ∃ L : Resolution R, L.K 0 = U ∧ L.chain = X := by
  have first : Function.Exact (X.d 0) p := by
    apply raw_exact (k := k) (X.d 0) p (fin 0) kill
    have a := h 0
    unfold Seq.Fits at a
    rw [Seq.prev, rk_zero, add_zero] at a
    rw [rk_surj ((raw k).map p) ((raw k).surj p sur)]
    exact a
  have later (i : ℕ) : Function.Exact (X.d (i+1)) (X.d i) := by
    apply raw_exact (k := k) (X.d (i+1)) (X.d i) (fin (i+1)) (X.sq i)
    have a := h (i+1)
    unfold Seq.Fits at a
    rw [Seq.prev, show spike (finrank k (vec k U)) (i+1) = 0 from if_neg (Nat.succ_ne_zero _),
      add_zero] at a
    exact a
  let K : ℕ → Mod R
    | 0 => U
    | i+1 => ModuleCat.of R (range (X.d i))
  let q : ∀ i, X.X i →ₗ[R] K i
    | 0 => p
    | i+1 => (X.d i).rangeRestrict
  let L : Resolution R := {
    K := K
    P := X.X
    inc := fun i => (range (X.d i)).subtype
    out := q
    inj := fun i => (range (X.d i)).injective_subtype
    sur := by
      rintro (_|i)
      · exact sur
      · exact (X.d i).surjective_rangeRestrict
    ex := by
      intro i
      rw [LinearMap.exact_iff, Submodule.range_subtype]
      cases i with
      | zero => exact first.linearMap_ker_eq
      | succ j =>
        change ker (X.d j).rangeRestrict = _
        rw [LinearMap.ker_rangeRestrict, (later j).linearMap_ker_eq]
    fin := fin
    proj := proj }
  exact ⟨L,rfl,rfl⟩

lemma spike_conv (d e n : ℕ) :
    (∑ i ∈ Finset.range (n+1), spike d i * spike e (n-i)) = spike (d*e) n := by
  cases n with
  | zero => simp [spike]
  | succ n =>
    rw [Finset.sum_eq_zero, spike, if_neg (Nat.succ_ne_zero _)]
    intro i _
    cases i <;> simp [spike]
end Recover

section Defects
variable {A : Type} [Ring A] [Algebra k A] [Module.Finite k A]

def regular (k A : Type) [Field k] [Ring A] [Algebra k A] : BM k A :=
  letI := instModuleTensorProductMop k A
  ModuleCat.of (Env k A) A

omit [Module.Finite k A] in
lemma dim_regular :
    finrank k (vec k (regular k A)) = finrank k A := by
  let := instModuleTensorProductMop k A
  have : IsScalarTower k (Env k A) A := tower_envelope
  change @Module.finrank k A _ _ (Module.compHom A (algebraMap k (Env k A))) = _
  rw [scalar_view (l := k) (R := Env k A) (P := A)]

lemma fin_regular : Module.Finite (Env k A) (regular k A) := by
  let := instModuleTensorProductMop k A
  have : IsScalarTower k (Env k A) A := tower_envelope
  exact Module.Finite.of_restrictScalars_finite k (Env k A) A

lemma dim_coin (U : BM k A) (u : Module.Finite (Env k A) U) :
    finrank k ((coin k A).F U) + c U = finrank k (vec k U) := by
  have := vec_fin k U u
  exact (comm U).finrank_quotient_add_finrank

lemma defect (L : Resolution (Env k A)) (f : ℕ → ℕ) (i : ℕ) :
    ((coin k A).push L.chain).Fits f (i+1) ↔
    f (i+1) + (c (L.K (i+1)) + c (L.K i)) = c (L.P i) := by
  rw [L.at_succ]
  have d := L.dimP (raw k) i
  rw [L.raw_rank] at d
  change finrank k (vec k (L.P i)) =
    finrank k (vec k (L.K i)) + finrank k (vec k (L.K (i+1))) at d
  have a := L.dimP (coin k A) i
  have b := dim_coin _ (L.fin i)
  have l := dim_coin _ (L.finiteK i)
  have r := dim_coin _ (L.finiteK (i+1))
  omega

lemma initial (L : Resolution (Env k A)) (h : L.K 0 = regular k A) (f : ℕ → ℕ) :
    ((coin k A).push L.chain).Fits f 0 ↔ f 0 + c (L.K 0) = finrank k A := by
  rw [L.at_zero, h]
  have a := dim_coin (regular k A) fin_regular
  rw [dim_regular] at a
  omega

def Rows (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ S : ℕ → SC (Env k A),
    (S 0).X₃ = regular k A ∧ f 0 + c (S 0).X₃ = finrank k A ∧
    ∀ i < n, (S i).ShortExact ∧ Projective (S i).X₂ ∧
      Module.Finite (Env k A) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
      f (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂

lemma rows_iff (n : ℕ) (f : ℕ → ℕ) :
    Rows k A n f ↔ ∃ L : Resolution (Env k A), L.K 0 = regular k A ∧
      ∀ i ≤ n, ((coin k A).push L.chain).Fits f i := by
  constructor
  · rintro ⟨S,h0,u,v⟩
    have : IsNoetherianRing (Env k A) := IsNoetherianRing.of_finite k _
    have start : Module.Finite (Env k A) (S 0).X₃ := h0.symm ▸ (fin_regular (k := k) (A := A))
    obtain ⟨L,a,b⟩ := extend_prefix S n start (by
      intro i hi
      obtain ⟨s,t,x,y,_⟩ := v i hi
      exact ⟨s,t,x,y⟩)
    have r := (a 0 (Nat.zero_le n)).trans h0
    refine ⟨L,r,?_⟩
    rintro (_|i) hi
    · rw [initial L r, a 0 hi]
      exact u
    · obtain ⟨_,_,_,e,d⟩ := v i hi
      rw [defect, a (i+1) hi, ← e, a i (by omega), b i hi]
      exact d
  · rintro ⟨L,h0,h⟩
    refine ⟨L.short,h0,(initial L h0 f).mp (h 0 (Nat.zero_le n)),fun i hi => ?_⟩
    have := L.proj i
    exact ⟨L.ses i,ModuleCat.projective_of_categoryTheory_projective (L.P i),
      L.fin i,rfl,(defect L f i).mp (h _ hi)⟩
end Defects

section Augment
variable {A B : Type} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

def regIn (k A : Type) [Field k] [Ring A] [Algebra k A] :
    A →ₗ[k] vec k (regular k A) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x := by
    let := instModuleTensorProductMop k A
    have : IsScalarTower k (Env k A) A := tower_envelope
    exact (IsScalarTower.algebraMap_smul (Env k A) a x).symm

def regOut (k A : Type) [Field k] [Ring A] [Algebra k A] :
    vec k (regular k A) →ₗ[k] A where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x := (LinearMap.map_smul (M := A) (regIn k A) a x).symm

def regTensor (x : regular k A) (y : regular k B) : regular k (A ⊗[k] B) :=
  TensorProduct.mk k A B x y

lemma reg_action (r : Env k A) (s : Env k B) (x : regular k A) (y : regular k B) :
    regTensor (r • x) (s • y) = (shuffle k A B).symm (r ⊗ₜ[k] s) • regTensor x y := by
  let := instModuleTensorProductMop k A
  let := instModuleTensorProductMop k B
  let := instModuleTensorProductMop k (A ⊗[k] B)
  let u : A := x
  let v : B := y
  change (r • u) ⊗ₜ[k] (s • v) = (shuffle k A B).symm (r ⊗ₜ[k] s) • (u ⊗ₜ[k] v)
  induction r using TensorProduct.induction_on with
  | zero =>
    rw [zero_smul (Env k A) u, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
      map_zero, zero_smul (Env k (A ⊗[k] B)) (u ⊗ₜ[k] v)]
  | add _ _ h j => rw [add_smul, TensorProduct.add_tmul, TensorProduct.add_tmul,
      map_add, add_smul, h, j]
  | tmul a a' =>
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [zero_smul (Env k B) v, TensorProduct.tmul_zero, TensorProduct.tmul_zero,
        map_zero, zero_smul (Env k (A ⊗[k] B)) (u ⊗ₜ[k] v)]
    | add _ _ h j => rw [add_smul, TensorProduct.tmul_add, TensorProduct.tmul_add,
        map_add, add_smul, h, j]
    | tmul b b' =>
      have e : (shuffle k A B).symm ((a ⊗ₜ[k] a') ⊗ₜ[k] (b ⊗ₜ[k] b')) =
          (a ⊗ₜ[k] b) ⊗ₜ[k] MulOpposite.op (a'.unop ⊗ₜ[k] b'.unop) := by
        apply (shuffle k A B).injective
        rw [AlgEquiv.apply_symm_apply]
        rfl
      rw [e]
      change (a * (u * a'.unop)) ⊗ₜ[k] (b * (v * b'.unop)) =
        (a ⊗ₜ[k] b) * ((u ⊗ₜ[k] v) * (a'.unop ⊗ₜ[k] b'.unop))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

variable {U : BM k A} {V : BM k B}

def augBox (p : U →ₗ[Env k A] regular k A) (q : V →ₗ[Env k B] regular k B) :
    box (shuffle k A B) U V →ₗ[Env k (A ⊗[k] B)] regular k (A ⊗[k] B) :=
  boxLift (shuffle k A B) (U := U) (V := V) (W := regular k (A ⊗[k] B))
    (TensorProduct.map ((regOut k A).comp (res k p))
      ((regOut k B).comp (res k q))).toAddMonoidHom
    (by
      intro r s x y
      change regTensor (p (r • x)) (q (s • y)) =
        (shuffle k A B).symm (r ⊗ₜ[k] s) • regTensor (p x) (q y)
      rw [map_smul, map_smul]
      exact reg_action r s (p x) (q y))

lemma aug_sur (p : U →ₗ[Env k A] regular k A) (q : V →ₗ[Env k B] regular k B)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Surjective (augBox p q) := by
  have a : Function.Surjective ((regOut k A).comp (res k p)) := hp
  have b : Function.Surjective ((regOut k B).comp (res k q)) := hq
  exact TensorProduct.map_surjective a b

lemma aug_exists (L : Resolution (Env k A)) (h : L.K 0 = regular k A) :
    ∃ p : L.P 0 →ₗ[Env k A] regular k A, Function.Surjective p ∧ ∀ x, p (L.chain.d 0 x) = 0 := by
  rw [← h]
  exact ⟨L.out 0, L.sur 0, fun x => (L.ex 0 _).mpr ⟨L.out 1 x,rfl⟩⟩

lemma aug_total (L : Resolution (Env k A)) (M : Resolution (Env k B))
    (h : L.K 0 = regular k A) (l : M.K 0 = regular k B) :
    let G := external (shuffle k A B) L.chain M.chain
    ∃ p : G.total.X 0 →ₗ[Env k (A ⊗[k] B)] regular k (A ⊗[k] B),
      Function.Surjective p ∧ ∀ x, p (G.total.d 0 x) = 0 := by
  intro G
  obtain ⟨p,hp,zp⟩ := aug_exists L h
  obtain ⟨q,hq,zq⟩ := aug_exists M l
  let a := augBox p q
  let e := shuffle k A B
  let d : L.P 1 →ₗ[Env k A] L.P 0 := L.chain.d 0
  let d' : M.P 1 →ₗ[Env k B] M.P 0 := M.chain.d 0
  have v (x : box e (L.P 0) (M.P 1)) :
      a (boxMap e (LinearMap.id (M := L.P 0)) d' x) = 0 := by
    induction x using box_ind e (U := L.P 0) (V := M.P 1) with
    | z => rw [map_zero, map_zero]
    | a _ _ b j => rw [map_add, map_add, b, j, add_zero]
    | t x y =>
      exact (congrArg (regTensor (B := B) (p x)) (zq y)).trans
        (TensorProduct.tmul_zero (R := k) (M := A) B (p x))
  have u (x : box e (L.P 1) (M.P 0)) :
      a (boxMap e d (LinearMap.id (M := M.P 0)) x) = 0 := by
    induction x using box_ind e (U := L.P 1) (V := M.P 0) with
    | z => rw [map_zero, map_zero]
    | a _ _ b j => rw [map_add, map_add, b, j, add_zero]
    | t x y =>
      exact (congrArg (fun z : regular k A => regTensor z (q y)) (zp x)).trans
        (TensorProduct.zero_tmul (R := k) (N := B) A (q y))
  refine ⟨a.comp (LinearMap.fst _ (box e (L.P 0) (M.P 0)) (G.T 0 1)), ?_, ?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := aug_sur p q hp hq z
    exact ⟨(x,0),rfl⟩
  · rintro ⟨x,y⟩
    exact (map_add a (G.v 0 0 x) (G.h 0 0 y.1)).trans
      ((congrArg₂ (· + ·) (v x) (u y.1)).trans (add_zero _))
end Augment

section Product
variable {A B : Type} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Module.Finite k A] [Module.Finite k B]
open Resolution

lemma resolve_product (L : Resolution (Env k A)) (M : Resolution (Env k B))
    (h : L.K 0 = regular k A) (l : M.K 0 = regular k B) :
    ∃ N : Resolution (Env k (A ⊗[k] B)), N.K 0 = regular k (A ⊗[k] B) ∧
      N.chain = (external (shuffle k A B) L.chain M.chain).total := by
  let e := shuffle k A B
  let G := external e L.chain M.chain
  obtain ⟨p,hp,zp⟩ := aug_total L M h l
  refine recover (k := k) G.total (regular k (A ⊗[k] B)) p hp zp ?_ ?_ ?_
  · intro i
    exact G.finiteT (fun a b => box_fin e (L.P a) (M.P b) (L.fin a) (M.fin b)) (i+1) 0
  · intro i
    change Module.Projective (Env k (A ⊗[k] B)) (G.T (i+1) 0)
    apply G.projT
    intro a b
    have := L.fin a
    have := L.proj a
    have := M.fin b
    have := M.proj b
    exact box_proj e (L.P a) (M.P b)
  · intro n
    have a : finrank k (vec k (L.K 0)) = finrank k A := by rw [h, dim_regular]
    have b : finrank k (vec k (M.K 0)) = finrank k B := by rw [l, dim_regular]
    have w := product_fits e L.chain M.chain (raw k) (raw k) (raw k) L.fin M.fin
      (raw_null e) (spike (finrank k A)) (spike (finrank k B)) n
      (fun i _ => L.raw_fits _ a i) (fun i _ => M.raw_fits _ b i)
    rw [dim_regular, Module.finrank_tensorProduct]
    simp only [spike_conv] at w
    exact w

lemma rows_product {f g : ℕ → ℕ} {n : ℕ} (a : Rows k A n f) (b : Rows k B n g) :
    Rows k (A ⊗[k] B) n (fun m => ∑ j ∈ Finset.range (m+1), f j * g (m-j)) := by
  obtain ⟨L,r,h⟩ := (rows_iff n f).mp a
  obtain ⟨M,s,l⟩ := (rows_iff n g).mp b
  obtain ⟨N,t,w⟩ := resolve_product L M r s
  apply (rows_iff _ _).mpr
  refine ⟨N,t,fun i hi => ?_⟩
  rw [w]
  exact product_fits (shuffle k A B) L.chain M.chain (coin k A) (coin k B)
    (coin k (A ⊗[k] B)) L.fin M.fin coin_box_null f g i
    (fun j hj => h j (hj.trans hi)) (fun j hj => l j (hj.trans hi))

def traceMap (t : A →ₗ[k] k) : A →ₗ[k] Module.Dual k A :=
  (LinearMap.mul k A).compr₂ t

omit [Module.Finite k A] in
lemma trace_inj (t : A →ₗ[k] k) (h : ∀ x, (∀ y, t (x*y) = 0) → x = 0) :
    Function.Injective (traceMap t) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact h x fun y => DFunLike.congr_fun hx y

lemma trace_product (t : A →ₗ[k] k) (s : B →ₗ[k] k)
    (ht : ∀ a b, t (a*b) = t (b*a)) (hs : ∀ a b, s (a*b) = s (b*a))
    (nt : ∀ x, (∀ y, t (x*y) = 0) → x = 0)
    (ns : ∀ x, (∀ y, s (x*y) = 0) → x = 0) :
    ∃ u : (A ⊗[k] B) →ₗ[k] k, (∀ a b, u (a*b) = u (b*a)) ∧
      ∀ x, (∀ y, u (x*y) = 0) → x = 0 := by
  let u := TensorProduct.dualDistrib k A B (t ⊗ₜ[k] s)
  let p := TensorProduct.map (traceMap t) (traceMap s)
  have hp : Function.Injective p :=
    TensorProduct.map_injective_of_flat_flat _ _ (trace_inj t nt) (trace_inj s ns)
  have a (x y : A ⊗[k] B) :
      TensorProduct.dualDistrib k A B (p x) y = u (x*y) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h j => rw [map_add, map_add, LinearMap.add_apply, h, j, add_mul, map_add]
    | tmul x z =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h j => rw [map_add, h, j, mul_add, map_add]
      | tmul y w => rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl
  refine ⟨u,?_,?_⟩
  · intro x y
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | add _ _ h j => rw [add_mul, mul_add, map_add, map_add, h, j]
    | tmul x z =>
      induction y using TensorProduct.induction_on with
      | zero => rw [zero_mul, mul_zero]
      | add _ _ h j => rw [mul_add, add_mul, map_add, map_add, h, j]
      | tmul y w =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        change t (x*y) * s (z*w) = t (y*x) * s (w*z)
        rw [ht x y, hs z w]
  · intro x hx
    apply hp
    rw [map_zero]
    apply (TensorProduct.dualDistribEquiv k A B).injective
    rw [map_zero]
    exact LinearMap.ext fun y => (a x y).trans (hx y)
end Product

end Kunneth281303
end

open Kunneth281303
open scoped TensorProduct

theorem OMA.solution : OMA.R_mo_281303_R1.H2 := by
  unfold OMA.R_mo_281303_R1.H2
  intro T k hk _ D E L f g a b
  obtain ⟨A,ra,ak,fa,⟨t,ht,nt⟩,da,sa⟩ := a
  obtain ⟨B,rb,bk,fb,⟨s,hs,ns⟩,db,sb⟩ := b
  subst D
  subst E
  refine ⟨A ⊗[k] B, inferInstance, inferInstance, inferInstance,
    trace_product t s ht hs nt ns, Module.finrank_tensorProduct, ?_⟩
  obtain ⟨S,h₀,d,h⟩ := rows_product (k := k) (A := A) (B := B) (n := L) (f := f) (g := g) sa sb
  exact ⟨S,h₀,d.trans Module.finrank_tensorProduct,h⟩
