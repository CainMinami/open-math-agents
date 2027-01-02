import OMAStatements.S_mo_338139_c2

namespace OMA.S_mo_338139_c2

noncomputable section

/-- 两个满射在取商后有相同的核。 -/
private theorem spanIso {T A B : Type} [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    (P : AddSubgroup A) (Q : AddSubgroup B) (f : T →+ A) (g : T →+ B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : ∀ x, f x ∈ P ↔ g x ∈ Q) :
    Nonempty ((A ⧸ P) ≃+ (B ⧸ Q)) := by
  let a := (QuotientAddGroup.mk' P).comp f
  let b := (QuotientAddGroup.mk' Q).comp g
  have sa : Function.Surjective a := (QuotientAddGroup.mk'_surjective P).comp hf
  have sb : Function.Surjective b := (QuotientAddGroup.mk'_surjective Q).comp hg
  have eq : a.ker = b.ker := by
    ext x
    change QuotientAddGroup.mk' P (f x) = 0 ↔ QuotientAddGroup.mk' Q (g x) = 0
    exact (QuotientAddGroup.eq_zero_iff _).trans ((hk x).trans
      (QuotientAddGroup.eq_zero_iff _).symm)
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective a sa).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective b sb))⟩

/-- 两个微分交换，横、纵复形在各自正次正合。 -/
private structure Grid where
  G : ℕ → ℕ → Type
  [grp : ∀ p q, AddCommGroup (G p q)]
  h : ∀ p q, G p q →+ G (p+1) q
  v : ∀ p q, G p q →+ G p (q+1)
  hh : ∀ p q x, h (p+1) q (h p q x) = 0
  vv : ∀ p q x, v p (q+1) (v p q x) = 0
  comm : ∀ p q x, h p (q+1) (v p q x) = v (p+1) q (h p q x)
  row : ∀ p q x, h (p+1) q x = 0 → ∃ y, h p q y = x
  col : ∀ p q x, v p (q+1) x = 0 → ∃ y, v p q y = x

local instance (D : Grid) (p q : ℕ) : AddCommGroup (D.G p q) := D.grp p q

namespace Grid

variable (D : Grid)

private def Z (p q : ℕ) : AddSubgroup (D.G p q) :=
  (D.h p q).ker ⊓ (D.v p q).ker

private def bv (p : ℕ) : ∀ q, AddSubgroup (D.Z p q)
  | 0 => ⊥
  | q+1 => ((D.h p q).ker.map (D.v p q)).comap (D.Z p (q+1)).subtype

private def bh : ∀ p q, AddSubgroup (D.Z p q)
  | 0, _ => ⊥
  | p+1, q => ((D.v p q).ker.map (D.h p q)).comap (D.Z (p+1) q).subtype

private theorem bv_iff (p q : ℕ) (x : D.Z p (q+1)) :
    x ∈ D.bv p (q+1) ↔ ∃ y, D.h p q y = 0 ∧ D.v p q y = x.val := by
  rw [bv]
  rfl

private theorem bh_iff (p q : ℕ) (x : D.Z (p+1) q) :
    x ∈ D.bh (p+1) q ↔ ∃ y, D.v p q y = 0 ∧ D.h p q y = x.val := by
  rw [bh]
  rfl

/-- 内部格点的两种边界都等于复合微分的像。 -/
private theorem middle (p q : ℕ) : D.bh (p+1) (q+1) = D.bv (p+1) (q+1) := by
  ext x
  rw [bh_iff, bv_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨z, rfl⟩ := D.col p q y hy
    exact ⟨D.h p q z, D.hh p q z, (D.comm p q z).symm.trans he⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨z, rfl⟩ := D.row p q y hy
    exact ⟨D.v p q z, D.vv p q z, (D.comm p q z).trans he⟩

/-- 在 hv 的核上，两个投影 z ↦ vz、z ↦ hz 诱导同构。 -/
private theorem step (p q : ℕ) :
    Nonempty ((D.Z p (q+1) ⧸ D.bv p (q+1)) ≃+ (D.Z (p+1) q ⧸ D.bh (p+1) q)) := by
  let T := ((D.h p (q+1)).comp (D.v p q)).ker
  let f : T →+ D.Z p (q+1) :=
    ((D.v p q).comp T.subtype).codRestrict _ fun z => ⟨z.property, D.vv p q z.val⟩
  let g : T →+ D.Z (p+1) q :=
    ((D.h p q).comp T.subtype).codRestrict _ fun z =>
      ⟨D.hh p q z.val, (D.comm p q z.val).symm.trans z.property⟩
  apply spanIso _ _ f g
  · intro x
    obtain ⟨z, hz⟩ := D.col p q x.val x.property.2
    exact ⟨⟨z, show D.h p (q+1) (D.v p q z) = 0 from
      (congrArg (D.h p (q+1)) hz).trans x.property.1⟩, Subtype.ext hz⟩
  · intro x
    obtain ⟨z, hz⟩ := D.row p q x.val x.property.1
    exact ⟨⟨z, (D.comm p q z).trans
      ((congrArg (D.v (p+1) q) hz).trans x.property.2)⟩, Subtype.ext hz⟩
  · intro z
    rw [bv_iff, bh_iff]
    change (∃ y, D.h p q y = 0 ∧ D.v p q y = D.v p q z.val) ↔
      ∃ y, D.v p q y = 0 ∧ D.h p q y = D.h p q z.val
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨z.val - y, by rw [map_sub, he, sub_self], by rw [map_sub, hy, sub_zero]⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨z.val - y, by rw [map_sub, he, sub_self], by rw [map_sub, hy, sub_zero]⟩

private theorem diagonal (p q : ℕ) :
    Nonempty ((D.Z p (q+1) ⧸ D.bv p (q+1)) ≃+
      (D.Z (p+(q+1)) 0 ⧸ D.bh (p+(q+1)) 0)) := by
  induction q generalizing p with
  | zero => exact D.step p 0
  | succ q ih =>
    obtain ⟨a⟩ := D.step p (q+1)
    obtain ⟨b⟩ := ih (p+1)
    rw [show p + (q+1+1) = p+1+(q+1) by omega]
    exact ⟨a.trans ((QuotientAddGroup.quotientAddEquivOfEq (D.middle p q)).trans b)⟩

private theorem across (n : ℕ) :
    Nonempty ((D.Z 0 n ⧸ D.bv 0 n) ≃+ (D.Z n 0 ⧸ D.bh n 0)) := by
  cases n with
  | zero =>
    exact ⟨QuotientAddGroup.quotientAddEquivOfEq (by rw [bv, bh])⟩
  | succ q =>
    have e := D.diagonal 0 q
    rw [Nat.zero_add] at e
    exact e


end Grid

/-- 增广映射将边缘复形识别为另一个方向的核，在取上同调后仍为同构。 -/
private theorem edge {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (d : ∀ n, A n →+ A (n+1)) (v : ∀ n, B n →+ B (n+1))
    (i : ∀ n, A n →+ B n) (inj : ∀ n, Function.Injective (i n))
    (nat : ∀ n x, i (n+1) (d n x) = v n (i n x))
    (P Z : ∀ n, AddSubgroup (B n)) (W : ∀ n, AddSubgroup (Z n))
    (im : ∀ n x, x ∈ P n ↔ ∃ y, i n y = x)
    (cycles : ∀ n x, x ∈ Z n ↔ x ∈ P n ∧ v n x = 0)
    (w0 : W 0 = ⊥)
    (ws : ∀ n (x : Z (n+1)), x ∈ W (n+1) ↔ ∃ y ∈ P n, v n y = x.val)
    (n : ℕ) : Nonempty (H d n ≃+ (Z n ⧸ W n)) := by
  let f : (d n).ker →+ Z n :=
    ((i n).comp (d n).ker.subtype).codRestrict _ fun x =>
      (cycles n (i n x.val)).mpr ⟨(im n _).mpr ⟨x.val, rfl⟩, by
        rw [← nat, show d n x.val = 0 from x.property, map_zero]⟩
  refine spanIso (boundaries d n) (W n) (AddMonoidHom.id _) f Function.surjective_id ?_ ?_
  · intro x
    obtain ⟨hx, hz⟩ := (cycles n x.val).mp x.property
    obtain ⟨y, hy⟩ := (im n _).mp hx
    have h : d n y = 0 := inj (n+1) (by rw [nat, hy, hz, map_zero])
    exact ⟨⟨y, h⟩, Subtype.ext hy⟩
  · intro x
    change x ∈ boundaries d n ↔ f x ∈ W n
    dsimp [f]
    cases n with
    | zero =>
      rw [boundaries, w0, AddSubgroup.mem_bot, AddSubgroup.mem_bot]
      constructor
      · intro h
        rw [h, map_zero]
      · intro h
        apply Subtype.ext
        apply inj 0
        exact (congrArg Subtype.val h).trans (map_zero (i 0)).symm
    | succ n =>
      rw [ws, boundaries]
      change (∃ y, d n y = x.val) ↔ ∃ y ∈ P n, v n y = i (n+1) x.val
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨i n y, (im n _).mpr ⟨y, rfl⟩, by rw [← nat, hy]⟩
      · rintro ⟨y, hy, he⟩
        obtain ⟨z, rfl⟩ := (im n _).mp hy
        exact ⟨z, inj (n+1) ((nat n z).trans he)⟩

variable {R X I : Type} [CommRing R] (S : System R X) (U : I → Set X)

private def vert (p q : ℕ) : C S U p q →+ C S U p (q+1) where
  toFun f t := (S.F (meet U t)).d q (f t)
  map_zero' := by funext t; exact map_zero _
  map_add' x y := by funext t; exact map_add _ _ _

private def double (L : LocalResolution S U) (A : CechAcyclic S U) : Grid where
  G := C S U
  h := delta S U
  v := vert S U
  hh p q x := (A.exact p q _).mpr ⟨x, rfl⟩
  vv p q x := by
    funext t
    exact Subtype.ext ((S.F (meet U t)).square (x t).val)
  comm p q x := by
    funext t
    simp only [delta, vert, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
      map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun y => ((-1 : ℤ)^i.val) • y)
      (S.res_d (U := meet U t) (V := meet U (t ∘ i.succAbove))
        (fun _ hx j => hx (i.succAbove j)) q (x (t ∘ i.succAbove)))
  row p q x := (A.exact p q x).mp
  col p q x hx := by
    have Ht := fun t => L.exact p t q (x t) (congrFun hx t)
    choose y hy using Ht
    exact ⟨y, funext hy⟩

private def constants (L : LocalResolution S U) (p : ℕ) : Nerve R U p →+ C S U p 0 where
  toFun f t := L.unit (meet U t) (f t)
  map_zero' := by funext t; exact map_zero _
  map_add' x y := by funext t; exact map_add _ _ _

private theorem constants_comm (L : LocalResolution S U) (p : ℕ) (f : Nerve R U p) :
    constants S U L (p+1) (cech R U p f) = delta S U p 0 (constants S U L p f) := by
  funext t
  let a (i : Fin (p+2)) : K R (meet U t) :=
    fun h => f (t ∘ i.succAbove) ⟨h.down.mono (show meet U t ⊆ meet U (t ∘ i.succAbove) from
      fun _ hx j => hx (i.succAbove j))⟩
  have e : cech R U p f t = ∑ i : Fin (p+2), ((-1 : ℤ)^i.val) • a i := by
    funext h
    simp [cech, Finset.sum_apply, a]
  change L.unit (meet U t) (cech R U p f t) = _
  rw [e, map_sum]
  simp only [delta, constants, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun y => ((-1 : ℤ)^i.val) • y)
    (L.natural (V := meet U t) (W := meet U (t ∘ i.succAbove))
      (fun _ hx j => hx (i.succAbove j)) (f (t ∘ i.succAbove))).symm


private theorem compare (L : LocalResolution S U) (A : CechAcyclic S U) (n : ℕ) :
    Nonempty (H (S.F Set.univ).d n ≃+ H (cech R U) n) := by
  let D := double S U L A
  have left : Nonempty (H (S.F Set.univ).d n ≃+ (D.Z 0 n ⧸ D.bv 0 n)) := by
    refine edge (B := C S U 0) (S.F Set.univ).d (vert S U 0)
      (restrictAll S U) A.inj ?_ (fun q => (D.h 0 q).ker) (D.Z 0) (D.bv 0)
      A.glue (fun _ _ => Iff.rfl) ?_ (D.bv_iff 0) n
    · intro q x
      funext t
      exact S.res_d (Set.subset_univ (meet U t)) q x
    · rw [Grid.bv]
      rfl
  have right : Nonempty (H (cech R U) n ≃+ (D.Z n 0 ⧸ D.bh n 0)) := by
    refine edge (B := fun p => C S U p 0) (cech R U) (fun p => delta S U p 0)
      (constants S U L) ?_ (constants_comm S U L) (fun p => (D.v p 0).ker)
      (fun p => D.Z p 0) (fun p => D.bh p 0) ?_ (fun _ _ => and_comm) ?_
      (fun p => D.bh_iff p 0) n
    · intro p x y e
      exact funext fun t => L.inj p t (congrFun e t)
    · intro p x
      change vert S U p 0 x = 0 ↔ _
      constructor
      · intro hx
        have ht := fun t => (L.closed p t (x t)).mp (congrFun hx t)
        choose y hy using ht
        exact ⟨y, funext hy⟩
      · rintro ⟨y, rfl⟩
        exact funext fun t => (L.closed p t _).mpr ⟨y t, rfl⟩
    · rw [Grid.bh]
      rfl
  obtain ⟨a⟩ := left
  obtain ⟨b⟩ := D.across n
  obtain ⟨c⟩ := right
  exact ⟨a.trans (b.trans c.symm)⟩

/-- 先沿外代数的泛性质提升。用平方零验证恰当一次形式，再用生成条件
和分次 Leibniz 法则逐步扩展到全部元素。 -/
private theorem free_of_span (F : Forms R)
    (gen : Submodule.span F.A (Set.range F.der) = ⊤) : F.FreeOnDerivation := by
  intro B ringB algB b δ scal mul sq nil leib g one compat
  let f := ExteriorAlgebra.lift F.A ⟨g, fun m => sq (g m) (one m)⟩
  have fg (m : F.M) : f (ExteriorAlgebra.ι F.A m) = g m :=
    ExteriorAlgebra.lift_ι_apply _ _ _ _
  let Good (i : ℕ) (x : ExteriorAlgebra F.A F.M) :=
    f x ∈ b i ∧ f (F.D x) = δ (f x)
  have base (a : F.A) : Good 0 (algebraMap F.A _ a) := by
    unfold Good
    rw [F.extends_der, fg, f.commutes]
    exact ⟨scal a, compat a⟩
  have plus (i : ℕ) (x y : ExteriorAlgebra F.A F.M) (hx : Good i x) (hy : Good i y) :
      Good i (x + y) := by
    unfold Good
    rw [map_add, map_add, map_add, map_add, hx.2, hy.2]
    exact ⟨(b i).add_mem hx.1 hy.1, rfl⟩
  have prod (i j : ℕ) (x y : ExteriorAlgebra F.A F.M)
      (xm : x ∈ ⋀[F.A]^i F.M) (ym : y ∈ ⋀[F.A]^j F.M)
      (hx : Good i x) (hy : Good j y) : Good (i+j) (x * y) := by
    have dx : F.D (x*y) = F.D x * y + ((-1 : ℤ)^i) • (x * F.D y) :=
      F.leibniz i j ⟨x, xm⟩ ⟨y, ym⟩
    unfold Good
    rw [map_mul, dx, map_add, map_zsmul, map_mul, map_mul, hx.2, hy.2]
    exact ⟨mul i j _ _ hx.1 hy.1, (leib i j _ _ hx.1 hy.1).symm⟩
  have mem1 (m : F.M) : ExteriorAlgebra.ι F.A m ∈ ⋀[F.A]^1 F.M := by
    unfold ExteriorAlgebra.exteriorPower
    rw [pow_one]
    exact ⟨m, rfl⟩
  have gen1 (m : F.M) : Good 1 (ExteriorAlgebra.ι F.A m) := by
    have hm : m ∈ Submodule.span F.A (Set.range F.der) := gen.symm ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m h =>
      obtain ⟨a, rfl⟩ := h
      refine ⟨by rw [fg]; exact one _, ?_⟩
      rw [fg, compat, ← F.extends_der, F.square, nil, map_zero]
    | zero =>
      unfold Good
      simp
    | add m n _ _ hm hn =>
      rw [map_add]
      exact plus _ _ _ hm hn
    | smul a m _ hm =>
      rw [map_smul, Algebra.smul_def]
      exact prod 0 1 _ _ (Submodule.algebraMap_mem a) (mem1 m) (base a) hm
  have graded (n : ℕ) (x : ExteriorAlgebra F.A F.M) (hx : x ∈ ⋀[F.A]^n F.M) :
      Good n x := by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => exact base r
    | add x y i _ _ hx hy => exact plus i x y hx hy
    | mem_mul m hm i y hy ih =>
      obtain ⟨v, rfl⟩ := hm
      simpa only [Nat.add_comm 1] using prod 1 i _ y (mem1 v) hy (gen1 v) ih
  refine ⟨f, ⟨fg, fun n x => (graded n x.val x.property).1, ?_⟩, ?_⟩
  · intro x
    induction x using DirectSum.Decomposition.inductionOn fun i => ⋀[F.A]^i F.M with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | homogeneous h => exact (graded _ h.val h.property).2
  · intro f' hf
    apply ExteriorAlgebra.hom_ext
    exact LinearMap.ext fun m => (hf.1 m).trans (fg m).symm

end

end OMA.S_mo_338139_c2

theorem OMA.solution : type_of% @OMA.S_mo_338139_c2.main := by
  intro R X I inst S U
  refine ⟨fun V => OMA.S_mo_338139_c2.free_of_span (S.F V), ?_⟩
  intro _ L A n
  exact OMA.S_mo_338139_c2.compare S U L A n
