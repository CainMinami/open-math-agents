import OMAStatements.S_mo_87120_c2

open CategoryTheory hiding eval
open CategoryTheory.Limits
open OMA.S_mo_87120_c2

namespace MO87120

noncomputable section

-- 为每个有限集选取一个上界，同时控制其所有真子集先前选定的上界。
private theorem cofinalFinsets (P : Type) [PartialOrder P] [IsDirectedOrder P] [Nonempty P] :
    ∃ F : Finset P ⥤ P, F.Final := by
  classical
  have bound (s : Finset P) (r : ∀ t : Finset P, t ⊂ s → P) :
      ∃ x : P, (∀ a ∈ s, a ≤ x) ∧ (∀ t h, r t h ≤ x) := by
    let g : Set.Iio s → P := fun t => r t.1 t.2
    let := (Set.finite_Iio s).to_subtype
    obtain ⟨x, hx⟩ := (s.finite_toSet.union (Set.finite_range g)).bddAbove
    exact ⟨x, fun a ha => hx (Or.inl ha), fun t h => hx (Or.inr ⟨⟨t, h⟩, rfl⟩)⟩
  let H := fun s r => (bound s r).choose
  let f : Finset P → P := fun s => s.strongInductionOn (p := fun _ => P) H
  have spec (s : Finset P) : (∀ a ∈ s, a ≤ f s) ∧ (∀ t : Finset P, t ⊂ s → f t ≤ f s) := by
    have he : f s = H s (fun t _ => f t) :=
      Finset.strongInductionOn_eq (p := fun _ => P) s H
    rw [he]
    exact (bound s (fun t _ => f t)).choose_spec
  have mono : Monotone f := by
    intro s t h
    rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (spec t).2 s hlt
  exact ⟨mono.functor, mono.final_functor_iff.mpr
    (fun a => ⟨{a}, (spec {a}).1 a (by simp)⟩)⟩

variable {C : Type 1} [Category.{0} C] [HasBinaryCoproducts C]
  {J : Type} [SmallCategory J]

private theorem extendTests (h : FixedTests C) [IsCofiltered J] (X : J ⥤ C) (A : C) :
    PreservesLimit X (coprod.functor.obj A) := by
  obtain ⟨P, po, hd, hn, F, hF⟩ := IsFiltered.exists_directed Jᵒᵖ
  obtain ⟨G, hG⟩ := cofinalFinsets P
  let K := (G ⋙ F).leftOp
  have := h A P (K ⋙ X)
  exact Functor.Initial.preservesLimit_of_comp K

private def swap (A : C) : coprod.functor.obj A ≅ coprod.functor.flip.obj A :=
  NatIso.ofComponents (fun B => coprod.braiding A B) (by
    intro B B' f
    change coprod.map (𝟙 A) f ≫ (coprod.braiding A B').hom =
      (coprod.braiding A B).hom ≫ coprod.map f (𝟙 A)
    simp [coprod.braiding])

private theorem general [HasCofilteredLimits C] : Commutes C ↔ FixedTests C := by
  constructor
  · intro h A α X
    classical
    have := IsCofiltered.isConnected (Finset α)ᵒᵖ
    constructor
    intro t ht
    have e := h _ _ X (constCone _ A) t (isLimitConstCone _ A) ht
    exact (limit.isLimit _).nonempty_isLimit_iff_isIso_lift.mpr e
  · intro h I cat filt X Y s t hs ht
    have : ∀ A : C, PreservesLimit X (coprod.functor.flip.obj A) := fun A => by
      have := extendTests h X A
      exact preservesLimit_of_natIso X (swap A)
    have : ∀ A : C, PreservesLimit Y (coprod.functor.obj A) := extendTests h Y
    let d := (coprod.functor.mapCone₂ s t).whisker (Functor.diag I)
    have hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv (Functor.diag I) _).symm
      (isLimitOfPreserves₂ coprod.functor hs ht)
    let e : (Functor.diag I ⋙ Functor.uncurry.obj
        ((Functor.whiskeringLeft₂ C).obj X |>.obj Y |>.obj coprod.functor)) ≅ sums X Y :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro i j f
        change (coprod.map (X.map f) (𝟙 _) ≫ coprod.map (𝟙 _) (Y.map f)) ≫ 𝟙 _ =
          𝟙 _ ≫ coprod.map (X.map f) (Y.map f)
        simp)
    have h' := (IsLimit.postcomposeHomEquiv e d).symm hd
    refine (limit.isLimit _).nonempty_isLimit_iff_isIso_lift.mp
      ⟨IsLimit.ofIsoLimit h' (Cone.ext (Iso.refl _) ?_)⟩
    intro i
    change (coprod.map (s.π.app i) (𝟙 _) ≫ coprod.map (𝟙 _) (t.π.app i)) ≫ 𝟙 _ =
      𝟙 _ ≫ coprod.map (s.π.app i) (t.π.app i)
    simp

variable {S : Theory} {A B D : Alg S}

private theorem hom_ext {f g : A ⟶ B} (h : ∀ x, run f x = run g x) : f = g := by
  change Hom A B at f g
  cases f
  cases g
  have e := funext h
  dsimp [run] at e
  cases e
  rfl

private theorem mapOp (f : A ⟶ B) (n) (o : S.sig n) (x) :
    run f (A.op n o x) = B.op n o (fun i => run f (x i)) :=
  Hom.map_op f n o x

private theorem apply_eq {f g : A ⟶ B} (e : f = g) (x : A.carrier) :
    run f x = run g x := congrArg (fun k => run k x) e

private theorem mapEval {σ : ℕ → Type} {U V W : Type}
    (a : ∀ n, σ n → (Fin n → U) → U) (b : ∀ n, σ n → (Fin n → V) → V)
    (f : U → V) (hf : ∀ n o xs, f (a n o xs) = b n o (fun i => f (xs i)))
    (ρ : W → U) (p : Term σ W) :
    f (eval a ρ p) = eval b (fun w => f (ρ w)) p := by
  induction p with
  | var => rfl
  | app o xs ih =>
    rw [eval, eval, hf]
    exact congrArg _ (funext ih)

private abbrev Threads (X : J ⥤ Alg S) :=
  { x : ∀ i, (X.obj i).carrier // ∀ ⦃i j⦄ (f : i ⟶ j), run (X.map f) (x i) = x j }

private def threadOp (X : J ⥤ Alg S) (n) (o : S.sig n) (x : Fin n → Threads X) :
    Threads X :=
  ⟨fun j => (X.obj j).op n o (fun k => (x k).val j), by
    intro i j f
    rw [mapOp]
    exact congrArg _ (funext fun k => (x k).property f)⟩

private abbrev threadAlg (X : J ⥤ Alg S) : Alg S where
  carrier := Threads X
  op := threadOp X
  sound := by
    intro e he ρ
    apply Subtype.ext
    funext i
    have m := mapEval (threadOp X) (X.obj i).op (fun x => x.val i)
      (by intros; rfl) ρ
    exact (m e.1).trans (((X.obj i).sound e he _).trans (m e.2).symm)

private def threadCone (X : J ⥤ Alg S) : Cone X where
  pt := threadAlg X
  π :=
    { app := fun i => (⟨fun x => x.val i, by intros; rfl⟩ : Hom (threadAlg X) (X.obj i))
      naturality := by
        intro i j f
        apply hom_ext
        intro x
        exact (x.property f).symm }

private theorem realizeLimit {X : J ⥤ Alg S} {s : Cone X} (hs : Realizes s) :
    Nonempty (IsLimit s) := by
  have liftElem (t : Cone X) (x : t.pt.carrier) := hs (fun i => run (t.π.app i) x)
    (fun _ _ f => apply_eq (t.w f) x)
  let l (t : Cone X) (x : t.pt.carrier) := (liftElem t x).exists.choose
  have fac (t : Cone X) (x : t.pt.carrier) (i : J) :
      run (s.π.app i) (l t x) = run (t.π.app i) x := (liftElem t x).exists.choose_spec i
  have op (t : Cone X) (n) (o : S.sig n) (x : Fin n → t.pt.carrier) :
      l t (t.pt.op n o x) = s.pt.op n o (fun k => l t (x k)) := by
    apply (liftElem t (t.pt.op n o x)).unique (fac _ _)
    intro i
    exact (mapOp (s.π.app i) n o _).trans
      ((congrArg _ (funext fun k => fac t (x k) i)).trans (mapOp (t.π.app i) n o x).symm)
  refine ⟨{ lift := fun t => (⟨l t, op t⟩ : Hom t.pt s.pt)
            fac := fun t i => hom_ext (fun x => fac t x i)
            uniq := ?_ }⟩
  intro t m hm
  apply hom_ext
  intro x
  exact (liftElem t x).unique (fun i => apply_eq (hm i) x) (fac t x)

private theorem threadRealizes (X : J ⥤ Alg S) : Realizes (threadCone X) := by
  intro x hx
  exact ⟨⟨x, hx⟩, fun i => rfl, fun y hy => Subtype.ext (funext hy)⟩

private theorem realizes_iff {X : J ⥤ Alg S} (s : Cone X) :
    Realizes s ↔ Nonempty (IsLimit s) := by
  refine ⟨realizeLimit, ?_⟩
  rintro ⟨hs⟩
  have ht := threadRealizes X
  obtain ⟨h⟩ := realizeLimit ht
  let e := hs.conePointUniqueUpToIso h
  intro x hx
  obtain ⟨y, hy, uy⟩ := ht x hx
  refine ⟨run e.inv y, fun i => (apply_eq (hs.conePointUniqueUpToIso_inv_comp h i) y).trans
    (hy i), ?_⟩
  intro z hz
  have ez : run e.hom z = y :=
    uy _ fun i => (apply_eq (hs.conePointUniqueUpToIso_hom_comp h i) z).trans (hz i)
  rw [← ez]
  exact (apply_eq e.hom_inv_id z).symm

private theorem algLimits (T : Theory) : HasCofilteredLimits (Alg T) := by
  constructor
  intro I cat filt
  constructor
  intro X
  have ht := threadRealizes X
  exact HasLimit.mk ⟨_, (realizeLimit ht).some⟩

-- 把混合项按所有共同目标中的取值取商，构造任意等式理论的二元余积。
private def sem (A B : Alg S) : Setoid (Mixed A B) where
  r := Agree
  iseqv := {
    refl := fun _ _ _ _ => rfl
    symm := fun h D u v => (h D u v).symm
    trans := fun h k D u v => (h D u v).trans (k D u v) }

private abbrev Q (A B : Alg S) := Quotient (sem A B)

private def interpret (u : A ⟶ D) (v : B ⟶ D) : Q A B → D.carrier :=
  Quotient.lift (value u v) (fun _ _ h => h D u v)

private theorem qext (x y : Q A B)
    (h : ∀ (D : Alg S) (u : A ⟶ D) (v : B ⟶ D), interpret u v x = interpret u v y) :
    x = y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ p q => exact Quotient.sound h

private def qop (A B : Alg S) (n) (o : S.sig n) (x : Fin n → Q A B) : Q A B :=
  Quotient.mk _ (.app o (fun i => (x i).out))

private theorem interpret_op (u : A ⟶ D) (v : B ⟶ D) (n) (o : S.sig n) (x : Fin n → Q A B) :
    interpret u v (qop A B n o x) = D.op n o (fun i => interpret u v (x i)) := by
  change D.op n o (fun i => interpret u v (Quotient.mk _ (x i).out)) = _
  simp only [Quotient.out_eq]

private def freeSum (A B : Alg S) : Alg S where
  carrier := Q A B
  op := qop A B
  sound := by
    intro e he ρ
    apply qext
    intro D u v
    have m := mapEval (qop A B) D.op (interpret u v) (interpret_op u v) ρ
    exact (m e.1).trans ((D.sound e he _).trans (m e.2).symm)

private def qleft (A B : Alg S) : A ⟶ freeSum A B :=
  (⟨fun a => Quotient.mk (sem A B) (.var (.inl a)), by
    intro n o x
    apply qext
    intro D u v
    exact (mapOp u n o x).trans (interpret_op u v n o
      (fun i => Quotient.mk _ (.var (.inl (x i))))).symm⟩ : Hom A (freeSum A B))

private def qright (A B : Alg S) : B ⟶ freeSum A B :=
  (⟨fun b => Quotient.mk (sem A B) (.var (.inr b)), by
    intro n o x
    apply qext
    intro D u v
    exact (mapOp v n o x).trans (interpret_op u v n o
      (fun i => Quotient.mk _ (.var (.inr (x i))))).symm⟩ : Hom B (freeSum A B))

private theorem qapp (n) (o : S.sig n) (t : Fin n → Mixed A B) :
    Quotient.mk (sem A B) (.app o t) =
      qop A B n o (fun i => Quotient.mk _ (t i)) := by
  apply qext
  intro D u v
  exact (interpret_op u v n o (fun i => Quotient.mk _ (t i))).symm

private theorem algSums (T : Theory) : HasBinaryCoproducts (Alg T) := by
  have pairSum (A B : Alg T) : HasColimit (pair A B) := by
    let desc (s : BinaryCofan A B) : freeSum A B ⟶ s.pt :=
      (⟨interpret s.inl s.inr, interpret_op s.inl s.inr⟩ : Hom _ _)
    refine HasColimit.mk ⟨_, BinaryCofan.isColimitMk
      (inl := qleft A B) (inr := qright A B) desc
      (fun s => hom_ext (fun x => rfl)) (fun s => hom_ext (fun x => rfl)) ?_⟩
    intro s m hl hr
    apply hom_ext
    intro x
    change Q A B at x
    induction x using Quotient.inductionOn with
    | _ p =>
      change run m (Quotient.mk (sem A B) p) = value s.inl s.inr p
      induction p with
      | var a =>
        cases a with
        | inl a => exact apply_eq hl a
        | inr b => exact apply_eq hr b
      | @app n o t ih =>
        rw [qapp]
        exact (mapOp m n o (fun i => Quotient.mk (sem A B) (t i))).trans
          (congrArg _ (funext ih))
  have : ∀ {X Y : Alg T}, HasColimit (pair X Y) := fun {X Y} => pairSum X Y
  exact hasBinaryCoproducts_of_hasColimit_pair (Alg T)

variable [HasBinaryCoproducts (Alg S)]

private def rep (p : Mixed A B) : (A ⨿ B).carrier :=
  value coprod.inl coprod.inr p

-- 混合项的像构成子代数。两支嵌入都经过它，故它就是整个余积。
private theorem spans (A B : Alg S) : Function.Surjective (rep (A := A) (B := B)) := by
  let R := Set.range (rep (A := A) (B := B))
  let op (n) (o : S.sig n) (x : Fin n → R) : R :=
    ⟨(A ⨿ B).op n o (fun i => (x i).val), by
      choose t ht using fun i => (x i).property
      refine ⟨Term.app o t, ?_⟩
      change (A ⨿ B).op n o (fun i => rep (t i)) = _
      exact congrArg _ (funext ht)⟩
  let D : Alg S := {
    carrier := R
    op := op
    sound := by
      intro e he ρ
      apply Subtype.ext
      have m := mapEval op (A ⨿ B).op (fun x => x.val) (by intros; rfl) ρ
      exact (m e.1).trans (((A ⨿ B).sound e he _).trans (m e.2).symm) }
  let inc : D ⟶ A ⨿ B := (⟨fun x => x.val, by intros; rfl⟩ : Hom D (A ⨿ B))
  let l : A ⟶ D := (⟨fun x => ⟨run coprod.inl x, .var (.inl x), rfl⟩,
    fun n o x => Subtype.ext (mapOp (coprod.inl : A ⟶ A ⨿ B) n o x)⟩ : Hom A D)
  let r : B ⟶ D := (⟨fun x => ⟨run coprod.inr x, .var (.inr x), rfl⟩,
    fun n o x => Subtype.ext (mapOp (coprod.inr : B ⟶ A ⨿ B) n o x)⟩ : Hom B D)
  have h : coprod.desc l r ≫ inc = 𝟙 _ := by
    rw [coprod.desc_comp]
    exact coprod.desc_inl_inr
  intro x
  have hx : (run (coprod.desc l r) x).val = x := apply_eq h x
  exact Eq.mp (congrArg R hx) (run (coprod.desc l r) x).property

private theorem run_rep (f : A ⨿ B ⟶ D) (p : Mixed A B) :
    run f (rep p) = value (coprod.inl ≫ f) (coprod.inr ≫ f) p := by
  unfold rep value
  rw [mapEval _ _ _ (mapOp f)]
  congr 1
  funext x
  cases x <;> rfl

private theorem descend (u : A ⟶ D) (v : B ⟶ D) (p : Mixed A B) :
    run (coprod.desc u v) (rep p) = value u v p := by
  rw [run_rep, coprod.inl_desc, coprod.inr_desc]

private theorem agree_iff (p q : Mixed A B) : Agree p q ↔ rep p = rep q := by
  refine ⟨fun h => h _ coprod.inl coprod.inr, ?_⟩
  intro h D u v
  rw [← descend, ← descend u v q, h]

private theorem stage_iff {B' : Alg S} (f : B ⟶ B') (p : Mixed A B) (q : Mixed A B') :
    AtStage f p q ↔ run (coprod.map (𝟙 A) f) (rep p) = rep q := by
  constructor
  · intro h
    rw [run_rep, coprod.inl_map, coprod.inr_map, Category.id_comp]
    exact h _ coprod.inl coprod.inr
  · intro h D u v
    have e := congrArg (run (coprod.desc u v)) h
    change run (coprod.map (𝟙 A) f ≫ coprod.desc u v) (rep p) =
      run (coprod.desc u v) (rep q) at e
    rwa [coprod.map_desc, Category.id_comp, descend, descend] at e

private theorem detect_iff {B' : Alg S} (f : B ⟶ B') (p q : Mixed A B) :
    (∀ (D : Alg S) (u : A ⟶ D) (v : B' ⟶ D), value u (f ≫ v) p = value u (f ≫ v) q) ↔
    run (coprod.map (𝟙 A) f) (rep p) = run (coprod.map (𝟙 A) f) (rep q) := by
  obtain ⟨r, hr⟩ := spans A B' (run (coprod.map (𝟙 A) f) (rep q))
  have hq := (stage_iff f q r).mpr hr.symm
  rw [← hr, ← stage_iff]
  exact ⟨fun h D u v => (h D u v).trans (hq D u v),
    fun h D u v => (h D u v).trans (hq D u v).symm⟩

private theorem algebraic [HasCofilteredLimits (Alg S)] :
    Commutes (Alg S) ↔ TermTests S := by
  rw [general]
  constructor
  · intro h A α X s hs
    have := h A α X
    obtain ⟨lim⟩ := (realizes_iff s).mp hs
    have H := (realizes_iff ((coprod.functor.obj A).mapCone s)).mpr
      ⟨isLimitOfPreserves _ lim⟩
    constructor
    · intro p q he
      apply (agree_iff p q).mpr
      let c := (coprod.functor.obj A).mapCone s
      apply (H (fun i => run (c.π.app i) (rep q))
        (fun _ _ f => apply_eq (c.w f) (rep q))).unique
      · exact fun i => (detect_iff (s.π.app i) p q).mp (he i)
      · exact fun _ => rfl
    · intro t ht
      obtain ⟨x, hx, _⟩ := H (fun i => rep (t i))
        (fun _ _ f => (stage_iff _ _ _).mp (ht f))
      obtain ⟨p, rfl⟩ := spans A s.pt x
      exact ⟨p, fun i => (stage_iff _ _ _).mpr (hx i)⟩
  · intro h A α X
    constructor
    intro s hs
    obtain ⟨sep, lift⟩ := h A α X s ((realizes_iff s).mpr ⟨hs⟩)
    apply realizeLimit
    intro x hx
    choose t ht using fun i => spans A (X.obj i) (x i)
    have coh : ∀ ⦃i j⦄ (f : i ⟶ j), AtStage (X.map f) (t i) (t j) := by
      intro i j f
      apply (stage_iff _ _ _).mpr
      rw [ht i, ht j]
      exact hx f
    obtain ⟨p, hp⟩ := lift t coh
    have fp (i) : run (coprod.map (𝟙 A) (s.π.app i)) (rep p) = x i :=
      ((stage_iff _ _ _).mp (hp i)).trans (ht i)
    refine ⟨rep p, fp, ?_⟩
    intro y hy
    obtain ⟨q, rfl⟩ := spans A s.pt y
    apply (agree_iff q p).mp
    apply sep
    intro i
    exact (detect_iff (s.π.app i) q p).mpr ((hy i).trans (fp i).symm)

end
end MO87120

theorem OMA.solution : type_of% @OMA.S_mo_87120_c2.main := by
  constructor
  · intro D cat sums lim
    exact MO87120.general
  · intro S
    refine ⟨MO87120.algSums S, MO87120.algLimits S, ?_⟩
    intro sums lim
    exact MO87120.algebraic
