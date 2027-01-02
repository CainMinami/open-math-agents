import OMAStatements.S_mo_472288_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_472288_c2
noncomputable section
namespace Recognition

variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma fixedBase (σ : L ≃ₐ[K] L) : twist K L σ ≫ base K L = base K L := by
  unfold twist base
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact σ.commutes a

lemma twistOne : twist K L 1 = 𝟙 _ :=
  Spec.map_id _

section
variable [IsGalois K L]

/- 两个取值于同一域的 K-嵌入恰好相差一个 Galois 自同构。 -/
lemma fieldPoint {k : Type} [Field k] (a b : pt k ⟶ pt L)
    (e : a ≫ base K L = b ≫ base K L) :
    ∃! σ : L ≃ₐ[K] L, a ≫ twist K L σ = b := by
  obtain ⟨u, rfl⟩ : ∃ u, Spec.map u = a := ⟨_, Spec.map_preimage _⟩
  obtain ⟨v, rfl⟩ : ∃ v, Spec.map v = b := ⟨_, Spec.map_preimage _⟩
  unfold base at e
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at e
  let : Algebra L k := u.hom.toAlgebra
  let : Algebra K k := (u.hom.comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : L →ₐ[K] k := { v.hom with
    commutes' := fun x => congrArg (fun w : CommRingCat.of K ⟶ CommRingCat.of k => w.hom x) e.symm }
  let r := Normal.algHomEquivAut K k L
  refine ⟨r f, ?_, ?_⟩
  · dsimp only [twist]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact DFunLike.congr_fun (r.symm_apply_apply f) x
  · intro σ h
    apply r.symm.injective
    rw [r.symm_apply_apply]
    unfold twist at h
    rw [← Spec.map_comp, Spec.map_injective.eq_iff] at h
    ext x
    exact congrArg (fun w : CommRingCat.of L ⟶ CommRingCat.of k => w.hom x) h

end
variable {T : Scheme.{0}} (l : T ⟶ pt L)

def graph (σ : L ≃ₐ[K] L) : T ⟶ pullback (l ≫ base K L) (base K L) :=
  pullback.lift (𝟙 _) (l ≫ twist K L σ) (by rw [Category.id_comp, Category.assoc, fixedBase])

@[local simp]
lemma graphFst (σ : L ≃ₐ[K] L) :
    graph l σ ≫ pullback.fst _ _ = 𝟙 T := pullback.lift_fst ..

@[local simp]
lemma graphSnd (σ : L ≃ₐ[K] L) :
    graph l σ ≫ pullback.snd _ _ = l ≫ twist K L σ := pullback.lift_snd ..

@[local simp]
lemma graphFst_assoc (σ : L ≃ₐ[K] L) {U : Scheme.{0}} (g : T ⟶ U) :
    graph l σ ≫ pullback.fst _ _ ≫ g = g := by
  rw [← Category.assoc, graphFst, Category.id_comp]

variable [FiniteDimensional K L] [IsGalois K L]

instance graphOpen (σ : L ≃ₐ[K] L) : IsOpenImmersion (graph l σ) := by
  have : FormallyUnramified (base K L) := by
    apply (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
    exact RingHom.formallyUnramified_algebraMap.mpr
      (Algebra.FormallyUnramified.of_isSeparable K L)
  have : LocallyOfFiniteType (base K L) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (Module.Finite.finiteType L)
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr le_rfl
  apply P.of_postcomp (W' := P.diagonal) _ (pullback.fst _ _)
  · apply P.diagonal.pullback_fst
    change IsOpenImmersion (pullback.diagonal (base K L))
    infer_instance
  · rw [graphFst]
    exact P.id_mem _

omit [FiniteDimensional K L] [IsGalois K L] in
lemma graphRelation {R : Scheme.{0}} (r : R ⟶ pullback (l ≫ base K L) (base K L))
    (σ : L ≃ₐ[K] L) (w : R ⟶ T) (h : w ≫ graph l σ = r) :
    ((r ≫ pullback.fst _ _) ≫ l) ≫ twist K L σ = r ≫ pullback.snd _ _ := by
  subst r
  simp only [Category.assoc, graphFst_assoc, graphSnd]

omit [FiniteDimensional K L] [IsGalois K L] in
lemma graphBase {R : Scheme.{0}} (r : R ⟶ pullback (l ≫ base K L) (base K L)) :
    ((r ≫ pullback.fst _ _) ≫ l) ≫ base K L = (r ≫ pullback.snd _ _) ≫ base K L := by
  simp only [Category.assoc, pullback.condition]

lemma graphAt (z : ↥(pullback (l ≫ base K L) (base K L))) :
    ∃! σ : L ≃ₐ[K] L, z ∈ (graph l σ).opensRange := by
  let r := (pullback (l ≫ base K L) (base K L)).fromSpecResidueField z
  let a := r ≫ pullback.fst _ _
  let b := r ≫ pullback.snd _ _
  obtain ⟨σ, hs, hu⟩ := fieldPoint (K := K) (a ≫ l) b
    (graphBase l r)
  have hr : a ≫ graph l σ = r := by
    apply pullback.hom_ext
    · rw [Category.assoc, graphFst, Category.comp_id]
    · rw [Category.assoc, graphSnd, ← Category.assoc]
      exact hs
  refine ⟨σ, ?_, ?_⟩
  · have hz : z ∈ Set.range r := by rw [Scheme.range_fromSpecResidueField]; simp
    rw [← hr] at hz
    obtain ⟨w, hw⟩ := hz
    exact ⟨a w, hw⟩
  · intro τ ht
    have sub : Set.range r ⊆ Set.range (graph l τ) := by
      rw [Scheme.range_fromSpecResidueField]
      exact Set.singleton_subset_iff.mpr ht
    apply hu
    have eq := IsOpenImmersion.lift_fac (graph l τ) r sub
    exact graphRelation l r τ _ eq

/-- 对任意 L-概形 T，各个共轭图像把 T ×_K L 分解成 T 的不交并。 -/
lemma splitCover :
    Nonempty (IsColimit (Cofan.mk _ (graph (K := K) l))) := by
  apply nonempty_isColimit_cofanMk_of
  · rw [eq_top_iff]
    intro z _
    obtain ⟨σ, hs, _⟩ := graphAt (K := K) l z
    exact (le_iSup (fun τ => (graph l τ).opensRange) σ : _ ≤ _) hs
  · intro σ τ h
    rw [Function.onFun, disjoint_iff]
    apply le_bot_iff.mp
    intro z hz
    exact (h ((graphAt l z).unique hz.1 hz.2)).elim

section Descent

variable {B E U V : Scheme.{0}} {p : E ⟶ B} {X : Over B}
  (D : Candidate p X) {t : T ⟶ B} {u : U ⟶ B} {v : V ⟶ B}

def extend (p : E ⟶ B) (a : U ⟶ T) (ha : a ≫ t = u) : pullback u p ⟶ pullback t p :=
  pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, ha, pullback.condition])

@[local simp]
lemma extendFst (a : U ⟶ T) (ha : a ≫ t = u) :
    extend p a ha ≫ pullback.fst t p = pullback.fst u p ≫ a := pullback.lift_fst ..

@[local simp]
lemma extendSnd (a : U ⟶ T) (ha : a ≫ t = u) :
    extend p a ha ≫ pullback.snd t p = pullback.snd u p := pullback.lift_snd ..

@[local simp]
lemma extendFst_assoc (a : U ⟶ T) (ha : a ≫ t = u) (g : T ⟶ V) :
    extend p a ha ≫ pullback.fst t p ≫ g = pullback.fst u p ≫ a ≫ g := by
  rw [← Category.assoc, extendFst, Category.assoc]

lemma extendComp (a : U ⟶ T) (ha : a ≫ t = u) (b : V ⟶ U) (hb : b ≫ u = v) :
    extend p b hb ≫ extend p a ha =
      extend p (b ≫ a) (by rw [Category.assoc, ha, hb] : (b ≫ a) ≫ t = v) := by
  apply pullback.hom_ext <;> simp

lemma extendEq (a : U ⟶ T) (ha : a ≫ t = u) (b : U ⟶ T) (hb : b ≫ t = u)
    (h : a = b) : extend p a ha = extend p b hb := by subst b; rfl

/-- 在 S ×_K L 上解表示问题，用唯一性得到下降相容性，再沿第一投影下降。 -/
lemma descend [QuasiCompact p] [Flat p] [Surjective p]
    (localRep : ∀ (S : Scheme.{0}) (s : S ⟶ B) (j : S ⟶ E), s = j ≫ p → RepresentsAt D s) :
    Weil D := by
  intro S s y hy
  let a := pullback.fst s p
  let b := pullback.snd s p
  let u := a ≫ s
  have hu : u = b ≫ p := pullback.condition
  let d := extend p a (rfl : a ≫ s = u)
  have hd : (d ≫ y) ≫ D.Y.hom = pullback.snd u p := by
    rw [Category.assoc, hy]; exact extendSnd _ _
  have H := localRep _ u b hu (d ≫ y) hd
  obtain ⟨x, ⟨hx, ex⟩, uniq⟩ := H
  change extend p x hx ≫ D.q = d ≫ y at ex
  have compat : ∀ {R : Scheme.{0}} (f g : R ⟶ pullback s p), f ≫ a = g ≫ a →
      f ≫ x = g ≫ x := by
    intro R f g h
    let v := f ≫ u
    have hf : f ≫ u = v := rfl
    have hg : g ≫ u = v := by unfold v u; rw [← Category.assoc, ← Category.assoc, h]
    have hv : v = (f ≫ b) ≫ p := by unfold v; rw [hu, Category.assoc]
    have ed : extend p f hf ≫ d = extend p g hg ≫ d := by
      unfold d
      rw [extendComp, extendComp]
      exact extendEq _ _ _ _ h
    have he : ((extend p f hf ≫ d) ≫ y) ≫ D.Y.hom = pullback.snd v p := by
      rw [Category.assoc, Category.assoc, hy, show d ≫ pullback.snd s p = pullback.snd u p from extendSnd _ _, extendSnd]
    apply (localRep _ v _ hv _ he).unique
    · have hfx : (f ≫ x) ≫ X.hom = v := by rw [Category.assoc, hx, hf]
      refine ⟨hfx, ?_⟩
      change extend p (f ≫ x) hfx ≫ D.q = _
      rw [← extendComp x hx f hf, Category.assoc, ex, Category.assoc]
    · have hgx : (g ≫ x) ≫ X.hom = v := by rw [Category.assoc, hx, hg]
      refine ⟨hgx, ?_⟩
      change extend p (g ≫ x) hgx ≫ D.q = _
      rw [← extendComp x hx g hg, Category.assoc, ex, ed, Category.assoc]
  have : EffectiveEpi a := by unfold a; infer_instance
  let m := EffectiveEpi.desc a x compat
  have hm : a ≫ m = x := EffectiveEpi.fac a x compat
  have hm' : m ≫ X.hom = s := by rw [← cancel_epi a, ← Category.assoc, hm, hx]
  refine ⟨m, ⟨hm', ?_⟩, ?_⟩
  · let i : pullback s p ⟶ pullback u p := pullback.lift (𝟙 _) b (by rw [Category.id_comp, hu])
    have i₁ : i ≫ pullback.fst u p = 𝟙 _ := pullback.lift_fst ..
    have i₂ : i ≫ pullback.snd u p = b := pullback.lift_snd ..
    have hi : i ≫ d = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, show d ≫ pullback.fst s p = pullback.fst u p ≫ a from extendFst _ _,
          ← Category.assoc, i₁, Category.id_comp]
      · rw [Category.assoc, show d ≫ pullback.snd s p = pullback.snd u p from extendSnd _ _,
          i₂, Category.id_comp]
    have hi' : i ≫ extend p x hx = extend p m hm' := by
      apply pullback.hom_ext
      · rw [Category.assoc, extendFst, extendFst]
        rw [← Category.assoc, i₁, Category.id_comp, ← hm]
      · rw [Category.assoc, extendSnd, extendSnd, i₂]
    change extend p m hm' ≫ D.q = y
    rw [← hi', Category.assoc, ex, ← Category.assoc, hi, Category.id_comp]
  · rintro n ⟨hn, en⟩
    change extend p n hn ≫ D.q = y at en
    rw [← cancel_epi a, hm]
    apply uniq
    have hn' : (a ≫ n) ≫ X.hom = u := by rw [Category.assoc, hn]
    refine ⟨hn', ?_⟩
    change extend p (a ≫ n) hn' ≫ D.q = d ≫ y
    rw [← extendComp n hn a (rfl : a ≫ s = u), Category.assoc, en]

end Descent

variable {X Z : Over (pt K)} (D : Candidate (base K L) X)

/-- X_L 是所有共轭因子的乘积。用对任意 L-概形 T 的乘积泛性质表述，
其中 x 与 l 一起确定 T → X_L，第 σ 个投影把 l 换成 l ≫ Spec σ。 -/
def ProductPoints {A : Over (pt K)} (D : Candidate (base K L) A) : Prop :=
  ∀ (T : Scheme.{0}) (l : T ⟶ pt L) (y : (L ≃ₐ[K] L) → (T ⟶ D.Y.left)),
    (∀ σ, y σ ≫ D.Y.hom = l ≫ twist K L σ) →
    ∃! x : T ⟶ A.left, x ≫ A.hom = l ≫ base K L ∧
      ∀ σ, ∃ h : x ≫ A.hom = (l ≫ twist K L σ) ≫ base K L,
        pullback.lift x (l ≫ twist K L σ) h ≫ D.q = y σ

set_option maxHeartbeats 500000 in
lemma components (y : pullback (l ≫ base K L) (base K L) ⟶ D.Y.left)
    (ys : (L ≃ₐ[K] L) → (T ⟶ D.Y.left))
    (e : ∀ σ, graph l σ ≫ y = ys σ) (x : T ⟶ X.left) :
    (∃ h : x ≫ X.hom = l ≫ base K L, extend (base K L) x h ≫ D.q = y) ↔
    x ≫ X.hom = l ≫ base K L ∧
      ∀ σ, ∃ h : x ≫ X.hom = (l ≫ twist K L σ) ≫ base K L,
        pullback.lift x (l ≫ twist K L σ) h ≫ D.q = ys σ := by
  have comp (h : x ≫ X.hom = l ≫ base K L) (σ : L ≃ₐ[K] L)
      (hs : x ≫ X.hom = (l ≫ twist K L σ) ≫ base K L) :
      graph l σ ≫ extend (base K L) x h = pullback.lift x (l ≫ twist K L σ) hs := by
    apply pullback.hom_ext
    · rw [Category.assoc, extendFst, graphFst_assoc]
      exact (pullback.lift_fst x (l ≫ twist K L σ) hs).symm
    · rw [Category.assoc, extendSnd, graphSnd]
      exact (pullback.lift_snd x (l ≫ twist K L σ) hs).symm
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h, fun σ => ⟨by rw [Category.assoc, fixedBase, h], ?_⟩⟩
    rw [← comp h, Category.assoc, e]
  · rintro ⟨h, hs⟩
    refine ⟨h, Cofan.IsColimit.hom_ext (splitCover l).some _ _ ?_⟩
    intro σ
    obtain ⟨w, hw⟩ := hs σ
    change graph l σ ≫ extend (base K L) x h ≫ D.q = graph l σ ≫ y
    rw [← Category.assoc, comp h σ w, hw, e]

lemma pointRecognition : Weil D ↔ ProductPoints D := by
  constructor
  · intro W S j ys hy
    let c := (splitCover (K := K) j).some
    let y := Cofan.IsColimit.desc c ys
    have e (σ) : graph j σ ≫ y = ys σ := Cofan.IsColimit.fac c ys σ
    have hey : y ≫ D.Y.hom = pullback.snd _ _ := by
      apply Cofan.IsColimit.hom_ext c
      intro σ
      change graph j σ ≫ y ≫ D.Y.hom = graph j σ ≫ pullback.snd _ _
      rw [← Category.assoc, e, hy, graphSnd]
    exact (existsUnique_congr (components j D y ys e)).mp (W S (j ≫ base K L) y hey)
  · intro P
    apply descend D
    rintro S s j rfl y hy
    let ys := fun σ => graph j σ ≫ y
    have e (σ) : ys σ ≫ D.Y.hom = j ≫ twist K L σ := by
      unfold ys
      rw [Category.assoc, hy, graphSnd]
    exact (existsUnique_congr (components j D y ys (fun _ => rfl))).mpr (P S j ys e)

/- 在 Y ×_L X_L 上，用 Y 坐标替换恒等分量，保留 X_L 的其余分量。
这样无需假设候选簇有 L-有理点。 -/
omit [FiniteDimensional K L] [IsGalois K L] in
lemma replaceOne (P : ProductPoints D) {S : Scheme.{0}} (a : S ⟶ D.Y.left)
    (b : S ⟶ pullback X.hom (base K L))
    (e : a ≫ D.Y.hom = b ≫ pullback.snd _ _) :
    ∃ w : S ⟶ pullback X.hom (base K L), w ≫ D.q = a := by
  classical
  let j := a ≫ D.Y.hom
  let x := b ≫ pullback.fst _ _
  have h (σ : L ≃ₐ[K] L) : x ≫ X.hom = (j ≫ twist K L σ) ≫ base K L := by
    unfold x j
    rw [Category.assoc, pullback.condition, Category.assoc (a ≫ D.Y.hom), fixedBase, e,
      Category.assoc]
  let ys := fun σ : L ≃ₐ[K] L =>
    if σ = 1 then a else pullback.lift x (j ≫ twist K L σ) (h σ) ≫ D.q
  have hy (σ) : ys σ ≫ D.Y.hom = j ≫ twist K L σ := by
    unfold ys
    split
    · next he => rw [he, twistOne, Category.comp_id]
    · rw [Category.assoc, D.comm]
      exact pullback.lift_snd ..
  obtain ⟨m, ⟨_, hm⟩, _⟩ := P S j ys hy
  obtain ⟨h₁, he⟩ := hm 1
  exact ⟨_, he.trans (if_pos rfl)⟩

omit [FiniteDimensional K L] [IsGalois K L] in
lemma morphism (F : Candidate (base K L) Z) (f : X ⟶ Z) (V : Variety X)
    (P : ProductPoints D) : Induced D F f ↔ FiberTest D F f := by
  constructor
  · rintro ⟨g, hg⟩
    unfold FiberTest
    rw [← hg, ← Category.assoc, ← Category.assoc, pullback.condition]
  intro test
  let k := change (base K L) f ≫ F.q
  have same {U : Scheme.{0}} (u v : U ⟶ pullback X.hom (base K L))
      (e : u ≫ D.q = v ≫ D.q) : u ≫ k = v ≫ k := by
    let d := pullback.lift u v e
    have e₁ : d ≫ pullback.fst D.q D.q = u := pullback.lift_fst ..
    have e₂ : d ≫ pullback.snd D.q D.q = v := pullback.lift_snd ..
    change pullback.fst D.q D.q ≫ k = pullback.snd D.q D.q ≫ k at test
    exact (congrArg (fun z => z ≫ k) e₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (d ≫ ·) test).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ k) e₂))))
  let t := pullback.snd X.hom (base K L)
  let a := pullback.fst D.Y.hom t
  let b := pullback.snd D.Y.hom t
  obtain ⟨w, hw⟩ := replaceOne D P a b pullback.condition
  have : IsIntegral X.left := V.1
  have : QuasiCompact X.hom := V.2.2.2
  have : Surjective X.hom := by infer_instance
  have : Flat X.hom := by infer_instance
  have : EffectiveEpi a := by unfold a t; infer_instance
  have compat : ∀ {R : Scheme.{0}} (u v : R ⟶ pullback D.Y.hom t),
      u ≫ a = v ≫ a → u ≫ w ≫ k = v ≫ w ≫ k := by
    intro R u v h
    rw [← Category.assoc u w k, ← Category.assoc v w k]
    apply same
    rw [Category.assoc, Category.assoc, hw, h]
  let g := EffectiveEpi.desc a (w ≫ k) compat
  have hg : a ≫ g = w ≫ k := EffectiveEpi.fac a _ compat
  have hk : k ≫ F.Y.hom = t := by
    unfold k
    rw [Category.assoc, F.comm]
    exact pullback.lift_snd ..
  have eg : g ≫ F.Y.hom = D.Y.hom := by
    rw [← cancel_epi a, ← Category.assoc, hg, Category.assoc, hk, ← hw, Category.assoc, D.comm]
  refine ⟨Over.homMk g eg, ?_⟩
  let i : pullback X.hom (base K L) ⟶ pullback D.Y.hom t :=
    pullback.lift D.q (𝟙 _) (by rw [Category.id_comp]; exact D.comm)
  have hi : i ≫ a = D.q := pullback.lift_fst ..
  change D.q ≫ g = k
  calc
    D.q ≫ g = i ≫ a ≫ g := by rw [← Category.assoc, hi]
    _ = (i ≫ w) ≫ k := by rw [hg, Category.assoc]
    _ = 𝟙 _ ≫ k := same _ _ (by rw [Category.assoc, hw, hi, Category.id_comp])
    _ = k := Category.id_comp _

/- 将共轭分量的泛性质转化成切片范畴中单个比较态射的可逆性。 -/
section Comparison

omit [FiniteDimensional K L] [IsGalois K L]

lemma cancelTwist (σ : L ≃ₐ[K] L) :
    twist K L σ ≫ twist K L σ.symm = 𝟙 _ := by
  unfold twist
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact σ.apply_symm_apply a

variable {S : Over (pt L)}

def forgetPoint (m : S ⟶ extended D) : S.left ⟶ X.left :=
  m.left ≫ pullback.fst _ _

lemma forgetComm (m : S ⟶ extended D) :
    forgetPoint D m ≫ X.hom = S.hom ≫ base K L := by
  have h : m.left ≫ pullback.snd X.hom (base K L) = S.hom := Over.w m
  unfold forgetPoint
  rw [Category.assoc, pullback.condition, ← Category.assoc, h]

lemma forgetInj (m n : S ⟶ extended D) (e : forgetPoint D m = forgetPoint D n) :
    m = n := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext e ((Over.w m).trans (Over.w n).symm)

lemma forgetSurj (x : S.left ⟶ X.left) (h : x ≫ X.hom = S.hom ≫ base K L) :
    ∃ m : S ⟶ extended D, forgetPoint D m = x := by
  refine ⟨Over.homMk (pullback.lift x S.hom h) (pullback.lift_snd ..), ?_⟩
  exact pullback.lift_fst ..

lemma compEq (m : S ⟶ extended D) (σ : L ≃ₐ[K] L)
    (y : S ⟶ conjugate D σ) :
    m ≫ component D σ = y ↔
    ∃ h : forgetPoint D m ≫ X.hom = (S.hom ≫ twist K L σ) ≫ base K L,
      pullback.lift (forgetPoint D m) (S.hom ≫ twist K L σ) h ≫ D.q = y.left := by
  let u := pullback.snd X.hom (base K L)
  let d : pullback X.hom (base K L) ⟶ pullback X.hom (base K L) :=
    pullback.lift (pullback.fst _ _) (u ≫ twist K L σ)
      (by rw [pullback.condition, Category.assoc, fixedBase])
  have h : forgetPoint D m ≫ X.hom = (S.hom ≫ twist K L σ) ≫ base K L := by
    rw [Category.assoc, fixedBase, forgetComm]
  have hfst : d ≫ pullback.fst X.hom (base K L) = pullback.fst _ _ := pullback.lift_fst ..
  have hsnd : d ≫ u = u ≫ twist K L σ := pullback.lift_snd ..
  have hw : m.left ≫ u = S.hom := Over.w m
  have eq : m.left ≫ d = pullback.lift (forgetPoint D m) (S.hom ≫ twist K L σ) h := by
    apply pullback.hom_ext
    · rw [Category.assoc, hfst]
      exact (pullback.lift_fst ..).symm
    · rw [Category.assoc, hsnd, ← Category.assoc, hw]
      exact (pullback.lift_snd ..).symm
  have ec : (m ≫ component D σ).left =
      pullback.lift (forgetPoint D m) (S.hom ≫ twist K L σ) h ≫ D.q := by
    change m.left ≫ d ≫ D.q = _
    rw [← Category.assoc, eq]
  constructor
  · intro he
    exact ⟨h, ec.symm.trans (congrArg (fun z : S ⟶ conjugate D σ => z.left) he)⟩
  · rintro ⟨_, he⟩
    exact Over.OverMorphism.ext (ec.trans he)

end Comparison

omit [IsGalois K L] in
lemma productIff : ProductPoints D ↔ ProductTest D := by
  unfold ProductTest
  rw [isIso_iff_yoneda_map_bijective]
  constructor
  · intro P S
    rw [Function.bijective_iff_existsUnique]
    intro y
    let ys := fun σ => y ≫ Limits.Pi.π (conjugate D) σ
    have hy (σ) : (ys σ).left ≫ D.Y.hom = S.hom ≫ twist K L σ := by
      let a : S.left ⟶ D.Y.left := (ys σ).left
      have e : a ≫ D.Y.hom ≫ twist K L σ.symm = S.hom := Over.w (ys σ)
      have c : twist K L σ.symm ≫ twist K L σ = 𝟙 _ := cancelTwist σ.symm
      change a ≫ D.Y.hom = S.hom ≫ twist K L σ
      rw [← e, Category.assoc, Category.assoc, c, Category.comp_id]
    obtain ⟨x, ⟨hx, hxs⟩, hu⟩ := P S.left S.hom (fun σ => (ys σ).left) hy
    obtain ⟨m, hm⟩ := forgetSurj D (S := S) x hx
    subst x
    refine ⟨m, ?_, ?_⟩
    · apply Limits.Pi.hom_ext
      intro σ
      rw [Category.assoc, Limits.Pi.lift_π]
      exact (compEq D m σ (ys σ)).mpr (hxs σ)
    · intro n en
      apply forgetInj
      apply hu
      refine ⟨forgetComm D n, fun σ => (compEq D n σ (ys σ)).mp ?_⟩
      unfold ys
      rw [← en, Category.assoc, Limits.Pi.lift_π]
  · intro I U j ys hy
    let S := Over.mk j
    let y : ∀ σ, S ⟶ conjugate D σ := fun σ => Over.homMk (ys σ) (by
      change ys σ ≫ D.Y.hom ≫ twist K L σ.symm = j
      rw [← Category.assoc, hy, Category.assoc, cancelTwist, Category.comp_id])
    obtain ⟨m, hm⟩ := (I S).surjective (Limits.Pi.lift (f := conjugate D) y)
    refine ⟨forgetPoint D m, ⟨forgetComm D m, ?_⟩, ?_⟩
    · intro σ
      apply (compEq D m σ (y σ)).mp
      have e := congrArg (fun z => z ≫ Limits.Pi.π (conjugate D) σ) hm
      simpa only [Category.assoc, Limits.Pi.lift_π] using e
    · rintro x ⟨hx, hxs⟩
      obtain ⟨n, hn⟩ := forgetSurj D (S := S) x hx
      subst x
      have eq : n = m := by
        apply (I S).injective
        rw [hm]
        apply Limits.Pi.hom_ext
        intro σ
        rw [Category.assoc, Limits.Pi.lift_π, Limits.Pi.lift_π]
        exact (compEq D n σ (y σ)).mpr (hxs σ)
      rw [eq]

lemma recognition : Weil D ↔ ProductTest D := (pointRecognition D).trans (productIff D)

end Recognition

open Recognition

theorem OMA.solution : type_of% @OMA.S_mo_472288_c2.main := by
  intro K L _ _ _ _ _ X V
  refine ⟨exists_congr (fun D => recognition D), fun D => recognition D, ?_⟩
  intro Z _ f
  refine ⟨?_, fun D F hD _ => morphism D F f V ((pointRecognition D).mp hD)⟩
  constructor
  · rintro ⟨D, F, hD, hF, hf⟩
    have P := (recognition D).mp hD
    exact ⟨D, F, P, (recognition F).mp hF, (morphism D F f V ((productIff D).mpr P)).mp hf⟩
  · rintro ⟨D, F, P, Q, hf⟩
    exact ⟨D, F, (recognition D).mpr P, (recognition F).mpr Q, (morphism D F f V ((productIff D).mpr P)).mpr hf⟩

end
