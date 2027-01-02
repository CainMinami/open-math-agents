import OMAStatements.S_mo_356405_c2

namespace OMA.S_mo_356405_c2
open CategoryTheory SimplexCategory
open scoped Simplicial unitInterval

variable {T : Tower} {s t u d p : ℕ}

lemma push_cont (T : Tower) (d : ℕ) (h : s ≤ t) :
    Continuous (push T d h) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (ContinuousMap.continuous_postcomp (down T h i)).comp
    ((continuous_apply i).comp continuous_subtype_val)

lemma push_center (T : Tower) (d : ℕ) (h : s ≤ t) :
    push T d h (center T t d) = center T s d := by
  apply Subtype.ext
  funext i
  exact ContinuousMap.ext fun _ => T.based h i

lemma push_comp (h : s ≤ t) (k : t ≤ u) (f : TotLoops T u d) :
    push T d (h.trans k) f = push T d h (push T d k f) := by
  apply Subtype.ext
  funext i
  apply ContinuousMap.ext
  intro z
  have e := T.X.map_comp (homOfLE k).op (homOfLE h).op
  exact congrArg (fun a => (a.app ⦋i⦌).hom (f.val i z)) e

/-- 逐维提升。每个坐标在有限步后固定，故极限路径逐坐标连续。 -/
lemma extend_path (hr : ReedyLifting T s) (f : TotLoops T s d)
    (H : I → Family T s d) (hH : Through T s d f p H) :
    ∃ g : TotLoops T s d, Joined f g ∧ ∀ i < p, g.val i = H 1 i := by
  let Stage := fun k : ℕ => {K : I → Family T s d // Through T s d f (p+k) K}
  have step (k : ℕ) (a : Stage k) :
      ∃ b : Stage (k+1), ∀ i < p+k, ∀ v, b.val v i = a.val v i := by
    obtain ⟨K, hK, e⟩ := hr d (p+k) f a.val a.property
    exact ⟨⟨K, hK⟩, e⟩
  let S : ∀ k, Stage k := Nat.rec (motive := Stage) ⟨H, hH⟩
    (fun k a => (step k a).choose)
  have stable (k l : ℕ) (h : k ≤ l) (i : ℕ) (hi : i < p+k) (v : I) :
      (S l).val v i = (S k).val v i := by
    induction l, h using Nat.le_induction with
    | base => rfl
    | succ l h ih => exact ((step l (S l)).choose_spec i (by omega) v).trans ih
  let L : I → Family T s d := fun v i => (S (i+1)).val v i
  have diag (i : ℕ) := (S (i+1)).property i (by omega)
  have coh (v : I) (n : ℕ) : Coherent T s d (L v) n := by
    have hc := (diag n).2.2 v
    refine ⟨hc.1, ?_⟩
    intro i hi
    have e : L v i = (S (n+1)).val v i :=
      (stable (i+1) (n+1) (by omega) i (by omega) v).symm
    rw [e]
    exact hc.2 i hi
  let P : I → TotLoops T s d := fun v => ⟨L v, coh v⟩
  have hP : Continuous P := Continuous.subtype_mk (continuous_pi fun i => (diag i).1) _
  have h0 : P 0 = f := Subtype.ext (funext fun i => (diag i).2.1)
  exact ⟨P 1, ⟨⟨⟨P, hP⟩, h0, rfl⟩⟩, fun i hi => stable 0 (i+1) (by omega) i hi 1⟩

lemma rim_of_zero (f : TotLoops T s d)
    (hf : ∀ i < p, f.val i = (center T s d).val i) :
    ∀ z, Rim d p z → f.val p z = T.pt s p := by
  rintro ⟨x, y⟩ (hz | ⟨i, hi, a, w, hw⟩)
  · exact (f.property p).1 _ hz
  · change toTop₀.map a w = y at hw
    subst y
    have e := ((f.property p).2 i hi).1 a (x, w)
    rw [hf i hi] at e
    exact e.symm.trans (T.natural s i p a)

lemma normal_of_zero (f : TotLoops T s d)
    (hf : ∀ i < p, f.val i = (center T s d).val i) (z : Disk d p) :
    Normal T s p (f.val p z) := by
  intro i hi a
  have e := ((f.property p).2 i hi).2 a z
  rw [hf i hi] at e
  exact e

lemma lower_factor {n : ℕ} (i j : Fin (n+1)) (h : j < i) :
    ∃ a : ⦋n⦌ ⟶ ⦋n⦌, SimplexCategory.σ i ≫ δ i.succ ≫ SimplexCategory.σ j =
      SimplexCategory.σ j ≫ a := by
  cases n with
  | zero => omega
  | succ n =>
    cases i using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le j) h).elim
    | succ i =>
      cases j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
      | cast j =>
        have le : j ≤ i := Nat.le_of_lt_succ h
        refine ⟨SimplexCategory.σ i ≫ δ i.succ, ?_⟩
        rw [δ_comp_σ_of_gt h, ← Category.assoc, ← σ_comp_σ le, Category.assoc]

noncomputable def project (T : Tower) (s : ℕ) {n : ℕ} (i : Fin (n+1)) :
    C(space T s (n+1), space T s (n+1)) :=
  ((T.X.obj (.op s)).map (SimplexCategory.σ i ≫ δ i.succ)).hom

lemma project_agree {n : ℕ} (i : Fin (n+1)) (x : space T s (n+1))
    (hx : Agree T s n i.val x (T.pt s (n+1))) :
    Agree T s n (i.val+1) (project T s i x) x := by
  intro j hj
  let X := T.X.obj (.op s)
  change X.map (SimplexCategory.σ j) (X.map (SimplexCategory.σ i ≫ δ i.succ) x) = _
  rw [← CategoryTheory.comp_apply, ← X.map_comp, Category.assoc]
  by_cases e : j = i
  · subst j
    rw [δ_comp_σ_succ, Category.comp_id]
  · have hji : j < i := by omega
    obtain ⟨a, ha⟩ := lower_factor i j hji
    rw [ha, X.map_comp, CategoryTheory.comp_apply]
    have eq : X.map (SimplexCategory.σ j) x = T.pt s n :=
      (hx j hji).trans (T.natural s _ _ _)
    exact (congrArg (X.map a) eq).trans ((T.natural s _ _ a).trans eq.symm)

lemma all_normal {n : ℕ} (x : space T s (n+1))
    (hx : Agree T s n (n+1) x (T.pt s (n+1))) : Normal T s (n+1) x := by
  intro i hi a
  have hn : ¬ Function.Injective a.toOrderHom := by
    intro inj
    have h := Fintype.card_le_of_injective _ inj
    simp only [len_mk, Fintype.card_fin] at h
    omega
  obtain ⟨j, b, rfl⟩ := eq_σ_comp_of_not_injective a hn
  rw [(T.X.obj (.op s)).map_comp, CategoryTheory.comp_apply, hx j j.isLt, T.natural, T.natural]

/-- 令方形的底空间数据来自 H(u*v)。在三条边分别指定原路径、常路径
和沿余面截面提升的路径。剩下一条边即为多消去一个余退化分量的新路径。 -/
lemma normalize_path (hs : MatchingLifting T s) (f : Cell T s d p)
    (hf : ∀ z, Normal T s p (f z)) (H : C(I, Cell T s d p)) (h0 : H 0 = f)
    (h1 : H 1 = ContinuousMap.const _ (T.pt s p)) (hb : ∀ v, Rel T s d p (H v)) :
    ∃ G : C(I, Cell T s d p), G 0 = f ∧ G 1 = ContinuousMap.const _ (T.pt s p) ∧
      (∀ v, Rel T s d p (G v)) ∧ ∀ v z, Normal T s p (G v z) := by
  cases p with
  | zero => exact ⟨H, h0, h1, hb, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n =>
    have aux (k : ℕ) (hk : k ≤ n+1) :
        ∃ G : C(I, Cell T s d (n+1)), G 0 = f ∧
          G 1 = ContinuousMap.const _ (T.pt s (n+1)) ∧
          (∀ v, Rel T s d (n+1) (G v)) ∧
          ∀ v z, Agree T s n k (G v z) (T.pt s (n+1)) := by
      induction k with
      | zero => exact ⟨H, h0, h1, hb, fun _ _ j hj => (Nat.not_lt_zero _ hj).elim⟩
      | succ k ih =>
        obtain ⟨G, g0, g1, gb, ga⟩ := ih (by omega)
        let i : Fin (n+1) := ⟨k, hk⟩
        let r := project T s i
        have rb : r (T.pt s (n+1)) = T.pt s (n+1) :=
          T.natural s _ _ (SimplexCategory.σ i ≫ δ i.succ)
        let W : C(I × I, Cell T s d (n+1)) :=
          ⟨fun q => G (q.1 * q.2), G.continuous.comp (continuous_fst.mul continuous_snd)⟩
        let b : C(I, Cell T s d (n+1)) := ContinuousMap.const _ f
        let c : C(I, Cell T s d (n+1)) :=
          ⟨fun v => r.comp (G v), (ContinuousMap.continuous_postcomp r).comp G.continuous⟩
        have c1 : G 1 = c 1 := by
          change G 1 = r.comp (G 1)
          rw [g1]
          exact ContinuousMap.ext fun _ => rb.symm
        have cb : ∀ v, Rel T s d (n+1) (c v) := by
          intro v z hz
          exact (congrArg r (gb v z hz)).trans rb
        have wa : ∀ v z, Agree T s n (k+1) (G v z) (W (1,v) z) := by
          intro v z
          change Agree _ _ _ _ _ (G (1 * v) z)
          rw [one_mul]
          exact fun _ _ => rfl
        have wb : ∀ v z, Agree T s n (k+1) (b v z) (W (v,0) z) := by
          intro v z
          change Agree _ _ _ _ (f z) (G (v * 0) z)
          rw [mul_zero, g0]
          exact fun _ _ => rfl
        have wc : ∀ v z, Agree T s n (k+1) (c v z) (W (v,1) z) := by
          intro v z
          change Agree _ _ _ _ _ (G (v * 1) z)
          rw [mul_one]
          exact project_agree i (G v z) (ga v z)
        have fb : Rel T s d (n+1) f := g0 ▸ gb 0
        obtain ⟨L, _, lb, lc, lr, la⟩ := hs d n (k+1) hk W G b c g0 c1
          (fun q => gb (q.1 * q.2)) gb (fun _ => fb) cb wa wb wc
        refine ⟨⟨fun v => L (0,v), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
          lb 0, (lc 0).trans ?_, fun v => lr (0,v), ?_⟩
        · change r.comp (G 0) = _
          rw [g0]
          apply ContinuousMap.ext
          intro z
          let X := T.X.obj (.op s)
          change X.map (SimplexCategory.σ i ≫ δ i.succ) (f z) = T.pt s (n+1)
          rw [X.map_comp, CategoryTheory.comp_apply, hf z n (by omega), T.natural]
        · intro v z j hj
          have e := la (0,v) z j hj
          have ew : W (0,v) = f := by
            change G (0 * v) = f
            rw [zero_mul, g0]
          rw [ew] at e
          exact e.trans ((hf z n (by omega) (SimplexCategory.σ j)).trans
            (T.natural s _ _ (SimplexCategory.σ j)).symm)
    obtain ⟨G, g0, g1, gb, ga⟩ := aux (n+1) le_rfl
    exact ⟨G, g0, g1, gb, fun v z => all_normal _ (ga v z)⟩

/-- 同伦在每一步多固定一个余退化分量。 -/
lemma raise_filtration (hr : ReedyLifting T s) (hs : MatchingLifting T s)
    (f : TotLoops T s d) (hf : ∀ i < p, f.val i = (center T s d).val i)
    (H : C(I, C(Disk d p, space T s p))) (h0 : H 0 = f.val p)
    (h1 : H 1 = ContinuousMap.const _ (T.pt s p))
    (hb : ∀ v z, Rim d p z → H v z = T.pt s p) :
    Filtration T s d (p+1) f := by
  obtain ⟨G, g0, g1, gb, gn⟩ :=
    normalize_path hs (f.val p) (normal_of_zero f hf) H h0 h1 hb
  let B : I → Family T s d := fun v => Function.update (center T s d).val p (G v)
  have top (v : I) : B v p = G v := Function.update_self ..
  have low (v : I) (i : ℕ) (hi : i < p) : B v i = (center T s d).val i :=
    Function.update_of_ne hi.ne _ _
  have rim (v : I) (z : Disk d p) (hz : Rim d p z) : B v p z = T.pt s p := by
    rw [top]
    exact gb v z hz
  have lift : Through T s d f (p+1) B := by
    intro i hi
    by_cases hip : i = p
    · subst i
      refine ⟨?_, ?_, ?_⟩
      · simp only [top]
        exact G.continuous
      · rw [top, g0]
      · intro v
        refine ⟨fun z hz => rim v z (.inl hz), ?_⟩
        intro j hj
        rw [low v j hj]
        constructor
        · intro a z
          exact (T.natural s j p a).trans
            (rim v (z.1, toTop₀.map a z.2) (.inr ⟨j, hj, a, z.2, rfl⟩)).symm
        · intro a z
          rw [top]
          exact gn v z j hj a
    · have hi' : i < p := by omega
      refine ⟨?_, (low 0 i hi').trans (hf i hi').symm, ?_⟩
      · simp only [fun v => low v i hi']
        exact continuous_const
      · intro v
        have hc := (center T s d).property i
        unfold Coherent
        rw [low v i hi']
        refine ⟨hc.1, ?_⟩
        intro j hj
        rw [low v j (hj.trans hi')]
        exact hc.2 j hj
  obtain ⟨g, path, tail⟩ := extend_path hr f B lift
  refine ⟨g, path, ?_⟩
  intro i hi
  rw [tail i hi]
  by_cases hip : i = p
  · subst i
    rw [top, g1]
    rfl
  · exact low 1 i (by omega)

lemma finite_vanishing (hr : ∀ s, ReedyLifting T s) (hs : ∀ s, MatchingLifting T s)
    (hl : LevelProTrivial T d) (p s : ℕ) :
    ∃ t : ℕ, ∃ h : s ≤ t, ∀ f : TotLoops T t d, Filtration T s d p (push T d h f) := by
  induction p generalizing s with
  | zero =>
    exact ⟨s, le_rfl, fun f => ⟨_, Joined.refl _, fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩
  | succ p ih =>
    obtain ⟨t, h, kill⟩ := hl p s
    obtain ⟨u, k, prev⟩ := ih t
    refine ⟨u, h.trans k, ?_⟩
    intro f
    obtain ⟨g, path, hg⟩ := prev f
    obtain ⟨H, h0, h1, hb⟩ := kill (g.val p) (rim_of_zero g hg)
    have zero : ∀ i < p, (push T d h g).val i = (center T s d).val i := by
      intro i hi
      change (down T h i).comp (g.val i) = _
      rw [hg i hi]
      exact ContinuousMap.ext fun _ => T.based h i
    obtain ⟨w, hw, hw'⟩ := raise_filtration (hr s) (hs s) (push T d h g) zero H h0 h1 hb
    rw [push_comp h k]
    exact ⟨w, (path.map (push_cont T d h)).trans hw, hw'⟩

lemma criterion (sep : Separated T d)
    (fin : ∀ p s : ℕ, ∃ t : ℕ, ∃ h : s ≤ t, ∀ f : TotLoops T t d,
      Filtration T s d p (push T d h f)) :
    TotProTrivial T d ↔ MittagLeffler T d := by
  constructor
  · intro trivial s
    obtain ⟨t, h, ht⟩ := trivial s
    refine ⟨t, h, fun u k f => ⟨center T u d, ?_⟩⟩
    rw [push_center]
    exact ht f
  · intro ml s
    obtain ⟨t, h, stable⟩ := ml s
    refine ⟨t, h, ?_⟩
    intro f
    apply sep s
    intro p
    obtain ⟨v, hv, kill⟩ := fin p s
    obtain ⟨g, eg⟩ := stable (max t v) (le_max_left _ _) f
    obtain ⟨w, hw, hw'⟩ := kill (push T d (le_max_right t v) g)
    rw [← push_comp] at hw
    exact ⟨w, eg.trans hw, hw'⟩

end OMA.S_mo_356405_c2

open OMA.S_mo_356405_c2

theorem OMA.solution : type_of% @OMA.S_mo_356405_c2.main := by
  intro A d hr hs hl
  have fin := finite_vanishing hr hs hl
  exact ⟨fin, fun sep => criterion sep fin⟩
