import OMAStatements.S_arxiv_2012_13070_c2

-- Reduction arxiv-2012.13070-c2.R2 of Ubiquity in graphs III: Ubiquity of locally finite graphs with extensive tree-decompositions
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2012_13070_c2_R2

open OMA.S_arxiv_2012_13070_c2

/-- A branch-set minor suffices. Prune excess inter-branch edges and keep all
vertices, so that specified hits are preserved even for multiple hits per ray. -/
lemma realize {V τ : Type} {G : SimpleGraph V} {T : SimpleGraph τ} {r : τ} {P : τ → Set V}
    {e f : τ × τ} (M : V → Set V)
    (conn : ∀ v ∈ bough T r P e, (G.induce (M v)).Connected)
    (sub : ∀ v ∈ bough T r P e, M v ⊆ bough T r P f)
    (dis : ∀ v ∈ bough T r P e, ∀ w ∈ bough T r P e, v ≠ w → Disjoint (M v) (M w))
    (link : ∀ v w, (boughGraph G T r P e).Adj v w → ∃ x ∈ M v, ∃ y ∈ M w, G.Adj x y) :
    ∃ W U φ, IsWitness G T r P e f W U φ ∧
      ∀ v ∈ bough T r P e, ∀ x ∈ M v, x ∈ U ∧ φ x = v := by
  classical
  let B := bough T r P e
  let H := boughGraph G T r P e
  let U : Set V := {x | ∃ v ∈ B, x ∈ M v}
  let φ (x : V) := if h : x ∈ U then Classical.choose (show ∃ v ∈ B, x ∈ M v from h) else x
  have proj (x : V) (h : x ∈ U) : φ x ∈ B ∧ x ∈ M (φ x) := by
    unfold φ
    rw [dif_pos h]
    exact Classical.choose_spec (show ∃ v ∈ B, x ∈ M v from h)
  have label (v : V) (hv : v ∈ B) (x : V) (hx : x ∈ M v) : x ∈ U ∧ φ x = v := by
    have hu : x ∈ U := ⟨v,hv,hx⟩
    obtain ⟨hp,hm⟩ := proj x hu
    exact ⟨hu, Classical.byContradiction fun h => Set.disjoint_left.mp (dis _ hp _ hv h) hm hx⟩
  have sel : ∀ v w, ∃ x y, H.Adj v w → x ∈ M v ∧ y ∈ M w ∧ G.Adj x y := by
    intro v w
    by_cases h : H.Adj v w
    · obtain ⟨x,hx,y,hy,hxy⟩ := link v w h
      exact ⟨x,y,fun _ => ⟨hx,hy,hxy⟩⟩
    · exact ⟨v,w,fun h' => (h h').elim⟩
  choose a b hab using sel
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let pick (v w : V) := if v < w then a v w else b w v
  have pair (v w : V) (h : H.Adj v w) :
      pick v w ∈ M v ∧ pick w v ∈ M w ∧ G.Adj (pick v w) (pick w v) := by
    rcases lt_or_gt_of_ne h.ne with hv|hw
    · simp only [pick, if_pos hv, if_neg (not_lt.mpr hv.le)]
      exact hab v w h
    · simp only [pick, if_pos hw, if_neg (not_lt.mpr hw.le)]
      obtain ⟨hy,hx,hg⟩ := hab w v h.symm
      exact ⟨hx,hy,hg.symm⟩
  let W : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧
      (φ x = φ y ∨ (H.Adj (φ x) (φ y) ∧ x = pick (φ x) (φ y) ∧ y = pick (φ y) (φ x)))
    symm := by
      constructor
      rintro x y ⟨hg,hx,hy,h⟩
      refine ⟨hg.symm,hy,hx,?_⟩
      rcases h with h|⟨h,h₁,h₂⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.symm,h₂,h₁⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨W,U,φ,?_,label⟩
  refine ⟨fun _ _ h => h.1, ?_, fun _ _ h => ⟨h.2.1,h.2.2.1⟩,
    fun x hx => (proj x hx).1, ?_, ?_, ?_⟩
  · rintro x ⟨v,hv,hx⟩
    exact sub v hv hx
  · intro v hv
    have eq : {x | x ∈ U ∧ φ x = v} = M v := by
      ext x
      constructor
      · rintro ⟨hx,h⟩
        exact h ▸ (proj x hx).2
      · exact label v hv x
    rw [eq]
    apply (conn v hv).mono
    intro x y hxy
    have hx := label v hv x.val x.property
    have hy := label v hv y.val y.property
    exact ⟨hxy,hx.1,hy.1,Or.inl (hx.2.trans hy.2.symm)⟩
  · intro v hv w hw hne
    constructor
    · intro h
      obtain ⟨hx,hy,hg⟩ := pair v w h
      have px := label v hv _ hx
      have py := label w hw _ hy
      refine ⟨_,_,px.1,py.1,px.2,py.2,hg,px.1,py.1,Or.inr ?_⟩
      rw [px.2,py.2]
      exact ⟨h,rfl,rfl⟩
    · rintro ⟨x,y,_,_,rfl,rfl,h⟩
      exact (h.2.2.2.resolve_left hne).1
  · intro x y x' y' _ _ _ _ hne h h' hx hy
    obtain ⟨_,p,q⟩ := h.2.2.2.resolve_left hne
    have hn : φ x' ≠ φ y' := fun e => hne (hx.symm.trans (e.trans hy))
    obtain ⟨_,p',q'⟩ := h'.2.2.2.resolve_left hn
    rw [hx,hy] at p' q'
    exact ⟨p'.trans p.symm,q'.trans q.symm⟩


/-- A well-quasi-order question for pointed induced subgraphs of one locally
finite graph. The number of designated vertices is fixed along each sequence.
The infinite-subsequence formulation follows from the ordered-pair formulation
by the infinite Ramsey theorem. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    ∀ (k : ℕ) (B : ℕ → Set V) (π : ℕ → Fin k → V),
      (∀ n t, π n t ∈ B n) → (∀ n, Function.Injective (π n)) →
      ∃ a : ℕ → ℕ, StrictMono a ∧
        ∀ n m, n < m → ∃ M : V → Set V,
          (∀ v ∈ B (a n), (G.induce (M v)).Connected) ∧
          (∀ v ∈ B (a n), M v ⊆ B (a m)) ∧
          (∀ v ∈ B (a n), ∀ w ∈ B (a n), v ≠ w → Disjoint (M v) (M w)) ∧
          (∀ v ∈ B (a n), ∀ w ∈ B (a n), G.Adj v w →
            ∃ x ∈ M v, ∃ y ∈ M w, G.Adj x y) ∧
          ∀ t, π (a m) t ∈ M (π (a n) t)

/-- A geometric selection problem. Catalogue the cuts in sequences, for example
along ends. For fixed width only the order of the ray hits is required.
Other sequences require ordinary branch-set models. For any thinning the cuts
can be realized by finite bags, using the surviving sequences cofinally.
For the fixed-width case compare Bowler et al., 2012.13070, Section 5.2. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
  ∃ (I : Type) (B S : I → ℕ → Set V) (ρ : I → ℕ → ℕ → V)
      (R : I → ℕ → V → ℕ → V),
    (∀ i n, S i n ⊆ B i n) ∧
    (∀ i n, IsRay G (ρ i n) ∧
      (∀ s ∈ S i n, IsRay G (R i n s) ∧ RaysEquiv G (R i n s) (ρ i n) ∧ R i n s 0 = s) ∧
      (∀ s ∈ S i n, ∀ s' ∈ S i n, s ≠ s' → ∀ j l, R i n s j ≠ R i n s' l) ∧
      ∀ m, n < m → ∀ s ∈ S i n, ∃ l, R i n s l ∈ S i m) ∧
    (∀ i,
      (∃ (k : ℕ) (π : ℕ → Fin k → V),
        (∀ n, Function.Injective (π n)) ∧ (∀ n, Set.range (π n) = S i n) ∧
        ∀ n m, n < m → ∀ t l, R i n (π n t) l ∈ S i m → R i n (π n t) l = π m t) ∨
      (∀ n m, n < m → ∃ M : V → Set V,
        (∀ v ∈ B i n, (G.induce (M v)).Connected) ∧
        (∀ v ∈ B i n, M v ⊆ B i m) ∧
        (∀ v ∈ B i n, ∀ w ∈ B i n, v ≠ w → Disjoint (M v) (M w)) ∧
        (∀ v ∈ B i n, ∀ w ∈ B i n, G.Adj v w → ¬ (v ∈ S i n ∧ w ∈ S i n) →
          ∃ x ∈ M v, ∃ y ∈ M w, G.Adj x y) ∧
        ∀ s ∈ S i n, ∀ l, R i n s l ∈ S i m → R i n s l ∈ M s)) ∧
    ∀ a : I → ℕ → ℕ, (∀ i, StrictMono (a i)) →
      ∃ (τ : Type) (T : SimpleGraph τ) (r : τ) (P : τ → Set V),
        IsTreeDecomposition G T P ∧ (∀ t, (T.neighborSet t).Finite) ∧
        (∀ t, (P t).Finite) ∧ (∀ v, {t | v ∈ P t}.Finite) ∧
        ∀ e, IsEdge T r e → ∃ i n, bough T r P e = B i (a i n) ∧ sep T r P e = S i (a i n) ∧
          ∀ d : ℕ, ∃ f, IsEdge T r f ∧ Above T r e f.1 ∧ d ≤ T.dist e.1 f.1 ∧
            ∃ m, n < m ∧ bough T r P f = B i (a i m) ∧ sep T r P f = S i (a i m)


theorem combine (V : Type) (G : SimpleGraph V) (hG : G.Connected)
    (lf : ∀ v, (G.neighborSet v).Finite) (order : H1) (cuts : H2) :
    ∃ (τ : Type) (T : SimpleGraph τ) (r : τ) (P : τ → Set V), IsExtensive G T r P := by
  obtain ⟨I,B,S,ρ,R,sub,paths,kind,build⟩ := cuts V G hG lf
  have thin (i : I) : ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ n m, n < m → ∃ M : V → Set V,
        (∀ v ∈ B i (a n), (G.induce (M v)).Connected) ∧
        (∀ v ∈ B i (a n), M v ⊆ B i (a m)) ∧
        (∀ v ∈ B i (a n), ∀ w ∈ B i (a n), v ≠ w → Disjoint (M v) (M w)) ∧
        (∀ v ∈ B i (a n), ∀ w ∈ B i (a n), G.Adj v w →
          ¬ (v ∈ S i (a n) ∧ w ∈ S i (a n)) → ∃ x ∈ M v, ∃ y ∈ M w, G.Adj x y) ∧
        ∀ s ∈ S i (a n), ∀ l, R i (a n) s l ∈ S i (a m) → R i (a n) s l ∈ M s := by
    rcases kind i with ⟨k,π,hinj,hrange,hhit⟩|models
    · have hπ (n : ℕ) (t : Fin k) : π n t ∈ B i n := by
        apply sub i n
        rw [← hrange]
        exact ⟨t,rfl⟩
      obtain ⟨a,ha,hmod⟩ := order V G hG lf k (B i) π hπ hinj
      refine ⟨a,ha,?_⟩
      intro n m hnm
      obtain ⟨M,hc,hs,hd,hl,hmark⟩ := hmod n m hnm
      refine ⟨M,hc,hs,hd,fun v hv w hw hadj _ => hl v hv w hw hadj,?_⟩
      intro s hs' l h
      rw [← hrange] at hs'
      obtain ⟨t,rfl⟩ := hs'
      rw [hhit _ _ (ha hnm) t l h]
      exact hmark t
    · exact ⟨id,strictMono_id,models⟩
  choose a ha models using thin
  obtain ⟨τ,T,r,P,ht,htf,hpf,hvf,cover⟩ := build a ha
  refine ⟨τ,T,r,P,ht,htf,hpf,hvf,?_⟩
  intro e he
  obtain ⟨i,n,be,se,deep⟩ := cover e he
  obtain ⟨hr,hrays,hdis,hmeet⟩ := paths i (a i n)
  refine ⟨ρ i (a i n),hr,R i (a i n),?_,?_,?_⟩
  · rw [se]
    exact hrays
  · rw [se]
    exact hdis
  intro d
  obtain ⟨f,hf,desc,far,m,hnm,bf,sf⟩ := deep d
  refine ⟨f,hf,desc,far,?_,?_⟩
  · rw [se,sf]
    exact hmeet _ (ha i hnm)
  obtain ⟨M,hc,hs,hd,hl,hmark⟩ := models i n m hnm
  have edges (v w : V) (h : (boughGraph G T r P e).Adj v w) :
      ∃ x ∈ M v, ∃ y ∈ M w, G.Adj x y := by
    unfold boughGraph at h
    rw [be,se] at h
    rcases h.2 with ⟨hg,hv,hw,hsep⟩|⟨hg,hw,hv,hsep⟩
    · exact hl v hv w hw hg hsep
    · exact hl v hv w hw hg.symm (fun h' => hsep h'.symm)
  rw [← be] at hc hs hd
  rw [← bf] at hs
  obtain ⟨W,U,φ,hw,hlab⟩ := realize (f := f) M hc hs hd edges
  refine ⟨W,U,φ,hw,?_⟩
  rw [se,sf]
  intro s hs' l h
  apply hlab s _ _ (hmark s hs' l h)
  rw [be]
  exact sub i _ hs'


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2012_13070_c2.main := by
  intro order cuts V G hc hf
  exact combine V G hc hf order cuts

end OMA.R_arxiv_2012_13070_c2_R2
