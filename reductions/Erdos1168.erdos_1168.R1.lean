import FormalConjectures.ErdosProblems.«1168»

/-! Two cofinality questions for the negative partition relation at aleph omega plus one. -/

-- Reduction Erdos1168.erdos_1168.R1 of Erdős Problem 1168.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1168_erdos_1168_R1

open Cardinal Ordinal Set

-- Let λ be aleph omega and κ its successor. The argument below first
-- handles κ at most the continuum and the single equation 2^λ = κ.
-- It also handles a family of κ many pointwise upper bounds for unary
-- tests that suffices on arbitrarily late coordinates.
--
-- The remaining proof uses the Specker graph on triples. In each
-- coordinate its edge pattern is a < b < x < c < y < z. We produce
-- the triples by applying an increasing map twice to a scale index.
-- Under the positive partition relation one can discard prescribed
-- λ-sized sets and pairs with finite earlier overlap before testing the
-- two projections. The last argument only needs one common coordinate
-- after any cutoff where both projections have an unbounded fiber.

-- A cofinal family in one product of increasing regular cardinals.
-- This is the instance of Shelah's scale theorem needed here. One may
-- drop the first coordinate of a scale to get the strict lower bounds.
-- See C. Lambie-Hanson, Good and bad points in scales, p. 2.
def H1 : Prop :=
  let V := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  ∃ μ : ℕ → Cardinal.{0}, StrictMono μ ∧
    (∀ n, (μ n).IsRegular ∧ ℵ_ (n : Ordinal) < μ n ∧ μ n < ℵ_ ω) ∧
    ∃ d : V → ∀ n, (μ n).ord.ToType,
      ∀ g : ∀ n, (μ n).ord.ToType, ∃ j, ∃ m : ℕ, ∀ n ≥ m, g n < d j n

-- The open combinatorial step. The two sets need only share arbitrarily
-- late coordinates with one unbounded fiber each. T can exempt any set
-- containing a listed λ-sized subset. D can exempt any set containing
-- an incidence with finite overlap. No global sparsity of D is required.
def H2 : Prop :=
  let V := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  (2 : Cardinal.{0}) ^ ℵ₀ < ℵ_ (ω + 1) →
  ℵ_ (ω + 1) < (2 : Cardinal.{0}) ^ ℵ_ ω →
  ∀ μ : ℕ → Cardinal.{0}, StrictMono μ →
    (∀ n, (μ n).IsRegular ∧ ℵ_ (n : Ordinal) < μ n ∧ μ n < ℵ_ ω) →
    (¬ ∃ G : V → ∀ n, (μ n).ord.ToType → (μ n).ord.ToType,
      ∀ g : ∀ n, (μ n).ord.ToType → (μ n).ord.ToType,
        ∃ j, ∀ m : ℕ, ∃ n ≥ m, ∀ t, g n t ≤ G j n t) →
    ∀ f : V → ∀ n, (μ n).ord.ToType,
    (∀ i j, i < j → ∃ m : ℕ, ∀ n ≥ m, f i n < f j n) →
    (∀ g : ∀ n, (μ n).ord.ToType, ∃ j, ∃ m : ℕ, ∀ n ≥ m, g n < f j n) →
    ∃ h : V → V, StrictMono h ∧ (∀ i, i < h i) ∧
    ∃ T : V → Set V, ∃ D : ℕ → V → Set V,
    let clean := fun A : Set V =>
      #A = ℵ_ (ω + 1) ∧ (∀ i, #(T i) = ℵ_ ω → ¬ T i ⊆ A) ∧
      (∀ n, ∀ x ∈ A, ∀ y ∈ A, y < x → y ∈ D n x → (D n x ∩ D n y).Infinite)
    let wide := fun (A : Set V) (n : ℕ) =>
      ∃ t, ∀ b, ∃ x ∈ A, f x n = t ∧ b < f (h x) n
    ∀ A B, clean A → clean B → ∀ m : ℕ, ∃ n ≥ m, wide A n ∧ wide B n

-- Compare the transfer lemma in the under_GCH proof, by cardinal equivalence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/Erdos1168.erdos_1168.variants.under_GCH.lean#L217
lemma layers.{u} {V : Type} {κ : Cardinal.{0}} (hV : #V = κ)
    (R : ℕ → V → V → Prop)
    (hs : ∀ i x y, R i x y → R i y x)
    (ht : ∀ i x y z, R i x y → R i x z → R i y z → False)
    (hit : ∀ A : Set V, #A = κ → ∃ i, ∃ x ∈ A, ∃ y ∈ A, R i x y) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} κ) := by
  classical
  let W := (Cardinal.lift.{u} κ).ord.ToType
  have hw : #W = Cardinal.lift.{u} κ := by simp [W]
  obtain ⟨e⟩ : Nonempty (W ≃ V) := by
    apply Cardinal.lift_mk_eq'.mp
    simp [hw, hV]
  let P (i : ℕ) : Sym2 W → Prop := Sym2.lift
    ⟨fun x y => R i (e x) (e y), fun x y => propext ⟨hs i _ _, hs i _ _⟩⟩
  let c (p : Sym2 W) : ℕ := if h : ∃ i, P i p then h.choose + 1 else 0
  have hc (x y : W) (i : ℕ) (h : c s(x, y) = i + 1) : R i (e x) (e y) := by
    change P i s(x, y)
    unfold c at h
    split at h
    · next hp => exact Nat.succ.inj h ▸ hp.choose_spec
    · contradiction
  intro hram
  rcases hram c with ⟨A, hz, ha⟩ | ⟨i, x, y, z, -, -, -, hxy, hxz, hyz⟩
  · let f : A → V := fun x => e x.val
    have hf : Function.Injective f := e.injective.comp Subtype.val_injective
    have hr : #(Set.range f) = κ := by
      apply Cardinal.lift_inj.{0,u}.mp
      have hi := Cardinal.mk_range_eq_of_injective hf
      simpa only [Cardinal.lift_uzero, ha] using hi
    obtain ⟨i, _, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := hit _ hr
    have hne : x.val ≠ y.val := by
      intro he
      have : x = y := Subtype.ext he
      subst y
      exact ht i _ _ _ hxy hxy hxy
    have hzero : c s(x.val, y.val) = 0 := hz _ x.property _ y.property hne
    have hp : ∃ j, P j s(x.val, y.val) := ⟨i, hxy⟩
    simp only [c, dif_pos hp, Nat.succ_ne_zero] at hzero
  · exact ht i _ _ _ (hc x y i hxy) (hc x z i hxz) (hc y z i hyz)

-- Binary separation as in board #108190 (@umarsxlim), allowing overlapping layers.
lemma binary.{u} {κ : Cardinal.{0}} (hk : 1 < κ) (hb : κ ≤ 2 ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} κ) := by
  let V := κ.ord.ToType
  have hV : #V = κ := by simp [V]
  have h : #V ≤ #(ℕ → Bool) := by simpa [hV, mk_arrow] using hb
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  refine layers hV (fun i x y => e x i ≠ e y i) (fun _ _ _ => Ne.symm) ?_ ?_
  · intro i x y z hxy hxz hyz
    cases h₁ : e x i <;> cases h₂ : e y i <;> cases h₃ : e z i <;> simp_all
  · intro A ha
    by_contra! h
    have hh : A.Subsingleton := fun x hx y hy => e.injective (funext fun i => h i x hx y hy)
    exact hk.not_ge (ha ▸ hh.cardinalMk_le_one)

lemma finish.{u}
    (h : ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0}))) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{u}) := by
  simpa only [Cardinal.lift_aleph, Ordinal.lift_add, Ordinal.lift_omega0, Ordinal.lift_one] using h

lemma unionBound {I V : Type} {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ)
    (hi : #I ≤ μ) (T : I → Set V) (ht : ∀ i, #(T i) ≤ μ) : #(⋃ i, T i) ≤ μ := by
  refine (mk_iUnion_le T).trans ?_
  have h : (⨆ i, #(T i)) ≤ μ := ciSup_le' ht
  exact (mul_le_mul' hi h).trans (mul_eq_self hm).le

lemma outside {V : Type} {U B : Set V} (h : #B < #U) : ∃ v ∈ U, v ∉ B := by
  by_contra! hn
  exact h.not_ge (mk_le_mk_of_subset hn)

-- Build a column of fresh representatives at every stage, avoiding the images
-- of all earlier columns. Entries in the same column may coincide.
set_option maxHeartbeats 650000 in
lemma columns {I V : Type} {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ) (hi : #I ≤ μ)
    (T : I → Set V) (ht : ∀ i, Order.succ μ < #(T i))
    (F : V → Set V) (hf : ∀ x, #(F x) ≤ μ) :
    ∃ b : (Order.succ (Order.succ μ)).ord.ToType → I → V,
      (∀ c i, b c i ∈ T i) ∧
      ∀ c d, c < d → ∀ i j, b d j ∉ insert (b c i) (F (b c i)) := by
  classical
  let C := (Order.succ (Order.succ μ)).ord.ToType
  have hC : #C = Order.succ (Order.succ μ) := by simp [C]
  have hio (c : C) : #(Iio c) ≤ Order.succ μ := by
    have he : (#C).ord = typeLT C := by simp [C]
    exact Order.le_of_lt_succ ((Cardinal.mk_Iio_lt c he).trans_le hC.le)
  let banned (b : I → V) := ⋃ i, insert (b i) (F (b i))
  have hb (b : I → V) : #(banned b) ≤ μ := by
    refine unionBound hm hi _ (fun i => mk_insert_le.trans ?_)
    exact (add_le_add (hf _) (one_lt_aleph0.le.trans hm)).trans (add_eq_self hm).le
  let prevSet (c : C) (p : ∀ d, d < c → I → V) := ⋃ d : Iio c, banned (p d d.property)
  have hprev (c : C) (p : ∀ d, d < c → I → V) : #(prevSet c p) ≤ Order.succ μ :=
    unionBound (hm.trans (Order.le_succ μ)) (hio c) _
      (fun _ => (hb _).trans (Order.le_succ μ))
  have pick (c : C) (p : ∀ d, d < c → I → V) (i : I) :
      ∃ v ∈ T i, v ∉ prevSet c p := outside ((hprev c p).trans_lt (ht i))
  let step (c : C) (p : ∀ d, d < c → I → V) (i : I) := (pick c p i).choose
  let b : C → I → V := wellFounded_lt.fix step
  have spec (c : C) (i : I) :
      b c i ∈ T i ∧ b c i ∉ prevSet c (fun d _ => b d) := by
    have eq : b c = step c (fun d _ => b d) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick c (fun d _ => b d) i).choose_spec
  refine ⟨b, fun c i => (spec c i).1, ?_⟩
  intro c d h i j he
  exact (spec d j).2 (mem_iUnion.mpr ⟨⟨c,h⟩, mem_iUnion.mpr ⟨i, he⟩⟩)

-- Separate conflicts with earlier columns by a greedy coloring.
set_option maxHeartbeats 450000 in
lemma thin {C : Type} [LinearOrder C] [WellFoundedLT C]
    {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ) (hc : #C = Order.succ (Order.succ μ))
    (B : C → Set C) (hb : ∀ c, #(B c) ≤ μ) :
    ∃ S : Set C, #S = #C ∧ ∀ c ∈ S, ∀ d ∈ S, d < c → d ∉ B c := by
  classical
  let D := (Order.succ μ).ord.ToType
  have hd : #D = Order.succ μ := by simp [D]
  let bad (c : C) (p : ∀ d, d < c → D) :=
    range (fun d : ↥(B c ∩ Iio c) => p d d.property.2)
  have pick (c : C) (p : ∀ d, d < c → D) : ∃ k : D, k ∉ bad c p := by
    by_contra! h
    have hs : #(bad c p) ≤ μ :=
      mk_range_le.trans ((mk_le_mk_of_subset inter_subset_left).trans (hb c))
    rw [Set.eq_univ_of_forall h, Cardinal.mk_univ, hd] at hs
    exact (Order.lt_succ μ).not_ge hs
  let step (c : C) (p : ∀ d, d < c → D) := (pick c p).choose
  let g : C → D := wellFounded_lt.fix step
  have hg (c : C) : g c ∉ bad c (fun d _ => g d) := by
    have eq : g c = step c (fun d _ => g d) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick c (fun d _ => g d)).choose_spec
  have hreg : (#C).IsRegular := hc.symm ▸ isRegular_succ (hm.trans (Order.le_succ μ))
  have hlt : #D < (#C).ord.cof := by rw [hreg.cof_ord, hd, hc]; exact Order.lt_succ _
  obtain ⟨k,hk⟩ := infinite_pigeonhole g hreg.1 hlt
  refine ⟨g ⁻¹' {k}, hk, ?_⟩
  intro c hc' d hd' hdc hmem
  exact hg c ⟨⟨d,hmem,hdc⟩, (show g d = k from hd').trans (show g c = k from hc').symm⟩

-- A sparse-transversal form of the Hajnal–Máté free set lemma
-- (cf. Garti, Hayut, Shelah, arXiv:2502.16625v2, Lemma 3.2).
set_option maxHeartbeats 650000 in
lemma transversal {I V : Type} {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ) (hi : #I ≤ μ)
    (T : I → Set V) (ht : ∀ i, Order.succ μ < #(T i))
    (F : V → Set V) (hf : ∀ x, #(F x) ≤ μ) :
    ∃ t : I → V, (∀ i, t i ∈ T i) ∧ ∀ i j, i ≠ j → t j ∉ F (t i) := by
  classical
  let C := (Order.succ (Order.succ μ)).ord.ToType
  have hc : #C = Order.succ (Order.succ μ) := by simp [C]
  obtain ⟨b, hbt, sep⟩ := columns hm hi T ht F hf
  have inj (j : I) : Function.Injective (fun c : C => b c j) := by
    intro c d he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact sep c d h j j (mem_insert_iff.mpr (Or.inl he.symm))
    · exact sep d c h j j (mem_insert_iff.mpr (Or.inl he))
  let B (c : C) := ⋃ i : I, ⋃ j : I, (fun d : C => b d j) ⁻¹' F (b c i)
  have hb (c : C) : #(B c) ≤ μ := by
    refine unionBound hm hi _ (fun i => unionBound hm hi _ (fun j => ?_))
    exact (mk_preimage_of_injective _ _ (inj j)).trans (hf _)
  obtain ⟨S, hs, hind⟩ := thin hm hc B hb
  have hl : #I ≤ #S := by
    rw [hs, hc]
    exact hi.trans ((Order.le_succ _).trans (Order.le_succ _))
  obtain ⟨p⟩ := (Cardinal.le_def _ _).mp hl
  refine ⟨fun i => b (p i) i, fun i => hbt _ i, ?_⟩
  intro i j hn h
  have hne : (p i).val ≠ (p j).val := fun e => hn (p.injective (Subtype.ext e))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact sep _ _ hlt i j (mem_insert_of_mem _ h)
  · exact hind _ (p i).property _ (p j).property hlt
      (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,h⟩⟩)

-- Construct one layer. Each vertex has a small list of requests and
-- each request is a large set of possible earlier neighbors.
set_option maxHeartbeats 650000 in
lemma oneLayer {V : Type} [LinearOrder V] [WellFoundedLT V]
    {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ) (L : V → Set (Set V))
    (hs : ∀ x, #(L x) ≤ μ)
    (ht : ∀ x, ∀ T ∈ L x, T ⊆ Iio x ∧ Order.succ μ < #T) :
    ∃ F : V → Set V, (∀ x, F x ⊆ Iio x) ∧
      (∀ x, ∀ y ∈ F x, ∀ z ∈ F x, y ≠ z → z ∉ F y) ∧
      ∀ x, ∀ T ∈ L x, ∃ y ∈ T, y ∈ F x := by
  classical
  let D := {s : Set V // #s ≤ μ}
  let extendF (x : V) (p : ∀ y, y < x → D) (y : V) : Set V :=
    if h : y < x then (p y h).val else ∅
  have chooseSet (x : V) (p : ∀ y, y < x → D) :
      ∃ s : D, s.val ⊆ Iio x ∧
        (∀ y ∈ s.val, ∀ z ∈ s.val, y ≠ z → z ∉ extendF x p y) ∧
        ∀ T ∈ L x, ∃ y ∈ T, y ∈ s.val := by
    have hp (y : V) : #(extendF x p y) ≤ μ := by
      unfold extendF
      split
      · next h => exact (p y h).property
      · simp
    obtain ⟨t, hmT, hn⟩ := transversal hm (hs x) (fun T => T.val)
      (fun T => (ht x _ T.property).2) (extendF x p) hp
    refine ⟨⟨range t, mk_range_le.trans (hs x)⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (ht x _ i.property).1 (hmT i)
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
      exact hn i j (fun e => h (congrArg t e))
    · intro T hT
      exact ⟨t ⟨T,hT⟩, hmT ⟨T,hT⟩, ⟨⟨T,hT⟩,rfl⟩⟩
  let step (x : V) (p : ∀ y, y < x → D) := (chooseSet x p).choose
  let f : V → D := wellFounded_lt.fix step
  have spec (x : V) : (f x).val ⊆ Iio x ∧
      (∀ y ∈ (f x).val, ∀ z ∈ (f x).val, y ≠ z → z ∉ (f y).val) ∧
      ∀ T ∈ L x, ∃ y ∈ T, y ∈ (f x).val := by
    have eq : f x = step x (fun y _ => f y) := WellFounded.fix_eq _ _ _
    rw [eq]
    obtain ⟨hl, hi, hh⟩ := (chooseSet x (fun y _ => f y)).choose_spec
    refine ⟨hl, ?_, hh⟩
    intro y hy z hz hne
    have hyx : y < x := hl hy
    simpa only [extendF, dif_pos hyx] using hi y hy z hz hne
  exact ⟨fun x => (f x).val, fun x => (spec x).1, fun x => (spec x).2.1,
    fun x => (spec x).2.2⟩

lemma noTriangle {V : Type} [LinearOrder V] {F : V → Set V}
    (hl : ∀ x, F x ⊆ Iio x)
    (hi : ∀ x, ∀ y ∈ F x, ∀ z ∈ F x, y ≠ z → z ∉ F y)
    (x y z : V) (hxy : x ∈ F y ∨ y ∈ F x)
    (hxz : x ∈ F z ∨ z ∈ F x) (hyz : y ∈ F z ∨ z ∈ F y) : False := by
  have lt {a b} (h : a ∈ F b) : a < b := hl b h
  have bad {a b c} (hab : a ∈ F b) (hac : a ∈ F c) (hbc : b ∈ F c) : False :=
    hi c b hbc a hac (lt hab).ne' hab
  rcases hxy with h | h <;> rcases hxz with g | g <;> rcases hyz with k | k
  · exact bad h g k
  · exact bad g h k
  · exact (lt g).not_ge ((lt h).trans (lt k)).le
  · exact bad g k h
  · exact bad h k g
  · exact (lt k).not_ge ((lt h).trans (lt g)).le
  · exact bad k h g
  · exact bad k g h

lemma splitSmall {X : Type} (hX : #X ≤ ℵ_ ω) :
    ∃ E : ℕ → Set X, (∀ i, #(E i) ≤ ℵ_ (i : Ordinal)) ∧ ∀ x, ∃ i, x ∈ E i := by
  let D (i : ℕ) := (ℵ_ (i : Ordinal.{0})).ord.ToType
  have h : #X ≤ #(Σ i, D i) := by
    apply hX.trans
    rw [aleph_limit isSuccLimit_omega0, mk_sigma]
    apply ciSup_le'
    intro o
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp o.property
    rw [hn]
    have hd : #(D n) = ℵ_ (n : Ordinal) := by simp [D]
    exact hd.ge.trans (Cardinal.le_sum (fun i => #(D i)) n)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let E (i : ℕ) := (e : X → Σ i, D i) ⁻¹' range (Sigma.mk i)
  refine ⟨E, ?_, fun x => ⟨(e x).1, (e x).2, rfl⟩⟩
  intro i
  have hd : #(D i) = ℵ_ (i : Ordinal) := by simp [D]
  exact (mk_preimage_of_injective _ _ e.injective).trans (mk_range_le.trans hd.le)

lemma upper {V : Type} [LinearOrder V] {μ : Cardinal.{0}}
    (hm : ℵ₀ ≤ μ) (hio : ∀ x : V, #(Iio x) ≤ μ)
    (A B : Set V) (ha : μ < #A) (hb : #B ≤ μ) : ∃ x ∈ A, ∀ y ∈ B, y < x := by
  let U := ⋃ b : B, Iic b.val
  have hu : #U ≤ μ := by
    refine unionBound hm hb _ (fun b => ?_)
    have hsub : Iic b.val ⊆ insert b.val (Iio b.val) :=
      fun _ h => mem_insert_iff.mpr (eq_or_lt_of_le h)
    apply (mk_le_mk_of_subset hsub).trans
    exact mk_insert_le.trans ((add_le_add (hio _) (one_lt_aleph0.le.trans hm)).trans
      (add_eq_self hm).le)
  obtain ⟨x,hx,ho⟩ := outside (hu.trans_lt ha)
  exact ⟨x,hx,fun y hy => lt_of_not_ge fun h => ho (mem_iUnion.mpr ⟨⟨y,hy⟩,h⟩)⟩

lemma avoid.{u} {V : Type} {κ : Cardinal.{0}}
    (hr : CardinalCountableColorRamsey (Cardinal.lift.{u} κ))
    (R : ℕ → V → V → Prop)
    (hs : ∀ i x y, R i x y → R i y x)
    (ht : ∀ i x y z, R i x y → R i x z → R i y z → False)
    (A : Set V) (ha : #A = κ) :
    ∃ B : Set V, B ⊆ A ∧ #B = κ ∧ ∀ i, ∀ x ∈ B, ∀ y ∈ B, ¬ R i x y := by
  classical
  by_contra hn
  refine layers ha (fun i x y => R i x.val y.val) (fun i _ _ => hs i _ _)
    (fun i _ _ _ => ht i _ _ _) ?_ hr
  intro S hS
  by_contra! h
  refine hn ⟨Subtype.val '' S, ?_, (mk_image_eq Subtype.val_injective).trans hS, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h i x hx y hy

lemma avoidRows.{u} {V : Type} [LinearOrder V] {κ : Cardinal.{0}}
    (hr : CardinalCountableColorRamsey (Cardinal.lift.{u} κ))
    (F : ℕ → V → Set V) (hl : ∀ i x, F i x ⊆ Iio x)
    (hi : ∀ i x, ∀ y ∈ F i x, ∀ z ∈ F i x, y ≠ z → z ∉ F i y)
    (A : Set V) (ha : #A = κ) :
    ∃ B : Set V, B ⊆ A ∧ #B = κ ∧ ∀ i, ∀ x ∈ B, ∀ y ∈ B, y ∉ F i x := by
  obtain ⟨B,hs,hb,h⟩ := avoid hr (fun i x y => x ∈ F i y ∨ y ∈ F i x)
    (fun _ _ _ e => e.symm) (fun i => noTriangle (hl i) (hi i)) A ha
  exact ⟨B,hs,hb,fun i x hx y hy he => h i x hx y hy (Or.inr he)⟩

-- A localized form of the stick argument of Garti, Hayut and Shelah,
-- On a problem of Erdos and Hajnal, arXiv:2502.16625v2, Theorem 3.3.
set_option maxHeartbeats 600000 in
lemma avoidGuesses.{u} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hr : CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0})))
    (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω) (T : V → Set V)
    (S : Set V) (hS : #S = ℵ_ (ω + 1)) :
    ∃ A : Set V, A ⊆ S ∧ #A = ℵ_ (ω + 1) ∧ ∀ i, #(T i) = ℵ_ ω → ¬ T i ⊆ A := by
  classical
  choose E hE hcov using fun x => splitSmall (hio x)
  let good (x : V) (i : Iio x) := T i ⊆ Iio x ∧ #(T i) = ℵ_ ω
  let L (n : ℕ) (x : V) := (fun i : Iio x => T i.val) '' {i ∈ E x n | good x i}
  have small (n : ℕ) (x : V) : #(L n x) ≤ ℵ_ (n : Ordinal) :=
    mk_image_le.trans ((mk_le_mk_of_subset (sep_subset _ _)).trans (hE x n))
  have large (n : ℕ) (x : V) : ∀ U ∈ L n x,
      U ⊆ Iio x ∧ Order.succ (ℵ_ (n : Ordinal)) < #U := by
    rintro _ ⟨i, ⟨_,hs,he⟩, rfl⟩
    refine ⟨hs, ?_⟩
    rw [he, succ_aleph]
    apply aleph_lt_aleph.mpr
    simpa only [Nat.cast_succ] using Ordinal.natCast_lt_omega0 (n+1)
  choose F hl hi hh using fun n => oneLayer (aleph0_le_aleph _) (L n) (small n) (large n)
  obtain ⟨A,hsub,ha,hfree⟩ := avoidRows hr F hl hi S hS
  refine ⟨A,hsub,ha,?_⟩
  intro i he hia
  have hm : ℵ₀ ≤ (ℵ_ ω : Cardinal.{0}) := aleph0_le_aleph _
  have hi' : #(insert i (T i) : Set V) ≤ ℵ_ ω :=
    mk_insert_le.trans ((add_le_add he.le (one_lt_aleph0.le.trans hm)).trans
      (add_eq_self hm).le)
  have hlt : ℵ_ ω < #A := by rw [ha, ← succ_aleph]; exact Order.lt_succ _
  obtain ⟨x,hx,hb⟩ := upper hm hio A _ hlt hi'
  let j : Iio x := ⟨i, hb i (mem_insert _ _)⟩
  obtain ⟨n, hn⟩ := hcov x j
  have hs : T i ⊆ Iio x := fun y hy => hb y (mem_insert_of_mem _ hy)
  have hT : T i ∈ L n x := ⟨j,⟨hn,hs,he⟩,rfl⟩
  obtain ⟨y,hy,hxy⟩ := hh n x (T i) hT
  exact hfree n x hx y (hia hy) hxy

lemma fromStick.{u} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hv : #V = ℵ_ (ω + 1)) (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω)
    (T : V → Set V)
    (hg : ∀ A : Set V, #A = ℵ_ (ω + 1) → ∃ i, T i ⊆ A ∧ #(T i) = ℵ_ ω) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0})) := by
  intro hr
  obtain ⟨A,_,ha,h⟩ := avoidGuesses hr hio T univ (mk_univ.trans hv)
  obtain ⟨i,hi,he⟩ := hg A ha
  exact h i he hi

-- Enumerate ranges of maps from the smaller cardinal. This needs only
-- the single cardinal equation at aleph omega.
lemma localPower.{u} (hp : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0})) := by
  classical
  let V := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  let U := (ℵ_ ω : Cardinal.{0}).ord.ToType
  have hv : #V = ℵ_ (ω + 1) := by simp [V]
  have hu : #U = ℵ_ ω := by simp [U]
  have hio (x : V) : #(Iio x) ≤ ℵ_ ω := by
    have he : (#V).ord = typeLT V := by simp [V]
    have ht := (Cardinal.mk_Iio_lt x he).trans_le hv.le
    exact Order.le_of_lt_succ (ht.trans_le (succ_aleph ω).ge)
  have hle : #(U → V) ≤ #V := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hu, hv, ← hp,
      ← power_mul, mul_eq_self (aleph0_le_aleph _)]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  have hl : #U ≤ #V := by rw [hu, hv, ← succ_aleph]; exact Order.le_succ _
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp hl
  let _ : Nonempty (U → V) := ⟨j⟩
  let t := Function.invFun (e : (U → V) → V)
  refine fromStick hv hio (fun i => range (t i)) ?_
  intro A ha
  obtain ⟨a⟩ := (Cardinal.le_def U A).mp (hl.trans (hv.le.trans ha.ge))
  let f : U → V := fun x => (a x).val
  have hf : Function.Injective f := Subtype.val_injective.comp a.injective
  have he : t (e f) = f := Function.leftInverse_invFun e.injective f
  refine ⟨e f, ?_, ?_⟩
  · rw [he]
    rintro _ ⟨x,rfl⟩
    exact (a x).property
  · rw [he]
    simpa only [Cardinal.lift_id, hu] using mk_range_eq_of_injective hf

-- The link graph in a row can be colored greedily, even when the row
-- itself contains triangles. Only earlier conflicts need be finite.
lemma greedy {V : Type} [LinearOrder V] [WellFoundedLT V]
    (B : V → Set V) (hb : ∀ x, (B x).Finite) :
    ∃ g : V → ℕ, ∀ x y, y < x → y ∈ B x → g y ≠ g x := by
  classical
  let bad (x : V) (p : ∀ y, y < x → ℕ) :=
    range (fun y : ↥(B x ∩ Iio x) => p y y.property.2)
  have pick (x : V) (p : ∀ y, y < x → ℕ) : ∃ k : ℕ, k ∉ bad x p := by
    let _ : Finite ↥(B x ∩ Iio x) := (Set.Finite.inter_of_left (hb x) _).to_subtype
    exact (Set.finite_range _).exists_notMem
  let step (x : V) (p : ∀ y, y < x → ℕ) := (pick x p).choose
  let g : V → ℕ := wellFounded_lt.fix step
  refine ⟨g, ?_⟩
  intro x y hy hm he
  have hx : g x ∉ bad x (fun d _ => g d) := by
    have eq : g x = step x (fun d _ => g d) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick x (fun d _ => g d)).choose_spec
  exact hx ⟨⟨y,hm,hy⟩,he⟩

lemma refineRows {V : Type} [LinearOrder V] [WellFoundedLT V]
    (F : V → Set V) (hl : ∀ x, F x ⊆ Iio x)
    (hs : ∀ x, ∀ y ∈ F x, (F x ∩ F y).Finite) :
    ∃ G : ℕ → V → Set V, (∀ k x, G k x ⊆ Iio x) ∧
      (∀ k x, ∀ y ∈ G k x, ∀ z ∈ G k x, y ≠ z → z ∉ G k y) ∧
      ∀ x, ∀ y ∈ F x, ∃ k, y ∈ G k x := by
  classical
  let B (x y : V) := if y ∈ F x then F x ∩ F y else ∅
  have hfin (x y : V) : (B x y).Finite := by
    unfold B
    split
    · next h => exact hs x y h
    · exact finite_empty
  choose g hg using fun x => greedy (B x) (hfin x)
  refine ⟨fun k x => {y ∈ F x | g x y = k}, fun _ x _ h => hl x h.1, ?_, ?_⟩
  · intro k x y hy z hz _ he
    have h : z ∈ B x y := by
      unfold B
      rw [if_pos hy.1]
      exact ⟨hz.1,he.1⟩
    exact hg x y z (hl y he.1) h (hz.2.trans hy.2.symm)
  · exact fun x y hy => ⟨g x y,hy,rfl⟩


-- Each fixed earlier index is available for all sufficiently late coordinates.
lemma coverLater {X : Type} (h : #X ≤ ℵ_ ω) :
    ∃ E : ℕ → Set X, (∀ n, #(E n) ≤ ℵ_ (n : Ordinal)) ∧
      ∀ x, ∃ m : ℕ, ∀ n ≥ m, x ∈ E n := by
  obtain ⟨D,hd,hc⟩ := splitSmall h
  let L (n j : ℕ) : Set X := if j ≤ n then D j else ∅
  refine ⟨fun n => ⋃ j, L n j, ?_, ?_⟩
  · intro n
    refine unionBound (aleph0_le_aleph _) (mk_nat.le.trans (aleph0_le_aleph _)) _ ?_
    intro j
    unfold L
    split
    · next h => exact (hd j).trans (aleph_le_aleph.mpr (Nat.cast_le.mpr h))
    · simp
  · intro x
    obtain ⟨m,hm⟩ := hc x
    exact ⟨m,fun n hn => mem_iUnion.mpr ⟨m, by simpa only [L, if_pos hn] using hm⟩⟩


lemma regularBound {W : Type} [LinearOrder W] [WellFoundedLT W]
    {μ : Cardinal.{0}} (hw : #W = μ) (ht : (#W).ord = typeLT W)
    (hr : μ.IsRegular) (S : Set W) (hs : #S < μ) :
    ∃ t, ∀ x ∈ S, x < t := by
  have hsmall (x : W) : #(Iic x) < μ := by
    have hsub : Iic x ⊆ insert x (Iio x) :=
      fun _ h => mem_insert_iff.mpr (eq_or_lt_of_le h)
    exact (mk_le_mk_of_subset hsub).trans_lt
      (mk_insert_le.trans_lt (add_one_lt_of_lt hr.1 ((mk_Iio_lt x ht).trans_le hw.le)))
  let B := ⋃ x : S, Iic x.val
  have hb : #B < μ :=
    (card_iUnion_lt_iff_forall_of_isRegular hr hs).mpr (fun _ => hsmall _)
  have hu : #B < #(Set.univ : Set W) := by rwa [mk_univ,hw]
  obtain ⟨t,_,ho⟩ := outside hu
  exact ⟨t, fun x hx => lt_of_not_ge fun h => ho (mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩)⟩

-- A dominating family need not be increasing. Diagonalize over initial
-- segments of the index order to turn it into a scale.
set_option maxHeartbeats 600000 in
lemma makeScale {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω)
    (W : ℕ → Type) [∀ i, LinearOrder (W i)]
    (bd : ∀ n, ∀ S : Set (W n), #S ≤ ℵ_ (n : Ordinal) → ∃ t, ∀ x ∈ S, x < t)
    (d : V → ∀ n, W n)
    (hd : ∀ g : ∀ n, W n, ∃ j, ∃ m : ℕ, ∀ n ≥ m, g n < d j n) :
    ∃ f : V → ∀ n, W n,
      (∀ i j, i < j → ∃ m : ℕ, ∀ n ≥ m, f i n < f j n) ∧
      ∀ g : ∀ n, W n, ∃ j, ∃ m : ℕ, ∀ n ≥ m, g n < f j n := by
  classical
  choose E hs he using fun x => coverLater (hio x)
  let P := ∀ n, W n
  let B (x : V) (p : ∀ y, y < x → P) (n : ℕ) : Set (W n) :=
    insert (d x n) (range (fun y : E x n => p y.val y.val.property n))
  have small (x : V) (p : ∀ y, y < x → P) (n : ℕ) : #(B x p n) ≤ ℵ_ (n : Ordinal) := by
    have hm : ℵ₀ ≤ (ℵ_ (n : Ordinal) : Cardinal.{0}) := aleph0_le_aleph _
    exact mk_insert_le.trans ((add_le_add (mk_range_le.trans (hs x n))
      (one_lt_aleph0.le.trans hm)).trans (add_eq_self hm).le)
  let step (x : V) (p : ∀ y, y < x → P) (n : ℕ) := (bd n (B x p n) (small x p n)).choose
  let f : V → P := wellFounded_lt.fix step
  have hf (x : V) (n : ℕ) : ∀ t ∈ B x (fun y _ => f y) n, t < f x n := by
    have eq : f x = step x (fun y _ => f y) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (bd n (B x (fun y _ => f y) n) (small x (fun y _ => f y) n)).choose_spec
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    obtain ⟨m,hm⟩ := he j ⟨i,hij⟩
    refine ⟨m, fun n hn => hf j n _ ?_⟩
    exact mem_insert_of_mem _ ⟨⟨⟨i,hij⟩,hm n hn⟩,rfl⟩
  · intro g
    obtain ⟨j,m,hm⟩ := hd g
    exact ⟨j,m,fun n hn => (hm n hn).trans (hf j n _ (mem_insert _ _))⟩

lemma avoidSparse.{u} {V : Type} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{0}} (hr : CardinalCountableColorRamsey (Cardinal.lift.{u} κ))
    (D : ℕ → V → Set V) (A : Set V) (ha : #A = κ) :
    ∃ B : Set V, B ⊆ A ∧ #B = κ ∧
      ∀ n, ∀ x ∈ B, ∀ y ∈ B, y < x → y ∈ D n x → (D n x ∩ D n y).Infinite := by
  let F (i : ℕ) (x : V) := {y | y < x ∧ y ∈ D i x ∧ (D i x ∩ D i y).Finite}
  have hl (i : ℕ) (x : V) : F i x ⊆ Iio x := fun _ h => h.1
  have hs (i : ℕ) (x : V) : ∀ y ∈ F i x, (F i x ∩ F i y).Finite :=
    fun _ hy => hy.2.2.subset (fun _ hz => ⟨hz.1.2.1,hz.2.2.1⟩)
  choose G hG hi hc using fun i => refineRows (F i) (hl i) (hs i)
  let U (m : ℕ) := G m.unpair.1 m.unpair.2
  obtain ⟨B,hb,hk,h⟩ := avoidRows hr U (fun m => hG _ _) (fun m => hi _ _) A ha
  refine ⟨B,hb,hk,?_⟩
  intro n x hx y hy hlt hd hf
  obtain ⟨k,hk⟩ := hc n x y ⟨hlt,hd,hf⟩
  exact h (Nat.pair n k) x hx y hy (by simpa only [U,Nat.unpair_pair] using hk)

lemma selectSets.{u} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hr : CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0})))
    (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω) (T : V → Set V) (D : ℕ → V → Set V)
    (S : Set V) (hS : #S = ℵ_ (ω + 1)) :
    ∃ B : Set V, B ⊆ S ∧ #B = ℵ_ (ω + 1) ∧
      (∀ i, #(T i) = ℵ_ ω → ¬ T i ⊆ B) ∧
      ∀ n, ∀ x ∈ B, ∀ y ∈ B, y < x → y ∈ D n x → (D n x ∩ D n y).Infinite := by
  obtain ⟨A,hs,ha,ht⟩ := avoidGuesses hr hio T S hS
  obtain ⟨B,hb,hk,hd⟩ := avoidSparse hr D A ha
  exact ⟨B,hb.trans hs,hk,fun i h hi => ht i h (hi.trans hb),hd⟩

lemma uniformTail {V : Type} (A : Set V) (ha : #A = ℵ_ (ω + 1))
    (P : V → ℕ → Prop) (hp : ∀ x ∈ A, ∃ m : ℕ, ∀ n ≥ m, P x n) :
    ∃ B : Set V, B ⊆ A ∧ #B = ℵ_ (ω + 1) ∧ ∃ m : ℕ, ∀ x ∈ B, ∀ n ≥ m, P x n := by
  classical
  choose g hg using fun x : A => hp x.val x.property
  have hr : (ℵ_ (ω + 1) : Cardinal.{0}).IsRegular := by
    rw [← succ_aleph]
    exact isRegular_succ (aleph0_le_aleph _)
  have hlt : #ℕ < (ℵ_ (ω + 1) : Cardinal.{0}).ord.cof := by
    rw [mk_nat, hr.cof_ord, ← succ_aleph]
    exact (aleph0_le_aleph _).trans_lt (Order.lt_succ _)
  obtain ⟨m,B,hs,hk,h⟩ := infinite_pigeonhole_set g _ ha.ge hr.1 hlt
  refine ⟨B, hs, ((mk_le_mk_of_subset hs).trans ha.le).antisymm hk, m, ?_⟩
  intro x hx n hn
  have he : g ⟨x,hs hx⟩ = m := h hx
  exact hg ⟨x,hs hx⟩ n (he.le.trans hn)

lemma largeTail {V : Type} [LinearOrder V] (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω)
    (A : Set V) (ha : #A = ℵ_ (ω + 1)) (j : V) :
    ∃ B : Set V, B ⊆ A ∧ #B = ℵ_ (ω + 1) ∧ ∀ x ∈ B, j < x := by
  let B := {x ∈ A | j < x}
  have hs : B ⊆ A := fun _ h => h.1
  refine ⟨B,hs,((mk_le_mk_of_subset hs).trans ha.le).antisymm ?_,fun _ h => h.2⟩
  by_contra! h
  have hB := Order.le_of_lt_succ (h.trans_le (succ_aleph ω).ge)
  have hm : ℵ₀ ≤ (ℵ_ ω : Cardinal.{0}) := aleph0_le_aleph _
  have hsmall : #(insert j B : Set V) ≤ ℵ_ ω :=
    mk_insert_le.trans ((add_le_add hB (one_lt_aleph0.le.trans hm)).trans (add_eq_self hm).le)
  have hlt : ℵ_ ω < #A := by rw [ha, ← succ_aleph]; exact Order.lt_succ _
  obtain ⟨x,hx,hh⟩ := upper hm hio A _ hlt hsmall
  have hj := hh j (mem_insert _ _)
  exact lt_irrefl x (hh x (mem_insert_of_mem _ ⟨hx,hj⟩))

-- In a family of triples avoiding the Specker pattern 001011, either
-- the third entries are bounded at every bounded second entry, or one
-- such unbounded section bounds the second entries at all large starts.
lemma barrier {V W : Type} [LinearOrder W] [Nonempty W]
    (a b c : V → W) (A : Set V)
    (h : ∀ x ∈ A, ∀ y ∈ A, a x < b x → b x < a y → a y < c x →
      c x < b y → b y < c y → False) :
    ∃ s : W, ∃ g : W → W, ∀ x ∈ A, s < a x → a x < b x → b x < c x →
      g (a x) < b x → g (b x) < c x → False := by
  classical
  by_cases hb : ∀ t : W, ∃ d : W, ∀ x ∈ A, a x < b x → b x ≤ t → c x ≤ d
  · choose g hg using hb
    obtain ⟨s⟩ := ‹Nonempty W›
    exact ⟨s,g,fun x hx _ hab _ _ hbc => (hg (b x) x hx hab le_rfl).not_gt hbc⟩
  · push Not at hb
    obtain ⟨s,hs⟩ := hb
    choose t ht ha hb hc using hs
    refine ⟨s, fun z => c (t z), ?_⟩
    intro y hy hsy _ hyc he _
    exact h _ (ht _) y hy (ha _) ((hb _).trans_lt hsy) (hc _) he hyc

lemma specker.{u} {V : Type} {κ : Cardinal.{0}} (hv : #V = κ)
    (W : ℕ → Type) [∀ i, LinearOrder (W i)] [∀ i, Nonempty (W i)]
    (a b c : V → ∀ i, W i)
    (hit : ∀ s : ∀ i, W i, ∀ g : ∀ i, W i → W i, ∀ A : Set V, #A = κ →
      ∃ x ∈ A, ∃ i, s i < a x i ∧ a x i < b x i ∧ b x i < c x i ∧
        g i (a x i) < b x i ∧ g i (b x i) < c x i) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} κ) := by
  classical
  let E (i : ℕ) (x y : V) := a x i < b x i ∧ b x i < a y i ∧ a y i < c x i ∧
    c x i < b y i ∧ b y i < c y i
  refine layers hv (fun i x y => E i x y ∨ E i y x) (fun _ _ _ h => h.symm) ?_ ?_
  · intro i x y z h₁ h₂ h₃
    unfold E at *
    grind
  · intro A ha
    by_contra hn
    have step (i : ℕ) := barrier (fun x => a x i) (fun x => b x i) (fun x => c x i) A
      (fun x hx y hy h₁ h₂ h₃ h₄ h₅ => hn ⟨i,x,hx,y,hy,Or.inl ⟨h₁,h₂,h₃,h₄,h₅⟩⟩)
    choose s g h using step
    obtain ⟨x,hx,i,h₁,h₂,h₃,h₄,h₅⟩ := hit s g A ha
    exact h i x hx h₁ h₂ h₃ h₄ h₅

lemma gaps {W I : Type} [LinearOrder W]
    (bd : ∀ S : Set W, #S ≤ #I → ∃ t : W, ∀ x ∈ S, x < t)
    (ntl : ∀ t : W, ∃ z, t < z)
    (w : W) (g : I → W → W) :
    ∃ x y z : W, x < y ∧ y < z ∧
      ∀ j, g j w < x ∧ g j x < y ∧ g j y < z := by
  classical
  obtain ⟨a,ha⟩ := bd (range (fun j => g j w)) mk_range_le
  obtain ⟨x,hx⟩ := ntl (max a w)
  obtain ⟨b,hb⟩ := bd (range (fun j => g j x)) mk_range_le
  obtain ⟨y,hy⟩ := ntl (max x b)
  obtain ⟨c,hc⟩ := bd (range (fun j => g j y)) mk_range_le
  obtain ⟨z,hz⟩ := ntl (max y c)
  refine ⟨x,y,z,(le_max_left _ _).trans_lt hy,(le_max_left _ _).trans_lt hz,?_⟩
  intro j
  exact ⟨(ha _ ⟨j,rfl⟩).trans ((le_max_left _ _).trans_lt hx),
    (hb _ ⟨j,rfl⟩).trans ((le_max_right _ _).trans_lt hy),
    (hc _ ⟨j,rfl⟩).trans ((le_max_right _ _).trans_lt hz)⟩

lemma smallTests.{u} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hv : #V = ℵ_ (ω + 1)) (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω)
    (W : ℕ → Type) [∀ n, LinearOrder (W n)] [∀ n, Nonempty (W n)]
    (bd : ∀ n, ∀ S : Set (W n), #S ≤ ℵ_ (n : Ordinal) → ∃ t, ∀ x ∈ S, x < t)
    (G : V → ∀ n, W n → W n)
    (dom : ∀ g : ∀ n, W n → W n, ∃ j, ∀ m : ℕ, ∃ n ≥ m, ∀ t, g n t ≤ G j n t) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0})) := by
  classical
  choose E hes hec using fun x => coverLater (hio x)
  let w (n : ℕ) := Classical.arbitrary (W n)
  have up (n : ℕ) (t : W n) : ∃ z, t < z := by
    have h : #({t} : Set (W n)) ≤ ℵ_ (n : Ordinal) := by
      rw [mk_singleton]
      exact one_lt_aleph0.le.trans (aleph0_le_aleph _)
    obtain ⟨z,hz⟩ := bd n _ h
    exact ⟨z,hz t rfl⟩
  have step (x : V) (n : ℕ) :=
    gaps (I := ↥(E x n)) (fun S h => bd n S (h.trans (hes x n)))
      (up n) (w n) (fun j => G j.val.val n)
  choose a b c hg using step
  refine specker hv W a b c ?_
  intro s g A ha
  obtain ⟨j,hj⟩ := dom (fun n t => max (s n) (g n t))
  have hlt : ℵ_ ω < #A := by rw [ha, ← succ_aleph]; exact Order.lt_succ _
  have hj' : #({j} : Set V) ≤ ℵ_ ω := by
    rw [mk_singleton]
    exact one_lt_aleph0.le.trans (aleph0_le_aleph _)
  obtain ⟨x,hx,hb⟩ := upper (aleph0_le_aleph _) hio A _ hlt hj'
  let k : Iio x := ⟨j,hb _ rfl⟩
  obtain ⟨m,hm⟩ := hec x k
  obtain ⟨n,hn,hd⟩ := hj m
  obtain ⟨h₁,h₂,h₃⟩ := (hg x n).2.2 ⟨k,hm n hn⟩
  exact ⟨x,hx,n, ((le_max_left _ _).trans (hd (w n))).trans_lt h₁,
    (hg x n).1,(hg x n).2.1,((le_max_right _ _).trans (hd (a x n))).trans_lt h₂,
    ((le_max_right _ _).trans (hd (b x n))).trans_lt h₃⟩

-- Avoiding 001011 forces bounded fibers in one of the two projections.
-- Choosing the second projection first lets us fix the threshold s.
set_option maxHeartbeats 900000 in
lemma twoFibers.{u} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hv : #V = ℵ_ (ω + 1)) (hio : ∀ x : V, #(Iio x) ≤ ℵ_ ω)
    (W : ℕ → Type) [∀ n, LinearOrder (W n)] [∀ n, Nonempty (W n)]
    (f : V → ∀ n, W n)
    (hinc : ∀ i j, i < j → ∃ m : ℕ, ∀ n ≥ m, f i n < f j n)
    (hcof : ∀ g : ∀ n, W n, ∃ j, ∃ m : ℕ, ∀ n ≥ m, g n < f j n)
    (h : V → V) (hin : StrictMono h) (hlt : ∀ i, i < h i)
    (T : V → Set V) (D : ℕ → V → Set V)
    (hpair :
      let clean := fun A : Set V =>
        #A = ℵ_ (ω + 1) ∧ (∀ i, #(T i) = ℵ_ ω → ¬ T i ⊆ A) ∧
        (∀ n, ∀ x ∈ A, ∀ y ∈ A, y < x → y ∈ D n x → (D n x ∩ D n y).Infinite)
      let wide := fun (A : Set V) (n : ℕ) =>
        ∃ t, ∀ b, ∃ x ∈ A, f x n = t ∧ b < f (h x) n
      ∀ A B, clean A → clean B → ∀ m : ℕ, ∃ n ≥ m, wide A n ∧ wide B n) :
    ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} (ℵ_ (ω + 1) : Cardinal.{0})) := by
  classical
  intro hr
  let E (n : ℕ) (x y : V) :=
    f x n < f (h x) n ∧ f (h x) n < f y n ∧ f y n < f (h (h x)) n ∧
      f (h (h x)) n < f (h y) n ∧ f (h y) n < f (h (h y)) n
  let R (n : ℕ) (x y : V) := E n x y ∨ E n y x
  have ht (n : ℕ) (x y z : V) (h₁ : R n x y) (h₂ : R n x z) (h₃ : R n y z) : False := by
    unfold R E at h₁ h₂ h₃
    grind
  obtain ⟨A,_,ha,hno⟩ := avoid hr R (fun _ _ _ e => e.symm) ht univ (mk_univ.trans hv)
  have st (x : V) (_ : x ∈ A) : ∃ m : ℕ, ∀ n ≥ m,
      f x n < f (h x) n ∧ f (h x) n < f (h (h x)) n := by
    obtain ⟨i,hi⟩ := hinc _ _ (hlt x)
    obtain ⟨j,hj⟩ := hinc _ _ (hlt (h x))
    exact ⟨max i j, fun n hn => ⟨hi n (le_max_left _ _ |>.trans hn),
      hj n (le_max_right _ _ |>.trans hn)⟩⟩
  obtain ⟨U,hu,huk,m,hm⟩ := uniformTail A ha _ st
  have him : #(h '' U) = ℵ_ (ω + 1) := (mk_image_eq hin.injective).trans huk
  obtain ⟨B,hB,hbk,hbt,hbd⟩ := selectSets hr hio T D _ him
  let Q (n : ℕ) (t : W n) := ∀ b, ∃ x ∈ B, f x n = t ∧ b < f (h x) n
  let s (n : ℕ) : W n :=
    if e : ∃ t, Q n t then e.choose else Classical.arbitrary _
  have hs (n : ℕ) (e : ∃ t, Q n t) : Q n (s n) := by
    simp only [s, dif_pos e]
    exact e.choose_spec
  obtain ⟨j,k,hk⟩ := hcof s
  obtain ⟨U',hu',huk',hgt⟩ := largeTail hio U huk j
  obtain ⟨P,hp,hpk,l,hl⟩ := uniformTail U' huk' (fun x n => f j n < f x n)
    (fun x hx => hinc j x (hgt x hx))
  obtain ⟨C,hC,hck,hct,hcd⟩ := selectSets hr hio T D P hpk
  obtain ⟨n,hn,⟨t,hw⟩,hb⟩ := hpair C B ⟨hck,hct,hcd⟩ ⟨hbk,hbt,hbd⟩ (max m (max k l))
  have hmn : m ≤ n := (le_max_left _ _).trans hn
  have hkn : k ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hln : l ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨u,huC,he,_⟩ := hw (s n)
  have hst : s n < t := (lt_trans (hk _ hkn) (hl u (hC huC) n hln)).trans_le he.le
  obtain ⟨v,hvB,hev,htv⟩ := hs n hb t
  obtain ⟨x,hx,rfl⟩ := hB hvB
  obtain ⟨y,hy,hey,hxy⟩ := hw (f (h (h x)) n)
  have hyU := hu' (hp (hC hy))
  exact hno n x (hu hx) y (hu hyU) (Or.inl ⟨(hm x hx n hmn).1,
    hev.le.trans_lt (hst.trans_le hey.ge), hey.le.trans_lt htv, hxy, (hm y hyU n hmn).2⟩)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @Erdos1168.erdos_1168 := by
  intro h₁ h₂
  apply finish
  have hk : 1 < (ℵ_ (ω + 1) : Cardinal.{0}) := one_lt_aleph0.trans_le (aleph0_le_aleph _)
  by_cases h : (ℵ_ (ω + 1) : Cardinal.{0}) ≤ 2 ^ ℵ₀
  · exact binary hk h
  have hp : (ℵ_ (ω + 1) : Cardinal.{0}) ≤ 2 ^ ℵ_ ω :=
    (succ_aleph ω).ge.trans (Order.succ_le_iff.mpr (Cardinal.cantor _))
  rcases hp.eq_or_lt with he | he
  · exact localPower he.symm
  let V := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  have hv : #V = ℵ_ (ω + 1) := by simp [V]
  have hio (x : V) : #(Iio x) ≤ ℵ_ ω := by
    have ho : (#V).ord = typeLT V := by simp [V]
    exact Order.le_of_lt_succ (((mk_Iio_lt x ho).trans_le hv.le).trans_le (succ_aleph ω).ge)
  obtain ⟨μ,hm,hr,d,hd⟩ := h₁
  let W (n : ℕ) := (μ n).ord.ToType
  have hw (n : ℕ) : #(W n) = μ n := by simp [W]
  have hn (n : ℕ) : Nonempty (W n) := by
    apply mk_ne_zero_iff.mp
    rw [hw]
    exact (aleph0_pos.trans_le (hr n).1.1).ne'
  let _ : ∀ n, Nonempty (W n) := hn
  have bd (n : ℕ) (S : Set (W n)) (hs : #S ≤ ℵ_ (n : Ordinal)) :
      ∃ t, ∀ x ∈ S, x < t :=
    regularBound (hw n) (by simp [W]) (hr n).1 S (hs.trans_lt (hr n).2.1)
  by_cases hdg : ∃ G : V → ∀ n, W n → W n, ∀ g : ∀ n, W n → W n,
      ∃ j, ∀ m : ℕ, ∃ n ≥ m, ∀ t, g n t ≤ G j n t
  · obtain ⟨G,hG⟩ := hdg
    exact smallTests hv hio W bd G hG
  obtain ⟨f,hi,hc⟩ := makeScale hio W bd d hd
  obtain ⟨p,hp',hlt,T,D,hpair⟩ := h₂ (lt_of_not_ge h) he μ hm hr hdg f hi hc
  exact twoFibers hv hio W f hi hc p hp' hlt T D hpair

end OMA.R_Erdos1168_erdos_1168_R1
