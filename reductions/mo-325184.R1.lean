import OMAStatements.S_mo_325184

-- Reduction mo-325184.R1 of Covering numbers - looking for a more combinatorial proof
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_325184_R1

/-
The strategy follows the minimum-base idea of Gitik and Shelah,
More on simple forcing notions and forcings with ideals, Theorem 1.5,
and the eventual closure dichotomy in Eisworth, The Pseudopower Dichotomy,
sections 4.1 and 5.3. All arguments below are about covering families.

Write D(a,t,q) for cov a a (succ t) (succ q). Thus q = 1 means
one set suffices and q = ω allows a countable union.

H1 asks for a local comparison at just one t between two singular
cardinals. Near the lower one a, all earlier D values at t are ≤ a,
and at a the value is already attained at its cofinality.
H2 concerns only the diagonal D(x,cf x,1). It rules out repeated first
large values in disjoint bands of cofinalities below a limit of
countable cofinality. Neither question asks about the range of cov.

The local questions use countable well-orders X equipped with a collection
M of ordinal functions. Read p as pairing, e as evaluation of codes for
bounded functions, and o,u,w as zero, one and omega. The operations on M
allow substitution, comparison, pairing and least search. The functions
c and f measure cardinality and cofinality by internal maps. The last
comparison defining D uses l for row lengths, g for the rows, h for
the target list, and k for the selected rows. Ignore target entries
outside a. The proof of reflect_system gives the size transfer. It
keeps both witnesses and counterexamples for the three comparisons.
In particular there is no assumption that all maps on X belong to M.

For general widths the proof refines covers, locates diagonal values
and codes initial segments. Shrinking the width and inducting on the
base brings us to H1. The first witnesses for consecutive jumps would
strictly decrease above a common cutoff. Only the absence of a common
cutoff requires H2.
-/

open Set Cardinal Order OMA.S_mo_325184

universe u v

def H1 : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X] [NoMaxOrder X]
    (M : Set (X → X)) (p : X → X → X) (e c f : X → X)
    (D : X → X → X → X) (o u w : X),
    IsBot o → o ⋖ u → IsLeast {i | (Iio i).Infinite} w →
    id ∈ M → e ∈ M → (∀ a, (fun _ => a) ∈ M) →
    (∃ l ∈ M, ∃ r ∈ M, ∀ i j, l (p i j) = i ∧ r (p i j) = j) →
    (∀ g ∈ M, ∀ h ∈ M, g ∘ h ∈ M ∧ (fun i => p (g i) (h i)) ∈ M ∧
      (fun i => if g i < h i then o else u) ∈ M) →
    (∀ g ∈ M, ∃ h ∈ M, ∀ i, (∃ j, g (p i j) = o) →
      IsLeast {j | g (p i j) = o} (h i)) →
    (∀ g ∈ M, ∀ a, ∃ b, ∀ i < a, g i < b) →
    (∀ a, ∃ b, ∀ g ∈ M, ∃ k < b, ∀ i < a, g i < a → e (p k i) = g i) →
    (∀ a z, c a ≤ z ↔ ∃ g ∈ M, InjOn g (Iio a) ∧ MapsTo g (Iio a) (Iio z)) →
    (∀ a z, f a ≤ z ↔ ∃ g ∈ M, ∀ i < a, ∃ j < z, i ≤ g j ∧ g j < a) →
    (∀ a t q z, c a = a → w ≤ t → t < a → o < q →
      (D a t q ≤ z ↔ ∃ g ∈ M, ∃ l ∈ M, (∀ i < z, l i < a) ∧
        ∀ h ∈ M, ∃ k ∈ M, ∀ i < t, h i < a →
          ∃ j < q, k j < z ∧ ∃ m < l (k j), g (p (k j) m) = h i)) →
    ∀ a b t q, c a = a → c b = b → c t = t → (q = u ∨ q = w) →
      w ≤ t → t < a → a < b → q < f a → f a ≤ t → q < f b → f b ≤ t →
      (∃ d < a, t < d ∧ ∀ i, d ≤ i → i < a → c i = i → D i t q ≤ a) →
      D a t q = D a (f a) q → b < D a t q → D b t q ≤ D a t q

def H2 : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X] [NoMaxOrder X]
    (M : Set (X → X)) (p : X → X → X) (e c f : X → X)
    (D : X → X → X → X) (o u w : X),
    IsBot o → o ⋖ u → IsLeast {i | (Iio i).Infinite} w →
    id ∈ M → e ∈ M → (∀ a, (fun _ => a) ∈ M) →
    (∃ l ∈ M, ∃ r ∈ M, ∀ i j, l (p i j) = i ∧ r (p i j) = j) →
    (∀ g ∈ M, ∀ h ∈ M, g ∘ h ∈ M ∧ (fun i => p (g i) (h i)) ∈ M ∧
      (fun i => if g i < h i then o else u) ∈ M) →
    (∀ g ∈ M, ∃ h ∈ M, ∀ i, (∃ j, g (p i j) = o) →
      IsLeast {j | g (p i j) = o} (h i)) →
    (∀ g ∈ M, ∀ a, ∃ b, ∀ i < a, g i < b) →
    (∀ a, ∃ b, ∀ g ∈ M, ∃ k < b, ∀ i < a, g i < a → e (p k i) = g i) →
    (∀ a z, c a ≤ z ↔ ∃ g ∈ M, InjOn g (Iio a) ∧ MapsTo g (Iio a) (Iio z)) →
    (∀ a z, f a ≤ z ↔ ∃ g ∈ M, ∀ i < a, ∃ j < z, i ≤ g j ∧ g j < a) →
    (∀ a t q z, c a = a → w ≤ t → t < a → o < q →
      (D a t q ≤ z ↔ ∃ g ∈ M, ∃ l ∈ M, (∀ i < z, l i < a) ∧
        ∀ h ∈ M, ∃ k ∈ M, ∀ i < t, h i < a →
          ∃ j < q, k j < z ∧ ∃ m < l (k j), g (p (k j) m) = h i)) →
    ∀ (v : X) (r b : ℕ → X), c v = v → f v = w → StrictMono r → StrictMono b →
      w ≤ r 0 → (∀ n, c (r n) = r n ∧ r n < v ∧ v < b n) →
      (∃ g ∈ M, ∃ l ∈ M, ∃ i : ℕ → X, StrictMono i ∧
        ∀ n, i n < w ∧ g (i n) = r n ∧ l (i n) = b n) →
      ¬∀ n, ∃ d < v, r (n+1) < d ∧ ∀ z, d ≤ z → z < v → c z = z →
        ∃ y, z < y ∧ y < v ∧ c y = y ∧ r n < f y ∧ f y ≤ r (n+1) ∧
          D y (f y) u = b n ∧ ∀ x, z < x → x < y → c x = x → f x ≤ r (n+1) →
            D x (f x) u ≤ y

variable {μ κ θ σ ν ρ τ δ : Cardinal.{u}}

lemma cover_min (μ : Cardinal.{u}) (hθ : θ ≤ κ) (hσ : 1 < σ) :
    ∃ P : Set (Set μ.out), IsCoveringFamily κ θ σ P ∧ #P = cov μ κ θ σ := by
  let S := {ν | ∃ P : Set (Set μ.out), IsCoveringFamily κ θ σ P ∧ #P = ν}
  change sInf S ∈ S
  apply csInf_mem
  let P := {B : Set μ.out | #B < κ}
  refine ⟨#P, P, ⟨fun _ h => h, ?_⟩, rfl⟩
  intro A hA
  exact ⟨{A}, singleton_subset_iff.mpr (hA.trans_le hθ),
    by simpa using hσ, by simp⟩

lemma cover_bound {P : Set (Set μ.out)} (hP : IsCoveringFamily κ θ σ P) :
    cov μ κ θ σ ≤ #P := by
  exact csInf_le' (show #P ∈ {ν | ∃ P : Set (Set μ.out),
    IsCoveringFamily κ θ σ P ∧ #P = ν} from ⟨P, hP, rfl⟩)

lemma cover_pull {X Y : Type u} {P : Set (Set Y)} (h : IsCoveringFamily κ θ σ P)
    (f : X ↪ Y) : IsCoveringFamily κ θ σ (Set.preimage f '' P) := by
  constructor
  · rintro _ ⟨B, hb, rfl⟩
    exact (mk_preimage_of_injective _ _ f.injective).trans_lt (h.1 B hb)
  intro A ha
  obtain ⟨Q, hQ, hq, hA⟩ := h.2 (f '' A) (mk_image_le.trans_lt ha)
  refine ⟨Set.preimage f '' Q, image_mono hQ, mk_image_le.trans_lt hq, ?_⟩
  intro x hx
  obtain ⟨B, hb, hx'⟩ := mem_sUnion.mp (hA (mem_image_of_mem f hx))
  exact mem_sUnion.mpr ⟨_, mem_image_of_mem _ hb, hx'⟩

lemma cover_mono (hθ : θ ≤ κ) (hσ : 1 < σ) (hn : ν ≤ μ) (hr : ρ ≤ θ) :
    cov ν κ ρ σ ≤ cov μ κ θ σ := by
  obtain ⟨P,hP,e⟩ := cover_min μ hθ hσ
  have hl : #ν.out ≤ #μ.out := by simpa using hn
  obtain ⟨f⟩ := hl
  have hi := cover_pull hP f
  exact (cover_bound (θ := ρ) (P := Set.preimage f '' P)
    ⟨hi.1, fun A hA => hi.2 A (hA.trans_le hr)⟩).trans (mk_image_le.trans_eq e)

lemma cover_mk (X : Type u) (hX : #X ≤ ν) (hθ : θ ≤ κ) (hσ : 1 < σ)
    (hv : cov ν κ θ σ ≤ μ) :
    ∃ P : Set (Set X), IsCoveringFamily κ θ σ P ∧ #P ≤ μ := by
  obtain ⟨P, hP, e⟩ := cover_min ν hθ hσ
  have hl : #X ≤ #ν.out := by rwa [mk_out]
  obtain ⟨f⟩ := hl
  exact ⟨_, cover_pull hP f, mk_image_le.trans (e.le.trans hv)⟩

lemma size_iUnion {X I : Type u} (hμ : ℵ₀ ≤ μ) (hi : #I ≤ μ)
    (P : I → Set X) (hp : ∀ i, #(P i) ≤ μ) : #(⋃ i, P i) ≤ μ := by
  refine (mk_iUnion_le _).trans ?_
  calc #I * ⨆ i, #(P i) ≤ μ * μ := mul_le_mul' hi (ciSup_le' hp)
       _ = μ := Cardinal.mul_eq_self hμ

lemma base_lb (hk : ℵ₀ ≤ κ) (hm : κ < μ) (hθ : θ ≤ κ) (ht : 1 < θ)
    (hs : 1 < σ) : μ ≤ cov μ κ θ σ := by
  obtain ⟨P, hP, e⟩ := cover_min μ hθ hs
  have hc : (univ : Set μ.out) ⊆ ⋃₀ P := by
    intro x _
    obtain ⟨Q,hQ,_,h⟩ := hP.2 {x} (by simpa using ht)
    exact sUnion_mono hQ (h (mem_singleton x))
  have hb := (mk_le_mk_of_subset hc).trans (mk_sUnion_le P)
  rw [mk_univ, mk_out] at hb
  by_contra! hl
  exact (mul_lt_of_lt (hk.trans hm.le) (e.trans_lt hl)
    ((ciSup_le' (fun B : P => (hP.1 B B.property).le)).trans_lt hm)).not_ge hb

lemma union_bound {I X : Type u} (hs : σ = 2 ∨ σ = ℵ₁)
    (hI : #I < σ) (Q : I → Set X) (hQ : ∀ i, #(Q i) < σ) : #(⋃ i, Q i) < σ := by
  rcases hs with rfl | rfl
  · have h2 : ∀ a : Cardinal.{u}, a < 2 ↔ a ≤ 1 := by
      intro a
      have he : succ (1 : Cardinal.{u}) = 2 := by
        simpa only [Nat.cast_one, one_add_one_eq_two] using (Cardinal.succ_natCast.{u} 1)
      rw [← lt_succ_iff, he]
    rw [h2]
    exact (mk_iUnion_le _).trans ((mul_le_mul' ((h2 _).mp hI)
      (ciSup_le' fun i => (h2 _).mp (hQ i))).trans (by simp))
  · exact lt_aleph_one_iff.mpr (size_iUnion le_rfl (lt_aleph_one_iff.mp hI)
      Q fun i => lt_aleph_one_iff.mp (hQ i))

lemma piece {X : Type u} (B : Set X) (ht : θ ≤ κ) (hs : 1 < σ)
    (hv : cov (#B) κ θ σ ≤ τ) :
    ∃ P : Set (Set X), #P ≤ τ ∧ (∀ C ∈ P, #C < κ) ∧
      ∀ A : Set X, #A < θ → ∃ Q : Set (Set X), Q ⊆ P ∧ #Q < σ ∧ A ∩ B ⊆ ⋃₀ Q := by
  obtain ⟨P,hP,h⟩ := cover_mk B le_rfl ht hs hv
  let f : B → X := Subtype.val
  refine ⟨Set.image f '' P, mk_image_le.trans h, ?_, ?_⟩
  · rintro _ ⟨C,hC,rfl⟩
    exact mk_image_le.trans_lt (hP.1 C hC)
  intro A hA
  obtain ⟨Q,hQ,hq,ha⟩ := hP.2 (f ⁻¹' A)
    ((mk_preimage_of_injective f A Subtype.val_injective).trans_lt hA)
  refine ⟨Set.image f '' Q, image_mono hQ, mk_image_le.trans_lt hq, ?_⟩
  rintro x ⟨hx, hb⟩
  obtain ⟨C,hC,hx'⟩ := mem_sUnion.mp (ha (show (⟨x,hb⟩ : B) ∈ f ⁻¹' A from hx))
  exact mem_sUnion.mpr ⟨_, mem_image_of_mem _ hC, ⟨⟨x,hb⟩,hx', rfl⟩⟩

lemma cov_from_blocks {X I : Type u} (hx : #X = ν) (ht : θ ≤ κ)
    (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ)
    (hw : ℵ₀ ≤ τ) (hi : #I ≤ τ) (B : I → Set X)
    (hv : ∀ i, cov (#(B i)) κ θ σ ≤ τ)
    (hb : ∀ A : Set X, #A < θ → ∃ J : Set I, #J < σ ∧ A ⊆ ⋃ j : J, B j) :
    cov ν κ θ σ ≤ τ := by
  choose P hp hP hc using fun i => piece (B i) ht hs' (hv i)
  let R := ⋃ i, P i
  have hR : IsCoveringFamily κ θ σ R := by
    constructor
    · intro C hC
      obtain ⟨i,hi'⟩ := mem_iUnion.mp hC
      exact hP i C hi'
    intro A hA
    obtain ⟨J,hJ,hj⟩ := hb A hA
    choose Q hQ hq ha using fun j : J => hc j A hA
    refine ⟨⋃ j, Q j, iUnion_subset (fun j => (hQ j).trans (subset_iUnion P j.val)),
      union_bound hs hJ Q hq, ?_⟩
    intro x h
    obtain ⟨j,h'⟩ := mem_iUnion.mp (hj h)
    exact sUnion_mono (subset_iUnion Q j) (ha j ⟨h,h'⟩)
  have hle : #ν.out ≤ #X := by rw [mk_out, hx]
  obtain ⟨f⟩ := hle
  exact (cover_bound (cover_pull hR f)).trans (mk_image_le.trans (size_iUnion hw hi P hp))

lemma refinement (hκ : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hν : κ ≤ ν)
    (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ) (hw : ν ≤ τ)
    (hl : ∀ χ : Cardinal.{u}, χ < ν → cov χ κ θ σ ≤ τ)
    (hbig : cov ν ν θ σ ≤ τ) : cov ν κ θ σ ≤ τ := by
  obtain ⟨P,hP,e⟩ := cover_min ν (ht.trans hν) hs'
  refine cov_from_blocks (mk_out ν) ht hs hs' (hκ.trans (hν.trans hw)) (e.le.trans hbig)
    (fun i : P => i.val) (fun i => hl _ (hP.1 _ i.property)) ?_
  intro A ha
  obtain ⟨Q,hQ,hq,ha'⟩ := hP.2 A ha
  let f : Q → P := fun q => ⟨q.val,hQ q.property⟩
  refine ⟨Set.range f, mk_range_le.trans_lt hq, ?_⟩
  intro x hx
  obtain ⟨C,hC,h⟩ := mem_sUnion.mp (ha' hx)
  exact mem_iUnion.mpr ⟨⟨f ⟨C,hC⟩,mem_range_self _⟩,h⟩

lemma small_base (hn : ν < κ) (hs : 1 < σ) : cov ν κ θ σ ≤ 1 := by
  have h : IsCoveringFamily κ θ σ ({Set.univ} : Set (Set ν.out)) := by
    constructor
    · intro B hB
      have he : B = Set.univ := hB
      subst B
      simpa using hn
    intro A _
    exact ⟨{Set.univ}, subset_rfl, by simpa using hs, by simp⟩
  simpa using cover_bound h

lemma cof_inf (hν : ℵ₀ ≤ ν) : ℵ₀ ≤ ν.ord.cof :=
  Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord hν))

lemma initial_small (ν : Cardinal.{u}) (i : ν.ord.ToType) : #(Iio i) < ν := by
  simpa using mk_Iio_lt i (by simp)

lemma diag_cof (hν : ℵ₀ ≤ ν) (ht : θ ≤ ν) (hs : σ = 2 ∨ σ = ℵ₁)
    (hs' : 1 < σ) (hg : ν < cov ν ν θ σ) : σ ≤ ν.ord.cof ∧ ν.ord.cof < θ := by
  have hX : #ν.ord.ToType = ν := by simp
  have hbi : ∀ i : ν.ord.ToType, cov (#(Iio i)) ν θ σ ≤ ν :=
    fun i => (small_base (initial_small ν i) hs').trans (one_lt_aleph0.le.trans hν)
  have hnc : ∀ x : ν.ord.ToType, ∃ y, x < y := by
    intro x
    by_contra! hc
    have h : IsCofinal ({x} : Set ν.ord.ToType) := fun j => ⟨x, rfl, hc j⟩
    have hc' := Order.cof_le h
    rw [Ordinal.cof_toType, mk_singleton] at hc'
    exact one_lt_aleph0.not_ge ((cof_inf hν).trans hc')
  constructor
  · by_contra! h
    apply hg.not_ge
    refine cov_from_blocks hX ht hs hs' hν hX.le Iio hbi ?_
    intro A _
    obtain ⟨J,hJ,hj⟩ := Order.exists_cof_eq ν.ord.ToType
    rw [Ordinal.cof_toType] at hj
    refine ⟨J,hj.trans_lt h, ?_⟩
    intro x _
    obtain ⟨y,hxy⟩ := hnc x
    obtain ⟨j,hj',hy⟩ := hJ y
    exact mem_iUnion.mpr ⟨⟨j,hj'⟩,hxy.trans_le hy⟩
  · by_contra! h
    apply hg.not_ge
    refine cov_from_blocks hX ht hs hs' hν hX.le Iio hbi ?_
    intro A hA
    have hn : ¬IsCofinal A := by
      intro ha
      have hc := Order.cof_le ha
      rw [Ordinal.cof_toType] at hc
      exact hA.not_ge (h.trans hc)
    obtain ⟨y,hy⟩ := not_isCofinal_iff.mp hn
    refine ⟨{y}, by simpa using hs', ?_⟩
    intro x hx
    exact mem_iUnion.mpr ⟨⟨y,rfl⟩,hy x hx⟩

lemma find_diag (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hs : σ = 2 ∨ σ = ℵ₁)
    (hs' : 1 < σ) (hκμ : κ ≤ μ) (hm : μ ≤ τ) (hg : τ < cov μ κ θ σ) :
    ∃ ν, κ ≤ ν ∧ ν ≤ μ ∧ τ < cov ν ν θ σ := by
  let S := {χ | χ ≤ μ ∧ τ < cov χ κ θ σ}
  have h : S.Nonempty := ⟨μ,le_rfl,hg⟩
  let ν := Cardinal.lt_wf.min S h
  have hp : ν ≤ μ ∧ τ < cov ν κ θ σ := Cardinal.lt_wf.min_mem S h
  have hn : κ ≤ ν := by
    by_contra! hsmall
    exact hp.2.not_ge ((small_base hsmall hs').trans
      (one_lt_aleph0.le.trans (hk.trans (hκμ.trans hm))))
  refine ⟨ν, hn, hp.1, ?_⟩
  by_contra! hb
  apply hp.2.not_ge
  refine refinement hk ht hn hs hs' (hp.1.trans hm) ?_ hb
  intro χ hc
  exact le_of_not_gt fun h' => hc.not_ge
    (Cardinal.lt_wf.min_le (show χ ∈ S from ⟨hc.le.trans hp.1,h'⟩))

lemma cof_blocks (hν : ℵ₀ ≤ ν) :
    ∃ I : Set ν.ord.ToType, #I = ν.ord.cof ∧
      ∀ x : ν.ord.ToType, ∃ i : I, x ∈ Iio i.val := by
  obtain ⟨I,hI,hi⟩ := Order.exists_cof_eq ν.ord.ToType
  refine ⟨I, hi.trans (Ordinal.cof_toType _), ?_⟩
  intro x
  have hnc : ¬IsCofinal ({x} : Set ν.ord.ToType) := by
    intro h
    have hc' := Order.cof_le h
    rw [Ordinal.cof_toType, mk_singleton] at hc'
    exact one_lt_aleph0.not_ge ((cof_inf hν).trans hc')
  obtain ⟨y,hy⟩ := not_isCofinal_iff.mp hnc
  obtain ⟨i,hi',hyi⟩ := hI y
  exact ⟨⟨i,hi'⟩, (hy x rfl).trans_le hyi⟩

lemma code_blocks (hk : ℵ₀ ≤ κ) (hν : κ < ν) (ht : θ ≤ κ) (hs' : 1 < σ) (hs : σ ≤ ℵ₁)
    (hb : ∀ χ < ν, cov χ κ θ σ ≤ ν) :
    ∃ P : Set (Set ν.ord.ToType), #P ≤ ν ∧ (∀ C ∈ P, #C < κ) ∧
     ∀ A : Set ν.ord.ToType, #A < θ →
       ∃ D : Set P, #D ≤ ν.ord.cof ∧ A ⊆ ⋃ d : D, d.val.val := by
  have hi := hk.trans hν.le
  obtain ⟨I,hI,h⟩ := cof_blocks hi
  choose P hp hP hc using fun i : I =>
    piece (Iio i.val) ht hs' (hb _ (initial_small ν i.val))
  let R := ⋃ i, P i
  refine ⟨R,size_iUnion hi (hI.le.trans (Ordinal.cof_ord_le _)) P hp, ?_, ?_⟩
  · intro C hC
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hC
    exact hP i C hi'
  intro A ha
  choose Q hQ hq hA using fun i => hc i A ha
  let U := ⋃ i, Q i
  have hu : #U ≤ ν.ord.cof := size_iUnion (cof_inf hi) hI.le Q fun i =>
    (lt_aleph_one_iff.mp ((hq i).trans_le hs)).trans (cof_inf hi)
  have H : U ⊆ R := iUnion_subset fun i => (hQ i).trans (subset_iUnion P i)
  let f : U → R := fun q => ⟨q.val,H q.property⟩
  refine ⟨range f, mk_range_le.trans hu, ?_⟩
  intro x hx
  obtain ⟨i,hi'⟩ := h x
  obtain ⟨C,hC,hx'⟩ := mem_sUnion.mp (hA i ⟨hx,hi'⟩)
  let q : U := ⟨C, mem_iUnion.mpr ⟨i,hC⟩⟩
  exact mem_iUnion.mpr ⟨⟨f q,mem_range_self _⟩,hx'⟩

lemma diag_compress (hk : ℵ₀ ≤ κ) (hν : κ < ν) (ht : θ ≤ κ) (hr : ρ ≤ ν)
    (hs' : 1 < σ) (hs : σ ≤ ℵ₁) (hco : ν.ord.cof < ρ)
    (hb : ∀ χ < ν, cov χ κ θ σ ≤ ν) :
    cov ν ν θ σ ≤ cov ν ν ρ σ := by
  obtain ⟨P,hP,hp,h⟩ := code_blocks hk hν ht hs' hs hb
  obtain ⟨R,hR,e⟩ := cover_mk P hP hr hs' (le_refl (cov ν ν ρ σ))
  let F : Set P → Set ν.ord.ToType := fun B => ⋃ b : B, b.val.val
  have hf : IsCoveringFamily ν θ σ (F '' R) := by
    constructor
    · rintro _ ⟨B,hB,rfl⟩
      refine (mk_iUnion_le (fun b : B => b.val.val)).trans_lt ?_
      apply mul_lt_of_lt (hk.trans hν.le) (hR.1 B hB)
      exact (ciSup_le' (fun b : B => (hp _ b.val.property).le)).trans_lt hν
    intro A ha
    obtain ⟨D,hD,hA⟩ := h A ha
    obtain ⟨Q,hQ,hq,hd⟩ := hR.2 D (hD.trans_lt hco)
    refine ⟨F '' Q, image_mono hQ, mk_image_le.trans_lt hq, ?_⟩
    intro x hx
    obtain ⟨d,hdx⟩ := mem_iUnion.mp (hA hx)
    obtain ⟨B,hB,hb'⟩ := mem_sUnion.mp (hd d.property)
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem F hB,mem_iUnion.mpr ⟨⟨d.val,hb'⟩,hdx⟩⟩
  have hle : #ν.out ≤ #ν.ord.ToType := by simp
  obtain ⟨f⟩ := hle
  exact (cover_bound (cover_pull hf f)).trans (mk_image_le.trans (mk_image_le.trans e))

lemma below_jump (hν : ℵ₀ ≤ ν) (ht : θ < ν)
    (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ) (hs'' : σ ≤ ℵ₁)
    (hc : ν.ord.cof < ρ) (hr : ρ ≤ ν)
    (hj : cov ν ν ρ σ < cov ν ν θ σ)
    (δ : Cardinal.{u}) (hd : δ < ν) :
    ∃ χ, δ ≤ χ ∧ θ ≤ χ ∧ χ < ν ∧ ν < cov χ χ θ σ := by
  let κ := max (max δ θ) ℵ₀
  have hk : ℵ₀ ≤ κ := le_max_right _ _
  have hθ : θ ≤ κ := (le_max_right δ θ).trans (le_max_left _ _)
  have hn : κ < ν := max_lt (max_lt hd ht) ((cof_inf hν).trans_lt (hc.trans_le hr))
  by_contra! h
  apply hj.not_ge
  apply diag_compress hk hn hθ hr hs' hs'' hc
  intro ξ hξ
  rcases lt_or_ge ξ κ with hl|hl
  · exact (small_base hl hs').trans (one_lt_aleph0.le.trans hν)
  by_contra! hf
  obtain ⟨χ,hkχ,hχξ,hg⟩ := find_diag hk hθ hs hs' hl hξ.le hf
  exact hg.not_ge (h χ ((le_max_left δ θ).trans ((le_max_left _ _).trans hkχ))
    (hθ.trans hkχ) (hχξ.trans_lt hξ))

lemma shrink_width (hν : ℵ₀ ≤ ν) (hco : ν.ord.cof < θ) (ht : θ < ν)
    (hs : σ ≤ ν.ord.cof) (hs' : 1 < σ) (hr : ρ < θ) :
    ∃ κ < ν, succ ρ ≤ κ ∧ cov ν κ (succ ρ) σ ≤ cov ν ν θ σ := by
  obtain ⟨I,hI,h⟩ := cof_blocks hν
  obtain ⟨P,hP,e⟩ := cover_min ν ht.le hs'
  have hlarge : ∀ δ < ν, ∃ i : I, δ < #(Iio i.val) := by
    intro δ hd
    by_contra! hn
    have hu : (Set.univ : Set ν.ord.ToType) ⊆ ⋃ i : I, Iio i.val :=
      fun x _ => mem_iUnion.mpr (h x)
    have hl := (mk_le_mk_of_subset hu).trans (mk_iUnion_le (fun i : I => Iio i.val))
    have hb := mul_lt_of_lt hν (hI.trans_lt (hco.trans ht)) ((ciSup_le' hn).trans_lt hd)
    exact hb.not_ge (by simpa using hl)
  let b := fun i : I => max (succ ρ) (#(Iio i.val))
  let R := fun i : I => {C ∈ P | #C < b i}
  by_contra! hno
  have hfail : ∀ i : I, ∃ A : Set ν.out, #A < succ ρ ∧
      ¬∃ Q : Set (Set ν.out), Q ⊆ R i ∧ #Q < σ ∧ A ⊆ ⋃₀ Q := by
    intro i
    by_contra! hf
    have hc : IsCoveringFamily (b i) (succ ρ) σ (R i) :=
      ⟨fun _ hx => hx.2, by simpa using hf⟩
    apply (hno (b i) (max_lt ((succ_le_iff.mpr hr).trans_lt ht) (initial_small ν i.val)) (le_max_left _ _)).not_ge
    exact (cover_bound hc).trans ((mk_le_mk_of_subset (show R i ⊆ P from fun _ hx => hx.1)).trans e.le)
  choose A ha hA using hfail
  have hu : #(⋃ i, A i) < θ := (mk_iUnion_le _).trans_lt
    (mul_lt_of_lt ((cof_inf hν).trans hco.le) (hI.trans_lt hco)
      ((ciSup_le' fun i => lt_succ_iff.mp (ha i)).trans_lt hr))
  obtain ⟨Q,hQ,hq,hcover⟩ := hP.2 _ hu
  have hb : (⨆ q : Q, #q.val) < ν :=
    iSup_lt_of_lt_cof_ord (hq.trans_le hs) (fun q => hP.1 _ (hQ q.property))
  obtain ⟨i,hi⟩ := hlarge _ hb
  refine hA i ⟨Q, ?_, hq, (subset_iUnion A i).trans hcover⟩
  intro C hC
  have hl : #C ≤ ⨆ q : Q, #q.val := le_ciSup Cardinal.bddAbove_of_small (⟨C,hC⟩ : Q)
  exact ⟨hQ hC, (hl.trans_lt hi).trans_le (le_max_right _ _)⟩

lemma width_mono (hθ : θ ≤ κ) (hs' : 1 < σ) (hk : κ ≤ ν) :
    cov μ ν θ σ ≤ cov μ κ θ σ := by
  obtain ⟨P,hP,e⟩ := cover_min μ hθ hs'
  exact (cover_bound (P := P) ⟨fun C hC => (hP.1 C hC).trans_le hk, hP.2⟩).trans e.le

lemma rising {S : Set Cardinal.{u}} (h : S.Infinite) :
    ∃ f : ℕ → Cardinal.{u}, StrictMono f ∧ ∀ n, f n ∈ S := by
  let g := h.natEmbedding S
  have hp : S.IsPWO := Set.IsWF.isPWO Cardinal.lt_wf.wellFoundedOn
  obtain ⟨e,he⟩ := hp.exists_monotone_subseq (f := fun i => (g i).val) fun i => (g i).property
  refine ⟨fun n => (g (e n)).val, ?_,fun n => (g (e n)).property⟩
  intro i j hi
  exact (he hi.le).lt_of_ne fun h' => hi.ne (e.injective (g.injective (Subtype.ext h')))

lemma finite_k (hk : κ < ℵ₀) : (Iic κ).Finite := by
  obtain ⟨n,rfl⟩ := Cardinal.lt_aleph0.mp hk
  refine ((Set.finite_Iic n).image (fun i : ℕ => (i : Cardinal.{u}))).subset ?_
  intro c hc
  have hh : c ≤ n := hc
  obtain ⟨m,rfl⟩ := Cardinal.lt_aleph0.mp (hh.trans_lt natCast_lt_aleph0)
  exact ⟨m, show m ≤ n by exact_mod_cast hh, rfl⟩

lemma bad_sequence (hk : ℵ₀ ≤ κ) (hm : κ < μ) (hs' : 1 < σ)
    (h : ((fun θ => cov μ κ θ σ) '' Iic κ).Infinite) :
    ∃ t : ℕ → Cardinal.{u}, StrictMono t ∧ (∀ n, t n < κ) ∧
      (∀ n, μ < cov μ κ (t n) σ) ∧ StrictMono (fun n => cov μ κ (t n) σ) := by
  obtain ⟨f,hf,hf'⟩ := rising h
  choose s hs he using hf'
  have hm' : StrictMono s := by
    intro i j hij
    by_contra! hji
    apply (hf hij).not_ge
    rw [← he i, ← he j]
    exact cover_mono (hs i) hs' le_rfl hji
  have ht : 1 < s 2 := by
    have h0 : (0 : Cardinal.{u}) < s 1 := (zero_le : (0 : Cardinal.{u}) ≤ s 0).trans_lt (hm' (by decide))
    exact (Cardinal.one_le_iff_ne_zero.mpr h0.ne').trans_lt (hm' (by decide))
  have hb : μ ≤ f 2 := by
    rw [← he 2]
    exact base_lb hk hm (hs 2) ht hs'
  refine ⟨fun n => s (n+3), fun _ _ h => hm' (Nat.add_lt_add_right h 3), ?_, ?_, ?_⟩
  · intro n
    exact (hm' (Nat.lt_succ_self _)).trans_le (hs (n+4))
  · intro n
    simpa only [← he (n+3)] using (hb.trans_lt (hf (show 2 < n+3 by omega)))
  intro i j hij
  exact (he _).trans_lt ((hf (Nat.add_lt_add_right hij 3)).trans_eq (he _).symm)

lemma raised_sequence (hk : ℵ₀ ≤ κ) (hm : κ < μ) (hs' : 1 < σ)
    (h : ((fun θ => cov μ κ θ σ) '' Iic κ).Infinite) :
    ∃ r : ℕ → Cardinal.{u}, StrictMono r ∧ (∀ n, succ (r n) < κ) ∧
      (∀ n, μ < cov μ κ (succ (r n)) σ) ∧ StrictMono (fun n => cov μ κ (succ (r n)) σ) := by
  obtain ⟨s,hsm,hsk,hsb,hsc⟩ := bad_sequence hk hm hs' h
  have hs (n : ℕ) : succ (s (2*n)) ≤ s (2*n+1) := succ_le_iff.mpr (hsm (by omega))
  have hl (n : ℕ) := (hs n).trans_lt (hsk _)
  refine ⟨fun n => s (2*n), fun i j hij => hsm (by omega), hl, ?_, ?_⟩
  · intro n
    exact (hsb _).trans_le (cover_mono (hl n).le hs' le_rfl (le_succ _))
  intro i j hij
  exact (cover_mono (hsk _).le hs' le_rfl (hs i)).trans_lt
    ((hsc (show 2*i+1 < 2*j by omega)).trans_le
      (cover_mono (hl j).le hs' le_rfl (le_succ _)))

open Ordinal
variable {a z t q : Ordinal.{u}}

lemma initial_enum (a : Ordinal.{u}) :
    ∃ j : a.card.out ↪ Ordinal.{u}, range j = Iio a := by
  have h : #a.card.out = #a.ToType := by simp
  obtain ⟨e⟩ := Cardinal.eq.mp h
  let r := ((· < ·) : a.ToType → a.ToType → Prop)
  let f : a.ToType ↪ Ordinal.{u} := (typein r).toRelEmbedding.toEmbedding
  refine ⟨e.toEmbedding.trans f, ?_⟩
  ext i
  change (∃ x, f (e x) = i) ↔ i < a
  have hr : Ordinal.type r = a := type_toType _
  constructor
  · rintro ⟨x,rfl⟩
    exact (typein_lt_type r (e x)).trans_eq hr
  intro hi
  obtain ⟨x,hx⟩ := typein_surj r (hi.trans_eq hr.symm)
  exact ⟨e.symm x, by rw [Equiv.apply_symm_apply]; exact hx⟩

lemma embed_below {Y : Type u} (h : #Y ≤ z.card) :
    ∃ j : Y ↪ Ordinal.{u}, ∀ y, j y < z := by
  obtain ⟨e,he⟩ := initial_enum z
  have hl : #Y ≤ #z.card.out := by simpa using h
  obtain ⟨f⟩ := hl
  refine ⟨f.trans e, fun y => ?_⟩
  exact (show e (f y) ∈ Iio z by rw [← he]; exact mem_range_self _)

lemma small_pre {Y : Type u} {j : Y → Ordinal.{u}}
    (hj : Function.Injective j) (g : Ordinal.{u} → Ordinal.{u}) (t : Ordinal.{u}) :
    #(j ⁻¹' (g '' Iio t)) ≤ t.card := by
  let S := j ⁻¹' (g '' Iio t)
  have h (x : S) : ∃ i < t, g i = j x := x.property
  choose f hf he using h
  have hi : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (hj ((he x).symm.trans ((congrArg g heq).trans (he y))))
  obtain ⟨e,hE⟩ := initial_enum t
  have hh (x : S) : f x ∈ range e := by rw [hE]; exact hf x
  choose b hb using hh
  have hh' : Function.Injective b := by
    intro x y heq
    exact hi ((hb x).symm.trans ((congrArg e heq).trans (hb y)))
  exact (mk_le_of_injective hh').trans_eq (mk_out _)

lemma ord_cover (p : (Ordinal.{u} × Ordinal.{u}) ≃ Ordinal.{u})
    (ha : a.card.ord = a) (hta : t < a) (hq : 0 < q) :
    (cov a.card a.card (succ t.card) (succ q.card)).ord ≤ z ↔
      ∃ g l : Ordinal.{u} → Ordinal.{u}, (∀ i < z, l i < a) ∧
        ∀ h : Ordinal.{u} → Ordinal.{u}, ∃ k : Ordinal.{u} → Ordinal.{u},
          ∀ i < t, h i < a → ∃ j < q, k j < z ∧ ∃ m < l (k j), g (p (k j, m)) = h i := by
  classical
  have hs : 1 < succ q.card := by
    rw [lt_succ_iff, Cardinal.one_le_iff_pos]
    simpa using hq
  have hta' : succ t.card ≤ a.card :=
    succ_le_iff.mpr (Cardinal.lt_ord.mp (hta.trans_eq ha.symm))
  obtain ⟨e,he⟩ := initial_enum a
  have he' (x) : e x < a := show e x ∈ Iio a by rw [← he]; exact mem_range_self _
  have hpos : 0 < a := lt_of_le_of_lt zero_le hta
  rw [Cardinal.ord_le]
  constructor
  · intro hle
    obtain ⟨P,hP,hp⟩ := cover_min a.card hta' hs
    obtain ⟨u,hu⟩ := embed_below (hp.le.trans hle)
    let len := fun B : P => (#B.val).ord
    have hlen (B : P) : len B < a :=
      (ord_lt_ord.mpr (hP.1 B B.property)).trans_eq ha
    choose v hv using fun B : P =>
      embed_below (Y := B.val) (z := len B) (by simp [len])
    let l := Function.extend u len (fun _ => 0)
    let row (B : P) := Function.extend (v B) (fun x : B.val => e x) (fun _ => 0)
    let R := Function.extend u row (fun _ _ => 0)
    let g := fun i => R (p.symm i).1 (p.symm i).2
    have hlu (B : P) : l (u B) = len B := u.injective.extend_apply _ _ B
    refine ⟨g,l,?_,?_⟩
    · intro i _
      by_cases hi : i ∈ range u
      · obtain ⟨B,rfl⟩ := hi
        rw [hlu]
        exact hlen B
      · have hn : ¬∃ x, u x = i := hi
        simpa [l,Function.extend,hn] using hpos
    intro h
    obtain ⟨Q,hQ,hq',hcov⟩ := hP.2 _ (lt_succ_iff.mpr (small_pre e.injective h t))
    obtain ⟨w,hw⟩ := embed_below (lt_succ_iff.mp hq')
    let f : Q → P := fun B => ⟨B.val,hQ B.property⟩
    let k := Function.extend w (fun B => u (f B)) (fun _ => 0)
    refine ⟨k,?_⟩
    intro i hi hia
    obtain ⟨x,hx⟩ := (show h i ∈ range e by rw [he]; exact hia)
    obtain ⟨B,hB,hx'⟩ := mem_sUnion.mp (hcov
      (show x ∈ e ⁻¹' (h '' Iio t) from ⟨i,hi,hx.symm⟩))
    let b : Q := ⟨B,hB⟩
    let y : (f b).val := ⟨x,hx'⟩
    refine ⟨w b,hw b,?_⟩
    have hkw : k (w b) = u (f b) := w.injective.extend_apply _ _ b
    rw [hkw,hlu]
    refine ⟨hu _,v _ y,hv _ y,?_⟩
    simp only [g,p.symm_apply_apply]
    have hu' : R (u (f b)) = row (f b) := u.injective.extend_apply _ _ _
    rw [hu']
    exact ((v (f b)).injective.extend_apply _ _ y).trans hx
  rintro ⟨g,l,hl,H⟩
  obtain ⟨u,hu⟩ := initial_enum z
  let B := fun i => e ⁻¹' ((fun m => g (p (i,m))) '' Iio (l i))
  let P := range (fun x => B (u x))
  have hP : IsCoveringFamily a.card (succ t.card) (succ q.card) P := by
    constructor
    · rintro _ ⟨x,rfl⟩
      have hx : u x ∈ Iio z := by rw [← hu]; exact mem_range_self _
      exact (small_pre e.injective _ _).trans_lt
        (Cardinal.lt_ord.mp ((hl (u x) hx).trans_eq ha.symm))
    intro A hA
    obtain ⟨v,hv⟩ := embed_below (lt_succ_iff.mp hA)
    let h := Function.extend v (fun x : A => e x) (fun _ => 0)
    obtain ⟨k,hk⟩ := H h
    obtain ⟨w,hw⟩ := initial_enum q
    let Q := (fun x => B (k (w x))) '' {x | k (w x) < z}
    refine ⟨Q,?_,lt_succ_iff.mpr (mk_image_le.trans ((mk_set_le _).trans_eq (mk_out _))),?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := (show k (w x) ∈ range u by rw [hu]; exact hx)
      exact ⟨i,congrArg B hi⟩
    intro x hx
    let y : A := ⟨x,hx⟩
    have hxy : h (v y) = e x := v.injective.extend_apply _ _ y
    obtain ⟨j,hj,hk',m,hm,hg⟩ := hk _ (hv y) (hxy.trans_lt (he' x))
    obtain ⟨i,rfl⟩ := (show j ∈ range w by rw [hw]; exact hj)
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem (fun x => B (k (w x)))
      (show i ∈ {x | k (w x) < z} from hk'),m,hm,hg.trans hxy⟩
  exact (cover_bound hP).trans (mk_range_le.trans_eq (mk_out _))

lemma ord_card_iff : a.card.ord ≤ z ↔
    ∃ g : Ordinal.{u} → Ordinal.{u}, InjOn g (Iio a) ∧ MapsTo g (Iio a) (Iio z) := by
  rw [Cardinal.ord_le, ← Cardinal.lift_le.{u+1}, ← Cardinal.mk_Iio_ordinal, ← Cardinal.mk_Iio_ordinal]
  constructor
  · rintro ⟨j⟩
    let g := Function.extend Subtype.val (fun i : Iio a => (j i).val) (fun _ => 0)
    have hg (i : Iio a) : g i = j i := Subtype.val_injective.extend_apply _ _ i
    refine ⟨g,?_,fun i hi => ?_⟩
    · intro i hi k hk he
      rw [show g i = _ from hg ⟨i,hi⟩,show g k = _ from hg ⟨k,hk⟩] at he
      exact congrArg Subtype.val (j.injective (Subtype.ext he))
    · rw [show g i = _ from hg ⟨i,hi⟩]
      exact (j ⟨i,hi⟩).property
  rintro ⟨g,hg,hg'⟩
  exact mk_le_of_injective (f := fun i : Iio a => (⟨g i,hg' i.property⟩ : Iio z))
    (fun i k h => Subtype.ext (hg i.property k.property (congrArg Subtype.val h)))

lemma ord_cof_iff : a.cof.ord ≤ z ↔
    ∃ g : Ordinal.{u} → Ordinal.{u}, ∀ i < a, ∃ j < z, i ≤ g j ∧ g j < a := by
  rw [Cardinal.ord_le, ← Cardinal.lift_le.{u+1}, ← Cardinal.mk_Iio_ordinal, Ordinal.lift_cof, ← Ordinal.cof_Iio]
  constructor
  · intro h
    obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (Iio a)
    obtain ⟨j⟩ := he.le.trans h
    let g := Function.extend j (fun i : S => i.val.val) (fun _ => 0)
    let G := Function.extend Subtype.val g (fun _ => 0)
    refine ⟨G,?_⟩
    intro i hi
    obtain ⟨k,hk,hik⟩ := hS ⟨i,hi⟩
    let b : S := ⟨k,hk⟩
    refine ⟨j b,(j b).property,?_⟩
    have he' : G (j b) = k.val := (Subtype.val_injective.extend_apply _ _ (j b)).trans
      (j.injective.extend_apply _ _ b)
    rw [he']
    exact ⟨hik,k.property⟩
  rintro ⟨g,hg⟩
  let S := (Subtype.val : Iio a → Ordinal.{u}) ⁻¹' (g '' Iio z)
  have hs : IsCofinal S := by
    intro i
    obtain ⟨j,hj,hi,hj'⟩ := hg i i.property
    exact ⟨⟨g j,hj'⟩,⟨j,hj,rfl⟩,hi⟩
  exact (Order.cof_le hs).trans
    ((mk_preimage_of_injective Subtype.val _ Subtype.val_injective).trans mk_image_le)

lemma full_pairs : Nonempty ((Ordinal.{u} × Ordinal.{u}) ≃ Ordinal.{u}) := by
  apply Cardinal.eq.mp
  simp only [mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_eq_self (aleph0_le_mk _)

lemma small_bound (g : Ordinal.{u} → Ordinal.{u}) (a : Ordinal.{u}) :
    ∃ b, ∀ i < a, g i < b := by
  obtain ⟨b,hb⟩ := Ordinal.bddAbove_of_small (s := g '' Iio a)
  exact ⟨succ b,fun i hi => (hb (mem_image_of_mem _ hi)).trans_lt (lt_succ _)⟩

lemma full_eval (p : (Ordinal.{u} × Ordinal.{u}) ≃ Ordinal.{u}) :
    ∃ e : Ordinal.{u} → Ordinal.{u}, ∀ a, ∃ b, ∀ g : Ordinal.{u} → Ordinal.{u},
      ∃ k < b, ∀ i < a, g i < a → e (p (k,i)) = g i := by
  classical
  have inj (a : Ordinal.{u}) : Nonempty ((Iio a → Iio a) ↪ Ordinal.{u}) := by
    let Y := Shrink.{u} (Iio a → Iio a)
    obtain ⟨j,_⟩ := embed_below (Y := Y) (z := (#Y).ord) (by simp)
    exact ⟨(equivShrink.{u} _).toEmbedding.trans j⟩
  let J := fun a => (inj a).some
  let dec := fun a => Function.extend (J a) id (fun _ => id)
  let ev := fun (a k i : Ordinal.{u}) => if hi : i < a then (dec a k ⟨i,hi⟩).val else 0
  let e := fun x => ev (p.symm (p.symm x).1).1 (p.symm (p.symm x).1).2 (p.symm x).2
  refine ⟨e,fun a => ?_⟩
  let code := fun h => p (a,J a h)
  obtain ⟨b,hb⟩ := Ordinal.bddAbove_of_small (s := range code)
  refine ⟨succ b,fun g => ?_⟩
  let h := fun i : Iio a => if hv : g i < a then (⟨g i,hv⟩ : Iio a) else i
  refine ⟨code h,(hb (mem_range_self h)).trans_lt (lt_succ _),?_⟩
  intro i hi hg
  have hd : dec a (J a h) = h := (J a).injective.extend_apply _ _ h
  simp only [e,code,p.symm_apply_apply]
  change ev a (J a h) i = _
  rw [show ev a (J a h) i = (dec a (J a h) ⟨i,hi⟩).val from dif_pos hi, hd]
  exact congrArg Subtype.val (dif_pos hg)

lemma closed_countable {A : Type v} (s : Set A) (hs : s.Countable)
    (op : (Fin 8 → A) → Set A) (hc : ∀ x, (op x).Countable) :
    ∃ G : Set A, s ⊆ G ∧ G.Countable ∧
      ∀ x : Fin 8 → A, (∀ i, x i ∈ G) → op x ⊆ G := by
  let nextSet := fun B : Set A => B ∪ ⋃ x : Fin 8 → B, op (Subtype.val ∘ x)
  let B : ℕ → Set A := Nat.rec s (fun _ T => nextSet T)
  have hb (n : ℕ) : B n ⊆ B (n+1) := subset_union_left
  have hm : Monotone B := monotone_nat_of_le_succ hb
  have hn (n : ℕ) : (B n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      have := ih.to_subtype
      exact ih.union (countable_iUnion fun x : Fin 8 → B n => hc (Subtype.val ∘ x))
  refine ⟨⋃ n, B n,subset_iUnion B 0,countable_iUnion hn,?_⟩
  intro x hx
  choose f hf using fun i => mem_iUnion.mp (hx i)
  obtain ⟨n,h⟩ := (finite_range f).bddAbove
  let y : Fin 8 → B n := fun i => ⟨x i,hm (h (mem_range_self i)) (hf i)⟩
  apply subset_trans _ (subset_iUnion B (n+1))
  intro a ha
  exact Or.inr (mem_iUnion.mpr ⟨y,ha⟩)

lemma countable_classes {O : Type v} [Zero O] (s : Set O) (T : Set (O → O))
    (hs : s.Countable) (hT : T.Countable)
    (A : O → O → O → O → (O → O) → (O → O) → (O → O) → (O → O) → Set O)
    (B : O → O → O → O → (O → O) → (O → O) → (O → O) → (O → O) → Set (O → O))
    (h : ∀ a b c d g l r k, (A a b c d g l r k).Finite ∧ (B a b c d g l r k).Finite) :
    ∃ (S : Set O) (G : Set (O → O)), s ⊆ S ∧ T ⊆ G ∧ S.Countable ∧
      (∀ x ∈ S, (fun _ => x) ∈ G) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ g ∈ G, ∀ l ∈ G, ∀ r ∈ G, ∀ k ∈ G,
        A a b c d g l r k ⊆ S ∧ B a b c d g l r k ⊆ G := by
  let C : O → O → O := fun x _ => x
  let op (x : Fin 8 → O → O) :=
    C '' A (x 0 0) (x 1 0) (x 2 0) (x 3 0) (x 4) (x 5) (x 6) (x 7) ∪
    B (x 0 0) (x 1 0) (x 2 0) (x 3 0) (x 4) (x 5) (x 6) (x 7)
  have hop (x) : (op x).Countable := by
    have H := h (x 0 0) (x 1 0) (x 2 0) (x 3 0) (x 4) (x 5) (x 6) (x 7)
    exact ((H.1.image C).union H.2).countable
  obtain ⟨G,hG,hc,hcl⟩ := closed_countable _ ((hs.image C).union hT) op hop
  let S := C ⁻¹' G
  refine ⟨S,G,fun _ hu => hG (.inl (mem_image_of_mem C hu)),
    fun _ hu => hG (.inr hu),?_,fun _ hu => hu,?_⟩
  · apply (hc.image (fun f => f 0)).mono
    intro i hi
    exact ⟨C i,hi,rfl⟩
  intro a ha b hb c hc' d hd g hg l hl r hr k hk
  let x : Fin 8 → O → O := ![C a,C b,C c,C d,g,l,r,k]
  have hx : ∀ i, x i ∈ G := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc'
    · exact hd
    · exact hg
    · exact hl
    · exact hr
    · exact hk
  exact ⟨fun i hi => hcl x hx (.inl ⟨i,hi,rfl⟩),fun _ hi => hcl x hx (.inr hi)⟩

-- Simultaneously preserve both directions of the three comparisons.
set_option maxHeartbeats 2000000 in
lemma test_functions (p : (Ordinal.{u} × Ordinal.{u}) ≃ Ordinal.{u}) :
    let O := Ordinal.{u}
    ∃ (A : O → O → O → O → (O → O) → (O → O) → (O → O) → (O → O) → Set O)
      (B : O → O → O → O → (O → O) → (O → O) → (O → O) → (O → O) → Set (O → O)),
      (∀ a b c d g l r k, (A a b c d g l r k).Finite ∧ (B a b c d g l r k).Finite) ∧
      ∀ (S : Set Ordinal.{u}) (G : Set (Ordinal.{u} → Ordinal.{u})), 0 ∈ S → id ∈ G →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ g ∈ G, ∀ l ∈ G, ∀ r ∈ G, ∀ k ∈ G,
        A a b c d g l r k ⊆ S ∧ B a b c d g l r k ⊆ G) →
      (∀ a ∈ S, ∀ z ∈ S, a.card.ord ≤ z ↔ ∃ g ∈ G,
        (∀ i ∈ S, i < a → ∀ j ∈ S, j < a → g i = g j → i = j) ∧
        (∀ i ∈ S, i < a → g i < z)) ∧
      (∀ a ∈ S, ∀ z ∈ S, a.cof.ord ≤ z ↔ ∃ g ∈ G,
        ∀ i ∈ S, i < a → ∃ j ∈ S, j < z ∧ i ≤ g j ∧ g j < a) ∧
      (∀ a ∈ S, ∀ t ∈ S, ∀ q ∈ S, ∀ z ∈ S, a.card.ord = a → t < a → 0 < q →
        ((cov a.card a.card (succ t.card) (succ q.card)).ord ≤ z ↔
          ∃ g ∈ G, ∃ l ∈ G, (∀ i ∈ S, i < z → l i < a) ∧
            ∀ h ∈ G, ∃ k ∈ G, ∀ i ∈ S, i < t → h i < a →
              ∃ j ∈ S, j < q ∧ k j < z ∧ ∃ m ∈ S, m < l (k j) ∧ g (p (k j, m)) = h i)) := by
  classical
  intro O
  choose! J hJ hJ' using fun a z (h : (a : Ordinal.{u}).card.ord ≤ z) => ord_card_iff.mp h
  have failJ (a z : O) (g : O → O) (h : ¬(InjOn g (Iio a) ∧ MapsTo g (Iio a) (Iio z))) :
      ∃ i < a, ∃ j < a, (g i = g j ∧ i ≠ j) ∨ z ≤ g i := by
    by_contra hf
    exact h ⟨fun i hi j hj he => Classical.byContradiction fun hn =>
      hf ⟨i,hi,j,hj,.inl ⟨he,hn⟩⟩,fun i hi => lt_of_not_ge fun hn => hf ⟨i,hi,i,hi,.inr hn⟩⟩
  choose! I hi L hl hfail using failJ
  choose! F hF using fun a z (h : (a : Ordinal.{u}).cof.ord ≤ z) => ord_cof_iff.mp h
  choose! U hu hu' hu'' using fun a z i hh (h : (a : Ordinal.{u}).cof.ord ≤ z) =>
    hF a z h i hh
  have failF (a z : O) (g : O → O) (h : ¬∀ i < a, ∃ j < z, i ≤ g j ∧ g j < a) :
      ∃ i < a, ¬∃ j < z, i ≤ g j ∧ g j < a := by
    by_contra hf
    exact h fun i hi => Classical.byContradiction fun hn => hf ⟨i,hi,hn⟩
  choose! V hv hv' using failF
  let hit (q z : O) (g l h k : O → O) (i : O) :=
    ∃ j < q, k j < z ∧ ∃ m < l (k j), g (p (k j,m)) = h i
  let good (a t q z : O) (g l h k : O → O) :=
    ∀ i < t, h i < a → hit q z g l h k i
  let works (a t q z : O) (g l : O → O) :=
    (∀ i < z, l i < a) ∧ ∀ h, ∃ k, good a t q z g l h k
  choose! G₀ L₀ hw using fun (a t q z : O) (hh : ∃ g l, works a t q z g l) => hh
  choose! K hK using fun (a t q z : O) (h : O → O) (hh : ∃ g l, works a t q z g l) =>
    (hw a t q z hh).2 h
  have pick (q z i : O) (g l h k : O → O) (hh : hit q z g l h k i) :
      ∃ j m, j < q ∧ k j < z ∧ m < l (k j) ∧ g (p (k j,m)) = h i := by
    obtain ⟨j,hj,hj',m,hm,he⟩ := hh
    exact ⟨j,m,hj,hj',hm,he⟩
  choose! N P hn hn' hp hp' using pick
  have len (a z : O) (l : O → O) (h : ¬∀ i < z, l i < a) : ∃ i < z, a ≤ l i := by
    by_contra hn
    apply h
    intro i hi
    exact (not_le.mp (show ¬ a ≤ l i from fun hge => hn ⟨i,hi,hge⟩))
  choose! W hw₁ hw₂ using len
  have f₁ (a t q z : O) (g l : O → O) (h : ¬∀ r, ∃ k, good a t q z g l r k) :
      ∃ r, ∀ k, ¬ good a t q z g l r k := by
    push Not at h
    exact h
  choose! R hR using f₁
  have f₂ (a t q z : O) (g l r k : O → O) (h : ¬ good a t q z g l r k) :
      ∃ i < t, r i < a ∧ ¬ hit q z g l r k i := by
    unfold good at h
    push Not at h
    exact h
  choose! Y hy hy' hy'' using f₂
  let A := fun (a b c d : O) (g l r k : O → O) =>
    show Set O from {I a b g, L a b g, U a b c, V a b g, N a b c g l r k, P a b c g l r k,
      W a b g, Y a b c d g l r k}
  let B := fun (a b c d : O) (g l _ _ : O → O) =>
    show Set (O → O) from {J a b, F a b, G₀ a b c d, L₀ a b c d, K a b c d g, R a b c d g l}
  refine ⟨A,B,by intros; simp [A,B],?_⟩
  intro S G h0 hid hcl
  simp only [A,B,insert_subset_iff,singleton_subset_iff] at hcl
  refine ⟨?_,?_,?_⟩
  · intro a ha z hz
    have hc := hcl a ha z hz 0 h0 0 h0 id hid id hid id hid id hid
    constructor
    · intro h
      exact ⟨J a z,hc.2.1,fun i _ hi j _ hj => hJ a z h hi hj,
        fun i _ hi => hJ' a z h hi⟩
    rintro ⟨g,hg,hi',hl'⟩
    apply ord_card_iff.mpr
    refine ⟨g,?_⟩
    by_contra hf
    have h := (hcl a ha z hz 0 h0 0 h0 g hg id hid id hid id hid).1
    rcases hfail a z g hf with ⟨he,hne⟩|he
    · exact hne (hi' _ h.1 (hi a z g hf) _ h.2.1 (hl a z g hf) he)
    · exact he.not_gt (hl' _ h.1 (hi a z g hf))
  · intro a ha z hz
    constructor
    · intro h
      refine ⟨F a z,(hcl a ha z hz 0 h0 0 h0 id hid id hid id hid id hid).2.2.1,?_⟩
      intro i hi' hia
      exact ⟨U a z i,(hcl a ha z hz i hi' 0 h0 id hid id hid id hid id hid).1.2.2.1,
        hu a z i hia h,hu' a z i hia h,hu'' a z i hia h⟩
    rintro ⟨g,hg,h⟩
    apply ord_cof_iff.mpr
    refine ⟨g,?_⟩
    by_contra hf
    have hh := (hcl a ha z hz 0 h0 0 h0 g hg id hid id hid id hid).1.2.2.2.1
    obtain ⟨j,_,hj,he⟩ := h _ hh (hv a z g hf)
    exact hv' a z g hf ⟨j,hj,he⟩
  intro a ha t ht q hq z hz hca hta hq'
  rw [ord_cover p hca hta hq']
  constructor
  · intro H
    have h := (hcl a ha t ht q hq z hz id hid id hid id hid id hid).2.2.2
    refine ⟨G₀ a t q z,h.1,L₀ a t q z,h.2.1,fun i _ => (hw a t q z H).1 i,?_⟩
    intro r hr
    have hk := (hcl a ha t ht q hq z hz r hr id hid id hid id hid).2.2.2.2.2.1
    refine ⟨K a t q z r,hk,?_⟩
    intro i hi' hit' hia
    have hhit := hK a t q z r H i hit' hia
    have hpick := (hcl q hq z hz i hi' 0 h0 _ h.1 _ h.2.1 r hr _ hk).1.2.2.2.2
    exact ⟨_,hpick.1,hn _ _ _ _ _ _ _ hhit,hn' _ _ _ _ _ _ _ hhit,
      _,hpick.2.1,hp _ _ _ _ _ _ _ hhit,hp' _ _ _ _ _ _ _ hhit⟩
  rintro ⟨g,hg,l,hL,hlen,H⟩
  refine ⟨g,l,?_,?_⟩
  · by_contra hf
    have hh := (hcl a ha z hz 0 h0 0 h0 l hL id hid id hid id hid).1.2.2.2.2.2.2.1
    exact (hw₂ a z l hf).not_gt (hlen _ hh (hw₁ a z l hf))
  change ∀ r, ∃ k, good a t q z g l r k
  by_contra hf
  have hr := (hcl a ha t ht q hq z hz g hg l hL id hid id hid).2.2.2.2.2.2
  obtain ⟨k,hk,h⟩ := H _ hr
  have hn₀ := hR a t q z g l hf k
  have hh := (hcl a ha t ht q hq z hz g hg l hL _ hr k hk).1.2.2.2.2.2.2.2
  obtain ⟨j,_,hj,hj',m,_,hm,he⟩ := h _ hh (hy _ _ _ _ _ _ _ _ hn₀) (hy' _ _ _ _ _ _ _ _ hn₀)
  exact hy'' _ _ _ _ _ _ _ _ hn₀ ⟨j,hj,hj',m,hm,he⟩

set_option maxHeartbeats 1000000 in
lemma small_system (s : Set Ordinal.{u}) (T : Set (Ordinal.{u} → Ordinal.{u}))
    (hs : s.Countable) (hT : T.Countable) :
    ∃ (S : Set Ordinal.{u}) (G : Set (Ordinal.{u} → Ordinal.{u}))
      (p : (Ordinal.{u} × Ordinal.{u}) ≃ Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u}),
      s ⊆ S ∧ T ⊆ G ∧ S.Countable ∧
      0 ∈ S ∧ 1 ∈ S ∧ omega0 ∈ S ∧ (∀ n : ℕ, (n : Ordinal.{u}) ∈ S) ∧
      id ∈ G ∧ e ∈ G ∧ (fun x => (p.symm x).1) ∈ G ∧ (fun x => (p.symm x).2) ∈ G ∧
      (∀ x ∈ S, (fun _ => x) ∈ G) ∧ (∀ g ∈ G, ∀ x ∈ S, g x ∈ S) ∧
      (∀ a ∈ S, succ a ∈ S ∧ a.card.ord ∈ S ∧ a.cof.ord ∈ S) ∧
      (∀ a ∈ S, ∀ b ∈ S, p (a,b) ∈ S) ∧
      (∀ a ∈ S, ∀ t ∈ S, ∀ q ∈ S, (cov a.card a.card (succ t.card) (succ q.card)).ord ∈ S) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ∘ h ∈ G ∧ (fun i => p (g i,h i)) ∈ G ∧
        (fun i => if g i < h i then 0 else 1) ∈ G) ∧
      (∀ g ∈ G, (fun i => sInf {j | g (p (i,j)) = 0}) ∈ G) ∧
      (∀ g ∈ G, ∀ a ∈ S, ∃ b ∈ S, ∀ i < a, g i < b) ∧
      (∀ a ∈ S, ∃ b ∈ S, ∀ g ∈ G, ∃ k ∈ S, k < b ∧ ∀ i < a, g i < a → e (p (k,i)) = g i) ∧
      (∀ a ∈ S, ∀ z ∈ S, a.card.ord ≤ z ↔ ∃ g ∈ G,
        (∀ i ∈ S, i < a → ∀ j ∈ S, j < a → g i = g j → i = j) ∧
        (∀ i ∈ S, i < a → g i < z)) ∧
      (∀ a ∈ S, ∀ z ∈ S, a.cof.ord ≤ z ↔ ∃ g ∈ G,
        ∀ i ∈ S, i < a → ∃ j ∈ S, j < z ∧ i ≤ g j ∧ g j < a) ∧
      (∀ a ∈ S, ∀ t ∈ S, ∀ q ∈ S, ∀ z ∈ S, a.card.ord = a → t < a → 0 < q →
        ((cov a.card a.card (succ t.card) (succ q.card)).ord ≤ z ↔
          ∃ g ∈ G, ∃ l ∈ G, (∀ i ∈ S, i < z → l i < a) ∧
            ∀ h ∈ G, ∃ k ∈ G, ∀ i ∈ S, i < t → h i < a →
              ∃ j ∈ S, j < q ∧ k j < z ∧ ∃ m ∈ S, m < l (k j) ∧ g (p (k j, m)) = h i)) := by
  classical
  obtain ⟨p⟩ := full_pairs.{u}
  obtain ⟨e,he⟩ := full_eval p
  choose b hb using he
  choose k hk hke using hb
  choose bd hbd using small_bound.{u}
  obtain ⟨A,B,hab,habs⟩ := test_functions p
  let A' := fun (a b' c d : Ordinal.{u}) (g l r k' : Ordinal.{u} → Ordinal.{u}) =>
    A a b' c d g l r k' ∪ {g a,succ a,a.card.ord,a.cof.ord,p (a,b'),
      (cov a.card a.card (succ b'.card) (succ c.card)).ord,bd g a,b a,k a g}
  let B' := fun (a b' c d : Ordinal.{u}) (g l r k' : Ordinal.{u} → Ordinal.{u}) =>
    B a b' c d g l r k' ∪ {g ∘ l,fun i => p (g i,l i),
      fun i => if g i < l i then 0 else 1,fun i => sInf {j | g (p (i,j)) = 0}}
  have hfin : ∀ a b c d g l r k, (A' a b c d g l r k).Finite ∧ (B' a b c d g l r k).Finite := by
    intro a b c d g l r k
    obtain ⟨ha,hb⟩ := hab a b c d g l r k
    exact ⟨ha.union (by simp),hb.union (by simp)⟩
  let s' := insert 0 (insert 1 (insert omega0 (s ∪ range (Nat.cast : ℕ → Ordinal.{u}))))
  let T' := insert id (insert e (insert (fun x => (p.symm x).1) (insert (fun x => (p.symm x).2) T)))
  have hs' : s'.Countable := by simp [s',hs,Set.countable_range]
  have hT' : T'.Countable := by simp [T',hT]
  obtain ⟨S,G,hsS,hTG,hc,hconst,hcl⟩ := countable_classes _ _ hs' hT' A' B' hfin
  simp only [s',T',insert_subset_iff,union_subset_iff] at hsS hTG
  obtain ⟨h0,h1,hw,hs₀,hn⟩ := hsS
  obtain ⟨hid,he',hl,hr,ht⟩ := hTG
  have h₀ := habs S G h0 hid (by
    intro a ha b hb c hc d hd g hg l hl r hr k hk
    have h := hcl a ha b hb c hc d hd g hg l hl r hr k hk
    exact ⟨subset_union_left.trans h.1,subset_union_left.trans h.2⟩)
  simp only [A',B',union_subset_iff,insert_subset_iff,singleton_subset_iff] at hcl
  have hA := fun a ha b hb c hc g hg => (hcl a ha b hb c hc 0 h0 g hg id hid id hid id hid).1.2
  have hB := fun g hg l hl => (hcl 0 h0 0 h0 0 h0 0 h0 g hg l hl id hid id hid).2.2
  refine ⟨S,G,p,e,hs₀,ht,hc,h0,h1,hw,fun n => hn (mem_range_self n),hid,he',hl,hr,hconst,
    fun g hg x hx => (hA x hx 0 h0 0 h0 g hg).1,?_,?_,?_,?_,?_,?_,?_,h₀⟩
  · intro a ha
    have h := (hA a ha 0 h0 0 h0 id hid).2
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · exact fun a ha b hb => (hA a ha b hb 0 h0 id hid).2.2.2.2.1
  · exact fun a ha t ht q hq => (hA a ha t ht q hq id hid).2.2.2.2.2.1
  · intro g hg l hl
    have h := hB g hg l hl
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · exact fun g hg => (hB g hg id hid).2.2.2
  · exact fun g hg a ha => ⟨bd g a,(hA a ha 0 h0 0 h0 g hg).2.2.2.2.2.2.1,hbd g a⟩
  · intro a ha
    refine ⟨b a,(hA a ha 0 h0 0 h0 id hid).2.2.2.2.2.2.2.1,fun g hg => ?_⟩
    exact ⟨k a g,(hA a ha 0 h0 0 h0 g hg).2.2.2.2.2.2.2.2,hk a g,hke a g⟩

lemma countable_order {S : Set Ordinal.{u}} (hc : S.Countable)
    (hs : ∀ a ∈ S, succ a ∈ S) {R : Prop}
    (H : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X] [NoMaxOrder X]
      (j : X ↪o Ordinal.{u}), range j = S → R) : R := by
  have := hc.to_subtype
  let X := Shrink.{0} S
  let e : X ≃ S := (equivShrink.{0} S).symm
  let f : X → Ordinal.{u} := fun x => (e x).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let := LinearOrder.lift' f hf
  have : WellFoundedLT X := ⟨InvImage.wf f Ordinal.lt_wf⟩
  have : Countable X := Function.Injective.countable e.injective
  have hr : range f = S := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (e y).property
    intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have : NoMaxOrder X := by
    constructor
    intro x
    obtain ⟨y,hy⟩ := (show succ (f x) ∈ range f by rw [hr]; exact hs _ (e x).property)
    exact ⟨y,show f x < f y from (lt_succ _).trans_eq hy.symm⟩
  exact H X (OrderEmbedding.ofStrictMono f (fun _ _ h => h)) hr

lemma copy_omega {X : Type} [LinearOrder X] (j : X ↪o Ordinal.{u}) (w : X)
    (hw : j w = omega0) (hn : ∀ n : ℕ, (n : Ordinal.{u}) ∈ range j) :
    IsLeast {i | (Iio i).Infinite} w := by
  constructor
  · intro hf
    have hr : (range (Nat.cast : ℕ → Ordinal.{u})).Infinite :=
      infinite_range_of_injective Nat.cast_injective
    apply hr
    apply (hf.image j).subset
    rintro _ ⟨n,rfl⟩
    obtain ⟨x,hx⟩ := hn n
    exact ⟨x,j.lt_iff_lt.mp (by rw [hx,hw]; exact natCast_lt_omega0 _),hx⟩
  intro x hx
  apply le_of_not_gt
  intro h
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((j.strictMono h).trans_eq hw)
  apply hx
  have hfin : (Iio (j x)).Finite := by
    apply ((Set.finite_Iio n).image (Nat.cast : ℕ → Ordinal.{u})).subset
    intro i hi
    have hi' : i < (n : Ordinal.{u}) := lt_of_lt_of_eq hi hn
    obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp (hi'.trans (natCast_lt_omega0 _))
    exact ⟨m,Nat.cast_lt.mp hi',rfl⟩
  exact (hfin.preimage j.injective.injOn).subset (fun _ hi => j.strictMono hi)

-- Copy the system to a small type, retaining its embedding for comparisons.
set_option maxHeartbeats 1800000 in
lemma reflect_system (s : Set Ordinal.{u}) (T : Set (Ordinal.{u} → Ordinal.{u}))
    (hs : s.Countable) (hT : T.Countable) {R : Prop}
    (H : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X] [NoMaxOrder X]
    (M : Set (X → X)) (p : X → X → X) (e c f : X → X)
    (D : X → X → X → X) (o u w : X),
    IsBot o → o ⋖ u → IsLeast {i | (Iio i).Infinite} w →
    id ∈ M → e ∈ M → (∀ a, (fun _ => a) ∈ M) →
    (∃ l ∈ M, ∃ r ∈ M, ∀ i j, l (p i j) = i ∧ r (p i j) = j) →
    (∀ g ∈ M, ∀ h ∈ M, g ∘ h ∈ M ∧ (fun i => p (g i) (h i)) ∈ M ∧
      (fun i => if g i < h i then o else u) ∈ M) →
    (∀ g ∈ M, ∃ h ∈ M, ∀ i, (∃ j, g (p i j) = o) →
      IsLeast {j | g (p i j) = o} (h i)) →
    (∀ g ∈ M, ∀ a, ∃ b, ∀ i < a, g i < b) →
    (∀ a, ∃ b, ∀ g ∈ M, ∃ k < b, ∀ i < a, g i < a → e (p k i) = g i) →
    (∀ a z, c a ≤ z ↔ ∃ g ∈ M, InjOn g (Iio a) ∧ MapsTo g (Iio a) (Iio z)) →
    (∀ a z, f a ≤ z ↔ ∃ g ∈ M, ∀ i < a, ∃ j < z, i ≤ g j ∧ g j < a) →
    (∀ a t q z, c a = a → w ≤ t → t < a → o < q →
      (D a t q ≤ z ↔ ∃ g ∈ M, ∃ l ∈ M, (∀ i < z, l i < a) ∧
        ∀ h ∈ M, ∃ k ∈ M, ∀ i < t, h i < a →
          ∃ j < q, k j < z ∧ ∃ m < l (k j), g (p (k j) m) = h i)) →

    ∀ j : X ↪o Ordinal.{u}, s ⊆ range j →
      (∀ g ∈ T, ∃ v ∈ M, ∀ x, j (v x) = g (j x)) →
      (∀ n : ℕ, (n : Ordinal.{u}) ∈ range j) →
      j o = 0 → j u = 1 → j w = omega0 →
      (∀ a, j (c a) = (j a).card.ord) → (∀ a, j (f a) = (j a).cof.ord) →
      (∀ a t q, j (D a t q) =
        (cov (j a).card (j a).card (succ (j t).card) (succ (j q).card)).ord) → R) : R := by
  classical
  obtain ⟨S,G,p,e,hs₀,ht,hc,h0,h1,hw,hn,hid,he,hl,hr,hh,hev,hcf,hp,hd,hcomp,hmin,hbd,
    hcode,hcard,hcof,hcov⟩ := small_system s T hs hT
  apply countable_order hc (fun a ha => (hcf a ha).1)
  intro X _ _ _ _ j hj
  have mem (x) : j x ∈ S := by rw [← hj]; exact mem_range_self _
  have get (a) (ha : a ∈ S) : ∃ x, j x = a := by
    change a ∈ range j
    rwa [hj]
  obtain ⟨o,ho⟩ := get 0 h0
  obtain ⟨u₁,hu⟩ := get 1 h1
  obtain ⟨w,hw'⟩ := get omega0 hw
  choose c hc' using fun x => get _ (hcf _ (mem x)).2.1
  choose f hf' using fun x => get _ (hcf _ (mem x)).2.2
  choose D hD using fun x y z => get _ (hd _ (mem x) _ (mem y) _ (mem z))
  choose P hP using fun x y => get _ (hp _ (mem x) _ (mem y))
  have restrict (g) (hg : g ∈ G) : ∃ v : X → X, ∀ x, j (v x) = g (j x) := by
    choose v hv using fun x => get _ (hev g hg _ (mem x))
    exact ⟨v,hv⟩
  let M := {v : X → X | ∃ g ∈ G, ∀ x, j (v x) = g (j x)}
  obtain ⟨E,hE⟩ := restrict _ he
  have exX {U : Ordinal.{u} → Prop} {V : X → Prop} (h : ∀ i, U (j i) ↔ V i) :
      (∃ i ∈ S, U i) ↔ ∃ i, V i := by
    constructor
    · rintro ⟨i,hi,hU⟩
      obtain ⟨x,rfl⟩ := get i hi
      exact ⟨x,(h x).mp hU⟩
    rintro ⟨i,hi⟩
    exact ⟨j i,mem i,(h i).mpr hi⟩
  have allX {U : Ordinal.{u} → Prop} {V : X → Prop} (h : ∀ i, U (j i) ↔ V i) :
      (∀ i ∈ S, U i) ↔ ∀ i, V i := by
    constructor
    · exact fun hU i => (h i).mp (hU _ (mem i))
    intro hV i hi
    obtain ⟨x,rfl⟩ := get i hi
    exact (h x).mpr (hV x)
  have exG {U : (Ordinal.{u} → Ordinal.{u}) → Prop} {V : (X → X) → Prop}
      (h : ∀ g v, (∀ x, j (v x) = g (j x)) → (U g ↔ V v)) :
      (∃ g ∈ G, U g) ↔ ∃ v ∈ M, V v := by
    constructor
    · rintro ⟨g,hg,hU⟩
      obtain ⟨v,hv⟩ := restrict g hg
      exact ⟨v,⟨g,hg,hv⟩,(h g v hv).mp hU⟩
    rintro ⟨v,⟨g,hg,hv⟩,hV⟩
    exact ⟨g,hg,(h g v hv).mpr hV⟩
  have allG {U : (Ordinal.{u} → Ordinal.{u}) → Prop} {V : (X → X) → Prop}
      (h : ∀ g v, (∀ x, j (v x) = g (j x)) → (U g ↔ V v)) :
      (∀ g ∈ G, U g) ↔ ∀ v ∈ M, V v := by
    constructor
    · rintro hU v ⟨g,hg,hv⟩
      exact (h g v hv).mp (hU _ hg)
    intro hV g hg
    obtain ⟨v,hv⟩ := restrict g hg
    exact (h g v hv).mpr (hV v ⟨g,hg,hv⟩)
  refine H X M P E c f D o u₁ w ?_ ?_ (copy_omega j w hw' (by rw [hj]; exact hn))
    ⟨id,hid,fun _ => rfl⟩ ⟨e,he,hE⟩ (fun a => ⟨_,hh _ (mem a),fun _ => rfl⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j (by rw [hj]; exact hs₀)
    (by
      intro g hg
      obtain ⟨v,hv⟩ := restrict g (ht hg)
      exact ⟨v,⟨g,ht hg,hv⟩,hv⟩) (by rw [hj]; exact hn) ho hu hw' hc' hf' hD
  · intro x
    exact j.le_iff_le.mp (ho.trans_le zero_le)
  · refine ⟨j.lt_iff_lt.mp (by rw [ho,hu]; exact zero_lt_one),?_⟩
    intro x h h'
    have h₀ := ho.symm.trans_lt (j.strictMono h)
    have h₁ := (j.strictMono h').trans_eq hu
    exact h₁.not_ge (by simpa using succ_le_iff.mpr h₀)
  · obtain ⟨l,hl'⟩ := restrict _ hl
    obtain ⟨r,hr'⟩ := restrict _ hr
    refine ⟨l,⟨_,hl,hl'⟩,r,⟨_,hr,hr'⟩,fun i k => ?_⟩
    constructor
    · apply j.injective
      rw [hl',hP,p.symm_apply_apply]
    · apply j.injective
      rw [hr',hP,p.symm_apply_apply]
  · rintro v ⟨g,hg,hv⟩ y ⟨l,hL,hy⟩
    obtain ⟨ha,hb,hc⟩ := hcomp g hg l hL
    refine ⟨⟨_,ha,fun x => ?_⟩,⟨_,hb,fun x => ?_⟩,⟨_,hc,fun x => ?_⟩⟩
    · simp only [Function.comp_apply,hv,hy]
    · rw [hP,hv,hy]
    · simp only [← hv,← hy,j.lt_iff_lt,apply_ite j,ho,hu]
  · rintro v ⟨g,hg,hv⟩
    obtain ⟨h,hv'⟩ := restrict _ (hmin _ hg)
    refine ⟨h,⟨_,hmin _ hg,hv'⟩,?_⟩
    rintro i ⟨k,hk⟩
    have hi (x) : v (P i x) = o ↔ g (p (j i,j x)) = 0 := by
      rw [← j.injective.eq_iff,hv,hP,ho]
    let A := {x | g (p (j i,x)) = 0}
    have hm : sInf A ∈ A := csInf_mem ⟨j k,(hi k).mp hk⟩
    refine ⟨(hi _).mpr (by rw [hv']; exact hm),?_⟩
    intro y hy
    apply j.le_iff_le.mp
    rw [hv']
    exact csInf_le' (show j y ∈ A from (hi _).mp hy)
  · rintro v ⟨g,hg,hv⟩ a
    obtain ⟨b,hb,hb'⟩ := hbd _ hg _ (mem a)
    obtain ⟨x,rfl⟩ := get b hb
    refine ⟨x,fun i hi => j.lt_iff_lt.mp ?_⟩
    rw [hv]
    exact hb' _ (j.strictMono hi)
  · intro a
    obtain ⟨b,hb,hb'⟩ := hcode _ (mem a)
    obtain ⟨x,rfl⟩ := get b hb
    refine ⟨x,?_⟩
    rintro v ⟨g,hg,hv⟩
    obtain ⟨k,hk,hk',heq⟩ := hb' _ hg
    obtain ⟨y,rfl⟩ := get k hk
    refine ⟨y,j.lt_iff_lt.mp hk',fun i hi hv' => j.injective ?_⟩
    rw [hE,hP,hv]
    exact heq _ (j.strictMono hi) ((hv i).symm.trans_lt (j.strictMono hv'))
  · intro a z
    rw [← j.le_iff_le,hc',hcard _ (mem a) _ (mem z)]
    apply exG
    intro g v hv
    change _ ↔ (∀ i, i < a → ∀ l, l < a → v i = v l → i = l) ∧ (∀ i, i < a → v i < z)
    apply and_congr
    · apply allX
      intro i
      apply imp_congr j.lt_iff_lt
      apply allX
      intro l
      simp only [← hv,j.lt_iff_lt,j.injective.eq_iff]
    apply allX
    intro i
    simp only [← hv,j.lt_iff_lt]
  · intro a z
    rw [← j.le_iff_le,hf',hcof _ (mem a) _ (mem z)]
    apply exG
    intro g v hv
    apply allX
    intro i
    apply imp_congr j.lt_iff_lt
    apply exX
    intro l
    simp only [← hv,j.lt_iff_lt,j.le_iff_le]
  · intro a t q z ha _ ht hq
    have heq := (hc' a).symm.trans (congrArg j ha)
    rw [← j.le_iff_le,hD,hcov _ (mem a) _ (mem t) _ (mem q) _ (mem z)
      heq (j.strictMono ht) (ho.symm.trans_lt (j.strictMono hq))]
    apply exG
    intro g v hv
    apply exG
    intro l r hr
    apply and_congr
    · apply allX
      intro i
      simp only [← hr,j.lt_iff_lt]
    apply allG
    intro h x hx
    apply exG
    intro k y hy
    apply allX
    intro i
    apply imp_congr j.lt_iff_lt
    apply imp_congr (show h (j i) < j a ↔ x i < a by rw [← hx,j.lt_iff_lt])
    apply exX
    intro b
    apply and_congr j.lt_iff_lt
    apply and_congr (show k (j b) < j z ↔ y b < z by rw [← hy,j.lt_iff_lt])
    apply exX
    intro m
    simp only [← hy,← hr,← hP,← hv,← hx,j.lt_iff_lt,j.injective.eq_iff]

lemma two_succ : succ (1 : Cardinal.{u}) = 2 := by
  simpa only [Nat.cast_one,one_add_one_eq_two] using Cardinal.succ_natCast.{u} 1

lemma compare_fixed (h : H1) (χ : Cardinal.{u}) (hs : σ = 2 ∨ σ = ℵ₁)
    (hρ : ℵ₀ ≤ ρ) (ht : ρ < ν) (hv : ν < χ)
    (h₁ : σ ≤ ν.ord.cof) (h₂ : ν.ord.cof ≤ ρ) (h₃ : σ ≤ χ.ord.cof) (h₄ : χ.ord.cof ≤ ρ)
    (hδ : δ < ν) (hr : ρ < δ) (hb : ∀ ξ, δ ≤ ξ → ξ < ν → cov ξ ξ (succ ρ) σ ≤ ν)
    (heq : cov ν ν (succ ρ) σ = cov ν ν (succ ν.ord.cof) σ)
    (hbig : χ < cov ν ν (succ ρ) σ) :
    cov χ χ (succ ρ) σ ≤ cov ν ν (succ ρ) σ := by
  apply reflect_system {ν.ord,χ.ord,ρ.ord,δ.ord} ∅ (by simp) (by simp)
  intro X _ _ _ _ M p e c f D o u₁ w hbot hnext hw hid he hconst hpair hcomp hmin
    hbd hcode hcard hcof hcov j hj _ _ ho hu hw' hc hf hD
  have H := h X M p e c f D o u₁ w hbot hnext hw hid he hconst hpair hcomp hmin
    hbd hcode hcard hcof hcov
  have ca (x : X) {γ : Cardinal.{u}} (hx : j x = γ.ord) : c x = x := by
    apply j.injective
    rw [hc,hx,Cardinal.card_ord]
  have init (x : X) (hx : c x = x) : (j x).card.ord = j x :=
    (hc x).symm.trans (congrArg j hx)
  simp only [insert_subset_iff,singleton_subset_iff] at hj
  obtain ⟨⟨a,ha⟩,⟨b,hb'⟩,⟨t,ht'⟩,⟨d,hd⟩⟩ := hj
  obtain ⟨q,hq,hq',hq''⟩ : ∃ q, (q = u₁ ∨ q = w) ∧ succ (j q).card = σ ∧
      (j q).card.ord = j q := by
    rcases hs with rfl|rfl
    · exact ⟨u₁,.inl rfl,by rw [hu,Ordinal.card_one,two_succ],by simp [hu]⟩
    · exact ⟨w,.inr rfl,by rw [hw',Ordinal.card_omega0,succ_aleph0],by simp [hw']⟩
  have ltF (x : X) (hx : σ ≤ (j x).cof) : q < f x := by
    apply j.lt_iff_lt.mp
    rw [hf,← hq'',Cardinal.ord_lt_ord,← succ_le_iff,hq']
    exact hx
  have leF (x : X) (hx : (j x).cof ≤ ρ) : f x ≤ t := by
    apply j.le_iff_le.mp
    rw [hf,ht',Cardinal.ord_le_ord]
    exact hx
  have low : ∀ i, d ≤ i → i < a → c i = i → D i t q ≤ a := by
    intro i hi hi' hci
    have hd₀ := (hd.symm.le.trans (j.monotone hi)).trans_eq (init i hci).symm
    have ha₀ := (init i hci).trans_lt ((j.strictMono hi').trans_eq ha)
    apply j.le_iff_le.mp
    rw [hD,ht',Cardinal.card_ord,hq',ha,Cardinal.ord_le_ord]
    exact hb _ (ord_le_ord.mp hd₀) (ord_lt_ord.mp ha₀)
  have haD : j (D a t q) = (cov ν ν (succ ρ) σ).ord := by
    rw [hD,ha,ht',Cardinal.card_ord,Cardinal.card_ord,hq']
  have hcmp := H a b t q (ca a ha) (ca b hb') (ca t ht') hq
    (j.le_iff_le.mp (by rw [hw',ht',← ord_aleph0]; exact ord_le_ord.mpr hρ))
    (j.lt_iff_lt.mp (by rw [ht',ha]; exact ord_lt_ord.mpr ht))
    (j.lt_iff_lt.mp (by rw [ha,hb']; exact ord_lt_ord.mpr hv))
    (ltF a (by rw [ha]; exact h₁)) (leF a (by rw [ha]; exact h₂))
    (ltF b (by rw [hb']; exact h₃)) (leF b (by rw [hb']; exact h₄))
    ⟨d,j.lt_iff_lt.mp (by rw [hd,ha]; exact ord_lt_ord.mpr hδ),
      j.lt_iff_lt.mp (by rw [ht',hd]; exact ord_lt_ord.mpr hr),low⟩
    (j.injective (by rw [haD,hD,hf,ha,Cardinal.card_ord,Cardinal.card_ord,hq',heq]))
    (j.lt_iff_lt.mp (by rw [hb',haD]; exact ord_lt_ord.mpr hbig))
  have hl := j.monotone hcmp
  rw [haD,hD,hb',ht',Cardinal.card_ord,Cardinal.card_ord,hq',ord_le_ord] at hl
  exact hl

lemma exclude_bands (h : H2) :
  ∀ (ν : Cardinal.{u}) (r b : ℕ → Cardinal.{u}),
    ν.ord.cof = ℵ₀ → StrictMono r → StrictMono b →
    ℵ₀ ≤ r 0 → (∀ n, r n < ν) → (∀ n, ν < b n) →
    ¬∀ n, ∃ d < ν, succ (r (n+1)) < d ∧ ∀ δ, d ≤ δ → δ < ν →
        ∃ χ, δ < χ ∧ χ < ν ∧ r n < χ.ord.cof ∧ χ.ord.cof ≤ r (n+1) ∧
          cov χ χ (succ χ.ord.cof) 2 = b n ∧
          ∀ ξ, δ < ξ → ξ < χ → ξ.ord.cof ≤ r (n+1) →
            cov ξ ξ (succ ξ.ord.cof) 2 ≤ χ := by
  intro ν r b hν hr hb hω hrv hvb hbad
  choose d hd hrd existY using hbad
  choose! y hy hyv hcf hcf' heq hlo using existY
  let s := insert ν.ord (range (fun n => (r n).ord) ∪ range (fun n => (b n).ord) ∪
    range (fun n => (d n).ord))
  let Y := fun (n : ℕ) (z : Ordinal.{u}) => (y n z.card).ord
  let E := fun g : ℕ → Cardinal.{u} => Function.extend (Nat.cast : ℕ → Ordinal.{u})
    (fun n => (g n).ord) (fun _ => 0)
  let T := insert (E r) (insert (E b) (range Y))
  apply reflect_system s T (by simp [s,Set.countable_range]) (by simp [T,Set.countable_range])
  intro X _ _ _ _ M p e c f D o u₁ w hbot hnext hw hid he hconst hpair hcomp hmin
    hbd hcode hcard hcof hcov j hj hjT hjN ho hu hw' hc hf hD
  have H := h X M p e c f D o u₁ w hbot hnext hw hid he hconst hpair hcomp hmin
    hbd hcode hcard hcof hcov
  have ca (x : X) {γ : Cardinal.{u}} (hx : j x = γ.ord) : c x = x := by
    apply j.injective
    rw [hc,hx,Cardinal.card_ord]
  have init (x : X) (hx : c x = x) : (j x).card.ord = j x :=
    (hc x).symm.trans (congrArg j hx)
  simp only [s,insert_subset_iff,union_subset_iff] at hj
  obtain ⟨⟨v,hv⟩,⟨hrr,hbb⟩,hdd⟩ := hj
  choose R hR using fun n => hrr (mem_range_self n)
  choose B hB using fun n => hbb (mem_range_self n)
  choose Δ hΔ using fun n => hdd (mem_range_self n)
  apply H v R B (ca v hv) (j.injective (by rw [hf,hv,hν,ord_aleph0,hw']))
    (fun m n hmn => j.lt_iff_lt.mp (by rw [hR,hR]; exact ord_lt_ord.mpr (hr hmn)))
    (fun m n hmn => j.lt_iff_lt.mp (by rw [hB,hB]; exact ord_lt_ord.mpr (hb hmn)))
    (j.le_iff_le.mp (by rw [hw',hR,← ord_aleph0]; exact ord_le_ord.mpr hω))
    (fun n => ⟨ca _ (hR n),j.lt_iff_lt.mp (by rw [hR,hv]; exact ord_lt_ord.mpr (hrv n)),
      j.lt_iff_lt.mp (by rw [hv,hB]; exact ord_lt_ord.mpr (hvb n))⟩)
  · choose i hi using hjN
    obtain ⟨g,hg,hg'⟩ := hjT (E r) (by simp [T])
    obtain ⟨l,hl,hl'⟩ := hjT (E b) (by simp [T])
    refine ⟨g,hg,l,hl,i,?_,fun n => ⟨?_,j.injective ?_,j.injective ?_⟩⟩
    · intro m n hmn
      exact j.lt_iff_lt.mp (by rw [hi,hi]; exact Nat.cast_lt.mpr hmn)
    · exact j.lt_iff_lt.mp (by rw [hi,hw']; exact natCast_lt_omega0 _)
    · rw [hg',hi,hR]
      exact Nat.cast_injective.extend_apply _ _ _
    · rw [hl',hi,hB]
      exact Nat.cast_injective.extend_apply _ _ _
  intro n
  refine ⟨Δ n,j.lt_iff_lt.mp (by rw [hΔ,hv]; exact ord_lt_ord.mpr (hd n)),
    j.lt_iff_lt.mp (by rw [hR,hΔ]; exact ord_lt_ord.mpr ((lt_succ _).trans (hrd n))),?_⟩
  intro z hz hzv hcz
  have hl := ord_le_ord.mp ((hΔ n).symm.le.trans ((j.monotone hz).trans_eq (init z hcz).symm))
  have hu' := ord_lt_ord.mp ((init z hcz).trans_lt ((j.strictMono hzv).trans_eq hv))
  obtain ⟨g,_,hg⟩ := hjT (Y n) (by exact .inr (.inr (mem_range_self n)))
  have hgy : j (g z) = (y n (j z).card).ord := hg z
  refine ⟨g z,j.lt_iff_lt.mp ?_,j.lt_iff_lt.mp ?_,ca _ hgy,j.lt_iff_lt.mp ?_,
    j.le_iff_le.mp ?_,j.injective ?_,?_⟩
  · exact (init z hcz).symm.trans_lt ((ord_lt_ord.mpr (hy n _ hl hu')).trans_eq hgy.symm)
  · rw [hgy,hv]
    exact ord_lt_ord.mpr (hyv n _ hl hu')
  · rw [hR,hf,hgy]
    exact ord_lt_ord.mpr (hcf n _ hl hu')
  · rw [hf,hgy,hR]
    exact ord_le_ord.mpr (hcf' n _ hl hu')
  · rw [hD,hf,hgy,Cardinal.card_ord,Cardinal.card_ord,hu,Ordinal.card_one,two_succ,
      heq n _ hl hu',hB]
  intro x hx hxg hcx hcfₓ
  have hx₁ := ord_lt_ord.mp ((init z hcz).trans_lt ((j.strictMono hx).trans_eq (init x hcx).symm))
  have hx₂ := ord_lt_ord.mp ((init x hcx).trans_lt ((j.strictMono hxg).trans_eq hgy))
  have hx₃ := j.monotone hcfₓ
  rw [hf,hR,ord_le_ord] at hx₃
  apply j.le_iff_le.mp
  rw [hD,hf,Cardinal.card_ord,hu,Ordinal.card_one,two_succ,hgy,ord_le_ord]
  simpa only [init x hcx] using hlo n _ hl hu' _ hx₁ hx₂ (by rwa [init x hcx])

lemma sigma_le (hs : σ = 2 ∨ σ = ℵ₁) : σ ≤ ℵ₁ := by
  rcases hs with rfl|rfl
  · exact lt_aleph_one_iff.mpr (by exact_mod_cast
      (natCast_lt_aleph0 (n := 2) : ((2 : ℕ) : Cardinal.{u}) < ℵ₀).le) |>.le
  · exact le_rfl

lemma near_bound (hν : ℵ₀ ≤ ν) (ht : succ ρ < ν)
    (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ)
    (hg : ν < cov ν ν (succ ρ) σ) :
    ∃ δ < ν, succ ρ < δ ∧
      ∀ χ, δ ≤ χ → χ < ν → cov χ χ (succ ρ) σ ≤ cov ν ν (succ ρ) σ := by
  obtain ⟨h1,h2⟩ := diag_cof hν ht.le hs hs' hg
  obtain ⟨κ,hk,hk',hb⟩ := shrink_width hν h2 ht h1 hs' (lt_succ ρ)
  have hv : ν.IsSingular := (isSingular_iff _).mpr ⟨hν,(h2.trans ht).ne⟩
  refine ⟨succ κ,hv.isSuccLimit.succ_lt hk,hk'.trans_lt (lt_succ _), ?_⟩
  intro χ hχ hχν
  exact (width_mono hk' ((show 1 < σ from hs')) ((le_succ _).trans hχ)).trans
    ((cover_mono hk' hs' hχν.le le_rfl).trans hb)

lemma local_bound (hinv : H1) (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ)
    (hν : ℵ₀ ≤ ν) (ht : succ ρ < ν) (hlt : ν < μ)
    (hbig : μ < cov ν ν (succ ρ) σ) : cov μ μ (succ ρ) σ ≤ cov ν ν (succ ρ) σ := by
  induction ν using Cardinal.lt_wf.induction generalizing μ with
  | h ν ih =>
    by_contra! hf
    obtain ⟨hc,hc'⟩ := diag_cof hν ht.le hs hs' (hlt.trans hbig)
    obtain ⟨hd,hd'⟩ := diag_cof (hν.trans hlt.le) (ht.trans hlt).le hs hs' (hbig.trans hf)
    obtain ⟨δ,hδ,hδ',hupper⟩ := near_bound hν ht hs hs' (hlt.trans hbig)
    have hinf := (cof_inf hν).trans (hc'.le.trans hδ'.le)
    by_cases h : ∀ ξ < ν, cov ξ δ (succ ρ) σ ≤ ν
    · have he : cov ν ν (succ ρ) σ ≤ cov ν ν (succ ν.ord.cof) σ :=
        diag_compress hinf hδ hδ'.le (succ_le_iff.mpr (hc'.trans ht))
          hs' (sigma_le hs) (lt_succ _) h
      have hc₀ := lt_succ_iff.mp hc'
      have low (ξ) (hle : δ ≤ ξ) (hξ : ξ < ν) : cov ξ ξ (succ ρ) σ ≤ ν :=
        (width_mono hδ'.le hs' hle).trans (h ξ hξ)
      have hcomp := compare_fixed hinv μ hs ((cof_inf hν).trans hc₀) ((lt_succ _).trans ht)
        hlt hc hc₀ hd (lt_succ_iff.mp hd') hδ ((lt_succ _).trans hδ') low
        (le_antisymm he (cover_mono ht.le hs' le_rfl (succ_le_iff.mpr hc'))) hbig
      exact hf.not_ge hcomp
    push Not at h
    obtain ⟨ξ,hξ,hv⟩ := h
    have hx : δ ≤ ξ := le_of_not_gt fun h' =>
      hv.not_ge ((small_base h' hs').trans (one_lt_aleph0.le.trans hν))
    obtain ⟨ζ,hζ,hζ',hb⟩ := find_diag hinf hδ'.le hs hs' hx hξ.le hv
    have hz := hζ'.trans_lt hξ
    have hzm := hδ'.trans_le hζ
    have hle := ih ζ hz (hinf.trans hζ) hzm hz hb
    have hl := ih ζ hz (hinf.trans hζ) hzm (hz.trans hlt) (hbig.trans_le hle)
    exact hf.not_ge (hl.trans (hupper _ hζ hz))
lemma diag_sequence (hinv : H1) (hk : ℵ₀ ≤ κ) (hm : κ < μ)
    (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ)
    (h : ((fun θ => cov μ κ θ σ) '' Iic κ).Infinite) :
    ∃ ν : Cardinal.{u}, ℵ₀ ≤ ν ∧ ∃ t : ℕ → Cardinal.{u}, StrictMono t ∧
      (∀ n, succ (t n) < ν) ∧ (∀ n, ν < cov ν ν (succ (t n)) σ) ∧
      StrictMono (fun n => cov ν ν (succ (t n)) σ) := by
  obtain ⟨s,hsm,hsk,hsb,hsc⟩ := raised_sequence hk hm hs' h
  let S := {χ : Cardinal.{u} | κ ≤ χ ∧ χ ≤ μ ∧ ∃ n, μ < cov χ χ (succ (s n)) σ}
  have hne : S.Nonempty := by
    obtain ⟨χ,hkχ,hχμ,hb⟩ := find_diag hk (hsk 0).le hs hs' hm.le le_rfl (hsb 0)
    exact ⟨χ,hkχ,hχμ,0,hb⟩
  let ν := Cardinal.lt_wf.min S hne
  have hν : ν ∈ S := Cardinal.lt_wf.min_mem S hne
  obtain ⟨hkn,hnm,i,hi⟩ := hν
  have hvi : ℵ₀ ≤ ν := hk.trans hkn
  have hb (n : ℕ) : μ < cov ν ν (succ (s (i+n))) σ :=
    hi.trans_le (cover_mono ((hsk _).le.trans hkn) hs' le_rfl
      (succ_le_succ (hsm.monotone (Nat.le_add_right i n))))
  have he (n : ℕ) : cov ν ν (succ (s (i+n))) σ = cov μ κ (succ (s (i+n))) σ := by
    refine le_antisymm ((width_mono (hsk _).le hs' hkn).trans
      (cover_mono (hsk _).le hs' hnm le_rfl)) ?_
    by_contra! hh
    obtain ⟨χ,hkχ,hχμ,hχ⟩ := find_diag hk (hsk (i+n)).le hs hs' hm.le (hb n).le hh
    have hvχ : ν ≤ χ := Cardinal.lt_wf.min_le
      (show χ ∈ S from ⟨hkχ,hχμ,i+n,(hb n).trans hχ⟩)
    rcases hvχ.eq_or_lt with rfl|hl
    · exact lt_irrefl _ hχ
    exact hχ.not_ge (local_bound hinv hs hs' hvi ((hsk _).trans_le hkn) hl
      (hχμ.trans_lt (hb n)))
  refine ⟨ν,hvi, fun n => s (i+n),fun _ _ h' => hsm (Nat.add_lt_add_left h' i),
    fun n => (hsk _).trans_le hkn, fun n => hnm.trans_lt (hb n), ?_⟩
  intro a b hab
  exact (he a).trans_lt ((hsc (Nat.add_lt_add_left hab i)).trans_eq (he b).symm)

lemma locate_jump (hinv : H1) (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ)
    (hν : ℵ₀ ≤ ν) (hr : ρ < θ) (ht : succ θ < ν)
    (hg : ν < cov ν ν (succ ρ) σ)
    (hj : cov ν ν (succ ρ) σ < cov ν ν (succ θ) σ) :
    ∃ d < ν, succ θ < d ∧ ∀ δ, d ≤ δ → δ < ν →
      ∃ χ, δ < χ ∧ χ < ν ∧ ρ < χ.ord.cof ∧ χ.ord.cof ≤ θ ∧
        cov χ χ (succ χ.ord.cof) σ = cov ν ν (succ θ) σ ∧
        ∀ ξ, δ < ξ → ξ < χ → ξ.ord.cof ≤ θ →
          cov ξ ξ (succ ξ.ord.cof) σ ≤ χ := by
  have hrt := (succ_le_iff.mpr hr).trans_lt ((lt_succ _).trans ht)
  obtain ⟨d,h1,h2,ha⟩ := near_bound hν hrt hs hs' hg
  obtain ⟨e,h3,h4,hb⟩ := near_bound hν ht hs hs' (hg.trans hj)
  obtain ⟨_,hc⟩ := diag_cof hν hrt.le hs hs' hg
  refine ⟨max d e,max_lt h1 h3, h4.trans_le (le_max_right _ _), ?_⟩
  intro δ hδ hd
  have hdl := (le_max_left _ _).trans hδ
  have hel := (le_max_right _ _).trans hδ
  have hdt := h4.trans_le hel
  have hi := (cof_inf hν).trans (hc.le.trans (h2.le.trans hdl))
  let S := {χ : Cardinal.{u} | δ < χ ∧ ν < cov χ χ (succ θ) σ}
  have hv := (isSingular_iff ν).mpr ⟨hν,(hc.trans hrt).ne⟩
  obtain ⟨a,had,_,hav,hab⟩ :=
    below_jump hν ht hs hs' (sigma_le hs) hc hrt.le hj (succ δ) (hv.isSuccLimit.succ_lt hd)
  have han : a ∈ S := ⟨succ_le_iff.mp had,hab⟩
  let χ := Cardinal.lt_wf.min S ⟨a,han⟩
  have hm : χ ∈ S := Cardinal.lt_wf.min_mem _ _
  have hχ : χ < ν := (Cardinal.lt_wf.min_le han).trans_lt hav
  have hmin : ∀ ζ, δ < ζ → ν < cov ζ ζ (succ θ) σ → χ ≤ ζ :=
    fun ζ hz h => Cardinal.lt_wf.min_le (show ζ ∈ S from ⟨hz,h⟩)
  have hjχ := hi.trans hm.1.le
  have htχ := hdt.trans hm.1
  have he : cov χ χ (succ θ) σ = cov ν ν (succ θ) σ :=
    le_antisymm (hb _ (hel.trans hm.1.le) hχ)
      (local_bound hinv hs hs' hjχ htχ hχ hm.2)
  have low : ∀ ξ < χ, cov ξ (succ δ) (succ θ) σ ≤ χ := by
    intro ξ hx
    by_contra! hf
    have hx' : succ δ ≤ ξ := le_of_not_gt fun h' =>
      hf.not_ge ((small_base h' hs').trans (one_lt_aleph0.le.trans hjχ))
    obtain ⟨ζ,hζ,hζ',hbig⟩ := find_diag (hi.trans (le_succ _)) (hdt.le.trans (le_succ _)) hs hs' hx' hx.le hf
    have hz := hζ'.trans_lt hx
    have hdζ := succ_le_iff.mp hζ
    have hu := local_bound hinv hs hs' (hi.trans hdζ.le) (hdt.trans hdζ) hz hbig
    exact hz.not_ge (hmin ζ hdζ (hm.2.trans_le hu))
  obtain ⟨_,hcf⟩ := diag_cof hjχ htχ.le hs hs' (hχ.trans hm.2)
  have hδχ := ((isSingular_iff χ).mpr ⟨hjχ,(hcf.trans htχ).ne⟩).isSuccLimit.succ_lt hm.1
  have hce : cov χ χ (succ χ.ord.cof) σ = cov χ χ (succ θ) σ :=
    le_antisymm (cover_mono htχ.le hs' le_rfl (succ_le_iff.mpr hcf))
      (diag_compress (hi.trans (le_succ _)) hδχ (hdt.le.trans (le_succ _)) (succ_le_iff.mpr (hcf.trans htχ))
        hs' (sigma_le hs) (lt_succ _) low)
  refine ⟨χ,hm.1,hχ,?_,lt_succ_iff.mp hcf,hce.trans he,?_⟩
  · by_contra! hlow
    have hab' := (cover_mono (κ := χ) (μ := χ) (ν := χ) (θ := succ ρ)
      (ρ := succ χ.ord.cof) (h2.le.trans (hdl.trans hm.1.le)) hs' le_rfl
      (succ_le_succ hlow)).trans (ha _ (hdl.trans hm.1.le) hχ)
    exact hj.not_ge ((hce.trans he).symm.le.trans hab')
  intro ξ hx hxχ hcx
  have hl : succ θ ≤ succ δ := hdt.le.trans (le_succ δ)
  exact (width_mono ((succ_le_succ hcx).trans hl) hs' (succ_le_iff.mpr hx)).trans
    ((cover_mono hl hs' le_rfl (succ_le_succ hcx)).trans (low ξ hxχ))

lemma no_sequence (hinv : H1) (hbands : H2) (hs : σ = 2 ∨ σ = ℵ₁) (hs' : 1 < σ)
    (hν : ℵ₀ ≤ ν) (r : ℕ → Cardinal.{u}) (hr : StrictMono r) (ht : ∀ n, succ (r n) < ν)
    (hg : ∀ n, ν < cov ν ν (succ (r n)) σ)
    (hj : StrictMono (fun n => cov ν ν (succ (r n)) σ)) : False := by
  have step := fun n => locate_jump hinv hs hs' hν (hr (Nat.lt_succ_self n)) (ht _)
    (hg n) (hj (Nat.lt_succ_self n))
  obtain ⟨hle,hgt⟩ := diag_cof hν (ht 0).le hs hs' (hg 0)
  obtain hcf|hcf := (cof_inf hν).eq_or_lt
  · have hσ : σ = 2 := hs.resolve_right fun he =>
      aleph0_lt_aleph_one.not_ge (he.symm.le.trans (hle.trans hcf.symm.le))
    subst σ
    exact exclude_bands hbands ν r (fun n => cov ν ν (succ (r (n+1))) 2) hcf.symm hr
      (fun i j h => hj (Nat.succ_lt_succ h)) (hcf.le.trans (lt_succ_iff.mp hgt))
      (fun n => (lt_succ _).trans (ht n)) (fun n => hg (n+1)) step
  choose d hd hdt he using step
  let δ := ⨆ n, d n
  have hdν : δ < ν := lift_iSup_lt_of_lt_cof_ord (by simpa using hcf) hd
  have hl (n : ℕ) : d n ≤ δ := le_ciSup Cardinal.bddAbove_of_small n
  choose f hf hfv hfc hc hval hlo using fun n => he n δ (hl n) hdν
  have hne : (range f).Nonempty := ⟨f 0,mem_range_self _⟩
  obtain ⟨n,hn⟩ := Cardinal.lt_wf.min_mem _ hne
  have hle' : f n ≤ f (n+1) := hn.le.trans (Cardinal.lt_wf.min_le (mem_range_self (n+1)))
  rcases hle'.eq_or_lt with heq|hlt
  · have hn' := hc n
    rw [heq] at hn'
    exact (hfc (n+1)).not_ge hn'
  have hp := hlo (n+1) (f n) (hf n) hlt ((hc n).trans (hr (Nat.lt_succ_self _)).le)
  exact (hg (n+1)).not_ge ((hval n).symm.le.trans (hp.trans (hfv _).le))

lemma finite_cov (hinv : H1) (hbands : H2) (hm : κ < μ) (hs : σ = 2 ∨ σ = ℵ₁)
    (hs' : 1 < σ) : ((fun θ => cov μ κ θ σ) '' Iic κ).Finite := by
  rcases lt_or_ge κ ℵ₀ with hk|hk
  · exact (finite_k hk).image _
  by_contra h
  obtain ⟨ν,hν,r,hr,ht,hg,hj⟩ := diag_sequence hinv hk hm hs hs' h
  exact no_sequence hinv hbands hs hs' hν r hr ht hg hj

theorem main : H1 → H2 → type_of% @OMA.S_mo_325184.main := by
  intro h1 h2 μ κ h
  exact ⟨finite_cov h1 h2 h (.inr rfl) (one_lt_aleph0.trans aleph0_lt_aleph_one),
    finite_cov h1 h2 h (.inl rfl) one_lt_two⟩

end OMA.R_mo_325184_R1
