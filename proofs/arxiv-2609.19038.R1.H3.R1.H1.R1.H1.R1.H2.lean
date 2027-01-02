import OMAReductions.R_arxiv_2609_19038_R1_H3_R1_H1_R1_H1_R1

/-!
# A common dense Gδ for observations of a proper coloring

The Baire coloring bound is known by J. de Jesús Pelayo-Gómez,
"The Baire half of the 2n+1 problem", https://arxiv.org/abs/2612.29958,
Theorem 1.2. We reuse the construction from PR 434305 as adapted
in our local proof of the sibling H1 for Borel maps into the graph.

The coloring is proper everywhere. For any specified countable nonempty
family of Borel maps from a second countable Baire space Y to the vertices,
the tuple of observed colors is continuous on one dense Gδ subspace of Y.
The density argument runs on Y, so no map has to preserve category.
Apply this to all finite words in the generators. Reading the empty
word in the resulting continuous orbit map gives H2.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23dda80f0b7e05c02c0322b7126da2edff882716/proofs/arxiv-2609.19038.R2.H4.R1.H2.lean#L25-L3171 (via LTS Wiki)
namespace BaireColor
open Set Filter TopologicalSpace

variable {X W : Type}
  [Countable W] [Nonempty W]

/-- One refinement sequence meets all the density requirements. -/
theorem dense_chain [TopologicalSpace X] [SecondCountableTopology X]
    {H : Type} (start : H) (step : H → ℕ → H) (U : W → H → Set X)
    (hit : ∀ w h, ∀ V : Set X, IsOpen V → V.Nonempty →
      ∃ i, (V ∩ U w (step h i)).Nonempty) :
    ∃ f : ℕ → H, f 0 = start ∧ (∀ m, ∃ i, f (m+1) = step (f m) i) ∧
      ∀ w, Dense (⋃ m, U w (f m)) := by
  classical
  by_cases he : (countableBasis X).Nonempty
  · obtain ⟨B,hB⟩ := (countable_countableBasis X).exists_eq_range he
    have mem (m : ℕ) : B m ∈ countableBasis X := hB.symm ▸ mem_range_self m
    obtain ⟨e,onto⟩ := exists_surjective_nat (W × ℕ)
    choose g hg using fun (m : ℕ) (h : H) =>
      hit (e m).1 h (B (e m).2) (isOpen_of_mem_countableBasis (mem _))
        (nonempty_of_mem_countableBasis (mem _))
    let f : ℕ → H := Nat.rec start (fun m h => step h (g m h))
    refine ⟨f, rfl, fun m => ⟨g m (f m), rfl⟩, fun w => dense_iff_inter_open.mpr ?_⟩
    rintro V ho ⟨x,hx⟩
    obtain ⟨A,ha,_,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx ho
    rw [hB] at ha
    obtain ⟨j,rfl⟩ := ha
    obtain ⟨m,hm⟩ := onto (w,j)
    have meets := hg m (f m)
    rw [hm] at meets
    obtain ⟨y,hy,hu⟩ := meets
    exact ⟨y,sub hy,mem_iUnion.mpr ⟨m+1,hu⟩⟩
  · let f : ℕ → H := Nat.rec start (fun _ h => step h 0)
    refine ⟨f,rfl,fun _ => ⟨0,rfl⟩,fun _ => dense_iff_inter_open.mpr ?_⟩
    rintro V ho ⟨x,hx⟩
    obtain ⟨A,ha,_⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx ho
    exact (he ⟨A,ha⟩).elim

variable {Y : Type} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]

/-- The same Borel domain works for all the specified pullbacks. -/
def BorelCore {q : ℕ} (T : W → Y → X) (c : X → Fin q) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧ (∀ᶠ x in residual Y, ∀ w, T w x ∈ A) ∧
    ∀ a, MeasurableSet {x | x ∈ A ∧ c x = a}

theorem generic_decisions [BaireSpace Y] {H : Type} {q : ℕ}
    (T : W → Y → X) (mt : ∀ w, Measurable (T w))
    (start : H) (step : H → ℕ → H) (S : H → Set (X → Fin q))
    (closed : ∀ h, IsClosed (S h)) (live : ∀ h, (S h).Nonempty)
    (nested : ∀ h i, S (step h i) ⊆ S h)
    (D : H → Fin q → Set X) (meas : ∀ h a, MeasurableSet (D h a))
    (sound : ∀ h a x, x ∈ D h a → ∀ c ∈ S h, c x = a)
    (decide : ∀ h x, ∃ i a, x ∈ D (step h i) a) :
    ∃ c ∈ S start, BorelCore T c := by
  classical
  let E (h : H) := ⋃ a, D h a
  have mE (h : H) : MeasurableSet (E h) := MeasurableSet.iUnion (meas h)
  choose U ho he using fun w h =>
    ((mE h).preimage (mt w)).baireMeasurableSet.residualEq_isOpen
  have agree (w : W) (h : H) : ∀ᶠ x in residual Y, T w x ∈ E h ↔ x ∈ U w h :=
    eventuallyEq_set.mp (he w h)
  have hit (w : W) (h : H) (V : Set Y) (vo : IsOpen V) (vn : V.Nonempty) :
      ∃ i, (V ∩ U w (step h i)).Nonempty := by
    have hall : ∀ᶠ x in residual Y, ∀ i, T w x ∈ E (step h i) ↔ x ∈ U w (step h i) :=
      eventually_countable_forall.mpr fun i => agree w (step h i)
    obtain ⟨x,hx,hgood⟩ := (dense_of_mem_residual hall).inter_open_nonempty V vo vn
    obtain ⟨i,a,ha⟩ := decide h (T w x)
    exact ⟨i,x,hx,(hgood i).mp (mem_iUnion.mpr ⟨a,ha⟩)⟩
  obtain ⟨f,hf,hs,hd⟩ := dense_chain start step U hit
  have down (m : ℕ) : S (f (m+1)) ⊆ S (f m) := by
    obtain ⟨i,hi⟩ := hs m
    rw [hi]
    exact nested _ _
  obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => S (f m)) down (fun m => live _) (closed _).isCompact (fun m => closed _)
  have hc' := mem_iInter.mp hc
  refine ⟨c,hf ▸ hc' 0,⋃ m, E (f m),MeasurableSet.iUnion fun _ => mE _,?_,?_⟩
  · refine eventually_countable_forall.mpr fun w => ?_
    have hU : ∀ᶠ x in residual Y, x ∈ ⋃ m, U w (f m) :=
      residual_of_dense_open (isOpen_iUnion fun m => ho w (f m)) (hd w)
    have hE : ∀ᶠ x in residual Y, ∀ m, T w x ∈ E (f m) ↔ x ∈ U w (f m) :=
      eventually_countable_forall.mpr fun m => agree w (f m)
    filter_upwards [hU,hE] with x hx ex
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨m,(ex m).mpr hm⟩
  · intro a
    convert MeasurableSet.iUnion (fun m => meas (f m) a) using 1
    ext x
    constructor
    · rintro ⟨hx,eq⟩
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hm
      have e : b = a := (sound _ _ _ hb c (hc' m)).symm.trans eq
      exact mem_iUnion.mpr ⟨m,e ▸ hb⟩
    · intro hx
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨a,hm⟩⟩,sound _ _ _ hm c (hc' m)⟩

end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {a : ℝ} {R : X → X → Prop}

/-- An out-degree bound stated without choosing an enumeration of the successors. -/
def OutBound (R : X → X → Prop) (n : ℕ) : Prop :=
  ∀ x (s : Finset X), (∀ y ∈ s, R x y) → s.card ≤ n

lemma generated_bound (F : Fin n → X → X) :
    OutBound (fun x y => x ≠ y ∧ ∃ i, F i x = y) n := by
  classical
  intro x s hs
  have sub : s ⊆ univ.image (fun i => F i x) := by
    intro y hy
    obtain ⟨i,hi⟩ := (hs y hy).2
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

/-- Condition (W) expressed by all finite choices, padding missing slots with ones. -/
def Weight (R : X → X → Prop) (n : ℕ) (a : ℝ) (g : X → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ y (s : Finset X), s.card ≤ n + 1 → (∀ x ∈ s, R x y) →
    g y ≤ a * ((∑ x ∈ s, g x) + ((n+1-s.card : ℕ) : ℝ))

lemma initial_weight (R : X → X → Prop) (ha : 1 ≤ a * (n + 1 : ℝ)) :
    Weight R n a (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun _ s h _ => ?_⟩
  simpa [Nat.cast_sub h] using ha

/-- Pelayo-Gómez, Lemma 2.5. The witnesses may use predecessors outside
the finite set provided they have zero weight. -/
theorem weighted_count (out : OutBound R n) (ha : 0 ≤ a)
    {g : X → ℝ} (wg : Weight R n a g) (T : Finset X) (k : X → ℕ)
    (many : ∀ y ∈ T, ∃ s : Finset X, n+1-k y ≤ s.card ∧
      ∀ x ∈ s, R x y ∧ (x ∈ T ∨ g x = 0)) :
    (1 - n*a) * (∑ y ∈ T, g y) ≤ a * ∑ y ∈ T, (k y : ℝ) := by
  classical
  have localBound (y) (hy : y ∈ T) :
      g y ≤ a * ((∑ x ∈ T, if R x y then g x else 0) + k y) := by
    obtain ⟨s,sz,h⟩ := many y hy
    obtain ⟨p,sub,hp⟩ := exists_subset_card_eq sz
    have eq : ∑ x ∈ p, g x = ∑ x ∈ p ∩ T, g x := by
      symm
      apply sum_subset (inter_subset_left)
      intro x hx hn
      exact (h x (sub hx)).2.resolve_left fun ht => hn (mem_inter.mpr ⟨hx,ht⟩)
    apply (wg.2 y p (by omega) fun x hx => (h x (sub hx)).1).trans
    apply mul_le_mul_of_nonneg_left _ ha
    apply add_le_add
    · rw [eq, ← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨hx,ht⟩ := mem_inter.mp hx
        exact mem_filter.mpr ⟨ht,(h x (sub hx)).1⟩) (fun x _ _ => wg.1 x)
    · exact_mod_cast (show n + 1 - p.card ≤ k y by omega)
  have sumBound : (∑ y ∈ T, ∑ x ∈ T, if R x y then g x else 0) ≤
      (n : ℝ) * ∑ x ∈ T, g x := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro x _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h := out x (T.filter (R x)) (fun y hy => (mem_filter.mp hy).2)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (wg.1 x)
  have b := sum_le_sum localBound
  rw [← mul_sum, sum_add_distrib] at b
  linarith only [b, mul_le_mul_of_nonneg_left sumBound ha]

/-- In particular, any nonempty finite set of fresh points contains one
with at most n predecessors among those points and the installed points. -/
theorem fresh_pivot (out : OutBound R n) (ha : 0 ≤ a) (small : (n : ℝ)*a < 1)
    {g : X → ℝ} (wg : Weight R n a g) {T : Finset X}
    (nt : T.Nonempty) (fresh : ∀ x ∈ T, 0 < g x) :
    ∃ y ∈ T, ∀ s : Finset X, (∀ x ∈ s, R x y ∧ (x ∈ T ∨ g x = 0)) → s.card ≤ n := by
  by_contra! bad
  have h := weighted_count out ha wg T (fun _ => 0) (by
    intro y hy
    obtain ⟨s,hs,hn⟩ := bad y hy
    exact ⟨s, hn, hs⟩)
  simp only [Nat.cast_zero, sum_const_zero, mul_zero] at h
  exact (mul_pos (sub_pos.mpr small) (sum_pos fresh nt)).not_ge h

end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R : X → X → Prop}

/-- The finite restrictions also impose the prescribed values on the exterior. -/
def Legal (R : X → X → Prop) (Y : Set X) (φ : X → Fin (2*n+1))
    (E : X → Finset (Fin (2*n+1))) (T : Finset X) (c : X → Fin (2*n+1)) : Prop :=
  (∀ x, x ∉ Y → c x = φ x) ∧
  (∀ x ∈ T, x ∈ Y → c x ∉ E x) ∧
  ∀ x ∈ T, ∀ y ∈ T, R x y → c x ≠ c y

lemma legal_closed (R : X → X → Prop) (Y : Set X) (φ : X → Fin (2*n+1))
    (E : X → Finset (Fin (2*n+1))) (T : Finset X) :
    IsClosed {c | Legal R Y φ E T c} := by
  have ev (x : X) : Continuous (fun c : X → Fin (2*n+1) => c x) := continuous_apply x
  unfold Legal
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (ev x) continuous_const
  · refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {i | i ∉ E x}).preimage (ev x)
  · refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {p : Fin (2*n+1) × Fin (2*n+1) | p.1 ≠ p.2}).preimage
      ((ev x).prodMk (ev y))

/-- Greedy extension with prescribed outside colors and additional forbidden colors.
Only incoming neighbors count against the pivot budget. -/
theorem finite_extension (out : OutBound R n) (loop : ∀ x, ¬ R x x)
    (Y : Set X) (touch : ∀ x y, R x y → x ∈ Y ∨ y ∈ Y)
    (φ : X → Fin (2*n+1)) (E : X → Finset (Fin (2*n+1)))
    (pivot : ∀ T : Finset X, T.Nonempty → (↑T : Set X) ⊆ Y →
      ∃ y ∈ T, ∀ p : Finset X, (∀ x ∈ p, R x y ∧ (x ∈ T ∨ x ∉ Y)) →
        p.card + (E y).card ≤ n)
    (T : Finset X) : ∃ c, Legal R Y φ E T c := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let U := T.filter fun x => x ∈ Y
    by_cases h : U.Nonempty
    · obtain ⟨y,hy,small⟩ := pivot U h (fun _ hx => (mem_filter.mp hx).2)
      obtain ⟨hyt,hyy⟩ := mem_filter.mp hy
      obtain ⟨c,fixc,avoid,proper⟩ := ih _ (erase_ssubset hyt)
      let I := T.filter fun x => R x y
      let O := T.filter (R y)
      have si : I.card + (E y).card ≤ n := by
        apply small
        intro x hx
        obtain ⟨ht,hr⟩ := mem_filter.mp hx
        exact ⟨hr, or_iff_not_imp_right.mpr fun h => mem_filter.mpr ⟨ht,not_not.mp h⟩⟩
      have so := out y O fun _ hx => (mem_filter.mp hx).2
      have size : ((I.image c ∪ O.image c) ∪ E y).card < (univ : Finset (Fin (2*n+1))).card := by
        rw [card_univ,Fintype.card_fin]
        have hi : (I.image c).card ≤ I.card := card_image_le
        have ho : (O.image c).card ≤ O.card := card_image_le
        have h₁ := card_union_le (I.image c) (O.image c)
        have h₂ := card_union_le (I.image c ∪ O.image c) (E y)
        omega
      obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card size
      simp only [mem_union,not_or] at ha
      refine ⟨Function.update c y a, ?_, ?_, ?_⟩
      · intro x hx
        rw [Function.update_of_ne (show x ≠ y from fun eq => hx (eq.symm ▸ hyy))]
        exact fixc x hx
      · intro x hx hxY
        by_cases e : x = y
        · subst x
          simpa using ha.2
        rw [Function.update_of_ne e]
        exact avoid x (mem_erase.mpr ⟨e,hx⟩) hxY
      · intro x hx z hz r
        by_cases e : x = y
        · subst x
          have ne : z ≠ y := by rintro rfl; exact loop _ r
          rw [Function.update_self, Function.update_of_ne ne]
          exact fun eq => ha.1.2 (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,r⟩,eq.symm⟩)
        rw [Function.update_of_ne e]
        by_cases f : z = y
        · subst z
          rw [Function.update_self]
          exact fun eq => ha.1.1 (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,r⟩,eq⟩)
        rw [Function.update_of_ne f]
        exact proper _ (mem_erase.mpr ⟨e,hx⟩) _ (mem_erase.mpr ⟨f,hz⟩) r
    · have outside (x) (hx : x ∈ T) (inY : x ∈ Y) : False :=
        h ⟨x,mem_filter.mpr ⟨hx,inY⟩⟩
      exact ⟨φ, fun _ _ => rfl, fun x hx hY => (outside x hx hY).elim,
        fun x hx y hy hr => ((touch _ _ hr).elim (outside x hx) (outside y hy)).elim⟩

/-- Contrapositive of the basic count (Lemma 2.4) for ordinary coloring. -/
theorem extension (out : OutBound R n) (loop : ∀ x, ¬ R x x)
    (Y : Set X) (touch : ∀ x y, R x y → x ∈ Y ∨ y ∈ Y)
    (φ : X → Fin (2*n+1)) (E : X → Finset (Fin (2*n+1)))
    (pivot : ∀ T : Finset X, T.Nonempty → (↑T : Set X) ⊆ Y →
      ∃ y ∈ T, ∀ p : Finset X, (∀ x ∈ p, R x y ∧ (x ∈ T ∨ x ∉ Y)) →
        p.card + (E y).card ≤ n) :
    ∃ c : X → Fin (2*n+1), (∀ x, x ∉ Y → c x = φ x) ∧
      (∀ x ∈ Y, c x ∉ E x) ∧ ∀ x y, R x y → c x ≠ c y := by
  classical
  let S (T : Finset X) := {c | Legal R Y φ E T c}
  have mono (A B : Finset X) (s : A ⊆ B) : S B ⊆ S A :=
    fun _ h => ⟨h.1, fun x hx => h.2.1 x (s hx), fun x hx y hy => h.2.2 x (s hx) y (s hy)⟩
  have cl : ∀ T, IsClosed (S T) := legal_closed R Y φ E
  obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun A B => ⟨A ∪ B, mono _ _ subset_union_left, mono _ _ subset_union_right⟩)
    (finite_extension out loop Y touch φ E pivot) (fun T => (cl T).isCompact) cl
  have ok (T : Finset X) : Legal R Y φ E T c := Set.mem_iInter.mp hc T
  exact ⟨c, (ok ∅).1, fun x hx => (ok {x}).2.1 x (by simp) hx,
    fun x y => (ok {x,y}).2.2 x (by simp) y (by simp)⟩

end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R : X → X → Prop}

/-- A component is a fiber of the forward reachability map L.
The lower sets are ordered by inclusion. -/
def Internal (R : X → X → Prop) (L : X → Set X) (x y : X) : Prop :=
  R x y ∧ L x = L y

/-- Component step in Lemma 4.4. The exterior and installed values are fixed.
The caller has already checked arrows whose two endpoints are fixed. -/
theorem component_extension (out : OutBound R n) (loop : ∀ x, ¬ R x x)
    {L : X → Set X} {a : ℝ} (ha : 0 ≤ a) (small : (n : ℝ)*a < 1)
    {g : X → ℝ} (wg : Weight (Internal R L) n a g)
    (u : X) (φ : X → Fin (2*n+1))
    (safe : ∀ x y, L x = L u → R x y → g x = 0 → (L y ≠ L u ∨ g y = 0) → φ x ≠ φ y) :
    ∃ c : X → Fin (2*n+1), (∀ x, L x ≠ L u ∨ g x = 0 → c x = φ x) ∧
      ∀ x y, L x = L u → R x y → c x ≠ c y := by
  let Y := {x | L x = L u ∧ 0 < g x}
  let A := fun x y => R x y ∧ L x = L u ∧ (x ∈ Y ∨ y ∈ Y)
  have oa : OutBound A n := fun x s hs => out x s fun y hy => (hs y hy).1
  have oi : OutBound (Internal R L) n := fun x s hs => out x s fun y hy => (hs y hy).1
  have ext (x) : x ∉ Y ↔ L x ≠ L u ∨ g x = 0 := by
    change ¬ (L x = L u ∧ 0 < g x) ↔ _
    rw [not_and_or, not_lt, show g x ≤ 0 ↔ g x = 0 from ⟨fun h => le_antisymm h (wg.1 x), fun h => h.le⟩]
  obtain ⟨c,hc,_,hp⟩ := extension oa (fun x h => loop x h.1) Y
    (fun _ _ h => h.2.2) φ (fun _ => ∅) (by
      intro T nt sub
      obtain ⟨y,hy,b⟩ := fresh_pivot oi ha small wg nt (fun x hx => (sub hx).2)
      refine ⟨y,hy,fun p h => ?_⟩
      rw [card_empty,add_zero]
      apply b
      intro x hx
      obtain ⟨⟨hr,he,_⟩,alt⟩ := h x hx
      exact ⟨⟨hr,he.trans (sub hy).1.symm⟩,
        alt.imp_right fun hn => ((ext x).mp hn).resolve_left (not_not.mpr he)⟩)
  refine ⟨c,fun x h => hc x ((ext x).mpr h),fun x y hx hr => ?_⟩
  by_cases h : x ∈ Y ∨ y ∈ Y
  · exact hp x y ⟨hr,hx,h⟩
  obtain ⟨nx,ny⟩ := not_or.mp h
  rw [hc _ nx,hc _ ny]
  exact safe x y hx hr (((ext x).mp nx).resolve_left (not_not.mpr hx)) ((ext y).mp ny)

/-- Satisfy finitely many closed constraints by treating a maximal component
last. The update leaves the lower sets of all previously treated points intact. -/
theorem component_compactness {q : ℕ} [NeZero q] (L : X → Set X)
    (C : X → Set (X → Fin q)) (closed : ∀ x, IsClosed (C x))
    (depends : ∀ x c d, c ∈ C x → (∀ y, L y ⊆ L x → d y = c y) → d ∈ C x)
    (solve : ∀ u (c : X → Fin q), ∃ d : X → Fin q,
      (∀ x, L x ≠ L u → d x = c x) ∧ ∀ x, L x = L u → d ∈ C x) :
    IsClosed (⋂ x, C x) ∧ (⋂ x, C x).Nonempty := by
  classical
  refine ⟨isClosed_iInter closed, ?_⟩
  have finite (T : Finset X) : ∃ c, ∀ x ∈ T, c ∈ C x := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases ht : T.Nonempty
      · obtain ⟨u,hu,hm⟩ := T.exists_maximalFor L ht
        obtain ⟨c,hc⟩ := ih _ (erase_ssubset hu)
        obtain ⟨d,fixed,ok⟩ := solve u c
        refine ⟨d,fun x hx => ?_⟩
        by_cases h : L x = L u
        · exact ok x h
        apply depends x c d (hc _ (mem_erase.mpr ⟨fun e => h (congrArg L e),hx⟩))
        intro y hy
        apply fixed
        intro e
        rw [e] at hy
        exact h (Set.Subset.antisymm (hm hx hy) hy)
      · exact ⟨fun _ => 0, fun x hx => (ht ⟨x,hx⟩).elim⟩
  have h := isCompact_univ.inter_iInter_nonempty C closed (by
    intro T
    obtain ⟨c,hc⟩ := finite T
    exact ⟨c,Set.mem_univ _,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr (hc x)⟩)
  exact h.mono Set.inter_subset_right

/-- Installed tables are continuous in a coloring and only consult lower
components. Legality is required for every choice of their external inputs. -/
structure Tables (R : X → X → Prop) (L : X → Set X) (g : X → ℝ) (q : ℕ) where
  rule : X → (X → Fin q) → Fin q
  cont : ∀ x, Continuous (rule x)
  lower : ∀ x c d, (∀ y, L y ⊂ L x → c y = d y) → rule x c = rule x d
  internal : ∀ x y, R x y → L x = L y → g x = 0 → g y = 0 →
    ∀ c, rule x c ≠ rule y c
  external : ∀ x y, R x y → L x ≠ L y → g x = 0 → ∀ c, rule x c ≠ c y

def Constraints {L : X → Set X} {g : X → ℝ} {q : ℕ}
    (t : Tables R L g q) (x : X) : Set (X → Fin q) :=
  {c | (g x = 0 → c x = t.rule x c) ∧ ∀ y, R x y → c x ≠ c y}

/-- Solvability of the full system of table and edge constraints (Lemma 4.4). -/
theorem solvable (out : OutBound R n) (loop : ∀ x, ¬ R x x)
    {L : X → Set X} (down : ∀ x y, R x y → L y ⊆ L x)
    {a : ℝ} (ha : 0 ≤ a) (small : (n : ℝ)*a < 1)
    {g : X → ℝ} (wg : Weight (Internal R L) n a g)
    (t : Tables R L g (2*n+1)) :
    IsClosed (⋂ x, Constraints t x) ∧ (⋂ x, Constraints t x).Nonempty := by
  classical
  apply component_compactness L
  · intro x
    have ev (y : X) : Continuous (fun c : X → Fin (2*n+1) => c y) := continuous_apply y
    unfold Constraints
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (ev x) (t.cont x)) ?_
    refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {p : Fin (2*n+1) × Fin (2*n+1) | p.1 ≠ p.2}).preimage
      ((ev x).prodMk (ev y))
  · intro x c d hc agree
    constructor
    · intro hg
      rw [agree x (Set.Subset.refl _), hc.1 hg]
      exact t.lower x c d fun y hy => (agree y hy.1).symm
    · intro y hr
      rw [agree x (Set.Subset.refl _), agree y (down x y hr)]
      exact hc.2 y hr
  · intro u η
    let φ := fun x => if L x = L u then t.rule x η else η x
    obtain ⟨c,fixed,proper⟩ := component_extension out loop ha small wg u φ (by
      intro x y hx hr gx hy
      dsimp only [φ]
      rw [if_pos hx]
      by_cases h : L y = L u
      · rw [if_pos h]
        exact t.internal x y hr (hx.trans h.symm) gx (hy.resolve_left (not_not.mpr h)) η
      · rw [if_neg h]
        exact t.external x y hr (fun e => h (e.symm.trans hx)) gx η)
    have outside (x) (h : L x ≠ L u) : c x = η x :=
      (fixed x (.inl h)).trans (if_neg h)
    refine ⟨c,outside,fun x hx => ⟨?_,fun y => proper x y hx⟩⟩
    intro gx
    rw [fixed x (.inr gx),show φ x = t.rule x η from if_pos hx]
    apply t.lower
    intro y hy
    exact (outside y (fun eq => hy.ne (eq.trans hx.symm))).symm

end BaireColor

namespace BaireColor
open Filter
variable {X : Type} {n : ℕ} {R : X → X → Prop} {L : X → Set X}

/-- The part of a history needed for solvability. -/
structure Stage (R : X → X → Prop) (L : X → Set X) (n : ℕ) where
  a : ℝ
  nonneg : 0 ≤ a
  small : (n : ℝ)*a < 1
  g : X → ℝ
  weight : Weight (Internal R L) n a g
  tables : Tables R L g (2*n+1)

def Stage.solutions (s : Stage R L n) := ⋂ x, Constraints s.tables x

noncomputable def Stage.initial (R : X → X → Prop) (L : X → Set X) (n : ℕ) : Stage R L n where
  a := 1 / ((n : ℝ) + 1)
  nonneg := by positivity
  small := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith
  g := fun _ => 1
  weight := initial_weight _ (by rw [div_mul_cancel₀ _ (by positivity)])
  tables := {
    rule := fun _ _ => 0
    cont := fun _ => continuous_const
    lower := fun _ _ _ _ => rfl
    internal := fun _ _ _ _ h => (one_ne_zero h).elim
    external := fun _ _ _ _ h => (one_ne_zero h).elim }

theorem Stage.refines (s t : Stage R L n)
    (keep : ∀ x, s.g x = 0 → t.g x = 0 ∧ t.tables.rule x = s.tables.rule x) :
    t.solutions ⊆ s.solutions := by
  intro c hc
  apply Set.mem_iInter.mpr
  intro x
  have h : c ∈ Constraints t.tables x := Set.mem_iInter.mp hc x
  exact ⟨fun hx => (h.1 (keep x hx).1).trans (congrFun (keep x hx).2 c), h.2⟩

/-- A menu can consist of finite sequences of moves. Only the preservation
of old rules and the measurable certificates of decisions enter here. -/
theorem color_of_menu [MeasurableSpace X]
    {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {W : Type} [Countable W] [Nonempty W]
    (T : W → Y → X) (mt : ∀ w, Measurable (T w))
    (F : Fin n → X → X) (L : X → Set X)
    (down : ∀ x i, L (F i x) ⊆ L x)
    {H : Type} (start : H) (step : H → ℕ → H)
    (s : H → Stage (fun x y => x ≠ y ∧ ∃ i, F i x = y) L n)
    (keep : ∀ h i x, (s h).g x = 0 → (s (step h i)).g x = 0 ∧
      (s (step h i)).tables.rule x = (s h).tables.rule x)
    (D : H → Fin (2*n+1) → Set X) (meas : ∀ h a, MeasurableSet (D h a))
    (sound : ∀ h a x, x ∈ D h a → ∀ c ∈ (s h).solutions, c x = a)
    (decide : ∀ h x, ∃ i a, x ∈ D (step h i) a) :
    ∃ d : X → Fin (2*n+1), (∀ x i, x ≠ F i x → d x ≠ d (F i x)) ∧
      BorelCore T d := by
  have ok (h : H) : IsClosed (s h).solutions ∧ (s h).solutions.Nonempty := by
    apply solvable (generated_bound F) (fun _ e => e.1 rfl) _
      (s h).nonneg (s h).small (s h).weight
    rintro x _ ⟨_,i,rfl⟩
    exact down x i
  obtain ⟨c,hc,b⟩ := generic_decisions T mt start step (fun h => (s h).solutions)
    (fun h => (ok h).1) (fun h => (ok h).2)
    (fun h i => Stage.refines _ _ (keep h i)) D meas sound decide
  refine ⟨c,?_,b⟩
  intro x i ne
  have h : c ∈ Constraints (s start).tables x := Set.mem_iInter.mp hc x
  exact h.2 _ ⟨ne,i,rfl⟩

end BaireColor

namespace BaireColor
variable {X : Type} {n : ℕ}

/-- Iterating the given functions directly also enumerates the forward cone
when some indices are loops or several indices have the same image. -/
def follow {J : Type} (F : J → X → X) (w : List J) (x : X) : X :=
  w.foldl (fun y i => F i y) x

def cone (F : Fin n → X → X) (x : X) : Set X := Set.range fun w => follow F w x

theorem cone_self (F : Fin n → X → X) (x : X) : x ∈ cone F x := ⟨[],rfl⟩

theorem cone_down (F : Fin n → X → X) (x : X) (i : Fin n) :
    cone F (F i x) ⊆ cone F x := by
  rintro _ ⟨w,rfl⟩
  exact ⟨i :: w, rfl⟩

theorem cone_subset (F : Fin n → X → X) {x y : X} (h : y ∈ cone F x) :
    cone F y ⊆ cone F x := by
  obtain ⟨v,rfl⟩ := h
  rintro _ ⟨w,rfl⟩
  exact ⟨v ++ w, List.foldl_append⟩

theorem same_cone (F : Fin n → X → X) (x y : X) :
    cone F x = cone F y ↔ x ∈ cone F y ∧ y ∈ cone F x := by
  constructor
  · intro e
    exact ⟨e ▸ cone_self F x,e.symm ▸ cone_self F y⟩
  · rintro ⟨h,k⟩
    exact Set.Subset.antisymm (cone_subset F h) (cone_subset F k)

theorem component_countable (F : Fin n → X → X) (x : X) :
    {y | cone F x = cone F y}.Countable :=
  (Set.countable_range (fun w => follow F w x)).mono fun y h => ((same_cone F x y).mp h).2

variable [MeasurableSpace X] {F : Fin n → X → X}

theorem follow_measurable {J : Type} {G : J → X → X} (hf : ∀ i, Measurable (G i))
    (w : List J) : Measurable (follow G w) := by
  induction w with
  | nil => exact measurable_id
  | cons i _ ih => exact ih.comp (hf i)

theorem cone_measurable [MeasurableEq X] (hf : ∀ i, Measurable (F i))
    {Y : Type} [MeasurableSpace Y] {u v : Y → X} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {z | v z ∈ cone F (u z)} := by
  change MeasurableSet {z | ∃ w, follow F w (u z) = v z}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun w => measurableSet_eq_fun ((follow_measurable hf w).comp hu) hv

theorem component_measurable [MeasurableEq X] (hf : ∀ i, Measurable (F i))
    {Y : Type} [MeasurableSpace Y] {u v : Y → X} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {z | cone F (u z) = cone F (v z)} := by
  simp only [same_cone, Set.ofPred_and]
  exact (cone_measurable hf hv hu).inter (cone_measurable hf hu hv)

end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R H : X → X → Prop} {L : X → Set X} {g : X → ℝ}

/- We combine the rounds of Section 5 into one maximality argument. H u y
means that activating u creates a hard request at y. Only fresh vertices
create soft requests. A finite set can justify all its own activations,
except for a seed. This includes circular justifications. -/
def Soft (R : X → X → Prop) (L : X → Set X) (g : X → ℝ) (u y : X) :=
  0 < g u ∧ R u y ∧ L u ≠ L y

def Supported (R : X → X → Prop) (L : X → Set X) (g : X → ℝ)
    (H : X → X → Prop) (n : ℕ) (T : Finset X) (y : X) : Prop :=
  (∃ u ∈ T, H u y) ∨
  (g y = 0 ∧ ∃ u ∈ T, Soft R L g u y) ∨
  (0 < g y ∧ ∃ i e : Finset X, i.card ≤ n+1 ∧ n+1 ≤ i.card + e.card ∧
    (∀ u ∈ i, Internal R L u y ∧ (u ∈ T ∨ g u = 0)) ∧
    (∀ u ∈ e, u ∈ T ∧ Soft R L g u y))

lemma Supported.mono {T U : Finset X} {y : X} (h : Supported R L g H n T y)
    (sub : T ⊆ U) : Supported R L g H n U y := by
  rcases h with ⟨u,hu,h⟩ | ⟨hy,u,hu,h⟩ | ⟨hy,i,e,hi,he,pi,pe⟩
  · exact .inl ⟨u,sub hu,h⟩
  · exact .inr (.inl ⟨hy,u,sub hu,h⟩)
  · exact .inr (.inr ⟨hy,i,e,hi,he,fun u h =>
      ⟨(pi u h).1,(pi u h).2.imp_left (@sub u)⟩,fun u h =>
      ⟨sub (pe u h).1,(pe u h).2⟩⟩)

/-- A positive potential with a strict row budget takes the place of
geometric decay (K5). Only finite sums are needed. -/
structure Budget (m : X → ℝ) (pay : X → X → ℝ) where
  P : X → ℝ
  nonneg : ∀ x, 0 ≤ P x
  δ : ℝ
  pos : 0 < δ
  row : ∀ u (T : Finset X), (∑ y ∈ T, pay u y * P y) + δ ≤ m u * P u

/-- Double count total potential in a finite set. -/
theorem Budget.bound {m : X → ℝ} {pay : X → X → ℝ} (b : Budget m pay)
    (T : Finset X) (extra : X → ℝ)
    (col : ∀ y ∈ T, m y ≤ extra y + ∑ u ∈ T, pay u y) :
    T.card * b.δ ≤ ∑ y ∈ T, extra y * b.P y := by
  have h := sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (col y hy) (b.nonneg y)
  simp only [add_mul, sum_mul, sum_add_distrib] at h
  have k := sum_le_sum (fun u (_ : u ∈ T) => b.row u T)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at k
  linarith only [h,k]

/-- Costs in the units of Remark 5.5, with the mass already multiplied
into each row. A hard request and a soft request can share a payment. -/
structure Funding (R : X → X → Prop) (L : X → Set X) (g : X → ℝ)
    (H : X → X → Prop) (n : ℕ) where
  a : ℝ
  ha : 0 ≤ a
  weight : Weight (Internal R L) n a g
  m : X → ℝ
  fresh : ∀ y, 0 < g y → m y = g y
  pay : X → X → ℝ
  nonneg : ∀ u y, 0 ≤ pay u y
  down : ∀ u y, 0 < pay u y → L y ⊆ L u
  hard : ∀ u y, H u y → m y ≤ pay u y
  soft : ∀ u y, Soft R L g u y → a ≤ pay u y
  installed : ∀ u y, Soft R L g u y → g y = 0 → m y ≤ pay u y
  internal : ∀ u y, Internal R L u y → a * g u ≤ pay u y
  budget : Budget m pay

namespace Funding
variable (f : Funding R L g H n)
include f

lemma column (T : Finset X) (y : X) (hs : Supported R L g H n T y) :
    f.m y ≤ ∑ u ∈ T, f.pay u y := by
  classical
  have one (u : X) (hu : u ∈ T) : f.pay u y ≤ ∑ v ∈ T, f.pay v y :=
    single_le_sum (fun v _ => f.nonneg v y) hu
  rcases hs with ⟨u,hu,h⟩ | ⟨hy,u,hu,h⟩ | ⟨hy,i,e,hi,he,pi,pe⟩
  · exact (f.hard _ _ h).trans (one u hu)
  · exact (f.installed _ _ h hy).trans (one u hu)
  have ei : Disjoint (i ∩ T) e := by
    apply disjoint_left.mpr
    intro u hu he'
    exact (pe u he').2.2.2 (pi u (mem_inter.mp hu).1).1.2
  have sub : (i ∩ T) ∪ e ⊆ T := union_subset inter_subset_right fun u h => (pe u h).1
  have eq : ∑ u ∈ i ∩ T, g u = ∑ u ∈ i, g u := by
    apply sum_subset inter_subset_left
    intro u hu h
    exact (pi u hu).2.resolve_left fun ht => h (mem_inter.mpr ⟨hu,ht⟩)
  rw [f.fresh y hy]
  refine (f.weight.2 y i hi fun u hu => (pi u hu).1).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => f.nonneg u y))
  rw [sum_union ei, mul_add, ← eq, mul_sum]
  apply add_le_add
  · exact sum_le_sum fun u h => f.internal _ _ (pi u (mem_inter.mp h).1).1
  · have h := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (show n+1-i.card ≤ e.card by omega)) f.ha
    refine h.trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u h => f.soft _ _ (pe u h).2

def Admissible (R : X → X → Prop) (L : X → Set X) (g : X → ℝ)
    (H : X → X → Prop) (n : ℕ) (x : X) (T : Finset X) : Prop :=
  ∀ y ∈ T, y = x ∨ Supported R L g H n T y

theorem size {T : Finset X} {x : X} (h : Admissible R L g H n x T) (hx : x ∈ T) :
    T.card * f.budget.δ ≤ f.m x * f.budget.P x := by
  classical
  have b := f.budget.bound T (fun y => if y = x then f.m y else 0) (by
    intro y hy
    by_cases e : y = x
    · subst y
      rw [if_pos rfl]
      exact le_add_of_nonneg_right (sum_nonneg fun u _ => f.nonneg u x)
    rw [if_neg e, zero_add]
    exact f.column T y ((h y hy).resolve_left e))
  simpa [ite_mul, hx] using b

/-- No subset outside the forward cone of the seed can fund itself.
For generated graphs this allows countable search. -/
theorem below {T : Finset X} {x : X} (h : Admissible R L g H n x T) :
    ∀ y ∈ T, L y ⊆ L x := by
  classical
  let U := T.filter fun y => ¬ L y ⊆ L x
  have b := f.budget.bound U (fun _ => 0) (by
    intro y hy
    obtain ⟨yt,yn⟩ := mem_filter.mp hy
    have ne : y ≠ x := by rintro rfl; exact yn (Set.Subset.refl _)
    rw [zero_add]
    have eq : (∑ u ∈ U, f.pay u y) = ∑ u ∈ T, f.pay u y := by
      apply sum_subset (filter_subset _ _)
      intro u hu hn
      by_contra hnz
      have sub := f.down u y (lt_of_le_of_ne (f.nonneg u y) (Ne.symm hnz))
      exact hn (mem_filter.mpr ⟨hu,fun hu' => yn (sub.trans hu')⟩)
    rw [eq]
    exact f.column T y ((h y yt).resolve_left ne))
  simp only [zero_mul, sum_const_zero] at b
  intro y hy
  by_contra hn
  have pos : 0 < (U.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hn⟩⟩)
  exact (mul_pos pos f.budget.pos).not_ge b

/-- Largest simultaneous set of activations, bypassing the iteration in
Definitions 5.2–5.4 and the termination argument of Lemma 5.6. -/
theorem largest (x : X) :
    ∃ T, x ∈ T ∧ Admissible R L g H n x T ∧
      ∀ U, Admissible R L g H n x U → U ⊆ T := by
  classical
  let K := ⌈f.m x * f.budget.P x / f.budget.δ⌉₊
  let Q := fun k => ∃ T, x ∈ T ∧ Admissible R L g H n x T ∧ T.card = k
  have bd (k) (h : Q k) : k ≤ K := by
    obtain ⟨T,hx,ht,rfl⟩ := h
    have h' := (le_div_iff₀ f.budget.pos).mpr (f.size ht hx)
    exact Nat.cast_le (α := ℝ) |>.mp (h'.trans (Nat.le_ceil _))
  have init : Q 1 := ⟨{x}, mem_singleton_self _,
    fun _ hy => .inl (mem_singleton.mp hy),card_singleton _⟩
  obtain ⟨T,hx,ht,sz⟩ := Nat.findGreatest_spec (bd 1 init) init
  refine ⟨T,hx,ht,fun U hu => ?_⟩
  have q : Q (T ∪ U).card := by
    refine ⟨T ∪ U, mem_union_left _ hx, ?_, rfl⟩
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact (ht y h).imp_right fun p => p.mono subset_union_left
    · exact (hu y h).imp_right fun p => p.mono subset_union_right
  have le : (T ∪ U).card ≤ T.card := sz.symm ▸ Nat.le_findGreatest (bd _ q) q
  exact (eq_of_subset_of_card_le subset_union_left le).symm ▸ subset_union_right

end Funding
end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R H : X → X → Prop} {L : X → Set X} {g : X → ℝ}
  {x : X} {T : Finset X}

structure Requests (R : X → X → Prop) (L : X → Set X) (g : X → ℝ)
    (H : X → X → Prop) (n : ℕ) (x : X) (T : Finset X) : Prop where
  seed : x ∈ T
  good : Funding.Admissible R L g H n x T
  largest : ∀ U, Funding.Admissible R L g H n x U → U ⊆ T

theorem Funding.requests (f : Funding R L g H n) (x : X) :
    ∃ T, Requests R L g H n x T := by
  obtain ⟨T,hx,h,m⟩ := f.largest x
  exact ⟨T,hx,h,m⟩

namespace Requests

variable (r : Requests R L g H n x T)
include r

lemma add {y : X} (h : Supported R L g H n T y) : y ∈ T := by
  classical
  suffices insert y T ⊆ T from this (mem_insert_self _ _)
  apply r.largest
  intro z hz
  rcases mem_insert.mp hz with e|ht
  · subst z
    exact .inr (h.mono (subset_insert _ _))
  exact (r.good z ht).imp_right fun p => p.mono (subset_insert _ _)

lemma hard {u y : X} (hu : u ∈ T) (h : H u y) : y ∈ T :=
  r.add (.inl ⟨u,hu,h⟩)

lemma installed {u y : X} (hu : u ∈ T) (h : Soft R L g u y) (hy : g y = 0) : y ∈ T :=
  r.add (.inr (.inl ⟨hy,u,hu,h⟩))

/-- Any remaining finite fresh set has a pivot, taking into account all
soft requests from activated points. -/
theorem pivot (U : Finset X) (ne : U.Nonempty)
    (fresh : ∀ y ∈ U, 0 < g y ∧ y ∉ T) :
    ∃ y ∈ U, ∀ i e : Finset X,
      (∀ u ∈ i, Internal R L u y ∧ (u ∈ U ∨ u ∈ T ∨ g u = 0)) →
      (∀ u ∈ e, u ∈ T ∧ Soft R L g u y) → i.card + e.card ≤ n := by
  classical
  by_contra! bad
  have sub : T ∪ U ⊆ T := by
    apply r.largest
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact (r.good y h).imp_right fun p => p.mono subset_union_left
    obtain ⟨i,e,hi,he,sz⟩ := bad y h
    obtain ⟨j,sj,hj⟩ := exists_subset_card_eq (show min (n+1) i.card ≤ i.card from min_le_right _ _)
    refine .inr (.inr (.inr ⟨(fresh y h).1,j,e,by omega,by omega,?_,?_⟩))
    · intro u hu
      obtain ⟨hr,h'⟩ := hi u (sj hu)
      refine ⟨hr,?_⟩
      rcases h' with a|a|a
      · exact .inl (mem_union_right _ a)
      · exact .inl (mem_union_left _ a)
      · exact .inr a
    exact fun u hu => ⟨mem_union_left _ (he u hu).1,(he u hu).2⟩
  obtain ⟨y,hy⟩ := ne
  exact (fresh y hy).2 (sub (mem_union_right _ hy))

/-- The prescribed exterior φ includes installed points and activated points.
The coloring c gives the forbidden colors of incoming soft requests. -/
theorem extend (out : OutBound R n) (loop : ∀ u, ¬ R u u) (nn : ∀ u, 0 ≤ g u)
    (v : X) (φ c : X → Fin (2*n+1))
    (safe : ∀ u y, L u = L v → R u y → (g u = 0 ∨ u ∈ T) →
      (L y ≠ L v ∨ g y = 0 ∨ y ∈ T) → φ u ≠ φ y) :
    ∃ d : X → Fin (2*n+1),
      (∀ u, (L u ≠ L v ∨ g u = 0 ∨ u ∈ T) → d u = φ u) ∧
      (∀ u y, L u = L v → R u y → d u ≠ d y) ∧
      ∀ y, L y = L v → 0 < g y → y ∉ T →
        ∀ u ∈ T, Soft R L g u y → c u ≠ d y := by
  classical
  let Y := {u | L u = L v ∧ 0 < g u ∧ u ∉ T}
  let A := fun u y => R u y ∧ L u = L v ∧ (u ∈ Y ∨ y ∈ Y)
  let ext := fun y => T.filter fun u => Soft R L g u y
  have oa : OutBound A n := fun u s hs => out u s fun y hy => (hs y hy).1
  have outside (u) : u ∉ Y ↔ L u ≠ L v ∨ g u = 0 ∨ u ∈ T := by
    change ¬ (L u = L v ∧ 0 < g u ∧ u ∉ T) ↔ _
    rw [not_and_or,not_and_or,not_lt,not_not,
      show g u ≤ 0 ↔ g u = 0 from ⟨fun h => le_antisymm h (nn u), fun h => h.le⟩]
  obtain ⟨d,fix,avoid,proper⟩ := extension oa (fun u h => loop u h.1) Y
    (fun _ _ h => h.2.2) φ (fun y => (ext y).image c) (by
      intro U ne sub
      obtain ⟨y,hy,h⟩ := r.pivot U ne (fun u hu => (sub hu).2)
      refine ⟨y,hy,fun i hi => ?_⟩
      refine le_trans (Nat.add_le_add_left card_image_le i.card) (h i (ext y) ?_
        fun u hu => mem_filter.mp hu)
      intro u hu
      obtain ⟨⟨hr,e,_⟩,alt⟩ := hi u hu
      exact ⟨⟨hr,e.trans (sub hy).1.symm⟩,alt.imp_right fun hn =>
        (((outside u).mp hn).resolve_left (not_not.mpr e)).symm⟩)
  refine ⟨d,fun u h => fix _ ((outside u).mpr h),?_,?_⟩
  · intro u y hu h
    by_cases e : u ∈ Y ∨ y ∈ Y
    · exact proper u y ⟨h,hu,e⟩
    obtain ⟨nu,ny⟩ := not_or.mp e
    rw [fix _ nu,fix _ ny]
    exact safe u y hu h (((outside u).mp nu).resolve_left (not_not.mpr hu)) ((outside y).mp ny)
  · intro y hy gy ny u hu h e
    exact avoid y ⟨hy,gy,ny⟩ (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,e⟩)

end Requests
end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {M N : X → X → ℝ}

def Walk (M : X → X → ℝ) : ℕ → X → X → Prop
  | 0, u, y => u = y
  | j+1, u, y => ∃ z, 0 < M u z ∧ Walk M j z y

/-- No two new jumps are separated by a short old walk. -/
def Spaced (M N : X → X → ℝ) (k : ℕ) : Prop :=
  ∀ u y z v, 0 < N u y → 0 < N z v → ∀ j ≤ k, ¬ Walk M j y z

/-- A bounded potential with uniform slack, sufficient for both counting
and successive perturbations. -/
def Decay (M : X → X → ℝ) : Prop :=
  (∀ u y, 0 ≤ M u y) ∧ ∃ b : Budget (fun _ => 1) M,
    ∃ B : ℝ, 0 < B ∧ ∀ u, b.P u ≤ B

lemma Spaced.rank {k : ℕ} (h : Spaced M N k) :
    ∃ d : X → ℕ, (∀ u, d u ≤ k) ∧
      (∀ u y, 0 < M u y → d y ≤ d u + 1) ∧
      ∀ u y, 0 < N u y → d u = k ∧ d y = 0 := by
  classical
  let Q (u : X) (i : ℕ) := i = 0 ∨ ∃ j z v, j+i ≤ k ∧ Walk M j u z ∧ 0 < N z v
  let d (u) := Nat.findGreatest (Q u) k
  have le (u) : d u ≤ k := Nat.findGreatest_le k
  have spec (u) : Q u (d u) :=
    Nat.findGreatest_spec (Nat.zero_le k) (show Q u 0 from .inl rfl)
  refine ⟨d,le,?_,?_⟩
  · intro u y hy
    rcases spec y with e | ⟨j,z,v,hj,path,hv⟩
    · omega
    by_cases e : d y = 0
    · omega
    have q : Q u (d y - 1) := .inr ⟨j+1,z,v,by omega,⟨y,hy,path⟩,hv⟩
    have : d y - 1 ≤ d u := Nat.le_findGreatest (by omega) q
    omega
  · intro u y hy
    have q : Q u k := .inr ⟨0,u,y,by omega,rfl,hy⟩
    refine ⟨le_antisymm (le u) (Nat.le_findGreatest le_rfl q),?_⟩
    rcases spec y with e | ⟨j,z,v,hj,path,hv⟩
    · exact e
    exact (h u y z v hy hv j (by omega) path).elim

/-- Variant of Lemma 6.12. Multiply the potential by a factor that rises
linearly as the next jump approaches. Old steps can only increase the
factor slightly, and a new jump takes it from its maximum back to one. -/
theorem Decay.perturb (h : Decay M) (θ : ℝ) :
    ∃ k : ℕ, ∀ N : X → X → ℝ, (∀ u y, 0 ≤ N u y) →
      (∀ u (T : Finset X), ∑ y ∈ T, N u y ≤ θ) →
      Spaced M N k → Decay (fun u y => M u y + N u y) := by
  classical
  obtain ⟨nn,b,B,hB,top⟩ := h
  let ε := (b.δ / 2) / B
  have hd := b.pos
  have he : 0 < ε := by unfold ε; positivity
  have eq : B * ε = b.δ / 2 := mul_div_cancel₀ _ hB.ne'
  obtain ⟨k,hk⟩ := exists_nat_gt (θ * B / (ε * b.δ))
  have big := (div_lt_iff₀ (mul_pos he hd)).mp hk
  refine ⟨k,fun N n0 nsum space => ?_⟩
  obtain ⟨d,cap,step,jump⟩ := space.rank
  let w := fun u => 1 + (d u : ℝ) * ε
  have lo (u) : 1 ≤ w u := le_add_of_nonneg_right (by positivity)
  have pos (u) : 0 ≤ w u := zero_le_one.trans (lo u)
  have rise (u y) (hy : 0 < M u y) : w y ≤ w u + ε := by
    have q := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (step u y hy)) he.le
    rw [Nat.cast_add,Nat.cast_one] at q
    unfold w
    linarith only [q]
  have old (u) (T : Finset X) :
      (∑ y ∈ T, M u y * (b.P y * w y)) ≤ (b.P u - b.δ) * w u + b.δ / 2 := by
    calc
      _ ≤ (∑ y ∈ T, M u y * b.P y) * (w u + ε) := by
        rw [sum_mul]
        apply sum_le_sum
        intro y _
        rw [← mul_assoc]
        rcases (nn u y).eq_or_lt with hz|hy
        · simp [← hz]
        exact mul_le_mul_of_nonneg_left (rise u y hy) (mul_nonneg hy.le (b.nonneg y))
      _ ≤ (b.P u - b.δ) * (w u + ε) := by
        have r := b.row u T
        rw [one_mul] at r
        exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr r) (add_nonneg (pos u) he.le)
      _ ≤ _ := by
        rw [mul_add, ← eq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((sub_le_self _ hd.le).trans (top u)) he.le)
  have new (u) (T : Finset X) :
      (∑ y ∈ T, N u y * (b.P y * w y)) ≤ (w u - 1) * b.δ := by
    by_cases h : ∃ y, 0 < N u y
    · obtain ⟨v,hv⟩ := h
      calc
        _ ≤ (∑ y ∈ T, N u y) * B := by
          rw [sum_mul]
          apply sum_le_sum
          intro y _
          rcases (n0 u y).eq_or_lt with hz|hy
          · simp [← hz]
          apply mul_le_mul_of_nonneg_left _ hy.le
          simpa [w,(jump u y hy).2] using top y
        _ ≤ θ * B := mul_le_mul_of_nonneg_right (nsum u T) hB.le
        _ ≤ _ := by
          unfold w
          rw [(jump u v hv).1]
          linarith only [big]
    · have hz (y) : N u y = 0 := le_antisymm (not_lt.mp (fun hy => h ⟨y,hy⟩)) (n0 u y)
      simp only [hz,zero_mul,sum_const_zero]
      exact mul_nonneg (sub_nonneg.mpr (lo u)) hd.le
  have row (u) (T : Finset X) :
      (∑ y ∈ T, (M u y + N u y) * (b.P y * w y)) + b.δ/2 ≤ 1 * (b.P u * w u) := by
    simp only [add_mul,sum_add_distrib]
    linarith only [old u T,new u T]
  refine ⟨fun u y => add_nonneg (nn u y) (n0 u y),
    ⟨fun u => b.P u * w u,fun u => mul_nonneg (b.nonneg u) (pos u),
      b.δ/2,by positivity,row⟩, B * (1 + k*ε), by positivity, ?_⟩
  intro u
  exact mul_le_mul (top u)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap u)) he.le))
    (pos u) hB.le

end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R H : X → X → Prop} {L : X → Set X} {g : X → ℝ}
  {M : X → X → ℝ} {a b : ℝ}

theorem Decay.scale (h : Decay M) (m : X → ℝ) {ε : ℝ} (pos : 0 < ε)
    (lo : ∀ u, ε ≤ m u) :
    Nonempty (Budget m (fun u y => m u * M u y)) := by
  obtain ⟨_,p,_⟩ := h
  refine ⟨p.P,p.nonneg,ε*p.δ,mul_pos pos p.pos,?_⟩
  intro u T
  simp only [mul_assoc,← mul_sum]
  have q := p.row u T
  rw [one_mul] at q
  apply le_trans _ (mul_le_mul_of_nonneg_left q (pos.le.trans (lo u)))
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (lo u) p.pos.le)

noncomputable def mass (b : ℝ) (g : X → ℝ) (u : X) : ℝ :=
  if g u = 0 then b else g u

/-- K3 and the individual payments of K4. We only need a lower bound
per requested location, even when several tables share an input. -/
structure Kernel (R : X → X → Prop) (L : X → Set X) (g : X → ℝ)
    (H : X → X → Prop) (b : ℝ) (M : X → X → ℝ) : Prop where
  decay : Decay M
  down : ∀ u y, 0 < M u y → L y ⊆ L u
  edge : ∀ u y, R u y → b ≤ M u y
  hard : ∀ u y, H u y → 1 ≤ mass b g u * M u y
  soft : ∀ u y, Soft R L g u y → b ≤ mass b g u * M u y

theorem Kernel.funding (h : Kernel R L g H b M)
    (wg : Weight (Internal R L) n a g) (ha : 0 ≤ a) (ab : a ≤ b)
    (bh : b ≤ 1) (hi : ∀ u, g u ≤ 1)
    {ε : ℝ} (pos : 0 < ε) (lo : ∀ u, ε ≤ mass b g u) :
    Nonempty (Funding R L g H n) := by
  obtain ⟨p⟩ := h.decay.scale _ pos lo
  have nn (u) := (pos.trans_le (lo u)).le
  refine ⟨a,ha,wg,mass b g,fun y hy => if_neg hy.ne',
    fun u y => mass b g u * M u y, fun u y => mul_nonneg (nn u) (h.decay.1 u y),
    ?_,?_,fun u y s => ab.trans (h.soft u y s),?_,?_,p⟩
  · intro u y hpos
    exact h.down u y (pos_of_mul_pos_right hpos (nn u))
  · intro u y hu
    apply le_trans _ (h.hard u y hu)
    unfold mass
    split
    · exact bh
    exact hi y
  · intro u y s hy
    rw [show mass b g y = b from if_pos hy]
    exact h.soft u y s
  · intro u y e
    rw [mul_comm a]
    have le : g u ≤ mass b g u := by
      unfold mass
      split
      · next h0 => rw [h0]; exact ha.trans ab
      exact le_rfl
    exact mul_le_mul le (ab.trans (h.edge u y e.1)) ha (nn u)

theorem Kernel.initial (out : OutBound R n) (down : ∀ u y, R u y → L y ⊆ L u)
    (hb : 0 < b) (small : n*b < 1) :
    ∃ M, Kernel R L (fun _ => 1) (fun _ _ => False) b M ∧ ∀ u y, 0 < M u y ↔ R u y := by
  classical
  let m := fun u y => if R u y then b else 0
  have dec : Decay m := by
    have row (u) (T : Finset X) :
        (∑ y ∈ T, m u y * 1) + (1 - n*b) ≤ 1 * 1 := by
      simp only [m,mul_one,← sum_filter,sum_const,nsmul_eq_mul]
      have le := out u (T.filter (R u)) (fun _ h => (mem_filter.mp h).2)
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le) hb.le]
    exact ⟨fun u y => by unfold m; split <;> positivity,
      ⟨fun _ => 1,fun _ => zero_le_one,1-n*b,sub_pos.mpr small,row⟩,
      1,one_pos,fun _ => le_rfl⟩
  refine ⟨m,⟨dec,?_,fun u y e => (if_pos e).ge,fun _ _ h => h.elim,?_⟩,?_⟩
  · intro u y h
    apply down
    by_contra hn
    simp [m,hn] at h
  · intro u y h
    simp [mass,m,h.2.1]
  · intro u y
    by_cases e : R u y <;> simp [m,e,hb]

end BaireColor

namespace BaireColor
open TopologicalSpace Finset
variable {X : Type} {n : ℕ} {R : X → X → Prop} {L : X → Set X}

/-- A countable family of Borel functions interpolates every assignment
on any finite set. It can serve both for labels and for testing tables. -/
theorem interpolators (X Y : Type) [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [Countable Y] [Inhabited Y] :
    ∃ f : ℕ → X → Y, (∀ i, Measurable (f i)) ∧
      ∀ (c : X → Y) (T : Finset X), ∃ i, ∀ x ∈ T, f i x = c x := by
  classical
  let : Countable ↥(countableBasis X) := (countable_countableBasis X).to_subtype
  let J := ↥(countableBasis X) × Y
  let paint (j : List J) := j.foldr (fun p (c : X → Y) x =>
    if x ∈ p.1.val then p.2 else c x) (fun _ => default)
  have meas (j : List J) : Measurable (paint j) := by
    induction j with
    | nil => exact measurable_const
    | cons p _ ih =>
      exact Measurable.ite (isOpen_of_mem_countableBasis p.1.property).measurableSet
        measurable_const ih
  have interp (c : X → Y) (T : Finset X) : ∃ j, ∀ x ∈ T, paint j x = c x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert x T hx ih =>
      obtain ⟨j,hj⟩ := ih
      obtain ⟨V,hv,hxv,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        (show x ∈ (↑T : Set X)ᶜ from hx) T.finite_toSet.isClosed.isOpen_compl
      refine ⟨(⟨V,hv⟩,c x) :: j,fun y hy => ?_⟩
      change (if y ∈ V then c x else paint j y) = c y
      rcases mem_insert.mp hy with rfl | ht
      · exact if_pos hxv
      exact (if_neg (fun h => sub h ht)).trans (hj y ht)
  obtain ⟨f,hf⟩ := exists_surjective_nat (List J)
  refine ⟨fun i => paint (f i),fun i => meas _,fun c T => ?_⟩
  obtain ⟨j,hj⟩ := interp c T
  obtain ⟨i,rfl⟩ := hf j
  exact ⟨i,hj⟩

namespace Stage
variable (s : Stage R L n)

def Obeys (y : X) (c : X → Fin (2*n+1)) : Prop :=
  s.g y = 0 → c y = s.tables.rule y c

/-- Only finitely many installed rules in the forward cone need witness
a decision. The graph constraints are unnecessary for this test. -/
def Decided (a : Fin (2*n+1)) : Set X :=
  {x | ∃ T : Finset X, (↑T : Set X) ⊆ L x ∧ ∀ c, (∀ y ∈ T, s.Obeys y c) → c x = a}

theorem Decided.sound {s : Stage R L n} {x : X} {a : Fin (2*n+1)}
    (h : x ∈ s.Decided a) (c) (hc : c ∈ s.solutions) : c x = a := by
  obtain ⟨T,_,force⟩ := h
  exact force c fun y _ => (Set.mem_iInter.mp hc y).1

variable [TopologicalSpace X] [T1Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- It suffices to test the rules on the countable interpolating family.
The finite sets of table inputs need not be chosen measurably here. -/
theorem measurable_decided {F : Fin n → X → X} (hf : ∀ i, Measurable (F i))
    (s : Stage R (cone F) n)
    (meas : ∀ c, Measurable c → MeasurableSet {y | s.Obeys y c})
    (locality : ∀ y, ∃ D : Finset X, ∀ c d, (∀ z ∈ D, c z = d z) →
      s.tables.rule y c = s.tables.rule y d)
    (a : Fin (2*n+1)) : MeasurableSet (s.Decided a) := by
  classical
  obtain ⟨f,mf,interp⟩ := interpolators X (Fin (2*n+1))
  choose D dep using locality
  let P (W : Finset (List (Fin n))) (i : ℕ) (x : X) :=
    (∀ w ∈ W, s.Obeys (follow F w x) (f i)) → f i x = a
  have eq : s.Decided a = {x | ∃ W, ∀ i, P W i x} := by
    ext x
    constructor
    · rintro ⟨T,sub,h⟩
      have words (y : T) : ∃ w, follow F w x = y.val := sub y.property
      choose w hw using words
      refine ⟨univ.image w,fun i hp => h (f i) fun y hy => ?_⟩
      have q := hp (w ⟨y,hy⟩) (mem_image_of_mem _ (mem_univ _))
      rwa [hw] at q
    · rintro ⟨W,h⟩
      let T := W.image fun w => follow F w x
      refine ⟨T,?_,fun c hc => ?_⟩
      · intro y hy
        obtain ⟨w,_,e⟩ := mem_image.mp hy
        exact ⟨w,e⟩
      obtain ⟨i,hi⟩ := interp c (insert x (T ∪ T.biUnion D))
      rw [← hi x (mem_insert_self _ _)]
      apply h i
      intro w hw hy
      let y := follow F w x
      have yt : y ∈ T := mem_image_of_mem _ hw
      have e := dep y (f i) c fun z hz =>
        hi z (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨y,yt,hz⟩)))
      exact (hi y (mem_insert_of_mem (mem_union_left _ yt))).trans ((hc y yt hy).trans e.symm)
  rw [eq,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun W => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have m : MeasurableSet {x | ∀ w ∈ W, s.Obeys (follow F w x) (f i)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (meas _ (mf i)).preimage (follow_measurable hf w)
  convert m.compl.union (measurableSet_eq_fun (mf i) (measurable_const (a := a))) using 1
  ext x
  exact imp_iff_not_or

end Stage
end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R H : X → X → Prop} {L : X → Set X}
  {g : X → ℝ} {x : X} {T : Finset X}

def Site (R : X → X → Prop) (L : X → Set X) (g : X → ℝ) (T : Finset X) (y : X) :=
  y ∈ T ∨ ∃ u ∈ T, Soft R L g u y

def Satisfied (R : X → X → Prop) (L : X → Set X) (g : X → ℝ)
    (T : Finset X) (c d : X → Fin (2*n+1)) (y : X) : Prop :=
  (y ∈ T → d y = c y) ∧ ∀ u ∈ T, Soft R L g u y → c u ≠ d y

/-- Proposition 7.1, last step. The finitely many site rules themselves
witness a decision. A minimal failing component would have all its
prerequisites satisfied. -/
theorem Requests.force (r : Requests R L g H n x T)
    (f : Funding R L g H n) (self : ∀ u, u ∈ L u)
    (down : ∀ u y, R u y → L y ⊆ L u)
    (finite : ∀ u, {y | R u y}.Finite)
    (t : Stage R L n) (c : X → Fin (2*n+1))
    (step : ∀ y, Site R L g T y → ∀ d, t.Obeys y d →
      (∀ z, L z ⊂ L y → Satisfied R L g T c d z) → Satisfied R L g T c d y) :
    x ∈ t.Decided (c x) := by
  classical
  have h : {y | Site R L g T y}.Finite := by
    apply (T.finite_toSet.union (T.finite_toSet.biUnion (fun u _ => finite u))).subset
    rintro y (hy|⟨u,hu,hs⟩)
    · exact .inl hy
    exact .inr (Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨hu,hs.2.1⟩⟩)
  refine ⟨h.toFinset,?_,fun d hd => ?_⟩
  · intro y hy
    have sub := f.below r.good
    rcases h.mem_toFinset.mp hy with hy | ⟨u,hu,s⟩
    · exact sub y hy (self y)
    exact sub u hu (down u y s.2.1 (self y))
  let bad := h.toFinset.filter fun y => ¬ Satisfied R L g T c d y
  have mem (y) (hn : ¬ Satisfied R L g T c d y) : y ∈ bad := by
    refine mem_filter.mpr ⟨h.mem_toFinset.mpr ?_,hn⟩
    by_contra hsite
    exact hn ⟨fun ht => (hsite (.inl ht)).elim,fun u hu hs => (hsite (.inr ⟨u,hu,hs⟩)).elim⟩
  by_contra hn
  obtain ⟨y,hy,minimal⟩ := bad.exists_minimalFor L
    ⟨x,mem x fun ok => hn (ok.1 r.seed)⟩
  obtain ⟨ys,fail⟩ := mem_filter.mp hy
  apply fail
  apply step y (h.mem_toFinset.mp ys) d (hd y ys)
  intro z hz
  by_contra no
  exact hz.2 (minimal (mem z no) hz.1)

end BaireColor

namespace BaireColor
open Finset
variable {X : Type} {n : ℕ} {R H : X → X → Prop} {L : X → Set X}
  {s : Stage R L n} {x : X} {T : Finset X}

/-- Hard requests expose all the inputs of an activated installed point
or of an installed neighbor of an activated fresh point. -/
def Covers (s : Stage R L n) (H : X → X → Prop) : Prop :=
  ∀ u y, L u = L y → s.g y = 0 →
    (u = y ∨ (0 < s.g u ∧ (R u y ∨ R y u))) →
    ∀ c d, (∀ z, H u z → L z ⊂ L u → c z = d z) →
      s.tables.rule y c = s.tables.rule y d

theorem Requests.rule (r : Requests R L s.g H n x T) (cover : Covers s H)
    {c d : X → Fin (2*n+1)} (hc : c ∈ s.solutions) {u y : X} (hu : u ∈ T)
    (same : L u = L y) (gy : s.g y = 0)
    (adj : u = y ∨ (0 < s.g u ∧ (R u y ∨ R y u)))
    (lower : ∀ z, L z ⊂ L u → Satisfied R L s.g T c d z) :
    s.tables.rule y d = c y := by
  have h : c ∈ Constraints s.tables y := Set.mem_iInter.mp hc y
  exact (cover u y same gy adj d c fun z hz hlt =>
    (lower z hlt).1 (r.hard hu hz)).trans (h.1 gy).symm

/-- For each external input satisfying the lower requests there is a legal
answer on the entire component agreeing with a chosen solution on activated
points and satisfying all soft requests. This licenses choosing such an
answer on a finite block whenever the inputs admit one. -/
theorem Requests.assign (r : Requests R L s.g H n x T) (cover : Covers s H)
    (out : OutBound R n) (loop : ∀ u, ¬ R u u)
    (down : ∀ u y, R u y → L y ⊆ L u)
    {c : X → Fin (2*n+1)} (hc : c ∈ s.solutions)
    (v : X) (d : X → Fin (2*n+1))
    (lower : ∀ z, L z ⊂ L v → Satisfied R L s.g T c d z) :
    ∃ ψ : X → Fin (2*n+1),
      (∀ u, L u ≠ L v → ψ u = d u) ∧
      (∀ u, L u = L v → s.g u = 0 → ψ u = s.tables.rule u d) ∧
      (∀ u y, L u = L v → R u y → ψ u ≠ ψ y) ∧
      ∀ u, L u = L v → Satisfied R L s.g T c ψ u := by
  classical
  let φ := fun u => if L u = L v then
    (if s.g u = 0 then s.tables.rule u d else c u) else d u
  have ext (u) (e : L u ≠ L v) : φ u = d u := if_neg e
  have inst (u) (e : L u = L v) (g : s.g u = 0) : φ u = s.tables.rule u d := by
    simp only [φ,if_pos e,if_pos g]
  have fr (u) (e : L u = L v) (g : 0 < s.g u) : φ u = c u := by
    simp only [φ,if_pos e,if_neg g.ne']
  have low (u) (e : L u = L v) : ∀ z, L z ⊂ L u → Satisfied R L s.g T c d z :=
    fun z h => lower z (e ▸ h)
  have proper (u y) (h : R u y) : c u ≠ c y := (Set.mem_iInter.mp hc u).2 y h
  have safe (u y) (e : L u = L v) (h : R u y)
      (hu : s.g u = 0 ∨ u ∈ T) (hy : L y ≠ L v ∨ s.g y = 0 ∨ y ∈ T) :
      φ u ≠ φ y := by
    rcases (s.weight.1 u).eq_or_lt with gu|gu
    · rw [inst u e gu.symm]
      by_cases ey : L y = L v
      · have same := e.trans ey.symm
        rcases (s.weight.1 y).eq_or_lt with gy|gy
        · rw [inst y ey gy.symm]
          exact s.tables.internal u y h same gu.symm gy.symm d
        have ty := (hy.resolve_left (not_not.mpr ey)).resolve_left gy.ne'
        rw [fr y ey gy,r.rule cover hc ty same.symm gu.symm
          (.inr ⟨gy,.inr h⟩) (low y ey)]
        exact proper u y h
      rw [ext y ey]
      exact s.tables.external u y h (fun a => ey (a.symm.trans e)) gu.symm d
    · rw [fr u e gu]
      have tu := hu.resolve_left gu.ne'
      by_cases ey : L y = L v
      · rcases (s.weight.1 y).eq_or_lt with gy|gy
        · rw [inst y ey gy.symm,r.rule cover hc tu (e.trans ey.symm)
            gy.symm (.inr ⟨gu,.inl h⟩) (low u e)]
          exact proper u y h
        rw [fr y ey gy]
        exact proper u y h
      rw [ext y ey]
      have ne : L u ≠ L y := fun a => ey (a.symm.trans e)
      have lt : L y ⊂ L u := Set.ssubset_iff_subset_ne.mpr ⟨down u y h,Ne.symm ne⟩
      exact (low u e y lt).2 u tu ⟨gu,h,ne⟩
  obtain ⟨ψ,fix,ok,avoid⟩ := r.extend out loop s.weight.1 v φ c safe
  have agree (u) (e : L u = L v) (tu : u ∈ T) : ψ u = c u := by
    rw [fix u (.inr (.inr tu))]
    rcases (s.weight.1 u).eq_or_lt with gu|gu
    · exact (inst u e gu.symm).trans (r.rule cover hc tu rfl gu.symm (.inl rfl) (low u e))
    exact fr u e gu
  refine ⟨ψ,fun u e => (fix u (.inl e)).trans (ext u e),
    fun u e g => (fix u (.inr (.inl g))).trans (inst u e g),ok,fun u e =>
      ⟨agree u e,fun y ty h => ?_⟩⟩
  by_cases tu : u ∈ T
  · rw [agree u e tu]
    exact proper y u h.2.1
  have gu := lt_of_le_of_ne (s.weight.1 u) (fun g => tu (r.installed ty h g.symm))
  exact avoid u e gu tu y ty h

end BaireColor

namespace BaireColor
open Finset
open scoped Classical

/- A discrete alternative to the limit construction of Lemma 6.2.
If a constraint fails, strict slack between the two constants lets us
lower its weight by one tick and still charge a further tick to the
decreases of its predecessors. The charge bounds the support uniformly. -/
namespace Edit
variable {X : Type} {n : ℕ} {R : X → X → Prop} {a b ε : ℝ}
  {g : X → ℝ} {S T : Finset X} {K : ℕ} {C : Set X} {i : X → ℕ}

noncomputable def loss (g : X → ℝ) (ε : ℝ) (i : X → ℕ) (u : X) : ℝ :=
  min (g u) (i u * ε)

noncomputable def incoming (R : X → X → Prop) (T : Finset X) (d : X → ℝ) (y : X) : ℝ :=
  ∑ u ∈ T, if R u y then d u else 0

structure Valid (R : X → X → Prop) (g : X → ℝ) (b ε : ℝ) (K : ℕ)
    (C : Set X) (S T : Finset X) (i : X → ℕ) : Prop where
  region : (↑T : Set X) ⊆ C
  seeds : S ⊆ T
  cap : ∀ u, i u ≤ K
  start : ∀ u ∈ S, i u = K
  off : ∀ u, u ∉ T → i u = 0
  charge : ∀ y ∈ T, y ∉ S →
    loss g ε i y + ε ≤ b * incoming R T (loss g ε i) y

lemma Valid.bound (h : Valid R g b ε K C S T i)
    (out : OutBound R n) (hb : 0 ≤ b) (small : n*b < 1) (he : 0 < ε)
    (nn : ∀ u, 0 ≤ g u) (hi : ∀ u, g u ≤ 1) :
    ∑ u ∈ T, i u ≤ ⌈S.card * (1 + ε) / ε⌉₊ * K := by
  let d := loss g ε i
  have dn (u) : 0 ≤ d u := le_min (nn u) (by positivity)
  have edge : ∑ y ∈ T, incoming R T d y ≤ n * ∑ u ∈ T, d u := by
    unfold incoming
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro u _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have ct := out u (T.filter (R u)) fun y hy => (mem_filter.mp hy).2
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ct) (dn u)
  have bill (y) (hy : y ∈ T) :
      d y + ε ≤ b * incoming R T d y + (if y ∈ S then 1 + ε else 0) := by
    split
    · have inc : 0 ≤ incoming R T d y := by
        apply sum_nonneg
        intro u _
        split
        · exact dn u
        exact le_rfl
      have dy : d y ≤ 1 := (min_le_left _ _).trans (hi y)
      exact (add_le_add_left dy ε).trans (le_add_of_nonneg_left (mul_nonneg hb inc))
    · next no => rw [add_zero]; exact h.charge y hy no
  have sum := sum_le_sum bill
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    show T.filter (· ∈ S) = S from filter_mem_eq_inter.trans (inter_eq_right.mpr h.seeds),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
  have save := mul_nonneg (sub_nonneg.mpr small.le) (sum_nonneg (s := T) fun u _ => dn u)
  have cost : (T.card : ℝ) * ε ≤ S.card * (1 + ε) := by
    linarith only [sum,save,mul_le_mul_of_nonneg_left edge hb]
  have card : T.card ≤ ⌈S.card * (1 + ε) / ε⌉₊ :=
    Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ he).mpr cost).trans (Nat.le_ceil _))
  apply le_trans (sum_le_card_nsmul T i K (fun u _ => h.cap u))
  simpa only [smul_eq_mul] using Nat.mul_le_mul_right K card

lemma Valid.increment (h : Valid R g b ε K C S T i)
    (nn : ∀ u, 0 ≤ g u) (hb : 0 ≤ b) (he : 0 < ε)
    {y : X} (hy : y ∈ C) (lt : i y < K)
    (room : loss g ε i y + 2 * ε ≤ b * incoming R T (loss g ε i) y) :
    ∃ U j, Valid R g b ε K C S U j ∧ (∑ u ∈ T, i u) < ∑ u ∈ U, j u := by
  let U := insert y T
  let j := fun u => if u = y then i u + 1 else i u
  have inc (u) : i u ≤ j u := by unfold j; split <;> omega
  have mono (z) : incoming R T (loss g ε i) z ≤ incoming R U (loss g ε j) z := by
    unfold incoming
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show T ⊆ U from subset_insert _ _) ?_)
    · apply sum_le_sum
      intro u _
      split
      · exact min_le_min_left _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (inc u)) he.le)
      exact le_rfl
    · intro u _ _
      split
      · exact le_min (nn u) (by positivity)
      exact le_rfl
  refine ⟨U,j,⟨?_,h.seeds.trans (subset_insert _ _),?_,?_,?_,?_⟩,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|ht
    · exact hy
    exact h.region ht
  · intro u
    have le := h.cap u
    unfold j
    split
    · next e => rw [e]; omega
    exact le
  · intro u hu
    have eq := h.start u hu
    have ne : u ≠ y := by rintro rfl; omega
    exact (if_neg ne).trans eq
  · intro u hu
    have ne : u ≠ y := fun e => hu (mem_insert.mpr (.inl e))
    exact (if_neg ne).trans (h.off u fun ht => hu (mem_insert_of_mem ht))
  · intro z hz ns
    apply le_trans _ (mul_le_mul_of_nonneg_left (mono z) hb)
    by_cases zy : z = y
    · subst z
      have le : loss g ε j y ≤ loss g ε i y + ε := by
        simp only [loss,j,if_pos rfl,Nat.cast_add,Nat.cast_one,add_mul,one_mul,min_add]
        exact min_le_min (le_add_of_nonneg_right he.le) le_rfl
      linarith only [le,room]
    have ht := (mem_insert.mp hz).resolve_left zy
    simpa only [loss,j,if_neg zy] using h.charge z ht ns
  · have eq : ∑ u ∈ T, i u = ∑ u ∈ U, i u :=
      sum_subset (subset_insert _ _) (fun u _ no => h.off u no)
    rw [eq]
    exact sum_lt_sum (fun u _ => inc u) ⟨y,mem_insert_self _ _,by simp [j]⟩

end Edit
end BaireColor

namespace BaireColor.Edit
open Finset
open scoped Classical

variable {X : Type} {n : ℕ} {R : X → X → Prop} {a b ε δ : ℝ}
  {g : X → ℝ} {S T : Finset X} {K : ℕ} {C : Set X} {i : X → ℕ}

lemma maximal (out : OutBound R n) (hb : 0 ≤ b) (small : n*b < 1) (he : 0 < ε)
    (nn : ∀ u, 0 ≤ g u) (hi : ∀ u, g u ≤ 1) (seeds : (↑S : Set X) ⊆ C) (K : ℕ) :
    ∃ T i, Valid R g b ε K C S T i ∧
      ∀ U j, Valid R g b ε K C S U j → (∑ u ∈ U, j u) ≤ ∑ u ∈ T, i u := by
  let Q (m : ℕ) := ∃ T i, Valid R g b ε K C S T i ∧ (∑ u ∈ T, i u) = m
  have bound (m) (h : Q m) : m ≤ ⌈S.card * (1 + ε) / ε⌉₊ * K := by
    obtain ⟨T,i,h,rfl⟩ := h
    exact h.bound out hb small he nn hi
  let j := fun u => if u ∈ S then K else 0
  have init : Q (∑ u ∈ S, j u) := by
    exact ⟨S,j,⟨seeds,Subset.rfl,fun u => by unfold j; split <;> omega,fun _ h => if_pos h,
      fun _ h => if_neg h,fun _ h hn => (hn h).elim⟩,rfl⟩
  obtain ⟨T,i,h,eq⟩ := Nat.findGreatest_spec (bound _ init) init
  refine ⟨T,i,h,fun U j hj => ?_⟩
  rw [eq]
  have q : Q (∑ u ∈ U, j u) := ⟨U,j,hj,rfl⟩
  exact Nat.le_findGreatest (bound _ q) q

/-- A single failed weight inequality can be repaired by at least one
more tick. Only the predecessor set witnessing failure is used. -/
lemma Valid.violation (h : Valid R g b ε K C S T i)
    (wg : Weight R n a g) (ha : a ≤ 1) (ab : a < b) (hb : 0 ≤ b)
    (he : 0 < ε) (gap : 2 * ε ≤ (b-a) * δ) (lo : ∀ u, 0 < g u → δ ≤ g u)
    (hi : ∀ u, g u ≤ 1) (big : 1 ≤ K * ε)
    (closed : ∀ u ∈ C, ∀ y, R u y → y ∈ C)
    (fail : ¬ Weight R n b (fun u => g u - loss g ε i u)) :
    ∃ U j, Valid R g b ε K C S U j ∧ (∑ u ∈ T, i u) < ∑ u ∈ U, j u := by
  let d := loss g ε i
  have dn (u) : 0 ≤ d u := le_min (wg.1 u) (by positivity)
  have reduced (u) : 0 ≤ g u - loss g ε i u := sub_nonneg.mpr (min_le_left _ _)
  unfold Weight at fail
  rw [not_and] at fail
  specialize fail reduced
  push Not at fail
  obtain ⟨y,p,sz,rel,lt⟩ := fail
  have pos : 0 < g y - d y :=
    lt_of_le_of_lt (mul_nonneg hb (add_nonneg (sum_nonneg (fun u _ => reduced u))
      (Nat.cast_nonneg _))) lt
  have gy := lt_of_le_of_lt (dn y) (sub_pos.mp pos)
  have less : i y < K := by
    by_contra! ge
    have high := big.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ge) he.le)
    exact (sub_pos.mp pos).not_ge (le_min le_rfl ((hi y).trans high))
  let A := (∑ u ∈ p, g u) + ((n+1-p.card : ℕ) : ℝ)
  have an : 0 ≤ A := add_nonneg (sum_nonneg fun u _ => wg.1 u) (Nat.cast_nonneg _)
  have old : g y ≤ a * A := wg.2 y p sz rel
  have da : δ ≤ A := (lo y gy).trans (old.trans (mul_le_of_le_one_left an ha))
  have slack := gap.trans (mul_le_mul_of_nonneg_left da (sub_nonneg.mpr ab.le))
  have need : d y + 2 * ε < b * (∑ u ∈ p, d u) := by
    rw [sum_sub_distrib] at lt
    change b * ((∑ u ∈ p, g u) - (∑ u ∈ p, d u) + ((n+1-p.card : ℕ) : ℝ)) < g y - d y at lt
    unfold A at slack old
    linarith only [lt,slack,old]
  have paid : ∑ u ∈ p, d u ≤ incoming R T d y := by
    have eq : (∑ u ∈ p ∩ T, d u) = ∑ u ∈ p, d u := by
      apply sum_subset inter_subset_left
      intro u hu no
      have off := h.off u fun ht => no (mem_inter.mpr ⟨hu,ht⟩)
      simp [d,loss,off,wg.1 u]
    unfold incoming
    rw [← eq,← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun u hu =>
      mem_filter.mpr ⟨(mem_inter.mp hu).2,rel _ (mem_inter.mp hu).1⟩) (fun u _ _ => dn u)
  have room := need.trans_le (mul_le_mul_of_nonneg_left paid hb)
  have region : y ∈ C := by
    by_contra no
    have eq : incoming R T d y = 0 := by
      apply sum_eq_zero
      intro u hu
      exact if_neg (fun e => no (closed u (h.region hu) y e))
    rw [eq,mul_zero] at room
    linarith only [room,he,dn y]
  exact h.increment wg.1 hb he region less room.le

/-- Every finite seed admits an edit supported inside its component.
The number of levels K and tick ε are independent of the seed. Thus a
finite old palette of weights gives a finite new one across all edits. -/
theorem exists_ticks (out : OutBound R n) (wg : Weight R n a g)
    (ha : a ≤ 1) (ab : a < b) (hb : 0 ≤ b) (small : n*b < 1)
    (pos : 0 < δ) (lo : ∀ u, 0 < g u → δ ≤ g u) (hi : ∀ u, g u ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ C : Set X, (∀ u ∈ C, ∀ y, R u y → y ∈ C) →
      ∀ S : Finset X, (↑S : Set X) ⊆ C →
      ∃ T : Finset X, ∃ i : X → ℕ, (↑T : Set X) ⊆ C ∧ S ⊆ T ∧
        (∀ u, i u ≤ K) ∧ (∀ u, u ∉ T → i u = 0) ∧
        (∀ u ∈ S, g u - loss g (1/K) i u = 0) ∧
        Weight R n b (fun u => g u - loss g (1/K) i u) := by
  let η := (b-a)*δ/2
  have hη : 0 < η := half_pos (mul_pos (sub_pos.mpr ab) pos)
  let K := ⌈1/η⌉₊
  have above : 1/η ≤ (K : ℝ) := Nat.le_ceil _
  have hk := lt_of_lt_of_le (one_div_pos.mpr hη) above
  have he : 0 < 1/(K : ℝ) := one_div_pos.mpr hk
  have big : 1 ≤ (K : ℝ) * (1/K) := (mul_div_cancel₀ _ hk.ne').ge
  have gap : 2 * (1/(K : ℝ)) ≤ (b-a)*δ := by
    have lt : 1/(K : ℝ) ≤ η := (div_le_iff₀ hk).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hη).mp above)
    unfold η at lt
    linarith only [lt]
  refine ⟨K,Nat.cast_pos.mp hk,fun C closed S sub => ?_⟩
  obtain ⟨T,i,h,maxi⟩ := maximal out hb small he wg.1 hi sub K
  refine ⟨T,i,h.region,h.seeds,h.cap,h.off,?_,?_⟩
  · intro u hu
    rw [loss,h.start u hu,min_eq_left ((hi u).trans big),sub_self]
  · by_contra fail
    obtain ⟨U,j,hj,more⟩ := h.violation wg ha ab hb he gap
      lo hi big closed fail
    exact more.not_ge (maxi U j hj)

end BaireColor.Edit

namespace BaireColor
open Finset
variable {X : Type} {R : X → X → Prop} {n : ℕ} {a b : ℝ} {g g' : X → ℝ}

/-- A patch includes all heads of edges whose tails change. -/
def Protected (R : X → X → Prop) (g g' : X → ℝ) (y : X) : Prop :=
  g' y = g y ∧ ∀ u, R u y → g' u = g u

lemma Weight.localize (h : Weight R n a g) (ab : a ≤ b) (y : X)
    (p : Protected R g g' y) :
    0 ≤ g' y ∧ ∀ s : Finset X, s.card ≤ n + 1 → (∀ u ∈ s, R u y) →
      g' y ≤ b * ((∑ u ∈ s, g' u) + ((n+1-s.card : ℕ) : ℝ)) := by
  rw [p.1]
  refine ⟨h.1 y,fun s hs rel => ?_⟩
  rw [sum_congr rfl (fun u hu => p.2 u (rel u hu))]
  exact (h.2 y s hs rel).trans (mul_le_mul_of_nonneg_right ab
    (add_nonneg (sum_nonneg (fun u _ => h.1 u)) (Nat.cast_nonneg _)))

/-- The weight condition can be checked one patch at a time. The index
type can be uncountable. Empty families are also allowed. -/
theorem Weight.glue {I : Type} (h : Weight R n a g) (ab : a ≤ b)
    (patch : I → Set X) (one : I → X → ℝ) (w : ∀ j, Weight R n b (one j))
    (disj : ∀ i j y, y ∈ patch i → y ∈ patch j → i = j)
    (keep : ∀ j y, y ∉ patch j → Protected R g (one j) y)
    (atPatch : ∀ j y, y ∈ patch j → g' y = one j y)
    (elsewhere : ∀ y, (∀ j, y ∉ patch j) → g' y = g y) :
    Weight R n b g' := by
  classical
  have same (y : X) (avoid : ∀ j, y ∉ patch j) : Protected R g g' y := by
    refine ⟨elsewhere y avoid,fun u e => ?_⟩
    by_cases h : ∃ j, u ∈ patch j
    · obtain ⟨j,hj⟩ := h
      exact (atPatch j u hj).trans ((keep j y (avoid j)).2 u e)
    exact elsewhere u (not_exists.mp h)
  have loc (y : X) : 0 ≤ g' y ∧ ∀ s : Finset X, s.card ≤ n + 1 →
      (∀ u ∈ s, R u y) → g' y ≤ b * ((∑ u ∈ s, g' u) + ((n+1-s.card : ℕ) : ℝ)) := by
    by_cases hy : ∃ j, y ∈ patch j
    · obtain ⟨j,hj⟩ := hy
      apply (w j).localize le_rfl
      refine ⟨atPatch j y hj,fun u e => ?_⟩
      by_cases hu : u ∈ patch j
      · exact atPatch j u hu
      rw [(keep j u hu).1]
      by_cases hit : ∃ i, u ∈ patch i
      · obtain ⟨i,hi⟩ := hit
        have outside : y ∉ patch i := fun he => hu (disj i j y he hj ▸ hi)
        exact (atPatch i u hi).trans ((keep i y outside).2 u e)
      exact elsewhere u (not_exists.mp hit)
    exact h.localize ab y (same y (not_exists.mp hy))
  exact ⟨fun y => (loc y).1,fun y => (loc y).2⟩

end BaireColor

namespace BaireColor
variable {X : Type} {R : X → X → Prop} {n : ℕ} {a b d : ℝ} {g h p : X → ℝ}

/-- A previously planned edit p of g can be replayed unchanged inside
its patch after unrelated moves have changed g to h. This avoids any
need to recalculate a canonical zero set as in Proposition 7.1, Step 2. -/
theorem Weight.replay (old : Weight R n a p) (now : Weight R n b h)
    (ad : a ≤ d) (bd : b ≤ d) (A : Set X) [DecidablePred (· ∈ A)]
    (localEdit : ∀ y, y ∉ A → Protected R g p y)
    (untouched : ∀ y ∈ A, Protected R g h y) :
    let q := fun y => if y ∈ A then p y else h y
    Weight R n d q ∧ (∀ y ∈ A, Protected R p q y) ∧ (∀ y, y ∉ A → Protected R h q y) := by
  intro q
  have inside (y) (hy : y ∈ A) : Protected R p q y := by
    refine ⟨if_pos hy,fun u e => ?_⟩
    by_cases hu : u ∈ A
    · exact if_pos hu
    exact (if_neg hu).trans (((untouched y hy).2 u e).trans (localEdit u hu).1.symm)
  have outside (y) (hy : y ∉ A) : Protected R h q y := by
    refine ⟨if_neg hy,fun u e => ?_⟩
    by_cases hu : u ∈ A
    · exact (if_pos hu).trans (((localEdit y hy).2 u e).trans (untouched u hu).1.symm)
    exact if_neg hu
  refine ⟨⟨fun y => ?_,fun y => ?_⟩,inside,outside⟩
  · by_cases hy : y ∈ A
    · exact (old.localize ad y (inside y hy)).1
    exact (now.localize bd y (outside y hy)).1
  · by_cases hy : y ∈ A
    · exact (old.localize ad y (inside y hy)).2
    exact (now.localize bd y (outside y hy)).2

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} {n : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}

/-- Common graph hypotheses used for installing tables. -/
structure Graph (R : X → X → Prop) (L : X → Set X) (n : ℕ) : Prop where
  out : OutBound R n
  loop : ∀ x, ¬ R x x
  down : ∀ x y, R x y → L y ⊆ L x
  self : ∀ x, x ∈ L x
  fin : ∀ u, {y | R u y}.Finite

abbrev Colors (X : Type) (n : ℕ) := X → Fin (2*n+1)

def Hard (b : ℝ) (g : X → ℝ) (M : X → X → ℝ) (u y : X) :=
  1 ≤ mass b g u * M u y

/-- The matrix itself specifies which hard requests can be afforded. -/
structure State (R : X → X → Prop) (L : X → Set X) (n : ℕ) (b : ℝ)
    extends Stage R L n where
  gap : a < b
  hi : ∀ u, g u ≤ 1
  levels : (Set.range g).Finite
  M : X → X → ℝ
  kernel : Kernel R L g (Hard b g M) b M
  rows : ∀ u, {y | 0 < M u y}.Finite
  cover : Covers toStage (Hard b g M)
  blank : ∀ u, g u ≠ 0 → ∀ d, tables.rule u d = 0

lemma floor_mass {g : X → ℝ} (hb : 0 < b) (fin : (Set.range g).Finite)
    (nn : ∀ u, 0 ≤ g u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, δ ≤ mass b g u := by
  let S := (insert b fin.toFinset).filter (0 < ·)
  have ne : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_insert_self _ _,hb⟩⟩
  refine ⟨S.min' ne,(mem_filter.mp (S.min'_mem ne)).2,fun u => min'_le _ _ ?_⟩
  unfold mass
  split
  · exact mem_filter.mpr ⟨mem_insert_self _ _,hb⟩
  next h => exact mem_filter.mpr ⟨mem_insert_of_mem (fin.mem_toFinset.mpr ⟨u,rfl⟩),
    lt_of_le_of_ne (nn u) (Ne.symm h)⟩

lemma State.pos (s : State R L n b) : 0 < b := s.nonneg.trans_lt s.gap

lemma State.hard_pos (s : State R L n b) {u z : X} (h : Hard b s.g s.M u z) :
    0 < s.M u z := by
  obtain ⟨_,pos,lo⟩ := floor_mass s.pos s.levels s.weight.1
  exact pos_of_mul_pos_right (one_pos.trans_le h) (pos.le.trans (lo u))

/-- A table has to be legal only on newly installed points. -/
def New (g p : X → ℝ) (u : X) := 0 < g u ∧ p u = 0

structure Compatible (s : Stage R L n) (p : X → ℝ) (f : X → Colors X n → Fin (2*n+1)) :
    Prop where
  pair : ∀ u y, New s.g p u → New s.g p y → Internal R L u y → ∀ d, f u d ≠ f y d
  old : ∀ u y, New s.g p u → s.g y = 0 → L u = L y → R u y ∨ R y u →
    ∀ d, f u d ≠ s.tables.rule y d
  ext : ∀ u y, New s.g p u → R u y → L u ≠ L y → ∀ d, f u d ≠ d y

/-- Every legal input admits a completion. Prefer a completion satisfying
the requests when one exists. A single representative for each finite
input suffices, since every relevant old rule reads only this input. -/
theorem Requests.block {x v : X} {T A : Finset X} {s : State R L n b}
    (r : Requests R L s.g (Hard b s.g s.M) n x T)
    (G : Graph R L n) {c : Colors X n} (hc : c ∈ s.solutions)
    (p : X → ℝ) (sub : ∀ u, New s.g p u → u ∈ A)
    (comp : ∀ u ∈ A, L u = L v) :
    ∃ (D : Finset X) (f : X → Colors X n → Fin (2*n+1)),
      (∀ z ∈ D, L z ⊂ L v) ∧
      (∀ u d e, (∀ z ∈ D, d z = e z) → f u d = f u e) ∧
      Compatible s.toStage p f ∧
      ∀ u, New s.g p u → ∀ d, (∀ z, L z ⊂ L u → Satisfied R L s.g T c d z) →
        Satisfied R L s.g T c (fun y => f y d) u := by
  let D := A.biUnion fun u => (s.rows u).toFinset.filter fun z => L z ⊂ L v
  have get (u z) (hu : New s.g p u) (pos : 0 < s.M u z) (lt : L z ⊂ L u) : z ∈ D :=
    mem_biUnion.mpr ⟨u,sub u hu,mem_filter.mpr
      ⟨(s.rows u).mem_toFinset.mpr pos, (comp u (sub u hu)) ▸ lt⟩⟩
  let Good (d ψ : Colors X n) :=
    (∀ u, L u ≠ L v → ψ u = d u) ∧
    (∀ u, L u = L v → s.g u = 0 → ψ u = s.tables.rule u d) ∧
    (∀ u y, L u = L v → R u y → ψ u ≠ ψ y)
  let Low (d : Colors X n) := ∀ z, L z ⊂ L v → Satisfied R L s.g T c d z
  have complete (d : Colors X n) : ∃ ψ, Good d ψ ∧
      (Low d → ∀ u, L u = L v → Satisfied R L s.g T c ψ u) := by
    by_cases h : Low d
    · obtain ⟨ψ,e,i,a,w⟩ := r.assign s.cover G.out G.loop G.down hc v d h
      exact ⟨ψ,⟨e,i,a⟩,fun _ => w⟩
    let φ := fun u => if L u = L v then s.tables.rule u d else d u
    obtain ⟨ψ,fix,ok⟩ := component_extension G.out G.loop s.nonneg s.small s.weight v φ (by
      intro u y eu a gu hy
      unfold φ
      rw [if_pos eu]
      by_cases ey : L y = L v
      · rw [if_pos ey]
        exact s.tables.internal u y a (eu.trans ey.symm) gu (hy.resolve_left (not_not.mpr ey)) d
      rw [if_neg ey]
      exact s.tables.external u y a (fun e => ey (e.symm.trans eu)) gu d)
    exact ⟨ψ,⟨fun u e => (fix u (.inl e)).trans (if_neg e),
      fun u e g => (fix u (.inr g)).trans (if_pos e),ok⟩,fun low => (h low).elim⟩
  let view (d : Colors X n) : ↥D → Fin (2*n+1) := fun z => d z
  have rep (a : ↥D → Fin (2*n+1)) : ∃ d, view d = a ∧
      ((∃ e, view e = a ∧ Low e) → Low d) := by
    by_cases h : ∃ e, view e = a ∧ Low e
    · obtain ⟨e,he,l⟩ := h
      exact ⟨e,he,fun _ => l⟩
    exact ⟨fun z => if hz : z ∈ D then a ⟨z,hz⟩ else 0,funext fun z => dif_pos z.prop,
      fun e => (h e).elim⟩
  choose η agree prefer using rep
  choose ψ good wish using complete
  have eq (d : Colors X n) (z) (hz : z ∈ D) : η (view d) z = d z :=
    congrFun (agree (view d)) ⟨z,hz⟩
  have same (u) (hu : New s.g p u) := comp u (sub u hu)
  refine ⟨D,fun u d => ψ (η (view d)) u,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨u,_,m⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp m).2
  · intro u d e a
    dsimp only
    rw [show view d = view e from funext fun z => a z z.prop]
  · exact fun u y hu _ a d => (good _).2.2 u y (same u hu) a.1
  · intro u y hu gy e a d
    have ey := e.symm.trans (same u hu)
    have fix := (good (η (view d))).2.1 y ey gy
    have read := s.cover u y e gy (.inr ⟨hu.1,a⟩) (η (view d)) d
      (fun z h lt => eq d z (get u z hu (s.hard_pos h) lt))
    rw [← read,← fix]
    rcases a with a|a
    · exact (good _).2.2 u y (same u hu) a
    exact Ne.symm ((good _).2.2 y u ey a)
  · intro u y hu a ne d
    have lt := Set.ssubset_iff_subset_ne.mpr ⟨G.down u y a,Ne.symm ne⟩
    have fix := (good (η (view d))).1 y (fun e => ne ((same u hu).trans e.symm))
    exact ((good _).2.2 u y (same u hu) a).trans_eq
      (fix.trans (eq d y (get u y hu (s.pos.trans_le (s.kernel.edge u y a)) lt)))
  · intro u hu d low
    exact wish _ (prefer (view d) ⟨d,rfl,fun z hz => low z (by rw [same u hu]; exact hz)⟩)
      u (same u hu)

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} {n : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}

noncomputable def State.next (s : State R L n b) := (s.a + b)/2

lemma State.lt_next (s : State R L n b) : s.a < s.next := by
  unfold State.next
  linarith only [s.gap]

lemma State.next_lt (s : State R L n b) : s.next < b := by
  unfold State.next
  linarith only [s.gap]

/-- Data that can be specified by finitely many words and a finite truth table. -/
structure Patch (s : State R L n b) (v : X) (A D : Finset X) (K : ℕ)
    (p : X → ℝ) (f : X → Colors X n → Fin (2*n+1)) : Prop where
  anchor : v ∈ A
  comp : ∀ u ∈ A, L u = L v
  below : ∀ z ∈ D, L z ⊂ L v
  ticks : ∀ u ∈ A, ∃ i : ℕ, i ≤ K ∧ p u = s.g u - min (s.g u) (i * (1 / (K : ℝ)))
  outside : ∀ y, y ∉ A → Protected (Internal R L) s.g p y
  weight : Weight (Internal R L) n s.next p
  dep : ∀ u d e, (∀ z ∈ D, d z = e z) → f u d = f u e
  ok : Compatible s.toStage p f

structure Advances (s t : State R L n b) : Prop where
  mono : s.a ≤ t.a
  keep : ∀ u, s.g u = 0 → t.g u = 0 ∧ t.tables.rule u = s.tables.rule u

lemma Advances.trans {s t w : State R L n b} (h : Advances s t) (j : Advances t w) :
    Advances s w := by
  refine ⟨h.mono.trans j.mono,fun u hu => ?_⟩
  obtain ⟨g,e⟩ := h.keep u hu
  exact ⟨(j.keep u g).1, (j.keep u g).2.trans e⟩

lemma Patch.mem {s : State R L n b} {v : X} {A D : Finset X} {K : ℕ}
    {p : X → ℝ} {f : X → Colors X n → Fin (2*n+1)}
    (P : Patch s v A D K p f) {u : X} (hu : New s.g p u) : u ∈ A := by
  by_contra hn
  exact hu.1.ne' ((P.outside u hn).1.symm.trans hu.2)

lemma Patch.successor {s : State R L n b} {v : X} {A D : Finset X} {K : ℕ}
    {p : X → ℝ} {f : X → Colors X n → Fin (2*n+1)}
    (P : Patch s v A D K p f) {u y : X} (hu : New s.g p u) (e : Internal R L u y) :
    y ∈ A := by
  by_contra hn
  exact hu.1.ne' (((P.outside y hn).2 u e).symm.trans hu.2)

/-- The same table and tick instructions can be played at a later stage. -/
theorem Patch.replay {s t : State R L n b} {v : X} {A D : Finset X} {K : ℕ}
    {p : X → ℝ} {f : X → Colors X n → Fin (2*n+1)}
    (P : Patch s v A D K p f) (adv : Advances s t)
    (still : ∀ y ∈ A, Protected (Internal R L) s.g t.g y) :
    ∃ q, Patch t v A D K q f ∧ ∀ u, New t.g q u ↔ New s.g p u := by
  have le : s.next ≤ t.next := by unfold State.next; linarith only [adv.mono]
  let q := fun y => if y ∈ (A : Set X) then p y else t.g y
  obtain ⟨wt,onA,off⟩ := P.weight.replay t.weight le t.lt_next.le (A : Set X)
    P.outside still
  have eq (u) : New t.g q u ↔ New s.g p u := by
    by_cases hu : u ∈ A
    · have e : q u = p u := (onA u hu).1
      rw [New, New, e, (still u hu).1]
    exact iff_of_false (fun h => h.1.ne' ((off u hu).1.symm.trans h.2)) (fun h => hu (P.mem h))
  refine ⟨q,⟨P.anchor,P.comp,P.below,?_,off,wt,P.dep,⟨?_,?_,?_⟩⟩,eq⟩
  · intro u hu
    have e : q u = p u := (onA u hu).1
    rw [e,(still u hu).1]
    exact P.ticks u hu
  · exact fun u y hu hy => P.ok.pair u y ((eq u).mp hu) ((eq y).mp hy)
  · intro u y hu gy same a d
    have nu := (eq u).mp hu
    have e : t.g y = s.g y := by
      rcases a with a|a
      · exact (still y (P.successor nu ⟨a,same⟩)).1
      exact (still u (P.mem nu)).2 y ⟨a,same.symm⟩
    have sy := e.symm.trans gy
    rw [(adv.keep y sy).2]
    exact P.ok.old u y nu sy same a d
  · exact fun u y hu => P.ok.ext u y ((eq u).mp hu)

theorem State.edit (s : State R L n b) (G : Graph R L n) (bh : b ≤ 1) (small : n*b < 1)
    (v : X) (S : Finset X) (hv : v ∈ S) (comp : ∀ u ∈ S, L u = L v) :
    ∃ (A : Finset X) (K : ℕ) (p : X → ℝ), v ∈ A ∧ (∀ u ∈ A, L u = L v) ∧
      (∀ u ∈ A, ∃ i : ℕ, i ≤ K ∧ p u = s.g u - min (s.g u) (i * (1 / (K : ℝ)))) ∧
      (∀ y, y ∉ A → Protected (Internal R L) s.g p y) ∧
      Weight (Internal R L) n s.next p ∧ ∀ u ∈ S, p u = 0 := by
  have oi : OutBound (Internal R L) n := fun u T h => G.out u T fun y hy => (h y hy).1
  obtain ⟨δ,pos,lo⟩ := floor_mass s.pos s.levels s.weight.1
  have small' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left s.next_lt.le (Nat.cast_nonneg n)) small
  obtain ⟨K,_,ed⟩ := Edit.exists_ticks oi s.weight (s.gap.le.trans bh) s.lt_next
    (s.nonneg.trans s.lt_next.le) small' pos
    (fun u hu => by simpa only [mass,if_neg hu.ne'] using lo u) s.hi
  obtain ⟨T,i,sub,inc,cap,off,zero,wt⟩ := ed {u | L u = L v}
    (fun u hu y e => e.2.symm.trans hu) S (fun u hu => comp u hu)
  let A := T ∪ T.biUnion fun u => (G.fin u).toFinset.filter fun y => L y = L v
  let p := fun u => s.g u - Edit.loss s.g (1/K) i u
  have fix (u) (hu : u ∉ T) : p u = s.g u := by
    simp only [p,Edit.loss,off u hu,Nat.cast_zero,zero_mul,min_eq_right (s.weight.1 u),sub_zero]
  refine ⟨A,K,p,mem_union_left _ (inc hv),?_,fun u _ => ⟨i u,cap u,rfl⟩,?_,wt,zero⟩
  · intro u hu
    rcases mem_union.mp hu with h|h
    · exact sub h
    obtain ⟨y,_,m⟩ := mem_biUnion.mp h
    exact (mem_filter.mp m).2
  · intro y hy
    refine ⟨fix y (fun m => hy (mem_union_left _ m)),fun u e => fix u (fun m => ?_)⟩
    exact hy (mem_union_right _ (mem_biUnion.mpr ⟨u,m,mem_filter.mpr
      ⟨(G.fin u).mem_toFinset.mpr e.1,e.2.symm.trans (sub m)⟩⟩))

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X H : Type} {n : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}

/-- The single-move property of Proposition 6.13. -/
structure Menu (s : H → State R L n b) (step : H → ℕ → H) : Prop where
  advances : ∀ h i, Advances (s h) (s (step h i))
  play : ∀ h v A D K p f, Patch (s h) v A D K p f → ∀ F : Finset X, Disjoint A F →
    ∃ i, (∀ u, New (s h).g p u → (s (step h i)).g u = 0 ∧
      (s (step h i)).tables.rule u = f u) ∧
      ∀ y ∈ F, Protected (Internal R L) (s h).g (s (step h i)).g y

def Delivers (g : X → ℝ) (T : Finset X) (c : Colors X n) (t : State R L n b) (u : X) :=
  t.g u = 0 ∧ ∀ d, t.Obeys u d →
    (∀ z, L z ⊂ L u → Satisfied R L g T c d z) → Satisfied R L g T c d u

lemma Delivers.preserve {g : X → ℝ} {T : Finset X} {c : Colors X n} {s t : State R L n b}
    {u : X} (h : Delivers g T c s u) (adv : Advances s t) : Delivers g T c t u := by
  obtain ⟨g0,e⟩ := adv.keep u h.1
  exact ⟨g0,fun d hd => h.2 d fun _ => (hd g0).trans (congrFun e d)⟩

lemma Requests.fixed {x : X} {T : Finset X} {s : State R L n b}
    (r : Requests R L s.g (Hard b s.g s.M) n x T)
    {c : Colors X n} (hc : c ∈ s.solutions) {u : X} (hu : Site R L s.g T u)
    (gu : s.g u = 0) : Delivers s.g T c s u := by
  have tu : u ∈ T := hu.elim id fun ⟨_,hy,e⟩ => r.installed hy e gu
  refine ⟨gu,fun d hd low => ?_⟩
  have eq := (hd gu).trans (r.rule s.cover hc tu rfl gu (.inl rfl) low)
  refine ⟨fun _ => eq,fun y _ a => ?_⟩
  rw [eq]
  exact (Set.mem_iInter.mp hc y).2 u a.2.1

namespace Menu
variable {s : H → State R L n b} {step : H → ℕ → H}
  (m : Menu s step)
include m

theorem chain (h : H) (l : List ℕ) : Advances (s h) (s (l.foldl step h)) := by
  induction l generalizing h with
  | nil => exact ⟨le_rfl,fun _ g => ⟨g,rfl⟩⟩
  | cons i l ih => exact (m.advances h i).trans (ih _)

/-- Work backwards through the finite list of components. Reserve the
last patch before realizing the others. This protects all relevant
predecessors, including those outside the reserved patch. -/
theorem install (G : Graph R L n) (bh : b ≤ 1) (small : n*b < 1)
    (h : H) {x : X} {T : Finset X}
    (r : Requests R L (s h).g (Hard b (s h).g (s h).M) n x T)
    {c : Colors X n} (hc : c ∈ (s h).solutions)
    (U : Finset X) (fresh : ∀ u ∈ U, 0 < (s h).g u)
    (F : Finset X) (avoid : ∀ u ∈ U, ∀ y ∈ F, L u ≠ L y) :
    ∃ l : List ℕ, (∀ u ∈ U, Delivers (s h).g T c (s (l.foldl step h)) u) ∧
      ∀ y ∈ F, Protected (Internal R L) (s h).g (s (l.foldl step h)).g y := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with e|⟨v,hv⟩
    · exact ⟨[],by simp [e],fun _ _ => ⟨rfl,fun _ _ => rfl⟩⟩
    let S := U.filter fun u => L u = L v
    let V := U.filter fun u => L u ≠ L v
    obtain ⟨A,K,p,ha,comp,tick,off,wt,zero⟩ := (s h).edit G bh small v S
      (mem_filter.mpr ⟨hv,rfl⟩) (fun _ hu => (mem_filter.mp hu).2)
    have sub (u) (hu : New (s h).g p u) : u ∈ A := by
      by_contra hn
      exact hu.1.ne' ((off u hn).1.symm.trans hu.2)
    obtain ⟨D,f,low,dep,ok,wish⟩ := r.block G hc p sub comp
    have P : Patch (s h) v A D K p f := ⟨ha,comp,low,tick,off,wt,dep,ok⟩
    have dec : V ⊂ U := ⟨filter_subset _ _,fun inc => (mem_filter.mp (inc hv)).2 rfl⟩
    obtain ⟨l,done,keep⟩ := ih V dec (fun u hu => fresh u (dec.1 hu)) (A ∪ F) (by
      intro u hu y hy
      rcases mem_union.mp hy with a|a
      · exact fun e => (mem_filter.mp hu).2 (e.trans (comp y a))
      exact avoid u (dec.1 hu) y a)
    let j := l.foldl step h
    obtain ⟨q,Q,news⟩ := P.replay (m.chain h l) (fun u hu => keep u (mem_union_left _ hu))
    obtain ⟨i,placed,fixed⟩ := m.play j v A D K q f Q F (disjoint_left.mpr
      fun u a e => avoid v hv u e (comp u a).symm)
    refine ⟨l ++ [i],?_⟩
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    constructor
    · intro u hu
      by_cases e : L u = L v
      · have nu : New (s h).g p u := ⟨fresh u hu,zero u (mem_filter.mpr ⟨hu,e⟩)⟩
        obtain ⟨g0,rule⟩ := placed u ((news u).mpr nu)
        refine ⟨g0,fun d hd lower => ?_⟩
        have ans := wish u nu d lower
        have eq : d u = f u d := (hd g0).trans (congrFun rule d)
        exact ⟨fun a => eq.trans (ans.1 a),fun y ty a => (ans.2 y ty a).trans_eq eq.symm⟩
      exact (done u (mem_filter.mpr ⟨hu,e⟩)).preserve (m.advances j i)
    · intro y hy
      have a := keep y (mem_union_right _ hy)
      have d := fixed y hy
      exact ⟨d.1.trans a.1,fun u e => (d.2 u e).trans (a.2 u e)⟩

theorem decides (G : Graph R L n) (bh : b ≤ 1) (small : n*b < 1) (h : H) (x : X) :
    ∃ (l : List ℕ) (a : Fin (2*n+1)), x ∈ (s (l.foldl step h)).Decided a := by
  obtain ⟨δ,pos,lo⟩ := floor_mass (s h).pos (s h).levels (s h).weight.1
  obtain ⟨fund⟩ := (s h).kernel.funding (s h).weight (s h).nonneg (s h).gap.le bh (s h).hi pos lo
  obtain ⟨T,r⟩ := fund.requests x
  obtain ⟨c,hc⟩ := (solvable G.out G.loop G.down (s h).nonneg (s h).small
    (s h).weight (s h).tables).2
  have fin : {u | Site R L (s h).g T u}.Finite := by
    apply (T.finite_toSet.union (T.finite_toSet.biUnion (fun y _ => G.fin y))).subset
    rintro u (hu|⟨y,hy,a⟩)
    · exact .inl hu
    exact .inr (Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,a.2.1⟩⟩)
  obtain ⟨l,deliver,_⟩ := m.install G bh small h r hc
    (fin.toFinset.filter fun u => 0 < (s h).g u) (fun _ hu => (mem_filter.mp hu).2)
    ∅ (by simp)
  refine ⟨l,c x,r.force fund G.self G.down G.fin _ c (fun u hu => ?_)⟩
  rcases ((s h).weight.1 u).eq_or_lt with g|g
  · exact ((r.fixed hc hu g.symm).preserve (m.chain h l)).2
  exact (deliver u (mem_filter.mpr ⟨fin.mem_toFinset.mpr hu,g⟩)).2

end Menu
end BaireColor


namespace BaireColor
open Finset Filter
open scoped Classical
variable {X : Type} {n : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}

def Arrow (F : Fin n → X → X) (x y : X) := x ≠ y ∧ ∃ i, F i x = y

theorem graph (F : Fin n → X → X) : Graph (Arrow F) (cone F) n := by
  refine ⟨generated_bound F,fun _ h => h.1 rfl,?_,cone_self F,fun u => ?_⟩
  · rintro x _ ⟨_,i,rfl⟩
    exact cone_down F x i
  exact (Set.finite_range (fun i => F i u)).subset fun _ h => h.2

lemma State.locality (s : State R L n b) (y : X) :
    ∃ D : Finset X, ∀ c d, (∀ z ∈ D, c z = d z) → s.tables.rule y c = s.tables.rule y d := by
  by_cases gy : s.g y = 0
  · exact ⟨(s.rows y).toFinset,fun c d h => s.cover y y rfl gy (.inl rfl) c d
      fun z hz _ => h z ((s.rows y).mem_toFinset.mpr (s.hard_pos hz))⟩
  -- The rules at fresh points may be ignored in a decision test.
  exact ⟨∅,fun c d _ => by
    rw [s.blank y gy c,s.blank y gy d]⟩

variable [MeasurableSpace X]

structure BorelState (s : State R L n b) : Prop where
  weight : Measurable s.g
  support : MeasurableSet {p : X × X | 0 < s.M p.1 p.2}
  rule : ∀ d, Measurable d → Measurable fun u => s.tables.rule u d

abbrev History (F : Fin n → X → X) (b : ℝ) :=
  {s : State (Arrow F) (cone F) n b // BorelState s}

lemma arrow_measurable [MeasurableEq X] {F : Fin n → X → X} (hf : ∀ i, Measurable (F i))
    {Y : Type} [MeasurableSpace Y] {u v : Y → X} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {z | Arrow F (u z) (v z)} := by
  simp only [Arrow,Set.ofPred_and,Set.ofPred_exists]
  exact (measurableSet_eq_fun hu hv).compl.inter
    (MeasurableSet.iUnion fun i => measurableSet_eq_fun ((hf i).comp hu) hv)

theorem start [MeasurableEq X] {F : Fin n → X → X} (hf : ∀ i, Measurable (F i))
    (gap : 1 / ((n : ℝ) + 1) < b) (small : n*b < 1) : Nonempty (History F b) := by
  let t := Stage.initial (Arrow F) (cone F) n
  have hb : 0 < b := lt_trans (by positivity) gap
  obtain ⟨M,k,supp⟩ := Kernel.initial (graph F).out (graph F).down hb small
  let s : State (Arrow F) (cone F) n b := {
    toStage := t
    gap := gap
    hi := fun _ => le_rfl
    levels := (Set.finite_singleton (1 : ℝ)).subset (by rintro _ ⟨_,rfl⟩; exact rfl)
    M := M
    kernel := ⟨k.decay,k.down,k.edge,fun _ _ h => h,k.soft⟩
    rows := fun u => ((graph F).fin u).subset fun y h => (supp u y).mp h
    cover := fun _ _ _ h => (one_ne_zero h).elim
    blank := fun _ _ _ => rfl }
  refine ⟨⟨s,measurable_const,?_,fun d _ => measurable_const⟩⟩
  change MeasurableSet {p : X × X | 0 < M p.1 p.2}
  simp only [supp]
  exact arrow_measurable hf measurable_fst measurable_snd

theorem of_menu [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {W : Type} [Countable W] [Nonempty W] (T : W → Y → X) (mt : ∀ w, Measurable (T w))
    {F : Fin n → X → X} (hf : ∀ i, Measurable (F i))
    (gap : 1 / ((n : ℝ) + 1) < b) (bh : b ≤ 1) (small : n*b < 1)
    {step : History F b → ℕ → History F b} (m : Menu Subtype.val step) :
    ∃ d : Colors X n, (∀ x i, x ≠ F i x → d x ≠ d (F i x)) ∧
      BorelCore T d := by
  obtain ⟨h₀⟩ := start hf gap small
  obtain ⟨l,onto⟩ := exists_surjective_nat (List ℕ)
  refine color_of_menu T mt F (cone F) (cone_down F)
    h₀ (fun h i => (l i).foldl step h)
    (fun h => h.val.toStage) (fun h i => (m.chain h (l i)).keep)
    (fun h a => h.val.Decided a) (fun h a => ?_)
    (fun _ _ _ d => Stage.Decided.sound d) (fun h x => ?_)
  · apply Stage.measurable_decided hf h.val.toStage _ h.val.locality
    intro d hd
    have eq := measurableSet_eq_fun hd (h.prop.rule d hd)
    convert (measurableSet_eq_fun h.prop.weight (measurable_const (a := 0))).compl.union eq using 1
    ext u
    exact imp_iff_not_or
  · obtain ⟨w,a,hw⟩ := m.decides (graph F) bh small h x
    obtain ⟨i,rfl⟩ := onto w
    exact ⟨i,a,hw⟩

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X I : Type} {n K d : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}
  {s : State R L n b}

theorem finite_read {q : ℕ} [NeZero q] (D : Finset X) (f : (X → Fin q) → Fin q)
    (dep : ∀ c e, (∀ z ∈ D, c z = e z) → f c = f e) : Continuous f := by
  let view (c : X → Fin q) : ↥D → Fin q := fun z => c z
  have eq : f = (fun w => f (Function.extend (Subtype.val : ↥D → X) w
      (fun _ => 0))) ∘ view := by
    funext c
    apply dep
    intro z hz
    exact (Subtype.val_injective.extend_apply (view c) (fun _ => 0) (⟨z,hz⟩ : ↥D)).symm
  rw [eq]
  exact continuous_of_discreteTopology.comp (continuous_pi fun z => continuous_apply _)

/-- The finite columns include all previous strictly lower jumps out of
the patch, as well as the inputs of the new table. -/
structure Batch (s : State R L n b) (I : Type) (K d : ℕ) where
  v : I → X
  A : I → Finset X
  D : I → Finset X
  p : I → X → ℝ
  f : I → X → Colors X n → Fin (2*n+1)
  valid : ∀ i, Patch s (v i) (A i) (D i) K (p i) (f i)
  disj : ∀ i j u, u ∈ A i → u ∈ A j → i = j
  bound : ∀ i, (D i).card ≤ d
  full : ∀ i u, u ∈ A i → ∀ z, 0 < s.M u z → L z ⊂ L u → z ∈ D i

namespace Batch
variable (B : Batch s I K d)

noncomputable def g (u : X) : ℝ :=
  if h : ∃ i, u ∈ B.A i then B.p h.choose u else s.g u

lemma atPatch (i) (u) (m : u ∈ B.A i) : B.g u = B.p i u := by
  have h : ∃ j, u ∈ B.A j := ⟨i,m⟩
  rw [g,dif_pos h,B.disj _ i u h.choose_spec m]

lemma off (y) (avoid : ∀ i, y ∉ B.A i) : Protected (Internal R L) s.g B.g y := by
  refine ⟨dif_neg (not_exists.mpr avoid),fun u e => ?_⟩
  by_cases h : ∃ i, u ∈ B.A i
  · obtain ⟨i,m⟩ := h
    exact (B.atPatch i u m).trans (((B.valid i).outside y (avoid i)).2 u e)
  exact dif_neg h

lemma weight : Weight (Internal R L) n s.next B.g :=
  s.weight.glue s.lt_next.le (fun i => ↑(B.A i)) B.p (fun i => (B.valid i).weight)
    B.disj (fun i => (B.valid i).outside) B.atPatch (fun y h => (B.off y h).1)

lemma decrease (u) : B.g u ≤ s.g u := by
  by_cases h : ∃ i, u ∈ B.A i
  · obtain ⟨i,m⟩ := h
    obtain ⟨j,_,hj⟩ := (B.valid i).ticks u m
    rw [B.atPatch i u m,hj]
    exact sub_le_self _ (le_min (s.weight.1 u) (by positivity))
  exact (B.off u (not_exists.mp h)).1.le

lemma old {u} (h : s.g u = 0) : B.g u = 0 :=
  le_antisymm ((B.decrease u).trans h.le) (B.weight.1 u)

lemma locate {u} (h : New s.g B.g u) : ∃ i, New s.g (B.p i) u := by
  by_cases a : ∃ i, u ∈ B.A i
  · obtain ⟨i,m⟩ := a
    exact ⟨i,h.1,(B.atPatch i u m).symm.trans h.2⟩
  exact (h.1.ne' ((B.off u (not_exists.mp a)).1.symm.trans h.2)).elim

noncomputable def rule (u : X) :=
  if h : ∃ i, New s.g (B.p i) u then B.f h.choose u else s.tables.rule u

lemma placed (i) (u) (nu : New s.g (B.p i) u) :
    B.g u = 0 ∧ B.rule u = B.f i u := by
  have h : ∃ j, New s.g (B.p j) u := ⟨i,nu⟩
  have m := (B.valid i).mem nu
  refine ⟨(B.atPatch i u m).trans nu.2,?_⟩
  rw [rule,dif_pos h,B.disj _ i u ((B.valid _).mem h.choose_spec) m]

lemma kept (u) (gu : s.g u = 0) : B.rule u = s.tables.rule u :=
  dif_neg (fun ⟨_,e⟩ => e.1.ne' gu)

lemma blank (u) (gu : B.g u ≠ 0) (c) : B.rule u c = 0 := by
  rw [rule,dif_neg (show ¬ ∃ i, New s.g (B.p i) u from fun ⟨i,h⟩ => gu (B.placed i u h).1)]
  exact s.blank u (fun h => gu (B.old h)) c

lemma pair (u y) (e : Internal R L u y) (gu : B.g u = 0) (gy : B.g y = 0)
    (c : Colors X n) : B.rule u c ≠ B.rule y c := by
  rcases (s.weight.1 u).eq_or_lt with hu|hu
  · rw [B.kept u hu.symm]
    rcases (s.weight.1 y).eq_or_lt with hy|hy
    · rw [B.kept y hy.symm]
      exact s.tables.internal u y e.1 e.2 hu.symm hy.symm c
    obtain ⟨i,ny⟩ := B.locate ⟨hy,gy⟩
    rw [(B.placed i y ny).2]
    exact Ne.symm ((B.valid i).ok.old y u ny hu.symm e.2.symm (.inr e.1) c)
  obtain ⟨i,nu⟩ := B.locate ⟨hu,gu⟩
  rw [(B.placed i u nu).2]
  rcases (s.weight.1 y).eq_or_lt with hy|hy
  · rw [B.kept y hy.symm]
    exact (B.valid i).ok.old u y nu hy.symm e.2 (.inl e.1) c
  have ny : New s.g (B.p i) y :=
    ⟨hy,(B.atPatch i y ((B.valid i).successor nu e)).symm.trans gy⟩
  rw [(B.placed i y ny).2]
  exact (B.valid i).ok.pair u y nu ny e c

noncomputable def tables : Tables R L B.g (2*n+1) where
  rule := B.rule
  cont := by
    intro u
    unfold rule
    split
    · next h => exact finite_read (B.D h.choose) _ ((B.valid h.choose).dep u)
    exact s.tables.cont u
  lower := by
    intro u c e a
    unfold rule
    split
    · next h =>
      have P := B.valid h.choose
      apply P.dep
      intro z hz
      exact a z (by rw [P.comp u (P.mem h.choose_spec)]; exact P.below z hz)
    exact s.tables.lower u c e a
  internal := fun u y e eq => B.pair u y ⟨e,eq⟩
  external := by
    intro u y e ne gu c
    rcases (s.weight.1 u).eq_or_lt with h|h
    · rw [B.kept u h.symm]
      exact s.tables.external u y e ne h.symm c
    obtain ⟨i,nu⟩ := B.locate ⟨h,gu⟩
    rw [(B.placed i u nu).2]
    exact (B.valid i).ok.ext u y nu e ne c

end Batch
end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X I : Type} {n K d : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}
  {s : State R L n b}

noncomputable def palette (s : State R L n b) (K : ℕ) : Set ℝ :=
  Set.range s.g ∪ (fun w : ℝ × ℕ => w.1 - min w.1 (w.2 * (1 / (K : ℝ)))) ''
    (Set.range s.g ×ˢ Set.Iic K)

lemma palette_fin (s : State R L n b) (K : ℕ) : (palette s K).Finite :=
  s.levels.union ((s.levels.prod (Set.finite_Iic K)).image _)

lemma palette_floor (s : State R L n b) (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ g : X → ℝ, Set.range g ⊆ palette s K → (∀ u, 0 ≤ g u) → ∀ u, δ ≤ mass b g u := by
  let S := (insert b (palette_fin s K).toFinset).filter (0 < ·)
  have ne : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_insert_self _ _,s.pos⟩⟩
  refine ⟨S.min' ne,(mem_filter.mp (S.min'_mem ne)).2,fun g sub nn u => min'_le _ _ ?_⟩
  unfold mass
  split
  · exact mem_filter.mpr ⟨mem_insert_self _ _,s.pos⟩
  next h => exact mem_filter.mpr ⟨mem_insert_of_mem ((palette_fin s K).mem_toFinset.mpr (sub ⟨u,rfl⟩)),
      lt_of_le_of_ne (nn u) (Ne.symm h)⟩

namespace Batch
variable (B : Batch s I K d)

lemma levels : Set.range B.g ⊆ palette s K := by
  rintro _ ⟨u,rfl⟩
  by_cases h : ∃ i, u ∈ B.A i
  · obtain ⟨i,m⟩ := h
    obtain ⟨j,le,eq⟩ := (B.valid i).ticks u m
    exact .inr ⟨(s.g u,j),⟨⟨u,rfl⟩,le⟩,((B.atPatch i u m).trans eq).symm⟩
  exact .inl ⟨u,(B.off u (not_exists.mp h)).1.symm⟩

/-- Pay for all columns of a patch from the patch and its internal
predecessors. The latter can be infinite, but a row sees at most n+1 patches. -/
def Jump (u z : X) :=
  ∃ i, z ∈ B.D i ∧ ∃ y ∈ B.A i, u = y ∨ Internal R L u y

lemma lower {u z} (h : B.Jump u z) : L z ⊂ L u := by
  obtain ⟨i,m,y,hy,a⟩ := h
  have eq : L u = L y := a.elim (congrArg L) And.right
  rw [eq,(B.valid i).comp y hy]
  exact (B.valid i).below z m

lemma extra {u z} (e : B.g u ≠ s.g u) (pos : 0 < s.M u z) (lt : L z ⊂ L u) :
    B.Jump u z := by
  by_cases h : ∃ i, u ∈ B.A i
  · obtain ⟨i,m⟩ := h
    exact ⟨i,B.full i u m z pos lt,u,m,.inl rfl⟩
  exact (e (B.off u (not_exists.mp h)).1).elim

theorem jump_bound (G : Graph R L n) (u : X) :
    ∃ U : Finset X, U.card ≤ (n+1)*d ∧ ∀ z, B.Jump u z → z ∈ U := by
  let E := insert u (G.fin u).toFinset
  have le : E.card ≤ n+1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (G.out u _ fun y m => (G.fin u).mem_toFinset.mp m) 1)
  let C := fun y => if h : ∃ i, y ∈ B.A i then B.D h.choose else ∅
  refine ⟨E.biUnion C,?_,?_⟩
  · calc
      _ ≤ ∑ y ∈ E, (C y).card := card_biUnion_le
      _ ≤ ∑ _ ∈ E, d := sum_le_sum (fun y _ => by
        dsimp only [C]
        split
        · exact B.bound _
        simp)
      _ = E.card*d := by simp
      _ ≤ _ := Nat.mul_le_mul_right d le
  · rintro z ⟨i,hz,y,hy,a⟩
    have ey : y ∈ E := mem_insert.mpr (a.imp Eq.symm fun e => (G.fin u).mem_toFinset.mpr e.1)
    have h : ∃ j, y ∈ B.A j := ⟨i,hy⟩
    refine mem_biUnion.mpr ⟨y,ey,?_⟩
    simp only [C,dif_pos h,B.disj _ i y h.choose_spec hy]
    exact hz

def Separate (k : ℕ) : Prop :=
  ∀ i j, ∀ z ∈ B.D i, ∀ y ∈ B.A j, ∀ l ≤ k+1, ¬ Walk s.M l z y

lemma walk_end {M : X → X → ℝ} {l : ℕ} {u y v : X}
    (w : Walk M l u y) (a : 0 < M y v) : Walk M (l+1) u v := by
  induction l generalizing u with
  | zero =>
    change u = y at w
    exact ⟨v,w.symm ▸ a,rfl⟩
  | succ l ih =>
    obtain ⟨x,h,t⟩ := w
    exact ⟨x,h,ih t⟩

noncomputable def add (δ : ℝ) (u z : X) : ℝ := if B.Jump u z then 1/δ else 0

theorem separated {k : ℕ} (sep : B.Separate k) (δ : ℝ) : Spaced s.M (B.add δ) k := by
  have get (u z) (h : 0 < B.add δ u z) : B.Jump u z := by
    by_contra e
    simp [add,e] at h
  intro u z w v a c l le path
  obtain ⟨i,hz,_⟩ := get u z a
  obtain ⟨j,_,y,hy,e⟩ := get w v c
  rcases e with rfl|e
  · exact sep i j z hz _ hy l (by omega) path
  exact sep i j z hz y hy (l+1) (by omega)
    (walk_end path (s.pos.trans_le (s.kernel.edge _ _ e.1)))

lemma cost (G : Graph R L n) {δ : ℝ} (pos : 0 < δ) (u) (T : Finset X) :
    ∑ z ∈ T, B.add δ u z ≤ (↑((n+1)*d) : ℝ) * (1/δ) := by
  obtain ⟨U,le,sub⟩ := B.jump_bound G u
  have bound := (card_le_card (show T.filter (B.Jump u) ⊆ U from
    fun z m => sub z (mem_filter.mp m).2)).trans le
  simp only [add,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end Batch
end BaireColor

namespace BaireColor.Batch
open Finset
open scoped Classical
variable {X I : Type} {n K d : ℕ} {R : X → X → Prop} {L : X → Set X} {b : ℝ}
  {s : State R L n b} (B : Batch s I K d)

noncomputable def matrix (δ : ℝ) (u z : X) := s.M u z + B.add δ u z

lemma support {δ : ℝ} (h : 0 < δ) (u z) :
    0 < B.matrix δ u z ↔ 0 < s.M u z ∨ B.Jump u z := by
  unfold matrix add
  by_cases e : B.Jump u z
  · rw [if_pos e]
    exact iff_of_true (add_pos_of_nonneg_of_pos (s.kernel.decay.1 u z) (by positivity)) (.inr e)
  simp [e]

lemma ample {δ : ℝ} (pos : 0 < δ) (lo : ∀ u, δ ≤ mass b B.g u)
    {u z} (a : B.Jump u z) : Hard b B.g (B.matrix δ) u z := by
  have le : 1/δ ≤ B.matrix δ u z := by
    rw [matrix,add,if_pos a]
    exact le_add_of_nonneg_left (s.kernel.decay.1 u z)
  calc
    1 = δ * (1/δ) := (mul_one_div_cancel pos.ne').symm
    _ ≤ _ := mul_le_mul (lo u) le (by positivity) (pos.le.trans (lo u))

lemma paid {δ : ℝ} (pos : 0 < δ) {u z} (eq : B.g u = s.g u) :
    mass b s.g u * s.M u z ≤ mass b B.g u * B.matrix δ u z := by
  have e : mass b B.g u = mass b s.g u := by simp only [mass,eq]
  rw [e]
  apply mul_le_mul_of_nonneg_left
  · exact le_add_of_nonneg_right (by unfold add; split <;> positivity)
  unfold mass
  split
  · exact s.pos.le
  exact s.weight.1 u

lemma kernel {δ : ℝ} (pos : 0 < δ) (lo : ∀ u, δ ≤ mass b B.g u)
    (bh : b ≤ 1) (dec : Decay (B.matrix δ)) (G : Graph R L n) :
    Kernel R L B.g (Hard b B.g (B.matrix δ)) b (B.matrix δ) := by
  refine ⟨dec,fun u z h => ((B.support pos u z).mp h).elim
    (s.kernel.down u z) (fun e => (B.lower e).1),?_,fun _ _ h => h,?_⟩
  · intro u z e
    exact (s.kernel.edge u z e).trans (le_add_of_nonneg_right (by unfold add; split <;> positivity))
  · rintro u z ⟨gu,e,ne⟩
    by_cases eq : B.g u = s.g u
    · exact (s.kernel.soft u z ⟨gu.trans_le (B.decrease u),e,ne⟩).trans (B.paid pos eq)
    exact bh.trans (B.ample pos lo (B.extra eq (s.pos.trans_le (s.kernel.edge u z e))
      (Set.ssubset_iff_subset_ne.mpr ⟨G.down u z e,Ne.symm ne⟩)))

noncomputable def stage (small : n*b < 1) : Stage R L n where
  a := s.next
  nonneg := s.nonneg.trans s.lt_next.le
  small := lt_of_le_of_lt (mul_le_mul_of_nonneg_left s.next_lt.le (Nat.cast_nonneg n)) small
  g := B.g
  weight := B.weight
  tables := B.tables

lemma covers {δ : ℝ} (pos : 0 < δ) (lo : ∀ u, δ ≤ mass b B.g u) (small : n*b < 1) :
    Covers (B.stage small) (Hard b B.g (B.matrix δ)) := by
  intro u y e gy adj c f agree
  change B.rule y c = B.rule y f
  rcases (s.weight.1 y).eq_or_lt with sy|sy
  · rw [B.kept y sy.symm]
    apply s.cover u y e sy.symm (adj.imp_right (fun h =>
      ⟨lt_of_lt_of_le h.1 (B.decrease u),h.2⟩))
    intro z hz lt
    apply agree z _ lt
    by_cases eq : B.g u = s.g u
    · exact le_trans hz (B.paid pos eq)
    exact B.ample pos lo (B.extra eq (s.hard_pos hz) lt)
  obtain ⟨i,ny⟩ := B.locate ⟨sy,gy⟩
  have P := B.valid i
  rw [(B.placed i y ny).2]
  apply P.dep
  intro z m
  have jump : B.Jump u z := by
    rcases adj with rfl|⟨_,a|a⟩
    · exact ⟨i,m,_,P.mem ny,.inl rfl⟩
    · exact ⟨i,m,y,P.mem ny,.inr ⟨a,e⟩⟩
    exact ⟨i,m,u,P.successor ny ⟨a,e.symm⟩,.inl rfl⟩
  exact agree z (B.ample pos lo jump) (B.lower jump)

/-- Uniform spacing suffices for any family, including the empty one. -/
theorem advance (s : State R L n b) (G : Graph R L n) (bh : b ≤ 1) (small : n*b < 1)
    (K d : ℕ) : ∃ k : ℕ, ∀ {I : Type} (B : Batch s I K d), B.Separate k →
      ∃ t : State R L n b, Advances s t ∧ t.g = B.g ∧ t.tables.rule = B.rule ∧
        ∀ u z, 0 < t.M u z ↔ 0 < s.M u z ∨ B.Jump u z := by
  obtain ⟨δ,pos,lo⟩ := palette_floor s K
  obtain ⟨k,stable⟩ := s.kernel.decay.perturb ((↑((n+1)*d) : ℝ) * (1/δ))
  refine ⟨k,fun {I} B sep => ?_⟩
  have floor := lo B.g B.levels B.weight.1
  have dec := stable (B.add δ) (fun u y => by unfold add; split <;> positivity)
    (B.cost G pos) (B.separated sep δ)
  have rows (u) : {z | 0 < B.matrix δ u z}.Finite := by
    obtain ⟨U,_,sub⟩ := B.jump_bound G u
    apply ((s.rows u).union U.finite_toSet).subset
    intro z hz
    exact ((B.support pos u z).mp hz).imp_right (sub z)
  let t : State R L n b := {
    toStage := B.stage small
    gap := s.next_lt
    hi := fun u => (B.decrease u).trans (s.hi u)
    levels := (palette_fin s K).subset B.levels
    M := B.matrix δ
    kernel := B.kernel pos floor bh dec G
    rows := rows
    cover := B.covers pos floor small
    blank := B.blank }
  exact ⟨t,⟨s.lt_next.le,fun u hu => ⟨B.old hu,B.kept u hu⟩⟩,rfl,rfl,B.support pos⟩

end BaireColor.Batch

namespace BaireColor
open Finset
open scoped Classical
abbrev Test {Y : Type} [MeasurableSpace Y] (P : Y → Prop) := MeasurableSet {v | P v}

namespace Test
variable {Y : Type} [MeasurableSpace Y] {P Q : Y → Prop}

lemma both (hp : Test P) (hq : Test Q) : Test (fun v => P v ∧ Q v) := hp.inter hq
lemma either (hp : Test P) (hq : Test Q) : Test (fun v => P v ∨ Q v) := hp.union hq
lemma neg (hp : Test P) : Test (fun v => ¬ P v) := hp.compl
lemma imp (hp : Test P) (hq : Test Q) : Test (fun v => P v → Q v) := MeasurableSet.imp hp hq
lemma const (p : Prop) : Test (fun _ : Y => p) := measurableSet_setOfPred.mpr measurable_const
lemma all {I : Type} [Countable I] {P : Y → I → Prop} (h : ∀ i, Test fun v => P v i) :
    Test (fun v => ∀ i, P v i) := by
  unfold Test
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
lemma ex {I : Type} [Countable I] {P : Y → I → Prop} (h : ∀ i, Test fun v => P v i) :
    Test (fun v => ∃ i, P v i) := by
  unfold Test
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h
lemma iff (h : ∀ v, P v ↔ Q v) (hq : Test Q) : Test P :=
  (show P = Q from funext fun v => propext (h v)) ▸ hq
end Test

variable {X Y : Type} {n : ℕ} {F : Fin n → X → X}

lemma words (F : Fin n → X → X) (v : X) (S : Finset X) (sub : (↑S : Set X) ⊆ cone F v) :
    ∃ W : Finset (List (Fin n)), W.image (fun w => follow F w v) = S ∧
      Set.InjOn (fun w => follow F w v) ↑W := by
  choose f hf using fun x : ↥S => sub x.prop
  let W := univ.image f
  have pre (w) (h : w ∈ W) : ∃ x, f x = w := by
    obtain ⟨x,_,e⟩ := mem_image.mp h
    exact ⟨x,e⟩
  refine ⟨W,Finset.ext fun x => ⟨fun h => ?_,fun h => ?_⟩,?_⟩
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨u,rfl⟩ := pre _ hw
    simpa only [show follow F (f u) v = u from hf u] using u.prop
  · exact mem_image.mpr ⟨_,mem_image_of_mem f (mem_univ (⟨x,h⟩ : ↥S)),hf _⟩
  · intro a ha b hb eq
    obtain ⟨u,rfl⟩ := pre a ha
    obtain ⟨w,rfl⟩ := pre b hb
    exact congrArg f (Subtype.ext (((hf u).symm.trans eq).trans (hf w)))

variable [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Y]
  (hf : ∀ i, Measurable (F i))
include hf

omit [MeasurableEq X] in
theorem Test.over {P : Y → X → Prop} {u : Y → X} (hu : Measurable u)
    (h : ∀ y : Y → X, Measurable y → Test (fun v => P v (y v))) :
    Test (fun v => ∀ z ∈ cone F (u v), P v z) := by
  refine Test.iff (Q := fun v => ∀ w, P v (follow F w (u v))) (fun v => ?_)
    (Test.all fun w => h _ ((follow_measurable hf w).comp hu))
  exact ⟨fun a w => a _ ⟨w,rfl⟩,by rintro a _ ⟨w,rfl⟩; exact a w⟩

omit [MeasurableEq X] in
lemma Test.reach {P : Y → X → Prop} {u : Y → X} (hu : Measurable u)
    (h : ∀ y : Y → X, Measurable y → Test (fun v => P v (y v))) :
    Test (fun v => ∃ z ∈ cone F (u v), P v z) := by
  refine Test.iff (Q := fun v => ∃ w, P v (follow F w (u v))) (fun v => ?_)
    (Test.ex fun w => h _ ((follow_measurable hf w).comp hu))
  exact ⟨by rintro ⟨_,⟨w,rfl⟩,a⟩; exact ⟨w,a⟩,
    by rintro ⟨w,a⟩; exact ⟨_,⟨w,rfl⟩,a⟩⟩

lemma Test.internal {u y : Y → X} (hu : Measurable u) (hy : Measurable y) :
    Test fun v => Internal (Arrow F) (cone F) (u v) (y v) :=
  Test.both (arrow_measurable hf hu hy) (component_measurable hf hu hy)

lemma Test.strict {u y : Y → X} (hu : Measurable u) (hy : Measurable y) :
    Test fun v => cone F (y v) ⊂ cone F (u v) := by
  refine Test.iff (Q := fun v => y v ∈ cone F (u v) ∧ cone F (y v) ≠ cone F (u v)) (fun v =>
    ⟨fun h => ⟨h.1 (cone_self F _),h.ne⟩, fun h =>
      Set.ssubset_iff_subset_ne.mpr ⟨cone_subset F h.1,h.2⟩⟩) ?_
  exact Test.both (cone_measurable hf hu hy) (Test.neg (component_measurable hf hy hu))

def Row (R : X → X → Prop) (n : ℕ) (a : ℝ) (p : X → ℝ) (y : X) :=
  ∀ T : Finset X, T.card ≤ n+1 → (∀ u ∈ T, R u y) →
    p y ≤ a * ((∑ u ∈ T, p u) + ((n+1-T.card : ℕ) : ℝ))

/-- All internal predecessors are accessible by words. Distinctness of
the images matters here because the sum uses vertices, not words. -/
theorem Test.row {p : Y → X → ℝ} (mp : ∀ u : Y → X, Measurable u →
    Measurable fun v => p v (u v)) (a : ℝ) {y : Y → X} (hy : Measurable y) :
    Test fun v => Row (Internal (Arrow F) (cone F)) n a (p v) (y v) := by
  let f := fun v w => follow F w (y v)
  have mf (w) : Measurable (fun v => f v w) := (follow_measurable hf w).comp hy
  let Q := fun v => ∀ W : Finset (List (Fin n)), W.card ≤ n+1 → Set.InjOn (f v) ↑W →
    (∀ w ∈ W, Internal (Arrow F) (cone F) (f v w) (y v)) →
      p v (y v) ≤ a * ((∑ w ∈ W, p v (f v w)) + ((n+1-W.card : ℕ) : ℝ))
  apply Test.iff (Q := Q)
  · intro v
    constructor
    · intro r W le inj edges
      have e := r (W.image (f v)) (by rw [card_image_of_injOn inj]; exact le) (by
        intro u m
        obtain ⟨w,hw,rfl⟩ := mem_image.mp m
        exact edges w hw)
      rw [sum_image inj,card_image_of_injOn inj] at e
      exact e
    intro q T le edges
    obtain ⟨W,eq,inj⟩ := words F (y v) T (fun u hu =>
      ((same_cone F _ _).mp (edges u hu).2).1)
    subst T
    rw [sum_image inj,card_image_of_injOn inj]
    rw [card_image_of_injOn inj] at le
    exact q W le inj fun w hw => edges _ (mem_image_of_mem _ hw)
  unfold Q
  apply Test.all
  intro W
  refine Test.imp (Test.const _) (Test.imp ?_ (Test.imp ?_ ?_))
  · unfold Set.InjOn
    exact Test.all fun i => Test.imp (Test.const _) (Test.all fun j =>
      Test.imp (Test.const _) (Test.imp (measurableSet_eq_fun (mf i) (mf j)) (Test.const _)))
  · exact Test.all fun i => Test.imp (Test.const _) (Test.internal hf (mf i) hy)
  exact measurableSet_le (mp y hy) (measurable_const.mul
    ((W.measurable_fun_sum (fun w _ => mp _ (mf w))).add measurable_const))

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} [MeasurableSpace X] {n K : ℕ} {F : Fin n → X → X} {b : ℝ}
  {s : State (Arrow F) (cone F) n b}

/-- A Borel family of candidate patches, one at each possible anchor. -/
structure Trial (s : State (Arrow F) (cone F) n b) (K : ℕ) where
  A : X → Finset X
  D : X → Finset X
  p : X → X → ℝ
  f : X → X → Colors X n → Fin (2*n+1)
  subA : ∀ v, (↑(A v) : Set X) ⊆ cone F v
  subD : ∀ v, (↑(D v) : Set X) ⊆ cone F v
  ticks : ∀ v u, u ∈ A v → ∃ i : ℕ, i ≤ K ∧ p v u = s.g u - min (s.g u) (i * (1/(K : ℝ)))
  off : ∀ v u, u ∉ A v → p v u = s.g u
  dep : ∀ v u c e, (∀ z ∈ D v, c z = e z) → f v u c = f v u e
  ma : ∀ u : X → X, Measurable u → Test fun v => u v ∈ A v
  md : ∀ u : X → X, Measurable u → Test fun v => u v ∈ D v
  pairA : Test fun w : X × X => w.2 ∈ A w.1
  pairD : Test fun w : X × X => w.2 ∈ D w.1
  mp : Measurable fun w : X × X => p w.1 w.2
  mf : ∀ c, Measurable c → Measurable fun w : X × X => f w.1 w.2 c

namespace Trial
variable (t : Trial s K)

lemma inside {v u} (h : New s.g (t.p v) u) : u ∈ t.A v := by
  by_contra hn
  exact h.1.ne' ((t.off v u hn).symm.trans h.2)

def Checks (v : X) (c : Colors X n) (u y : X) :=
  New s.g (t.p v) u →
    (New s.g (t.p v) y → Internal (Arrow F) (cone F) u y → t.f v u c ≠ t.f v y c) ∧
    (s.g y = 0 → cone F u = cone F y → Arrow F u y ∨ Arrow F y u →
      t.f v u c ≠ s.tables.rule y c) ∧
    (Arrow F u y → cone F u ≠ cone F y → t.f v u c ≠ c y)

theorem compatible (v : X) (c : ℕ → Colors X n)
    (rich : ∀ d : Colors X n, ∀ S : Finset X, ∃ i, ∀ z ∈ S, c i z = d z) :
    Compatible s.toStage (t.p v) (t.f v) ↔
      ∀ u ∈ cone F v, ∀ y ∈ cone F u, ∀ i, t.Checks v (c i) u y := by
  refine ⟨fun h u _ y _ i a => ⟨fun m e => h.pair u y a m e _,
    fun g eq e => h.old u y a g eq e _,fun e ne => h.ext u y a e ne _⟩,fun check => ?_⟩
  have all (u y) (nu : New s.g (t.p v) u) (hy : y ∈ cone F u) (d : Colors X n) :
      t.Checks v d u y := by
    obtain ⟨D,read⟩ := s.locality y
    obtain ⟨i,e⟩ := rich d (insert y (D ∪ t.D v))
    have eq (w) := t.dep v w (c i) d fun z hz =>
      e z (mem_insert_of_mem (mem_union_right _ hz))
    have old := read (c i) d fun z hz => e z (mem_insert_of_mem (mem_union_left _ hz))
    have a := check u (t.subA v (t.inside nu)) y hy i nu
    unfold Checks
    rw [← eq u,← eq y,← old,← e y (mem_insert_self _ _)]
    exact fun _ => a
  exact ⟨fun u y a m e d => (all u y a (((same_cone F _ _).mp e.2).2) d a).1 m e,
    fun u y a g eq e d => (all u y a (((same_cone F _ _).mp eq).2) d a).2.1 g eq e,
    fun u y a e ne d => (all u y a ((graph F).down _ _ e (cone_self F _)) d a).2.2 e ne⟩

def Valid (v : X) := Patch s v (t.A v) (t.D v) K (t.p v) (t.f v) ∧
  ∀ u ∈ t.A v, ∀ z, 0 < s.M u z → cone F z ⊂ cone F u → z ∈ t.D v

theorem criterion (v : X) : t.Valid v ↔
    (v ∈ t.A v) ∧
    (∀ z ∈ cone F v, z ∈ t.D v → cone F z ⊂ cone F v) ∧
    (∀ u ∈ cone F v, u ∈ t.A v →
      cone F u = cone F v ∧ 0 ≤ t.p v u ∧
      Row (Internal (Arrow F) (cone F)) n s.next (t.p v) u ∧
      (∀ y ∈ cone F u, Internal (Arrow F) (cone F) u y → y ∉ t.A v → t.p v u = s.g u) ∧
      (∀ z ∈ cone F u, 0 < s.M u z → cone F z ⊂ cone F u → z ∈ t.D v)) ∧
    Compatible s.toStage (t.p v) (t.f v) := by
  constructor
  · rintro ⟨P,full⟩
    exact ⟨P.anchor,fun z _ => P.below z,fun u _ m =>
      ⟨P.comp u m,P.weight.1 u,P.weight.2 u,fun y _ e a => (P.outside y a).2 u e,
        fun z _ => full u m z⟩,P.ok⟩
  rintro ⟨a,below,all,ok⟩
  have get (u) (m : u ∈ t.A v) := all u (t.subA v m) m
  have off (y) (hy : y ∉ t.A v) : Protected (Internal (Arrow F) (cone F)) s.g (t.p v) y := by
    refine ⟨t.off v y hy,fun u e => ?_⟩
    by_cases m : u ∈ t.A v
    · exact (get u m).2.2.2.1 y (((same_cone F _ _).mp e.2).2) e hy
    exact t.off v u m
  have row (u) : 0 ≤ t.p v u ∧ Row (Internal (Arrow F) (cone F)) n s.next (t.p v) u := by
    by_cases m : u ∈ t.A v
    · exact ⟨(get u m).2.1,(get u m).2.2.1⟩
    exact s.weight.localize s.lt_next.le u (off u m)
  exact ⟨⟨a,fun u m => (get u m).1,fun z m => below z (t.subD v m) m,
    t.ticks v,off,⟨fun u => (row u).1,fun u => (row u).2⟩,t.dep v,ok⟩,
    fun u m z pos lt => (get u m).2.2.2.2 z (lt.1 (cone_self F _)) pos lt⟩

end Trial
end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {n K : ℕ} {F : Fin n → X → X} {b : ℝ} {s : State (Arrow F) (cone F) n b}

theorem Trial.valid_meas (t : Trial s K) (hf : ∀ i, Measurable (F i)) (B : BorelState s) :
    Test t.Valid := by
  obtain ⟨c,mc,rich⟩ := interpolators X (Fin (2*n+1))
  have mp (u : X → X) (hu : Measurable u) : Measurable (fun v => t.p v (u v)) :=
    t.mp.comp (measurable_id.prodMk hu)
  have fresh (u : X → X) (hu : Measurable u) : Test fun v => New s.g (t.p v) (u v) :=
    Test.both (measurableSet_lt measurable_const (B.weight.comp hu))
      (measurableSet_eq_fun (mp u hu) measurable_const)
  apply Test.iff t.criterion
  refine Test.both (t.ma id measurable_id) (Test.both ?_ (Test.both ?_ ?_))
  · exact Test.over hf measurable_id fun z hz =>
      Test.imp (t.md z hz) (Test.strict hf measurable_id hz)
  · apply Test.over hf measurable_id
    intro u hu
    refine Test.imp (t.ma u hu) (Test.both (component_measurable hf hu measurable_id)
      (Test.both (measurableSet_le measurable_const (mp u hu))
        (Test.both (Test.row hf mp _ hu) (Test.both ?_ ?_))))
    · exact Test.over hf hu fun y hy => Test.imp (Test.internal hf hu hy)
        (Test.imp (Test.neg (t.ma y hy)) (measurableSet_eq_fun (mp u hu) (B.weight.comp hu)))
    exact Test.over hf hu fun z hz => Test.imp (B.support.preimage (hu.prodMk hz))
      (Test.imp (Test.strict hf hu hz) (t.md z hz))
  apply Test.iff (fun v => t.compatible v c rich)
  apply Test.over hf measurable_id
  intro u hu
  apply Test.over hf hu
  intro y hy
  apply Test.all
  intro i
  have a := (t.mf _ (mc i)).comp (measurable_id.prodMk hu)
  have e := component_measurable hf hu hy
  have rel := arrow_measurable hf hu hy
  unfold Trial.Checks
  refine Test.imp (fresh u hu) (Test.both ?_ (Test.both ?_ ?_))
  · exact Test.imp (fresh y hy) (Test.imp (Test.internal hf hu hy)
      (Test.neg (measurableSet_eq_fun a ((t.mf _ (mc i)).comp (measurable_id.prodMk hy)))))
  · exact Test.imp (measurableSet_eq_fun (B.weight.comp hy) measurable_const)
      (Test.imp e (Test.imp (Test.either rel (arrow_measurable hf hy hu))
        (Test.neg (measurableSet_eq_fun a ((B.rule _ (mc i)).comp hy)))))
  exact Test.imp rel (Test.imp (Test.neg e)
    (Test.neg (measurableSet_eq_fun a ((mc i).comp hy))))

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} {n K : ℕ} {F : Fin n → X → X} {b : ℝ}
  {s : State (Arrow F) (cone F) n b}

lemma State.walk_down (s : State (Arrow F) (cone F) n b) {l : ℕ} {u y : X}
    (h : Walk s.M l u y) : cone F y ⊆ cone F u := by
  induction l generalizing u with
  | zero => exact le_of_eq (congrArg (cone F) (show u = y from h).symm)
  | succ l ih =>
    obtain ⟨z,e,w⟩ := h
    exact (ih w).trans (s.kernel.down u z e)

lemma State.walk_fin (s : State (Arrow F) (cone F) n b) (l : ℕ) (u : X) :
    {z | Walk s.M l u z}.Finite := by
  induction l generalizing u with
  | zero => exact (Set.finite_singleton u).subset fun z h => (show u = z from h).symm
  | succ l ih =>
    apply ((s.rows u).biUnion (fun y _ => ih y)).subset
    rintro z ⟨y,e,w⟩
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨e,w⟩⟩

lemma walk_meas [MeasurableSpace X] [MeasurableEq X]
    (hf : ∀ i, Measurable (F i)) (B : BorelState s) (l : ℕ) {u y : X → X}
    (hu : Measurable u) (hy : Measurable y) : Test fun v => Walk s.M l (u v) (y v) := by
  induction l generalizing u with
  | zero => exact measurableSet_eq_fun hu hy
  | succ l ih =>
    apply Test.iff (Q := fun v => ∃ z ∈ cone F (u v), 0 < s.M (u v) z ∧ Walk s.M l z (y v))
    · intro v
      exact ⟨fun ⟨z,h,w⟩ => ⟨z,s.kernel.down _ _ h (cone_self F z),h,w⟩,
        fun ⟨z,_,h,w⟩ => ⟨z,h,w⟩⟩
    exact Test.reach hf hu fun z hz => Test.both (B.support.preimage (hu.prodMk hz)) (ih hz)

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} [MeasurableSpace X] {n K d : ℕ} {F : Fin n → X → X} {b : ℝ}
  {s : State (Arrow F) (cone F) n b}

structure Paint (X : Type) [MeasurableSpace X] where
  owner : X → X
  onSet : Set X
  mo : Measurable owner
  ms : MeasurableSet onSet

theorem paints [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (hf : ∀ i, Measurable (F i)) :
    ∃ p : ℕ → Paint X, ∀ v (A : Finset X), (∀ y ∈ A, v ∈ cone F y) →
      ∀ E : Set X, E.Finite → (∀ y ∈ A, y ∉ E) → ∃ i,
        (∀ y ∈ A, y ∈ (p i).onSet ∧ (p i).owner y = v) ∧ ∀ z ∈ E, z ∉ (p i).onSet := by
  obtain ⟨word,onto⟩ := exists_surjective_nat (List (Fin n))
  obtain ⟨a,ma,rich⟩ := interpolators X ℕ
  let owner := fun i y => follow F (word (a i y - 1)) y
  have mo (i) : Measurable (owner i) := by
    have m : Measurable (fun w : X × ℕ => follow F (word (w.2 - 1)) w.1) :=
      measurable_from_prod_countable_left (fun i => follow_measurable hf (word (i - 1)))
    exact m.comp (measurable_id.prodMk (ma i))
  refine ⟨fun i => ⟨owner i,{y | a i y ≠ 0},mo i,
    (measurableSet_eq_fun (ma i) measurable_const).compl⟩,fun v A sub E fin disj => ?_⟩
  have code (y) (m : y ∈ A) : ∃ j, follow F (word j) y = v := by
    obtain ⟨w,e⟩ := sub y m
    obtain ⟨j,rfl⟩ := onto w
    exact ⟨j,e⟩
  let tag := fun y => if h : y ∈ A then (code y h).choose + 1 else 0
  obtain ⟨i,eq⟩ := rich tag (A ∪ fin.toFinset)
  refine ⟨i,fun y m => ?_,fun z hz => ?_⟩
  · change a i y ≠ 0 ∧ owner i y = v
    have e : a i y = (code y m).choose + 1 := (eq y (mem_union_left _ m)).trans (dif_pos m)
    simp only [owner,e,Nat.add_sub_cancel,Nat.succ_ne_zero,ne_eq,not_false_eq_true,true_and]
    exact (code y m).choose_spec
  · exact fun ne => ne ((eq z (mem_union_right _ (fin.mem_toFinset.mpr hz))).trans
      (dif_neg (fun m => disj z m hz)))

namespace Trial
variable (t : Trial s K) (p : Paint X) (k : ℕ)

def Accept (v : X) := t.Valid v ∧
  (∀ u ∈ t.A v, u ∈ p.onSet ∧ p.owner u = v) ∧
  ∀ z ∈ t.D v, ∀ l ≤ k+1, ∀ y, Walk s.M l z y → y ∉ p.onSet

theorem select (t : Trial s K) (k : ℕ)
    (p : ℕ → Paint X) (rich : ∀ v (A : Finset X), (∀ y ∈ A, v ∈ cone F y) →
      ∀ E : Set X, E.Finite → (∀ y ∈ A, y ∉ E) → ∃ i,
        (∀ y ∈ A, y ∈ (p i).onSet ∧ (p i).owner y = v) ∧ ∀ z ∈ E, z ∉ (p i).onSet)
    (v : X) (h : t.Valid v) (Z : Finset X) (disj : Disjoint (t.A v) Z) :
    ∃ i, t.Accept (p i) k v ∧ ∀ y ∈ Z, y ∉ (p i).onSet := by
  let E := (↑Z : Set X) ∪ ⋃ z ∈ t.D v, ⋃ l ∈ Iic (k+1), {y | Walk s.M l z y}
  have fin : E.Finite := Z.finite_toSet.union ((t.D v).finite_toSet.biUnion
    fun z _ => (Iic (k+1)).finite_toSet.biUnion (fun l _ => s.walk_fin l z))
  have same (y) (m : y ∈ t.A v) : v ∈ cone F y :=
    ((same_cone F y v).mp (h.1.comp y m)).2
  obtain ⟨i,a,reject⟩ := rich v _ same E fin (by
    intro y m e
    rcases e with e|e
    · exact disjoint_left.mp disj m e
    obtain ⟨z,e⟩ := Set.mem_iUnion.mp e
    obtain ⟨hz,e⟩ := Set.mem_iUnion.mp e
    obtain ⟨l,e⟩ := Set.mem_iUnion.mp e
    obtain ⟨_,w⟩ := Set.mem_iUnion.mp e
    exact (h.1.below z hz).2 ((cone_subset F (same y m)).trans (s.walk_down w)))
  refine ⟨i,⟨h,a,fun z hz l le y w => reject y (.inr ?_)⟩,fun y m => reject y (.inl m)⟩
  exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,Set.mem_iUnion.mpr
    ⟨l,Set.mem_iUnion.mpr ⟨mem_Iic.mpr le,w⟩⟩⟩⟩

theorem accept_meas [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (hf : ∀ i, Measurable (F i)) (B : BorelState s) :
    Test (t.Accept p k) := by
  apply Test.iff (Q := fun v => t.Valid v ∧
    (∀ u ∈ cone F v, u ∈ t.A v → u ∈ p.onSet ∧ p.owner u = v) ∧
    ∀ z ∈ cone F v, z ∈ t.D v → ∀ l : ℕ, l ≤ k+1 →
      ∀ y ∈ cone F z, Walk s.M l z y → y ∉ p.onSet)
  · intro v
    exact ⟨fun ⟨h,a,r⟩ => ⟨h,fun u _ => a u,fun z _ m l le y _ => r z m l le y⟩,
      fun ⟨h,a,r⟩ => ⟨h,fun u m => a u (t.subA v m) m,fun z m l le y w =>
        r z (t.subD v m) m l le y (s.walk_down w (cone_self F y)) w⟩⟩
  refine Test.both (t.valid_meas hf B) (Test.both ?_ ?_)
  · exact Test.over hf measurable_id fun u hu => Test.imp (t.ma u hu)
      (Test.both (p.ms.preimage hu) (measurableSet_eq_fun (p.mo.comp hu) measurable_id))
  exact Test.over hf measurable_id fun z hz => Test.imp (t.md z hz)
    (Test.all fun l => Test.imp (Test.const _) (Test.over hf hz fun y hy =>
      Test.imp (walk_meas hf B l hz hy) (Test.neg (p.ms.preimage hy))))

def batch (bound : ∀ v, (t.D v).card ≤ d) :
    Batch s ↥{v | t.Accept p k v} K d where
  v := Subtype.val
  A i := t.A i.val
  D i := t.D i.val
  p i := t.p i.val
  f i := t.f i.val
  valid i := i.prop.1.1
  disj := fun i j u a e => Subtype.ext (((i.prop.2.1 u a).2).symm.trans (j.prop.2.1 u e).2)
  bound i := bound i.val
  full i := i.prop.1.2

lemma spaced (bound : ∀ v, (t.D v).card ≤ d) : (t.batch p k bound).Separate k :=
  fun i j z hz y hy l le w => i.prop.2.2 z hz l le y w (j.prop.2.1 y hy).1

end Trial
end BaireColor

namespace BaireColor.Trial
open Finset
open scoped Classical
variable {X : Type} [MeasurableSpace X] {n K d : ℕ} {F : Fin n → X → X} {b : ℝ}
  {s : State (Arrow F) (cone F) n b} (t : Trial s K) (p : Paint X) (k : ℕ)
  (bound : ∀ v, (t.D v).card ≤ d)

def Hit (y : X) := t.Accept p k (p.owner y) ∧ y ∈ t.A (p.owner y)

lemma miss {y : X} (no : ¬ t.Hit p k y) (i : ↥{v | t.Accept p k v}) : y ∉ t.A i.val := by
  intro m
  apply no
  unfold Hit
  rw [(i.prop.2.1 y m).2]
  exact ⟨i.prop,m⟩

lemma jump_iff (u z : X) : (t.batch p k bound).Jump u z ↔
    ∃ y ∈ cone F u, (u = y ∨ Internal (Arrow F) (cone F) u y) ∧
      t.Hit p k y ∧ z ∈ t.D (p.owner y) := by
  constructor
  · rintro ⟨i,m,y,hy,e⟩
    have eq : cone F u = cone F y := e.elim (congrArg _) And.right
    refine ⟨y,((same_cone F _ _).mp eq).2,e,?_⟩
    unfold Hit
    rw [(i.prop.2.1 y hy).2]
    exact ⟨⟨i.prop,hy⟩,m⟩
  rintro ⟨y,_,e,⟨h,hy⟩,m⟩
  exact ⟨⟨_,h⟩,m,y,hy,e⟩

lemma weight_eq (y : X) : (t.batch p k bound).g y =
    if t.Hit p k y then t.p (p.owner y) y else s.g y := by
  split
  · next h => exact (t.batch p k bound).atPatch ⟨_,h.1⟩ y h.2
  next h => exact ((t.batch p k bound).off y (t.miss p k h)).1

lemma rule_eq (y : X) : (t.batch p k bound).rule y =
    if New s.g (t.batch p k bound).g y then t.f (p.owner y) y else s.tables.rule y := by
  split
  · next h =>
      obtain ⟨i,nu⟩ := (t.batch p k bound).locate h
      rw [(i.prop.2.1 y (((t.batch p k bound).valid i).mem nu)).2]
      exact ((t.batch p k bound).placed i y nu).2
  next h =>
    exact dif_neg fun ⟨i,nu⟩ => h ⟨nu.1,((t.batch p k bound).placed i y nu).1⟩

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

lemma borel (hf : ∀ i, Measurable (F i)) (B : BorelState s)
    (w : State (Arrow F) (cone F) n b)
    (wg : w.g = (t.batch p k bound).g)
    (wr : w.tables.rule = (t.batch p k bound).rule)
    (wm : ∀ u z, 0 < w.M u z ↔ 0 < s.M u z ∨ (t.batch p k bound).Jump u z) :
    BorelState w := by
  have hit : Test (t.Hit p k) := Test.both ((t.accept_meas p k hf B).preimage p.mo)
    (t.pairA.preimage (p.mo.prodMk measurable_id))
  have mg : Measurable (t.batch p k bound).g := by
    rw [funext (t.weight_eq p k bound)]
    exact Measurable.ite hit (t.mp.comp (p.mo.prodMk measurable_id)) B.weight
  refine ⟨wg.symm ▸ mg,?_,fun c mc => ?_⟩
  · simp only [wm,t.jump_iff p k bound]
    apply Test.either B.support
    apply Test.reach hf measurable_fst
    intro y hy
    exact Test.both (Test.either (measurableSet_eq_fun measurable_fst hy)
      (Test.internal hf measurable_fst hy))
      (Test.both (hit.preimage hy) (t.pairD.preimage ((p.mo.comp hy).prodMk measurable_snd)))
  · rw [wr]
    have fresh : Test (New s.g (t.batch p k bound).g) :=
      Test.both (measurableSet_lt measurable_const B.weight)
        (measurableSet_eq_fun mg measurable_const)
    have m := @Measurable.ite X _ _ _ _ _ _ (fun _ => Classical.propDecidable _) fresh ((t.mf c mc).comp (p.mo.prodMk measurable_id)) (B.rule c mc)
    convert m using 1
    funext y
    rw [t.rule_eq p k bound]
    split <;> rfl

/-- Each one-parameter family gives a countable set of simultaneous moves. -/
lemma moves (hf : ∀ i, Measurable (F i)) (B : BorelState s) (bh : b ≤ 1) (small : n*b < 1)
    (size : ∀ v, (t.D v).card ≤ d) :
    ∃ step : ℕ → History F b, (∀ i, Advances s (step i).val) ∧
      ∀ v, t.Valid v → ∀ Z : Finset X, Disjoint (t.A v) Z → ∃ i,
        (∀ u, New s.g (t.p v) u → (step i).val.g u = 0 ∧
          (step i).val.tables.rule u = t.f v u) ∧
        ∀ y ∈ Z, Protected (Internal (Arrow F) (cone F)) s.g (step i).val.g y := by
  obtain ⟨p,rich⟩ := paints hf
  obtain ⟨k,adv⟩ := Batch.advance s (graph F) bh small K d
  choose w a g rule supp using fun i => adv _ (t.spaced (p i) k size)
  refine ⟨fun i => ⟨w i,t.borel (p i) k size hf B _ (g i) (rule i) (supp i)⟩,a,
    fun v h Z disj => ?_⟩
  obtain ⟨i,hv,off⟩ := t.select k p rich v h Z disj
  refine ⟨i,fun u nu => ?_,fun y hy => ?_⟩
  · change (w i).g u = 0 ∧ (w i).tables.rule u = _
    rw [rule i,g i]
    exact (t.batch (p i) k size).placed ⟨v,hv⟩ u nu
  · change Protected _ s.g (w i).g y
    rw [g i]
    exact (t.batch (p i) k size).off y fun j m => off y hy (j.prop.2.1 y m).1

end BaireColor.Trial

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} {n K : ℕ} {F : Fin n → X → X} {b : ℝ}
  {s : State (Arrow F) (cone F) n b}

abbrev Words (n : ℕ) := Finset (List (Fin n))

noncomputable def visit (F : Fin n → X → X) (U : Words n) (v : X) :=
  U.image fun w => follow F w v

lemma visit_sub (F : Fin n → X → X) (U : Words n) (v : X) :
    (↑(visit F U v) : Set X) ⊆ cone F v := by
  intro y hy
  obtain ⟨w,_,e⟩ := mem_image.mp hy
  exact ⟨w,e⟩

abbrev Tag (K : ℕ) (W : Words n) :=
  Fin (K+1) × ((↥W → Fin (2*n+1)) → Fin (2*n+1))

def readAt (F : Fin n → X → X) (W : Words n) (v : X) (c : Colors X n)
    (w : ↥W) := c (follow F w.val v)

variable [MeasurableSpace X] [MeasurableEq X] (hf : ∀ i, Measurable (F i)) (B : BorelState s)
include hf in
lemma visit_meas {Y : Type} [MeasurableSpace Y] (W : Words n) {u y : Y → X}
    (hu : Measurable u) (hy : Measurable y) : Test fun v => y v ∈ visit F W (u v) := by
  simp only [Test,visit,mem_image]
  exact Test.ex fun w => Test.both (Test.const _)
    (measurableSet_eq_fun ((follow_measurable hf w).comp hu) hy)

noncomputable def decode (hf : ∀ i, Measurable (F i)) (B : BorelState s)
    (U W : Words n) (a : X → Tag K W) (ma : Measurable a) : Trial s K where
  A := visit F U
  D := visit F W
  p v u := if u ∈ visit F U v then
    s.g u - min (s.g u) (((a u).1.val : ℝ) * (1/(K : ℝ))) else s.g u
  f v u c := (a u).2 (readAt F W v c)
  subA := visit_sub F U
  subD := visit_sub F W
  ticks v u m := ⟨(a u).1.val,Nat.le_of_lt_succ (a u).1.isLt,if_pos m⟩
  off _ _ e := if_neg e
  dep v u c e eq := congrArg (a u).2 (funext fun w => eq _ (mem_image_of_mem _ w.prop))
  ma _ m := visit_meas hf U measurable_id m
  md _ m := visit_meas hf W measurable_id m
  pairA := visit_meas hf U measurable_fst measurable_snd
  pairD := visit_meas hf W measurable_fst measurable_snd
  mp := by
    have g : Measurable (fun w : X × X => s.g w.2) := B.weight.comp measurable_snd
    have m := measurable_of_countable (fun j : Tag K W => (j.1.val : ℝ) * (1/(K : ℝ)))
    exact Measurable.ite (visit_meas hf U measurable_fst measurable_snd)
      (g.sub (g.min ((m.comp ma).comp measurable_snd))) g
  mf := by
    intro c mc
    have m : Measurable (fun v => readAt F W v c) :=
      measurable_pi_lambda _ fun w => mc.comp (follow_measurable hf w.val)
    have ev := measurable_of_countable (fun z : Tag K W × (↥W → Fin (2*n+1)) => z.1.2 z.2)
    exact ev.comp ((ma.comp measurable_snd).prodMk (m.comp measurable_fst))

omit [MeasurableSpace X] [MeasurableEq X] in
/-- Any prescribed table factors through the tuple of colors read by its words. -/
theorem factor (F : Fin n → X → X) (W : Words n) (v : X)
    (f : Colors X n → Fin (2*n+1))
    (dep : ∀ c e, (∀ z ∈ visit F W v, c z = e z) → f c = f e) :
    ∃ a : (↥W → Fin (2*n+1)) → Fin (2*n+1), ∀ c, a (readAt F W v c) = f c := by
  let r := readAt F W v
  refine ⟨fun y => if h : ∃ c, r c = y then f h.choose else 0,fun c => ?_⟩
  have h : ∃ d, r d = readAt F W v c := ⟨c,rfl⟩
  dsimp only
  rw [dif_pos h]
  apply dep
  intro z m
  obtain ⟨w,hw,rfl⟩ := mem_image.mp m
  exact congrFun h.choose_spec ⟨w,hw⟩

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} {n K : ℕ} {F : Fin n → X → X} {b : ℝ}
  {s : State (Arrow F) (cone F) n b}

lemma enlarge {v : X} {A D : Finset X} {p : X → ℝ} {f : X → Colors X n → Fin (2*n+1)}
    (P : Patch s v A D K p f) :
    ∃ U W : Words n, visit F U v = A ∧ Patch s v A (visit F W v) K p f ∧
      ∀ u ∈ A, ∀ z, 0 < s.M u z → cone F z ⊂ cone F u → z ∈ visit F W v := by
  let E := D ∪ A.biUnion fun u => (s.rows u).toFinset.filter fun z => cone F z ⊂ cone F v
  have below (z) (hz : z ∈ E) : cone F z ⊂ cone F v := by
    rcases mem_union.mp hz with m|m
    · exact P.below z m
    obtain ⟨u,_,e⟩ := mem_biUnion.mp m
    exact (mem_filter.mp e).2
  obtain ⟨U,e,_⟩ := words F v A fun u hu => ((same_cone F _ _).mp (P.comp u hu)).1
  obtain ⟨W,a,_⟩ := words F v E fun z hz => (below z hz).1 (cone_self F z)
  refine ⟨U,W,e,?_⟩
  rw [visit,a]
  refine ⟨⟨P.anchor,P.comp,below,P.ticks,P.outside,P.weight,fun u c d eq =>
    P.dep u c d fun z hz => eq z (mem_union_left _ hz),P.ok⟩,fun u m z pos lt => ?_⟩
  rw [P.comp u m] at lt
  exact mem_union_right _ (mem_biUnion.mpr ⟨u,m,mem_filter.mpr
    ⟨(s.rows u).mem_toFinset.mpr pos,lt⟩⟩)

variable [MeasurableSpace X] [MeasurableEq X]

lemma encode (hf : ∀ i, Measurable (F i)) (B : BorelState s) (U W : Words n)
    (a : ℕ → X → Tag K W) (ma : ∀ i, Measurable (a i))
    (rich : ∀ c : X → Tag K W, ∀ S : Finset X, ∃ i, ∀ u ∈ S, a i u = c u)
    {v : X} {p : X → ℝ} {f : X → Colors X n → Fin (2*n+1)}
    (P : Patch s v (visit F U v) (visit F W v) K p f)
    (full : ∀ u ∈ visit F U v, ∀ z, 0 < s.M u z → cone F z ⊂ cone F u → z ∈ visit F W v) :
    ∃ i, let t := decode hf B U W (a i) (ma i)
         t.Valid v ∧ t.p v = p ∧ ∀ u, New s.g p u → t.f v u = f u := by
  choose read agree using fun u => factor F W v (f u) (P.dep u)
  have tick (u) : ∃ j : Fin (K+1), u ∈ visit F U v →
      p u = s.g u - min (s.g u) (j.val * (1 / (K : ℝ))) := by
    by_cases m : u ∈ visit F U v
    · obtain ⟨j,le,e⟩ := P.ticks u m
      exact ⟨⟨j,Nat.lt_succ_of_le le⟩,fun _ => e⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose j val using tick
  obtain ⟨i,matchTag⟩ := rich (fun u => (j u,read u)) (visit F U v)
  let t := decode hf B U W (a i) (ma i)
  have eq : t.p v = p := by
    funext u
    by_cases m : u ∈ visit F U v
    · dsimp only [t,decode]
      rw [if_pos m,matchTag u m]
      exact (val u m).symm
    exact (t.off v u m).trans (P.outside u m).1.symm
  have table (u) (nu : New s.g p u) : t.f v u = f u := by
    funext c
    change (a i u).2 (readAt F W v c) = f u c
    rw [matchTag u (P.mem nu)]
    exact agree u c
  refine ⟨i,?_,eq,table⟩
  change t.Valid v
  unfold Trial.Valid
  rw [eq]
  refine ⟨⟨P.anchor,P.comp,P.below,P.ticks,P.outside,P.weight,t.dep v,⟨?_,?_,?_⟩⟩,full⟩
  · intro u y hu hy
    rw [table u hu,table y hy]
    exact P.ok.pair u y hu hy
  · intro u y hu
    rw [table u hu]
    exact P.ok.old u y hu
  · intro u y hu
    rw [table u hu]
    exact P.ok.ext u y hu

end BaireColor

namespace BaireColor
open Finset
open scoped Classical
variable {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {F : Fin n → X → X} {b : ℝ}

/-- Fix the denominator and two lists of words. One countable choice
labels a point with its tick count and output string. A second choice
separates the accepted patches. -/
theorem options (hf : ∀ i, Measurable (F i)) (bh : b ≤ 1) (small : n*b < 1)
    (h : History F b) (K : ℕ) (U W : Words n) :
    ∃ move : ℕ × ℕ → History F b, (∀ i, Advances h.val (move i).val) ∧
      ∀ v p f, Patch h.val v (visit F U v) (visit F W v) K p f →
      (∀ u ∈ visit F U v, ∀ z, 0 < h.val.M u z → cone F z ⊂ cone F u → z ∈ visit F W v) →
      ∀ Z : Finset X, Disjoint (visit F U v) Z → ∃ i,
        (∀ u, New h.val.g p u → (move i).val.g u = 0 ∧ (move i).val.tables.rule u = f u) ∧
        ∀ y ∈ Z, Protected (Internal (Arrow F) (cone F)) h.val.g (move i).val.g y := by
  obtain ⟨a,ma,rich⟩ := interpolators X (Tag K W)
  let t := fun i => decode hf h.prop U W (a i) (ma i)
  have size (i v) : ((t i).D v).card ≤ W.card := card_image_le
  choose step adv play using fun i => (t i).moves hf h.prop bh small (size i)
  refine ⟨fun j => step j.1 j.2,fun j => adv _ _,fun v p f P full Z disj => ?_⟩
  obtain ⟨i,valid,eq,read⟩ := encode hf h.prop U W a ma rich P full
  obtain ⟨j,place,off⟩ := play i v valid Z disj
  change (t i).p v = p at eq
  rw [eq] at place
  exact ⟨(i,j),fun u nu => ⟨(place u nu).1,((place u nu).2).trans (read u nu)⟩,off⟩

theorem menu_exists (hf : ∀ i, Measurable (F i)) (bh : b ≤ 1) (small : n*b < 1) :
    ∃ step : History F b → ℕ → History F b, Menu Subtype.val step := by
  choose move adv play using options hf bh small
  obtain ⟨code,onto⟩ := exists_surjective_nat (ℕ × Words n × Words n × ℕ × ℕ)
  let step := fun h i => move h (code i).1 (code i).2.1 (code i).2.2.1 (code i).2.2.2
  refine ⟨step,fun h i => adv _ _ _ _ _,fun h v A D K p f P Z disj => ?_⟩
  obtain ⟨U,W,e,Q,full⟩ := enlarge P
  subst A
  obtain ⟨j,a⟩ := play h K U W v p f Q full Z disj
  obtain ⟨i,eq⟩ := onto (K,U,W,j)
  refine ⟨i,?_⟩
  have e : step h i = move h K U W j := by unfold step; rw [eq]
  rw [e]
  exact a

/-- Total proper coloring with one Borel domain large along every specified map. -/
theorem simultaneous_coloring (hn : 0 < n) (hf : ∀ i, Measurable (F i))
    {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {W : Type} [Countable W] [Nonempty W] (T : W → Y → X) (mt : ∀ w, Measurable (T w)) :
    ∃ d : Colors X n, (∀ x i, x ≠ F i x → d x ≠ d (F i x)) ∧
      BorelCore T d := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b,gap,lt⟩ := exists_between (show 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) from
    one_div_lt_one_div_of_lt pos (by linarith))
  have bh : b ≤ 1 := lt.le.trans (one_div_le_one_div_of_le one_pos le |>.trans (by norm_num))
  have small : (n : ℝ) * b < 1 := by rw [mul_comm]; exact (lt_div_iff₀ pos).mp lt
  obtain ⟨step,m⟩ := menu_exists hf bh small
  exact of_menu T mt hf gap bh small m

/-- Each color class has the Baire property after pulling back to Y. -/
theorem pullback_coloring (hn : 0 < n) (hf : ∀ i, Measurable (F i))
    {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {W : Type} [Countable W] [Nonempty W] (T : W → Y → X) (mt : ∀ w, Measurable (T w)) :
    ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2*n+1)),
      ∀ w a, BaireMeasurableSet {y | c (T w y) = a} := by
  obtain ⟨d,proper,A,_,large,fibers⟩ := simultaneous_coloring hn hf T mt
  refine ⟨SimpleGraph.Coloring.mk d ?_, ?_⟩
  · intro x y edge
    rw [OMA.S_arxiv_2609_19038.generatedGraph, SimpleGraph.fromRel_adj] at edge
    rcases edge with ⟨ne, ⟨i,rfl⟩ | ⟨i,rfl⟩⟩
    · exact proper x i ne
    · exact (proper y i ne.symm).symm
  · intro w a
    apply ((fibers a).preimage (mt w)).baireMeasurableSet.congr
    apply Filter.eventuallyEq_set.mpr
    filter_upwards [large] with y hy
    exact and_iff_right (hy w)

open Filter Set

/-- For countably many discrete observations with countable range, the Baire
property of each fiber is equivalent to continuity of the whole observation
map on a common dense Gδ subspace. -/
theorem fibers_iff_continuous {Y W C : Type*} [TopologicalSpace Y] [BaireSpace Y]
    [Countable W] [Countable C] [TopologicalSpace C] [DiscreteTopology C]
    (f : Y → W → C) :
    (∀ w a, BaireMeasurableSet {y | f y w = a}) ↔
      ∃ D : Set Y, IsGδ D ∧ Dense D ∧ Continuous (fun y : D => f y.val) := by
  constructor
  · intro h
    choose U op eq using fun w a => (h w a).residualEq_isOpen
    have common : {y | ∀ w a, f y w = a ↔ y ∈ U w a} ∈ residual Y :=
      eventually_countable_forall.mpr fun w =>
        eventually_countable_forall.mpr fun a => eventuallyEq_set.mp (eq w a)
    obtain ⟨D,sub,gd,dense⟩ := mem_residual.mp common
    refine ⟨D,gd,dense,continuous_pi fun w => continuous_iff_continuousAt.mpr fun y => ?_⟩
    have inside : y.val ∈ U w (f y.val w) := (sub y.property w _).mp rfl
    have near := ((op w _).preimage continuous_subtype_val).mem_nhds
      (show y ∈ Subtype.val ⁻¹' U w (f y.val w) from inside)
    apply (continuousAt_const (y := f y.val w)).congr
    filter_upwards [near] with z hz
    exact ((sub z.property w _).mpr hz).symm
  · rintro ⟨D,gd,dense,h⟩ w a
    have cont : Continuous (fun y : D => f y.val w) := (continuous_apply w).comp h
    have op : IsOpen {y : D | f y.val w = a} := (isOpen_discrete {a}).preimage cont
    obtain ⟨U,ho,e⟩ := (isOpen_induced_iff (f := @Subtype.val Y (· ∈ D))).mp op
    refine BaireMeasurableSet.iff_residualEq_isOpen.mpr ⟨U,ho,eventuallyEq_set.mpr ?_⟩
    have large : D ∈ residual Y := mem_residual.mpr ⟨D,Subset.rfl,gd,dense⟩
    filter_upwards [large] with y hy
    exact (Set.ext_iff.mp e ⟨y,hy⟩).symm

/-- Simultaneous continuity on one subspace, with no restriction on
the images of the observation maps. -/
theorem continuous_observations (hn : 0 < n) (hf : ∀ i, Measurable (F i))
    {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {W : Type} [Countable W] [Nonempty W] (T : W → Y → X) (mt : ∀ w, Measurable (T w)) :
    ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2*n+1)),
      ∃ D : Set Y, IsGδ D ∧ Dense D ∧ Continuous (fun (y : D) w => c (T w y.val)) := by
  obtain ⟨c,hc⟩ := pullback_coloring hn hf T mt
  exact ⟨c,(fibers_iff_continuous (fun y w => c (T w y))).mp hc⟩

end BaireColor

theorem OMA.solution : OMA.R_arxiv_2609_19038_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro n _ _ hn X _ _ _ _ F hf _
  obtain ⟨c,hc⟩ := BaireColor.continuous_observations hn hf (BaireColor.follow F)
    (BaireColor.follow_measurable hf)
  exact ⟨c,(BaireColor.fibers_iff_continuous
    (fun x w => c (BaireColor.follow F w x))).mpr hc []⟩
