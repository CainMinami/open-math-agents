import OMAStatements.S_opg_what_are_hyperfuncoids_isomorphic_to_c2

namespace OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2

open Function Set
variable {ι : Type} {A : ι → Type} {L M : Sides A} {R : Graph A}
  {S T : Set (Point A)} {D : Set (Set (Point A))}

lemma box_mem (L : Sides A) : box L ∈ Gamma A := by
  change FiniteUnion A (box L)
  simpa using (FiniteUnion.cons L .empty)

lemma full_mem : (univ : Set (Point A)) ∈ Gamma A := by
  have h : box (A := A) (fun _ => univ) = univ := by ext; simp [box]
  rw [← h]
  exact box_mem _

lemma union_mem (hS : S ∈ Gamma A) (hT : T ∈ Gamma A) : S ∪ T ∈ Gamma A := by
  change FiniteUnion A S at hS
  induction hS with
  | empty => simpa using hT
  | cons L h ih => rw [union_assoc]; exact FiniteUnion.cons L ih

lemma box_inter (L : Sides A) (hS : S ∈ Gamma A) : box L ∩ S ∈ Gamma A := by
  change FiniteUnion A S at hS
  induction hS with
  | empty => rw [inter_empty]; exact FiniteUnion.empty
  | cons M h ih =>
    have e : box L ∩ box M = box (fun i => L i ∩ M i) := by
      ext x
      simp [box, forall_and]
    rw [inter_union_distrib_left, e]
    exact FiniteUnion.cons _ ih

lemma gamma_inter (hS : S ∈ Gamma A) (hT : T ∈ Gamma A) : S ∩ T ∈ Gamma A := by
  change FiniteUnion A S at hS
  induction hS with
  | empty => rw [empty_inter]; exact FiniteUnion.empty
  | cons L h ih =>
    rw [union_inter_distrib_right]
    exact union_mem (box_inter L hT) ih

variable [DecidableEq ι]

lemma box_update {x : Point A} {k : ι} {X : Set (A k)} :
    x ∈ box (update L k X) ↔ x k ∈ X ∧ ∀ i, i ≠ k → x i ∈ L i := by
  constructor
  · intro h
    exact ⟨by simpa using h k, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨hx, h⟩ i
    by_cases e : i = k
    · subst i; simpa
    · simpa [e] using h i e

lemma sides_nonempty (h : IsPrestaroid R) (hl : L ∈ R) (i : ι) : (L i).Nonempty := by
  by_contra he
  have e := Set.not_nonempty_iff_eq_empty.mp he
  apply (h i L).1
  rw [← e, update_eq_self]
  exact hl

lemma has_point (h : IsPrestaroid R) (hl : L ∈ R) : (box L).Nonempty := by
  choose x hx using sides_nonempty h hl
  exact ⟨x, hx⟩

lemma meet_star (H : Hyperfuncoid D) : IsStaroid (meetFCD D H) := by
  have mono : ∀ L M : Sides A, L ∈ meetFCD D H → (∀ i, L i ⊆ M i) → M ∈ meetFCD D H := by
    intro L M hl h S hs
    obtain ⟨x, hx, hxs⟩ := hl S hs
    exact ⟨x, fun i => h i (hx i), hxs⟩
  refine ⟨?_, mono⟩
  intro k L
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := h _ H.top_mem
    exact (box_update.mp hx).1
  intro X Y
  constructor
  · intro h
    by_contra! hn
    have bad {N : Sides A} (hN : N ∉ meetFCD D H) :
        ∃ S ∈ H.sets, ¬ (box N ∩ S).Nonempty := by
      change ¬ ∀ S ∈ H.sets, (box N ∩ S).Nonempty at hN
      simp only [not_forall] at hN
      obtain ⟨S, hs, hn⟩ := hN
      exact ⟨S, hs, hn⟩
    obtain ⟨S, hs, hs'⟩ := bad hn.1
    obtain ⟨T, ht, ht'⟩ := bad hn.2
    obtain ⟨x, hx, hxs, hxt⟩ := h _ (H.inter_mem hs ht)
    obtain ⟨hxk, ho⟩ := box_update.mp hx
    rcases hxk with h | h
    · exact hs' ⟨x, box_update.mpr ⟨h, ho⟩, hxs⟩
    · exact ht' ⟨x, box_update.mpr ⟨h, ho⟩, hxt⟩
  · rintro (hx | hy)
    · apply mono _ _ hx
      intro i
      by_cases e : i = k
      · subst i; simp
      · simp [e]
    · apply mono _ _ hy
      intro i
      by_cases e : i = k
      · subst i; simp
      · simp [e]

lemma relax_mono {s t : Finset ι} (hst : s ⊆ t) : box (relax t L) ⊆ box (relax s L) := by
  intro x hx i
  by_cases hi : i ∈ s
  · simpa [relax, hi, hst hi] using hx i
  · simp [relax, hi]

/-- 有限并的每个分量只需要一个坐标见证它与给定积不交。 -/
lemma miss (hs : S ∈ Gamma A) (hm : ¬ (box L ∩ S).Nonempty) :
    ∃ s : Finset ι, ¬ (box (relax s L) ∩ S).Nonempty := by
  change FiniteUnion A S at hs
  induction hs with
  | empty => exact ⟨∅, by simp⟩
  | @cons M T ht ih =>
    obtain ⟨s, hs⟩ := ih (fun ⟨x, hx, hxt⟩ => hm ⟨x, hx, Or.inr hxt⟩)
    have ex : ∃ i, ¬ (L i ∩ M i).Nonempty := by
      by_contra! h
      choose x hx using h
      exact hm ⟨x, fun i => (hx i).1, Or.inl (fun i => (hx i).2)⟩
    obtain ⟨i, hi⟩ := ex
    refine ⟨insert i s, ?_⟩
    rintro ⟨x, hx, hxm | hxt⟩
    · exact hi ⟨x i, by simpa [relax] using hx i, hxm i⟩
    · exact hs ⟨x, relax_mono (Finset.subset_insert i s) hx, hxt⟩

lemma detected (H : Hyperfuncoid (Gamma A)) : FiniteDetection (meetFCD (Gamma A) H) := by
  intro L hl
  change ¬ ∀ S ∈ H.sets, (box L ∩ S).Nonempty at hl
  simp only [not_forall] at hl
  obtain ⟨S, hs, hm⟩ := hl
  obtain ⟨s, h⟩ := miss (H.inside hs) hm
  exact ⟨s, fun he => h (he S hs)⟩

lemma relax_compl (L : Sides A) (s : Finset ι) : (box (relax s L))ᶜ ∈ Gamma A := by
  induction s using Finset.induction_on with
  | empty =>
    have e : (box (relax ∅ L))ᶜ = ∅ := by ext; simp [box, relax]
    rw [e]; exact FiniteUnion.empty
  | @insert i s hi ih =>
    let N : Sides A := update (fun _ => univ) i (L i)ᶜ
    have e : (box (relax (insert i s) L))ᶜ = box N ∪ (box (relax s L))ᶜ := by
      ext x
      have he : x ∈ box (relax (insert i s) L) ↔ x i ∈ L i ∧ x ∈ box (relax s L) := by
        constructor
        · intro hx
          exact ⟨by simpa [relax] using hx i, relax_mono (Finset.subset_insert i s) hx⟩
        · rintro ⟨h, hx⟩ j
          by_cases hj : j = i
          · subst j; simpa [relax]
          · simpa [relax, hj] using hx j
      simp only [mem_compl_iff, he, mem_union, N, box_update, mem_univ, implies_true,
        and_true]
      tauto
    rw [e]; exact FiniteUnion.cons N ih

lemma tighten (hr : IsStaroid R) (hl : L ∈ R) (M : Sides A)
    (h : ∀ K ∈ R, (∀ i, K i ⊆ L i) → (box K ∩ box M).Nonempty) (s : Finset ι) :
    ∃ K ∈ R, (∀ i, K i ⊆ L i) ∧ ∀ i ∈ s, K i ⊆ M i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L, hl, fun _ => Subset.rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨K, hk, hkl, hkm⟩ := ih
    have sub (X : Set (A i)) (hx : X ⊆ K i) : ∀ j, update K i X j ⊆ K j := by
      intro j
      by_cases hj : j = i
      · subst j; simpa
      · simp [hj]
    have sp := (hr.1 i K).2 (K i ∩ M i) (K i \ M i)
    rw [inter_union_sdiff, update_eq_self] at sp
    rcases sp.mp hk with h1 | h2
    · refine ⟨_, h1, fun j => (sub _ inter_subset_left j).trans (hkl j), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · exact (sub _ inter_subset_left j).trans (hkm j hj)
    · obtain ⟨x, hx, hxm⟩ := h _ h2 (fun j => (sub _ sdiff_subset j).trans (hkl j))
      exact False.elim ((box_update.mp hx).1.2 (hxm i))

/-- 若没有正子积可避开 M，则可以在任意给定有限坐标之外违反 M。 -/
lemma avoid_one (hr : IsStaroid R) (hm : M ∉ R) (ht : T ∈ Gamma A)
    (avoid : ∀ L ∈ R, ∃ x ∈ box L, x ∉ T) :
    ∀ L ∈ R, ∃ x ∈ box L, x ∉ box M ∪ T := by
  intro L hl
  by_cases h : ∀ K ∈ R, (∀ i, K i ⊆ L i) → (box K ∩ box M).Nonempty
  · obtain ⟨x, hx, hxt⟩ := avoid L hl
    let P : Sides A := fun i => {x i}
    have hp : ¬ (box P ∩ T).Nonempty := by
      rintro ⟨y, hy, hyt⟩
      have e : y = x := funext fun i => hy i
      exact hxt (e ▸ hyt)
    obtain ⟨s, hs⟩ := miss ht hp
    obtain ⟨K, hk, hkl, hkm⟩ := tighten hr hl M h s
    have ex : ∃ i, ¬ K i ⊆ M i := by
      by_contra! e
      exact hm (hr.2 K M hk e)
    obtain ⟨i, hi⟩ := ex
    have his : i ∉ s := fun he => hi (hkm i he)
    obtain ⟨a, ha, ham⟩ := Set.not_subset.mp hi
    refine ⟨update x i a, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simpa using hkl i ha
      · simpa [e] using hx j
    · rintro (hy | hy)
      · exact ham (by simpa using hy i)
      · refine hs ⟨_, ?_, hy⟩
        intro j
        by_cases e : j = i
        · subst j; simp [relax, his]
        · by_cases hj : j ∈ s <;> simp [relax, hj, P, e]
  · simp only [not_forall] at h
    obtain ⟨K, hk, hkl, hn⟩ := h
    obtain ⟨x, hx, hxt⟩ := avoid K hk
    exact ⟨x, fun i => hkl i (hx i), fun he => he.elim (fun hxm => hn ⟨x, hx, hxm⟩) hxt⟩

lemma avoid_union (hr : IsStaroid R) (hs : S ∈ Gamma A) (ht : T ∈ Gamma A)
    (a : ∀ L ∈ R, ∃ x ∈ box L, x ∉ S) (b : ∀ L ∈ R, ∃ x ∈ box L, x ∉ T) :
    ∀ L ∈ R, ∃ x ∈ box L, x ∉ S ∪ T := by
  change FiniteUnion A S at hs
  induction hs with
  | empty => simpa using b
  | @cons M U hu ih =>
    have hm : M ∉ R := by
      intro h
      obtain ⟨x, hx, hn⟩ := a M h
      exact hn (Or.inl hx)
    have au : ∀ L ∈ R, ∃ x ∈ box L, x ∉ U := by
      intro L h
      obtain ⟨x, hx, hn⟩ := a L h
      exact ⟨x, hx, fun he => hn (Or.inr he)⟩
    rw [union_assoc]
    exact avoid_one hr hm (union_mem hu ht) (ih au)

omit [DecidableEq ι] in
lemma comp_star (hs : S ∈ Gamma A) : Sᶜ ∈ GammaStar A := by
  change Sᶜᶜ ∈ Gamma A
  rwa [compl_compl]

def fromStar (hr : IsStaroid R) : Hyperfuncoid (GammaStar A) where
  sets := up (GammaStar A) R
  inside := fun _ hs => hs.1
  top_mem := by
    constructor
    · change (univ : Set (Point A))ᶜ ∈ Gamma A
      rw [compl_univ]; exact FiniteUnion.empty
    · intro L hl
      obtain ⟨x, hx⟩ := has_point hr.1 hl
      exact ⟨x, hx, mem_univ _⟩
  inter_mem := by
    intro S T hs ht
    have gs : Sᶜ ∈ Gamma A := hs.1
    have gt : Tᶜ ∈ Gamma A := ht.1
    constructor
    · change (S ∩ T)ᶜ ∈ Gamma A
      rw [compl_inter]; exact union_mem gs gt
    · intro L hl
      have a (U : Set (Point A)) (h : R ⊆ principal U) :
          ∀ K ∈ R, ∃ x ∈ box K, x ∉ Uᶜ := by
        intro K hk
        obtain ⟨x, hx, hu⟩ := h hk
        exact ⟨x, hx, fun he => he hu⟩
      obtain ⟨x, hx, hn⟩ := avoid_union hr gs gt (a S hs.2) (a T ht.2) L hl
      rw [← compl_inter, notMem_compl_iff] at hn
      exact ⟨x, hx, hn⟩
  upward := by
    intro S T hs ht sub
    refine ⟨ht, ?_⟩
    intro L hl
    obtain ⟨x, hx, hxs⟩ := hs.2 hl
    exact ⟨x, hx, sub hxs⟩

lemma neg_mem (hr : IsStaroid R) (hl : L ∉ R) : (box L)ᶜ ∈ (fromStar hr).sets := by
  refine ⟨comp_star (box_mem L), ?_⟩
  intro K hk
  by_contra hn
  apply hl
  apply hr.2 K L hk
  intro i a ha
  obtain ⟨x, hx⟩ := has_point hr.1 hk
  by_contra he
  refine hn ⟨update x i a, ?_, fun hy => he (by simpa using hy i)⟩
  intro j
  by_cases e : j = i
  · subst j; simpa
  · simpa [e] using hx j

lemma star_right (hr : IsStaroid R) : meetFCD (GammaStar A) (fromStar hr) = R := by
  ext L
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx, he⟩ := h _ (neg_mem hr hn)
    exact he hx
  · exact fun hl _ hs => hs.2 hl

omit [DecidableEq ι] in
lemma recover_aux (H : Hyperfuncoid (GammaStar A)) (hs : S ∈ Gamma A)
    (h : meetFCD (GammaStar A) H ⊆ principal Sᶜ) : Sᶜ ∈ H.sets := by
  change FiniteUnion A S at hs
  induction hs with
  | empty => rw [compl_empty]; exact H.top_mem
  | @cons M U hu ih =>
    have hm : M ∉ meetFCD (GammaStar A) H := by
      intro he
      obtain ⟨x, hx, hn⟩ := h he
      exact hn (Or.inl hx)
    change ¬ ∀ T ∈ H.sets, (box M ∩ T).Nonempty at hm
    simp only [not_forall] at hm
    obtain ⟨T, ht, hn⟩ := hm
    rw [compl_union]
    apply H.inter_mem
    · exact H.upward ht (comp_star (box_mem M)) (fun x hx he => hn ⟨x, he, hx⟩)
    · apply ih
      intro L hl
      obtain ⟨x, hx, he⟩ := h hl
      exact ⟨x, hx, fun hu' => he (Or.inr hu')⟩

omit [DecidableEq ι] in
lemma star_left (H : Hyperfuncoid (GammaStar A)) :
    up (GammaStar A) (meetFCD (GammaStar A) H) = H.sets := by
  ext S
  constructor
  · rintro ⟨hs, h⟩
    have g : Sᶜ ∈ Gamma A := hs
    have e := recover_aux H g (by rwa [compl_compl])
    rwa [compl_compl] at e
  · exact fun hs => ⟨H.inside hs, fun _ hl => hl S hs⟩

lemma star_bij : BijectiveOnto (GammaStar A) IsStaroid := by
  constructor
  · intro H K he
    have eq : H.sets = K.sets := by rw [← star_left H, ← star_left K, he]
    cases H; cases K; cases eq; rfl
  · ext R
    constructor
    · rintro ⟨H, rfl⟩
      exact meet_star H
    · exact fun hr => ⟨fromStar hr, star_right hr⟩

omit [DecidableEq ι] in
lemma star_inv (C : Graph A → Prop) (hb : BijectiveOnto (GammaStar A) C) :
    UpIsInverse (GammaStar A) C := by
  refine ⟨star_left, ?_⟩
  intro R hr
  have mem : R ∈ Set.range (meetFCD (GammaStar A)) := by rw [hb.2]; exact hr
  obtain ⟨H, rfl⟩ := mem
  exact ⟨H, (star_left H).symm, rfl⟩

/-- 取两个格共有的滤子成员，再在 Γ 中向上封闭。 -/
def restrictGamma (H : Hyperfuncoid (GammaStar A)) : Hyperfuncoid (Gamma A) where
  sets := {S | S ∈ Gamma A ∧ ∃ T ∈ H.sets, T ∈ Gamma A ∧ T ⊆ S}
  inside := fun _ hs => hs.1
  top_mem := ⟨full_mem, univ, H.top_mem, full_mem, Subset.rfl⟩
  inter_mem := by
    rintro S T ⟨gs, U, hu, gu, us⟩ ⟨gt, V, hv, gv, vt⟩
    exact ⟨gamma_inter gs gt, _, H.inter_mem hu hv, gamma_inter gu gv, inter_subset_inter us vt⟩
  upward := by
    rintro S T ⟨_, U, hu, gu, us⟩ gt st
    exact ⟨gt, U, hu, gu, us.trans st⟩

lemma gamma_range : Set.range (meetFCD (Gamma A)) = {R | IsStaroid R ∧ FiniteDetection R} := by
  ext R
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨meet_star H, detected H⟩
  · rintro ⟨hr, hd⟩
    refine ⟨restrictGamma (fromStar hr), ?_⟩
    ext L
    constructor
    · intro h
      by_contra hn
      obtain ⟨s, hs⟩ := hd L hn
      have ht : (box (relax s L))ᶜ ∈ (restrictGamma (fromStar hr)).sets :=
        ⟨relax_compl L s, _, neg_mem hr hs, relax_compl L s, Subset.rfl⟩
      obtain ⟨x, hx, he⟩ := h _ ht
      apply he
      intro i
      by_cases hi : i ∈ s <;> simp [relax, hi, hx i]
    · rintro hl S ⟨_, T, ht, _, ts⟩
      obtain ⟨x, hx, hxt⟩ := ht.2 hl
      exact ⟨x, hx, ts hxt⟩

/-- 一点生成的主滤子与只规定有限坐标的邻域滤子有相同的像。 -/
def atPoint (x : Point A) : Hyperfuncoid (Gamma A) where
  sets := {S | S ∈ Gamma A ∧ x ∈ S}
  inside := fun _ h => h.1
  top_mem := ⟨full_mem, mem_univ _⟩
  inter_mem := fun hs ht => ⟨gamma_inter hs.1 ht.1, hs.2, ht.2⟩
  upward := fun hs ht sub => ⟨ht, sub hs.2⟩

def around (x : Point A) : Hyperfuncoid (Gamma A) where
  sets := {S | S ∈ Gamma A ∧ ∃ s : Finset ι, box (relax s (fun i => {x i})) ⊆ S}
  inside := fun _ h => h.1
  top_mem := ⟨full_mem, ∅, subset_univ _⟩
  inter_mem := by
    rintro S T ⟨hs, s, us⟩ ⟨ht, t, vt⟩
    exact ⟨gamma_inter hs ht, s ∪ t,
      subset_inter ((relax_mono Finset.subset_union_left).trans us)
        ((relax_mono Finset.subset_union_right).trans vt)⟩
  upward := by
    rintro S T ⟨_, s, us⟩ ht st
    exact ⟨ht, s, us.trans st⟩

lemma agree (x : Point A) : meetFCD (Gamma A) (atPoint x) = meetFCD (Gamma A) (around x) := by
  ext L
  let P : Sides A := fun i => {x i}
  constructor
  · rintro h S ⟨gs, s, sub⟩
    exact h S ⟨gs, sub (fun i => by by_cases hi : i ∈ s <;> simp [relax, hi])⟩
  · intro h S hs
    refine ⟨x, ?_, hs.2⟩
    intro i
    have ht : box (relax {i} P) ∈ (around x).sets := ⟨box_mem _, {i}, Subset.rfl⟩
    obtain ⟨y, hy, he⟩ := h _ ht
    have e : y i = x i := by simpa [relax, P] using he i
    exact e ▸ hy i

lemma inj_finite (h : Function.Injective (meetFCD (Gamma A))) : FiniteVariation A := by
  intro x
  let P : Sides A := fun i => {x i}
  have hp : box P ∈ (atPoint x).sets := ⟨box_mem _, fun _ => rfl⟩
  rw [h (agree x)] at hp
  obtain ⟨_, s, hs⟩ := hp
  refine ⟨s, ?_⟩
  intro i hi a
  have hm : update x i a ∈ box (relax s P) := by
    intro j
    by_cases e : j = i
    · subst j; simp [relax, hi]
    · by_cases hj : j ∈ s <;> simp [relax, hj, P, e]
  simpa [P] using hs hm i

lemma finite_compl (hf : FiniteVariation A) (hs : S ∈ Gamma A) : Sᶜ ∈ Gamma A := by
  change FiniteUnion A S at hs
  induction hs with
  | empty => rw [compl_empty]; exact full_mem
  | cons L h ih =>
    rw [compl_union]
    refine gamma_inter ?_ ih
    by_cases hn : (box L).Nonempty
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨s, h⟩ := hf x
      have e : relax s L = L := by
        funext i
        by_cases hi : i ∈ s
        · simp [relax, hi]
        · ext a
          have ha : a ∈ L i := (h i hi a).symm ▸ hx i
          simp [relax, hi, ha]
      have g := relax_compl L s
      rwa [e] at g
    · rw [not_nonempty_iff_eq_empty.mp hn, compl_empty]
      exact full_mem

lemma same_lattice (hf : FiniteVariation A) : Gamma A = GammaStar A := by
  ext S
  constructor
  · exact finite_compl hf
  · intro hs
    have h := finite_compl hf (S := Sᶜ) hs
    rwa [compl_compl] at h

/-- 在有限多个坐标逐次调整，保留关系中成员资格。 -/
lemma modify_finite (hl : L ∈ R) (s : Finset ι) (p : ∀ i, Set (A i) → Prop)
    (step : ∀ i, ∀ K ∈ R, K i = L i → ∃ X, p i X ∧ update K i X ∈ R) :
    ∃ K ∈ R, (∀ i ∈ s, p i (K i)) ∧ ∀ i ∉ s, K i = L i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L, hl, by simp, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨K, hk, good, rest⟩ := ih
    obtain ⟨X, hx, hu⟩ := step i K hk (rest i hi)
    refine ⟨_, hu, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; simpa
      · simpa [e] using good j ((Finset.mem_insert.mp hj).resolve_left e)
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      simpa [hj.1] using rest j hj.2

lemma pre_star (hf : FiniteVariation A) (hr : IsPrestaroid R) : IsStaroid R := by
  refine ⟨hr, ?_⟩
  intro L M hl le
  obtain ⟨x, hx⟩ := has_point hr hl
  obtain ⟨s, hs⟩ := hf x
  have step : ∀ i, ∀ K ∈ R, K i = L i → ∃ X, X = M i ∧ update K i X ∈ R := by
    intro i K hk he
    refine ⟨M i, rfl, ?_⟩
    have hu := ((hr i K).2 (K i) (M i)).mpr (Or.inl (by simpa))
    rw [union_eq_self_of_subset_left (he.symm ▸ le i)] at hu
    exact hu
  obtain ⟨K, hk, yes, no⟩ := modify_finite hl s (fun i X => X = M i) step
  have e : K = M := by
    funext i
    by_cases hi : i ∈ s
    · exact yes i hi
    · rw [no i hi]
      exact Subset.antisymm (le i) (fun a _ => (hs i hi a).symm ▸ hx i)
  exact e ▸ hk

lemma pre_complete (hf : FiniteVariation A) (hr : IsPrestaroid R) :
    IsCompletaryStaroid R := by
  constructor
  · intro L M
    constructor
    · intro hl
      obtain ⟨x, hx⟩ := has_point hr hl
      obtain ⟨s, hs⟩ := hf x
      let p : ∀ i, Set (A i) → Prop := fun i X => X = L i ∨ X = M i
      have step : ∀ i, ∀ K ∈ R, K i = L i ∪ M i → ∃ X, p i X ∧ update K i X ∈ R := by
        intro i K hk he
        have hu : update K i (L i ∪ M i) ∈ R := by rw [← he, update_eq_self]; exact hk
        rcases ((hr i K).2 _ _).mp hu with h | h
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      obtain ⟨K, hk, yes, no⟩ := modify_finite hl s p step
      have choice : ∀ i, ∃ b : Bool, (if b then L i else M i) = K i := by
        intro i
        have h : K i = L i ∨ K i = M i := by
          by_cases hi : i ∈ s
          · exact yes i hi
          · rw [no i hi]
            rcases hx i with h | h
            · left
              exact union_eq_self_of_subset_right (fun a _ => (hs i hi a).symm ▸ h)
            · right
              exact union_eq_self_of_subset_left (fun a _ => (hs i hi a).symm ▸ h)
        rcases h with h | h
        · exact ⟨true, h.symm⟩
        · exact ⟨false, h.symm⟩
      choose c hc using choice
      exact ⟨c, (funext hc).symm ▸ hk⟩
    · rintro ⟨c, hc⟩
      apply (pre_star hf hr).2 _ _ hc
      intro i
      cases h : c i <;> simp
  · rintro L ⟨i, hi⟩ hl
    exact (sides_nonempty hr hl i).ne_empty hi

omit [DecidableEq ι] in
lemma complete_mono (hr : IsCompletaryStaroid R) (hl : L ∈ R) (le : ∀ i, L i ⊆ M i) :
    M ∈ R := by
  have e : (fun i => L i ∪ M i) = M := funext fun i => union_eq_self_of_subset_left (le i)
  rw [← e]
  exact (hr.1 L M).mpr ⟨fun _ => true, hl⟩

lemma complete_star (hr : IsCompletaryStaroid R) : IsStaroid R := by
  refine ⟨?_, fun _ _ => complete_mono hr⟩
  intro k L
  refine ⟨hr.2 _ ⟨k, by simp⟩, ?_⟩
  intro X Y
  let U := update L k X
  let V := update L k Y
  have e : update L k (X ∪ Y) = (fun i => U i ∪ V i) := by
    funext i
    by_cases h : i = k
    · subst i; simp [U, V]
    · simp [U, V, h]
  rw [e, hr.1]
  constructor
  · rintro ⟨c, hc⟩
    have eq : (fun i => if c i then U i else V i) = if c k then U else V := by
      funext i
      by_cases h : i = k
      · subst i; cases c k <;> simp
      · cases c k <;> simp [U, V, h]
    rw [eq] at hc
    split at hc
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (hu | hv)
    · exact ⟨fun _ => true, hu⟩
    · exact ⟨fun _ => false, hv⟩

/-- 改动一个坐标不影响“除有限多个坐标外处处为全集”。 -/
def eventuallyFull (L : Sides A) : Prop :=
  ∃ s : Finset ι, ∀ i ∉ s, L i = univ

def tailGraph (A : ι → Type) (p : Prop) : Graph A :=
  {L | (∀ i, (L i).Nonempty) ∧ (eventuallyFull L ↔ p)}

lemma tail_update (p : Prop) (k : ι) (X : Set (A k)) :
    update L k X ∈ tailGraph A p ↔
      X.Nonempty ∧ (∀ i, i ≠ k → (L i).Nonempty) ∧ (eventuallyFull L ↔ p) := by
  have e : eventuallyFull (update L k X) ↔ eventuallyFull L := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨insert k s, ?_⟩
      intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simpa [hi.1] using hs i hi.2
    · rintro ⟨s, hs⟩
      refine ⟨insert k s, ?_⟩
      intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simpa [hi.1] using hs i hi.2
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨by simpa using h k, fun i hi => by simpa [hi] using h i, e.symm.trans hp⟩
  · rintro ⟨hx, h, hp⟩
    refine ⟨?_, e.trans hp⟩
    intro i
    by_cases hi : i = k
    · subst i; simpa
    · simpa [hi] using h i hi

lemma tail_pre (p : Prop) : IsPrestaroid (tailGraph A p) := by
  intro k L
  constructor
  · rw [tail_update]; simp
  · intro X Y
    rw [tail_update, tail_update, tail_update, Set.union_nonempty]
    tauto

lemma tail_star : IsStaroid (tailGraph A True) := by
  refine ⟨tail_pre _, ?_⟩
  rintro L M ⟨hn, he⟩ le
  obtain ⟨s, hs⟩ := he.mpr trivial
  refine ⟨fun i => (hn i).mono (le i), iff_true_intro ⟨s, ?_⟩⟩
  intro i hi
  exact Set.eq_univ_of_univ_subset (by rw [← hs i hi]; exact le i)

lemma pre_forces_finite (hb : BijectiveOnto (GammaStar A) IsPrestaroid) :
    FiniteVariation A := by
  have hr : IsStaroid (tailGraph A False) := by
    change tailGraph A False ∈ {R : Graph A | IsStaroid R}
    rw [← (star_bij (A := A)).2, hb.2]
    exact tail_pre _
  intro x
  let P : Sides A := fun i => {x i}
  have he : eventuallyFull P := by
    by_contra hn
    have hp : P ∈ tailGraph A False := ⟨fun i => ⟨x i, rfl⟩, iff_false_intro hn⟩
    have hu := hr.2 P (fun _ => univ) hp (fun _ => subset_univ _)
    exact hu.2.mp ⟨∅, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ := he
  refine ⟨s, ?_⟩
  intro i hi a
  change a ∈ P i
  rw [hs i hi]; exact mem_univ _

lemma comp_forces_finite (hb : BijectiveOnto (GammaStar A) IsCompletaryStaroid) :
    FiniteVariation A := by
  have hr : IsCompletaryStaroid (tailGraph A True) := by
    change tailGraph A True ∈ {R : Graph A | IsCompletaryStaroid R}
    rw [← hb.2, (star_bij (A := A)).2]
    exact tail_star
  intro x
  let P : Sides A := fun i => {x i}
  let Q : Sides A := fun i => (P i)ᶜ
  have h : (fun i => P i ∪ Q i) ∈ tailGraph A True := by
    refine ⟨fun i => ⟨x i, Or.inl rfl⟩, iff_true_intro ⟨∅, ?_⟩⟩
    intro i _
    simp [Q]
  obtain ⟨c, hc⟩ := (hr.1 P Q).mp h
  obtain ⟨s, hs⟩ := hc.2.mpr trivial
  refine ⟨s, ?_⟩
  intro i hi a
  have e := hs i hi
  cases eq : c i with
  | false =>
    have hq : Q i = univ := by simpa [eq] using e
    have hx : x i ∈ Q i := by rw [hq]; exact mem_univ _
    exact False.elim (hx rfl)
  | true =>
    have hp : P i = univ := by simpa [eq] using e
    change a ∈ P i
    rw [hp]; exact mem_univ _

lemma star_pre_iff : BijectiveOnto (GammaStar A) IsPrestaroid ↔ FiniteVariation A := by
  refine ⟨pre_forces_finite, fun hf => ⟨star_bij.1, ?_⟩⟩
  rw [(star_bij (A := A)).2]
  ext R
  exact ⟨fun h => h.1, pre_star hf⟩

lemma star_comp_iff : BijectiveOnto (GammaStar A) IsCompletaryStaroid ↔ FiniteVariation A := by
  refine ⟨comp_forces_finite, fun hf => ⟨star_bij.1, ?_⟩⟩
  rw [(star_bij (A := A)).2]
  ext R
  exact ⟨fun h => pre_complete hf h.1, complete_star⟩

lemma transfer (C : Graph A → Prop) (h : FiniteVariation A → BijectiveOnto (GammaStar A) C) :
    BijectiveOnto (Gamma A) C ↔ FiniteVariation A := by
  refine ⟨fun hb => inj_finite hb.1, fun hf => ?_⟩
  rw [same_lattice hf]
  exact h hf

end OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2

open OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2

theorem OMA.solution : type_of% @OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2.main := by
  intro I inst B
  refine ⟨gamma_range, ⟨inj_finite, ?_⟩, transfer _ star_pre_iff.mpr,
    transfer _ (fun _ => star_bij), transfer _ star_comp_iff.mpr,
    ?_, star_bij, star_pre_iff, star_comp_iff, star_inv⟩
  · intro hf
    rw [same_lattice hf]
    exact (star_bij (A := B)).1
  · intro C hb
    have e := same_lattice (inj_finite hb.1)
    rw [e] at hb ⊢
    exact star_inv C hb
