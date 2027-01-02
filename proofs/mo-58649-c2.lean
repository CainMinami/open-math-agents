import OMAStatements.S_mo_58649_c2

open FirstOrder FirstOrder.Language Filter Set OMA.S_mo_58649_c2
namespace Separation
variable {M I J : Type} {L : FirstOrder.Language.{0,0}} [L.Structure M]

def Hits (p : J → I) (S : Set (I → M)) (F : Finset M) : Prop :=
  ∀ x ∈ S, ∃ j, x (p j) ∈ F

-- Every minimum cover meets a fixed edge. Removing one point of that
-- edge reduces the problem to the family of tuples avoiding the point.
lemma bounds [Finite J] (p : J → I) (n : ℕ) (S : Set (I → M))
    (lower : ∀ F, Hits p S F → n ≤ F.card) :
    {a | ∃ F, Hits p S F ∧ F.card ≤ n ∧ a ∈ F}.Finite := by
  classical
  induction n generalizing S with
  | zero =>
    apply finite_empty.subset
    rintro a ⟨F, _, h, ha⟩
    exact (Nat.not_lt_of_ge h (Finset.card_pos.mpr ⟨a, ha⟩)).elim
  | succ n ih =>
    obtain ⟨v, hv⟩ : S.Nonempty := by
      by_contra h
      have := lower ∅ (fun x hx => (h ⟨x, hx⟩).elim)
      simp at this
    let R (b : M) := {x | x ∈ S ∧ ∀ j, x (p j) ≠ b}
    have step (b : M) : {a | ∃ F, Hits p (R b) F ∧ F.card ≤ n ∧ a ∈ F}.Finite := by
      apply ih
      intro F hf
      have h := lower (insert b F) (by
        intro x hx
        by_cases e : ∃ j, x (p j) = b
        · obtain ⟨j, hj⟩ := e
          exact ⟨j, by simp [hj]⟩
        push Not at e
        obtain ⟨j, hj⟩ := hf x ⟨hx, e⟩
        exact ⟨j, Finset.mem_insert_of_mem hj⟩)
      exact Nat.le_of_succ_le_succ (h.trans (Finset.card_insert_le _ _))
    apply (finite_iUnion fun j => (step (v (p j))).insert (v (p j))).subset
    rintro a ⟨F, hf, hn, ha⟩
    obtain ⟨j, hj⟩ := hf v hv
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    by_cases e : a = v (p j)
    · exact Or.inl e
    refine Or.inr ⟨F.erase (v (p j)), ?_, by rw [Finset.card_erase_of_mem hj]; omega,
      Finset.mem_erase.mpr ⟨e, ha⟩⟩
    rintro x ⟨hx, he⟩
    obtain ⟨k, hk⟩ := hf x hx
    exact ⟨k, Finset.mem_erase.mpr ⟨he k, hk⟩⟩

lemma defMatch {A : Set M} [Finite J] (p q : J → I) :
    A.Definable L {v : I → M | ∃ j, v (p j) = v (q j)} := by
  rw [Set.ofPred_exists]
  exact definable_iUnion_of_finite fun j =>
    (DefinableFun.proj L (i := p j)).ofPred_eq (DefinableFun.proj L (i := q j))

def Core (p : J → I) (S : Set (I → M)) (n : ℕ) : Set M :=
  {a | ∃ y : Fin n → M, (∃ k, a = y k) ∧ ∀ x ∈ S, ∃ t : J × Fin n, x (p t.1) = y t.2}

lemma defCore [Finite I] [Finite J] {A : Set M} (p : J → I)
    {S : Set (I → M)} (hs : A.Definable L S) (n : ℕ) :
    A.Definable₁ L (Core p S n) := by
  let K := Fin 1 ⊕ Fin n
  have h : A.Definable L {w : K ⊕ I → M | (w ∘ Sum.inr) ∈ S →
      ∃ t : J × Fin n, w (.inr (p t.1)) = w (.inl (.inr t.2))} := by
    simp only [imp_iff_not_or]
    exact (hs.preimage_comp Sum.inr).compl.union
      (defMatch (fun t : J × Fin n => Sum.inr (p t.1)) (fun t => Sum.inl (Sum.inr t.2)))
  have h' : A.Definable L {w : K → M | ∃ k : Fin n, w (.inl 0) = w (.inr k)} :=
    defMatch (fun _ => Sum.inl 0) Sum.inr
  exact (h'.inter h.forall_of_finite).exists_of_finite

lemma avoid [Finite I] [Finite J] {A : L.Substructure M} (ha : ClosedOver A)
    (p : J → I) {S : Set (I → M)} (hs : (A : Set M).Definable L S)
    (v : I → M) (hv : v ∈ S) (hp : ∀ j, v (p j) ∉ A) (D : Finset M) :
    ∃ x ∈ S, ∀ j, x (p j) ∉ D := by
  classical
  by_contra! bad
  have ex : ∃ n, ∃ F, Hits p S F ∧ F.card = n := ⟨_, D, bad, rfl⟩
  obtain ⟨F, hf, he⟩ := Nat.find_spec ex
  have low : ∀ G, Hits p S G → F.card ≤ G.card := by
    intro G hg
    rw [he]
    exact Nat.find_min' ex ⟨G, hg, rfl⟩
  have fin : (Core p S F.card).Finite := by
    apply (bounds p F.card S low).subset
    rintro a ⟨y, ⟨k, rfl⟩, hy⟩
    refine ⟨Finset.univ.image y, ?_, Finset.card_image_le.trans (by simp), by simp⟩
    intro x hx
    obtain ⟨⟨j, i⟩, hij⟩ := hy x hx
    exact ⟨j, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij.symm⟩⟩
  obtain ⟨j, hj⟩ := hf v hv
  apply hp j
  apply ha _ (defCore p hs F.card) fin
  let e := F.equivFin
  refine ⟨fun i => (e.symm i).val, ⟨e ⟨_, hj⟩, by simp⟩, ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := hf x hx
  exact ⟨(k, e ⟨_, hk⟩), by simp⟩

open scoped Classical in
def nearId (A : L.Substructure M) : Filter (M → M) where
  sets := {U | ∃ (I D : Finset M) (S : Set (I → M)), (A : Set M).Definable L S ∧
    Subtype.val ∈ S ∧ ∀ f : M → M, (f ∘ Subtype.val) ∈ S →
      (∀ i : I, i.val ∉ A → f i.val ∉ D) → f ∈ U}
  univ_sets := ⟨∅, ∅, univ, definable_univ, mem_univ _, fun _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro U V ⟨I,D,S,hs,hv,h⟩ huv
    exact ⟨I,D,S,hs,hv, fun f hf hd => huv (h f hf hd)⟩
  inter_sets := by
    rintro U V ⟨I,D,S,hs,hv,h⟩ ⟨J,E,R,hr,hw,k⟩
    let i : I → ↥(I ∪ J) := fun a => ⟨a, Finset.mem_union_left _ a.property⟩
    let j : J → ↥(I ∪ J) := fun a => ⟨a, Finset.mem_union_right _ a.property⟩
    refine ⟨I ∪ J, D ∪ E, _, (hs.preimage_comp i).inter (hr.preimage_comp j),
      ⟨hv, hw⟩, ?_⟩
    rintro f ⟨hf,hg⟩ hd
    exact ⟨h f hf (fun a ha e => hd (i a) ha (Finset.mem_union_left _ e)),
      k f hg (fun a ha e => hd (j a) ha (Finset.mem_union_right _ e))⟩

lemma proper {A : L.Substructure M} (ha : ClosedOver A) : (nearId A).NeBot := by
  classical
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot]
  rintro ⟨I,D,S,hs,hv,h⟩
  obtain ⟨x,hx,hd⟩ := avoid ha (fun j : {i : I // i.val ∉ A} => j.val)
    hs Subtype.val hv (fun j => j.property) D
  let f (a : M) := if e : a ∈ I then x ⟨a,e⟩ else a
  have eq (i : I) : f i.val = x i := by simp [f, i.property]
  exact h f (by rw [show f ∘ Subtype.val = x from funext eq]; exact hx)
    (fun i hi => by rw [eq]; exact hd ⟨i,hi⟩)

lemma keep (A : L.Substructure M) [Finite I] {S : Set (I → M)}
    (hs : (A : Set M).Definable L S) (x : I → M) (hx : x ∈ S) :
    ∀ᶠ f in nearId A, f ∘ x ∈ S := by
  classical
  let K := (finite_range x).toFinset
  let i : I → K := fun j => ⟨x j, by simp [K]⟩
  exact ⟨K, ∅, _, hs.preimage_comp i, hx, fun _ h _ => h⟩

lemma move (A : L.Substructure M) (x y : M) (hx : x ∉ A) :
    ∀ᶠ f in nearId A, f x ≠ y := by
  classical
  exact ⟨{x}, {y}, univ, definable_univ, mem_univ _, fun f _ h e =>
    h ⟨x, by simp⟩ hx (Finset.mem_singleton.mpr e)⟩

lemma fixBase (A : L.Substructure M) (x : M) (hx : x ∈ A) :
    ∀ᶠ f in nearId A, f x = x :=
  keep A (S := {w : Fin 1 → M | w 0 ∈ ({x} : Set M)})
    (Definable.singleton_of_mem L (A := (A : Set M)) hx) (fun _ => x) rfl

variable [Nonempty M]

abbrev Power (M : Type) (u : Ultrafilter (M → M)) :=
  (u : Filter (M → M)).Product (fun _ => M)

def liftMap (u : Ultrafilter (M → M)) (b : (M → M) → M → M)
    (hb : ∀ (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → M),
      ∀ᶠ f in (u : Filter (M → M)), φ.Realize (b f ∘ x) ↔ φ.Realize x) :
    L.ElementaryEmbedding M (Power M u) where
  toFun x := (fun f => b f x : Power M u)
  map_formula' := by
    intro n φ x
    refine (Ultraproduct.realize_formula_cast (M := fun _ : M → M => M)
      (u := u) φ (fun i f => b f (x i))).trans ?_
    exact (eventually_congr (hb n φ x)).trans eventually_const

omit [Nonempty M] in
lemma preserve (A : L.Substructure M) (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → M) :
    ∀ᶠ f in nearId A, φ.Realize (f ∘ x) ↔ φ.Realize x := by
  have hs : (A : Set M).Definable L (Set.ofPred φ.Realize : Set (Fin n → M)) :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (empty_subset _)
  by_cases h : φ.Realize x
  · exact (keep A hs x h).mono fun _ hf => iff_of_true hf h
  · exact (keep A hs.compl x h).mono fun _ hf => iff_of_false hf h

end Separation

open Separation

theorem OMA.solution : type_of% @OMA.S_mo_58649_c2.main := by
  intro L T _ M inst nonemptyM modelM A B C hB hC ha _ _
  let := proper ha
  let u := Ultrafilter.of (nearId A)
  have hu : (u : Filter (M → M)) ≤ nearId A := Ultrafilter.of_le _
  let e : L.ElementaryEmbedding M (Power M u) :=
    liftMap u id (fun n φ x => (preserve A n φ x).filter_mono hu)
  let d : L.ElementaryEmbedding M (Power M u) :=
    liftMap u (fun _ => id) (fun _ _ _ => Eventually.of_forall fun _ => Iff.rfl)
  let f := e.toEmbedding.comp B.subtype
  let g := d.toEmbedding.comp C.subtype
  have agree (a : A) : f (A.inclusion hB a) = g (A.inclusion hC a) := by
    change (fun t : M → M => t a.val : Power M u) = (fun _ : M → M => a.val : Power M u)
    exact Quotient.sound ((fixBase A a.val a.property).filter_mono hu)
  refine ⟨Power M u, inferInstance, inferInstance, (e.theory_model_iff T).mp modelM,
    f, g, agree, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨b,rfl⟩,⟨c,hc⟩⟩
    have hb : b.val ∈ A := by
      by_contra hn
      have eq : (fun t : M → M => t b.val : Power M u) = (fun _ : M → M => c.val : Power M u) :=
        hc.symm
      have he : ∀ᶠ t in (u : Filter (M → M)), t b.val = c.val := Quotient.exact eq
      obtain ⟨_,ht,hn'⟩ := (he.and ((move A b.val c.val hn).filter_mono hu)).exists
      exact hn' ht
    exact ⟨⟨b.val,hb⟩, rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,rfl⟩, ⟨_,(agree a).symm⟩⟩
