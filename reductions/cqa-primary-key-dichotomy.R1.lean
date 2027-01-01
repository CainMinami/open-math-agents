import OMAStatements.S_cqa_primary_key_dichotomy

-- Reduction cqa-primary-key-dichotomy.R1
-- Credit: @winsid96

/-!
# Consistent query answering under primary keys

The reduction has four open steps. H1 and H2 concern the supplied
Turing machine model. H3 concerns hardness without self-joins. H4
is the residual classification for queries with self-joins.

* Query.normalize compares queries on all consistent structures.
  Query.pad transfers hardness from a component even if components
  share symbols. Query.colors_certain interprets fresh relation
  symbols by tagging values and inverting an endomorphism.
* Code.lift realizes both database maps on self-delimiting strings.
* Table.upper uses one bit per row for a counter-repair. Table.dual
  characterizes a failed bounded search by a family of positions.
* Agreement.sharpen retains a minimal union of blocks and reserves
  any b blocks before allowing occurrences to use separate repairs.
  Agreement.shared_conflict locates a necessary disagreement.
* Code.connected combines the two width tests. Code.components
  and result then recover the arbitrary query.

The width test is Algorithm 1 of Figueira, Padmanabha, Segoufin and
Sirangelo, LMCS 2025, https://arxiv.org/abs/2301.08482. The tagging
argument builds on the two-atom construction in Proposition 4.1 of
Padmanabha, Segoufin and Sirangelo, PODS 2024,
https://arxiv.org/abs/2309.12059.
-/

namespace OMA.R_cqa_primary_key_dichotomy_R1

open OMA.S_cqa_primary_key_dichotomy

/-- Machine closure needed below. A functional rational relation is
a partial finite-state translation. Outside its domain use the empty
string, which the target language must reject. -/
def H1 : Prop :=
  let R := List Bool → List Bool → Prop
  let rat (T : R) :=
    ∀ G : R → Prop,
      (∀ a b, G (fun x y => x = a ∧ y = b)) →
      (∀ A B, G A → G B → G (fun x y => A x y ∨ B x y)) →
      (∀ A B, G A → G B →
        G (fun x y => ∃ a b c d, A a b ∧ B c d ∧ x = a ++ c ∧ y = b ++ d)) →
      (∀ (α : Type) (P : α → Prop) (f g : α → List Bool),
        G (fun x y => ∃ t, P t ∧ x = f t ∧ y = g t) →
        G (fun x y => ∃ l : List α, (∀ t ∈ l, P t) ∧ x = l.flatMap f ∧ y = l.flatMap g)) →
      (∀ (k : ℕ) (A : Fin k → R), (∀ i, G (A i)) → G (fun x y => ∃ i, A i x y)) →
      G T
  (∀ L M, InP L → InP M → InP (L ∩ M)) ∧
  ∀ T, rat T → (∀ x y z, T x y → T x z → y = z) →
    ∀ (L M : Set (List Bool)), [] ∉ M →
      (∀ x, x ∈ L ↔ ∃ y, T x y ∧ y ∈ M) →
      ∀ K, PolyReduces K L → PolyReduces K M

/-- A machine lemma for finite tables. The registers initially hold
the input, an optional marked subinstance and the current state.
Local tests may inspect fixed joins and key projections, read the
previous round or quantify over rows and bounded subsets. An update
only inserts states. In certificate mode the input is paired with a
row mask and the verifier also accepts a malformed database. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ar : Fin n → ℕ) (k : ℕ),
    let F := Finset (Term n)
    let R := (ℕ → F) → (F → Prop) → Prop
    let push (x : F) (e : ℕ → F) := fun i : ℕ => if i = 0 then x else e (i-1)
    ∀ A : R, (∀ G : R → Prop,
      (∀ q i, G (fun e _ => Satisfies q (e i))) →
      (∀ key i j, G (fun e _ => ∀ u ∈ e i, ∀ v ∈ e j, KeyEqual key u v)) →
      (∀ i j, G (fun e _ => e i = e j)) →
      (∀ i j l, G (fun e _ => e i ⊆ e j ∪ e l)) →
      (∀ i, G (fun e W => W (e i))) →
      (∀ P Q, G P → G Q → G (fun e W => P e W ∧ Q e W)) →
      (∀ P Q, G P → G Q → G (fun e W => P e W → Q e W)) →
      (∀ P Q, G P → G Q → G (fun e W => P e W ∨ Q e W)) →
      (∀ P, G P → G (fun e W => ¬P e W)) →
      (∀ i P, G P → G (fun e W => ∀ x ∈ e i, P (push {x} e) W)) →
      (∀ i P, G P → G (fun e W => ∃ x ∈ e i, P (push {x} e) W)) →
      (∀ i P, G P → G (fun e W => ∃ s ⊆ e i, s.card ≤ k ∧ P (push s e) W)) →
      G A) →
    let test (D C : F) :=
      let step := fun (W : F → Prop) S =>
        W S ∨ S ⊆ D ∧ S.card ≤ k ∧ A (push D (push C (fun _ => S))) W
      step^[(D.card+1)^k] (fun _ => False) ∅
    let valid w (l : List (Term n)) := (∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w
    InP {w | ∃ l, valid w l ∧ test l.toFinset ∅} ∧
    InP {z | ∃ w c, pairEnc w c = z ∧
      (¬(∃ l, valid w l) ∨ ∃ l, valid w l ∧ c.length = l.length ∧
        test l.toFinset (((l.zip c).filter Prod.snd).map Prod.fst).toFinset)}

/-- The hardness direction for self-join-free queries. Failure at
width equal to the query size is enough. See Theorems 4.4 and 5.14
of Figueira, Padmanabha, Segoufin and Sirangelo. -/
def H3 : Prop :=
  ∀ (n : ℕ) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ),
    (∀ R, ∀ i ∈ key R, i < ar R) →
    ∀ q : List (Term n), (∀ u ∈ q, u.2.length = ar u.1) →
      (q.map Prod.fst).Nodup →
      (∃ D : Finset (Term n), (∀ u ∈ D, u.2.length = ar u.1) ∧ Certain key q D ∧
        ∃ L : Finset (Term n) → Prop, L ∅ ∧
          ∀ S, L S → S ⊆ D → S.card ≤ q.length →
            ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
              ∀ T ⊆ insert v S, T.card ≤ q.length → L T) →
      ∀ K, InCoNP K → PolyReduces K (CertainLang ar key q)

/-- The remaining classification. A connected self-joining core has
an exact width test after splitting. It admits arbitrarily large
obstructions before splitting. They can be taken minimal under
deletion of blocks. For any b designated blocks, one repair per atom
can agree there and yet jointly avoid every match of the query. -/
def H4 : Prop :=
  let lose := fun (n : ℕ) (key : Fin n → Finset ℕ) (q : List (Term n))
      (k : ℕ) (D : Finset (Term n)) =>
    ∃ L : Finset (Term n) → Prop, L ∅ ∧
      ∀ S, L S → S ⊆ D → S.card ≤ k →
        ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
          ∀ T ⊆ insert v S, T.card ≤ k → L T
  ∀ (n : ℕ) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ),
    (∀ R, ∀ i ∈ key R, i < ar R) →
    ∀ p : Finset (Term n), (∀ u ∈ p, u.2.length = ar u.1) →
      IsRepair key p p →
      (∀ s ⊆ p, Satisfies p.toList s → p ⊆ s) →
      (∀ c ⊂ p, c.Nonempty → ∃ u ∈ c, ∃ v ∈ p \ c, ∃ i ∈ u.2, i ∈ v.2) →
      (∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ u.1 = v.1) →
      let a := fun i : Fin p.card => (p.equivFin.symm i).val
      let q := List.ofFn fun i => (i,(a i).2)
      let shared := fun (i : Fin p.card) (j : ℕ) =>
        j ∉ key (a i).1 ∧ ∃ x, (a i).2[j]? = some x ∧
          ∃ h, ∃ l : ℕ, (i ≠ h ∨ j ≠ l) ∧ (a h).2[l]? = some x
      let k := fun i => key (a i).1
      (∀ E : Finset (Term p.card), (∀ u ∈ E, u.2.length = ar (a u.1).1) →
        Certain k q E → ¬lose _ k q q.length E) →
      (∀ b : ℕ, ∃ D : Finset (Term n), (∀ u ∈ D, u.2.length = ar u.1) ∧
        Certain key p.toList D ∧ lose _ key p.toList (b + q.length) D ∧
        (∀ V ⊂ D, (∀ u ∈ V, ∀ v ∈ D, KeyEqual key u v → v ∈ V) →
          ¬Certain key p.toList V) ∧
        ∀ U ⊆ D, U.card ≤ b →
          ∃ r : Fin p.card → Finset (Term n), (∀ i, IsRepair key D (r i)) ∧
            (∀ u ∈ U, ∃ v ∈ D, KeyEqual key u v ∧ ∀ i, v ∈ r i) ∧
            (¬∃ μ : ℕ → ℕ, ∀ i, ((a i).1,(a i).2.map μ) ∈ r i) ∧
            ∃ i h j l, i ≠ h ∧ shared i j ∧ shared h l ∧
              ∃ v ∈ r i, ∃ w ∈ r h, v.1 = (a i).1 ∧ w.1 = (a h).1 ∧
                KeyEqual key v w ∧ v.2[j]? ≠ w.2[j]?) →
      InP (CertainLang ar key p.toList) ∨
        ∀ K, InCoNP K → PolyReduces K (CertainLang ar key p.toList)

namespace Query

variable {n : ℕ} {ar : Fin n → ℕ} {key : Fin n → Finset ℕ} {u v w : Term n}
  {p c d D r : Finset (Term n)}

lemma same (key : Fin n → Finset ℕ) (u : Term n) : KeyEqual key u u :=
  ⟨rfl, fun _ _ => rfl⟩

lemma swap (h : KeyEqual key u v) : KeyEqual key v u :=
  ⟨h.1.symm, fun i hi => (h.2 i (by rw [h.1]; exact hi)).symm⟩

lemma chain (h : KeyEqual key u v) (g : KeyEqual key v w) : KeyEqual key u w :=
  ⟨h.1.trans g.1, fun i hi => (h.2 i hi).trans (g.2 i (by rw [← h.1]; exact hi))⟩

lemma rename_key (f : ℕ → ℕ) (h : KeyEqual key u v) :
    KeyEqual key (u.1, u.2.map f) (v.1, v.2.map f) := by
  refine ⟨h.1, fun i hi => ?_⟩
  simp only [List.getElem?_map, h.2 i hi]

lemma reflect_key {f : ℕ → ℕ} (hf : Function.Injective f)
    (h : KeyEqual key (u.1, u.2.map f) (v.1, v.2.map f)) : KeyEqual key u v := by
  refine ⟨h.1, fun i hi => Option.map_injective hf ?_⟩
  simpa only [List.getElem?_map] using h.2 i hi

lemma unique_key (h : IsRepair key D r) (a : u ∈ r) (b : v ∈ r)
    (e : KeyEqual key u v) : u = v :=
  (h.2 u (h.1 a)).unique ⟨a, same key u⟩ ⟨b, e⟩

lemma repair_iff :
    IsRepair key D r ↔ r ⊆ D ∧
      (∀ u ∈ D, ∃ v ∈ r, KeyEqual key u v) ∧
      (∀ u ∈ r, ∀ v ∈ r, KeyEqual key u v → u = v) := by
  constructor
  · exact fun h => ⟨h.1, fun u hu => (h.2 u hu).exists, fun _ a _ b => unique_key h a b⟩
  rintro ⟨sub,total,unq⟩
  refine ⟨sub, fun u hu => ?_⟩
  obtain ⟨v,hv,e⟩ := total u hu
  exact ⟨v,⟨hv,e⟩,fun t ht => unq t ht.1 v hv (chain (swap ht.2) e)⟩

lemma consistent :
    IsRepair key p p ↔ ∀ u ∈ p, ∀ v ∈ p, KeyEqual key u v → u = v := by
  rw [repair_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨fun _ a => a, fun u a => ⟨u,a,same key u⟩,h⟩⟩

lemma clean (h : IsRepair key D r) : IsRepair key r r :=
  consistent.mpr (repair_iff.mp h).2.2

lemma restrict (h : c ⊆ p) (g : Satisfies p.toList D) : Satisfies c.toList D := by
  obtain ⟨f,hf⟩ := g
  exact ⟨f,fun u hu => hf u (Finset.mem_toList.mpr (h (Finset.mem_toList.mp hu)))⟩

lemma compose (h : Satisfies p.toList c) (g : Satisfies c.toList D) :
    Satisfies p.toList D := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨m ∘ f,fun u hu => ?_⟩
  simpa only [List.map_map] using hm _ (Finset.mem_toList.mpr (hf u hu))

lemma self (p : Finset (Term n)) : Satisfies p.toList p := by
  exact ⟨id, fun u hu => by simpa using Finset.mem_toList.mp hu⟩

/-- One valuation represents exactly the equalities shared by a family of valuations. -/
lemma simultaneous (V : (ℕ → ℕ) → Prop) :
    ∃ f : ℕ → ℕ, (∀ m, V m → m ∘ f = m) ∧
      ∀ x y : List ℕ, x.length = y.length →
        (∀ m, V m → x.map m = y.map m) → x.map f = y.map f := by
  classical
  let C := fun i => { j : ℕ | ∀ m, V m → m i = m j }
  let pick := fun S : Set ℕ => if h : S.Nonempty then h.choose else 0
  let f := fun i => pick (C i)
  have member (i : ℕ) : f i ∈ C i := by
    have h : (C i).Nonempty := ⟨i,fun _ _ => rfl⟩
    change pick (C i) ∈ C i
    simp only [pick, dif_pos h]
    exact h.choose_spec
  refine ⟨f, fun m hm => funext (fun i => (member i m hm).symm), ?_⟩
  intro x
  induction x with
  | nil =>
    intro y h _
    cases y <;> simp_all
  | cons i x ih =>
    intro y h e
    cases y with
    | nil => simp at h
    | cons j y =>
      have pair (m) (hm : V m) : m i = m j ∧ x.map m = y.map m := by
        simpa only [List.map_cons, List.cons.injEq] using e m hm
      have eq : C i = C j := by
        apply Set.ext
        intro k
        exact ⟨fun a m hm => (pair m hm).1.symm.trans (a m hm),
          fun a m hm => (pair m hm).1.trans (a m hm)⟩
      exact congrArg₂ List.cons (congrArg pick eq)
        (ih y (Nat.succ.inj h) (fun m hm => (pair m hm).2))

/-- A single identification step. All keys involved belong to atoms of
the same arity. Terms on the two sides may share variables. -/
lemma identify (wt : ∀ t ∈ p, t.2.length = ar t.1)
    (hu : u ∈ p) (hv : v ∈ p) (ne : u ≠ v) (e : KeyEqual key u v) :
    ∃ s : Finset (Term n), s.card < p.card ∧ (∀ t ∈ s, t.2.length = ar t.1) ∧
      ∀ r, IsRepair key r r → (Satisfies s.toList r ↔ Satisfies p.toList r) := by
  let V := fun m : ℕ → ℕ => ∃ r : Finset (Term n), IsRepair key r r ∧
    ∀ t ∈ p, (t.1, t.2.map m) ∈ r
  obtain ⟨f,keep,force⟩ := simultaneous V
  let F := fun t : Term n => (t.1, t.2.map f)
  have eq : F u = F v := by
    refine Prod.ext e.1 (force _ _ ?_ ?_)
    · exact (wt u hu).trans ((congrArg ar e.1).trans (wt v hv).symm)
    · rintro m ⟨s,hs,g⟩
      exact congrArg Prod.snd (unique_key hs (g u hu) (g v hv) (rename_key m e))
  let s := (p.erase u).image F
  have sat : Satisfies p.toList s := by
    refine ⟨f, fun t ht => ?_⟩
    change F t ∈ (p.erase u).image F
    by_cases h : t = u
    · rw [h,eq]
      exact Finset.mem_image_of_mem F (Finset.mem_erase.mpr ⟨Ne.symm ne,hv⟩)
    exact Finset.mem_image_of_mem F (Finset.mem_erase.mpr ⟨h,Finset.mem_toList.mp ht⟩)
  refine ⟨s, lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hu), ?_,
    fun r hr => ⟨compose sat, ?_⟩⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact (List.length_map ..).trans (wt z (Finset.mem_of_mem_erase hz))
  · rintro ⟨m,hm⟩
    have g (t) (h : t ∈ p) := hm t (Finset.mem_toList.mpr h)
    have fixed := keep m ⟨r,hr,g⟩
    refine ⟨m, fun t ht => ?_⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ht)
    change (z.1, (z.2.map f).map m) ∈ r
    rw [List.map_map, fixed]
    exact g z (Finset.mem_of_mem_erase hz)

/-- Any query is equivalent on every repair to a well-formed
key-consistent core. The core is characterized by the absence of a
homomorphism to any proper subinstance. -/
lemma normalize (key : Fin n → Finset ℕ) (q : List (Term n))
    (wt : ∀ t ∈ q, t.2.length = ar t.1) :
    ∃ p : Finset (Term n), (∀ t ∈ p, t.2.length = ar t.1) ∧ IsRepair key p p ∧
      (∀ s ⊆ p, Satisfies p.toList s → p ⊆ s) ∧
      ∀ r, IsRepair key r r → (Satisfies p.toList r ↔ Satisfies q r) := by
  classical
  let V := fun s : Finset (Term n) => (∀ t ∈ s, t.2.length = ar t.1) ∧
    ∀ r, IsRepair key r r → (Satisfies s.toList r ↔ Satisfies q r)
  have exists_size : ∃ m, ∃ s, V s ∧ s.card = m := by
    refine ⟨_, q.toFinset, ⟨fun t h => wt t (List.mem_toFinset.mp h), fun r _ => ?_⟩, rfl⟩
    simp only [Satisfies, Finset.mem_toList, List.mem_toFinset]
  obtain ⟨p,⟨hp,eq⟩,size⟩ := Nat.find_spec exists_size
  have minimal (s : Finset (Term n)) (small : s.card < p.card)
      (ok : ∀ t ∈ s, t.2.length = ar t.1)
      (rel : ∀ r, IsRepair key r r → (Satisfies s.toList r ↔ Satisfies p.toList r)) :
      False := by
    have good : V s := ⟨ok,fun r h => (rel r h).trans (eq r h)⟩
    exact (not_lt_of_ge (Nat.find_min' exists_size ⟨s,good,rfl⟩)) (size ▸ small)
  refine ⟨p,hp,consistent.mpr ?_,?_,eq⟩
  · intro u hu v hv e
    by_contra h
    obtain ⟨s,lt,ok,rel⟩ := identify hp hu hv h e
    exact minimal s lt ok rel
  · intro s sub hom
    by_contra bad
    have ss : s ⊂ p := ⟨sub,bad⟩
    exact minimal s (Finset.card_lt_card ss) (fun t ht => hp t (sub ht))
      (fun _ _ => ⟨compose hom, restrict sub⟩)

lemma language (ar : Fin n → ℕ) {q q' : List (Term n)}
    (rel : ∀ r, IsRepair key r r → (Satisfies q r ↔ Satisfies q' r)) :
    CertainLang ar key q = CertainLang ar key q' := by
  have point (D) : Certain key q D ↔ Certain key q' D := by
    exact ⟨fun h r hr => (rel r (clean hr)).mp (h r hr),
      fun h r hr => (rel r (clean hr)).mpr (h r hr)⟩
  ext w
  simp only [CertainLang, Set.mem_ofPred_eq, point]

lemma enlarge (h : c ⊆ p) (g : Satisfies D.toList c) : Satisfies D.toList p := by
  obtain ⟨f,hf⟩ := g
  exact ⟨f,fun u hu => h (hf u hu)⟩

/- Disjoint sets of variables permit the two valuations to be pasted.
They need not use disjoint sets of relation symbols. -/
section Parts

lemma paste
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (sep : ∀ u ∈ c, ∀ v ∈ d, ∀ i ∈ u.2, i ∉ v.2)
    (x : Satisfies c.toList r) (y : Satisfies d.toList r) :
    Satisfies p.toList r := by
  classical
  obtain ⟨f,hf⟩ := x
  obtain ⟨g,hg⟩ := y
  let first (i : ℕ) := ∃ u ∈ c, i ∈ u.2
  let h := fun i => if first i then f i else g i
  refine ⟨h, fun u hu => ?_⟩
  rcases (parts u).mp (Finset.mem_toList.mp hu) with a | b
  · have e : u.2.map h = u.2.map f :=
      List.map_congr_left (fun i hi => if_pos (show first i from ⟨u,a,hi⟩))
    rw [e]
    exact hf u (Finset.mem_toList.mpr a)
  · have e : u.2.map h = u.2.map g := by
      apply List.map_congr_left
      intro i hi
      have no : ¬first i := by
        rintro ⟨v,hv,vi⟩
        exact sep v hv u b i vi hi
      exact if_neg no
    rw [e]
    exact hg u (Finset.mem_toList.mpr b)

lemma certain_parts
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (sep : ∀ u ∈ c, ∀ v ∈ d, ∀ i ∈ u.2, i ∉ v.2) :
    Certain key p.toList D ↔ Certain key c.toList D ∧ Certain key d.toList D := by
  have l : c ⊆ p := fun u h => (parts u).mpr (.inl h)
  have s : d ⊆ p := fun u h => (parts u).mpr (.inr h)
  exact ⟨fun g => ⟨fun r hr => restrict l (g r hr), fun r hr => restrict s (g r hr)⟩,
    fun g r hr => paste parts sep (g.1 r hr) (g.2 r hr)⟩

lemma subcore
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (apart : ∀ u ∈ c, u ∉ d)
    (sep : ∀ u ∈ c, ∀ v ∈ d, ∀ i ∈ u.2, i ∉ v.2)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s) :
    ∀ s ⊆ c, Satisfies c.toList s → c ⊆ s := by
  intro s sub hom
  have sub' : s ∪ d ⊆ p := by
    intro u h
    exact (parts u).mpr ((Finset.mem_union.mp h).imp_left (fun hu => sub hu))
  have g := paste parts sep
    (enlarge (show s ⊆ s ∪ d from Finset.subset_union_left) hom)
    (enlarge Finset.subset_union_right (self d))
  intro u h
  exact (Finset.mem_union.mp (core _ sub' g ((parts u).mpr (.inl h)))).resolve_right (apart u h)

end Parts

/- Projecting away unused symbols removes whole key classes. -/
lemma has_repair (key : Fin n → Finset ℕ) (D : Finset (Term n)) :
    ∃ r, IsRepair key D r := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨∅,consistent.mpr (by simp)⟩
  | @insert t D _ ih =>
    obtain ⟨r,h⟩ := ih
    by_cases old : ∃ v ∈ r, KeyEqual key t v
    · refine ⟨r,repair_iff.mpr ⟨h.1.trans (Finset.subset_insert _ _),?_,(repair_iff.mp h).2.2⟩⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact old
      exact (h.2 u hu).exists
    · refine ⟨insert t r,repair_iff.mpr ⟨Finset.insert_subset_insert t h.1,?_,?_⟩⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | a
        · exact ⟨u,Finset.mem_insert_self ..,same key u⟩
        obtain ⟨v,hv,e⟩ := (h.2 u a).exists
        exact ⟨v, Finset.mem_insert_of_mem hv, e⟩
      intro u hu v hv e
      rcases Finset.mem_insert.mp hu with a | a <;>
        rcases Finset.mem_insert.mp hv with b | b
      · exact a.trans b.symm
      · exact (old ⟨v,b,a ▸ e⟩).elim
      · exact (old ⟨u,a,b ▸ swap e⟩).elim
      · exact unique_key h a b e

lemma combine {A B s : Finset (Term n)} (x : IsRepair key A r) (y : IsRepair key B s)
    (apart : ∀ u ∈ A, ∀ v ∈ B, ¬KeyEqual key u v) : IsRepair key (A ∪ B) (r ∪ s) := by
  refine repair_iff.mpr ⟨Finset.union_subset_union x.1 y.1,?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨v,hv,e⟩ := (x.2 u h).exists
      exact ⟨v,Finset.mem_union_left _ hv,e⟩
    obtain ⟨v,hv,e⟩ := (y.2 u h).exists
    exact ⟨v,Finset.mem_union_right _ hv,e⟩
  intro u hu v hv e
  rcases Finset.mem_union.mp hu with a | a <;>
    rcases Finset.mem_union.mp hv with b | b
  · exact unique_key x a b e
  · exact (apart u (x.1 a) v (y.1 b) e).elim
  · exact (apart v (x.1 b) u (y.1 a) (swap e)).elim
  · exact unique_key y a b e

lemma only_symbols (S : Finset (Fin n)) (h : IsRepair key D r) :
    IsRepair key (D.filter fun u => u.1 ∈ S) (r.filter fun u => u.1 ∈ S) := by
  refine repair_iff.mpr ⟨Finset.filter_subset_filter _ h.1,?_,?_⟩
  · intro u hu
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hu
    obtain ⟨v,hv,e⟩ := (h.2 u a).exists
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,e.1 ▸ b⟩,e⟩
  exact fun _ a _ b => unique_key h (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp b).1

lemma project (S : Finset (Fin n)) (used : ∀ u ∈ c, u.1 ∈ S) :
    Certain key c.toList D ↔ Certain key c.toList (D.filter fun u => u.1 ∈ S) := by
  constructor
  · intro h r hr
    obtain ⟨s,hs⟩ := has_repair key (D.filter fun u => u.1 ∉ S)
    have both := combine hr hs (by
      intro u hu v hv e
      exact (Finset.mem_filter.mp hv).2 (e.1 ▸ (Finset.mem_filter.mp hu).2))
    have eq : D.filter (fun u => u.1 ∈ S) ∪ D.filter (fun u => u.1 ∉ S) = D := by
      ext u
      by_cases e : u.1 ∈ S <;> simp [e]
    rw [eq] at both
    obtain ⟨m,hm⟩ := h _ both
    refine ⟨m,fun u hu => (Finset.mem_union.mp (hm u hu)).resolve_right ?_⟩
    exact fun a => (Finset.mem_filter.mp (hs.1 a)).2 (used u (Finset.mem_toList.mp hu))
  intro h r hr
  obtain ⟨m,hm⟩ := h _ (only_symbols S hr)
  exact ⟨m,fun u hu => (Finset.mem_filter.mp (hm u hu)).1⟩

section Tags

variable {f g : ℕ → ℕ} {F : Term n → Term n}

lemma recover
    (shape : ∀ t, F t = (t.1, t.2.map f))
    (inv : Function.LeftInverse g f)
    (t : Term n) : ((F t).1, (F t).2.map g) = t := by
  rw [shape]
  change (t.1, (t.2.map f).map g) = t
  rw [List.map_map, show g ∘ f = id from funext inv, List.map_id]

lemma rename_repair
    (shape : ∀ t, F t = (t.1, t.2.map f))
    (inv : Function.LeftInverse g f) :
    IsRepair key (D.image F) (r.image F) ↔ IsRepair key D r := by
  have inj : Function.Injective F :=
    Function.LeftInverse.injective (g := fun t : Term n => (t.1,t.2.map g))
      (recover shape inv)
  have keys (a b : Term n) : KeyEqual key (F a) (F b) ↔ KeyEqual key a b := by
    rw [shape,shape]
    exact ⟨reflect_key inv.injective,rename_key f⟩
  rw [repair_iff, repair_iff, Finset.image_subset_image_iff inj]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨total,unq⟩
    constructor
    · intro t h
      obtain ⟨v,hv,e⟩ := total (F t) (Finset.mem_image_of_mem F h)
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨u,hu,(keys t u).mp e⟩
    exact fun a ha b hb e => inj (unq _ (Finset.mem_image_of_mem F ha)
      _ (Finset.mem_image_of_mem F hb) ((keys a b).mpr e))
  rintro ⟨total,unq⟩
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v,hv,e⟩ := total u hu
    exact ⟨F v, Finset.mem_image_of_mem F hv,(keys u v).mpr e⟩
  intro a ha b hb e
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  exact congrArg F (unq u hu v hv ((keys u v).mp e))

lemma rename_eval
    (shape : ∀ t, F t = (t.1, t.2.map f))
    (inv : Function.LeftInverse g f) : Satisfies p.toList (r.image F) ↔ Satisfies p.toList r := by
  have back : Satisfies (r.image F).toList r := by
    refine ⟨g, fun t ht => ?_⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ht)
    rwa [recover shape inv]
  have forth : Satisfies r.toList (r.image F) := by
    refine ⟨f, fun t ht => ?_⟩
    rw [← shape]
    exact Finset.mem_image_of_mem F (Finset.mem_toList.mp ht)
  exact ⟨fun h => compose h back,fun h => compose h forth⟩

lemma rename_certain
    (shape : ∀ t, F t = (t.1, t.2.map f))
    (inv : Function.LeftInverse g f) :
    Certain key p.toList (D.image F) ↔ Certain key p.toList D := by
  constructor
  · intro h r hr
    exact (rename_eval shape inv).mp (h _ ((rename_repair shape inv).mpr hr))
  intro h r hr
  obtain ⟨s,_,rfl⟩ := Finset.subset_image_iff.mp hr.1
  exact (rename_eval shape inv).mpr (h _ ((rename_repair shape inv).mp hr))

end Tags

/-- Adding a consistent set on disjoint key classes has no effect
on the choices a repair must make. -/
lemma fixed_part {B : Finset (Term n)}
    (ok : IsRepair key B B) (apart : ∀ u ∈ D, ∀ v ∈ B, ¬KeyEqual key u v) :
    IsRepair key (D ∪ B) r ↔ ∃ s, IsRepair key D s ∧ r = s ∪ B := by
  constructor
  · intro h
    have must : B ⊆ r := by
      intro u hu
      obtain ⟨v,hv,e⟩ := (h.2 u (Finset.mem_union_right D hu)).exists
      rcases Finset.mem_union.mp (h.1 hv) with a | b
      · exact (apart _ a _ hu (swap e)).elim
      rwa [unique_key ok hu b e]
    refine ⟨r ∩ D,repair_iff.mpr ⟨Finset.inter_subset_right,?_,?_⟩,?_⟩
    · intro u hu
      obtain ⟨v,hv,e⟩ := (h.2 u (Finset.mem_union_left B hu)).exists
      have t := (Finset.mem_union.mp (h.1 hv)).resolve_right (fun b => apart _ hu _ b e)
      exact ⟨v, Finset.mem_inter.mpr ⟨hv,t⟩,e⟩
    · exact fun _ a _ b => unique_key h (Finset.mem_inter.mp a).1 (Finset.mem_inter.mp b).1
    · apply Finset.Subset.antisymm
      · intro u hu
        rcases Finset.mem_union.mp (h.1 hu) with a | b
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu,a⟩)
        exact Finset.mem_union_right _ b
      exact Finset.union_subset Finset.inter_subset_left must
  rintro ⟨s,hs,rfl⟩
  exact combine hs ok apart

section Padding

variable {odd even : Term n → Term n}

lemma avoid
    (left : ∀ t, odd t = (t.1,t.2.map fun i => 2*i+1))
    (right : ∀ t, even t = (t.1,t.2.map fun i => 2*i))
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (apart : ∀ u ∈ c, u ∉ d)
    (hk : ∀ R, ∀ i ∈ key R, i < ar R)
    (wt : ∀ t ∈ p, t.2.length = ar t.1) (ok : IsRepair key p p)
    (used : ∀ t ∈ D, t.1 ∈ c.image Prod.fst) :
    ∀ u ∈ D.image odd, ∀ v ∈ d.image even, ¬KeyEqual key u v := by
  intro u hu v hv e
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  have hbp := (parts b).mpr (.inr hb)
  obtain ⟨z,hz,hza⟩ := Finset.mem_image.mp (used a ha)
  rw [left,right] at e
  have name : z.1 = b.1 := hza.trans e.1
  have empty (i : ℕ) (hi : i ∈ key z.1) : False := by
    have lb : i < b.2.length := by rw [wt b hbp, ← name]; exact hk _ _ hi
    have eq := e.2 i (hza ▸ hi)
    simp only [List.getElem?_map, List.getElem?_eq_getElem lb] at eq
    cases h : a.2[i]? <;> simp only [h, Option.map_none, Option.map_some, Option.some.injEq] at eq
    · contradiction
    · omega
  have line : KeyEqual key z b := ⟨name,fun i hi => (empty i hi).elim⟩
  have g := unique_key ok ((parts z).mpr (.inl hz)) hbp line
  exact apart z hz (g.symm ▸ hb)

/-- Read an answer back from the tagged union. If even one atom
of c uses a fact from d, keep the variables sent to odd values fixed
and decode the even values. This would map the core into itself while
missing that atom. This argument works even when c is disconnected. -/
lemma no_mix
    (left : ∀ t, odd t = (t.1,t.2.map fun i => 2*i+1))
    (right : ∀ t, even t = (t.1,t.2.map fun i => 2*i))
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (apart : ∀ u ∈ c, u ∉ d)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    (sat : Satisfies p.toList (D.image odd ∪ d.image even)) :
    Satisfies c.toList (D.image odd) := by
  classical
  obtain ⟨m,hm⟩ := sat
  let F := fun t : Term n => (t.1,t.2.map m)
  let g := fun i => if m i % 2 = 0 then m i / 2 else i
  have one (t : Term n) (a : F t ∈ D.image odd) : (t.1, t.2.map g) = t := by
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp a
    rw [left] at eq
    have letters : v.2.map (fun i => 2*i+1) = t.2.map m := congrArg Prod.snd eq
    have fixed : t.2.map g = t.2.map id := by
      apply List.map_congr_left
      intro i hi
      have hit : m i ∈ t.2.map m := List.mem_map.mpr ⟨i,hi,rfl⟩
      rw [← letters] at hit
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hit
      exact if_neg (show m i % 2 ≠ 0 by omega)
    rw [fixed,List.map_id]
  have two (t : Term n) (a : F t ∈ d.image even) : (t.1, t.2.map g) ∈ d := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp a
    have letters : v.2.map (fun i => 2*i) = t.2.map m := by
      rw [right] at eq
      exact congrArg Prod.snd eq
    let half := fun x : ℕ => x / 2
    have value : t.2.map g = (t.2.map m).map half := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      have hit : m i ∈ t.2.map m := List.mem_map.mpr ⟨i,hi,rfl⟩
      rw [← letters] at hit
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hit
      exact if_pos (show m i % 2 = 0 by omega)
    have inv : Function.LeftInverse half (fun i : ℕ => 2*i) := by
      intro i
      change 2*i/2 = i
      omega
    have back := recover right inv v
    rw [eq] at back
    rw [value]
    exact (show (t.1,(t.2.map m).map half) = v from back).symm ▸ hv
  refine ⟨m,fun u hu => ?_⟩
  have hu' := Finset.mem_toList.mp hu
  have up := (parts u).mpr (.inl hu')
  have hit := hm u (Finset.mem_toList.mpr up)
  refine (Finset.mem_union.mp hit).resolve_right ?_
  intro bad
  have take (t : Term n) (ht : t ∈ d) : t ∈ p.erase u :=
    Finset.mem_erase.mpr ⟨fun e => apart u hu' (e ▸ ht),(parts t).mpr (.inr ht)⟩
  have miss : Satisfies p.toList (p.erase u) := by
    refine ⟨g, fun t ht => ?_⟩
    by_cases h : t = u
    · subst t
      exact take _ (two u bad)
    rcases Finset.mem_union.mp (hm t ht) with a | b
    · rw [one t a]
      exact Finset.mem_erase.mpr ⟨h,Finset.mem_toList.mp ht⟩
    exact take _ (two t b)
  exact Finset.notMem_erase _ _ (core _ (Finset.erase_subset _ _) miss up)

/-- Answering the whole query on the padded instance is exactly
answering the selected part on the original database. -/
lemma pad
    (left : ∀ t, odd t = (t.1,t.2.map fun i => 2*i+1))
    (right : ∀ t, even t = (t.1,t.2.map fun i => 2*i))
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (apart : ∀ u ∈ c, u ∉ d)
    (sep : ∀ u ∈ c, ∀ v ∈ d, ∀ i ∈ u.2, i ∉ v.2)
    (hk : ∀ R, ∀ i ∈ key R, i < ar R)
    (wt : ∀ t ∈ p, t.2.length = ar t.1) (ok : IsRepair key p p)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s) :
    Certain key p.toList
      ((D.filter fun t => t.1 ∈ c.image Prod.fst).image odd ∪ d.image even) ↔
      Certain key c.toList D := by
  let A := D.filter fun t => t.1 ∈ c.image Prod.fst
  have useA (t) (ht : t ∈ A) := (Finset.mem_filter.mp ht).2
  have dis := avoid left right parts apart hk wt ok useA
  have sub : d ⊆ p := fun u hu => (parts u).mpr (.inr hu)
  have dc : IsRepair key d d := consistent.mpr (fun u a v b => unique_key ok (sub a) (sub b))
  have inv₀ : Function.LeftInverse (fun i : ℕ => i/2) (fun i => 2*i) := by
    intro i
    change 2*i/2 = i
    omega
  have inv₁ : Function.LeftInverse (fun i : ℕ => i/2) (fun i => 2*i+1) := by
    intro i
    change (2*i+1)/2 = i
    omega
  have force := (rename_repair right inv₀).mpr dc
  have chosen : Certain key c.toList D ↔ Certain key c.toList (A.image odd) :=
    (project (c.image Prod.fst) (fun _ h => Finset.mem_image_of_mem Prod.fst h)).trans
      (rename_certain left inv₁).symm
  rw [chosen]
  constructor
  · intro answer r hr
    obtain ⟨s,_,rfl⟩ := Finset.subset_image_iff.mp hr.1
    exact no_mix left right parts apart core (answer _ (combine hr force dis))
  intro answer t ht
  obtain ⟨s,hs,rfl⟩ := (fixed_part force dis).mp ht
  exact paste parts sep (enlarge Finset.subset_union_left (answer s hs))
    (enlarge Finset.subset_union_right ((rename_eval right inv₀).mpr (self d)))

end Padding

/-- An atom-surjective endomorphism of a finite query has an inverse
on the variables that occur. Automorphisms need not be trivial. -/
lemma inverse (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    {f : ℕ → ℕ} (into : ∀ t ∈ p, (t.1,t.2.map f) ∈ p) :
    (∀ u ∈ p, ∃ t ∈ p, (t.1,t.2.map f) = u) ∧
      ∃ g : ℕ → ℕ, ∀ u ∈ p, ∀ i ∈ u.2, g (f i) = i := by
  let F := fun t : Term n => (t.1,t.2.map f)
  have back : p.image F ⊆ p := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    exact into t ht
  have hit : Satisfies p.toList (p.image F) :=
    ⟨f, fun _ h => Finset.mem_image_of_mem F (Finset.mem_toList.mp h)⟩
  have onto (u) (hu : u ∈ p) := Finset.mem_image.mp (core _ back hit hu)
  refine ⟨onto,?_⟩
  let X := p.biUnion fun t => t.2.toFinset
  have sub : X ⊆ X.image f := by
    intro i hi
    obtain ⟨u,hu,e⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨t,ht,rfl⟩ := onto u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show i ∈ t.2.map f from List.mem_toFinset.mp e)
    exact Finset.mem_image_of_mem f
      (Finset.mem_biUnion.mpr ⟨t,ht,List.mem_toFinset.mpr hj⟩)
  have eq : (X.image f).card = X.card :=
    le_antisymm Finset.card_image_le (Finset.card_le_card sub)
  have inj := Finset.injOn_of_card_image_eq eq
  refine ⟨Function.invFunOn f X, fun t ht i hi => ?_⟩
  exact inj.leftInvOn_invFunOn (show i ∈ X from
    Finset.mem_biUnion.mpr ⟨t,ht,List.mem_toFinset.mpr hi⟩)

/-- Give each variable a separate copy of the domain. In the bit
encoding, assigning a tag adds a fixed prefix to each value. -/
lemma labels :
    ∃ (tag : ℕ → ℕ → ℕ) (color value : ℕ → ℕ) (prefixes : ℕ → List Bool),
      (∀ i x, color (tag i x) = i) ∧ (∀ i x, value (tag i x) = x) ∧
      ∀ i x, encNat (tag i x) = prefixes i ++ encNat x := by
  let tag (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) (2*x+1) (fun _ v => 2*v) i
  have pos (i x : ℕ) : tag i x ≠ 0 := by
    induction i with
    | zero => change 2*x+1 ≠ 0; omega
    | succ j h => change 2*tag j x ≠ 0; omega
  let code := fun t : ℕ × ℕ => tag t.1 t.2
  have inj : Function.Injective code := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change tag i x = tag j y → (i,x) = (j,y)
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => change 2*x+1 = 2*y+1 → _; intro e; exact Prod.ext rfl (show x = y by omega)
      | succ j => change 2*x+1 = 2*tag j y → _; omega
    | succ i ih =>
      cases j with
      | zero => change 2*tag i x = 2*y+1 → _; omega
      | succ j =>
        change 2*tag i x = 2*tag j y → _
        intro e
        obtain ⟨h,k⟩ := Prod.mk.inj (ih j (by omega))
        exact Prod.ext (congrArg Nat.succ h) k
  let dec := Function.invFun code
  have recover (i x) : dec (tag i x) = (i,x) := Function.leftInverse_invFun inj (i,x)
  let bits := Nat.rec (motive := fun _ => List Bool) [true,true] (fun _ t => true::false::t)
  refine ⟨tag, fun x => (dec x).1, fun x => (dec x).2, bits,
    fun i x => congrArg Prod.fst (recover i x), fun i x => congrArg Prod.snd (recover i x), ?_⟩
  intro i x
  induction i with
  | zero =>
    change encNat (2*x+1) = [true,true] ++ encNat x
    simp only [encNat,Nat.bit1_bits,List.flatMap_cons,List.cons_append,List.nil_append]
  | succ i ih =>
    change encNat (2*tag i x) = (true::false::bits i) ++ encNat x
    have h : encNat (2*tag i x) = true::false::encNat (tag i x) := by
      simp only [encNat, Nat.bit0_bits _ (pos i x), List.flatMap_cons, List.cons_append,
        List.nil_append]
    rw [h,ih]
    rfl

section Change

variable {m : ℕ} {E : Finset (Term m)} {k : Fin m → Finset ℕ} {F : Term m → Term n}

/-- Transport every repair through a bijection of facts that reflects
as well as preserves key equality. -/
lemma transport (inj : Set.InjOn F E)
    (keys : ∀ u ∈ E, ∀ v ∈ E, KeyEqual key (F u) (F v) ↔ KeyEqual k u v)
    {s : Finset (Term m)} (sub : s ⊆ E) :
    IsRepair key (E.image F) (s.image F) ↔ IsRepair k E s := by
  constructor
  · intro h
    refine repair_iff.mpr ⟨sub,?_,?_⟩
    · intro a ha
      obtain ⟨t,ht,g⟩ := (h.2 _ (Finset.mem_image_of_mem F ha)).exists
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨b,hb,(keys _ ha _ (sub hb)).mp g⟩
    intro a ha b hb e
    exact inj (sub ha) (sub hb) (unique_key h (Finset.mem_image_of_mem F ha)
      (Finset.mem_image_of_mem F hb) ((keys _ (sub ha) _ (sub hb)).mpr e))
  intro h
  refine repair_iff.mpr ⟨Finset.image_subset_image sub,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,g⟩ := (h.2 x hx).exists
    exact ⟨_,Finset.mem_image_of_mem F hy,(keys _ hx _ (sub hy)).mpr g⟩
  intro a ha b hb e
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact congrArg F (unique_key h hx hy ((keys _ (sub hx) _ (sub hy)).mp e))

lemma change_schema (inj : Set.InjOn F E)
    (keys : ∀ u ∈ E, ∀ v ∈ E, KeyEqual key (F u) (F v) ↔ KeyEqual k u v)
    {q : List (Term n)} {a : List (Term m)}
    (eval : ∀ s ⊆ E, Satisfies q (s.image F) ↔ Satisfies a s) :
    Certain key q (E.image F) ↔ Certain k a E := by
  constructor
  · exact fun h r hr => (eval r hr.1).mp (h _ ((transport inj keys hr.1).mpr hr))
  intro h r hr
  obtain ⟨s,sub,rfl⟩ := Finset.subset_image_iff.mp hr.1
  exact (eval s sub).mpr (h s ((transport inj keys sub).mp hr))

end Change

section Colors

variable {tag : ℕ → ℕ → ℕ} {color value : ℕ → ℕ}

lemma projections
    (first : ∀ i x, color (tag i x) = i)
    (second : ∀ i x, value (tag i x) = x)
    (xs ys : List ℕ) (hlen : ys.length = xs.length) :
    (List.zipWith tag xs ys).map color = xs ∧ (List.zipWith tag xs ys).map value = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨a,b⟩ := ih ys (Nat.succ.inj hlen)
      simp only [List.zipWith_cons_cons,List.map_cons,first,second,a,b,and_self]

lemma zip_valuation (op : ℕ → ℕ → ℕ) (m : ℕ → ℕ) (xs : List ℕ) :
    List.zipWith op xs (xs.map m) = xs.map fun i => op i (m i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change op x (m x) :: List.zipWith op xs (xs.map m) = op x (m x) :: _
    rw [ih]

variable {m : ℕ} {a : Fin m → Term n} {F : Term m → Term n}

lemma read_pair
    (first : ∀ i x, color (tag i x) = i)
    (second : ∀ i x, value (tag i x) = x)
    (shape : ∀ b : Term m, F b = ((a b.1).1,List.zipWith tag (a b.1).2 b.2))
    {b : Term m} (hb : b.2.length = (a b.1).2.length) :
    ((F b).1, (F b).2.map color) = a b.1 ∧ (F b).2.map value = b.2 := by
  obtain ⟨x,y⟩ := projections first second _ _ hb
  rw [shape]
  exact ⟨Prod.ext rfl x, y⟩

lemma distinguish
    (first : ∀ i x, color (tag i x) = i)
    (second : ∀ i x, value (tag i x) = x)
    (labels_distinct : Function.Injective a)
    (shape : ∀ b : Term m, F b = ((a b.1).1,List.zipWith tag (a b.1).2 b.2))
    {b t : Term m} (hb : b.2.length = (a b.1).2.length)
    (ht : t.2.length = (a t.1).2.length) (e : F b = F t) : b = t := by
  obtain ⟨x,y⟩ := read_pair first second shape hb
  rw [e] at x y
  obtain ⟨l,r⟩ := read_pair first second shape ht
  exact Prod.ext (labels_distinct (x.symm.trans l)) (y.symm.trans r)

lemma colors_key
    (first : ∀ i x, color (tag i x) = i)
    (second : ∀ i x, value (tag i x) = x)
    (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (labels_distinct : Function.Injective a)
    (shape : ∀ b : Term m, F b = ((a b.1).1,List.zipWith tag (a b.1).2 b.2))
    (ok : IsRepair key p p)
    {b t : Term m} (hb : b.2.length = (a b.1).2.length)
    (ht : t.2.length = (a t.1).2.length) :
    KeyEqual key (F b) (F t) ↔ KeyEqual (fun i => key (a i).1) b t := by
  constructor
  · intro e
    have lift := rename_key color e
    have vals := rename_key value e
    obtain ⟨l,r⟩ := read_pair first second shape hb
    obtain ⟨x,y⟩ := read_pair first second shape ht
    rw [l,x] at lift
    have mem (i) := (listing (a i)).mpr ⟨i,rfl⟩
    have eq := unique_key ok (mem b.1) (mem t.1) lift
    rw [r,y,shape,shape] at vals
    exact ⟨labels_distinct eq,vals.2⟩
  · intro e
    rcases b with ⟨i,xs⟩
    rcases t with ⟨j,ys⟩
    obtain ⟨rfl,e⟩ := e
    rw [shape,shape]
    refine ⟨rfl,fun k hk => ?_⟩
    change (List.zipWith tag (a i).2 xs)[k]? = (List.zipWith tag (a i).2 ys)[k]?
    change xs.length = (a i).2.length at hb
    change ys.length = (a i).2.length at ht
    have g : xs[k]? = ys[k]? := e k hk
    by_cases test : k < (a i).2.length
    · have hx : k < xs.length := hb.symm ▸ test
      have hy : k < ys.length := ht.symm ▸ test
      have ax : k < (List.zipWith tag (a i).2 xs).length := by
        rw [List.length_zipWith]
        exact lt_min test hx
      have ay : k < (List.zipWith tag (a i).2 ys).length := by
        rw [List.length_zipWith]
        exact lt_min test hy
      rw [List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at g
      rw [List.getElem?_eq_getElem ax,List.getElem?_eq_getElem ay,
        List.getElem_zipWith,List.getElem_zipWith,Option.some.inj g]
    · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
        rw [List.length_zipWith] <;> omega

variable {q : List (Term m)}

lemma colors_eval
    (first : ∀ i x, color (tag i x) = i)
    (second : ∀ i x, value (tag i x) = x)
    (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (labels_distinct : Function.Injective a)
    (shape : ∀ b : Term m, F b = ((a b.1).1,List.zipWith tag (a b.1).2 b.2))
    (expanded : q = List.ofFn fun i => (i,(a i).2))
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    {E : Finset (Term m)} (valid : ∀ b ∈ E, b.2.length = (a b.1).2.length) :
    Satisfies p.toList (E.image F) ↔ Satisfies q E := by
  subst q
  constructor
  · rintro ⟨μ,hμ⟩
    let f := color ∘ μ
    have project (t) (ht : t ∈ p) :
        ∃ b ∈ E, (t.1,t.2.map f) = a b.1 ∧ t.2.map (value ∘ μ) = b.2 := by
      obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp (hμ _ (Finset.mem_toList.mpr ht))
      have h := read_pair first second shape (valid b hb)
      rw [eq] at h
      exact ⟨b,hb,by simpa only [f,List.map_map] using h⟩
    have into (t) (ht : t ∈ p) : (t.1,t.2.map f) ∈ p := by
      obtain ⟨b,_,e,_⟩ := project t ht
      exact (listing _).mpr ⟨b.1,e.symm⟩
    obtain ⟨onto,g,back⟩ := inverse core into
    refine ⟨(value ∘ μ) ∘ g, fun z hz => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨t,ht,e⟩ := onto (a i) ((listing _).mpr ⟨i,rfl⟩)
    obtain ⟨b,hb,bcolor,bval⟩ := project t ht
    have name : b.1 = i := labels_distinct (bcolor.symm.trans e)
    have letters : t.2.map f = (a i).2 := congrArg Prod.snd e
    have rep : (a i).2.map ((value ∘ μ) ∘ g) = b.2 := by
      rw [← letters,List.map_map,← bval]
      apply List.map_congr_left
      intro j hj
      exact congrArg (value ∘ μ) (back t ht j hj)
    exact (show (i,(a i).2.map ((value ∘ μ) ∘ g)) = b from
      Prod.ext name.symm rep).symm ▸ hb
  rintro ⟨μ,hμ⟩
  refine ⟨fun j => tag j (μ j), fun t ht => ?_⟩
  obtain ⟨i,rfl⟩ := (listing t).mp (Finset.mem_toList.mp ht)
  have g : (i,(a i).2.map μ) ∈ E :=
    hμ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine Finset.mem_image.mpr ⟨_,g,?_⟩
  rw [shape]
  exact Prod.ext rfl (zip_valuation tag μ (a i).2)

lemma colors_certain
    (first : ∀ i x, color (tag i x) = i)
    (second : ∀ i x, value (tag i x) = x)
    (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (labels_distinct : Function.Injective a)
    (shape : ∀ b : Term m, F b = ((a b.1).1,List.zipWith tag (a b.1).2 b.2))
    (expanded : q = List.ofFn fun i => (i,(a i).2))
    (ok : IsRepair key p p)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    {E : Finset (Term m)} (valid : ∀ b ∈ E, b.2.length = (a b.1).2.length) :
    Certain key p.toList (E.image F) ↔ Certain (fun i => key (a i).1) q E := by
  refine change_schema ?_ ?_ ?_
  · exact fun _ hx _ hy => distinguish first second labels_distinct shape (valid _ hx) (valid _ hy)
  · exact fun _ hx _ hy => colors_key first second listing labels_distinct shape ok
      (valid _ hx) (valid _ hy)
  · exact fun _ sub => colors_eval first second listing labels_distinct shape expanded core
      (fun b hb => valid b (sub hb))

end Colors

end Query

namespace Code

variable {n m : ℕ} {ar : Fin n → ℕ} {key : Fin n → Finset ℕ} {p c d : Finset (Term n)}

/-- The input coding permits unbounded constants, repeated facts and
arbitrary order. Prove uniqueness for the entire list, before toFinset. -/
lemma framed {α : Type} (f : α → List Bool)
    (cut : ∀ x y a b, f x ++ a = f y ++ b → x = y ∧ a = b) :
    ∀ (xs ys : List α) (a b : List Bool),
      (xs.flatMap fun x => true :: f x) ++ false :: a =
      (ys.flatMap fun x => true :: f x) ++ false :: b → xs = ys ∧ a = b := by
  intro xs
  induction xs with
  | nil =>
    intro ys a b h
    cases ys with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons y ys => simp at h
  | cons x xs ih =>
    intro ys a b h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at h
      obtain ⟨rfl,e⟩ := cut x y _ _ (List.cons.inj h).2
      obtain ⟨rfl,rfl⟩ := ih ys a b e
      exact ⟨rfl,rfl⟩

lemma decode_bits (x : ℕ) : x.bits.foldr Nat.bit 0 = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases z : x = 0
    · subst x
      rfl
    have y : x.div2 < x := by rw [Nat.div2_val]; omega
    have nz : x.div2 = 0 → x.bodd = true := by
      intro h
      have e := Nat.bit_bodd_div2 x
      rw [h] at e
      cases b : x.bodd with
      | true => rfl
      | false => exact (z (by simpa [b,Nat.bit_false] using e.symm)).elim
    have spec := Nat.bits_append_bit x.div2 x.bodd nz
    rw [Nat.bit_bodd_div2] at spec
    rw [spec,List.foldr_cons,ih _ y,Nat.bit_bodd_div2]

lemma cut_nat (x y : ℕ) (a b : List Bool) (h : encNat x ++ a = encNat y ++ b) :
    x = y ∧ a = b := by
  have single (i j : Bool) (s t : List Bool) (he : [i] ++ s = [j] ++ t) :
      i = j ∧ s = t := List.cons.inj he
  simp only [encNat, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨e,g⟩ := framed (fun i : Bool => [i]) single x.bits y.bits a b h
  exact ⟨(decode_bits x).symm.trans ((congrArg (List.foldr Nat.bit 0) e).trans
    (decode_bits y)),g⟩

lemma cut_fact (u v : Term n) (a b : List Bool) (h : encFact u ++ a = encFact v ++ b) :
    u = v ∧ a = b := by
  rw [encFact,encFact,List.append_assoc,List.append_assoc] at h
  obtain ⟨e,w⟩ := cut_nat _ _ _ _ h
  simp only [encNatList,List.append_assoc,List.cons_append,List.nil_append] at w
  obtain ⟨g,r⟩ := framed encNat cut_nat u.2 v.2 a b w
  exact ⟨Prod.ext (Fin.ext e) g,r⟩

lemma injective : Function.Injective (@encFactList n) := by
  intro x y h
  exact (framed encFact cut_fact x y [] [] h).1

lemma not_nil (q : List (Term n)) : [] ∉ CertainLang ar key q := by
  rintro ⟨l,_,eq,_⟩
  simp [encFactList] at eq

lemma read (q : List (Term n)) (l : List (Term n)) (valid : ∀ t ∈ l, t.2.length = ar t.1) :
    encFactList l ∈ CertainLang ar key q ↔ Certain key q l.toFinset := by
  refine ⟨?_,fun h => ⟨l,valid,rfl,h⟩⟩
  rintro ⟨l',_,eq,h⟩
  exact injective eq ▸ h

lemma intersection (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (sep : ∀ u ∈ c, ∀ v ∈ d, ∀ i ∈ u.2, i ∉ v.2) :
    CertainLang ar key p.toList = CertainLang ar key c.toList ∩ CertainLang ar key d.toList := by
  ext w
  constructor
  · rintro ⟨l,valid,rfl,h⟩
    have e := (Query.certain_parts parts sep).mp h
    exact ⟨(read _ _ valid).mpr e.1,(read _ _ valid).mpr e.2⟩
  rintro ⟨⟨l,valid,rfl,h⟩,g⟩
  exact (read _ _ valid).mpr ((Query.certain_parts parts sep).mpr ⟨h,(read _ _ valid).mp g⟩)

lemma bit_words (z : List Bool) :
    (∃ a : ℕ, a.bits = z) ↔ z = [] ∨ ∃ u : List Bool, z = u ++ [true] := by
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases h : x = 0
      · exact Or.inl (h ▸ Nat.zero_bits)
      have lt : x.div2 < x := by rw [Nat.div2_val]; omega
      have nz : x.div2 = 0 → x.bodd = true := by
        intro g
        have e := Nat.bit_bodd_div2 x
        rw [g] at e
        cases b : x.bodd with
        | true => rfl
        | false => exact (h (by simpa [b,Nat.bit_false] using e.symm)).elim
      have spec := Nat.bits_append_bit x.div2 x.bodd nz
      rw [Nat.bit_bodd_div2] at spec
      rw [spec]
      right
      rcases ih x.div2 lt with a | ⟨u,hu⟩
      · have e : x.div2 = 0 := (decode_bits x.div2).symm.trans (by rw [a]; rfl)
        exact ⟨[], by rw [a,nz e]; rfl⟩
      exact ⟨x.bodd::u, by rw [hu]; rfl⟩
  rintro (rfl | ⟨u,rfl⟩)
  · exact ⟨0,Nat.zero_bits⟩
  induction u with
  | nil => exact ⟨1,Nat.one_bits⟩
  | cons b u ih =>
    obtain ⟨x,h⟩ := ih
    have pos : x ≠ 0 := by rintro rfl; simp at h
    exact ⟨Nat.bit b x, by rw [Nat.bits_append_bit x b (fun e => (pos e).elim), h]; rfl⟩

/- A translation graph is rational if it is generated by single
word pairs, finite union, concatenation and finite iteration. Work
with an arbitrary predicate G closed under those operations. -/
section Graph

variable {G : (List Bool → List Bool → Prop) → Prop}

lemma graph_eq {R S} (h : G R) (e : ∀ x y, R x y ↔ S x y) : G S := by
  have eq : R = S := funext (fun x => funext (fun y => propext (e x y)))
  exact eq ▸ h

lemma digits
    (pair : ∀ a b, G (fun x y => x = a ∧ y = b))
    (alt : ∀ R S, G R → G S → G (fun x y => R x y ∨ S x y))
    (star : ∀ (α : Type) (P : α → Prop) (f g : α → List Bool),
      G (fun x y => ∃ t, P t ∧ x = f t ∧ y = g t) →
      G (fun x y => ∃ l : List α, (∀ t ∈ l, P t) ∧ x = l.flatMap f ∧ y = l.flatMap g))
    (copy : Bool) :
    G (fun x y => ∃ l : List Bool, x = l.flatMap (fun b => [true,b]) ∧
      y = if copy then l.flatMap (fun b => [true,b]) else []) := by
  let f := fun b : Bool => [true,b]
  let g := fun b => if copy then f b else []
  have atom := alt _ _ (pair (f false) (g false)) (pair (f true) (g true))
  have h : G (fun x y => ∃ b, True ∧ x = f b ∧ y = g b) := by
    refine graph_eq atom ?_
    intro x y
    constructor
    · rintro (a|a)
      · exact ⟨false,trivial,a⟩
      exact ⟨true,trivial,a⟩
    rintro ⟨b,_,e⟩
    cases b
    · exact Or.inl e
    exact Or.inr e
  refine graph_eq (star Bool (fun _ => True) f g h) ?_
  intro x y
  have erase (l : List Bool) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.nil_append]
  cases copy <;> simp [g,f,erase]

lemma natural
    (pair : ∀ a b, G (fun x y => x = a ∧ y = b))
    (alt : ∀ R S, G R → G S → G (fun x y => R x y ∨ S x y))
    (join : ∀ R S, G R → G S →
      G (fun x y => ∃ a b c d, R a b ∧ S c d ∧ x = a ++ c ∧ y = b ++ d))
    (star : ∀ (α : Type) (P : α → Prop) (f g : α → List Bool),
      G (fun x y => ∃ t, P t ∧ x = f t ∧ y = g t) →
      G (fun x y => ∃ l : List α, (∀ t ∈ l, P t) ∧ x = l.flatMap f ∧ y = l.flatMap g))
    (copy : Bool) :
    G (fun x y => ∃ k : ℕ, x = encNat k ∧ y = if copy then encNat k else []) := by
  let last := [true,true,false]
  have neg := pair (encNat 0) (if copy then encNat 0 else [])
  have pos := join _ _ (digits pair alt star copy) (pair last (if copy then last else []))
  refine graph_eq (alt _ _ neg pos) ?_
  intro x y
  constructor
  · rintro (h | ⟨a,b,c,d,⟨u,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩)
    · exact ⟨0,h⟩
    obtain ⟨k,e⟩ := (bit_words (u ++ [true])).mpr (Or.inr ⟨u,rfl⟩)
    exact ⟨k, by cases copy <;> simp [encNat, e, last]⟩
  rintro ⟨k,rfl,rfl⟩
  rcases (bit_words k.bits).mp ⟨k,rfl⟩ with e | ⟨u,e⟩
  · left
    simp [encNat,e]
  right
  refine ⟨_,_,_,_,⟨u,rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  cases copy <;> simp [encNat,e,last]

lemma tuple
    (pair : ∀ a b, G (fun x y => x = a ∧ y = b))
    (alt : ∀ R S, G R → G S → G (fun x y => R x y ∨ S x y))
    (join : ∀ R S, G R → G S →
      G (fun x y => ∃ a b c d, R a b ∧ S c d ∧ x = a ++ c ∧ y = b ++ d))
    (star : ∀ (α : Type) (P : α → Prop) (f g : α → List Bool),
      G (fun x y => ∃ t, P t ∧ x = f t ∧ y = g t) →
      G (fun x y => ∃ l : List α, (∀ t ∈ l, P t) ∧ x = l.flatMap f ∧ y = l.flatMap g))
    {α : Type} {f : α → ℕ → ℕ} {t : α → List Bool}
    (bits : ∀ i x, encNat (f i x) = t i ++ encNat x) (copy : Bool) (a : List α) :
    G (fun x y => ∃ l : List ℕ, l.length = a.length ∧ x = encNatList l ∧
      y = if copy then encNatList (List.zipWith f a l) else []) := by
  induction a with
  | nil =>
    refine graph_eq (pair (encNatList []) (if copy then encNatList [] else [])) ?_
    intro x y
    simp
  | cons i a ih =>
    have g := join _ _ (pair [true] (if copy then true :: t i else []))
      (join _ _ (natural pair alt join star copy) ih)
    refine graph_eq g ?_
    intro x y
    constructor
    · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,⟨_,_,_,_,⟨z,rfl,rfl⟩,⟨l,hl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
      refine ⟨z::l, congrArg Nat.succ hl, ?_⟩
      cases copy <;> simp [encNatList,bits]
    rintro ⟨l,hl,rfl,rfl⟩
    cases l with
    | nil => simp at hl
    | cons z l =>
      refine ⟨_,_,_,_,⟨rfl,rfl⟩,
        ⟨_,_,_,_,⟨z,rfl,rfl⟩,⟨l,Nat.succ.inj hl,rfl,rfl⟩,rfl,rfl⟩,?_⟩
      cases copy <;> simp [encNatList,bits]

variable {α : Type} {f : α → ℕ → ℕ} {t : α → List Bool} {a : Fin n → List α}
  {b : Fin n → Fin m} {F : Term n → Term m}

lemma record
    (pair : ∀ a b, G (fun x y => x = a ∧ y = b))
    (alt : ∀ R S, G R → G S → G (fun x y => R x y ∨ S x y))
    (join : ∀ R S, G R → G S →
      G (fun x y => ∃ a b c d, R a b ∧ S c d ∧ x = a ++ c ∧ y = b ++ d))
    (star : ∀ (α : Type) (P : α → Prop) (f g : α → List Bool),
      G (fun x y => ∃ t, P t ∧ x = f t ∧ y = g t) →
      G (fun x y => ∃ l : List α, (∀ t ∈ l, P t) ∧ x = l.flatMap f ∧ y = l.flatMap g))
    (sum : ∀ (k : ℕ) (R : Fin k → List Bool → List Bool → Prop),
      (∀ i, G (R i)) → G (fun x y => ∃ i, R i x y))
    (bits : ∀ i x, encNat (f i x) = t i ++ encNat x)
    (slots : ∀ i, (a i).length = ar i)
    (shape : ∀ v : Term n, v.2.length = ar v.1 → F v = (b v.1, List.zipWith f (a v.1) v.2))
    (keep : Fin n → Bool) :
    G (fun x y => ∃ v : Term n, v.2.length = ar v.1 ∧ x = true :: encFact v ∧
      y = if keep v.1 then true :: encFact (F v) else []) := by
  have g (i : Fin n) := join _ _ (pair (true :: encNat i.val)
    (if keep i then true :: encNat (b i).val else []))
    (tuple pair alt join star bits (keep i) (a i))
  refine graph_eq (sum n _ g) ?_
  intro x y
  constructor
  · rintro ⟨i,_,_,_,_,⟨rfl,rfl⟩,⟨l,h,rfl,rfl⟩,rfl,rfl⟩
    refine ⟨(i,l),h.trans (slots i),?_⟩
    rw [shape (i,l) (h.trans (slots i))]
    cases keep i <;> simp [encFact]
  rintro ⟨⟨i,l⟩,h,rfl,rfl⟩
  change l.length = ar i at h
  refine ⟨i,_,_,_,_,⟨rfl,rfl⟩,⟨l,h.trans (slots i).symm,rfl,rfl⟩,?_⟩
  rw [shape (i,l) h]
  cases keep i <;> simp [encFact]

lemma database
    (pair : ∀ a b, G (fun x y => x = a ∧ y = b))
    (alt : ∀ R S, G R → G S → G (fun x y => R x y ∨ S x y))
    (join : ∀ R S, G R → G S →
      G (fun x y => ∃ a b c d, R a b ∧ S c d ∧ x = a ++ c ∧ y = b ++ d))
    (star : ∀ (α : Type) (P : α → Prop) (f g : α → List Bool),
      G (fun x y => ∃ t, P t ∧ x = f t ∧ y = g t) →
      G (fun x y => ∃ l : List α, (∀ t ∈ l, P t) ∧ x = l.flatMap f ∧ y = l.flatMap g))
    (sum : ∀ (k : ℕ) (R : Fin k → List Bool → List Bool → Prop),
      (∀ i, G (R i)) → G (fun x y => ∃ i, R i x y))
    (bits : ∀ i x, encNat (f i x) = t i ++ encNat x)
    (slots : ∀ i, (a i).length = ar i)
    (shape : ∀ v : Term n, v.2.length = ar v.1 → F v = (b v.1, List.zipWith f (a v.1) v.2))
    (keep : Fin n → Bool) (extra : List (Term m)) :
    G (fun x y => ∃ l : List (Term n), (∀ v ∈ l, v.2.length = ar v.1) ∧
      x = encFactList l ∧ y = encFactList (((l.filter fun u => keep u.1).map F) ++ extra)) := by
  let transmit := fun v : Term n => if keep v.1 then true :: encFact (F v) else []
  have line := record pair alt join star sum bits slots shape keep
  have many := star (Term n) (fun v => v.2.length = ar v.1) (fun v => true :: encFact v)
    transmit line
  have cat (l : List (Term n)) :
      l.flatMap transmit ++ encFactList extra =
        encFactList (((l.filter fun u => keep u.1).map F) ++ extra) := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      cases e : keep v.1 <;> simp [e,transmit, List.append_assoc, ih]
      simp only [encFactList,List.flatMap_cons,List.cons_append,List.append_assoc]
  refine graph_eq (join _ _ many (pair [false] (encFactList extra))) ?_
  intro x y
  constructor
  · rintro ⟨_,_,_,_,⟨l,h,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨l,h,rfl,cat l⟩
  rintro ⟨l,h,rfl,rfl⟩
  exact ⟨_,_,_,_,⟨l,h,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,(cat l).symm⟩

end Graph

/-- A well-typed translation on records lifts many-one reductions on
the binary languages. The graph includes only valid input codes. -/
lemma lift (std : H1)
    {α : Type} {f : α → ℕ → ℕ} {t : α → List Bool}
    {a : Fin n → List α} {b : Fin n → Fin m} {F : Term n → Term m}
    (bits : ∀ i x, encNat (f i x) = t i ++ encNat x)
    (slots : ∀ i, (a i).length = ar i)
    (shape : ∀ v : Term n, v.2.length = ar v.1 → F v = (b v.1,List.zipWith f (a v.1) v.2))
    (keep : Fin n → Bool) (extra : List (Term m))
    {ar' : Fin m → ℕ} {key' : Fin m → Finset ℕ}
    {q : List (Term n)} {q' : List (Term m)}
    (valid : ∀ v : Term n, v.2.length = ar v.1 → (F v).2.length = ar' (F v).1)
    (tail_ok : ∀ v ∈ extra, v.2.length = ar' v.1)
    (sem : ∀ D : Finset (Term n), (∀ v ∈ D, v.2.length = ar v.1) →
      (Certain key' q' ((D.filter fun u => keep u.1 = true).image F ∪ extra.toFinset) ↔
       Certain key q D)) :
    ∀ K, PolyReduces K (CertainLang ar key q) → PolyReduces K (CertainLang ar' key' q') := by
  let tr := fun l : List (Term n) => (l.filter fun u => keep u.1).map F ++ extra
  let T := fun x y => ∃ l : List (Term n), (∀ v ∈ l, v.2.length = ar v.1) ∧
    x = encFactList l ∧ y = encFactList (tr l)
  refine std.2 T ?_ ?_ _ _ (not_nil q') ?_
  · intro G u v w z s
    exact database u v w z s bits slots shape keep extra
  · rintro x y z ⟨l,_,rfl,rfl⟩ ⟨s,_,e,rfl⟩
    rw [injective e]
  · have action (l : List (Term n)) (ok : ∀ v ∈ l, v.2.length = ar v.1) :
        encFactList (tr l) ∈ CertainLang ar' key' q' ↔ Certain key q l.toFinset := by
      have out : ∀ v ∈ tr l, v.2.length = ar' v.1 := by
        intro v hv
        rcases List.mem_append.mp hv with h | h
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
          exact valid u (ok u (List.mem_filter.mp hu).1)
        exact tail_ok v h
      rw [read _ _ out]
      have seteq : (tr l).toFinset =
          (l.toFinset.filter fun u => keep u.1 = true).image F ∪ extra.toFinset := by
        ext v
        simp only [tr,List.mem_toFinset,List.mem_append,List.mem_map,List.mem_filter,
          Finset.mem_union,Finset.mem_image,Finset.mem_filter]
      rw [seteq]
      exact sem _ (fun v hv => ok v (List.mem_toFinset.mp hv))
    intro x
    constructor
    · rintro ⟨l,ok,rfl,h⟩
      exact ⟨_,⟨l,ok,rfl,rfl⟩,(action l ok).mpr h⟩
    rintro ⟨_,⟨l,ok,rfl,rfl⟩,h⟩
    exact (read _ _ ok).mpr ((action l ok).mp h)

lemma replicated (f : ℕ → ℕ) (l : List ℕ) :
    List.zipWith (fun _ : Unit => f) (List.replicate l.length ()) l = l.map f := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.replicate_succ,ih]

lemma pad_lift (std : H1)
    (hk : ∀ R, ∀ i ∈ key R, i < ar R)
    (wt : ∀ t ∈ p, t.2.length = ar t.1) (ok : IsRepair key p p)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    (parts : ∀ u, u ∈ p ↔ u ∈ c ∨ u ∈ d)
    (apart : ∀ u ∈ c, u ∉ d)
    (sep : ∀ u ∈ c, ∀ v ∈ d, ∀ i ∈ u.2, i ∉ v.2) :
    ∀ K, PolyReduces K (CertainLang ar key c.toList) →
      PolyReduces K (CertainLang ar key p.toList) := by
  let odd := fun v : Term n => (v.1,v.2.map fun i => 2*i+1)
  let even := fun v : Term n => (v.1,v.2.map fun i => 2*i)
  let a := fun i => List.replicate (ar i) ()
  let keep := fun i => decide (i ∈ c.image Prod.fst)
  refine lift (f := fun _ : Unit => fun x => 2*x+1) (t := fun _ => [true,true])
    (a := a) (b := id) (F := odd) std ?_ ?_ ?_ keep (d.image even).toList ?_ ?_ ?_
  · intro _ x
    simp only [encNat,Nat.bit1_bits,List.flatMap_cons,List.cons_append,List.nil_append]
  · exact fun i => List.length_replicate
  · intro v hv
    simp only [odd,id,a,← hv,replicated]
  · intro v hv
    exact (List.length_map (fun i : ℕ => 2*i+1)).trans hv
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
    exact (List.length_map (fun i : ℕ => 2*i)).trans (wt w ((parts w).mpr (.inr hw)))
  intro D _
  simpa only [keep,decide_eq_true_eq,Finset.toList_toFinset] using
    Query.pad (odd := odd) (even := even) (D := D) (fun _ => rfl)
      (fun _ => rfl) parts apart sep hk wt ok core

lemma split_lift (std : H1)
    (wt : ∀ t ∈ p, t.2.length = ar t.1) (ok : IsRepair key p p)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    (a : Fin m → Term n) (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t) (inj : Function.Injective a) :
    ∀ K, PolyReduces K (CertainLang (fun i => ar (a i).1) (fun i => key (a i).1)
      (List.ofFn fun i => (i,(a i).2))) → PolyReduces K (CertainLang ar key p.toList) := by
  obtain ⟨tag,color,value,t,first,second,bits⟩ := Query.labels
  let F := fun v : Term m => ((a v.1).1,List.zipWith tag (a v.1).2 v.2)
  have slots (i) := wt (a i) ((listing _).mpr ⟨i,rfl⟩)
  refine lift (a := fun i => (a i).2) (b := fun i => (a i).1) (F := F)
    std bits slots (fun _ _ => rfl) (fun _ => true) [] ?_ (by simp) ?_
  · intro v hv
    change (List.zipWith tag (a v.1).2 v.2).length = ar (a v.1).1
    rw [List.length_zipWith,slots,hv,min_self]
  intro D valid
  simpa using Query.colors_certain first second listing inj (F := F)
    (fun _ => rfl) rfl ok core (E := D) (fun v h => (valid v h).trans (slots v.1).symm)

end Code

namespace Table

/-- Encode a set of at most k entries by k choices, each a row
or a blank. We count distinct sets, independently of list order. -/
lemma capacity {α : Type} [DecidableEq α] (D : Finset α) (k : ℕ) :
    (D.powerset.filter fun S => S.card ≤ k).card ≤ (D.card + 1)^k := by
  induction k with
  | zero =>
    have sub : (D.powerset.filter fun S => S.card ≤ 0) ⊆ {∅} := by
      intro S h
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp
        (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp h).2))
    simpa using Finset.card_le_card sub
  | succ k ih =>
    let A := D.powerset.filter fun S => S.card ≤ k
    let add := fun z : α × Finset α => insert z.1 z.2
    have sub : (D.powerset.filter fun S => S.card ≤ k+1) ⊆
        (D ×ˢ A).image add ∪ A := by
      intro S h
      obtain ⟨m,b⟩ := Finset.mem_filter.mp h
      by_cases e : S.Nonempty
      · obtain ⟨u,hu⟩ := e
        have er : S.erase u ∈ A := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans
            (Finset.erase_subset _ _) (Finset.mem_powerset.mp m)),?_⟩
          rw [Finset.card_erase_of_mem hu]
          omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(u,S.erase u),Finset.mem_product.mpr ⟨Finset.mem_powerset.mp m hu,er⟩,
            Finset.insert_erase hu⟩)
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,?_⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.card_empty]
      exact Nat.zero_le _
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (D ×ˢ A).card + A.card := Nat.add_le_add Finset.card_image_le (Nat.le_refl _)
      _ = A.card * (D.card + 1) := by rw [Finset.card_product, Nat.mul_add, Nat.mul_one,
        Nat.mul_comm A.card]
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

/-- Inflation plus a bound on the possible new rows suffices for
stabilization, even if the update is not monotone. -/
lemma stable {α : Type} (U : Finset α) (F : (α → Prop) → (α → Prop))
    (inc : ∀ (A : α → Prop) x, A x → F A x)
    (adds : ∀ (A : α → Prop) x, F A x → A x ∨ x ∈ U)
    (m : ℕ) (bound : U.card ≤ m) :
    F (F^[m] (fun _ => False)) = F^[m] (fun _ => False) := by
  classical
  let W := fun i => F^[i] (fun _ => False)
  have next (i) : W (i+1) = F (W i) := Function.iterate_succ_apply' F i _
  have count (i) : F (W i) = W i ∨ i+1 ≤ (U.filter (W (i+1))).card := by
    induction i with
    | zero =>
      by_cases e : F (W 0) = W 0
      · exact .inl e
      right
      apply Finset.card_pos.mpr
      by_contra h
      apply e
      funext x
      exact propext ⟨fun t => (adds _ _ t).resolve_right fun u =>
        h ⟨x,Finset.mem_filter.mpr ⟨u,by rw [next]; exact t⟩⟩,inc _ _⟩
    | succ i ih =>
      rcases ih with eq | hi
      · left
        rw [next,eq,eq]
      by_cases e : F (W (i+1)) = W (i+1)
      · exact .inl e
      right
      have ss : U.filter (W (i+1)) ⊂ U.filter (W (i+1+1)) := by
        constructor
        · intro x h
          obtain ⟨a,b⟩ := Finset.mem_filter.mp h
          rw [next (i+1)]
          exact Finset.mem_filter.mpr ⟨a, inc _ _ b⟩
        intro sub
        apply e
        funext x
        refine propext ⟨fun t => ?_,inc _ _⟩
        rcases adds _ _ t with old | u
        · exact old
        exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
          ⟨u,by rw [next (i+1)]; exact t⟩))).2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hi (Finset.card_lt_card ss))
  exact (count m).resolve_right fun h =>
    Nat.not_succ_le_self m (h.trans ((Finset.card_filter_le _ _).trans bound))

variable {n : ℕ} {ar : Fin n → ℕ} {key : Fin n → Finset ℕ} {q : List (Term n)}
  {D S : Finset (Term n)}

/-- The selected rows of a list can name any subset, even when a
fact occurs more than once. -/
lemma mark (l : List (Term n)) (r : Finset (Term n)) (sub : r ⊆ l.toFinset) :
    ∃ c : List Bool, c.length = l.length ∧
      (((l.zip c).filter Prod.snd).map Prod.fst).toFinset = r := by
  let sel := fun u => decide (u ∈ r)
  have aux (a : List (Term n)) (u : Term n) :
      u ∈ ((a.zip (a.map sel)).filter Prod.snd).map Prod.fst ↔ u ∈ a ∧ u ∈ r := by
    induction a with
    | nil => simp
    | cons t a ih =>
      by_cases h : t ∈ r
      · have yes : sel t = true := decide_eq_true h
        simp only [List.map_cons,List.zip_cons_cons,List.filter_cons,yes,if_true,
          List.mem_cons,ih]
        aesop
      have no : sel t = false := decide_eq_false h
      simp only [List.map_cons,List.zip_cons_cons,List.filter_cons,no,Bool.false_eq_true,
        if_false,List.mem_cons,ih]
      aesop
  refine ⟨l.map sel,List.length_map sel,?_⟩
  ext u
  rw [List.mem_toFinset,aux]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩

lemma room (l : List (Term n)) : l.length ≤ (encFactList l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons u l ih =>
    simp only [encFactList, List.flatMap_cons, List.cons_append, List.length_append,
      List.length_cons] at ih ⊢
    omega

lemma pair_inj (w c x d : List Bool) (e : pairEnc w c = pairEnc x d) : w = x ∧ c = d :=
  Code.framed (fun b : Bool => [b]) (fun _ _ _ _ t => List.cons.inj t) w x c d e

/-- The width-zero instance reads a mask once. Coverage and uniqueness
use two nested row quantifiers. -/
lemma verifier (table : H2) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ)
    (q : List (Term n)) :
    InP {z | ∃ w c, pairEnc w c = z ∧
      (¬(∃ l : List (Term n), (∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w) ∨
        ∃ l : List (Term n), ((∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w) ∧
        c.length = l.length ∧
        let C := (((l.zip c).filter Prod.snd).map Prod.fst).toFinset
        IsRepair key l.toFinset C ∧ ¬Satisfies q C)} := by
  let F := Finset (Term n)
  let A := fun (e : ℕ → F) (_ : F → Prop) => IsRepair key (e 0) (e 1) ∧ ¬Satisfies q (e 1)
  have h := table n ar 0 A
  have use := h (by
    intro G sat keys eq sub _ both imp _ neg all one _
    have g := both _ _ (both _ _ (sub 1 0 0)
      (both _ _ (all 0 _ (one 2 _ (keys key 1 0)))
        (all 1 _ (all 2 _ (imp _ _ (keys key 1 0) (eq 1 0)))))) (neg _ (sat q 1))
    dsimp at g
    simpa [A,F,Query.repair_iff] using g)
  simpa [A,F] using use.2

/-- In the negative language a malformed input needs no evidence.
Otherwise one bit per input fact suffices. -/
lemma upper (table : H2) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ)
    (q : List (Term n)) : InCoNP (CertainLang ar key q) := by
  obtain ⟨V,poly,resp⟩ := verifier table ar key q
  refine ⟨Polynomial.X,V,poly,fun w => ?_⟩
  rw [Polynomial.eval_X]
  constructor
  · intro no
    by_cases good : ∃ l : List (Term n), (∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w
    · obtain ⟨l,wt,rfl⟩ := good
      have bad : ¬Certain key q l.toFinset :=
        fun c => no (show encFactList l ∈ CertainLang ar key q from ⟨l,wt,rfl,c⟩)
      unfold Certain at bad
      push Not at bad
      obtain ⟨r,h,fail⟩ := bad
      obtain ⟨c,len,e⟩ := mark l r h.1
      refine ⟨c, le_trans (le_of_eq len) (room l), (resp _).mp ⟨_,_,rfl,Or.inr ⟨l,⟨wt,rfl⟩,len,?_⟩⟩⟩
      dsimp only
      rw [e]
      exact ⟨h,fail⟩
    exact ⟨[],Nat.zero_le _,(resp _).mp ⟨_,_,rfl,Or.inl good⟩⟩
  rintro ⟨c,_,hit⟩ ⟨l,wt,rfl,yes⟩
  obtain ⟨u,d,e,t⟩ := (resp _).mpr hit
  obtain ⟨rfl,rfl⟩ := pair_inj _ _ _ _ e
  rcases t with no | ⟨l',⟨_,eq⟩,_,rep,bad⟩
  · exact no ⟨l,wt,rfl⟩
  obtain rfl := Code.injective eq
  exact bad (yes _ rep)

/-- The local update in Algorithm 1 of Figueira et al. A state may
forget any rows after choosing a response to a block. -/
lemma evaluate (table : H2) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ)
    (q : List (Term n)) (k : ℕ) :
    InP {w | ∃ l : List (Term n), ((∀ u ∈ l, u.2.length = ar u.1) ∧ encFactList l = w) ∧
      let D := l.toFinset
      let step := fun (W : Finset (Term n) → Prop) S =>
        W S ∨ S ⊆ D ∧ S.card ≤ k ∧ (Satisfies q S ∨
          ∃ u ∈ D, ∀ v ∈ D, KeyEqual key u v →
            ∃ T ⊆ D, T.card ≤ k ∧ T ⊆ insert v S ∧ W T)
      step^[(D.card+1)^k] (fun _ => False) ∅} := by
  let F := Finset (Term n)
  let A := fun (e : ℕ → F) (W : F → Prop) =>
    Satisfies q (e 2) ∨ ∃ u ∈ e 0, ∀ v ∈ e 0, KeyEqual key u v →
      ∃ T ⊆ e 0, T.card ≤ k ∧ T ⊆ insert v (e 2) ∧ W T
  refine (table n ar k A ?_).1
  intro G sat keys _ sub read both imp either _ all one many
  have g := either _ _ (sat q 2) (one 0 _ (all 1 _ (imp _ _ (keys key 1 0)
    (many 2 _ (both _ _ (sub 0 1 5) (read 0))))))
  dsimp at g
  simpa [A,F] using g

section Game

variable {k : ℕ} {step : (Finset (Term n) → Prop) → Finset (Term n) → Prop}

lemma sound
    (moves : ∀ W S, step W S ↔ W S ∨ S ⊆ D ∧ S.card ≤ k ∧
      (Satisfies q S ∨ ∃ u ∈ D, ∀ v ∈ D, KeyEqual key u v →
        ∃ T ⊆ D, T.card ≤ k ∧ T ⊆ insert v S ∧ W T))
    (i : ℕ) (win : step^[i] (fun _ => False) S)
    {r : Finset (Term n)} (hr : IsRepair key D r) (sub : S ⊆ r) : Satisfies q r := by
  induction i generalizing S with
  | zero => exact False.elim win
  | succ i ih =>
    rw [Function.iterate_succ_apply',moves] at win
    rcases win with old | ⟨_,_,sat | ⟨u,hu,h⟩⟩
    · exact ih old sub
    · obtain ⟨f,hf⟩ := sat
      exact ⟨f,fun t ht => sub (hf t ht)⟩
    obtain ⟨v,hv,e⟩ := (hr.2 u hu).exists
    obtain ⟨T,_,_,small,g⟩ := h v (hr.1 hv) e
    exact ih g (Finset.Subset.trans small (Finset.insert_subset hv sub))

/-- A failed run is equivalent to a family of states that can avoid
a match forever, even if the opponent forgets arbitrary rows. -/
lemma dual
    (moves : ∀ W S, step W S ↔ W S ∨ S ⊆ D ∧ S.card ≤ k ∧
      (Satisfies q S ∨ ∃ u ∈ D, ∀ v ∈ D, KeyEqual key u v →
        ∃ T ⊆ D, T.card ≤ k ∧ T ⊆ insert v S ∧ W T)) :
    ¬step^[(D.card+1)^k] (fun _ => False) ∅ ↔
    (∃ L : Finset (Term n) → Prop, L ∅ ∧
      ∀ S, L S → S ⊆ D → S.card ≤ k →
        ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
          ∀ T ⊆ insert v S, T.card ≤ k → L T) := by
  let m := (D.card+1)^k
  let W := step^[m] (fun _ => False)
  constructor
  · intro loss
    have eq : step W = W := by
      refine stable _ step (fun A x h => (moves A x).mpr (.inl h)) ?_ m (capacity D k)
      intro A S h
      rcases (moves A S).mp h with old | ⟨s,b,_⟩
      · exact .inl old
      exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s,b⟩)
    refine ⟨fun S => ¬W S,loss,?_⟩
    intro S avoid sub b
    have no : ¬step W S := by rw [eq]; exact avoid
    refine ⟨fun a => no ((moves W S).mpr (.inr ⟨sub,b,.inl a⟩)),?_⟩
    intro u hu
    by_contra missing
    apply no
    refine (moves W S).mpr (.inr ⟨sub,b,.inr ⟨u,hu,?_⟩⟩)
    intro v hv e
    by_contra noT
    refine missing ⟨v,hv,e,?_⟩
    intro T t a h
    exact noT ⟨T,Finset.Subset.trans t (Finset.insert_subset hv sub),a,t,h⟩
  rintro ⟨L,empty,safe⟩ hit
  have apart (i : ℕ) (S) (h : L S) : ¬step^[i] (fun _ => False) S := by
    induction i generalizing S with
    | zero => exact fun g => g
    | succ i ih =>
      rw [Function.iterate_succ_apply',moves]
      rintro (old | ⟨sub,b,t⟩)
      · exact ih S h old
      obtain ⟨no,g⟩ := safe S h sub b
      obtain ⟨u,hu,force⟩ := t.resolve_left no
      obtain ⟨v,hv,e,stay⟩ := g u hu
      obtain ⟨T,_,small,sub',w⟩ := force v hv e
      exact ih T (stay T sub' small) w
  exact apart m ∅ empty hit

end Game

lemma complete (table : H2) (k : ℕ) (none :
    ¬(∃ D : Finset (Term n), (∀ u ∈ D, u.2.length = ar u.1) ∧ Certain key q D ∧
    ∃ L : Finset (Term n) → Prop, L ∅ ∧
      ∀ S, L S → S ⊆ D → S.card ≤ k →
        ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
          ∀ T ⊆ insert v S, T.card ≤ k → L T)) :
    InP (CertainLang ar key q) := by
  let step := fun (D : Finset (Term n)) (W : Finset (Term n) → Prop) S =>
    W S ∨ S ⊆ D ∧ S.card ≤ k ∧ (Satisfies q S ∨
      ∃ u ∈ D, ∀ v ∈ D, KeyEqual key u v →
        ∃ T ⊆ D, T.card ≤ k ∧ T ⊆ insert v S ∧ W T)
  let L : Set (List Bool) := {w | ∃ l : List (Term n),
    ((∀ u ∈ l, u.2.length = ar u.1) ∧ encFactList l = w) ∧
    (step l.toFinset)^[(l.toFinset.card+1)^k] (fun _ => False) ∅}
  have eq : CertainLang ar key q = L := by
    ext w
    constructor
    · rintro ⟨l,wt,rfl,yes⟩
      refine ⟨l,⟨wt,rfl⟩,?_⟩
      by_contra loss
      exact none ⟨_,fun _ h => wt _ (List.mem_toFinset.mp h),yes,
        (dual (D := l.toFinset) (step := step l.toFinset)
          (q := q) (key := key) (k := k) (fun _ _ => Iff.rfl)).mp loss⟩
    rintro ⟨l,⟨wt,rfl⟩,win⟩
    exact ⟨l,wt,rfl,fun _ hr =>
      sound (D := l.toFinset) (step := step l.toFinset) (q := q) (key := key) (k := k)
        (fun _ _ => Iff.rfl) _ win hr (Finset.empty_subset _)⟩
  rw [eq]
  exact evaluate table ar key q k

end Table

namespace Agreement

open Query

variable {n m k b : ℕ} {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
  {p D U S : Finset (Term n)} {q : List (Term n)} {L : Finset (Term n) → Prop}

/-- Remove whole blocks until every remaining block is needed.
The losing strategy restricts to this subinstance. -/
lemma critical (yes : Certain key q D) :
    ∃ E ⊆ D, (∀ u ∈ E, ∀ v ∈ D, KeyEqual key u v → v ∈ E) ∧ Certain key q E ∧
      ∀ V ⊂ E, (∀ u ∈ V, ∀ v ∈ E, KeyEqual key u v → v ∈ V) → ¬Certain key q V := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : ∃ V ⊂ D, (∀ u ∈ V, ∀ v ∈ D, KeyEqual key u v → v ∈ V) ∧ Certain key q V
    · obtain ⟨V,small,closed,h⟩ := h
      obtain ⟨E,sub,whole,g,least⟩ := ih V small h
      exact ⟨E,Finset.Subset.trans sub small.1,
        fun u hu v hv e => whole u hu v (closed u (sub hu) v hv e) e,g,least⟩
    exact ⟨D,Finset.Subset.refl _,fun _ _ _ h _ => h,yes,
      fun V small closed g => h ⟨V,small,closed,g⟩⟩

section Reserve

/-- Challenge each designated block once, keeping all earlier answers. -/
lemma reserve
    (safe : ∀ S, L S → S ⊆ D → S.card ≤ k →
      ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
        ∀ T ⊆ insert v S, T.card ≤ k → L T)
    (empty : L ∅) (sub : U ⊆ D) (bound : U.card ≤ k) :
    ∃ S ⊆ D, S.card ≤ U.card ∧ IsRepair key S S ∧ L S ∧
      ∀ u ∈ U, ∃ v ∈ S, KeyEqual key u v := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,le_rfl,consistent.mpr (by simp),empty,by simp⟩
  | @insert u U hu ih =>
    have part : U ⊆ D := (Finset.insert_subset_iff.mp sub).2
    have here := sub (Finset.mem_insert_self u U)
    rw [Finset.card_insert_of_notMem hu] at bound ⊢
    obtain ⟨S,s,b,ok,h,cover⟩ := ih part (by omega)
    by_cases old : ∃ v ∈ S, KeyEqual key u v
    · refine ⟨S,s,by omega,ok,h,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact old
      exact cover t h
    obtain ⟨v,hv,e,g⟩ := (safe S h s (by omega)).2 u here
    have ne : v ∉ S := fun a => old ⟨v,a,e⟩
    have len : (insert v S).card ≤ U.card + 1 := by
      rw [Finset.card_insert_of_notMem ne]
      omega
    refine ⟨insert v S,Finset.insert_subset hv s,len,consistent.mpr ?_,
      g _ (Finset.Subset.refl _) (len.trans bound),?_⟩
    · intro x hx y hy he
      rcases Finset.mem_insert.mp hx with rfl | a <;>
        rcases Finset.mem_insert.mp hy with rfl | c
      · rfl
      · exact (old ⟨y,c,chain e he⟩).elim
      · exact (old ⟨x,a,chain e (swap he)⟩).elim
      exact unique_key ok a c he
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | a
    · exact ⟨v,Finset.mem_insert_self ..,e⟩
    obtain ⟨t,ht,r⟩ := cover x a
    exact ⟨t,Finset.mem_insert_of_mem ht,r⟩

/-- Force the reserved choices by deleting alternatives within their
blocks. Any block with a reserved row may now be answered by that row.
Other answers use the original strategy with the reserve held in memory. -/
lemma freeze
    (safe : ∀ S, L S → S ⊆ D → S.card ≤ k →
      ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
        ∀ T ⊆ insert v S, T.card ≤ k → L T)
    (sub : S ⊆ D) (ok : IsRepair key S S) (size : S.card + b ≤ k) (start : L S) :
    ∃ E ⊆ D, (∀ r, IsRepair key E r → IsRepair key D r ∧ S ⊆ r) ∧
      ∃ A : Finset (Term n) → Prop, A ∅ ∧
        ∀ X, A X → X ⊆ E → X.card ≤ b →
          ¬Satisfies q X ∧ ∀ u ∈ E, ∃ v ∈ E, KeyEqual key u v ∧
            ∀ Y ⊆ insert v X, Y.card ≤ b → A Y := by
  classical
  let E := D.filter fun u => ∀ v ∈ S, KeyEqual key u v → u = v
  have ins : S ⊆ E := fun u hu => Finset.mem_filter.mpr
    ⟨sub hu,fun _ hv => unique_key ok hu hv⟩
  have small : E ⊆ D := Finset.filter_subset _ _
  refine ⟨E,small,?_,fun X => L (S ∪ X),by simpa using start,?_⟩
  · intro r hr
    have fixed : S ⊆ r := by
      intro u hu
      obtain ⟨v,hv,e⟩ := (hr.2 u (ins hu)).exists
      rwa [← (Finset.mem_filter.mp (hr.1 hv)).2 u hu (swap e)]
    refine ⟨repair_iff.mpr ⟨Finset.Subset.trans hr.1 small,?_,(repair_iff.mp hr).2.2⟩,fixed⟩
    intro u hu
    by_cases taken : ∃ v ∈ S, KeyEqual key u v
    · obtain ⟨v,hv,e⟩ := taken
      exact ⟨v,fixed hv,e⟩
    exact (hr.2 u (Finset.mem_filter.mpr ⟨hu,fun v hv e => (taken ⟨v,hv,e⟩).elim⟩)).exists
  have bound (X : Finset (Term n)) (hx : X.card ≤ b) : (S ∪ X).card ≤ k :=
    (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add (Nat.le_refl _) hx) size)
  intro X h hx bx
  obtain ⟨no,more⟩ := safe (S ∪ X) h
    (Finset.union_subset sub (Finset.Subset.trans hx small)) (bound X bx)
  refine ⟨?_,?_⟩
  · rintro ⟨μ,matchQ⟩
    exact no ⟨μ,fun t ht => Finset.mem_union_right _ (matchQ t ht)⟩
  intro u hu
  obtain ⟨v,hv,e,g⟩ := more u (small hu)
  by_cases old : u ∈ S
  · refine ⟨u,hu,same key u,?_⟩
    intro Y y by'
    refine g _ ?_ (bound Y by')
    exact Finset.Subset.trans
      (Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans y (Finset.insert_subset (Finset.mem_union_left X old)
          Finset.subset_union_right))) (Finset.subset_insert _ _)
  have mem : v ∈ E := by
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    intro w hw eq
    have same' := (Finset.mem_filter.mp hu).2 w hw (chain e eq)
    exact (old (same'.symm ▸ hw)).elim
  refine ⟨v,mem,e,?_⟩
  intro Y y by'
  refine g _ (Finset.union_subset ?_ ?_) (bound Y by')
  · exact Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  exact Finset.Subset.trans y (Finset.insert_subset_insert _ Finset.subset_union_right)

end Reserve

section Copy

variable (a : Fin m → Term n)

/-- Give each occurrence a complete, independently repairable copy
of the relevant input relation. -/
lemma copies (D : Finset (Term n)) :
    ∃ E : Finset (Term m), ∀ v, v ∈ E ↔ ((a v.1).1,v.2) ∈ D := by
  refine ⟨Finset.univ.biUnion (fun i =>
    (D.filter (fun u => u.1 = (a i).1)).image (fun u => (i,u.2))),?_⟩
  intro v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,h⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨g,e⟩ := Finset.mem_filter.mp hu
    change ((a i).1,u.2) ∈ D
    rw [← e]
    exact g
  intro h
  exact ⟨v.1,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨_,Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩⟩

variable {E : Finset (Term m)}

lemma read_back
    (clone : ∀ v : Term m, v ∈ E ↔ ((a v.1).1,v.2) ∈ D)
    {s : Finset (Term m)}
    (hs : IsRepair (fun i => key (a i).1) E s) (i : Fin m) :
    ∃ r, IsRepair key D r ∧ ∀ l, ((a i).1,l) ∈ r → (i,l) ∈ s := by
  classical
  obtain ⟨r,hr⟩ := has_repair key D
  let A := fun u : Term n => if u.1 = (a i).1 then (i,u.2) ∈ s else u ∈ r
  refine ⟨D.filter A,repair_iff.mpr ⟨Finset.filter_subset _ _,?_,?_⟩,?_⟩
  · intro u hu
    by_cases sym : u.1 = (a i).1
    · have h : (i,u.2) ∈ E := (clone _).mpr (by change ((a i).1,u.2) ∈ D; rwa [← sym])
      obtain ⟨⟨j,l⟩,g,e⟩ := (hs.2 _ h).exists
      have ij : i = j := e.1
      subst j
      refine ⟨((a i).1,l),Finset.mem_filter.mpr ⟨(clone _).mp (hs.1 g),?_⟩,sym,?_⟩
      · simpa [A] using g
      intro b hb
      exact e.2 b (show b ∈ key (a i).1 from sym ▸ hb)
    obtain ⟨v,hv,e⟩ := (hr.2 u hu).exists
    have t : v.1 ≠ (a i).1 := fun x => sym (e.1.trans x)
    exact ⟨v,Finset.mem_filter.mpr ⟨hr.1 hv,by simpa [A,t] using hv⟩,e⟩
  · intro u hu v hv e
    have h := (Finset.mem_filter.mp hu).2
    have g := (Finset.mem_filter.mp hv).2
    by_cases sym : u.1 = (a i).1
    · have eq := unique_key hs
        (show (i,u.2) ∈ s by simpa [A,sym] using h)
        (show (i,v.2) ∈ s by simpa [A,e.1.symm,sym] using g)
        ⟨rfl,fun b hb => e.2 b (sym.symm ▸ hb)⟩
      exact Prod.ext e.1 (Prod.mk.inj eq).2
    have t : v.1 ≠ (a i).1 := fun x => sym (e.1.trans x)
    exact unique_key hr (by simpa [A,sym] using h) (by simpa [A,t] using g) e
  intro l h
  simpa [A] using (Finset.mem_filter.mp h).2

/-- Forget the occurrence index on a position. Forgetting may identify
facts, so the projected position never uses more memory. -/
lemma copy_loss
    (clone : ∀ v : Term m, v ∈ E ↔ ((a v.1).1,v.2) ∈ D)
    (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (empty : L ∅)
    (safe : ∀ S, L S → S ⊆ D → S.card ≤ k →
      ¬Satisfies p.toList S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
        ∀ T ⊆ insert v S, T.card ≤ k → L T) :
    ∃ A : Finset (Term m) → Prop, A ∅ ∧
      ∀ S, A S → S ⊆ E → S.card ≤ k →
        ¬Satisfies (List.ofFn fun i => (i,(a i).2)) S ∧
          ∀ u ∈ E, ∃ v ∈ E, KeyEqual (fun i => key (a i).1) u v ∧
            ∀ T ⊆ insert v S, T.card ≤ k → A T := by
  let F := fun v : Term m => ((a v.1).1,v.2)
  refine ⟨fun S => L (S.image F),by simpa using empty,?_⟩
  intro S h sub small
  have part : S.image F ⊆ D := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (clone v).mp (sub hv)
  obtain ⟨avoid,respond⟩ := safe _ h part (Finset.card_image_le.trans small)
  constructor
  · rintro ⟨μ,ok⟩
    apply avoid
    refine ⟨μ,?_⟩
    intro t ht
    obtain ⟨i,rfl⟩ := (listing t).mp (Finset.mem_toList.mp ht)
    exact Finset.mem_image_of_mem F (ok _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  intro u hu
  obtain ⟨v,hv,e,g⟩ := respond _ ((clone u).mp hu)
  have forget : F (u.1,v.2) = v := Prod.ext e.1 rfl
  refine ⟨(u.1,v.2),(clone _).mpr (show F (u.1,v.2) ∈ D by rw [forget]; exact hv),⟨rfl,e.2⟩,?_⟩
  intro T t b
  refine g _ ?_ (Finset.card_image_le.trans b)
  have part' := Finset.image_subset_image (f := F) t
  rwa [Finset.image_insert,forget] at part'

end Copy

section Alignment

variable (a : Fin m → Term n) {q' : List (Term m)}

/-- A gap of b between the two widths lets the independent repairs
agree on any b prescribed blocks. They need not agree elsewhere. -/
lemma agree
    (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (expanded : q' = List.ofFn fun i => (i,(a i).2))
    (exact_test : ∀ E : Finset (Term m), (∀ u ∈ E, u.2.length = ar (a u.1).1) →
        Certain (fun i => key (a i).1) q' E →
        ¬∃ A : Finset (Term m) → Prop, A ∅ ∧
          ∀ S, A S → S ⊆ E → S.card ≤ q'.length →
            ¬Satisfies q' S ∧
              ∀ u ∈ E, ∃ v ∈ E, KeyEqual (fun i => key (a i).1) u v ∧
                ∀ T ⊆ insert v S, T.card ≤ q'.length → A T)
    (wt : ∀ u ∈ D, u.2.length = ar u.1)
    (empty : L ∅)
    (safe : ∀ S, L S → S ⊆ D → S.card ≤ b + q'.length →
      ¬Satisfies p.toList S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
        ∀ T ⊆ insert v S, T.card ≤ b + q'.length → L T)
    (sub : U ⊆ D) (bound : U.card ≤ b) :
    ∃ r : Fin m → Finset (Term n), (∀ i, IsRepair key D (r i)) ∧
      (∀ u ∈ U, ∃ v ∈ D, KeyEqual key u v ∧ ∀ i, v ∈ r i) ∧
      ¬∃ μ : ℕ → ℕ, ∀ i, ((a i).1,(a i).2.map μ) ∈ r i := by
  obtain ⟨S,s,len,ok,start,cover⟩ := reserve safe empty sub (by omega)
  obtain ⟨H,h,back,A,z,stay⟩ := freeze safe s ok
    (Nat.add_le_add (len.trans bound) (Nat.le_refl q'.length)) start
  obtain ⟨E,clone⟩ := copies a H
  have wf : ∀ u ∈ E, u.2.length = ar (a u.1).1 :=
    fun u hu => wt _ (h ((clone u).mp hu))
  have no : ¬Certain (fun i => key (a i).1) q' E := by
    intro yes
    apply exact_test E wf yes
    have loss := copy_loss a clone listing z stay
    rw [expanded] at loss ⊢
    exact loss
  unfold Certain at no
  push Not at no
  obtain ⟨t,ht,avoid⟩ := no
  choose r good project using read_back a clone ht
  refine ⟨r,fun i => (back _ (good i)).1,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,e⟩ := cover u hu
    exact ⟨v,s hv,e,fun i => (back _ (good i)).2 hv⟩
  rintro ⟨μ,g⟩
  apply avoid
  refine ⟨μ,?_⟩
  intro u hu
  rw [expanded] at hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact project i _ (g i)

lemma sharpen
    (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (expanded : q' = List.ofFn fun i => (i,(a i).2))
    (exact_test : ∀ E : Finset (Term m), (∀ u ∈ E, u.2.length = ar (a u.1).1) →
        Certain (fun i => key (a i).1) q' E →
        ¬∃ A : Finset (Term m) → Prop, A ∅ ∧
          ∀ S, A S → S ⊆ E → S.card ≤ q'.length →
            ¬Satisfies q' S ∧
              ∀ u ∈ E, ∃ v ∈ E, KeyEqual (fun i => key (a i).1) u v ∧
                ∀ T ⊆ insert v S, T.card ≤ q'.length → A T)
    (b : ℕ) (wt : ∀ u ∈ D, u.2.length = ar u.1)
    (yes : Certain key p.toList D)
    (loss : ∃ L : Finset (Term n) → Prop, L ∅ ∧
      ∀ S, L S → S ⊆ D → S.card ≤ b + q'.length →
        ¬Satisfies p.toList S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
          ∀ T ⊆ insert v S, T.card ≤ b + q'.length → L T) :
    let lose := fun (n : ℕ) (key : Fin n → Finset ℕ) (q : List (Term n))
        (k : ℕ) (D : Finset (Term n)) =>
      ∃ L : Finset (Term n) → Prop, L ∅ ∧
        ∀ S, L S → S ⊆ D → S.card ≤ k →
          ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
            ∀ T ⊆ insert v S, T.card ≤ k → L T
    ∃ E ⊆ D, (∀ u ∈ E, u.2.length = ar u.1) ∧
      Certain key p.toList E ∧ lose _ key p.toList (b + q'.length) E ∧
      (∀ V ⊂ E, (∀ u ∈ V, ∀ v ∈ E, KeyEqual key u v → v ∈ V) →
        ¬Certain key p.toList V) ∧
      ∀ U ⊆ E, U.card ≤ b →
        ∃ r : Fin m → Finset (Term n), (∀ i, IsRepair key E (r i)) ∧
          (∀ u ∈ U, ∃ v ∈ E, KeyEqual key u v ∧ ∀ i, v ∈ r i) ∧
          ¬∃ μ : ℕ → ℕ, ∀ i, ((a i).1,(a i).2.map μ) ∈ r i := by
  obtain ⟨E,sub,closed,good,least⟩ := critical yes
  obtain ⟨L,z,g⟩ := loss
  have valid : ∀ u ∈ E, u.2.length = ar u.1 := fun _ h => wt _ (sub h)
  have safe : ∀ S, L S → S ⊆ E → S.card ≤ b + q'.length →
      ¬Satisfies p.toList S ∧ ∀ u ∈ E, ∃ v ∈ E, KeyEqual key u v ∧
        ∀ T ⊆ insert v S, T.card ≤ b + q'.length → L T := by
    intro S h s len
    obtain ⟨no,move⟩ := g S h (Finset.Subset.trans s sub) len
    refine ⟨no,?_⟩
    intro u hu
    obtain ⟨v,hv,e,stay⟩ := move u (sub hu)
    exact ⟨v,closed u hu v hv e,e,stay⟩
  exact ⟨E,sub,valid,good,⟨L,z,safe⟩,least,fun _ s h =>
    agree a listing expanded exact_test valid z safe s h⟩

end Alignment

/-- Pairwise agreement at repeated variables suffices for one
valuation of the whole list of atoms. -/
lemma assemble (a t : Fin m → List ℕ) (len : ∀ i, (a i).length = (t i).length)
    (compat : ∀ i (j x : ℕ), (a i)[j]? = some x →
      ∀ h (l : ℕ), (a h)[l]? = some x → (t i)[j]? = (t h)[l]?) :
    ∃ μ : ℕ → ℕ, ∀ i, (a i).map μ = t i := by
  have point (x : ℕ) : ∃ y : ℕ, ∀ i (j : ℕ), (a i)[j]? = some x → (t i)[j]? = some y := by
    by_cases used : ∃ i, ∃ j : ℕ, (a i)[j]? = some x
    · obtain ⟨i,j,h⟩ := used
      have hj : j < (t i).length := by
        rw [← len]
        by_contra ht
        rw [List.getElem?_eq_none (le_of_not_gt ht)] at h
        cases h
      exact ⟨(t i)[j],fun u l g => (compat u l x g i j h).trans
        (List.getElem?_eq_getElem hj)⟩
    exact ⟨0,fun i j h => (used ⟨i,j,h⟩).elim⟩
  choose μ h using point
  refine ⟨μ,fun i => ?_⟩
  apply List.ext_getElem
  · rw [List.length_map,len]
  intro j hj gj
  have u : j < (a i).length := (len i).symm ▸ gj
  have e := h (a i)[j] i j (List.getElem?_eq_getElem u)
  rw [List.getElem?_eq_getElem gj] at e
  rw [List.getElem_map]
  exact (Option.some.inj e).symm

/-- A repair may take each relation from a different repair. -/
lemma per_symbol (family : Fin n → Finset (Term n))
    (valid : ∀ i, IsRepair key D (family i)) :
    ∃ r, IsRepair key D r ∧ ∀ u ∈ r, u ∈ family u.1 := by
  let r := D.filter (fun u => u ∈ family u.1)
  refine ⟨r,repair_iff.mpr ⟨Finset.filter_subset _ _,?_,?_⟩,fun _ h => (Finset.mem_filter.mp h).2⟩
  · intro u hu
    obtain ⟨v,hv,e⟩ := ((valid u.1).2 u hu).exists
    exact ⟨v,Finset.mem_filter.mpr ⟨(valid u.1).1 hv,by rw [← e.1]; exact hv⟩,e⟩
  intro u hu v hv e
  refine unique_key (valid u.1) (Finset.mem_filter.mp hu).2 ?_ e
  rw [e.1]
  exact (Finset.mem_filter.mp hv).2

/-- Disagreement must affect the query. Some pair of distinct
occurrences of one symbol both use non-key variables elsewhere,
and their chosen facts disagree on a shared position of the first. -/
lemma shared_conflict (a : Fin m → Term n) (listing : ∀ t, t ∈ p ↔ ∃ i, a i = t)
    (query : ∀ u ∈ p, u.2.length = ar u.1)
    (wt : ∀ u ∈ D, u.2.length = ar u.1) (yes : Certain key p.toList D)
    (r : Fin m → Finset (Term n)) (rep : ∀ i, IsRepair key D (r i))
    (avoid : ¬∃ μ : ℕ → ℕ, ∀ i, ((a i).1,(a i).2.map μ) ∈ r i) :
    let shared := fun (i : Fin m) (j : ℕ) =>
      j ∉ key (a i).1 ∧ ∃ x, (a i).2[j]? = some x ∧
        ∃ h, ∃ l : ℕ, (i ≠ h ∨ j ≠ l) ∧ (a h).2[l]? = some x
    ∃ i h j l, i ≠ h ∧ shared i j ∧ shared h l ∧
      ∃ v ∈ r i, ∃ w ∈ r h, v.1 = (a i).1 ∧ w.1 = (a h).1 ∧
        KeyEqual key v w ∧ v.2[j]? ≠ w.2[j]? := by
  classical
  intro shared
  by_contra none
  have pick (R : Fin n) :
      ∃ s, IsRepair key D s ∧ ((∃ i l, (a i).1 = R ∧ shared i l) →
        ∃ h l, (a h).1 = R ∧ shared h l ∧ s = r h) := by
    by_cases haveOne : ∃ i l, (a i).1 = R ∧ shared i l
    · obtain ⟨i,l,e,h⟩ := haveOne
      exact ⟨r i,rep i,fun _ => ⟨i,l,e,h,rfl⟩⟩
    obtain ⟨s,hs⟩ := has_repair key D
    exact ⟨s,hs,fun h => (haveOne h).elim⟩
  choose family valid choice using pick
  obtain ⟨s,hs,symbol⟩ := per_symbol family valid
  obtain ⟨μ,matchQ⟩ := yes s hs
  let f := fun i => ((a i).1,(a i).2.map μ)
  have here (i) : f i ∈ s := matchQ _ (Finset.mem_toList.mpr ((listing _).mpr ⟨i,rfl⟩))
  have row (i) : ∃ v ∈ r i, KeyEqual key (f i) v := ((rep i).2 _ (hs.1 (here i))).exists
  choose v mem sameRow using row
  have length (i) : (a i).2.length = (v i).2.length :=
    (query _ ((listing _).mpr ⟨i,rfl⟩)).trans
      ((congrArg ar (sameRow i).1).trans (wt _ ((rep i).1 (mem i))).symm)
  have read (i) (j x : ℕ) (atX : (a i).2[j]? = some x)
      (elsewhere : ∃ h, ∃ l : ℕ, (i ≠ h ∨ j ≠ l) ∧ (a h).2[l]? = some x) :
      (v i).2[j]? = some (μ x) := by
    have eq : (f i).2[j]? = some (μ x) := by simp [f,atX]
    refine Eq.trans ?_ eq
    by_cases col : j ∈ key (a i).1
    · exact ((sameRow i).2 j col).symm
    have used : shared i j := ⟨col,x,atX,elsewhere⟩
    obtain ⟨h,l,name,other,chosen⟩ := choice (a i).1 ⟨i,j,rfl,used⟩
    have g : f i ∈ r h := by rw [← chosen]; exact symbol _ (here i)
    by_cases e : i = h
    · subst h
      rw [unique_key (rep i) g (mem i) (sameRow i)]
    by_contra neq
    exact none ⟨i,h,j,l,e,used,other,v i,mem i,f i,g,(sameRow i).1.symm,
      name.symm,swap (sameRow i),neq⟩
  have compat (i) (j x : ℕ) (u : (a i).2[j]? = some x) (h) (l : ℕ)
      (w : (a h).2[l]? = some x) : (v i).2[j]? = (v h).2[l]? := by
    by_cases same : i = h ∧ j = l
    · rw [same.1,same.2]
    have diff : i ≠ h ∨ j ≠ l := or_iff_not_imp_left.mpr
      (fun e eq => same ⟨not_not.mp e,eq⟩)
    exact (read i j x u ⟨h,l,diff,w⟩).trans
      (read h l x w ⟨i,j,diff.imp Ne.symm Ne.symm,u⟩).symm
  obtain ⟨ν,matchAll⟩ := assemble (fun i => (a i).2) (fun i => (v i).2) length compat
  apply avoid
  refine ⟨ν,fun i => ?_⟩
  have eq : ((a i).1,(a i).2.map ν) = v i := Prod.ext (sameRow i).1 (matchAll i)
  rw [eq]
  exact mem i

end Agreement

namespace Code

variable {n m : ℕ} {ar : Fin n → ℕ} {key : Fin n → Finset ℕ} {p c d : Finset (Term n)}

/-- Combine the two width tests. Failure on the expansion makes
the original language hard by tagging. Success on the original
language suffices on its own. -/
lemma connected (std : H1) (table : H2) (free : H3) (rest : H4)
    (hk : ∀ R, ∀ i ∈ key R, i < ar R)
    (wt : ∀ t ∈ p, t.2.length = ar t.1) (ok : IsRepair key p p)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s)
    (conn : ∀ c ⊂ p, c.Nonempty → ∃ u ∈ c, ∃ v ∈ p \ c, ∃ i ∈ u.2, i ∈ v.2) :
    InP (CertainLang ar key p.toList) ∨ CoNPComplete (CertainLang ar key p.toList) := by
  have wf : ∀ u ∈ p.toList, u.2.length = ar u.1 :=
    fun _ h => wt _ (Finset.mem_toList.mp h)
  let blocked := fun (n : ℕ) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ)
      (q : List (Term n)) (k : ℕ) =>
    ∃ D : Finset (Term n), (∀ u ∈ D, u.2.length = ar u.1) ∧ Certain key q D ∧
      ∃ L : Finset (Term n) → Prop, L ∅ ∧
        ∀ S, L S → S ⊆ D → S.card ≤ k →
          ¬Satisfies q S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
            ∀ T ⊆ insert v S, T.card ≤ k → L T
  by_cases fails : ∀ k, blocked n ar key p.toList k
  case neg =>
    push Not at fails
    obtain ⟨k,g⟩ := fails
    exact .inl (Table.complete table k g)
  have up := Table.upper table ar key p.toList
  by_cases rep : ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ u.1 = v.1
  · let a := fun i : Fin p.card => (p.equivFin.symm i).val
    let q : List (Term p.card) := List.ofFn fun i => (i,(a i).2)
    have listing (t) : t ∈ p ↔ ∃ i, a i = t := by
      constructor
      · intro h
        exact ⟨p.equivFin ⟨t,h⟩,by simp [a]⟩
      rintro ⟨i,rfl⟩
      exact (p.equivFin.symm i).property
    have inj : Function.Injective a :=
      fun _ _ e => p.equivFin.symm.injective (Subtype.ext e)
    have typed : ∀ u ∈ q, u.2.length = ar (a u.1).1 := by
      intro u h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact wt _ ((listing (a i)).mpr ⟨i,rfl⟩)
    have unique : (q.map Prod.fst).Nodup := by
      unfold q
      rw [List.map_ofFn,List.nodup_ofFn]
      exact fun _ _ h => h
    by_cases bad : blocked _ (fun i => ar (a i).1) (fun i => key (a i).1) q q.length
    · have hard := free _ (fun i => ar (a i).1) (fun i => key (a i).1)
        (fun i => hk (a i).1) q typed unique bad
      exact .inr ⟨up,fun K h => split_lift std wt ok core a listing inj K (hard K h)⟩
    have precise : ∀ E : Finset (Term p.card), (∀ u ∈ E, u.2.length = ar (a u.1).1) →
        Certain (fun i => key (a i).1) q E →
        ¬∃ A : Finset (Term p.card) → Prop, A ∅ ∧
          ∀ S, A S → S ⊆ E → S.card ≤ q.length →
            ¬Satisfies q S ∧
              ∀ u ∈ E, ∃ v ∈ E, KeyEqual (fun i => key (a i).1) u v ∧
                ∀ T ⊆ insert v S, T.card ≤ q.length → A T :=
      fun E valid yes loss => bad ⟨E,valid,yes,loss⟩
    refine (rest _ ar key hk p wt ok core conn rep precise ?_).imp_right (fun h => ⟨up,h⟩)
    intro b
    obtain ⟨D,valid,yes,loss⟩ := fails (b + q.length)
    obtain ⟨E,_,good,hits,gap,minimal,agree⟩ :=
      Agreement.sharpen a listing rfl precise b valid yes loss
    refine ⟨E,good,hits,gap,minimal,?_⟩
    intro U part small
    obtain ⟨r,repairs,same,avoid⟩ := agree U part small
    exact ⟨r,repairs,same,avoid,Agreement.shared_conflict a listing wt good hits r repairs avoid⟩
  have unique : (p.toList.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on p.nodup_toList]
    intro u hu v hv e
    by_contra ne
    exact rep ⟨u,Finset.mem_toList.mp hu,v,Finset.mem_toList.mp hv,ne,e⟩
  exact .inr ⟨up,free _ ar key hk _ wf unique (fails p.toList.length)⟩

/-- Split the query on variables. Both halves may contain the same
relation symbols, including different occurrences of a single symbol. -/
lemma components (std : H1) (table : H2) (free : H3) (rest : H4)
    (hk : ∀ R, ∀ i ∈ key R, i < ar R)
    (wt : ∀ t ∈ p, t.2.length = ar t.1) (ok : IsRepair key p p)
    (core : ∀ s ⊆ p, Satisfies p.toList s → p ⊆ s) :
    InP (CertainLang ar key p.toList) ∨ CoNPComplete (CertainLang ar key p.toList) := by
  induction p using Finset.strongInductionOn with
  | _ p ih =>
    by_cases h : ∀ c ⊂ p, c.Nonempty → ∃ u ∈ c, ∃ v ∈ p \ c, ∃ i ∈ u.2, i ∈ v.2
    · exact connected std table free rest hk wt ok core h
    push Not at h
    obtain ⟨c,sub,ne,sep⟩ := h
    let d := p \ c
    have sub' : d ⊂ p := Finset.sdiff_ssubset sub.1 ne
    have parts (u) : u ∈ p ↔ u ∈ c ∨ u ∈ d := by
      simp only [d,Finset.mem_sdiff]
      exact ⟨fun hu => or_iff_not_imp_left.mpr (fun no => ⟨hu,no⟩),
        fun h => h.elim (fun hc => sub.1 hc) And.left⟩
    have apart (u) (h : u ∈ c) : u ∉ d := fun g => (Finset.mem_sdiff.mp g).2 h
    have rev (u) : u ∈ p ↔ u ∈ d ∨ u ∈ c := (parts u).trans or_comm
    have back (u) (h : u ∈ d) : u ∉ c := (Finset.mem_sdiff.mp h).2
    have sym (u) (hu : u ∈ d) (v) (hv : v ∈ c) (i) (hi : i ∈ u.2) : i ∉ v.2 :=
      fun g => sep v hv u hu i g hi
    have consistent (s : Finset (Term n)) (hs : s ⊆ p) : IsRepair key s s :=
      Query.consistent.mpr (fun _ a _ b => Query.unique_key ok (hs a) (hs b))
    have up := Table.upper table ar key p.toList
    rcases ih c sub (fun _ g => wt _ (sub.1 g)) (consistent c sub.1)
        (Query.subcore parts apart sep core) with lc | hc
    · rcases ih d sub' (fun _ g => wt _ (sub'.1 g)) (consistent d sub'.1)
          (Query.subcore rev back sym core) with ld | hd
      · left
        rw [intersection parts sep]
        exact std.1 _ _ lc ld
      exact .inr ⟨up,fun K g => pad_lift std hk wt ok core rev back sym K (hd.2 K g)⟩
    exact .inr ⟨up,fun K g => pad_lift std hk wt ok core parts apart sep K (hc.2 K g)⟩

end Code

lemma result (std : H1) (table : H2) (free : H3) (rest : H4)
    (n : ℕ) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ)
    (hk : ∀ R, ∀ i ∈ key R, i < ar R)
    (q : List (Term n)) (wt : ∀ t ∈ q, t.2.length = ar t.1) :
    InP (CertainLang ar key q) ∨ CoNPComplete (CertainLang ar key q) := by
  obtain ⟨p,hp,ok,core,eq⟩ := Query.normalize key q wt
  rw [← Query.language ar eq]
  exact Code.components std table free rest hk hp ok core

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_cqa_primary_key_dichotomy.main :=
  result

end OMA.R_cqa_primary_key_dichotomy_R1
