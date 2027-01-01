import OMAStatements.S_mo_116686_c2

namespace OMA.S_mo_116686_c2
open FirstOrder FirstOrder.Language Atom Filter
open scoped Classical
variable {L : FirstOrder.Language.{0,0}} {T : L.Theory} {φ : L.Sentence} {n k : ℕ}

theorem dense (p : Cond L) (hp : Allowed T φ p) (a : Atom L) :
    ∃ q ≥ p, Allowed T φ q ∧ Decides q a := by
  by_cases h : Allowed T φ (insert a p.1, p.2)
  · exact ⟨(insert a p.1, p.2), ⟨Finset.subset_insert _ _, le_rfl⟩, h, Or.inl (Finset.mem_insert_self _ _)⟩
  refine ⟨(p.1, insert a p.2), ⟨le_rfl, Finset.subset_insert _ _⟩, ?_,
    Or.inr (Finset.mem_insert_self _ _)⟩
  unfold Allowed at *
  push Not at h
  intro h'
  apply hp
  apply Closed.split a
  · simpa [Set.union_insert] using h
  · simpa [Set.union_insert] using h'

theorem Closed.mono {Γ Δ Γ' Δ' : Set (Atom L)} (h : Closed Γ Δ)
    (l : Γ ⊆ Γ') (r : Δ ⊆ Δ') : Closed Γ' Δ' := by
  induction h generalizing Γ' Δ' with
  | leaf h a b => exact .leaf h (a.trans l) (b.trans r)
  | split a _ _ ih jh =>
    exact .split a (ih (Set.insert_subset_insert l) r) (jh l (Set.insert_subset_insert r))

theorem weaker {p q : Cond L} (h : p ≤ q) (hq : Allowed T φ q) : Allowed T φ p :=
  fun hp => hq (hp.mono (Set.union_subset_union_right _ (Finset.coe_subset.mpr h.1))
    (Set.union_subset_union_right _ (Finset.coe_subset.mpr h.2)))

/- 每个有限的判定要求都可逐步满足。对这些有限要求取共尾超滤子，
   选出在超滤子意义下最终被扩张的条件，得到对判定稠密集泛型的滤子。 -/
theorem genericExists (h : ¬ Provable T φ) : ∃ G, Generic T φ G := by
  have finiteStep (s : Finset (Atom L)) :
      ∃ p, Allowed T φ p ∧ ∀ a ∈ s, Decides p a := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(∅, ∅), ?_, by simp⟩
      simpa [Allowed, Provable] using h
    | @insert a s _ ih =>
      obtain ⟨p, hp, hd⟩ := ih
      obtain ⟨q, le, hq, ha⟩ := dense p hp a
      refine ⟨q, hq, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact (hd b hb).imp (fun x => le.1 x) (fun x => le.2 x)
  choose f hf hd using finiteStep
  let u := Ultrafilter.of (atTop : Filter (Finset (Atom L)))
  let G : Set (Cond L) := {p | ∀ᶠ s in u, p ≤ f s}
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hs⟩ := (show ∀ᶠ s in u, p ≤ f s from hp).exists
    exact weaker hs (hf s)
  · intro p q le hq
    exact (show ∀ᶠ s in u, q ≤ f s from hq).mono fun _ hs => le.trans hs
  · intro p hp q hq
    refine ⟨p ⊔ q, ?_, le_sup_left, le_sup_right⟩
    change ∀ᶠ s in u, p ⊔ q ≤ f s
    change ∀ᶠ s in u, p ≤ f s at hp
    change ∀ᶠ s in u, q ≤ f s at hq
    exact (hp.and hq).mono fun _ hs => sup_le hs.1 hs.2
  · intro a
    have ha : ∀ᶠ s in u, a ∈ (f s).1 ∨ a ∈ (f s).2 :=
      ((eventually_ge_atTop ({a} : Finset (Atom L))).filter_mono
        (Ultrafilter.of_le _)).mono fun s hs => hd s a (hs (Finset.mem_singleton_self a))
    rcases Ultrafilter.eventually_or.mp ha with h₁ | h₂
    · exact ⟨({a}, ∅), h₁.mono fun _ hs => ⟨Finset.singleton_subset_iff.mpr hs,
        Finset.empty_subset _⟩, Or.inl (Finset.mem_singleton_self _)⟩
    · exact ⟨(∅, {a}), h₂.mono fun _ hs => ⟨Finset.empty_subset _,
        Finset.singleton_subset_iff.mpr hs⟩, Or.inr (Finset.mem_singleton_self _)⟩

def Respects (V : Atom L → Prop) : Prop :=
  ∀ {A B : Finset (Atom L)}, Rule A B → (∀ a ∈ A, V a) → ∃ b ∈ B, V b

variable {G : Set (Cond L)}

theorem gather (g : Generic T φ G) (s : Finset (Atom L)) (P : Cond L → Atom L → Prop)
    (mono : ∀ p q, p ≤ q → ∀ a, P p a → P q a)
    (hs : ∀ a ∈ s, ∃ p ∈ G, P p a) : ∃ p ∈ G, ∀ a ∈ s, P p a := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp, _⟩ := g.meets (sent φ)
    exact ⟨p, hp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p, hp, ha⟩ := hs a (Finset.mem_insert_self _ _)
    obtain ⟨q, hq, h⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨r, hr, pr, qr⟩ := g.directed p hp q hq
    refine ⟨r, hr, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact mono p r pr _ ha
    · exact mono q r qr _ (h b hb)

theorem genericRules (g : Generic T φ G) : Respects (Positive G) := by
  intro A B rule pos
  by_contra! neg
  obtain ⟨p, hp, pl⟩ := gather g A (fun q a => a ∈ q.1) (fun _ _ le _ h => le.1 h) pos
  have hn (b) (hb : b ∈ B) : ∃ q ∈ G, b ∈ q.2 := by
    obtain ⟨q, hq, h⟩ := g.meets b
    exact ⟨q, hq, h.resolve_left fun hh => neg b hb ⟨q, hq, hh⟩⟩
  obtain ⟨q, hq, qr⟩ := gather g B (fun q b => b ∈ q.2) (fun _ _ le _ h => le.2 h) hn
  obtain ⟨r, hr, pr, qq⟩ := g.directed p hp q hq
  exact g.valid r hr (.leaf rule (fun a ha => Or.inr (pr.1 (pl a ha)))
    (fun b hb => Or.inr (qq.2 (qr b hb))))

theorem premises (g : Generic T φ G) (b : L.Sentence) (hb : b ∈ T) :
    Positive G (sent b) := by
  obtain ⟨p, hp, h⟩ := g.meets (sent b)
  refine ⟨p, hp, h.resolve_right fun hn => g.valid p hp (.leaf (.id (sent b)) ?_ ?_)⟩
  · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    exact Or.inl ⟨b, hb, rfl⟩
  · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    exact Or.inr hn

theorem denied (g : Generic T φ G) : ¬ Positive G (sent φ) := by
  rintro ⟨p, hp, h⟩
  apply g.valid p hp
  apply Closed.leaf (.id (sent φ))
  · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    exact Or.inr h
  · simp

variable {V : Atom L → Prop} {M : Type} [L.Structure M]

theorem single (h : Respects V) {A : Finset (Atom L)} {a : Atom L}
    (r : Rule A {a}) (p : ∀ b ∈ A, V b) : V a := by
  simpa using h r p

theorem one (h : Respects V) {a b : Atom L} (r : Rule {a} {b}) (p : V a) : V b :=
  single h r (by simpa using p)

theorem termMap (e : Ground L → M)
    (hf : ∀ {k} (f : L.Functions k) (w : Fin k → Ground L),
      e (.app f w) = Structure.funMap f (e ∘ w))
    (v : Fin n → Ground L) (t : L.Term (Empty ⊕ Fin n)) :
    e (inst v t) = t.realize (Sum.elim Empty.elim (e ∘ v)) := by
  induction t with
  | var x => cases x with
    | inl y => exact y.elim
    | inr i => rfl
  | func f ts ih =>
    rw [inst, hf, Term.realize_func]
    exact congrArg (Structure.funMap f) (funext ih)

theorem truth (h : Respects V) (e : Ground L → M) (sur : Function.Surjective e)
    (he : ∀ x y, V (eq x y) ↔ e x = e y)
    (hf : ∀ {k} (f : L.Functions k) (w : Fin k → Ground L),
      e (.app f w) = Structure.funMap f (e ∘ w))
    (hr : ∀ {k} (R : L.Relations k) (w : Fin k → Ground L),
      V (rel R w) ↔ Structure.RelMap R (e ∘ w))
    (b : L.BoundedFormula Empty n) (v : Fin n → Ground L) :
    V (atF b v) ↔ b.Realize Empty.elim (e ∘ v) := by
  induction b with
  | falsum =>
    rw [BoundedFormula.Realize]
    exact iff_false_intro fun hv => by simpa using h (.bot v) (by simpa using hv)
  | equal t u =>
    refine (show V (atF (.equal t u) v) ↔ V (eq (inst v t) (inst v u)) from
      ⟨one h (.eqL t u v), one h (.eqR t u v)⟩).trans ?_
    rw [he, termMap e hf, termMap e hf, BoundedFormula.Realize]
  | rel R ts =>
    refine (show V (atF (.rel R ts) v) ↔ V (rel R (inst v ∘ ts)) from
      ⟨one h (.relL R ts v), one h (.relR R ts v)⟩).trans ?_
    rw [hr, BoundedFormula.Realize]
    simp only [Function.comp_def, termMap e hf]
  | imp b c ib ic =>
    rw [BoundedFormula.realize_imp, ← ib v, ← ic v]
    constructor
    · intro hi hb
      exact single h (.mp b c v) (by simp [hi, hb])
    · intro hi
      have d := h (.imp₁ b c v) (by simp)
      simp only [Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left] at d
      exact d.elim (fun hb => one h (.imp₂ b c v) (hi hb)) id
  | all b ih =>
    rw [BoundedFormula.realize_all]
    constructor
    · intro hu y
      obtain ⟨x, rfl⟩ := sur y
      rw [← Fin.comp_snoc]
      exact (ih _).mp (one h (.spec b v x) hu)
    · intro hu
      apply one h (.henkin b v)
      apply (ih _).mpr
      rw [Fin.comp_snoc]
      exact hu _

theorem atomEq (h : Respects V) : Equivalence (fun x y => V (eq x y)) where
  refl x := single h (.refl x) (by simp)
  symm := fun {x y} => one h (.sym x y)
  trans := fun {x y z} a b => single h (.trans x y z) (by simp [a, b])

theorem eqArgs {v w : Fin k → Ground L} (h : ∀ i, V (eq (v i) (w i))) :
    ∀ a ∈ eqs v w, V a := by
  simpa [eqs] using h

theorem sentenceIff (e : Ground L → M) (b : L.Sentence)
    (h : V (atF b Fin.elim0) ↔ BoundedFormula.Realize b Empty.elim (e ∘ Fin.elim0)) :
    V (sent b) ↔ M ⊨ b := by
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) (e ∘ Fin.elim0)]
  exact h

/- 在泛型等号关系下取商。同余规则保证用代表元解释函数和关系与选取无关。 -/
theorem countermodel (g : Generic T φ G) :
    ∃ (N : T.ModelType.{0,0,0}) (e : Ground L → N), Function.Surjective e ∧ ¬ N ⊨ φ ∧
      ∀ {m} (b : L.BoundedFormula Empty m) (v : Fin m → Ground L),
        Positive G (atF b v) ↔ b.Realize Empty.elim (e ∘ v) := by
  have h : Respects (Positive G) := genericRules g
  let s : Setoid (Ground L) := ⟨_, atomEq h⟩
  let D := Quotient s
  let e : Ground L → D := Quotient.mk s
  have sur : Function.Surjective e := Quotient.mk_surjective
  have he (x y) : Positive G (eq x y) ↔ e x = e y :=
    ⟨@Quotient.sound _ s x y, @Quotient.exact _ s x y⟩
  let rep : D → Ground L := Function.surjInv sur
  have re (x) : e (rep x) = x := Function.surjInv_eq sur x
  let : Nonempty D := ⟨e .seed⟩
  let : L.Structure D :=
    { funMap := fun f v => e (.app f (rep ∘ v))
      RelMap := fun R v => Positive G (rel R (rep ∘ v)) }
  have hf {j} (f : L.Functions j) (v : Fin j → Ground L) :
      e (.app f v) = Structure.funMap f (e ∘ v) := by
    apply (he _ (.app f (rep ∘ e ∘ v))).mp
    apply single h (.funCong _ _ _)
    apply eqArgs
    exact fun i => (he _ _).mpr (re (e (v i))).symm
  have hr {j} (R : L.Relations j) (v : Fin j → Ground L) :
      Positive G (rel R v) ↔ Structure.RelMap R (e ∘ v) := by
    change _ ↔ Positive G (rel R (rep ∘ e ∘ v))
    constructor
    · intro hv
      apply single h (.relCong R v _)
      rw [Finset.forall_mem_insert]
      exact ⟨hv, eqArgs fun i => (he _ _).mpr (re (e (v i))).symm⟩
    · intro hv
      apply single h (.relCong R (rep ∘ e ∘ v) v)
      rw [Finset.forall_mem_insert]
      exact ⟨hv, eqArgs fun i => (he _ _).mpr (re (e (v i)))⟩
  have hs (b : L.Sentence) : Positive G (sent b) ↔ D ⊨ b :=
    sentenceIff e b (truth h e sur he hf hr b Fin.elim0)
  let : D ⊨ T := ⟨fun b hb => (hs b).mp (premises g b hb)⟩
  exact ⟨Theory.ModelType.of T D, e, sur, fun hφ => denied g ((hs φ).mpr hφ),
    fun b v => truth h e sur he hf hr b v⟩

/- 可靠性。将每个反例项递归解释为使矩阵为假的元素（如有）。
   这一步表明 Henkin 规则并未给原语言增加额外假设。 -/
section Soundness
variable (M : Type) [L.Structure M] [Nonempty M]

noncomputable def valG : Ground L → M
  | .seed => Classical.choice inferInstance
  | .app f w => Structure.funMap f (fun i => valG (w i))
  | .wit b w => Classical.epsilon (fun x =>
      ¬ b.Realize Empty.elim (Fin.snoc (fun i => valG (w i)) x))

def holds : Atom L → Prop
  | .eq x y => valG M x = valG M y
  | .rel R w => Structure.RelMap R (valG M ∘ w)
  | .atF b v => b.Realize Empty.elim (valG M ∘ v)

theorem valApp (f : L.Functions k) (w : Fin k → Ground L) :
    valG M (.app f w) = Structure.funMap f (valG M ∘ w) := by
  rw [valG]
  rfl

theorem holdsEqs (v w : Fin k → Ground L) :
    (∀ a ∈ eqs v w, holds M a) ↔ valG M ∘ v = valG M ∘ w := by
  simp [eqs, holds, funext_iff]

theorem holdsRules : Respects (L := L) (holds M) := by
  intro A B r
  cases r with
  | id a => simp
  | refl x => simp [holds]
  | sym x y => simp [holds, eq_comm]
  | trans x y z => simp [holds]; exact Eq.trans
  | funCong f v w =>
    rw [holdsEqs]
    simp only [Finset.mem_singleton, exists_eq_left, holds, valApp]
    intro he
    rw [he]
  | relCong R v w =>
    rw [Finset.forall_mem_insert, holdsEqs]
    simp only [holds, Finset.mem_singleton, exists_eq_left]
    rintro ⟨hv, he⟩
    rwa [← he]
  | bot v => simp [holds, BoundedFormula.Realize]
  | eqL t u v => simp [holds, BoundedFormula.Realize, termMap _ (valApp M)]
  | eqR t u v => simp [holds, BoundedFormula.Realize, termMap _ (valApp M)]
  | relL R ts v => simp [holds, BoundedFormula.Realize, Function.comp_def, termMap _ (valApp M)]
  | relR R ts v => simp [holds, BoundedFormula.Realize, Function.comp_def, termMap _ (valApp M)]
  | mp b c v => simp [holds]
  | imp₁ b c v => simp [holds]; tauto
  | imp₂ b c v => simp [holds]; exact fun hc _ => hc
  | spec b v x =>
    simp only [Finset.mem_singleton, forall_eq, exists_eq_left]
    simp only [holds,
      BoundedFormula.realize_all, Fin.comp_snoc]
    exact fun hu => hu _
  | henkin b v =>
    simp only [Finset.mem_singleton, forall_eq, exists_eq_left]
    simp only [holds,
      BoundedFormula.realize_all, Fin.comp_snoc]
    intro hw x
    by_contra hn
    have hx : ∃ y, ¬ b.Realize (Empty.elim : Empty → M) (Fin.snoc (valG M ∘ v) y) := ⟨x, hn⟩
    rw [valG] at hw
    exact Classical.epsilon_spec hx hw

end Soundness

theorem closedSound (hv : Respects V) {Γ Δ : Set (Atom L)} (c : Closed Γ Δ)
    (hΓ : ∀ a ∈ Γ, V a) (hΔ : ∀ a ∈ Δ, ¬ V a) : False := by
  induction c with
  | leaf r l d =>
    obtain ⟨b, hb, v⟩ := hv r fun a ha => hΓ a (l ha)
    exact hΔ b (d hb) v
  | split a _ _ ih jh =>
    by_cases ha : V a
    · exact ih (Set.forall_mem_insert.mpr ⟨ha, hΓ⟩) hΔ
    · exact jh hΓ (Set.forall_mem_insert.mpr ⟨ha, hΔ⟩)

theorem sound (d : Provable T φ) : T ⊨ᵇ φ := by
  apply Theory.models_sentence_iff.mpr
  intro N
  have hs (b : L.Sentence) : holds N (sent b) ↔ N ⊨ b :=
    sentenceIff (valG N) b (by rw [holds])
  by_contra hn
  apply closedSound (holdsRules N) d
  · rintro _ ⟨b, hb, rfl⟩
    exact (hs b).mpr (T.realize_sentence_of_mem hb)
  · rintro _ rfl
    exact fun hv => hn ((hs φ).mp hv)

end OMA.S_mo_116686_c2

open OMA.S_mo_116686_c2 FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_116686_c2.main := by
  intro L T φ
  have build (h : ¬ Provable T φ) := genericExists h
  refine ⟨⟨?_, sound⟩, dense, ?_⟩
  · intro consequence
    by_contra h
    obtain ⟨G, g⟩ := build h
    obtain ⟨N, _, _, hn, _⟩ := countermodel g
    exact hn (Theory.models_sentence_iff.mp consequence N)
  · intro h
    obtain ⟨G, g⟩ := build h
    exact ⟨G, g, countermodel g⟩

