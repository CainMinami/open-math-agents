import OMAStatements.S_mo_438224_c2

open OMA.S_mo_438224_c2
namespace ALMProof

variable {W P : Type} {R : W → W → Prop} {V : P → W → Prop}

theorem generated (q : Modal P) : Generated R V (satisfies R V q) := by
  induction q with
  | atom p => exact .atom p
  | bot => exact .bot
  | imp _ _ h k => exact .imp h k
  | box _ h => exact .box h

theorem represent {a : W → Prop} (h : Generated R V a) :
    ∃ q, satisfies R V q = a := by
  induction h with
  | atom p => exact ⟨.atom p, rfl⟩
  | bot => exact ⟨.bot, rfl⟩
  | imp _ _ ih ik =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨q, rfl⟩ := ik
    exact ⟨.imp p q, rfl⟩
  | box _ ih =>
    obtain ⟨p, rfl⟩ := ih
    exact ⟨.box p, rfl⟩

theorem translate {n k} (c : Clause n k) (x : Fin n → W) (p : Fin k → Modal P) :
    denote R V c x p ↔ eval R V c x (fun j => satisfies R V (p j)) := by
  induction c with
  | eq | rel | holds | bot => rfl
  | imp a b ha hb => exact imp_congr (ha x p) (hb x p)
  | allWorld a ha => exact forall_congr' fun w => ha (Fin.cases w x) p
  | allProp a ha =>
    rw [denote, eval]
    have step (q : Modal P) :
        denote R V a x (Fin.cases q p) ↔
        eval R V a x (Fin.cases (satisfies R V q) (fun j => satisfies R V (p j))) := by
      rw [ha]
      apply Iff.of_eq
      congr 1
      funext j
      cases j using Fin.cases <;> rfl
    constructor
    · intro h u hu
      obtain ⟨q, rfl⟩ := represent hu
      exact (step q).mp (h q)
    · intro h q
      exact (step q).mpr (h _ (generated q))

theorem point {n} (φ : Clause n 1) (x : Fin n → W) (w : W) :
    (∀ q, satisfies R V q w ↔ denote R V φ x (fun _ => q)) ↔
    BooleanTest R V (test R V φ x) ∧ w ∈ Core R V (test R V φ x) := by
  let T := test R V φ x
  constructor
  · intro h
    have e (a) (ha : Generated R V a) : T a ↔ a w := by
      obtain ⟨q, rfl⟩ := represent ha
      exact ((h q).trans (translate φ x (fun _ => q))).symm
    refine ⟨⟨fun ht => (e _ .bot).mp ht, ?_⟩, fun a ha => (e a ha).mp⟩
    intro a b ha hb
    exact (e _ (.imp ha hb)).trans (imp_congr (e a ha).symm (e b hb).symm)
  · rintro ⟨⟨hf, hi⟩, hw⟩ q
    rw [translate]
    change satisfies R V q w ↔ T (satisfies R V q)
    constructor
    · intro h
      by_contra hn
      exact hw _ (.imp (generated q) .bot)
        ((hi _ _ (generated q) .bot).mpr fun ht => (hn ht).elim) h
    · exact hw _ (generated q)

theorem finiteCore [Finite W] {T : (W → Prop) → Prop} (h : BooleanTest R V T) :
    Core R V T ≠ ∅ := by
  classical
  let _ := Fintype.ofFinite W
  intro empty
  have miss (w : W) : ∃ a, Generated R V a ∧ T a ∧ ¬ a w := by
    by_contra! hn
    have hw : w ∈ Core R V T := fun a ha ht => hn a ha ht
    rw [empty] at hw
    exact hw
  have cover (s : Finset W) : ∃ a, Generated R V a ∧ T a ∧ ∀ w ∈ s, ¬ a w := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, .imp .bot .bot, (h.2 _ _ .bot .bot).mpr id, by simp⟩
    | @insert w s _ ih =>
      obtain ⟨a, ha, ta, na⟩ := ih
      obtain ⟨b, hb, tb, nb⟩ := miss w
      refine ⟨_, .imp (.imp ha (.imp hb .bot)) .bot, ?_, ?_⟩
      · apply (h.2 _ _ (.imp ha (.imp hb .bot)) .bot).mpr
        intro ht
        exact (h.2 _ _ hb .bot).mp ((h.2 _ _ ha (.imp hb .bot)).mp ht ta) tb
      · intro v hv hv'
        apply hv'
        intro av bv
        rcases Finset.mem_insert.mp hv with rfl | hs
        · exact nb bv
        · exact na v hs av
  obtain ⟨a, _, ta, na⟩ := cover Finset.univ
  have e : a = fun _ => False := funext fun w => propext (iff_false_intro (na w (Finset.mem_univ w)))
  rw [e] at ta
  exact h.1 ta

end ALMProof

open ALMProof

theorem OMA.solution : type_of% @OMA.S_mo_438224_c2.main := by
  intro W P R V m n Φ
  let T := fun i x => test R V (Φ i) x
  have criterion (A) : IsALM R V n Φ A ↔ ∀ i x,
      BooleanTest R V (T i x) ∧ A i x ∈ Core R V (T i x) :=
    forall_congr' fun i => forall_congr' fun x => point (Φ i) x (A i x)
  have obstruction : (¬ ∃ A, IsALM R V n Φ A) ↔ ∃ i x,
      ¬ BooleanTest R V (T i x) ∨ Core R V (T i x) = ∅ := by
    constructor
    · intro hn
      by_contra! h
      have witness (i) (x) := (h i x).2
      exact hn ⟨fun i x => (witness i x).choose, (criterion _).mpr
        fun i x => ⟨(h i x).1, (witness i x).choose_spec⟩⟩
    · rintro ⟨i, x, bad⟩ ⟨A, ha⟩
      obtain ⟨hb, hw⟩ := (criterion A).mp ha i x
      exact bad.elim (fun h => h hb) (fun h => Set.nonempty_iff_ne_empty.mp ⟨_, hw⟩ h)
  refine ⟨criterion, obstruction, ?_⟩
  intro inst
  rw [obstruction]
  exact exists_congr fun i => exists_congr fun x =>
    ⟨fun bad hb => bad.elim (fun h => h hb) (finiteCore hb), Or.inl⟩
