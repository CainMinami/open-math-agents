import OMAStatements.S_mo_419105_c2

open OMA.S_mo_419105_c2

namespace FlutedExample

/- A two-class variant of Ding's row argument. We test whether mixed
rows give opposite answers on targets of the same class (live or dead).
The two sources are allowed to be different. -/
def mixed : FL 1 := .conj (.ex .pos) (.ex .neg)

def clash (t : FL 2) : FL 0 :=
  .conj (.ex (.conj mixed (.ex (.conj .pos t))))
        (.ex (.conj mixed (.ex (.conj .neg t))))

def sentence : FL 0 := .disj (clash (.ex .pos)) (clash (.all .neg))

variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}

def Live (R : A → A → Prop) (x : A) := ∃ y, R x y
def Mixed (R : A → A → Prop) (x : A) := Live R x ∧ ∃ y, ¬ R x y

theorem witness : holds R sentence ↔
    ∃ x y z w, Mixed R x ∧ R x y ∧ Mixed R z ∧ ¬ R z w ∧ (Live R y ↔ Live R w) := by
  change ((∃ x, Mixed R x ∧ ∃ y, R x y ∧ Live R y) ∧
          (∃ z, Mixed R z ∧ ∃ w, ¬ R z w ∧ Live R w)) ∨
         ((∃ x, Mixed R x ∧ ∃ y, R x y ∧ ∀ a, ¬ R y a) ∧
          (∃ z, Mixed R z ∧ ∃ w, ¬ R z w ∧ ∀ a, ¬ R w a)) ↔ _
  constructor
  · rintro (⟨⟨x, hx, y, hxy, hy⟩, z, hz, w, hzw, hw⟩ |
            ⟨⟨x, hx, y, hxy, hy⟩, z, hz, w, hzw, hw⟩)
    · exact ⟨x, y, z, w, hx, hxy, hz, hzw, fun _ => hw, fun _ => hy⟩
    · exact ⟨x, y, z, w, hx, hxy, hz, hzw,
        fun ⟨a, h⟩ => (hy a h).elim, fun ⟨a, h⟩ => (hw a h).elim⟩
  · rintro ⟨x, y, z, w, hx, hxy, hz, hzw, he⟩
    by_cases h : Live R y
    · exact .inl ⟨⟨x, hx, y, hxy, h⟩, z, hz, w, hzw, he.mp h⟩
    · exact .inr ⟨⟨x, hx, y, hxy, fun a ha => h ⟨a, ha⟩⟩,
        z, hz, w, hzw, fun a ha => h (he.mpr ⟨a, ha⟩)⟩

theorem preserve (i : A ↪ B) (e : ∀ x y, R x y ↔ S (i x) (i y))
    (h : holds R sentence) : holds S sentence := by
  obtain ⟨x, y, z, w, hx, hxy, hz, hzw, he⟩ := witness.mp h
  have live (a) : Live R a → Live S (i a) := by
    rintro ⟨b, hb⟩
    exact ⟨i b, (e a b).mp hb⟩
  have mix (a) : Mixed R a → Mixed S (i a) := by
    rintro ⟨ha, b, hb⟩
    exact ⟨live a ha, i b, mt (e a b).mpr hb⟩
  apply witness.mpr
  by_contra bad
  -- A dead row gaining an edge becomes mixed and disagrees with x at i y.
  have stable (a) : Live S (i a) ↔ Live R a := by
    refine ⟨fun ha => ?_, live a⟩
    by_contra dead
    have hn : ¬ S (i a) (i y) := fun h' => dead ⟨y, (e a y).mpr h'⟩
    exact bad ⟨i x, i y, i a, i y, mix x hx, (e x y).mp hxy,
      ⟨ha, i y, hn⟩, hn, Iff.rfl⟩
  exact bad ⟨i x, i y, i z, i w, mix x hx, (e x y).mp hxy, mix z hz,
    mt (e z w).mpr hzw, (stable y).trans (he.trans (stable w).symm)⟩

def small (x y : Fin 3) : Prop := x = 0 ∧ y = 1
def target (x y : Bool) : Prop := x = false ∧ y = true

theorem separates : holds small sentence ∧ ¬ holds target sentence := by
  rw [witness, witness]
  constructor
  · have hm : Mixed small 0 :=
      ⟨⟨1, rfl, rfl⟩, 0, fun h => absurd h.2 (by decide)⟩
    refine ⟨0, 1, 0, 2, hm, ⟨rfl, rfl⟩, hm, fun h => absurd h.2 (by decide), ?_⟩
    constructor
    · rintro ⟨a, ha⟩
      exact absurd ha.1 (by decide)
    · rintro ⟨a, ha⟩
      exact absurd ha.1 (by decide)
  · rintro ⟨x, y, z, w, _, hxy, ⟨⟨a, ha⟩, _⟩, hzw, he⟩
    cases w with
    | true => exact hzw ⟨ha.1, rfl⟩
    | false =>
      obtain ⟨b, hb⟩ := he.mpr ⟨true, rfl, rfl⟩
      exact absurd (hxy.2.symm.trans hb.1) (by decide)

def Match {n : ℕ} (s : Fin n → Fin 3) (t : Fin n → Bool) : Prop :=
  (∀ h : 0 < n, s ⟨0, h⟩ = 0 → t ⟨0, h⟩ = false) ∧
  (∀ h : 1 < n, small (s ⟨1, h⟩) (s ⟨0, by omega⟩) ↔
    target (t ⟨1, h⟩) (t ⟨0, by omega⟩))

theorem step {n : ℕ} {s : Fin n → Fin 3} {t : Fin n → Bool} (m : Match s t)
    (a : Fin 3) : ∃ b : Bool, Match (Fin.cons a s) (Fin.cons b t) := by
  cases n with
  | zero =>
    refine ⟨false, fun _ _ => rfl, ?_⟩
    intro h
    omega
  | succ n =>
    by_cases h : small (s 0) a
    · refine ⟨true, ?_, ?_⟩
      · intro _ ha
        change a = 0 at ha
        exact absurd (ha.symm.trans h.2) (by decide)
      · intro _
        change small (s 0) a ↔ target (t 0) true
        exact ⟨fun _ => ⟨m.1 (by omega) h.1, rfl⟩, fun _ => h⟩
    · refine ⟨false, fun _ _ => rfl, ?_⟩
      intro _
      change small (s 0) a ↔ target (t 0) false
      simp [h, target]

theorem transfer {n : ℕ} (f : FL n) (hf : f.existential)
    {s : Fin n → Fin 3} {t : Fin n → Bool} (m : Match s t) :
    eval small f s → eval target f t := by
  induction f with
  | top => exact id
  | bot => exact id
  | pos => exact (m.2 (by omega)).mp
  | neg => exact mt (m.2 (by omega)).mpr
  | conj f g ih jh =>
    exact fun h => ⟨ih hf.1 m h.1, jh hf.2 m h.2⟩
  | disj f g ih jh =>
    exact Or.imp (ih hf.1 m) (jh hf.2 m)
  | ex f ih =>
    rintro ⟨a, ha⟩
    obtain ⟨b, mb⟩ := step m a
    exact ⟨b, ih hf mb ha⟩
  | all f ih => exact False.elim hf

end FlutedExample

open FlutedExample

theorem OMA.solution : type_of% @OMA.S_mo_419105_c2.main := by
  refine ⟨sentence, fun _ _ _ _ _ _ i e => preserve i e, ?_⟩
  rintro ⟨ψ, hψ, eqv⟩
  have m : Match (n := 0) Fin.elim0 Fin.elim0 := ⟨by intro h; omega, by intro h; omega⟩
  exact separates.2 ((eqv Bool target).mpr
    (transfer ψ hψ m ((eqv (Fin 3) small).mp separates.1)))
