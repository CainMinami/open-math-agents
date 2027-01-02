import OMAStatements.S_mo_77855_c2
import Mathlib

open OMA.S_mo_77855_c2

namespace EP77855

section General
variable {I : Type} [Preorder I] (N : Model I)

theorem near_symm {w : I} {x y : N.D w} (H : Near N x y) : Near N y x := by
  intro v h
  obtain ⟨u, k, e⟩ := H v h
  exact ⟨u, k, e.symm⟩

theorem near_refl {w : I} (x : N.D w) : Near N x x :=
  fun v _ => ⟨v, le_rfl, rfl⟩

theorem near_trans {w : I} {x y z : N.D w} (H : Near N x y) (K : Near N y z) : Near N x z := by
  intro v h
  obtain ⟨u, k, e⟩ := H v h
  obtain ⟨u', k', e'⟩ := K u (h.trans k)
  refine ⟨u', k.trans k', ?_⟩
  have e1 := congrArg (N.up k') e
  rw [N.comp, N.comp] at e1
  exact e1.trans e'

theorem near_up {w v : I} (h : w ≤ v) {x y : N.D w} (H : Near N x y) :
    Near N (N.up h x) (N.up h y) := by
  intro u k
  obtain ⟨u', l, e⟩ := H u (h.trans k)
  refine ⟨u', l, ?_⟩
  rw [N.comp, N.comp]
  exact e

/-- The class version of collection follows by choosing, uniformly on the double negation
classes, a set that collects preimages of every point of the class. -/
theorem part1 (hs : Separation N) (hc : Collection N) (he : SmallEquivalenceClasses N)
    (hch : SeparatedChoice N) : ClassCollection N := by
  intro F hF hfun
  obtain ⟨f, hf1, -, hf3⟩ := hch
    (fun w b s => ∀ v (h : w ≤ v) (b' : N.D v), Near N b' (N.up h b) → (∃ a, F v a b') →
      ∃ a, N.mem a (N.up h s) ∧ F v a b')
    (by
      intro w v h b s H u k b' hb' ha
      rw [N.comp] at hb'
      obtain ⟨a, h1, h2⟩ := H u (h.trans k) b' hb' ha
      refine ⟨a, ?_, h2⟩
      rw [N.comp]
      exact h1)
    (by
      intro w b b' s hbb H v h c hc' ha
      exact H v h c (near_trans N hc' (near_up N h (near_symm N hbb))) ha)
    (by
      intro w b
      obtain ⟨t, ht⟩ := he w b
      obtain ⟨s, hs'⟩ := hc (fun w x y => F w y x) (fun h _ _ hxy => hF h hxy) w t
      exact ⟨s, fun v h b' hb' ha => hs' v h b' ((ht v h b').2 hb') ha⟩)
  refine ⟨fun w a => ∃ b, F w a b ∧ N.mem a (f w b), ?_, ?_, ?_, ?_⟩
  · rintro w v h x ⟨b, h1, h2⟩
    refine ⟨N.up h b, hF h h1, ?_⟩
    rw [← hf3]
    exact N.mono h h2
  · rintro w a ⟨b, h1, -⟩
    exact ⟨b, h1⟩
  · intro w b hab
    have := hf1 w b w le_rfl b (by rw [N.ident]; exact near_refl N b) hab
    obtain ⟨a, h1, h2⟩ := this
    rw [N.ident] at h1
    exact ⟨a, ⟨b, h2, h1⟩, h2⟩
  · intro w b
    obtain ⟨s, hs'⟩ := hs (fun v x => ∃ h : w ≤ v, F v x (N.up h b))
      (by
        rintro u v k x ⟨h, hx⟩
        refine ⟨h.trans k, ?_⟩
        have := hF k hx
        rw [N.comp] at this
        exact this) w (f w b)
    refine ⟨s, fun v h a => ?_⟩
    rw [hs' v h a, hf3]
    constructor
    · rintro ⟨h1, _, h2⟩
      exact ⟨⟨_, h2, h1⟩, h2⟩
    · rintro ⟨⟨b', h1, h2⟩, h3⟩
      have := hfun v a _ _ h1 h3
      subst this
      exact ⟨h2, h, h3⟩

end General

/-- The data of the lower world over the universe of sets. -/
structure Two where
  E : Type 1
  p : E → ZFSet.{0}
  m : E → E → Prop
  mp : ∀ {x y}, m x y → p x ∈ p y
  ext : ∀ {x y}, p x = p y → (∀ z, m z x ↔ m z y) → x = y
  mkE : ∀ (S : Set E) [Small.{0} S] (B : ZFSet.{0}), (∀ a ∈ S, p a ∈ B) →
    ∃ y, p y = B ∧ ∀ x, m x y ↔ x ∈ S
  sm : ∀ y, Small.{0} {x | m x y}
  wf : WellFounded m

/-! ### Construction of the lower world as hereditary pairs -/

noncomputable def sndZ (x : ZFSet.{0}) : ZFSet.{0} :=
  Classical.epsilon fun B => ∃ A, x = ZFSet.pair A B

noncomputable def fstZ (x : ZFSet.{0}) : ZFSet.{0} :=
  Classical.epsilon fun A => ∃ B, x = ZFSet.pair A B

theorem sndZ_pair (A B : ZFSet.{0}) : sndZ (ZFSet.pair A B) = B := by
  have h : ∃ B', ∃ A', ZFSet.pair A B = ZFSet.pair A' B' := ⟨B, A, rfl⟩
  obtain ⟨A', h'⟩ := Classical.epsilon_spec h
  exact (ZFSet.pair_inj.1 h').2.symm

theorem fstZ_pair (A B : ZFSet.{0}) : fstZ (ZFSet.pair A B) = A := by
  have h : ∃ A', ∃ B', ZFSet.pair A B = ZFSet.pair A' B' := ⟨A, B, rfl⟩
  obtain ⟨B', h'⟩ := Classical.epsilon_spec h
  exact (ZFSet.pair_inj.1 h').1.symm

inductive Good : ZFSet.{0} → Prop
  | mk (A B : ZFSet.{0}) (h : ∀ a ∈ A, Good a) (h' : ∀ a ∈ A, sndZ a ∈ B) :
      Good (ZFSet.pair A B)

theorem small_mem (z : ZFSet.{0}) : Small.{0} {x : ZFSet.{0} | x ∈ z} := by
  induction z using Quotient.inductionOn with
  | h z =>
    have : {x : ZFSet.{0} | x ∈ (ZFSet.mk z)} ⊆ Set.range (fun i : z.Type => ZFSet.mk (z.Func i)) := by
      intro x hx
      induction x using Quotient.inductionOn with
      | h x =>
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, (Quotient.sound hi).symm⟩
    exact small_subset this

theorem small_sub {α : Type 1} {s t : Set α} (ht : Small.{0} t) (h : s ⊆ t) : Small.{0} s :=
  small_subset h

theorem exists_set (S : Set ZFSet.{0}) [Small.{0} S] : ∃ z : ZFSet.{0}, ∀ x, x ∈ z ↔ x ∈ S := by
  refine ⟨ZFSet.range (fun i : Shrink.{0} S => ((equivShrink S).symm i).1), fun x => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((equivShrink S).symm i).2
  · intro hx
    exact ⟨equivShrink S ⟨x, hx⟩, by simp⟩

theorem exists_two : Nonempty Two := by
  refine ⟨{ E := {x : ZFSet.{0} // Good x}
            p := fun x => sndZ x.1
            m := fun x y => x.1 ∈ fstZ y.1
            mp := ?_
            ext := ?_
            mkE := ?_
            sm := ?_
            wf := ?_ }⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    cases hy with
    | mk A B h1 h2 =>
      simp only [fstZ_pair, sndZ_pair] at h ⊢
      exact h2 x h
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h h'
    apply Subtype.ext
    cases hx with
    | mk A B h1 h2 =>
      cases hy with
      | mk A' B' h1' h2' =>
        simp only [fstZ_pair, sndZ_pair] at h h' ⊢
        subst h
        have : A = A' := by
          apply ZFSet.ext
          intro z
          constructor
          · intro hz
            exact (h' ⟨z, h1 z hz⟩).1 hz
          · intro hz
            exact (h' ⟨z, h1' z hz⟩).2 hz
        rw [this]
  · intro S _ B hB
    obtain ⟨A, hA⟩ := exists_set (Subtype.val '' S)
    have g1 : ∀ a ∈ A, Good a := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := (hA a).1 ha
      exact b.2
    have g2 : ∀ a ∈ A, sndZ a ∈ B := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := (hA a).1 ha
      exact hB b hb
    refine ⟨⟨ZFSet.pair A B, Good.mk A B g1 g2⟩, sndZ_pair A B, fun x => ?_⟩
    simp only [fstZ_pair]
    rw [hA]
    constructor
    · rintro ⟨b, hb, e⟩
      rwa [← Subtype.ext e]
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro y
    have := small_mem (fstZ y.1)
    exact small_of_injective (β := {x : ZFSet.{0} | x ∈ fstZ y.1})
      (f := fun x : {x : {x : ZFSet.{0} // Good x} | x.1 ∈ fstZ y.1} => ⟨x.1.1, x.2⟩)
      (fun a b hab => by
        have h3 : a.1.1 = b.1.1 :=
          congrArg (fun q : {x : ZFSet.{0} | x ∈ fstZ y.1} => q.1) hab
        exact Subtype.ext (Subtype.ext h3))
  · constructor
    rintro ⟨x, hx⟩
    induction hx with
    | mk A B h1 h2 ih =>
      constructor
      rintro ⟨y, hy⟩ h
      simp only [fstZ_pair] at h
      exact ih y h

/-! ### The two-world model -/

variable (T : Two)

def DB : Bool → Type 1
  | false => T.E
  | true => ZFSet.{0}

def upB : ∀ {w v : Bool}, w ≤ v → DB T w → DB T v
  | false, false, _, x => x
  | false, true, _, x => T.p x
  | true, true, _, x => x
  | true, false, h, _ => absurd h (by decide)

def memB : ∀ {w : Bool}, DB T w → DB T w → Prop
  | false, x, y => T.m x y
  | true, x, y => @Membership.mem ZFSet.{0} ZFSet.{0} _ y x

def NB : Model Bool where
  D := DB T
  up := upB T
  ident := by
    intro w x
    cases w <;> rfl
  comp := by
    intro w v u h k x
    cases w <;> cases v <;> cases u <;>
      first
      | rfl
      | exact absurd h (by decide)
      | exact absurd k (by decide)
  mem := memB T
  mono := by
    intro w v h x y hxy
    cases w <;> cases v
    · exact hxy
    · exact T.mp hxy
    · exact absurd h (by decide)
    · exact hxy

theorem smem : ∀ (v : Bool) (X : (NB T).D v), Small.{0} {z | (NB T).mem z X}
  | false, X => T.sm X
  | true, X => small_mem X

theorem build (w : Bool) (Q : ∀ v, w ≤ v → (NB T).D v → Prop)
    (hQ : ∀ u v (h : w ≤ u) (k : u ≤ v) z, Q u h z → Q v (h.trans k) ((NB T).up k z))
    (hsm : ∀ v h, Small.{0} {z | Q v h z}) :
    ∃ a : (NB T).D w, ∀ v (h : w ≤ v) z, (NB T).mem z ((NB T).up h a) ↔ Q v h z := by
  cases w with
  | true =>
    have := hsm true le_rfl
    obtain ⟨a, ha⟩ := @exists_set {z : ZFSet.{0} | Q true le_rfl z} this
    refine ⟨a, fun v h z => ?_⟩
    cases v with
    | false => exact absurd h (by decide)
    | true => exact ha z
  | false =>
    have h0 := hsm false le_rfl
    have h1 := hsm true (by decide)
    obtain ⟨B, hB⟩ := @exists_set {z : ZFSet.{0} | Q true (by decide) z} h1
    obtain ⟨y, hy1, hy2⟩ := @Two.mkE T {z | Q false le_rfl z} h0 B (by
      intro a ha
      rw [hB]
      exact hQ false true le_rfl (by decide) a ha)
    refine ⟨y, fun v h z => ?_⟩
    cases v with
    | false => exact hy2 z
    | true =>
      have : (NB T).up h y = B := hy1
      rw [this]
      exact hB z

theorem extN (w : Bool) (x y : (NB T).D w) (h1 : SubsetAt (NB T) x y)
    (h2 : SubsetAt (NB T) y x) : x = y := by
  cases w with
  | true =>
    apply ZFSet.ext
    intro z
    exact ⟨h1 true le_rfl z, h2 true le_rfl z⟩
  | false =>
    apply T.ext
    · apply ZFSet.ext
      intro z
      exact ⟨h1 true (by decide) z, h2 true (by decide) z⟩
    · intro z
      exact ⟨h1 false le_rfl z, h2 false le_rfl z⟩

theorem small_fiber (B : ZFSet.{0}) : Small.{0} {x : T.E | T.p x = B} := by
  induction B using ZFSet.inductionOn with
  | _ B ih =>
    have hB := small_mem B
    have hi : ∀ b : {b : ZFSet.{0} | b ∈ B}, Small.{0} {x : T.E | T.p x = b.1} :=
      fun b => ih b.1 b.2
    have hU : Small.{0} (⋃ b : {b : ZFSet.{0} | b ∈ B}, {x : T.E | T.p x = b.1} : Set T.E) :=
      small_iUnion _
    have hT : Small.{0} {x : T.E | T.p x ∈ B} := by
      refine small_sub hU ?_
      intro x hx
      exact Set.mem_iUnion.2 ⟨⟨T.p x, hx⟩, rfl⟩
    refine small_of_injective (β := Set {x : T.E | T.p x ∈ B})
      (f := fun x => {t | T.m t.1 x.1}) ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    have hx' : T.p x = B := hx
    have hy' : T.p y = B := hy
    apply T.ext (hx'.trans hy'.symm)
    intro z
    constructor
    · intro hz
      have h3 : T.p z ∈ B := hx' ▸ T.mp hz
      exact (Set.ext_iff.1 hxy ⟨z, h3⟩).1 hz
    · intro hz
      have h3 : T.p z ∈ B := hy' ▸ T.mp hz
      exact (Set.ext_iff.1 hxy ⟨z, h3⟩).2 hz

theorem near_true (x y : (NB T).D true) : Near (NB T) x y ↔ x = y := by
  constructor
  · intro H
    obtain ⟨u, k, e⟩ := H true le_rfl
    cases u with
    | false => exact absurd k (by decide)
    | true => exact e
  · rintro rfl
    exact near_refl _ _

theorem near_false (x y : (NB T).D false) : Near (NB T) x y ↔ T.p x = T.p y := by
  constructor
  · intro H
    obtain ⟨u, k, e⟩ := H true (by decide)
    cases u with
    | false => exact absurd k (by decide)
    | true => exact e
  · intro e v h
    exact ⟨true, by cases v <;> decide, e⟩

theorem near_small (v : Bool) (b : (NB T).D v) : Small.{0} {x | Near (NB T) x b} := by
  cases v with
  | true =>
    have : {x | Near (NB T) x b} = {b} := by
      ext x
      exact near_true T x b
    rw [this]
    infer_instance
  | false =>
    have : {x | Near (NB T) x b} = {x : T.E | T.p x = T.p b} := by
      ext x
      exact near_false T x b
    rw [this]
    exact small_fiber T _

theorem smallEq : SmallEquivalenceClasses (NB T) := by
  intro w b
  refine build T w (fun v h x => Near (NB T) x ((NB T).up h b)) ?_ ?_
  · intro u v h k z hz
    have := near_up (NB T) k hz
    rw [(NB T).comp] at this
    exact this
  · intro v h
    exact near_small T v _

theorem sepChoice : SeparatedChoice (NB T) := by
  intro R hR hN htot
  have he : ∀ B : ZFSet.{0}, ∃ e : T.E, T.p e = B := by
    intro B
    obtain ⟨y, hy, -⟩ := T.mkE ∅ B (by simp)
    exact ⟨y, hy⟩
  choose e he using he
  choose g hg using fun B : ZFSet.{0} => htot false (e B)
  have key : ∀ x : T.E, R false x (g (T.p x)) := by
    intro x
    exact hN false (e (T.p x)) x _ ((near_false T _ _).2 (he _)) (hg _)
  refine ⟨fun w => match w with
    | false => fun x => g (T.p x)
    | true => fun B => T.p (g B), ?_, ?_, ?_⟩
  · intro w x
    cases w with
    | false => exact key x
    | true =>
      have h := hR (show false ≤ true by decide) (hg x)
      have h' : (NB T).up (show false ≤ true by decide) (e x) = x := he x
      rw [h'] at h
      exact h
  · intro w x y hxy
    cases w with
    | false =>
      have := (near_false T _ _).1 hxy
      show g (T.p x) = g (T.p y)
      rw [this]
    | true =>
      have := (near_true T _ _).1 hxy
      rw [this]
  · intro w v h x
    cases w <;> cases v
    · rfl
    · rfl
    · exact absurd h (by decide)
    · rfl

theorem succN (w : Bool) (x : (NB T).D w) : ∃ a : (NB T).D w, ∀ v (h : w ≤ v) z,
    (NB T).mem z ((NB T).up h a) ↔ z = (NB T).up h x ∨ (NB T).mem z ((NB T).up h x) := by
  refine build T w (fun v h z => z = (NB T).up h x ∨ (NB T).mem z ((NB T).up h x)) ?_ ?_
  · rintro u v h k z (rfl | hz)
    · left
      rw [(NB T).comp]
    · right
      have := (NB T).mono k hz
      rw [(NB T).comp] at this
      exact this
  · intro v h
    have := smem T v ((NB T).up h x)
    have h2 : Small.{0} (({(NB T).up h x} : Set ((NB T).D v)) ∪
      {z | (NB T).mem z ((NB T).up h x)} : Set ((NB T).D v)) := small_union _ _
    exact h2

theorem emptyN (w : Bool) : ∃ a : (NB T).D w, ∀ v (h : w ≤ v) z,
    ¬ (NB T).mem z ((NB T).up h a) := by
  obtain ⟨a, ha⟩ := build T w (fun _ _ _ => False) (fun _ _ _ _ _ h => h) (fun v h => by
    have : Small.{0} (∅ : Set ((NB T).D v)) := inferInstance
    exact this)
  exact ⟨a, fun v h z hz => (ha v h z).1 hz⟩

theorem sepN : Separation (NB T) := by
  intro P hP w a
  refine build T w (fun v h x => (NB T).mem x ((NB T).up h a) ∧ P v x) ?_ ?_
  · rintro u v h k z ⟨h1, h2⟩
    have := (NB T).mono k h1
    rw [(NB T).comp] at this
    exact ⟨this, hP k h2⟩
  · intro v h
    have := smem T v ((NB T).up h a)
    exact small_sub this (fun z (hz : (NB T).mem z ((NB T).up h a) ∧ P v z) => hz.1)

theorem collN : Collection (NB T) := by
  classical
  intro R hR w a
  have hc : ∀ u (x : (NB T).D u), ∃ y, (∃ y, R u x y) → R u x y := by
    intro u x
    by_cases h : ∃ y, R u x y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose c hc using hc
  obtain ⟨s, hs⟩ := build T w (fun v _ y => ∃ (u : Bool) (h1 : w ≤ u) (k : u ≤ v)
      (x : (NB T).D u), (NB T).mem x ((NB T).up h1 a) ∧ y = (NB T).up k (c u x))
    (by
      rintro u v h k z ⟨u', h1, k', x, hx, rfl⟩
      exact ⟨u', h1, k'.trans k, x, hx, (NB T).comp _ _ _⟩)
    (by
      intro v h
      have hi : ∀ u : {u : Bool // w ≤ u ∧ u ≤ v},
          Small.{0} {x | (NB T).mem x ((NB T).up u.2.1 a)} := fun u => smem T _ _
      refine small_sub (t := Set.range (fun q : (Σ u : {u : Bool // w ≤ u ∧ u ≤ v},
        {x | (NB T).mem x ((NB T).up u.2.1 a)}) => (NB T).up q.1.2.2 (c q.1.1 q.2.1))) inferInstance ?_
      rintro y ⟨u, h1, k, x, hx, rfl⟩
      exact ⟨⟨⟨u, h1, k⟩, ⟨x, hx⟩⟩, rfl⟩)
  refine ⟨s, fun v h x hx hy => ⟨c v x, ?_, hc v x hy⟩⟩
  rw [hs v h]
  exact ⟨v, h, le_rfl, x, hx, ((NB T).ident _).symm⟩

theorem powerN (w : Bool) (x : (NB T).D w) : ∃ a : (NB T).D w, ∀ v (h : w ≤ v) z,
    (NB T).mem z ((NB T).up h a) ↔ SubsetAt (NB T) z ((NB T).up h x) := by
  refine build T w (fun v h z => SubsetAt (NB T) z ((NB T).up h x)) ?_ ?_
  · intro u v h k z hz u' k' t ht
    rw [(NB T).comp] at ht ⊢
    have := hz u' (k.trans k') t ht
    rw [(NB T).comp] at this
    exact this
  · intro v h
    generalize (NB T).up h x = X
    have hi : ∀ u : {u : Bool // v ≤ u}, Small.{0} {t | (NB T).mem t ((NB T).up u.2 X)} :=
      fun u => smem T _ _
    refine small_of_injective
      (β := Set (Σ u : {u : Bool // v ≤ u}, {t | (NB T).mem t ((NB T).up u.2 X)}))
      (f := fun z => {q | (NB T).mem q.2.1 ((NB T).up q.1.2 z.1)}) ?_
    rintro ⟨y, hy⟩ ⟨z, hz⟩ hyz
    apply Subtype.ext
    apply extN T v
    · intro u k t ht
      exact (Set.ext_iff.1 hyz ⟨⟨u, k⟩, ⟨t, hy u k t ht⟩⟩).1 ht
    · intro u k t ht
      exact (Set.ext_iff.1 hyz ⟨⟨u, k⟩, ⟨t, hz u k t ht⟩⟩).2 ht

theorem unionN (w : Bool) (x : (NB T).D w) : ∃ a : (NB T).D w, ∀ v (h : w ≤ v) z,
    (NB T).mem z ((NB T).up h a) ↔ ∃ y, (NB T).mem y ((NB T).up h x) ∧ (NB T).mem z y := by
  refine build T w (fun v h z => ∃ y, (NB T).mem y ((NB T).up h x) ∧ (NB T).mem z y) ?_ ?_
  · rintro u v h k z ⟨y, h1, h2⟩
    refine ⟨(NB T).up k y, ?_, (NB T).mono k h2⟩
    have := (NB T).mono k h1
    rw [(NB T).comp] at this
    exact this
  · intro v h
    have h1 := smem T v ((NB T).up h x)
    have h2 : ∀ y : {y | (NB T).mem y ((NB T).up h x)}, Small.{0} {z | (NB T).mem z y.1} :=
      fun y => smem T v y.1
    have h3 : Small.{0} (⋃ y : {y | (NB T).mem y ((NB T).up h x)}, {z | (NB T).mem z y.1} :
      Set ((NB T).D v)) := small_iUnion _
    refine small_sub h3 ?_
    rintro z ⟨y, hy, hz⟩
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hz⟩

theorem pairN (w : Bool) (x y : (NB T).D w) : ∃ a : (NB T).D w, ∀ v (h : w ≤ v) z,
    (NB T).mem z ((NB T).up h a) ↔ z = (NB T).up h x ∨ z = (NB T).up h y := by
  refine build T w (fun v h z => z = (NB T).up h x ∨ z = (NB T).up h y) ?_ ?_
  · rintro u v h k z (rfl | rfl)
    · left
      rw [(NB T).comp]
    · right
      rw [(NB T).comp]
  · intro v h
    have h2 : Small.{0} (({(NB T).up h x} : Set ((NB T).D v)) ∪
      {(NB T).up h y} : Set ((NB T).D v)) := small_union _ _
    exact h2

theorem infN (w : Bool) : InfinityAt (NB T) w := by
  obtain ⟨e, he⟩ := emptyN T w
  choose S hS using succN T w
  let a : ℕ → (NB T).D w := fun n => Nat.rec e (fun _ x => S x) n
  obtain ⟨s, hs⟩ := build T w (fun v h z => ∃ n, (NB T).up h (a n) = z)
    (by
      rintro u v h k z ⟨n, rfl⟩
      exact ⟨n, ((NB T).comp _ _ _).symm⟩)
    (by
      intro v h
      have : Small.{0} (Set.range (fun n => (NB T).up h (a n))) := inferInstance
      exact this)
  exact ⟨a, s, fun v h z => ⟨he v h z, fun n => hS (a n) v h z, hs v h z⟩⟩

theorem indN : ∀ P, Persistent (NB T) P → ∀ w,
    (∀ v, w ≤ v → ∀ x : (NB T).D v,
      (∀ u (h : v ≤ u) (z : (NB T).D u), (NB T).mem z ((NB T).up h x) → P u z) → P v x) →
    ∀ x : (NB T).D w, P w x := by
  intro P _ w H
  have h1 : ∀ x : ZFSet.{0}, P true x := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      refine H true (by cases w <;> decide) x ?_
      intro u h z hz
      cases u with
      | false => exact absurd h (by decide)
      | true => exact ih z hz
  cases w with
  | true => exact h1
  | false =>
    intro x
    refine T.wf.induction (C := fun x => P false x) x ?_
    intro x ih
    refine H false le_rfl x ?_
    intro u h z hz
    cases u with
    | false => exact ih z hz
    | true => exact h1 z

theorem izfN : IZF (NB T) where
  ext := extN T
  empty := emptyN T
  pair := pairN T
  union := unionN T
  power := powerN T
  infinity := infN T
  sep := sepN T
  coll := collN T
  induction := indN T

theorem undec : UndecidedMembership (NB T) := by
  obtain ⟨x, hx, -⟩ := T.mkE ∅ ∅ (by simp)
  obtain ⟨y, hy, hy'⟩ := T.mkE ∅ {∅} (by simp)
  refine ⟨false, true, by decide, x, y, fun h => ((hy' x).1 h).elim, ?_⟩
  show T.p x ∈ T.p y
  rw [hx, hy]
  simp

end EP77855

open EP77855 in
theorem OMA.solution : type_of% @OMA.S_mo_77855_c2.main := by
  refine ⟨fun I _ N h1 h2 h3 h4 => part1 N h1 h2 h3 h4, ?_⟩
  obtain ⟨T⟩ := exists_two
  exact ⟨NB T, izfN T, smallEq T, sepChoice T, undec T,
    part1 (NB T) (sepN T) (collN T) (smallEq T) (sepChoice T)⟩
