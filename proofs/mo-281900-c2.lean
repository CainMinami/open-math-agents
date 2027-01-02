import OMAStatements.S_mo_281900_c2
open OMA.S_mo_281900_c2
namespace Circuit

private theorem edgeEq {x y : Edge} (a : x.src = y.src) (b : x.dst = y.dst)
    (c : x.inside = y.inside) : x = y := by
  cases x; cases y; simp_all

private def nd (a b : Bool) := !(a && b)

private def pack (a b c : Bool) : Edge :=
  ⟨a,b,a && b && c, by simp_all⟩

private def bit (a b : Bool) (u w : Edge) :=
  if a then (if b then u.inside else u.dst)
  else (if b then u.src else nd u.inside w.inside)

private def gate : Gate := ⟨6, {
  v := fun x => nd (x 0) (x 1)
  e := fun x => pack (nd (x 0).src (x 1).src) (nd (x 0).dst (x 1).dst)
    (bit (x 2).src (x 3).src (x 4) (x 5))
  source := fun _ => rfl
  target := fun _ => rfl }⟩

private theorem complete {X : Type} [Finite X] (P : (X → Bool) → Prop)
    (seed : ∃ f, P f)
    (nand : ∀ f g, P f → P g → P (fun x => nd (f x) (g x)))
    (sep : ∀ x y : X, x ≠ y → ∃ f, P f ∧ f x ≠ f y)
    (goal : X → Bool) : P goal := by
  classical
  have neg (f) (h : P f) : P (fun x => !(f x)) := by
    simpa [nd] using nand f f h h
  obtain ⟨s, hs⟩ := seed
  have top : P (fun _ => true) := by
    simpa [nd] using nand s _ hs (neg s hs)
  have meet (A : Finset X) (q : X → X → Prop)
      (hq : ∀ i, ∃ f, P f ∧ ∀ x, f x = true ↔ q i x) :
      ∃ f, P f ∧ ∀ x, f x = true ↔ ∀ i ∈ A, q i x := by
    induction A using Finset.induction_on with
    | empty => exact ⟨_, top, by simp⟩
    | @insert i A _ ih =>
      obtain ⟨f,hf,ef⟩ := hq i
      obtain ⟨g,hg,eg⟩ := ih
      exact ⟨_, neg _ (nand _ _ hf hg), by simp [nd, ef, eg]⟩
  letI := Fintype.ofFinite X
  have point (i : X) : ∃ f, P f ∧ ∀ x, f x = true ↔ x = i := by
    have aux (j : X) : ∃ f, P f ∧ f i = true ∧ (i ≠ j → f j = false) := by
      by_cases h : i = j
      · exact ⟨_, top, rfl, by simp [h]⟩
      obtain ⟨f,hf,e⟩ := sep i j h
      cases a : f i with
      | true => exact ⟨f,hf,a, fun _ => by cases b : f j <;> simp [a,b] at e ⊢⟩
      | false => exact ⟨_, neg f hf, by simp [a], fun _ => by cases b : f j <;> simp [a,b] at e ⊢⟩
    choose F H T U using aux
    obtain ⟨f,hf,ef⟩ := meet Finset.univ (fun j x => F j x = true)
      (fun j => ⟨_, H j, fun _ => Iff.rfl⟩)
    refine ⟨f,hf,fun x => (ef x).trans ?_⟩
    constructor
    · intro h
      by_contra ne
      exact Bool.false_ne_true ((U x (Ne.symm ne)).symm.trans (h x (Finset.mem_univ x)))
    · rintro rfl j _
      exact T j
  obtain ⟨f,hf,ef⟩ := meet Finset.univ (fun i x => x = i → goal i = true) (by
    intro i
    cases h : goal i with
    | true => exact ⟨_, top, by simp⟩
    | false =>
      obtain ⟨g,hg,eg⟩ := point i
      exact ⟨_, neg g hg, fun x => by rw [← eg x]; cases g x <;> simp⟩)
  have eq : f = goal := by
    funext x
    simpa using ef x
  exact eq ▸ hf

private structure C (S : Set Gate) (n : ℕ) extends Hom n where
  ok : Built S n v e

variable {S : Set Gate} {n : ℕ}

private def wire (i : Fin n) : C S n :=
  ⟨⟨fun x => x i, fun x => x i, fun _ => rfl, fun _ => rfl⟩, .wire i⟩

private def run (h : gate ∈ S) (a b c d u w : C S n) : C S n :=
  let F : Fin 6 → C S n := ![a,b,c,d,u,w]
  ⟨⟨fun x => nd (a.v x) (b.v x),
    fun x => pack (nd (a.e x).src (b.e x).src) (nd (a.e x).dst (b.e x).dst)
      (bit (c.e x).src (d.e x).src (u.e x) (w.e x)),
    fun x => congrArg₂ nd (a.source x) (b.source x),
    fun x => congrArg₂ nd (a.target x) (b.target x)⟩,
    .applyGate gate h (fun i => (F i).v) (fun i => (F i).e) (fun i => (F i).ok)⟩

private theorem synth (h : gate ∈ S) (s : C S n) (f : Hom n) : Built S n f.v f.e := by
  have vertex (g : (Fin n → Bool) → Bool) : ∃ a : C S n, a.v = g := by
    apply complete (fun g => ∃ a : C S n, a.v = g) ⟨_, s, rfl⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨run h a b s s s s, rfl⟩
    · intro x y ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      exact ⟨_, ⟨wire i,rfl⟩, hi⟩
  obtain ⟨z,hz⟩ := vertex (fun _ => false)
  obtain ⟨t,ht⟩ := vertex (fun _ => true)
  have readBit (c d u w : C S n) (x : Fin n → Edge) :
      ((run h z z c d u w).e x).inside =
      bit (c.v (fun i => (x i).src)) (d.v (fun i => (x i).src)) (u.e x) (w.e x) := by
    simp [run, pack, z.source, z.target, hz, c.source, d.source, nd]
  have edge : ∃ a : C S n, (fun x => (a.e x).inside) = fun x => (f.e x).inside := by
    apply complete (fun g => ∃ a : C S n, (fun x => (a.e x).inside) = g) ⟨_, s, rfl⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨run h z z z z a b, funext fun x => by rw [readBit, hz]; rfl⟩
    · intro x y ne
      by_contra! H
      apply ne
      funext i
      have same (c d : C S n) := H _ ⟨run h z z c d (wire i) s, rfl⟩
      apply edgeEq
      · simpa [readBit, hz, ht, bit, wire] using same z t
      · simpa [readBit, hz, ht, bit, wire] using same t z
      · simpa [readBit, hz, ht, bit, wire] using same t t
  obtain ⟨a, ha⟩ := edge
  obtain ⟨b, hb⟩ := vertex (fun x => !(f.v x))
  let out := run h b b t t a s
  have hv : out.v = f.v := by funext x; simp [out, run, hb, nd]
  have he : out.e = f.e := by
    funext x
    have L : (out.e x).src = (f.e x).src := (out.source x).trans (by rw [hv, f.source])
    have R : (out.e x).dst = (f.e x).dst := (out.target x).trans (by rw [hv, f.target])
    refine edgeEq L R ?_
    change ((out.e x).src && (out.e x).dst &&
      bit (t.e x).src (t.e x).src (a.e x) (s.e x)) = _
    rw [L, R, t.source, ht]
    change ((f.e x).src && (f.e x).dst && (a.e x).inside) = _
    rw [congrFun ha x]
    cases e : (f.e x).inside with
    | false => simp
    | true => simp [(f.e x).valid e]
  rw [← hv, ← he]
  exact out.ok

private def constHom (m : ℕ) (b : Bool) : Hom m :=
  ⟨fun _ => b, fun _ => pack b b false, fun _ => rfl, fun _ => rfl⟩

private def zero : Gate := ⟨0, constHom 0 false⟩

private def start (h : zero ∈ S) : C S n :=
  ⟨constHom n false, .applyGate zero h Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)⟩

private theorem closed {g : Gate} {v e} (p : Built {g} 0 v e) :
    g.arity = 0 ∧ v Fin.elim0 = g.op.v (fun _ => false) := by
  induction p with
  | wire i => exact Fin.elim0 i
  | applyGate k hk V E _ ih =>
    have eq : k = g := hk
    subst k
    by_cases h : Nonempty (Fin g.arity)
    · obtain ⟨i⟩ := h
      have := (ih i).1
      have := i.isLt
      omega
    · haveI : IsEmpty (Fin g.arity) := not_nonempty_iff.mp h
      refine ⟨?_, congrArg g.op.v (Subsingleton.elim _ _)⟩
      by_contra hn
      exact h ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩

end Circuit
open Circuit

theorem OMA.solution : type_of% @OMA.S_mo_281900_c2.main := by
  refine ⟨⟨gate, fun n hn => synth (by simp) (wire ⟨0, hn⟩)⟩, ?_,
    ⟨gate, zero, fun n _ => synth (by simp) (start (by simp))⟩, ?_⟩
  · intro H
    have aux : ∀ v e, Built ∅ 1 v e → v (fun _ => true) = true := by
      intro v e p
      cases p with
      | wire => rfl
      | applyGate _ hg => exact False.elim hg
    exact Bool.false_ne_true (aux _ _ (H 1 le_rfl (constHom 1 false)))
  · intro g H
    exact Bool.false_ne_true ((closed (H 0 le_rfl (constHom 0 false))).2.trans
      (closed (H 0 le_rfl (constHom 0 true))).2.symm)
