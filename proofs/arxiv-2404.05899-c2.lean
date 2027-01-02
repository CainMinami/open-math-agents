import OMAStatements.S_arxiv_2404_05899_c2
import Mathlib

/-!
Proof of arxiv-2404.05899-c2. Source of the argument: D. Hayashi, Theories of Frege structure equivalent to
Feferman's system T_0, https://arxiv.org/abs/2404.05899, Section 7.2 (after Cantini's lower bound for VF).
The argument is carried out inside an arbitrary model of VFU, which is turned into a model of T_0.
-/

open OMA.S_arxiv_2404_05899_c2

namespace VFULower

variable {M : Type}

/-! ## Syntax and assignments -/

section basics
variable {K P Q : Type} {S : Str K P Q M}

theorem eval_lam (h : IsTON S) (e : ℕ → M) (x : ℕ) (a : M) (t : Tm K) :
    S.app ((t.lam x).eval S e) a = t.eval S (Function.update e x a) := by
  induction t with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [Tm.lam, Tm.eval, h.s_ax, h.k_ax]
    · simp [Tm.lam, Tm.eval, hy, h.k_ax]
  | base c => simp [Tm.lam, Tm.eval, h.k_ax]
  | const c => simp [Tm.lam, Tm.eval, h.k_ax]
  | app s t ihs iht => simp [Tm.lam, Tm.eval, h.s_ax, ihs, iht]

theorem eval_lam_upd (e : ℕ → M) (x : ℕ) (a : M) (t : Tm K) :
    (t.lam x).eval S (Function.update e x a) = (t.lam x).eval S e := by
  induction t with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [Tm.lam, Tm.eval]
    · simp [Tm.lam, Tm.eval, hy]
  | base c => simp [Tm.lam, Tm.eval]
  | const c => simp [Tm.lam, Tm.eval]
  | app s t ihs iht => simp [Tm.lam, Tm.eval, ihs, iht]

theorem eval_congr (t : Tm K) (e e' : ℕ → M) (h : ∀ i < t.bound, e i = e' i) :
    t.eval S e = t.eval S e' := by
  induction t with
  | var y => exact h y (by simp [Tm.bound])
  | base c => rfl
  | const c => rfl
  | app s t ihs iht =>
    simp only [Tm.eval]
    rw [ihs (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      iht (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]

theorem bound_lam (x : ℕ) (t : Tm K) : (t.lam x).bound ≤ t.bound := by
  induction t with
  | var y => by_cases hy : y = x <;> simp [Tm.lam, Tm.bound, hy]
  | base c => simp [Tm.lam, Tm.bound]
  | const c => simp [Tm.lam, Tm.bound]
  | app s t ihs iht =>
    simp only [Tm.lam, Tm.bound]
    omega

/-- A bound for all variables (free or bound) of a formula. -/
def bd : Fm K P Q → ℕ
  | .eq s t => max s.bound t.bound
  | .nat t => t.bound
  | .rel₁ _ t => t.bound
  | .rel₂ _ s t => max s.bound t.bound
  | .neg A => bd A
  | .and A B => max (bd A) (bd B)
  | .imp A B => max (bd A) (bd B)
  | .all x A => max (x + 1) (bd A)

theorem sat_congr (A : Fm K P Q) : ∀ (e e' : ℕ → M), (∀ i < bd A, e i = e' i) →
    (A.Sat S e ↔ A.Sat S e') := by
  induction A with
  | eq s t =>
    intro e e' h
    simp only [Fm.Sat]
    rw [eval_congr s e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      eval_congr t e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | nat t => intro e e' h; simp only [Fm.Sat]; rw [eval_congr t e e' h]
  | rel₁ r t => intro e e' h; simp only [Fm.Sat]; rw [eval_congr t e e' h]
  | rel₂ r s t =>
    intro e e' h
    simp only [Fm.Sat]
    rw [eval_congr s e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      eval_congr t e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | neg A ih => intro e e' h; simp only [Fm.Sat]; rw [ih e e' h]
  | and A B ihA ihB =>
    intro e e' h
    simp only [Fm.Sat]
    rw [ihA e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      ihB e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | imp A B ihA ihB =>
    intro e e' h
    simp only [Fm.Sat]
    rw [ihA e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      ihB e e' (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | all x A ih =>
    intro e e' h
    simp only [Fm.Sat]
    refine forall_congr' (fun a => ih _ _ (fun i hi => ?_))
    by_cases hx : i = x
    · subst hx; simp
    · simp [hx, h i (lt_of_lt_of_le hi (le_max_right _ _))]

theorem bound_dot (A : FmT) : A.dot.bound ≤ bd A := by
  induction A with
  | eq s t => simp [Fm.dot, Tm.pair, Tm.bound, bd]
  | nat t => simp [Fm.dot, Tm.bound, bd]
  | rel₁ r t => cases r; simp [Fm.dot, Tm.bound, bd]
  | rel₂ r s t => exact r.elim
  | neg A ih => simpa [Fm.dot, Tm.bound, bd] using ih
  | and A B ihA ihB => simp only [Fm.dot, Tm.pair, Tm.bound, bd]; omega
  | imp A B ihA ihB => simp only [Fm.dot, Tm.pair, Tm.bound, bd]; omega
  | all x A ih =>
    have := bound_lam x A.dot
    simp only [Fm.dot, Tm.bound, bd]; omega

end basics

theorem eval_dropU (S : Str FSConst FSPred Empty M) (e : ℕ → M) (t : Tm FSConst) :
    t.eval S.dropU e = t.eval S e := by
  induction t with
  | var y => rfl
  | base c => rfl
  | const c => rfl
  | app s t ihs iht => simp only [Tm.eval, ihs, iht]; rfl

@[simp] theorem dropU_app (S : Str FSConst FSPred Empty M) : S.dropU.app = S.app := rfl
@[simp] theorem dropU_base (S : Str FSConst FSPred Empty M) : S.dropU.base = S.base := rfl
@[simp] theorem dropU_con (S : Str FSConst FSPred Empty M) : S.dropU.con = S.con := rfl

/-! ## Working inside a model of VFU -/

/-- `T t` as a formula. -/
abbrev tr (t : Tm FSConst) : FmT := .rel₁ .T t

/-- Existential quantification. -/
abbrev ex (x : ℕ) (A : FmT) : FmT := .neg (.all x (.neg A))

variable {S : Str FSConst FSPred Empty M}

theorem code_congr (A : FmT) (e e' : ℕ → M) (h : ∀ i < bd A, e i = e' i) :
    S.code e A = S.code e' A :=
  eval_congr _ _ _ (fun i hi => h i (lt_of_lt_of_le hi (bound_dot A)))

theorem code_all_upd (e : ℕ → M) (x : ℕ) (a : M) (A : FmT) :
    S.code (Function.update e x a) (.all x A) = S.code e (.all x A) := by
  simp only [Str.code, Fm.dot, Tm.eval, eval_lam_upd]

theorem sat_tr (e : ℕ → M) (t : Tm FSConst) : (tr t).Sat S.dropU e ↔ S.T (t.eval S e) := by
  simp only [Fm.Sat, eval_dropU]; rfl

theorem sat_ex {K : Type} (e : ℕ → M) (x : ℕ) (A : FmT) (S' : Str FSConst TPred Empty M) :
    (ex x A).Sat S' e ↔ ∃ a, A.Sat S' (Function.update e x a) := by
  simp [Fm.Sat]

section universe_
variable (hV : IsVFU S) {u : M} (hu : S.U u)
include hV hu

theorem f_v1 {A B : FmT} (e : ℕ → M) (hv : (Fm.imp A B).Valid) (h : S.T (S.app u (S.code e A))) :
    S.T (S.app u (S.code e B)) :=
  hV.U_imp u hu A B e (hV.U_log u hu _ hv e) h

theorem f_v2 {A B C : FmT} (e : ℕ → M) (hv : (Fm.imp A (.imp B C)).Valid)
    (h : S.T (S.app u (S.code e A))) (h' : S.T (S.app u (S.code e B))) :
    S.T (S.app u (S.code e C)) :=
  hV.U_imp u hu B C e (f_v1 hV hu e hv h) h'

theorem f_inst {A : FmT} {x : ℕ} (e : ℕ → M) (h : S.T (S.app u (S.code e (.all x A)))) (a : M) :
    S.T (S.app u (S.code (Function.update e x a) A)) := by
  rw [← code_all_upd e x a] at h
  refine f_v1 hV hu _ ?_ h
  intro M' S' e' h1
  have := h1 (e' x)
  rwa [Function.update_eq_self] at this

theorem f_nat (e : ℕ → M) (s : Tm FSConst) (h : S.N (s.eval S e)) :
    S.T (S.app u (S.code e (.nat s))) :=
  hV.U_elem u hu (.nat (.var 0)) trivial (fun _ => s.eval S e) h

theorem f_nnat (e : ℕ → M) (s : Tm FSConst) (h : ¬ S.N (s.eval S e)) :
    S.T (S.app u (S.code e (.neg (.nat s)))) :=
  hV.U_elem u hu (.neg (.nat (.var 0))) trivial (fun _ => s.eval S e) h

theorem f_eq (e : ℕ → M) (s t : Tm FSConst) (h : s.eval S e = t.eval S e) :
    S.T (S.app u (S.code e (.eq s t))) :=
  hV.U_elem u hu (.eq (.var 0) (.var 1)) trivial
    (fun n => match n with | 0 => s.eval S e | _ => t.eval S e) h

theorem f_neq (e : ℕ → M) (s t : Tm FSConst) (h : ¬ s.eval S e = t.eval S e) :
    S.T (S.app u (S.code e (.neg (.eq s t)))) :=
  hV.U_elem u hu (.neg (.eq (.var 0) (.var 1))) trivial
    (fun n => match n with | 0 => s.eval S e | _ => t.eval S e) h

theorem f_T (e : ℕ → M) (t : Tm FSConst) :
    S.T (S.app u (t.eval S e)) ↔ S.T (S.app u (S.code e (tr t))) :=
  (hV.U_self u hu _).1

theorem f_nT (e : ℕ → M) (t : Tm FSConst) :
    S.T (S.app u (S.ng (t.eval S e))) ↔ S.T (S.app u (S.code e (.neg (tr t)))) :=
  (hV.U_self u hu _).2

end universe_

section global
variable (hV : IsVFU S)
include hV

theorem exU1 {a : M} (ha : S.T a) : ∃ u, S.U u ∧ S.T (S.app u a) := by
  have hk : ∀ z, S.app (S.app (S.base .k) a) z = a := fun z => hV.k_ax a z
  obtain ⟨h1, h2, -⟩ := hV.lim (S.app (S.base .k) a) (fun z => Or.inl (by rw [hk]; exact ha))
  refine ⟨_, h1, ?_⟩
  have := h2 (S.base .k) (by rw [hk]; exact ha)
  rwa [hk] at this

theorem g_out {A : FmT} {e : ℕ → M} (h : S.T (S.code e A)) : A.Sat S.dropU e := by
  obtain ⟨u, hu, h1⟩ := exU1 hV h
  exact hV.U_out u hu A e h1

theorem g_v1 {A B : FmT} (e : ℕ → M) (hv : (Fm.imp A B).Valid) (h : S.T (S.code e A)) :
    S.T (S.code e B) := by
  obtain ⟨u, hu, h1⟩ := exU1 hV h
  exact hV.U_true u hu _ (f_v1 hV hu e hv h1)

theorem g_T (e : ℕ → M) (t : Tm FSConst) (h : S.T (t.eval S e)) : S.T (S.code e (tr t)) := by
  obtain ⟨u, hu, h1⟩ := exU1 hV h
  exact hV.U_true u hu _ ((f_T hV hu e t).1 h1)

theorem g_nT (e : ℕ → M) (t : Tm FSConst) (h : S.T (S.ng (t.eval S e))) :
    S.T (S.code e (.neg (tr t))) := by
  obtain ⟨u, hu, h1⟩ := exU1 hV h
  exact hV.U_true u hu _ ((f_nT hV hu e t).1 h1)

theorem gneg (e : ℕ → M) (s t : Tm FSConst) (hs : S.N (s.eval S e)) (h : S.T (S.ng (t.eval S e))) :
    S.T (S.code e (.neg (.imp (.nat s) (tr t)))) := by
  obtain ⟨u, hu, h1⟩ := exU1 hV h
  refine hV.U_true u hu _ (f_v2 hV hu e ?_ (f_nat hV hu e s hs) ((f_nT hV hu e t).1 h1))
  intro M' S' e' h1 h2 h3
  exact h2 (h3 h1)

/-- The disjoint sum of two classes, as a formula in the variable 2. -/
def sumF (a b : Tm FSConst) : FmT :=
  .imp (.nat (.app (.base .p0) (.var 2)))
    (tr (.app (.app (.app (.app (.base .dN) (.app a (.app (.base .p1) (.var 2))))
      (.app b (.app (.base .p1) (.var 2)))) (.app (.base .p0) (.var 2))) (.base .zero)))

/-- The universe generated by the disjoint sum. -/
def lT (a b : Tm FSConst) : Tm FSConst := .app (.const .l) ((sumF a b).dot.lam 2)

theorem lT_spec (a b : Tm FSConst) (e : ℕ → M)
    (ha : ∀ z, a.eval S (Function.update e 2 z) = a.eval S e)
    (hb : ∀ z, b.eval S (Function.update e 2 z) = b.eval S e)
    (Ca : S.C (a.eval S e)) (Cb : S.C (b.eval S e)) :
    S.U ((lT a b).eval S e) ∧
    (∀ z, S.T (S.app (a.eval S e) z) → S.T (S.app ((lT a b).eval S e) (S.app (a.eval S e) z))) ∧
    (∀ z, S.T (S.ng (S.app (a.eval S e) z)) →
      S.T (S.app ((lT a b).eval S e) (S.ng (S.app (a.eval S e) z)))) ∧
    (∀ z, S.T (S.app (b.eval S e) z) → S.T (S.app ((lT a b).eval S e) (S.app (b.eval S e) z))) ∧
    (∀ z, S.T (S.ng (S.app (b.eval S e) z)) →
      S.T (S.app ((lT a b).eval S e) (S.ng (S.app (b.eval S e) z)))) := by
  set A := a.eval S e with hA
  set B := b.eval S e with hB
  set f := ((sumF a b).dot.lam 2).eval S e with hf
  have hfz : ∀ z, S.app f z = S.code (Function.update e 2 z) (sumF a b) := fun z =>
    eval_lam hV.toIsTON e 2 z _
  let q : Tm FSConst := (.app (.app (.app (.app (.base .dN) (.app a (.app (.base .p1) (.var 2))))
      (.app b (.app (.base .p1) (.var 2)))) (.app (.base .p0) (.var 2))) (.base .zero))
  have hq : ∀ z, q.eval S (Function.update e 2 z) =
      S.app (S.app (S.app (S.app (S.base .dN) (S.app A (S.app (S.base .p1) z)))
        (S.app B (S.app (S.base .p1) z))) (S.app (S.base .p0) z)) (S.base .zero) := by
    intro z
    simp only [q, Tm.eval, ha, hb, Function.update_self]
  have hpos : ∀ z, S.T (q.eval S (Function.update e 2 z)) → S.T (S.app f z) := by
    intro z h
    rw [hfz]
    refine g_v1 hV _ ?_ (g_T hV _ q h)
    intro M' S' e' h1 _
    exact h1
  have hneg : ∀ z, S.N (S.app (S.base .p0) z) → S.T (S.ng (q.eval S (Function.update e 2 z))) →
      S.T (S.ng (S.app f z)) := by
    intro z hz h
    rw [hfz]
    exact gneg hV _ (.app (.base .p0) (.var 2)) q (by simpa [Tm.eval] using hz) h
  have hcl : S.C f := by
    intro z
    by_cases hz : S.N (S.app (S.base .p0) z)
    · have : S.T (q.eval S (Function.update e 2 z)) ∨ S.T (S.ng (q.eval S (Function.update e 2 z))) := by
        rw [hq]
        by_cases h0 : S.app (S.base .p0) z = S.base .zero
        · rw [hV.dN_eq _ _ _ _ hz hV.zero_N h0]; exact Ca _
        · rw [hV.dN_ne _ _ _ _ hz hV.zero_N h0]; exact Cb _
      exact this.imp (hpos z) (hneg z hz)
    · left
      obtain ⟨u, hu⟩ := hV.U_ex
      rw [hfz]
      refine hV.U_true u hu _ (f_v1 hV hu _ ?_
        (f_nnat hV hu (Function.update e 2 z) (.app (.base .p0) (.var 2)) (by simpa [Tm.eval] using hz)))
      intro M' S' e' h1 h2
      exact absurd h2 h1
  obtain ⟨hU, hr1, hr2⟩ := hV.lim f hcl
  have hl : (lT a b).eval S e = S.app (S.con .l) f := rfl
  rw [hl]
  have key1 : ∀ z, S.N (S.app (S.base .p0) z) → S.T (q.eval S (Function.update e 2 z)) →
      S.T (S.app (S.app (S.con .l) f) (q.eval S (Function.update e 2 z))) := by
    intro z hz h
    have h1 := hr1 z (hpos z h)
    rw [hfz] at h1
    exact (f_T hV hU _ q).2 (hV.U_imp _ hU _ _ _ h1
      (f_nat hV hU _ (.app (.base .p0) (.var 2)) (by simpa [Tm.eval] using hz)))
  have key2 : ∀ z, S.N (S.app (S.base .p0) z) → S.T (S.ng (q.eval S (Function.update e 2 z))) →
      S.T (S.app (S.app (S.con .l) f) (S.ng (q.eval S (Function.update e 2 z)))) := by
    intro z hz h
    have h1 := hr2 z (hneg z hz h)
    rw [hfz] at h1
    refine (f_nT hV hU _ q).2 (f_v1 hV hU (A := .neg (sumF a b)) _ ?_ h1)
    intro M' S' e' h1 h2
    exact h1 (fun _ => h2)
  have q0 : ∀ x, q.eval S (Function.update e 2 (S.pair (S.base .zero) x)) = S.app A x := by
    intro x
    rw [hq, hV.p0_ax, hV.p1_ax, hV.dN_eq _ _ _ _ hV.zero_N hV.zero_N rfl]
  have q1 : ∀ x, q.eval S (Function.update e 2 (S.pair (S.app (S.base .sN) (S.base .zero)) x)) =
      S.app B x := by
    intro x
    rw [hq, hV.p0_ax, hV.p1_ax, hV.dN_ne _ _ _ _ (hV.succ_N _ hV.zero_N) hV.zero_N
      (hV.succ_ne _ hV.zero_N)]
  refine ⟨hU, fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_⟩
  · have := key1 (S.pair (S.base .zero) z) (by rw [hV.p0_ax]; exact hV.zero_N) (by rw [q0]; exact h)
    rwa [q0] at this
  · have := key2 (S.pair (S.base .zero) z) (by rw [hV.p0_ax]; exact hV.zero_N) (by rw [q0]; exact h)
    rwa [q0] at this
  · have := key1 (S.pair (S.app (S.base .sN) (S.base .zero)) z)
      (by rw [hV.p0_ax]; exact hV.succ_N _ hV.zero_N) (by rw [q1]; exact h)
    rwa [q1] at this
  · have := key2 (S.pair (S.app (S.base .sN) (S.base .zero)) z)
      (by rw [hV.p0_ax]; exact hV.succ_N _ hV.zero_N) (by rw [q1]; exact h)
    rwa [q1] at this

theorem exU2 {a b : M} (ha : S.T a) (hb : S.T b) :
    ∃ u, S.U u ∧ S.T (S.app u a) ∧ S.T (S.app u b) := by
  let e : ℕ → M := fun n => match n with | 0 => a | _ => b
  have hk : ∀ c z, S.app (S.app (S.base .k) c) z = c := fun c z => hV.k_ax c z
  obtain ⟨h1, h2, -, h3, -⟩ := lT_spec hV (.app (.base .k) (.var 0)) (.app (.base .k) (.var 1)) e
    (fun z => by simp [Tm.eval]) (fun z => by simp [Tm.eval])
    (fun z => Or.inl (by simpa [Tm.eval, hk, e] using ha))
    (fun z => Or.inl (by simpa [Tm.eval, hk, e] using hb))
  refine ⟨_, h1, ?_, ?_⟩
  · have := h2 a (by simpa [Tm.eval, hk, e] using ha)
    have h4 : S.app ((Tm.app (.base .k) (.var 0) : Tm FSConst).eval S e) a = a := hk a a
    rwa [h4] at this
  · have := h3 a (by simpa [Tm.eval, hk, e] using hb)
    have h4 : S.app ((Tm.app (.base .k) (.var 1) : Tm FSConst).eval S e) a = b := hk b a
    rwa [h4] at this

theorem g_v2 {A B C : FmT} (e : ℕ → M) (hv : (Fm.imp A (.imp B C)).Valid)
    (h : S.T (S.code e A)) (h' : S.T (S.code e B)) : S.T (S.code e C) := by
  obtain ⟨u, hu, h1, h2⟩ := exU2 hV h h'
  exact hV.U_true u hu _ (f_v2 hV hu e hv h1 h2)

theorem g_univ {A : FmT} {x : ℕ} {e : ℕ → M}
    (h : ∀ a, S.T (S.code (Function.update e x a) A)) : S.T (S.code e (.all x A)) := by
  have hfz : ∀ z, S.app ((A.dot.lam x).eval S e) z = S.code (Function.update e x z) A := fun z =>
    eval_lam hV.toIsTON e x z _
  obtain ⟨h1, h2, -⟩ := hV.lim ((A.dot.lam x).eval S e) (fun z => Or.inl (by rw [hfz]; exact h z))
  refine hV.U_true _ h1 _ (hV.U_univ _ h1 A x e (fun a => ?_))
  have := h2 a (by rw [hfz]; exact h a)
  rwa [hfz] at this

/-- The formula is decided by the truth predicate. -/
def Dec (S : Str FSConst FSPred Empty M) (A : FmT) (e : ℕ → M) : Prop :=
  S.T (S.code e A) ∨ S.T (S.code e (.neg A))


theorem dec_iff {A : FmT} {e : ℕ → M} (h : Dec S A e) : S.T (S.code e A) ↔ A.Sat S.dropU e := by
  refine ⟨g_out hV, fun hs => h.resolve_right (fun hn => ?_)⟩
  exact g_out hV hn hs

theorem dec_T {t : Tm FSConst} {e : ℕ → M} (h : S.T (t.eval S e) ∨ S.T (S.ng (t.eval S e))) :
    Dec S (tr t) e := h.imp (g_T hV e t) (g_nT hV e t)

theorem dec_nat (t : Tm FSConst) (e : ℕ → M) : Dec S (.nat t) e := by
  obtain ⟨u, hu⟩ := hV.U_ex
  by_cases h : S.N (t.eval S e)
  · exact Or.inl (hV.U_true u hu _ (f_nat hV hu e t h))
  · exact Or.inr (hV.U_true u hu _ (f_nnat hV hu e t h))

theorem dec_eq (s t : Tm FSConst) (e : ℕ → M) : Dec S (.eq s t) e := by
  obtain ⟨u, hu⟩ := hV.U_ex
  by_cases h : s.eval S e = t.eval S e
  · exact Or.inl (hV.U_true u hu _ (f_eq hV hu e s t h))
  · exact Or.inr (hV.U_true u hu _ (f_neq hV hu e s t h))

theorem dec_neg {A : FmT} {e : ℕ → M} (h : Dec S A e) : Dec S (.neg A) e := by
  rcases h with h | h
  · exact Or.inr (g_v1 hV e (by intro _ _ _ h1 h2; exact h2 h1) h)
  · exact Or.inl h

theorem dec_imp {A B : FmT} {e : ℕ → M} (hA : Dec S A e) (hB : A.Sat S.dropU e → Dec S B e) :
    Dec S (.imp A B) e := by
  rcases hA with h | h
  · rcases hB (g_out hV h) with h' | h'
    · exact Or.inl (g_v1 hV e (fun _ _ _ h1 _ => h1) h')
    · exact Or.inr (g_v2 hV e (by intro _ _ _ h1 h2 h3; exact h2 (h3 h1)) h h')
  · exact Or.inl (g_v1 hV e (by intro _ _ _ h1 h2; exact absurd h2 h1) h)

theorem dec_and {A B : FmT} {e : ℕ → M} (hA : Dec S A e) (hB : A.Sat S.dropU e → Dec S B e) :
    Dec S (.and A B) e := by
  rcases hA with h | h
  · rcases hB (g_out hV h) with h' | h'
    · exact Or.inl (g_v2 hV e (fun _ _ _ h1 h2 => ⟨h1, h2⟩) h h')
    · exact Or.inr (g_v1 hV e (by intro _ _ _ h1 h2; exact h1 h2.2) h')
  · exact Or.inr (g_v1 hV e (by intro _ _ _ h1 h2; exact h1 h2.1) h)

theorem dec_all {A : FmT} {x : ℕ} {e : ℕ → M} (h : ∀ a, Dec S A (Function.update e x a)) :
    Dec S (.all x A) e := by
  by_cases h1 : ∀ a, S.T (S.code (Function.update e x a) A)
  · exact Or.inl (g_univ hV h1)
  · push Not at h1
    obtain ⟨a, ha⟩ := h1
    right
    have h2 := (h a).resolve_left ha
    have h3 : S.T (S.code (Function.update e x a) (.neg (.all x A))) := by
      refine g_v1 hV _ ?_ h2
      intro M' S' e' h1 h2
      have := h2 (e' x)
      rw [Function.update_eq_self] at this
      exact h1 this
    have h4 : S.code (Function.update e x a) (.neg (.all x A)) = S.code e (.neg (.all x A)) := by
      change S.app (S.con .neg) (S.code (Function.update e x a) (.all x A)) = _
      rw [code_all_upd]; rfl
    rwa [h4] at h3

theorem dec_ex {A : FmT} {x : ℕ} {e : ℕ → M} (h : ∀ a, Dec S A (Function.update e x a)) :
    Dec S (ex x A) e := dec_neg hV (dec_all hV (fun a => dec_neg hV (h a)))

theorem compr {A : FmT} {x : ℕ} {e : ℕ → M} (h : ∀ z, Dec S A (Function.update e x z)) :
    S.C ((A.dot.lam x).eval S e) ∧
    ∀ z, S.T (S.app ((A.dot.lam x).eval S e) z) ↔ A.Sat S.dropU (Function.update e x z) := by
  have hfz : ∀ z, S.app ((A.dot.lam x).eval S e) z = S.code (Function.update e x z) A := fun z =>
    eval_lam hV.toIsTON e x z _
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [hfz]; exact h z
  · rw [hfz]; exact dec_iff hV (h z)

end global

/-! ## The interpretation of the generators -/

/-- First component of the argument (variable 7). -/
abbrev a7 : Tm FSConst := .app (.base .p0) (.var 7)
/-- Second component of the argument (variable 7). -/
abbrev b7 : Tm FSConst := .app (.base .p1) (.var 7)

/-- `f` is progressive along the relation, inside the universe. -/
def wfF : FmT := .all 5 (.imp (tr (.app a7 (.var 5))) (.imp
  (.all 6 (.imp (tr (.app a7 (.var 6))) (.imp (tr (.app b7 (.pair (.var 6) (.var 5))))
    (tr (.app (lT a7 b7) (.app (.var 4) (.var 6)))))))
  (tr (.app (lT a7 b7) (.app (.var 4) (.var 5))))))

/-- Accessibility. -/
def accF : FmT := .and (tr (.app a7 (.var 3)))
  (.all 4 (.imp wfF (tr (.app (lT a7 b7) (.app (.var 4) (.var 3))))))

/-- Comprehension term with one argument (variable 7) for a formula in the variable 3. -/
abbrev mk (A : FmT) : Tm FSConst := (A.dot.lam 3).lam 7

/-- The terms that interpret the generators. -/
def tau : EMConst → Tm FSConst
  | .int => mk (.and (tr (.app a7 (.var 3))) (tr (.app b7 (.var 3))))
  | .j => mk (ex 8 (ex 9 (.and (.eq (.var 3) (.pair (.var 8) (.var 9)))
      (.and (tr (.app a7 (.var 8))) (tr (.app (.app b7 (.var 8)) (.var 9)))))))
  | .nat => (Fm.dot (.nat (.var 3))).lam 3
  | .id => (Fm.dot (ex 8 (.eq (.var 3) (.pair (.var 8) (.var 8))))).lam 3
  | .co => mk (.neg (tr (.app (.var 7) (.var 3))))
  | .dom => mk (ex 8 (tr (.app (.var 7) (.pair (.var 3) (.var 8)))))
  | .inv => mk (tr (.app a7 (.app b7 (.var 3))))
  | .i => mk accF

set_option maxRecDepth 20000 in
theorem tau_closed (g : EMConst) : (tau g).bound = 0 := by
  cases g <;> rfl

/-- The structure for explicit mathematics inside a model of VFU. -/
def Int (S : Str FSConst FSPred Empty M) (τ : EMConst → Tm FSConst) :
    Str EMConst EMPred1 EMPred2 M where
  app := S.app
  base := S.base
  con := fun g => (τ g).eval S (fun _ => S.base .zero)
  N := S.N
  rel₁ := fun _ a => S.C a
  rel₂ := fun _ a b => S.T (S.app b a)

theorem eval_trans (τ : EMConst → Tm FSConst) (hτ : ∀ g, (τ g).bound = 0) (e : ℕ → M)
    (t : Tm EMConst) : (t.trans τ).eval S e = t.eval (Int S τ) e := by
  induction t with
  | var x => rfl
  | base c => rfl
  | const g =>
    exact eval_congr (τ g) _ _ (fun i hi => by rw [hτ g] at hi; exact absurd hi (Nat.not_lt_zero i))
  | app s t ihs iht => simp only [Tm.trans, Tm.eval, ihs, iht]; rfl

theorem sat_class (e : ℕ → M) (t : Tm FSConst) :
    (classFm t).Sat S.dropU e ↔ S.C (t.eval S e) := by
  simp only [classFm, Fm.or, Fm.Sat, eval_dropU, Tm.eval, Function.update_self]
  refine forall_congr' (fun a => ?_)
  rw [eval_congr t (Function.update e t.bound a) e
    (fun i hi => Function.update_of_ne (by omega) _ _)]
  change ¬ (¬ S.T _ ∧ ¬ S.T _) ↔ S.T _ ∨ S.T _
  rw [← not_or, not_not]
  rfl

theorem sat_trans (τ : EMConst → Tm FSConst) (hτ : ∀ g, (τ g).bound = 0) (A : FmEM) :
    ∀ e : ℕ → M, (A.trans τ).Sat S.dropU e ↔ A.Sat (Int S τ) e := by
  induction A with
  | eq s t => intro e; simp only [Fm.trans, Fm.Sat, eval_dropU, eval_trans τ hτ]
  | nat t => intro e; simp only [Fm.trans, Fm.Sat, eval_dropU, eval_trans τ hτ]; rfl
  | rel₁ r t =>
    intro e; cases r
    simp only [Fm.trans, sat_class, Fm.Sat, eval_trans τ hτ]; rfl
  | rel₂ r s t =>
    intro e; cases r
    simp only [Fm.trans, Fm.Sat, eval_dropU, Tm.eval, eval_trans τ hτ]; rfl
  | neg A ih => intro e; simp only [Fm.trans, Fm.Sat, ih]
  | and A B ihA ihB => intro e; simp only [Fm.trans, Fm.Sat, ihA, ihB]
  | imp A B ihA ihB => intro e; simp only [Fm.trans, Fm.Sat, ihA, ihB]
  | all x A ih => intro e; simp only [Fm.trans, Fm.Sat, ih]

/-- U-free formulas as formulas of the full language. -/
def emb : FmT → FmFS
  | .eq s t => .eq s t
  | .nat t => .nat t
  | .rel₁ _ t => .rel₁ .T t
  | .rel₂ r s t => .rel₂ r s t
  | .neg A => .neg (emb A)
  | .and A B => .and (emb A) (emb B)
  | .imp A B => .imp (emb A) (emb B)
  | .all x A => .all x (emb A)

theorem sat_emb (A : FmT) : ∀ e : ℕ → M, (emb A).Sat S e ↔ A.Sat S.dropU e := by
  induction A with
  | eq s t => intro e; simp only [emb, Fm.Sat, eval_dropU]
  | nat t => intro e; simp only [emb, Fm.Sat, eval_dropU]; rfl
  | rel₁ r t => intro e; cases r; simp only [emb, Fm.Sat, eval_dropU]; rfl
  | rel₂ r s t => exact r.elim
  | neg A ih => intro e; simp only [emb, Fm.Sat, ih]
  | and A B ihA ihB => intro e; simp only [emb, Fm.Sat, ihA, ihB]
  | imp A B ihA ihB => intro e; simp only [emb, Fm.Sat, ihA, ihB]
  | all x A ih => intro e; simp only [emb, Fm.Sat, ih]

/-! ## Inductive generation -/

section ig
variable (hV : IsVFU S)
include hV

theorem mk_app (A : FmT) (e : ℕ → M) (c : M) :
    S.app ((mk A).eval S e) c = (A.dot.lam 3).eval S (Function.update e 7 c) :=
  eval_lam hV.toIsTON e 7 c _

omit hV in
theorem lT_upd (e : ℕ → M) (x : ℕ) (hx : x ≠ 7) (z : M) :
    (lT a7 b7).eval S (Function.update e x z) = (lT a7 b7).eval S e := by
  simp [lT, sumF, Fm.dot, Tm.lam, Tm.pair, Tm.eval, Function.update_of_ne hx.symm]

theorem acc_spec (e : ℕ → M)
    (Ca : S.C (S.app (S.base .p0) (e 7))) (Cb : S.C (S.app (S.base .p1) (e 7))) :
    ∃ l, S.U l ∧
    (∀ z, S.T (S.app (S.app (S.base .p0) (e 7)) z) → S.T (S.app l (S.app (S.app (S.base .p0) (e 7)) z))) ∧
    (∀ z, S.T (S.ng (S.app (S.app (S.base .p0) (e 7)) z)) →
      S.T (S.app l (S.ng (S.app (S.app (S.base .p0) (e 7)) z)))) ∧
    (∀ z, S.T (S.app (S.app (S.base .p1) (e 7)) z) → S.T (S.app l (S.app (S.app (S.base .p1) (e 7)) z))) ∧
    (∀ z, S.T (S.ng (S.app (S.app (S.base .p1) (e 7)) z)) →
      S.T (S.app l (S.ng (S.app (S.app (S.base .p1) (e 7)) z)))) ∧
    S.C ((accF.dot.lam 3).eval S e) ∧
    ∀ z, S.T (S.app ((accF.dot.lam 3).eval S e) z) ↔
      S.T (S.app (S.app (S.base .p0) (e 7)) z) ∧
      ∀ f, (∀ x, S.T (S.app (S.app (S.base .p0) (e 7)) x) →
        (∀ y, S.T (S.app (S.app (S.base .p0) (e 7)) y) →
          S.T (S.app (S.app (S.base .p1) (e 7)) (S.pair y x)) → S.T (S.app l (S.app f y))) →
        S.T (S.app l (S.app f x))) → S.T (S.app l (S.app f z)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lT_spec hV a7 b7 e (fun z => by simp [Tm.eval])
    (fun z => by simp [Tm.eval]) Ca Cb
  have hc := hV.U_class _ h1
  refine ⟨(lT a7 b7).eval S e, h1, h2, h3, h4, h5, ?_⟩
  have hwf : ∀ z f, Dec S wfF (Function.update (Function.update e 3 z) 4 f) := by
    intro z f
    refine dec_all hV (fun x => dec_imp hV (dec_T hV ?_) (fun _ => dec_imp hV
      (dec_all hV (fun y => dec_imp hV (dec_T hV ?_) (fun _ => dec_imp hV (dec_T hV ?_)
        (fun _ => dec_T hV ?_)))) (fun _ => dec_T hV ?_)))
    · simpa [Tm.eval] using Ca x
    · simpa [Tm.eval] using Ca y
    · simpa [Tm.eval, Tm.pair, Str.pair] using Cb (S.pair y x)
    · simpa [Tm.eval, lT_upd] using hc (S.app f y)
    · simpa [Tm.eval, lT_upd] using hc (S.app f x)
  have hacc : ∀ z, Dec S accF (Function.update e 3 z) := by
    intro z
    refine dec_and hV (dec_T hV ?_) (fun _ => dec_all hV (fun f => dec_imp hV (hwf z f)
      (fun _ => dec_T hV ?_)))
    · simpa [Tm.eval] using Ca z
    · simpa [Tm.eval, lT_upd] using hc (S.app f z)
  obtain ⟨h6, h7⟩ := compr hV hacc
  refine ⟨h6, fun z => ?_⟩
  rw [h7 z]
  have hT : ∀ a, S.dropU.rel₁ .T a ↔ S.T a := fun _ => Iff.rfl
  simp [accF, wfF, Fm.Sat, eval_dropU, Tm.eval, lT_upd, hT, Tm.pair, Str.pair]

/-- The closure condition for `G` (in the variable `v`), as a formula; `α`, `β` stand for the two classes. -/
def clF (G : FmT) (v α β w : ℕ) : FmT :=
  .all w (.imp (tr (.app (.var α) (.var w))) (.imp
    (.all v (.imp (tr (.app (.var α) (.var v))) (.imp (tr (.app (.var β) (.pair (.var v) (.var w)))) G)))
    (.all v (.imp (.eq (.var v) (.var w)) G))))

omit hV in
theorem sat_cl (G : FmT) (v α β w : ℕ) (hα : v ≠ α) (hβ : v ≠ β) (hw : v ≠ w) (hαw : α ≠ w)
    (hβw : β ≠ w) (hG : bd G ≤ w) (S' : Str FSConst TPred Empty M) (e : ℕ → M) :
    (clF G v α β w).Sat S' e ↔ ∀ c, S'.rel₁ .T (S'.app (e α) c) →
      (∀ d, S'.rel₁ .T (S'.app (e α) d) → S'.rel₁ .T (S'.app (e β) (S'.pair d c)) →
        G.Sat S' (Function.update e v d)) → G.Sat S' (Function.update e v c) := by
  have hGs : ∀ c d, G.Sat S' (Function.update (Function.update e w c) v d) ↔
      G.Sat S' (Function.update e v d) := by
    intro c d
    refine sat_congr G _ _ (fun i hi => ?_)
    have : i ≠ w := by omega
    by_cases hiv : i = v
    · subst hiv; simp
    · simp [hiv, this]
  simp [clF, Fm.Sat, Tm.eval, Tm.pair, hGs, hα.symm, hβ.symm, hw.symm, hαw, hβw, Str.pair]

theorem ig2_core (A B l : M) (hl : S.U l) (Ca : S.C A) (Cb : S.C B)
    (rA : ∀ z, S.T (S.app A z) → S.T (S.app l (S.app A z)))
    (rA' : ∀ z, S.T (S.ng (S.app A z)) → S.T (S.app l (S.ng (S.app A z))))
    (rB' : ∀ z, S.T (S.ng (S.app B z)) → S.T (S.app l (S.ng (S.app B z))))
    (G : FmT) (v : ℕ) (e : ℕ → M)
    (hcl : ∀ x, S.T (S.app A x) →
      (∀ y, S.T (S.app A y) → S.T (S.app B (S.pair y x)) → G.Sat S.dropU (Function.update e v y)) →
      G.Sat S.dropU (Function.update e v x))
    (x : M)
    (hacc : ∀ f, (∀ x, S.T (S.app A x) →
        (∀ y, S.T (S.app A y) → S.T (S.app B (S.pair y x)) → S.T (S.app l (S.app f y))) →
        S.T (S.app l (S.app f x))) → S.T (S.app l (S.app f x))) :
    G.Sat S.dropU (Function.update e v x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = max (bd G) (v + 1) := ⟨_, rfl⟩
  have hG : bd G ≤ n := by omega
  have hv : v < n := by omega
  set e' : ℕ → M := Function.update (Function.update e n A) (n + 1) B with he'
  have hα : v ≠ n := by omega
  have hβ : v ≠ n + 1 := by omega
  have hw : v ≠ n + 2 := by omega
  have hCl := fun (M' : Type) (S' : Str FSConst TPred Empty M') (e : ℕ → M') =>
    sat_cl G v n (n + 1) (n + 2) hα hβ hw (by omega) (by omega) (by omega) S' e
  set Cl := clF G v n (n + 1) (n + 2) with hCldef
  let H : FmT := .imp Cl G
  have hsG : ∀ d, G.Sat S.dropU (Function.update e' v d) ↔ G.Sat S.dropU (Function.update e v d) := by
    intro d
    refine sat_congr G _ _ (fun i hi => ?_)
    have h1 : i ≠ n := by omega
    have h2 : i ≠ n + 1 := by omega
    by_cases hiv : i = v
    · subst hiv; simp
    · simp [hiv, he', h1, h2]
  have hfz : ∀ z, S.app ((H.dot.lam v).eval S e') z = S.code (Function.update e' v z) H := fun z =>
    eval_lam hV.toIsTON e' v z _
  have e'n : e' n = A := by simp [he']
  have e'n1 : e' (n + 1) = B := by simp [he']
  have main : S.T (S.app l (S.app ((H.dot.lam v).eval S e') x)) := by
    refine hacc _ (fun c hc hy => ?_)
    set E : ℕ → M := Function.update e' (n + 2) c with hE
    have En : E n = A := by simp [hE, e'n]
    have En1 : E (n + 1) = B := by simp [hE, e'n1]
    have En2 : E (n + 2) = c := by simp [hE]
    have hcode : ∀ d, S.code (Function.update e' v d) H = S.code (Function.update E v d) H := by
      intro d
      have h1 : S.code (Function.update e' v d) G = S.code (Function.update E v d) G := by
        refine code_congr G _ _ (fun i hi => ?_)
        have h1 : i ≠ n + 2 := by omega
        by_cases hiv : i = v
        · subst hiv; simp
        · simp [hiv, hE, h1]
      have h2 : S.code (Function.update e' v d) Cl = S.code (Function.update E v d) Cl := by
        rw [hE, Function.update_comm hw.symm]
        exact (code_all_upd _ _ _ _).symm
      change S.app (S.con .imp) (S.pair (S.code _ Cl) (S.code _ G)) =
        S.app (S.con .imp) (S.pair (S.code _ Cl) (S.code _ G))
      rw [h1, h2]
    rw [hfz, hcode]
    have s1 : S.T (S.app l (S.code E (.all v (.imp (tr (.app (.var n) (.var v)))
        (.imp (tr (.app (.var (n + 1)) (.pair (.var v) (.var (n + 2))))) H))))) := by
      refine hV.U_univ l hl _ v E (fun d => ?_)
      have v1 : (Tm.app (.var n) (.var v) : Tm FSConst).eval S (Function.update E v d) = S.app A d := by
        simp [Tm.eval, hα.symm, En]
      have v2 : (Tm.app (.var (n + 1)) (.pair (.var v) (.var (n + 2))) : Tm FSConst).eval S
          (Function.update E v d) = S.app B (S.pair d c) := by
        simp [Tm.eval, Tm.pair, hβ.symm, hw.symm, En1, En2, Str.pair]
      rcases Ca d with h1 | h1
      · rcases Cb (S.pair d c) with h2 | h2
        · have h3 := hy d h1 h2
          rw [hfz, hcode] at h3
          exact f_v1 hV hl _ (fun _ _ _ h1 _ _ => h1) h3
        · have h3 := rB' _ h2
          rw [← v2] at h3
          exact f_v1 hV hl _ (by intro _ _ _ h1 _ h2; exact absurd h2 h1) ((f_nT hV hl _ _).1 h3)
      · have h3 := rA' _ h1
        rw [← v1] at h3
        exact f_v1 hV hl _ (by intro _ _ _ h1 h2; exact absurd h2 h1) ((f_nT hV hl _ _).1 h3)
    have s2 : S.T (S.app l (S.code E (tr (.app (.var n) (.var (n + 2)))))) := by
      refine (f_T hV hl _ _).1 ?_
      have : (Tm.app (.var n) (.var (n + 2)) : Tm FSConst).eval S E = S.app A c := by
        simp [Tm.eval, En, En2]
      rw [this]
      exact rA c hc
    have s3 : S.T (S.app l (S.code E (.all v (.imp (.eq (.var v) (.var (n + 2))) H)))) := by
      refine f_v2 hV hl E ?_ s1 s2
      intro M' S' e0 h1 h2 d hd hC
      have hd' : d = e0 (n + 2) := by simpa [Fm.Sat, Tm.eval, hw.symm] using hd
      subst hd'
      rw [hCl] at hC
      have h2' : S'.rel₁ .T (S'.app (e0 n) (e0 (n + 2))) := h2
      have h3 := hC (e0 (n + 2)) (by simpa [hα.symm] using h2') (fun d' hd1 hd2 => by
        have h4 := h1 d' (by simpa [Fm.Sat, Tm.eval, hα.symm] using hd1)
          (by simpa [Fm.Sat, Tm.eval, Tm.pair, Str.pair, hβ.symm, hw.symm] using hd2)
        have h5 := h4 (by
          rw [hCl]
          rw [Function.update_of_ne hα.symm, Function.update_of_ne hβ.symm] at hC ⊢
          simpa only [Function.update_idem] using hC)
        simpa only [Function.update_idem] using h5)
      simpa only [Function.update_idem] using h3
    have s4 := f_inst hV hl E s3 c
    exact hV.U_imp l hl _ _ _ s4 (f_eq hV hl _ _ _ (by simp [Tm.eval, hw.symm, En2]))
  rw [hfz] at main
  have h1 : Cl.Sat S.dropU (Function.update e' v x) → G.Sat S.dropU (Function.update e' v x) :=
    hV.U_out l hl H _ main
  rw [hsG] at h1
  refine h1 ((hCl _ _ _).2 ?_)
  rw [Function.update_of_ne hα.symm, Function.update_of_ne hβ.symm, e'n, e'n1]
  simp only [Function.update_idem, hsG]
  exact hcl

end ig

/-! ## The model of T_0 -/

theorem int_T0 (hV : IsVFU S) : IsT0 (Int S tau) := by
  have hpair : ∀ a b, (Int S tau).pair a b = S.pair a b := fun _ _ => rfl
  have hT : ∀ a, S.dropU.rel₁ .T a ↔ S.T a := fun _ => Iff.rfl
  have hp0 : ∀ a b, S.app (S.base .p0) (S.app (S.app (S.base .p) a) b) = a := hV.p0_ax
  have hp1 : ∀ a b, S.app (S.base .p1) (S.app (S.app (S.base .p) a) b) = b := hV.p1_ax
  set e0 : ℕ → M := fun _ => S.base .zero with he0
  have hmk : ∀ A c, S.app ((mk A).eval S e0) c = (A.dot.lam 3).eval S (Function.update e0 7 c) :=
    fun A c => mk_app hV A e0 c
  have acc := fun a b (Ca : S.C a) (Cb : S.C b) => acc_spec hV (Function.update e0 7 (S.pair a b))
    (by simpa [Str.pair, hp0] using Ca) (by simpa [Str.pair, hp1] using Cb)
  simp only [Function.update_self, hV.p0_ax, hV.p1_ax] at acc
  refine
    { k_ax := hV.k_ax, s_ax := hV.s_ax, p0_ax := hV.p0_ax, p1_ax := hV.p1_ax, zero_N := hV.zero_N,
      succ_N := hV.succ_N, succ_ne := hV.succ_ne, pred_succ := hV.pred_succ, pred_N := hV.pred_N,
      succ_pred := hV.succ_pred, dN_eq := hV.dN_eq, dN_ne := hV.dN_ne, ind := ?_, nat_ax := ?_,
      id_ax := ?_, co_ax := ?_, int_ax := ?_, dom_ax := ?_, inv_ax := ?_, join_ax := ?_,
      ig1 := ?_, ig2 := ?_ }
  · intro A x e h0 h1
    have h := hV.ind (emb (A.trans tau)) x e
    simp only [sat_emb, sat_trans tau tau_closed] at h
    exact h h0 h1
  · obtain ⟨h1, h2⟩ := compr hV (A := .nat (.var 3)) (x := 3) (e := e0) (fun z => dec_nat hV _ _)
    refine ⟨h1, fun x => (h2 x).trans ?_⟩
    simp only [Fm.Sat, Tm.eval, Function.update_self]; rfl
  · obtain ⟨h1, h2⟩ := compr hV (A := ex 8 (.eq (.var 3) (.pair (.var 8) (.var 8)))) (x := 3) (e := e0)
      (fun z => dec_ex hV (fun a => dec_eq hV _ _ _))
    refine ⟨h1, fun x => (h2 x).trans ?_⟩
    simp [Fm.Sat, Tm.eval, eval_dropU, Tm.pair, Str.pair]; rfl
  · intro x hx
    obtain ⟨h1, h2⟩ := compr hV (A := .neg (tr (.app (.var 7) (.var 3)))) (x := 3)
      (e := Function.update e0 7 x)
      (fun z => dec_neg hV (dec_T hV (by simpa [Tm.eval] using hx z)))
    rw [← hmk] at h1
    refine ⟨h1, fun y => ?_⟩
    have := h2 y
    rw [← hmk] at this
    refine this.trans ?_
    simp [Fm.Sat, Tm.eval, eval_dropU, hT]; rfl
  · intro x y hx hy
    obtain ⟨h1, h2⟩ := compr hV (A := .and (tr (.app a7 (.var 3))) (tr (.app b7 (.var 3)))) (x := 3)
      (e := Function.update e0 7 (S.pair x y))
      (fun z => dec_and hV (dec_T hV (by simpa [Tm.eval, hp0, Str.pair] using hx z))
        (fun _ => dec_T hV (by simpa [Tm.eval, hp1, Str.pair] using hy z)))
    rw [← hmk] at h1
    refine ⟨h1, fun z => ?_⟩
    have := h2 z
    rw [← hmk] at this
    refine this.trans ?_
    simp [Fm.Sat, Tm.eval, eval_dropU, hT, Str.pair, hp0, hp1]; rfl
  · intro a ha
    obtain ⟨h1, h2⟩ := compr hV (A := ex 8 (tr (.app (.var 7) (.pair (.var 3) (.var 8))))) (x := 3)
      (e := Function.update e0 7 a)
      (fun z => dec_ex hV (fun y => dec_T hV (by
        simpa [Tm.eval, Tm.pair, Str.pair] using ha (S.pair z y))))
    rw [← hmk] at h1
    refine ⟨h1, fun z => ?_⟩
    have := h2 z
    rw [← hmk] at this
    refine this.trans ?_
    simp [Fm.Sat, Tm.eval, eval_dropU, hT, Tm.pair]; rfl
  · intro a f ha
    obtain ⟨h1, h2⟩ := compr hV (A := tr (.app a7 (.app b7 (.var 3)))) (x := 3)
      (e := Function.update e0 7 (S.pair a f))
      (fun z => dec_T hV (by
        simpa [Tm.eval, Str.pair, hp0, hp1] using ha (S.app f z)))
    rw [← hmk] at h1
    refine ⟨h1, fun z => ?_⟩
    have := h2 z
    rw [← hmk] at this
    refine this.trans ?_
    simp [Fm.Sat, Tm.eval, eval_dropU, hT, Str.pair, hp0, hp1]; rfl
  · intro x f hx hf
    obtain ⟨h1, h2⟩ := compr hV (A := ex 8 (ex 9 (.and (.eq (.var 3) (.pair (.var 8) (.var 9)))
      (.and (tr (.app a7 (.var 8))) (tr (.app (.app b7 (.var 8)) (.var 9))))))) (x := 3)
      (e := Function.update e0 7 (S.pair x f))
      (fun z => dec_ex hV (fun v => dec_ex hV (fun w => dec_and hV (dec_eq hV _ _ _)
        (fun _ => dec_and hV (dec_T hV (by simpa [Tm.eval, Str.pair, hp0] using hx v))
          (fun hs => dec_T hV (by
            have hs' : S.T (S.app x v) := by
              simpa [sat_tr, Tm.eval, Str.pair, hp0] using hs
            simpa [Tm.eval, Str.pair, hp1] using (show S.C (S.app f v) from hf v hs') w))))))
    rw [← hmk] at h1
    refine ⟨h1, fun z => ?_⟩
    have := h2 z
    rw [← hmk] at this
    refine this.trans ?_
    simp [Fm.Sat, Tm.eval, eval_dropU, hT, Tm.pair, Str.pair, hp0, hp1]; rfl
  · intro a b ha hb
    obtain ⟨l, hl, -, -, -, -, h1, h2⟩ := acc a b ha hb
    rw [← hmk] at h1
    simp only [← hmk] at h2
    refine ⟨h1, fun x hx hy => (h2 x).2 ⟨hx, fun f hf => hf x hx (fun y hya hyb => ?_)⟩⟩
    exact ((h2 y).1 (hy y hya hyb)).2 f hf
  · intro a b ha hb A v e hcl x hx
    obtain ⟨l, hl, r1, r2, r3, r4, h1, h2⟩ := acc a b ha hb
    simp only [← hmk] at h2
    have h3 := ((h2 x).1 hx).2
    have := ig2_core hV a b l hl ha hb r1 r2 r4 (A.trans tau) v e
      (by simp only [sat_trans tau tau_closed]; exact hcl) x h3
    rwa [sat_trans tau tau_closed] at this

theorem trans_lift_tm (τ : EMConst → Tm FSConst) (t : Tm Empty) : (t.lift).trans τ = t.lift := by
  induction t with
  | var x => rfl
  | base c => rfl
  | const c => exact c.elim
  | app s t ihs iht => simp only [Tm.lift, Tm.trans, ihs, iht]

theorem trans_lift (τ : EMConst → Tm FSConst) (A : FmL) : (A.lift : FmEM).trans τ = A.lift := by
  induction A with
  | eq s t => simp only [Fm.lift, Fm.trans, trans_lift_tm]
  | nat t => simp only [Fm.lift, Fm.trans, trans_lift_tm]
  | rel₁ r t => exact r.elim
  | rel₂ r s t => exact r.elim
  | neg A ih => simp only [Fm.lift, Fm.trans, ih]
  | and A B ihA ihB => simp only [Fm.lift, Fm.trans, ihA, ihB]
  | imp A B ihA ihB => simp only [Fm.lift, Fm.trans, ihA, ihB]
  | all x A ih => simp only [Fm.lift, Fm.trans, ih]

theorem lower (A : FmEM) (h : T0Proves A) : VFUProves (A.trans tau) := by
  intro M S hV e
  rw [sat_trans tau tau_closed]
  exact h M (Int S tau) (int_T0 hV) e

end VFULower

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899_c2.main := by
  refine ⟨⟨VFULower.tau, VFULower.tau_closed, VFULower.lower⟩, fun A h => ?_⟩
  have := VFULower.lower A.lift h
  rwa [VFULower.trans_lift] at this
