import OMAStatements.S_mo_486335_c2
import Mathlib

/-!
Proof of mo-486335-c2. Source of the argument: own realizability model, in the spirit of the models suggested in the
comments of https://mathoverflow.net/questions/486335 (partitioned assemblies, modest sets); the fact that choice does
not give excluded middle without propositional extensionality is due to Sewon Park, https://arxiv.org/abs/2610.37498,
with a different model.

Outline.
1. `K` is an extensional model of the untyped lambda calculus: the sets of natural numbers that are closed under a
   preorder `R`, where numbers code pairs (finite set, number). So beta and eta hold in `K`.
2. A type is a set (in `ZFSet`) of elements, and an element is a value together with one realizer in `K`. An element of
   a product is a function together with a realizer that tracks it. `Prop` is the set of all subsets of `K`, and the
   universes are given by inaccessible cardinals. Elements of a universe have the trivial realizer.
3. The truncation of `X` is the set of realizers of elements of `X`. A realizer of `∏ i, inhabited (X i)` is then at
   once a realizer of a choice function, so choice holds, with the identity as realizer.
4. A proof of excluded middle would be one realizer that decides all propositions uniformly; the empty and the full
   proposition would have to be decided by the same tag, which is impossible.
5. Soundness of the interpretation is by induction on derivations.
-/

namespace OMA.P
open OMA.S_mo_486335_c2

/-! ### An extensional lambda model on sets of natural numbers -/

theorem exists_e : Nonempty (Finset ℕ × ℕ ≃ ℕ) := ⟨Denumerable.eqv _⟩

/-- a bijective coding of finite sets with a number -/
noncomputable def e : Finset ℕ × ℕ ≃ ℕ := Classical.choice exists_e

theorem e_surj (m : ℕ) : ∃ F n, m = e (F, n) := ⟨(e.symm m).1, (e.symm m).2, by simp⟩

/-- one step of the order -/
def Stp (S : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ∃ F n F' n', x = e (F, n) ∧ y = e (F', n') ∧ (∀ f ∈ F, ∃ f' ∈ F', S f' f) ∧ S n n'

/-- greatest fixed point -/
def R (m n : ℕ) : Prop := ∃ S : ℕ → ℕ → Prop, (∀ x y, S x y → Stp S x y) ∧ S m n

theorem R_refl (m : ℕ) : R m m := by
  refine ⟨Eq, ?_, rfl⟩
  rintro x _ rfl
  obtain ⟨F, n, h⟩ := e_surj x
  exact ⟨F, n, F, n, h, h, fun f hf => ⟨f, hf, rfl⟩, rfl⟩

theorem Stp_mono {S T : ℕ → ℕ → Prop} (h : ∀ x y, S x y → T x y) {x y} (hs : Stp S x y) : Stp T x y := by
  obtain ⟨F, n, F', n', h1, h2, h3, h4⟩ := hs
  refine ⟨F, n, F', n', h1, h2, fun f hf => ?_, h _ _ h4⟩
  obtain ⟨g, hg, hh⟩ := h3 f hf
  exact ⟨g, hg, h _ _ hh⟩

theorem R_step {x y} (h : R x y) : Stp R x y := by
  obtain ⟨S, hS, hxy⟩ := h
  exact Stp_mono (fun a b hab => ⟨S, hS, hab⟩) (hS _ _ hxy)

theorem R_of_step {x y} (h : Stp R x y) : R x y :=
  ⟨Stp R, fun _ _ h => Stp_mono (fun _ _ => R_step) h, h⟩

theorem R_trans {x y z} (h : R x y) (h' : R y z) : R x z := by
  refine ⟨fun a b => ∃ c, R a c ∧ R c b, ?_, y, h, h'⟩
  rintro a b ⟨c, h1, h2⟩
  obtain ⟨F, n, F', n', rfl, rfl, h3, h4⟩ := R_step h1
  obtain ⟨G, m, G', m', h5, rfl, h6, h7⟩ := R_step h2
  have := e.injective h5
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  refine ⟨F, n, G', m', rfl, rfl, fun f hf => ?_, n', h4, h7⟩
  obtain ⟨g, hg, hh⟩ := h3 f hf
  obtain ⟨g', hg', hh'⟩ := h6 g hg
  exact ⟨g', hg', g, hh', hh⟩

theorem R_e {F n F' n'} : R (e (F, n)) (e (F', n')) ↔ (∀ f ∈ F, ∃ f' ∈ F', R f' f) ∧ R n n' := by
  constructor
  · intro h
    obtain ⟨G, m, G', m', h1, h2, h3, h4⟩ := R_step h
    have h1 := e.injective h1
    have h2 := e.injective h2
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨h3, h4⟩
  · intro h
    exact R_of_step ⟨F, n, F', n', rfl, rfl, h.1, h.2⟩

/-- realizers -/
def K : Type := {S : Set ℕ // ∀ m n, R m n → m ∈ S → n ∈ S}

theorem K.ext {a b : K} (h : ∀ n, n ∈ a.1 ↔ n ∈ b.1) : a = b := Subtype.ext (Set.ext h)

/-- closure of a finite set -/
def up (F : Finset ℕ) : K := ⟨{n | ∃ f ∈ F, R f n}, by
  rintro m n h ⟨f, hf, h'⟩
  exact ⟨f, hf, R_trans h' h⟩⟩

theorem sub_up (F : Finset ℕ) : ∀ f ∈ F, f ∈ (up F).1 := fun f hf => ⟨f, hf, R_refl f⟩

theorem up_sub {F : Finset ℕ} {S : K} (h : ∀ f ∈ F, f ∈ S.1) : ∀ n ∈ (up F).1, n ∈ S.1 := by
  rintro n ⟨f, hf, h'⟩
  exact S.2 _ _ h' (h f hf)

/-- continuity -/
def Ct (φ : K → K) : Prop :=
  ∀ (S : K) n, n ∈ (φ S).1 ↔ ∃ F : Finset ℕ, (∀ f ∈ F, f ∈ S.1) ∧ n ∈ (φ (up F)).1

theorem Ct.mono {φ} (h : Ct φ) {S T : K} (hST : ∀ n ∈ S.1, n ∈ T.1) : ∀ n ∈ (φ S).1, n ∈ (φ T).1 := by
  intro n hn
  obtain ⟨F, hF, h'⟩ := (h S n).1 hn
  exact (h T n).2 ⟨F, fun f hf => hST f (hF f hf), h'⟩

/-- the empty realizer -/
def bot : K := ⟨∅, by simp⟩

/-- application -/
def kap (k a : K) : K := ⟨{n | ∃ F : Finset ℕ, (∀ f ∈ F, f ∈ a.1) ∧ e (F, n) ∈ k.1}, by
  rintro m n h ⟨F, hF, h'⟩
  exact ⟨F, hF, k.2 _ _ (R_e.2 ⟨fun f hf => ⟨f, hf, R_refl f⟩, h⟩) h'⟩⟩

/-- abstraction -/
def lamK (φ : K → K) : K := ⟨{m | ∃ F n, R (e (F, n)) m ∧ n ∈ (φ (up F)).1}, by
  rintro m n h ⟨F, k, h', hk⟩
  exact ⟨F, k, R_trans h' h, hk⟩⟩

theorem mem_lamK {φ} (h : Ct φ) {F n} : e (F, n) ∈ (lamK φ).1 ↔ n ∈ (φ (up F)).1 := by
  constructor
  · rintro ⟨G, k, h', hk⟩
    obtain ⟨h1, h2⟩ := R_e.1 h'
    exact (φ _).2 _ _ h2 (h.mono (up_sub (S := up F) h1) _ hk)
  · intro hn
    exact ⟨F, n, R_refl _, hn⟩

theorem beta {φ} (h : Ct φ) (a : K) : kap (lamK φ) a = φ a := by
  apply K.ext
  intro n
  rw [h a n]
  constructor
  · rintro ⟨F, hF, h'⟩
    exact ⟨F, hF, (mem_lamK h).1 h'⟩
  · rintro ⟨F, hF, h'⟩
    exact ⟨F, hF, (mem_lamK h).2 h'⟩

theorem Ct_kap (k : K) : Ct (kap k) := by
  intro S n
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨F, hF, F, sub_up F, h⟩
  · rintro ⟨F, hF, G, hG, h⟩
    exact ⟨G, fun g hg => up_sub hF g (hG g hg), h⟩

theorem eta (k : K) : lamK (kap k) = k := by
  apply K.ext
  intro m
  obtain ⟨F, n, rfl⟩ := e_surj m
  rw [mem_lamK (Ct_kap k)]
  constructor
  · rintro ⟨G, hG, h⟩
    exact k.2 _ _ (R_e.2 ⟨hG, R_refl n⟩) h
  · intro h
    exact ⟨F, sub_up F, h⟩

@[simp] theorem kap_bot (a : K) : kap bot a = bot := by
  apply K.ext
  intro n
  simp [kap, bot]

/-- separate continuity in every variable -/
def Sc (g : (ℕ → K) → K) : Prop := ∀ ε i, Ct fun k => g (Function.update ε i k)

theorem Ct_const (c : K) : Ct fun _ => c := fun _ _ => ⟨fun h => ⟨∅, by simp, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem Sc_const (c : K) : Sc fun _ => c := fun _ _ => Ct_const c

theorem Sc_var (n : ℕ) : Sc fun ε => ε n := by
  intro ε i
  by_cases h : n = i
  · subst h
    simp only [Function.update_self]
    intro S m
    constructor
    · intro hm
      exact ⟨{m}, by simpa using hm, sub_up _ m (by simp)⟩
    · rintro ⟨F, hF, h⟩
      exact up_sub hF m h
  · simp only [Function.update_of_ne h]
    exact Ct_const _

theorem Ct_app {f g : K → K} (hf : Ct f) (hg : Ct g) : Ct fun k => kap (f k) (g k) := by
  intro S n
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨G, hG, hG'⟩ := (hf S _).1 h
    have : ∃ H : Finset ℕ, (∀ f ∈ H, f ∈ S.1) ∧ ∀ x ∈ F, x ∈ (g (up H)).1 := by
      clear h hG'
      induction F using Finset.induction_on with
      | empty => exact ⟨∅, by simp, by simp⟩
      | insert a F ha ih =>
        obtain ⟨H, h1, h2⟩ := ih (fun f hf => hF f (Finset.mem_insert_of_mem hf))
        obtain ⟨H', h3, h4⟩ := (hg S _).1 (hF a (Finset.mem_insert_self _ _))
        refine ⟨H ∪ H', ?_, ?_⟩
        · intro f hf
          rcases Finset.mem_union.1 hf with h | h
          · exact h1 f h
          · exact h3 f h
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hg.mono (up_sub fun f hf => sub_up _ f (Finset.mem_union_right _ hf)) _ h4
          · exact hg.mono (up_sub fun f hf => sub_up _ f (Finset.mem_union_left _ hf)) _ (h2 x hx)
    obtain ⟨H, h1, h2⟩ := this
    refine ⟨G ∪ H, ?_, F, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_union.1 hf with h | h
      · exact hG f h
      · exact h1 f h
    · intro x hx
      exact hg.mono (up_sub fun f hf => sub_up _ f (Finset.mem_union_right _ hf)) _ (h2 x hx)
    · exact hf.mono (up_sub fun f hf => sub_up _ f (Finset.mem_union_left _ hf)) _ hG'
  · rintro ⟨G, hG, F, hF, h⟩
    exact ⟨F, fun f hf => hg.mono (up_sub hG) _ (hF f hf), hf.mono (up_sub hG) _ h⟩

theorem Sc_app {f g} (hf : Sc f) (hg : Sc g) : Sc fun ε => kap (f ε) (g ε) :=
  fun ε i => Ct_app (hf ε i) (hg ε i)

theorem scons_zero' (a : K) (ε : ℕ → K) : Function.update (scons a ε) 0 = fun k => scons k ε := by
  funext k n
  cases n <;> simp [scons, Function.update]

theorem scons_upd (a : K) (ε : ℕ → K) (i k) :
    scons a (Function.update ε i k) = Function.update (scons a ε) (i + 1) k := by
  funext n
  cases n <;> simp [scons, Function.update]

theorem Sc.zero {g} (h : Sc g) (ε) : Ct fun k => g (scons k ε) := by
  have := h (scons bot ε) 0
  rwa [scons_zero'] at this

theorem Sc_lam {g} (h : Sc g) : Sc fun ε => lamK fun k => g (scons k ε) := by
  intro ε i S m
  obtain ⟨F, n, rfl⟩ := e_surj m
  have key : ∀ T, e (F, n) ∈ (lamK fun k => g (scons k (Function.update ε i T))).1 ↔
      n ∈ (g (Function.update (scons (up F) ε) (i + 1) T)).1 := fun T => by
    rw [mem_lamK (h.zero _), scons_upd]
  show e (F, n) ∈ (lamK fun k => g (scons k (Function.update ε i S))).1 ↔ ∃ G : Finset ℕ, _ ∧
    e (F, n) ∈ (lamK fun k => g (scons k (Function.update ε i (up G)))).1
  simp only [key]
  exact h (scons (up F) ε) (i + 1) S n

/-- untyped terms -/
inductive L | var (n : ℕ) | lam (t : L) | app (s t : L) | bot

/-- their interpretation -/
def ev : L → (ℕ → K) → K
  | .var n, ε => ε n
  | .lam t, ε => lamK fun k => ev t (scons k ε)
  | .app s t, ε => kap (ev s ε) (ev t ε)
  | .bot, _ => bot

theorem ev_Sc : ∀ t, Sc (ev t)
  | .var n => Sc_var n
  | .lam t => Sc_lam (ev_Sc t)
  | .app s t => Sc_app (ev_Sc s) (ev_Sc t)
  | .bot => Sc_const _

@[simp] theorem ev_beta (t ε a) : kap (ev (.lam t) ε) a = ev t (scons a ε) :=
  OMA.P.beta ((ev_Sc t).zero ε) a

theorem ev_var (n ε) : ev (.var n) ε = ε n := rfl
theorem ev_app (s t ε) : ev (.app s t) ε = kap (ev s ε) (ev t ε) := rfl
theorem ev_bot (ε) : ev .bot ε = bot := rfl

/-- realizers of the constants -/
def rzC : Const → L
  | .inl => .lam <| .lam <| .lam <| .lam <| .lam <| .app (.var 1) (.var 2)
  | .inr => .lam <| .lam <| .lam <| .lam <| .lam <| .app (.var 0) (.var 2)
  | .orRec => .lam <| .lam <| .lam <| .lam <| .lam <| .lam <| .app (.app (.var 0) (.var 2)) (.var 1)
  | .inhIntro _ => .lam <| .lam <| .var 0
  | .inhRec _ => .lam <| .lam <| .lam <| .lam <| .app (.var 1) (.var 0)
  | .eqRec _ _ => .lam <| .lam <| .lam <| .lam <| .lam <| .lam <| .var 2
  | .tt => .lam <| .lam <| .var 1
  | .ff => .lam <| .lam <| .var 0
  | .boolRec _ => .lam <| .lam <| .lam <| .lam <| .app (.app (.var 0) (.var 2)) (.var 1)
  | .zero => .lam <| .lam <| .var 1
  | .succ => .lam <| .lam <| .lam <| .app (.app (.var 0) (.var 2)) (.app (.app (.var 2) (.var 1)) (.var 0))
  | .natRec _ => .lam <| .lam <| .lam <| .lam <| .app (.app (.var 0) (.var 2)) (.var 1)
  | .pair _ => .lam <| .lam <| .lam <| .lam <| .lam <| .app (.app (.var 0) (.var 2)) (.var 1)
  | .sigRec _ _ => .lam <| .lam <| .lam <| .lam <| .lam <| .app (.var 0) (.var 1)
  | .sup _ => .lam <| .lam <| .lam <| .lam <| .lam <|
      .app (.app (.app (.var 0) (.var 2)) (.var 1)) (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))
  | .wRec _ _ => .lam <| .lam <| .lam <| .lam <| .lam <| .app (.var 0) (.var 1)
  | _ => .bot

/-- the empty environment -/
def nil : ℕ → K := fun _ => bot

/-- realizer of a term -/
def rz : Tm → (ℕ → K) → K
  | .var n, ε => ε n
  | .sort _, _ => bot
  | .pi _ _, _ => bot
  | .lam _ t, ε => lamK fun k => rz t (scons k ε)
  | .app s t, ε => kap (rz s ε) (rz t ε)
  | .const k, _ => ev (rzC k) nil

theorem rz_Sc : ∀ t, Sc (rz t)
  | .var n => Sc_var n
  | .lam _ t => Sc_lam (rz_Sc t)
  | .app s t => Sc_app (rz_Sc s) (rz_Sc t)
  | .sort _ => Sc_const _
  | .pi _ _ => Sc_const _
  | .const _ => Sc_const _

theorem rz_beta (A t ε a) : kap (rz (.lam A t) ε) a = rz t (scons a ε) :=
  OMA.P.beta ((rz_Sc t).zero ε) a

theorem scons_comp {α β : Type*} (g : α → β) (a : α) (ρ : ℕ → α) :
    (fun n => g (scons a ρ n)) = scons (g a) fun n => g (ρ n) := by
  funext n; cases n <;> rfl

theorem scons_ren {α : Type*} (a : α) (ρ : ℕ → α) (ξ : ℕ → ℕ) :
    (fun n => scons a ρ (scons 0 (fun n => ξ n + 1) n)) = scons a fun n => ρ (ξ n) := by
  funext n; cases n <;> rfl

theorem rz_ren (t : Tm) : ∀ ξ ε, rz (t.ren ξ) ε = rz t fun n => ε (ξ n) := by
  induction t with
  | var n => intros; rfl
  | sort n => intros; rfl
  | pi A B _ _ => intros; rfl
  | lam A t _ ih => intro ξ ε; simp only [Tm.ren, rz, ih, scons_ren]
  | app s t ih1 ih2 => intro ξ ε; simp only [Tm.ren, rz, ih1, ih2]
  | const k => intros; rfl

theorem rz_subst (t : Tm) : ∀ σ ε, rz (t.subst σ) ε = rz t fun n => rz (σ n) ε := by
  induction t with
  | var n => intros; rfl
  | sort n => intros; rfl
  | pi A B _ _ => intros; rfl
  | lam A t _ ih =>
    intro σ ε
    simp only [Tm.subst, rz, ih]
    congr 1; funext k; congr 1; funext n
    cases n with
    | zero => rfl
    | succ n => simp only [scons, rz_ren]
  | app s t ih1 ih2 => intro ξ ε; simp only [Tm.subst, rz, ih1, ih2]
  | const k => intros; rfl

theorem rz_inst (t a : Tm) (ε) : rz (t.inst a) ε = rz t (scons (rz a ε) ε) := by
  rw [Tm.inst, rz_subst]; congr 1; funext n; cases n <;> rfl

theorem rz_lams (Δ : List Tm) {l r : Tm} (h : ∀ ε, rz l ε = rz r ε) : ∀ ε, rz (lams Δ l) ε = rz (lams Δ r) ε := by
  induction Δ with
  | nil => exact h
  | cons A Δ ih => intro ε; simp only [lams, List.foldr, rz] at ih ⊢; simp only [ih]

theorem rz_iota {k Δ l r} (h : Iota k Δ l r) (ε) : rz l ε = rz r ε := by
  cases h <;> simp only [rz, rzC, ev_beta, ev_var, ev_app, ev_bot, scons, kap_bot] <;> rfl

theorem rz_der {N Γ t u A} (h : Der N Γ t u A) : ∀ ε, rz t ε = rz u ε := by
  induction h with
  | var | sort | const => intro; rfl
  | pi | piProp => intro; rfl
  | lam _ _ _ ih => intro ε; simp only [rz, ih]
  | app _ _ ih1 ih2 => intro ε; simp only [rz, ih1, ih2]
  | beta => intro ε; rw [rz, rz_beta, rz_inst]
  | eta => intro ε; simp only [rz, rz_ren, scons]; exact (eta _).symm
  | iota h => exact rz_lams _ (rz_iota h)
  | symm _ ih => intro ε; exact (ih ε).symm
  | trans _ _ ih1 ih2 => intro ε; exact (ih1 ε).trans (ih2 ε)
  | conv _ _ ih1 _ => exact ih1
  | cumul _ _ ih => exact ih
/-! ### Sets -/
open ZFSet Cardinal Ordinal

universe u

/-- a set from a class of sets of bounded rank -/
noncomputable def clz (S : Set ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if h : ∃ o, ∀ z ∈ S, rank z < o then ZFSet.sep (fun z => z ∈ S) (vonNeumann h.choose) else ∅

theorem mem_clz {S : Set ZFSet.{u}} {o} (h : ∀ z ∈ S, rank z < o) {z} : z ∈ clz S ↔ z ∈ S := by
  have h' : ∃ o, ∀ z ∈ S, rank z < o := ⟨o, h⟩
  rw [clz, dif_pos h', ZFSet.mem_sep, mem_vonNeumann]
  exact ⟨fun h => h.2, fun hz => ⟨h'.choose_spec z hz, hz⟩⟩

theorem rank_clz {S : Set ZFSet.{u}} {o} (h : ∀ z ∈ S, rank z < o) : rank (clz S) ≤ o := by
  rw [rank_le_iff]
  intro y hy
  exact h y ((mem_clz h).1 hy)

/-- numerals -/
noncomputable def nz (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem nz_inj {m n : ℕ} (h : nz.{u} m = nz n) : m = n := by
  have := toZFSet_injective h
  exact_mod_cast this

theorem rank_nz (n : ℕ) : rank (nz.{u} n) < ω := by
  rw [nz, rank_toZFSet]; exact Ordinal.natCast_lt_omega0 n

/-- the code of a realizer -/
noncomputable def ck (k : K) : ZFSet.{u} := clz {z | ∃ n ∈ k.1, z = nz n}

theorem ck_bd (k : K) : ∀ z ∈ {z : ZFSet.{u} | ∃ n ∈ k.1, z = nz n}, rank z < ω := by
  rintro _ ⟨n, _, rfl⟩; exact rank_nz n

theorem rank_ck (k : K) : rank (ck.{u} k) ≤ ω := rank_clz (ck_bd k)

theorem ck_inj {k l : K} (h : ck.{u} k = ck l) : k = l := by
  have key : ∀ (k : K) n, nz.{u} n ∈ ck.{u} k ↔ n ∈ k.1 := by
    intro k n
    rw [ck, mem_clz (ck_bd k)]
    constructor
    · rintro ⟨m, hm, h⟩; rwa [nz_inj h]
    · intro h; exact ⟨n, h, rfl⟩
  apply K.ext; intro n; rw [← key k, h, key]

/-- elements: a value with its realizer -/
abbrev D := ZFSet.{u} × K

/-- the code of an element -/
noncomputable def enc (d : D.{u}) : ZFSet.{u} := ZFSet.pair d.1 (ck d.2)

theorem enc_inj {d d' : D.{u}} (h : enc d = enc d') : d = d' := by
  have := ZFSet.pair_injective h
  exact Prod.ext this.1 (ck_inj this.2)

theorem rank_pr {x y : ZFSet.{u}} {o} (hx : rank x ≤ o) (hy : rank y ≤ o) :
    rank (ZFSet.pair x y) < o + 3 := by
  have h1 : rank (ZFSet.pair x y) ≤ o + 2 := by
    have e2 : o + 2 = Order.succ (Order.succ o) := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc]; norm_num
    rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_pair, ZFSet.rank_singleton, e2]
    simp only [max_le_iff, Order.succ_le_succ_iff]
    exact ⟨hx, hx, hy⟩
  refine h1.trans_lt ?_
  gcongr
  norm_num

theorem lt_rank_pr (x y : ZFSet.{u}) : rank x < rank (ZFSet.pair x y) ∧ rank y < rank (ZFSet.pair x y) := by
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_pair, ZFSet.rank_singleton]
  constructor
  · exact (Order.lt_succ _).trans (lt_max_of_lt_left (Order.lt_succ _))
  · exact (Order.lt_succ _).trans (lt_max_of_lt_right ((le_max_right _ _).trans_lt (Order.lt_succ _)))

theorem rank_enc {d : D.{u}} {o} (hx : rank d.1 ≤ o) (hy : ω ≤ o) : rank (enc d) < o + 3 :=
  rank_pr hx ((rank_ck _).trans hy)

theorem lt_rank_enc (d : D.{u}) : rank d.1 < rank (enc d) := (lt_rank_pr _ _).1

/-- elementhood in a type -/
def mem (d : D.{u}) (A : ZFSet.{u}) : Prop := enc d ∈ A

/-- a type from a class of elements -/
noncomputable def cl (S : Set D.{u}) : ZFSet.{u} := clz (enc '' S)

theorem mem_cl {S : Set D.{u}} {o} (h : ∀ d ∈ S, rank (enc d) < o) {d} : mem d (cl S) ↔ d ∈ S := by
  rw [mem, cl, mem_clz (o := o) (by rintro _ ⟨d, hd, rfl⟩; exact h d hd)]
  constructor
  · rintro ⟨d', hd, h⟩; rwa [← enc_inj h]
  · intro h; exact ⟨d, h, rfl⟩

theorem rank_cl {S : Set D.{u}} {o} (h : ∀ d ∈ S, rank (enc d) < o) : rank (cl S) ≤ o :=
  rank_clz (by rintro _ ⟨d, hd, rfl⟩; exact h d hd)

theorem rank_mem {d : D.{u}} {A} (h : mem d A) : rank d.1 < rank A := (lt_rank_enc d).trans (rank_lt_of_mem h)

/-- an upper bound of a family indexed by the elements of a type -/
theorem ex_bd (A : ZFSet.{u}) (f : D.{u} → ZFSet.{u}) :
    ∃ o : Ordinal.{u}, ω ≤ o ∧ rank A ≤ o ∧ ∀ a, mem a A → rank (f a) ≤ o := by
  let g : Shrink.{u} A → Ordinal.{u} := fun z => open Classical in
    if h : ∃ a, enc a = ((equivShrink A).symm z).1 then rank (f h.choose) else 0
  refine ⟨max (max ω (rank A)) (⨆ z, g z), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), fun a ha => le_trans ?_ (le_max_right _ _)⟩
  have h : ∃ a', enc a' = ((equivShrink A).symm (equivShrink A ⟨enc a, ha⟩)).1 := ⟨a, by simp⟩
  have h2 := Ordinal.le_iSup g (equivShrink A ⟨enc a, ha⟩)
  have h3 : h.choose = a := enc_inj (by rw [h.choose_spec]; simp)
  simp only [g, dif_pos h] at h2
  rwa [h3] at h2

/-- the trace of a function -/
noncomputable def tr (A : ZFSet.{u}) (f : D.{u} → ZFSet.{u}) : ZFSet.{u} :=
  clz {z | ∃ a y, mem a A ∧ y ∈ f a ∧ z = ZFSet.pair (enc a) y}

theorem tr_bd {A : ZFSet.{u}} {f : D.{u} → ZFSet.{u}} {o} (hA : rank A ≤ o)
    (hf : ∀ a, mem a A → rank (f a) ≤ o) :
    ∀ z ∈ {z | ∃ a y, mem a A ∧ y ∈ f a ∧ z = ZFSet.pair (enc a) y}, rank z < o + 3 := by
  rintro _ ⟨a, y, ha, hy, rfl⟩
  exact rank_pr ((rank_lt_of_mem ha).le.trans hA) ((rank_lt_of_mem hy).le.trans (hf a ha))

theorem mem_tr {A : ZFSet.{u}} {f : D.{u} → ZFSet.{u}} {z} :
    z ∈ tr A f ↔ ∃ a y, mem a A ∧ y ∈ f a ∧ z = ZFSet.pair (enc a) y := by
  obtain ⟨o, _, h1, h2⟩ := ex_bd A f
  exact mem_clz (tr_bd h1 h2)

/-- application of a trace -/
noncomputable def ap (F : ZFSet.{u}) (a : D.{u}) : ZFSet.{u} := clz {y | ZFSet.pair (enc a) y ∈ F}

theorem mem_ap {F : ZFSet.{u}} {a y} : y ∈ ap F a ↔ ZFSet.pair (enc a) y ∈ F :=
  mem_clz (o := rank F) (fun _ h => (lt_rank_pr _ _).2.trans (rank_lt_of_mem h))

theorem rank_ap (F : ZFSet.{u}) (a) : rank (ap F a) ≤ rank F :=
  rank_clz (fun _ h => (lt_rank_pr _ _).2.trans (rank_lt_of_mem h))

theorem ap_tr {A : ZFSet.{u}} {f : D.{u} → ZFSet.{u}} {a} (h : mem a A) : ap (tr A f) a = f a := by
  ext y
  rw [mem_ap, mem_tr]
  constructor
  · rintro ⟨a', y', _, hy, h'⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective h'
    rw [enc_inj h1, h2]; exact hy
  · intro hy; exact ⟨a, y, h, hy, rfl⟩

theorem tr_congr {A : ZFSet.{u}} {f g : D.{u} → ZFSet.{u}} (h : ∀ a, mem a A → f a = g a) : tr A f = tr A g := by
  ext z
  rw [mem_tr, mem_tr]
  constructor
  · rintro ⟨a, y, ha, hy, rfl⟩; exact ⟨a, y, ha, h a ha ▸ hy, rfl⟩
  · rintro ⟨a, y, ha, hy, rfl⟩; exact ⟨a, y, ha, (h a ha).symm ▸ hy, rfl⟩

theorem tr_empty {A : ZFSet.{u}} {f : D.{u} → ZFSet.{u}} (h : ∀ a, mem a A → f a = ∅) : tr A f = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  obtain ⟨a, y, ha, hy, _⟩ := mem_tr.1 hz
  rw [h a ha] at hy
  exact ZFSet.notMem_empty _ hy

@[simp] theorem ap_empty (a : D.{u}) : ap ∅ a = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  exact ZFSet.notMem_empty _ (mem_ap.1 hz)

/-- elements of a product -/
def PiS (A : ZFSet.{u}) (B : D.{u} → ZFSet.{u}) : Set D.{u} :=
  {d | d.1 = tr A (ap d.1) ∧ ∀ a, mem a A → mem (ap d.1 a, kap d.2 a.2) (B a)}

/-- the product -/
noncomputable def Pi (A : ZFSet.{u}) (B : D.{u} → ZFSet.{u}) : ZFSet.{u} := cl (PiS A B)

theorem Pi_bd {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {o} (h0 : ω ≤ o) (hA : rank A ≤ o)
    (hB : ∀ a, mem a A → rank (B a) ≤ o) : ∀ d ∈ PiS A B, rank (enc d) < o + 3 + 3 := by
  rintro d ⟨h1, h2⟩
  refine rank_enc ?_ (h0.trans le_self_add)
  rw [h1]
  exact rank_clz (tr_bd hA fun a ha => (rank_mem (h2 a ha)).le.trans (hB a ha))

theorem mem_Pi {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {d} : mem d (Pi A B) ↔
    d.1 = tr A (ap d.1) ∧ ∀ a, mem a A → mem (ap d.1 a, kap d.2 a.2) (B a) := by
  obtain ⟨o, h0, h1, h2⟩ := ex_bd A B
  exact mem_cl (Pi_bd h0 h1 h2)

theorem Pi_intro {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {f : D.{u} → ZFSet.{u}} {k}
    (h : ∀ a, mem a A → mem (f a, kap k a.2) (B a)) : mem (tr A f, k) (Pi A B) := by
  rw [mem_Pi]
  refine ⟨tr_congr fun a ha => (ap_tr ha).symm, fun a ha => ?_⟩
  rw [ap_tr ha]; exact h a ha

theorem Pi_intro0 {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {k}
    (h : ∀ a, mem a A → mem (∅, kap k a.2) (B a)) : mem (∅, k) (Pi A B) := by
  have := Pi_intro (f := fun _ => ∅) h
  rwa [tr_empty fun _ _ => rfl] at this

theorem Pi_elim {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {d a} (h : mem d (Pi A B)) (ha : mem a A) :
    mem (ap d.1 a, kap d.2 a.2) (B a) := (mem_Pi.1 h).2 a ha

theorem Pi_congr {A : ZFSet.{u}} {B B' : D.{u} → ZFSet.{u}} (h : ∀ a, mem a A → B a = B' a) :
    Pi A B = Pi A B' := by
  rw [Pi, Pi]; congr 1; ext d
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha => h a ha ▸ h2 a ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha => (h a ha).symm ▸ h2 a ha⟩

/-- propositions: sets of realizers -/
noncomputable def ty (P : Set K) : ZFSet.{u} := cl {d | d.1 = ∅ ∧ d.2 ∈ P}

theorem ty_bd (P : Set K) : ∀ d ∈ {d : D.{u} | d.1 = ∅ ∧ d.2 ∈ P}, rank (enc d) < ω + 3 := by
  rintro d ⟨h, _⟩
  exact rank_enc (by rw [h]; simp) le_rfl

theorem mem_ty {P : Set K} {d : D.{u}} : mem d (ty P) ↔ d.1 = ∅ ∧ d.2 ∈ P := mem_cl (ty_bd P)

theorem rank_ty (P : Set K) : rank (ty.{u} P) ≤ ω + 3 := rank_cl (ty_bd P)

/-- the sort of propositions -/
noncomputable def PropS : ZFSet.{u} := cl {d | d.2 = bot ∧ ∃ P, d.1 = ty P}

theorem PropS_bd : ∀ d ∈ {d : D.{u} | d.2 = bot ∧ ∃ P, d.1 = ty P}, rank (enc d) < ω + 3 + 3 := by
  rintro d ⟨_, P, h⟩
  exact rank_enc (by rw [h]; exact rank_ty P) le_self_add

theorem mem_PropS {d : D.{u}} : mem d PropS ↔ d.2 = bot ∧ ∃ P, d.1 = ty P := mem_cl PropS_bd

theorem rank_PropS : rank PropS.{u} ≤ ω + 3 + 3 := rank_cl PropS_bd

theorem Pi_prop {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} (h : ∀ a, mem a A → ∃ P, B a = ty P) :
    ∃ P, Pi A B = ty P := by
  refine ⟨{k | ∀ a, mem a A → mem (∅, kap k a.2) (B a)}, ?_⟩
  rw [Pi, ty]; congr 1; ext d
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ a, mem a A → ap d.1 a = ∅ := fun a ha => by
      obtain ⟨P, hP⟩ := h a ha
      have := h2 a ha
      rw [hP, mem_ty] at this
      exact this.1
    refine ⟨h1.trans (tr_empty h3), fun a ha => ?_⟩
    have := h2 a ha
    rwa [h3 a ha] at this
  · rintro ⟨h1, h2⟩
    have h3 : ∀ a, ap d.1 a = ∅ := fun a => by rw [h1, ap_empty]
    refine ⟨?_, fun a ha => ?_⟩
    · rw [h1]; exact (tr_empty fun a _ => ap_empty a).symm
    · rw [h3]; exact h2 a ha

/-- the universes -/
noncomputable def U (κ : ℕ → Cardinal.{u}) : ℕ → ZFSet.{u}
  | 0 => PropS
  | i + 1 => cl {d | d.2 = bot ∧ rank d.1 < (κ i).ord}

theorem mem_U {κ : ℕ → Cardinal.{u}} {i} {d : D.{u}} :
    mem d (U κ (i + 1)) ↔ d.2 = bot ∧ rank d.1 < (κ i).ord := by
  refine mem_cl (o := max (κ i).ord ω + 3) ?_
  rintro d ⟨_, h⟩
  exact rank_enc (h.le.trans (le_max_left _ _)) (le_max_right _ _)

theorem lim_add {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) {o : Ordinal.{u}} (h : o < c.ord) (n : ℕ) : o + n < c.ord := by
  have hl := Cardinal.isSuccLimit_ord hc
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := hl.succ_lt ih
    rwa [Order.succ_eq_add_one, add_assoc] at this

theorem om_lt {c : Cardinal.{u}} (hc : c.IsInaccessible) : ω < c.ord := by
  rw [Cardinal.lt_ord]; simpa using hc.aleph0_lt

theorem card_lt {c : Cardinal.{u}} (hc : c.IsInaccessible) {A : ZFSet.{u}} (h : rank A < c.ord) : card A < c := by
  have h1 : card A ≤ card (vonNeumann (rank A)) := card_mono (subset_vonNeumann_self A)
  rw [card_vonNeumann] at h1
  refine h1.trans_lt ?_
  rw [← hc.preBeth_ord]
  exact preBeth_strictMono h

/-- the same bound below a regular cardinal -/
theorem ex_bd_lt {c : Cardinal.{u}} (hr : c.IsRegular) (h0 : ω < c.ord) {A : ZFSet.{u}} (hA : rank A < c.ord)
    (hAc : card A < c) {f : D.{u} → ZFSet.{u}} (hf : ∀ a, mem a A → rank (f a) < c.ord) :
    ∃ o : Ordinal.{u}, o < c.ord ∧ ω ≤ o ∧ rank A ≤ o ∧ ∀ a, mem a A → rank (f a) ≤ o := by
  let g : Shrink.{u} A → Ordinal.{u} := fun z => open Classical in
    if h : ∃ a, enc a = ((equivShrink A).symm z).1 then rank (f h.choose) else 0
  have hg : ∀ z, g z < c.ord := by
    intro z
    simp only [g]
    split_ifs with h
    · refine hf _ ?_
      rw [mem, h.choose_spec]; exact ((equivShrink A).symm z).2
    · exact h0.trans_le' zero_le
  have hs : (⨆ z, g z) < c.ord := by
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [hr.cof_ord]; exact hAc
    · exact hg
  refine ⟨max (max ω (rank A)) (⨆ z, g z), max_lt (max_lt h0 hA) hs,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), fun a ha => le_trans ?_ (le_max_right _ _)⟩
  have h : ∃ a', enc a' = ((equivShrink A).symm (equivShrink A ⟨enc a, ha⟩)).1 := ⟨a, by simp⟩
  have h2 := Ordinal.le_iSup g (equivShrink A ⟨enc a, ha⟩)
  have h3 : h.choose = a := enc_inj (by rw [h.choose_spec]; simp)
  simp only [g, dif_pos h] at h2
  rwa [h3] at h2
/-! ### Values of the constants -/

/-- realizer of a left injection -/
def inlK (p : K) : K := ev (.lam (.lam (.app (.var 1) (.var 2)))) (scons p nil)
/-- realizer of a right injection -/
def inrK (p : K) : K := ev (.lam (.lam (.app (.var 0) (.var 2)))) (scons p nil)

/-- disjunction -/
noncomputable def orS (A B : ZFSet.{u}) : ZFSet.{u} :=
  ty {k | (∃ a, mem a A ∧ k = inlK a.2) ∨ (∃ b, mem b B ∧ k = inrK b.2)}
/-- truncation -/
noncomputable def inhS (A : ZFSet.{u}) : ZFSet.{u} := ty {k | ∃ a, mem a A ∧ k = a.2}
/-- equality -/
noncomputable def eqS (a b : D.{u}) : ZFSet.{u} := ty {k | k = bot ∧ a = b}

/-- numerals with their realizers -/
noncomputable def numK : ℕ → K
  | 0 => ev (rzC .zero) nil
  | n + 1 => kap (ev (rzC .succ) nil) (numK n)
/-- elements of nat -/
noncomputable def natD (n : ℕ) : D.{u} := (nz n, numK n)
/-- true -/
noncomputable def ttD : D.{u} := (nz 0, ev (rzC .tt) nil)
/-- false -/
noncomputable def ffD : D.{u} := (nz 1, ev (rzC .ff) nil)
/-- the type of natural numbers -/
noncomputable def natS : ZFSet.{u} := cl {d | ∃ n, d = natD n}
/-- the type of booleans -/
noncomputable def boolS : ZFSet.{u} := cl {d | d = ttD ∨ d = ffD}
open Classical in
/-- decoding of numerals -/
noncomputable def natOf (d : D.{u}) : ℕ := if h : ∃ n, d = natD n then h.choose else 0

theorem natOf_natD (n : ℕ) : natOf (natD.{u} n) = n := by
  have h : ∃ m, natD.{u} n = natD m := ⟨n, rfl⟩
  rw [natOf, dif_pos h]
  exact (nz_inj (congrArg Prod.fst h.choose_spec)).symm

theorem ttD_ne : ffD.{u} ≠ ttD := fun h => by
  have := nz_inj (congrArg Prod.fst h); omega

theorem natS_bd : ∀ d ∈ {d : D.{u} | ∃ n, d = natD n}, rank (enc d) < ω + 3 := by
  rintro _ ⟨n, rfl⟩; exact rank_enc (rank_nz n).le le_rfl
theorem boolS_bd : ∀ d ∈ {d : D.{u} | d = ttD ∨ d = ffD}, rank (enc d) < ω + 3 := by
  rintro _ (rfl | rfl)
  · exact rank_enc (rank_nz 0).le le_rfl
  · exact rank_enc (rank_nz 1).le le_rfl
theorem mem_natS {d : D.{u}} : mem d natS ↔ ∃ n, d = natD n := mem_cl natS_bd
theorem mem_boolS {d : D.{u}} : mem d boolS ↔ d = ttD ∨ d = ffD := mem_cl boolS_bd

/-- recursion on numerals -/
noncomputable def natR (z s : D.{u}) : ℕ → ZFSet.{u}
  | 0 => z.1
  | n + 1 => ap (ap s.1 (natD n)) (natR z s n, kap (kap (numK n) z.2) s.2)

/-- pairs -/
noncomputable def pairD (a b : D.{u}) : D.{u} := (ZFSet.pair (enc a) (enc b),
  ev (.lam (.app (.app (.var 0) (.var 2)) (.var 1))) (scons b.2 (scons a.2 nil)))

theorem pr_inj {a b a' b' : D.{u}} (h : ZFSet.pair (enc a) (enc b) = ZFSet.pair (enc a') (enc b')) :
    a = a' ∧ b = b' := by
  have := ZFSet.pair_injective h
  exact ⟨enc_inj this.1, enc_inj this.2⟩

/-- dependent sums -/
noncomputable def sigS (A : ZFSet.{u}) (B : D.{u} → ZFSet.{u}) : ZFSet.{u} :=
  cl {d | ∃ a b, mem a A ∧ mem b (B a) ∧ d = pairD a b}

theorem sigS_bd {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {o} (h0 : ω ≤ o) (hA : rank A ≤ o)
    (hB : ∀ a, mem a A → rank (B a) ≤ o) :
    ∀ d ∈ {d | ∃ a b, mem a A ∧ mem b (B a) ∧ d = pairD a b}, rank (enc d) < o + 3 + 3 := by
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact rank_enc (rank_pr ((rank_lt_of_mem ha).le.trans hA) ((rank_lt_of_mem hb).le.trans (hB a ha))).le
    (h0.trans le_self_add)

theorem mem_sigS {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} {d} :
    mem d (sigS A B) ↔ ∃ a b, mem a A ∧ mem b (B a) ∧ d = pairD a b := by
  obtain ⟨o, h0, h1, h2⟩ := ex_bd A B
  exact mem_cl (sigS_bd h0 h1 h2)

open Classical in
/-- recursion on pairs -/
noncomputable def sigR (f x : D.{u}) : ZFSet.{u} :=
  if h : ∃ p : D.{u} × D.{u}, x = pairD p.1 p.2 then ap (ap f.1 h.choose.1) h.choose.2 else ∅

theorem sigR_pair (f a b : D.{u}) : sigR f (pairD a b) = ap (ap f.1 a) b := by
  have h : ∃ p : D.{u} × D.{u}, pairD a b = pairD p.1 p.2 := ⟨(a, b), rfl⟩
  rw [sigR, dif_pos h]
  obtain ⟨h1, h2⟩ := pr_inj (congrArg Prod.fst h.choose_spec)
  rw [← h1, ← h2]

/-- trees -/
noncomputable def supD (a f : D.{u}) : D.{u} := (ZFSet.pair (enc a) (enc f),
  ev (.lam (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))))
    (scons f.2 (scons a.2 nil)))

/-- well-founded trees -/
inductive WM (A : ZFSet.{u}) (B : D.{u} → ZFSet.{u}) : D.{u} → Prop
  | mk (a f : D.{u}) : mem a A → f.1 = tr (B a) (ap f.1) →
      (∀ b, mem b (B a) → WM A B (ap f.1 b, kap f.2 b.2)) → WM A B (supD a f)

/-- the type of trees -/
noncomputable def WS (A : ZFSet.{u}) (B : D.{u} → ZFSet.{u}) : ZFSet.{u} := cl {d | WM A B d}

theorem WS_bd {c : Cardinal.{u}} (hc : c.IsInaccessible) {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}}
    (hA : rank A < c.ord) (hB : ∀ a, mem a A → rank (B a) < c.ord) :
    ∃ o < c.ord, ∀ d ∈ {d | WM A B d}, rank (enc d) < o := by
  obtain ⟨o, ho, h0, h1, h2⟩ := ex_bd_lt hc.isRegular (om_lt hc) hA (card_lt hc hA) hB
  let m : Cardinal.{u} := max (max (preBeth o) o.card) ℵ₀
  have hm : ℵ₀ ≤ m := le_max_right _ _
  have hr : (Order.succ m).IsRegular := isRegular_succ hm
  have hm' : ℵ₀ ≤ Order.succ m := hm.trans (Order.le_succ m)
  have hmc : Order.succ m < c := by
    refine hc.isSuccLimit.succ_lt (max_lt (max_lt ?_ ?_) hc.aleph0_lt)
    · have := preBeth_strictMono ho
      rwa [hc.preBeth_ord] at this
    · exact Cardinal.lt_ord.1 ho
  have hom : o < (Order.succ m).ord := by
    rw [Cardinal.lt_ord]
    exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt (Order.lt_succ m)
  refine ⟨(Order.succ m).ord, Cardinal.ord_lt_ord.2 hmc, ?_⟩
  intro d hd
  induction hd with
  | mk a f ha hf _ ih =>
    have hBa := h2 a ha
    have hcard : card (B a) < Order.succ m := by
      have h3 : card (B a) ≤ card (vonNeumann (rank (B a))) := card_mono (subset_vonNeumann_self _)
      rw [card_vonNeumann] at h3
      exact (h3.trans ((preBeth_strictMono.monotone hBa).trans
        (le_trans (le_max_left _ _) (le_max_left _ _)))).trans_lt (Order.lt_succ m)
    obtain ⟨p, hp, hp0, hp1, hp2⟩ := ex_bd_lt (f := ap f.1) hr (h0.trans_lt hom) (hBa.trans_lt hom) hcard
      (fun b hb => (lt_rank_enc (ap f.1 b, kap f.2 b.2)).trans (ih b hb))
    have hq : max p o < (Order.succ m).ord := max_lt hp hom
    have hq0 : ω ≤ max p o := h0.trans (le_max_right _ _)
    have h4 : rank f.1 ≤ max p o + 3 := by
      rw [hf]
      exact rank_clz (tr_bd (hp1.trans (le_max_left _ _)) fun b hb => (hp2 b hb).trans (le_max_left _ _))
    have h5 : rank (enc f) ≤ max p o + 3 + 3 := (rank_enc h4 (hq0.trans le_self_add)).le
    have h6 : rank (enc a) ≤ max p o + 3 + 3 :=
      (rank_lt_of_mem ha).le.trans (h1.trans ((le_max_right _ _).trans (le_self_add.trans le_self_add)))
    have h7 : rank (enc (supD a f)) < max p o + 3 + 3 + 3 + 3 :=
      rank_enc (rank_pr h6 h5).le
        (hq0.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    refine h7.trans ?_
    exact lim_add hm' (lim_add hm' (lim_add hm' (lim_add hm' hq 3) 3) 3) 3

theorem mem_WS {c : Cardinal.{u}} (hc : c.IsInaccessible) {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}}
    (hA : rank A < c.ord) (hB : ∀ a, mem a A → rank (B a) < c.ord) {d} :
    mem d (WS A B) ↔ WM A B d := by
  obtain ⟨o, _, h⟩ := WS_bd hc hA hB
  exact mem_cl h

/-- the realizer of the recursive calls -/
def recK (f s : K) : K := ev (.lam (.app (.app (.var 2) (.var 0)) (.var 1))) (scons s (scons f nil))

open Classical in
/-- recursion on trees -/
noncomputable def wR (B : D.{u} → ZFSet.{u}) (s : D.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ p : D.{u} × D.{u}, x = ZFSet.pair (enc p.1) (enc p.2) then
    ap (ap (ap s.1 h.choose.1) h.choose.2)
      (tr (B h.choose.1) fun b => if _h' : rank (ap h.choose.2.1 b) < rank x then wR B s (ap h.choose.2.1 b) else ∅,
        recK h.choose.2.2 s.2)
  else ∅
termination_by rank x

theorem wR_sup (B : D.{u} → ZFSet.{u}) (s a f : D.{u}) : wR B s (supD a f).1 =
    ap (ap (ap s.1 a) f) (tr (B a) fun b => wR B s (ap f.1 b), recK f.2 s.2) := by
  have h : ∃ p : D.{u} × D.{u}, (supD a f).1 = ZFSet.pair (enc p.1) (enc p.2) := ⟨(a, f), rfl⟩
  have hch : h.choose = (a, f) := by
    obtain ⟨h1, h2⟩ := pr_inj h.choose_spec
    exact Prod.ext h1.symm h2.symm
  rw [wR, dif_pos h, hch]
  have hlt : ∀ b, rank (ap f.1 b) < rank (supD a f).1 := fun b =>
    (rank_ap _ _).trans_lt ((lt_rank_enc f).trans (lt_rank_pr _ _).2)
  simp only [hlt, dite_true]

/-! ### Interpretation of terms -/

/-- values of terms, for given values of the constants -/
noncomputable def vG (κ : ℕ → Cardinal.{u}) (C : Const → ZFSet.{u}) : Tm → (ℕ → D.{u}) → ZFSet.{u}
  | .var n, ρ => (ρ n).1
  | .sort i, _ => U κ i
  | .pi A B, ρ => Pi (vG κ C A ρ) fun d => vG κ C B (scons d ρ)
  | .lam A t, ρ => tr (vG κ C A ρ) fun d => vG κ C t (scons d ρ)
  | .app f a, ρ => ap (vG κ C f ρ) (vG κ C a ρ, rz a fun n => (ρ n).2)
  | .const k, _ => C k

/-- value of the constant of well-founded trees -/
noncomputable def WV (κ : ℕ → Cardinal.{u}) (i : ℕ) : ZFSet.{u} :=
  tr (U κ (i + 1)) fun A => tr (Pi A.1 fun _ => U κ (i + 1)) fun B => WS A.1 (ap B.1)

/-- values of the type formers and constructors -/
noncomputable def C0 (κ : ℕ → Cardinal.{u}) : Const → ZFSet.{u}
  | .false => ty ∅
  | .or => tr PropS fun A => tr PropS fun B => orS A.1 B.1
  | .inh i => tr (U κ (i + 1)) fun A => inhS A.1
  | .eq i => tr (U κ (i + 1)) fun A => tr A.1 fun a => tr A.1 fun b => eqS a b
  | .bool => boolS
  | .tt => ttD.1
  | .ff => ffD.1
  | .nat => natS
  | .zero => (natD 0).1
  | .succ => tr natS fun x => (natD (natOf x + 1)).1
  | .sig i => tr (U κ (i + 1)) fun A => tr (Pi A.1 fun _ => U κ (i + 1)) fun B => sigS A.1 (ap B.1)
  | .pair i => tr (U κ (i + 1)) fun A => tr (Pi A.1 fun _ => U κ (i + 1)) fun B => tr A.1 fun a =>
      tr (ap B.1 a) fun b => (pairD a b).1
  | .W i => WV κ i
  | .sup i => tr (U κ (i + 1)) fun A => tr (Pi A.1 fun _ => U κ (i + 1)) fun B => tr A.1 fun a =>
      tr (Pi (ap B.1 a) fun _ => ap (ap (WV κ i) A) B) fun f => (supD a f).1
  | _ => ∅

/-- iterated trace over a telescope -/
noncomputable def trs (κ : ℕ → Cardinal.{u}) (g : (ℕ → D.{u}) → ZFSet.{u}) : List Tm → (ℕ → D.{u}) → ZFSet.{u}
  | [], ρ => g ρ
  | A :: Δ, ρ => tr (vG κ (C0 κ) A ρ) fun a => trs κ g Δ (scons a ρ)

/-- empty environment -/
noncomputable def nilD : ℕ → D.{u} := fun _ => (∅, bot)

open Classical in
/-- values of all constants -/
noncomputable def C1 (κ : ℕ → Cardinal.{u}) : Const → ZFSet.{u}
  | .eqRec i j => trs κ (fun ρ => (ρ 2).1) (eqTel i j ++ [v 3, c (.eq i) (v 4) (v 3) (v 0)]) nilD
  | .boolRec j => trs κ (fun ρ => if ρ 0 = ttD then (ρ 2).1 else (ρ 1).1) (boolTel j ++ [c .bool]) nilD
  | .natRec j => trs κ (fun ρ => natR (ρ 2) (ρ 1) (natOf (ρ 0))) (natTel j ++ [c .nat]) nilD
  | .sigRec i j => trs κ (fun ρ => sigR (ρ 1) (ρ 0)) (sigTel i j ++ [c (.sig i) (v 3) (v 2)]) nilD
  | .wRec i j => trs κ (fun ρ => wR (ap (ρ 3).1) (ρ 1) (ρ 0).1) (wTel i j ++ [c (.W i) (v 3) (v 2)]) nilD
  | k => C0 κ k

/-- value of a term -/
noncomputable abbrev vl (κ : ℕ → Cardinal.{u}) : Tm → (ℕ → D.{u}) → ZFSet.{u} := vG κ (C1 κ)

/-- value and realizer of a term -/
noncomputable def sem (κ : ℕ → Cardinal.{u}) (t : Tm) (ρ : ℕ → D.{u}) : D.{u} := (vl κ t ρ, rz t fun n => (ρ n).2)

theorem ap2 {A : ZFSet.{u}} {B : D → ZFSet} {f : D → D → ZFSet} {a b} (ha : mem a A) (hb : mem b (B a)) :
    ap (ap (tr A fun a => tr (B a) fun b => f a b) a) b = f a b := by rw [ap_tr ha, ap_tr hb]
theorem ap3 {A : ZFSet.{u}} {B : D → ZFSet} {C : D → D → ZFSet} {f : D → D → D → ZFSet} {a b c}
    (ha : mem a A) (hb : mem b (B a)) (hc : mem c (C a b)) :
    ap (ap (ap (tr A fun a => tr (B a) fun b => tr (C a b) fun c => f a b c) a) b) c = f a b c := by
  rw [ap2 ha hb, ap_tr hc]
theorem ap4 {A : ZFSet.{u}} {B : D → ZFSet} {C : D → D → ZFSet} {E : D → D → D → ZFSet}
    {f : D → D → D → D → ZFSet} {a b c d}
    (ha : mem a A) (hb : mem b (B a)) (hc : mem c (C a b)) (hd : mem d (E a b c)) :
    ap (ap (ap (ap (tr A fun a => tr (B a) fun b => tr (C a b) fun c => tr (E a b c) fun d => f a b c d) a) b) c) d
      = f a b c d := by
  rw [ap3 ha hb hc, ap_tr hd]
theorem ap5 {A : ZFSet.{u}} {B : D → ZFSet} {C : D → D → ZFSet} {E : D → D → D → ZFSet}
    {F : D → D → D → D → ZFSet} {f : D → D → D → D → D → ZFSet} {a b c d e}
    (ha : mem a A) (hb : mem b (B a)) (hc : mem c (C a b)) (hd : mem d (E a b c)) (he : mem e (F a b c d)) :
    ap (ap (ap (ap (ap (tr A fun a => tr (B a) fun b => tr (C a b) fun c => tr (E a b c) fun d =>
      tr (F a b c d) fun e => f a b c d e) a) b) c) d) e = f a b c d e := by
  rw [ap4 ha hb hc hd, ap_tr he]
theorem ap6 {A : ZFSet.{u}} {B : D → ZFSet} {C : D → D → ZFSet} {E : D → D → D → ZFSet}
    {F : D → D → D → D → ZFSet} {G : D → D → D → D → D → ZFSet} {f : D → D → D → D → D → D → ZFSet} {a b c d e g}
    (ha : mem a A) (hb : mem b (B a)) (hc : mem c (C a b)) (hd : mem d (E a b c)) (he : mem e (F a b c d))
    (hg : mem g (G a b c d e)) :
    ap (ap (ap (ap (ap (ap (tr A fun a => tr (B a) fun b => tr (C a b) fun c => tr (E a b c) fun d =>
      tr (F a b c d) fun e => tr (G a b c d e) fun g => f a b c d e g) a) b) c) d) e) g = f a b c d e g := by
  rw [ap5 ha hb hc hd he, ap_tr hg]

/-- the hypothesis on the cardinals -/
structure Good (κ : ℕ → Cardinal.{u}) (N : ℕ) : Prop where
  inacc : ∀ i < N, (κ i).IsInaccessible
  mono : ∀ i j, i < j → j < N → κ i < κ j

theorem U_bot {κ : ℕ → Cardinal.{u}} {i} {d : D.{u}} (h : mem d (U κ i)) : d.2 = bot := by
  cases i with
  | zero => exact (mem_PropS.1 h).1
  | succ i => exact (mem_U.1 h).1

theorem U_cumul {κ : ℕ → Cardinal.{u}} {N : ℕ} (g : Good κ N) {i} (hi : i < N) {d : D.{u}} (h : mem d (U κ i)) : mem d (U κ (i + 1)) := by
  rw [mem_U]
  refine ⟨U_bot h, ?_⟩
  cases i with
  | zero =>
    obtain ⟨_, P, hP⟩ := mem_PropS.1 h
    rw [hP]
    exact (rank_ty P).trans_lt (lim_add (g.inacc 0 hi).aleph0_lt.le (om_lt (g.inacc 0 hi)) 3)
  | succ i => exact (mem_U.1 h).2.trans (Cardinal.ord_lt_ord.2 (g.mono _ _ (Nat.lt_succ_self i) hi))

theorem U_mem {κ : ℕ → Cardinal.{u}} {N : ℕ} (g : Good κ N) {i} (hi : i < N) : mem (U κ i, bot) (U κ (i + 1)) := by
  rw [mem_U]
  refine ⟨rfl, ?_⟩
  have hc := (g.inacc i hi).aleph0_lt.le
  have h0 := om_lt (g.inacc i hi)
  cases i with
  | zero => exact rank_PropS.trans_lt (lim_add hc (lim_add hc h0 3) 3)
  | succ i =>
    have h1 : rank (U κ (i + 1)) ≤ max (κ i).ord ω + 3 := by
      refine rank_cl ?_
      rintro d ⟨_, h⟩
      exact rank_enc (h.le.trans (le_max_left _ _)) (le_max_right _ _)
    exact h1.trans_lt (lim_add hc (max_lt (Cardinal.ord_lt_ord.2 (g.mono _ _ (Nat.lt_succ_self i) hi)) h0) 3)

theorem U_Pi {κ : ℕ → Cardinal.{u}} {N : ℕ} (g : Good κ N) {i} (hi : i ≤ N) {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}} (hA : mem (A, bot) (U κ i))
    (hB : ∀ a, mem a A → mem (B a, bot) (U κ i)) : mem (Pi A B, bot) (U κ i) := by
  cases i with
  | zero =>
    exact mem_PropS.2 ⟨rfl, Pi_prop fun a ha => (mem_PropS.1 (hB a ha)).2⟩
  | succ i =>
    have hc := g.inacc i hi
    rw [mem_U] at hA ⊢
    refine ⟨rfl, ?_⟩
    obtain ⟨o, h1, h2, h3, h4⟩ := ex_bd_lt hc.isRegular (om_lt hc) hA.2 (card_lt hc hA.2)
      (fun a ha => (mem_U.1 (hB a ha)).2)
    exact (rank_cl (Pi_bd h2 h3 h4)).trans_lt (lim_add hc.aleph0_lt.le (lim_add hc.aleph0_lt.le h1 3) 3)

theorem U_Pi0 {κ : ℕ → Cardinal.{u}} {A : ZFSet.{u}} {B : D.{u} → ZFSet.{u}}
    (hB : ∀ a, mem a A → mem (B a, bot) (U κ 0)) : mem (Pi A B, bot) (U κ 0) :=
  mem_PropS.2 ⟨rfl, Pi_prop fun a ha => (mem_PropS.1 (hB a ha)).2⟩

theorem fam {κ : ℕ → Cardinal.{u}} {A : ZFSet.{u}} {B : D.{u}} {i} (h : mem B (Pi A fun _ => U κ i)) {a}
    (ha : mem a A) : mem (ap B.1 a, bot) (U κ i) := by
  have := Pi_elim h ha
  have h2 : kap B.2 a.2 = bot := U_bot this
  rwa [h2] at this

theorem ty_mem {κ : ℕ → Cardinal.{u}} (P : Set K) : mem (ty P, bot) (U κ 0) := mem_PropS.2 ⟨rfl, P, rfl⟩

theorem prf {κ : ℕ → Cardinal.{u}} {P x : D.{u}} (hP : mem P (U κ 0)) (h : mem x P.1) : x.1 = ∅ := by
  obtain ⟨_, Q, hQ⟩ := mem_PropS.1 hP
  rw [hQ, mem_ty] at h
  exact h.1
/-! ### The constants have their types -/

section consts
variable {κ : ℕ → Cardinal.{u}} {N : ℕ}

/-- the semantic typing of a constant -/
def OKc (κ : ℕ → Cardinal.{u}) (k : Const) : Prop := ∀ ρ, mem (C1 κ k, ev (rzC k) nil) (vl κ k.ty ρ)

theorem ok_false : OKc κ .false := fun _ => ty_mem ∅

theorem ok_falseRec (j) : OKc κ (.falseRec j) := fun _ =>
  Pi_intro0 fun _ _ => Pi_intro0 fun _ hx => absurd (mem_ty.1 hx).2 (by simp)

theorem ok_or : OKc κ .or := fun _ =>
  Pi_intro fun _ _ => Pi_intro fun _ _ => by
    simp only [rzC, ev_bot, kap_bot]; exact ty_mem _

theorem or_eq {A B : D.{u}} (hA : mem A PropS) (hB : mem B PropS) : ap (ap (C1 κ .or) A) B = orS A.1 B.1 :=
  ap2 hA hB

theorem ok_inl : OKc κ .inl := fun _ =>
  Pi_intro0 fun A hA => Pi_intro0 fun B hB => Pi_intro0 fun a ha => by
    show mem _ (ap (ap (C1 κ .or) A) B)
    rw [or_eq hA hB, orS, mem_ty]
    refine ⟨rfl, Or.inl ⟨a, ha, ?_⟩⟩
    simp only [rzC, ev_beta]; rfl

theorem ok_inr : OKc κ .inr := fun _ =>
  Pi_intro0 fun A hA => Pi_intro0 fun B hB => Pi_intro0 fun a ha => by
    show mem _ (ap (ap (C1 κ .or) A) B)
    rw [or_eq hA hB, orS, mem_ty]
    refine ⟨rfl, Or.inr ⟨a, ha, ?_⟩⟩
    simp only [rzC, ev_beta]; rfl

theorem D_ext0 {x : D.{u}} (h : x.1 = ∅) : x = (∅, x.2) := Prod.ext h rfl

theorem inl_val (A B a : D.{u}) : (ap (ap (ap (C1 κ .inl) A) B) a,
    kap (kap (kap (ev (rzC .inl) nil) A.2) B.2) a.2) = (∅, inlK a.2) := by
  refine Prod.ext ?_ ?_
  · show ap (ap (ap ∅ A) B) a = ∅
    simp
  · simp only [rzC, ev_beta]; rfl
theorem inr_val (A B a : D.{u}) : (ap (ap (ap (C1 κ .inr) A) B) a,
    kap (kap (kap (ev (rzC .inr) nil) A.2) B.2) a.2) = (∅, inrK a.2) := by
  refine Prod.ext ?_ ?_
  · show ap (ap (ap ∅ A) B) a = ∅
    simp
  · simp only [rzC, ev_beta]; rfl

theorem ok_orRec : OKc κ .orRec := fun _ =>
  Pi_intro0 fun A hA => Pi_intro0 fun B hB => Pi_intro0 fun P hP => Pi_intro0 fun f hf => Pi_intro0 fun h hh =>
    Pi_intro0 fun x hx => by
    change mem x (ap (ap (C1 κ .or) A) B) at hx
    change mem P (Pi (ap (ap (C1 κ .or) A) B) fun _ => U κ 0) at hP
    change mem f (Pi A.1 fun a => ap P.1 (ap (ap (ap (C1 κ .inl) A) B) a,
      kap (kap (kap (ev (rzC .inl) nil) A.2) B.2) a.2)) at hf
    change mem h (Pi B.1 fun a => ap P.1 (ap (ap (ap (C1 κ .inr) A) B) a,
      kap (kap (kap (ev (rzC .inr) nil) A.2) B.2) a.2)) at hh
    simp only [inl_val] at hf
    simp only [inr_val] at hh
    show mem _ (ap P.1 x)
    have hPx := fam hP hx
    simp only [rzC, ev_beta, ev_var, ev_app, scons]
    rw [or_eq hA hB, orS, mem_ty] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [D_ext0 hx1] at hPx ⊢
    rcases hx2 with ⟨a, ha, h2⟩ | ⟨a, ha, h2⟩
    · rw [h2] at hPx ⊢
      have := Pi_elim hf ha
      have h3 := prf hPx this
      rw [D_ext0 h3] at this
      have h4 : kap (kap (inlK a.2) f.2) h.2 = kap f.2 a.2 := by
        simp only [inlK, ev_beta, ev_var, ev_app, scons]
      rw [h4]; exact this
    · rw [h2] at hPx ⊢
      have := Pi_elim hh ha
      have h3 := prf hPx this
      rw [D_ext0 h3] at this
      have h4 : kap (kap (inrK a.2) f.2) h.2 = kap h.2 a.2 := by
        simp only [inrK, ev_beta, ev_var, ev_app, scons]
      rw [h4]; exact this

theorem ok_inh (i) : OKc κ (.inh i) := fun _ =>
  Pi_intro fun _ _ => by
    simp only [rzC, ev_bot, kap_bot]; exact ty_mem _

theorem inh_eq {i} {A : D.{u}} (hA : mem A (U κ (i + 1))) : ap (C1 κ (.inh i)) A = inhS A.1 := ap_tr hA

theorem intro_val {i} (A a : D.{u}) : (ap (ap (C1 κ (.inhIntro i)) A) a,
    kap (kap (ev (rzC (.inhIntro i)) nil) A.2) a.2) = (∅, a.2) := by
  refine Prod.ext ?_ ?_
  · show ap (ap ∅ A) a = ∅
    simp
  · simp only [rzC, ev_beta]; rfl

theorem ok_inhIntro (i) : OKc κ (.inhIntro i) := fun _ =>
  Pi_intro0 fun A hA => Pi_intro0 fun a ha => by
    show mem _ (ap (C1 κ (.inh i)) A)
    rw [inh_eq hA, inhS, mem_ty]
    refine ⟨rfl, a, ha, ?_⟩
    simp only [rzC, ev_beta]; rfl

theorem ok_inhRec (i) : OKc κ (.inhRec i) := fun _ =>
  Pi_intro0 fun A hA => Pi_intro0 fun P hP => Pi_intro0 fun f hf => Pi_intro0 fun x hx => by
    change mem x (ap (C1 κ (.inh i)) A) at hx
    change mem P (Pi (ap (C1 κ (.inh i)) A) fun _ => U κ 0) at hP
    change mem f (Pi A.1 fun a => ap P.1 (ap (ap (C1 κ (.inhIntro i)) A) a,
      kap (kap (ev (rzC (.inhIntro i)) nil) A.2) a.2)) at hf
    simp only [intro_val] at hf
    show mem _ (ap P.1 x)
    have hPx := fam hP hx
    simp only [rzC, ev_beta, ev_var, ev_app, scons]
    rw [inh_eq hA, inhS, mem_ty] at hx
    obtain ⟨hx1, a, ha, h2⟩ := hx
    rw [D_ext0 hx1, h2] at hPx ⊢
    have := Pi_elim hf ha
    have h3 := prf hPx this
    rw [D_ext0 h3] at this
    exact this

theorem ok_eq (i) : OKc κ (.eq i) := fun _ =>
  Pi_intro fun _ _ => Pi_intro fun _ _ => Pi_intro fun _ _ => by
    simp only [rzC, ev_bot, kap_bot]; exact ty_mem _

theorem eq_eq {i} {A a b : D.{u}} (hA : mem A (U κ (i + 1))) (ha : mem a A.1) (hb : mem b A.1) :
    ap (ap (ap (C1 κ (.eq i)) A) a) b = eqS a b := ap3 hA ha hb

theorem ok_refl (i) : OKc κ (.refl i) := fun _ =>
  Pi_intro0 fun A hA => Pi_intro0 fun a ha => by
    show mem _ (ap (ap (ap (C1 κ (.eq i)) A) a) a)
    rw [eq_eq hA ha ha, eqS, mem_ty]
    refine ⟨rfl, ?_, rfl⟩
    simp only [rzC, ev_bot, kap_bot]

theorem refl_val {i} (A a : D.{u}) : (ap (ap (C1 κ (.refl i)) A) a,
    kap (kap (ev (rzC (.refl i)) nil) A.2) a.2) = (∅, bot) := by
  refine Prod.ext ?_ ?_
  · show ap (ap ∅ A) a = ∅
    simp
  · simp only [rzC, ev_bot, kap_bot]

theorem ok_eqRec (i j) : OKc κ (.eqRec i j) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun a ha => Pi_intro fun C hC => Pi_intro fun d hd => Pi_intro fun b hb =>
    Pi_intro fun p hp => by
    change mem p (ap (ap (ap (C1 κ (.eq i)) A) a) b) at hp
    change mem d (ap (ap C.1 a) (ap (ap (C1 κ (.refl i)) A) a,
      kap (kap (ev (rzC (.refl i)) nil) A.2) a.2)) at hd
    rw [refl_val] at hd
    show mem (d.1, _) (ap (ap C.1 b) p)
    simp only [rzC, ev_beta, ev_var, scons]
    rw [eq_eq hA ha hb, eqS, mem_ty] at hp
    obtain ⟨h1, h2, rfl⟩ := hp
    rw [D_ext0 h1, h2]
    exact hd

theorem nat_U (g : Good κ N) (h : 0 < N) : mem (natS, bot) (U κ 1) ∧ mem (boolS, bot) (U κ 1) := by
  have hc := g.inacc 0 h
  constructor
  · exact mem_U.2 ⟨rfl, (rank_cl natS_bd).trans_lt (lim_add hc.aleph0_lt.le (om_lt hc) 3)⟩
  · exact mem_U.2 ⟨rfl, (rank_cl boolS_bd).trans_lt (lim_add hc.aleph0_lt.le (om_lt hc) 3)⟩

open Classical in
theorem ok_boolRec (j) : OKc κ (.boolRec j) := fun _ =>
  Pi_intro fun P hP => Pi_intro fun a ha => Pi_intro fun b hb => Pi_intro fun x hx => by
    change mem a (ap P.1 ttD) at ha
    change mem b (ap P.1 ffD) at hb
    change mem x boolS at hx
    show mem ((if x = ttD then a.1 else b.1), _) (ap P.1 x)
    simp only [rzC, ev_beta, ev_var, ev_app, scons]
    rcases mem_boolS.1 hx with rfl | rfl
    · rw [if_pos rfl]
      have : kap (kap (ttD.{u}).2 a.2) b.2 = a.2 := by
        simp only [ttD, rzC, ev_beta, ev_var, scons]
      rw [this]; exact ha
    · rw [if_neg ttD_ne]
      have : kap (kap (ffD.{u}).2 a.2) b.2 = b.2 := by
        simp only [ffD, rzC, ev_beta, ev_var, scons]
      rw [this]; exact hb

theorem succ_val {n : D.{u}} (hn : mem n natS) :
    (ap (C1 κ .succ) n, kap (ev (rzC .succ) nil) n.2) = natD (natOf n + 1) := by
  refine Prod.ext (ap_tr hn) ?_
  obtain ⟨m, rfl⟩ := mem_natS.1 hn
  rw [natOf_natD]; rfl

theorem ok_succ : OKc κ .succ := fun _ =>
  Pi_intro fun n hn => by
    have := succ_val (κ := κ) hn
    have h2 : mem (natD.{u} (natOf n + 1)) natS := mem_natS.2 ⟨_, rfl⟩
    rw [← this, show C1 κ .succ = tr natS fun x => (natD (natOf x + 1)).1 from rfl, ap_tr hn] at h2
    exact h2

theorem num_zero (x y : K) : kap (kap (numK 0) x) y = x := by
  simp only [numK, rzC, ev_beta, ev_var, scons]
theorem num_succ (n : ℕ) (x y : K) : kap (kap (numK (n + 1)) x) y = kap (kap y (numK n)) (kap (kap (numK n) x) y) := by
  simp only [numK, rzC, ev_beta, ev_var, ev_app, scons]

theorem ok_natRec (j) : OKc κ (.natRec j) := fun _ =>
  Pi_intro fun P hP => Pi_intro fun z hz => Pi_intro fun s hs => Pi_intro fun x hx => by
    change mem z (ap P.1 (natD 0)) at hz
    change mem s (Pi natS fun n => Pi (ap P.1 n) fun _ => ap P.1 (ap (C1 κ .succ) n, kap (ev (rzC .succ) nil) n.2)) at hs
    change mem x natS at hx
    show mem (natR z s (natOf x), _) (ap P.1 x)
    simp only [rzC, ev_beta, ev_var, ev_app, scons]
    obtain ⟨n, rfl⟩ := mem_natS.1 hx
    rw [natOf_natD]
    clear hx
    induction n with
    | zero =>
      show mem (z.1, kap (kap (numK 0) z.2) s.2) _
      rw [num_zero]; exact hz
    | succ n ih =>
      show mem (_, kap (kap (numK (n + 1)) z.2) s.2) _
      rw [num_succ]
      have hn : mem (natD.{u} n) natS := mem_natS.2 ⟨n, rfl⟩
      have := Pi_elim (Pi_elim hs hn) ih
      rw [succ_val hn, natOf_natD] at this
      exact this

theorem ok_sig (g : Good κ N) (i) (hi : i < N) : OKc κ (.sig i) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun B hB => by
    simp only [rzC, ev_bot, kap_bot]
    change mem A (U κ (i + 1)) at hA
    change mem B (Pi A.1 fun _ => U κ (i + 1)) at hB
    have hc := g.inacc i hi
    refine mem_U.2 ⟨rfl, ?_⟩
    have hA2 := (mem_U.1 hA).2
    obtain ⟨o, h1, h2, h3, h4⟩ := ex_bd_lt hc.isRegular (om_lt hc) hA2 (card_lt hc hA2)
      (fun a ha => (mem_U.1 (fam hB ha)).2)
    exact (rank_cl (sigS_bd h2 h3 h4)).trans_lt (lim_add hc.aleph0_lt.le (lim_add hc.aleph0_lt.le h1 3) 3)

theorem sig_eq {i} {A B : D.{u}} (hA : mem A (U κ (i + 1))) (hB : mem B (Pi A.1 fun _ => U κ (i + 1))) :
    ap (ap (C1 κ (.sig i)) A) B = sigS A.1 (ap B.1) := ap2 hA hB

theorem pair_val {i} {A B a b : D.{u}} (hA : mem A (U κ (i + 1))) (hB : mem B (Pi A.1 fun _ => U κ (i + 1)))
    (ha : mem a A.1) (hb : mem b (ap B.1 a)) :
    (ap (ap (ap (ap (C1 κ (.pair i)) A) B) a) b,
      kap (kap (kap (kap (ev (rzC (.pair i)) nil) A.2) B.2) a.2) b.2) = pairD a b := by
  refine Prod.ext (ap4 hA hB ha hb) ?_
  simp only [rzC, ev_beta]; rfl

theorem ok_pair (i) : OKc κ (.pair i) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun B hB => Pi_intro fun a ha => Pi_intro fun b hb => by
    show mem ((pairD a b).1, _) (ap (ap (C1 κ (.sig i)) A) B)
    rw [sig_eq hA hB, mem_sigS]
    refine ⟨a, b, ha, hb, Prod.ext rfl ?_⟩
    simp only [rzC, ev_beta]; rfl

theorem ok_sigRec (i j) : OKc κ (.sigRec i j) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun B hB => Pi_intro fun C hC => Pi_intro fun f hf => Pi_intro fun x hx => by
    change mem A (U κ (i + 1)) at hA
    change mem B (Pi A.1 fun _ => U κ (i + 1)) at hB
    change mem x (ap (ap (C1 κ (.sig i)) A) B) at hx
    change mem f (Pi A.1 fun a => Pi (ap B.1 a) fun b => ap C.1 (ap (ap (ap (ap (C1 κ (.pair i)) A) B) a) b,
      kap (kap (kap (kap (ev (rzC (.pair i)) nil) A.2) B.2) a.2) b.2)) at hf
    show mem (sigR f x, _) (ap C.1 x)
    simp only [rzC, ev_beta, ev_var, ev_app, scons]
    rw [sig_eq hA hB, mem_sigS] at hx
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    have := Pi_elim (Pi_elim hf ha) hb
    rw [pair_val hA hB ha hb] at this
    rw [sigR_pair]
    have h4 : kap (pairD a b).2 f.2 = kap (kap f.2 a.2) b.2 := by
      simp only [pairD, ev_beta, ev_var, ev_app, scons]
    rw [h4]; exact this

theorem ok_W (g : Good κ N) (i) (hi : i < N) : OKc κ (.W i) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun B hB => by
    simp only [rzC, ev_bot, kap_bot]
    change mem A (U κ (i + 1)) at hA
    change mem B (Pi A.1 fun _ => U κ (i + 1)) at hB
    have hc := g.inacc i hi
    refine mem_U.2 ⟨rfl, ?_⟩
    obtain ⟨o, h1, h2⟩ := WS_bd hc (mem_U.1 hA).2 (fun a ha => (mem_U.1 (fam hB ha)).2)
    exact (rank_cl h2).trans_lt h1

theorem W_eq {i} {A B : D.{u}} (hA : mem A (U κ (i + 1))) (hB : mem B (Pi A.1 fun _ => U κ (i + 1))) :
    ap (ap (C1 κ (.W i)) A) B = WS A.1 (ap B.1) := ap2 hA hB

theorem sup_val {i} {A B a f : D.{u}} (hA : mem A (U κ (i + 1))) (hB : mem B (Pi A.1 fun _ => U κ (i + 1)))
    (ha : mem a A.1) (hf : mem f (Pi (ap B.1 a) fun _ => ap (ap (C1 κ (.W i)) A) B)) :
    (ap (ap (ap (ap (C1 κ (.sup i)) A) B) a) f,
      kap (kap (kap (kap (ev (rzC (.sup i)) nil) A.2) B.2) a.2) f.2) = supD a f := by
  have hf' : mem f (Pi (ap B.1 a) fun _ => ap (ap (WV κ i) A) B) := hf
  have h1 := ap4 (A := U κ (i + 1)) (B := fun A => Pi A.1 fun _ => U κ (i + 1)) (C := fun A _ => A.1)
    (E := fun A B a => Pi (ap B.1 a) fun _ => ap (ap (WV κ i) A) B) (f := fun _ _ a f => (supD a f).1) hA hB ha hf'
  refine Prod.ext h1 ?_
  simp only [rzC, ev_beta]; rfl

theorem sup_mem (g : Good κ N) {i} (hi : i < N) {A B a f : D.{u}} (hA : mem A (U κ (i + 1)))
    (hB : mem B (Pi A.1 fun _ => U κ (i + 1)))
    (ha : mem a A.1) (hf : mem f (Pi (ap B.1 a) fun _ => ap (ap (C1 κ (.W i)) A) B)) :
    WM A.1 (ap B.1) (supD a f) := by
  have hc := g.inacc i hi
  have hW : ∀ d, mem d (ap (ap (C1 κ (.W i)) A) B) ↔ WM A.1 (ap B.1) d := fun d => by
    rw [W_eq hA hB]; exact mem_WS hc (mem_U.1 hA).2 (fun a ha => (mem_U.1 (fam hB ha)).2)
  obtain ⟨h1, h2⟩ := mem_Pi.1 hf
  refine WM.mk a f ha h1 fun b hb => ?_
  have h3 := h2 b hb
  rw [hW] at h3
  exact h3

set_option maxHeartbeats 2000000 in
theorem ok_sup (g : Good κ N) (i) (hi : i < N) : OKc κ (.sup i) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun B hB => Pi_intro fun a ha => Pi_intro fun f hf => by
    have h1 := sup_mem g hi hA hB ha hf
    have hc := g.inacc i hi
    have h2 := (mem_WS hc (mem_U.1 hA).2 (fun a ha => (mem_U.1 (fam hB ha)).2)).2 h1
    show mem ((supD a f).1, _) (ap (ap (C1 κ (.W i)) A) B)
    rw [W_eq hA hB]
    have h3 : kap (kap (kap (kap (ev (rzC (.sup i)) nil) A.2) B.2) a.2) f.2 = (supD a f).2 := by
      simp only [rzC, ev_beta]; rfl
    rw [h3]; exact h2

set_option maxHeartbeats 2000000 in
theorem ok_wRec (g : Good κ N) (i j) (hi : i < N) : OKc κ (.wRec i j) := fun _ =>
  Pi_intro fun A hA => Pi_intro fun B hB => Pi_intro fun C hC => Pi_intro fun s hs => Pi_intro fun x hx => by
    change mem A (U κ (i + 1)) at hA
    change mem B (Pi A.1 fun _ => U κ (i + 1)) at hB
    change mem x (ap (ap (C1 κ (.W i)) A) B) at hx
    change mem s (Pi A.1 fun a => Pi (Pi (ap B.1 a) fun _ => ap (ap (C1 κ (.W i)) A) B) fun f =>
      Pi (Pi (ap B.1 a) fun y => ap C.1 (ap f.1 y, kap f.2 y.2)) fun _ =>
        ap C.1 (ap (ap (ap (ap (C1 κ (.sup i)) A) B) a) f,
      kap (kap (kap (kap (ev (rzC (.sup i)) nil) A.2) B.2) a.2) f.2)) at hs
    show mem (wR (ap B.1) s x.1, _) (ap C.1 x)
    simp only [rzC, ev_beta, ev_var, ev_app, scons]
    have hc := g.inacc i hi
    have hW : ∀ d, mem d (ap (ap (C1 κ (.W i)) A) B) ↔ WM A.1 (ap B.1) d := fun d => by
      rw [W_eq hA hB]; exact mem_WS hc (mem_U.1 hA).2 (fun a ha => (mem_U.1 (fam hB ha)).2)
    rw [hW] at hx
    induction hx with
    | mk a f ha hf hf' ih =>
      have h1 : mem f (Pi (ap B.1 a) fun _ => ap (ap (C1 κ (.W i)) A) B) :=
        mem_Pi.2 ⟨hf, fun b hb => (hW _).2 (hf' b hb)⟩
      have h2 : mem (tr (ap B.1 a) fun b => wR (ap B.1) s (ap f.1 b), recK f.2 s.2)
          (Pi (ap B.1 a) fun y => ap C.1 (ap f.1 y, kap f.2 y.2)) := by
        refine Pi_intro fun y hy => ?_
        have h3 : kap (recK f.2 s.2) y.2 = kap (kap f.2 y.2) s.2 := by
          simp only [recK, ev_beta, ev_var, ev_app, scons]
        rw [h3]
        exact ih y hy
      have h4 := Pi_elim (Pi_elim (Pi_elim hs ha) h1) h2
      rw [sup_val hA hB ha h1] at h4
      rw [wR_sup]
      have h5 : kap (supD a f).2 s.2 = kap (kap (kap s.2 a.2) f.2) (recK f.2 s.2) := by
        simp only [supD, ev_beta, ev_var, ev_app, scons]; rfl
      rw [h5]; exact h4

theorem ok_const (g : Good κ N) (k : Const) (hk : k.lvl ≤ N) : OKc κ k := by
  cases k with
  | false => exact ok_false
  | falseRec j => exact ok_falseRec j
  | or => exact ok_or
  | inl => exact ok_inl
  | inr => exact ok_inr
  | orRec => exact ok_orRec
  | inh i => exact ok_inh i
  | inhIntro i => exact ok_inhIntro i
  | inhRec i => exact ok_inhRec i
  | eq i => exact ok_eq i
  | refl i => exact ok_refl i
  | eqRec i j => exact ok_eqRec i j
  | bool => exact fun _ => (nat_U g hk).2
  | tt => exact fun _ => mem_boolS.2 (Or.inl rfl)
  | ff => exact fun _ => mem_boolS.2 (Or.inr rfl)
  | boolRec j => exact ok_boolRec j
  | nat => exact fun _ => (nat_U g hk).1
  | zero => exact fun _ => mem_natS.2 ⟨0, rfl⟩
  | succ => exact ok_succ
  | natRec j => exact ok_natRec j
  | sig i => exact ok_sig g i hk
  | pair i => exact ok_pair i
  | sigRec i j => exact ok_sigRec i j
  | W i => exact ok_W g i hk
  | sup i => exact ok_sup g i hk
  | wRec i j => exact ok_wRec g i j ((le_max_left _ _).trans hk)
end consts
/-! ### Substitution -/

section subst
variable {κ : ℕ → Cardinal.{u}}

theorem vG_ren (C : Const → ZFSet.{u}) (t : Tm) : ∀ ξ ρ, vG κ C (t.ren ξ) ρ = vG κ C t fun n => ρ (ξ n) := by
  induction t with
  | var n => intros; rfl
  | sort n => intros; rfl
  | pi A B ih1 ih2 => intro ξ ρ; simp only [Tm.ren, vG, ih1, ih2, scons_ren]
  | lam A t ih1 ih2 => intro ξ ρ; simp only [Tm.ren, vG, ih1, ih2, scons_ren]
  | app f a ih1 ih2 => intro ξ ρ; simp only [Tm.ren, vG, ih1, ih2, rz_ren]
  | const k => intros; rfl

theorem sem_ren (t : Tm) (ξ) (ρ : ℕ → D.{u}) : sem κ (t.ren ξ) ρ = sem κ t fun n => ρ (ξ n) :=
  Prod.ext (vG_ren _ t ξ ρ) (rz_ren t ξ _)

theorem up_sem (σ : ℕ → Tm) (d : D.{u}) (ρ : ℕ → D.{u}) :
    (fun n => sem κ (scons (.var 0) (fun n => (σ n).ren (· + 1)) n) (scons d ρ)) = scons d fun n => sem κ (σ n) ρ := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact sem_ren _ _ _

theorem vl_subst (t : Tm) : ∀ (σ : ℕ → Tm) (ρ : ℕ → D.{u}), vl κ (t.subst σ) ρ = vl κ t fun n => sem κ (σ n) ρ := by
  induction t with
  | var n => intros; rfl
  | sort n => intros; rfl
  | pi A B ih1 ih2 => intro σ ρ; simp only [vl] at ih1 ih2; simp only [Tm.subst, vG, ih1, ih2, up_sem]
  | lam A t ih1 ih2 => intro σ ρ; simp only [vl] at ih1 ih2; simp only [Tm.subst, vG, ih1, ih2, up_sem]
  | app f a ih1 ih2 =>
    intro σ ρ; simp only [vl] at ih1 ih2; simp only [Tm.subst, vG, ih1, ih2, rz_subst]; rfl
  | const k => intros; rfl

theorem vl_inst (t a : Tm) (ρ : ℕ → D.{u}) : vl κ (t.inst a) ρ = vl κ t (scons (sem κ a ρ) ρ) := by
  rw [Tm.inst, vl_subst]; congr 1; funext n; cases n <;> rfl

theorem rz_scons (t : Tm) (a : D.{u}) (ρ : ℕ → D.{u}) :
    rz t (fun n => (scons a ρ n).2) = rz t (scons a.2 fun n => (ρ n).2) := by
  rw [scons_comp (fun d : D.{u} => d.2)]

/-- environments of a context -/
def Ctx (κ : ℕ → Cardinal.{u}) (Γ : List Tm) (ρ : ℕ → D.{u}) : Prop :=
  ∀ n A, Γ[n]? = some A → mem (ρ n) (vl κ A fun m => ρ (m + (n + 1)))

theorem Ctx_cons {Γ A} {ρ : ℕ → D.{u}} {a} (h : Ctx κ Γ ρ) (ha : mem a (vl κ A ρ)) : Ctx κ (A :: Γ) (scons a ρ) := by
  intro n B hB
  cases n with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
    subst hB; exact ha
  | succ n =>
    simp only [List.getElem?_cons_succ] at hB
    exact h n B hB

/-! ### The computation rules -/

set_option maxHeartbeats 4000000 in
theorem iota_ok {N : ℕ} (g : Good κ N) {k Δ l r} (h : Iota k Δ l r) (hk : k.lvl ≤ N) (ρ : ℕ → D.{u}) :
    vl κ (lams Δ l) ρ = vl κ (lams Δ r) ρ := by
  cases h with
  | orInl =>
    refine tr_congr fun A hA => tr_congr fun B hB => tr_congr fun P hP => tr_congr fun f hf => tr_congr fun h hh =>
      tr_congr fun a ha => ?_
    change mem P (Pi (ap (ap (C1 κ .or) A) B) fun _ => U κ 0) at hP
    change mem f (Pi A.1 fun a => ap P.1 (ap (ap (ap (C1 κ .inl) A) B) a,
      kap (kap (kap (ev (rzC .inl) nil) A.2) B.2) a.2)) at hf
    change mem a A.1 at ha
    show ap (ap (ap (ap (ap (ap ∅ A) B) P) f) h) _ = ap f.1 a
    have h1 := Pi_elim hf ha
    have h2 := Pi_elim (Pi_elim (Pi_elim (ok_inl (κ := κ) nilD) hA) hB) ha
    have h3 := prf (fam hP h2) h1
    simp only [ap_empty]; exact h3.symm
  | orInr =>
    refine tr_congr fun A hA => tr_congr fun B hB => tr_congr fun P hP => tr_congr fun f hf => tr_congr fun h hh =>
      tr_congr fun a ha => ?_
    change mem P (Pi (ap (ap (C1 κ .or) A) B) fun _ => U κ 0) at hP
    change mem h (Pi B.1 fun a => ap P.1 (ap (ap (ap (C1 κ .inr) A) B) a,
      kap (kap (kap (ev (rzC .inr) nil) A.2) B.2) a.2)) at hh
    change mem a B.1 at ha
    show ap (ap (ap (ap (ap (ap ∅ A) B) P) f) h) _ = ap h.1 a
    have h1 := Pi_elim hh ha
    have h2 := Pi_elim (Pi_elim (Pi_elim (ok_inr (κ := κ) nilD) hA) hB) ha
    have h3 := prf (fam hP h2) h1
    simp only [ap_empty]; exact h3.symm
  | inh i =>
    refine tr_congr fun A hA => tr_congr fun P hP => tr_congr fun f hf => tr_congr fun a ha => ?_
    change mem P (Pi (ap (C1 κ (.inh i)) A) fun _ => U κ 0) at hP
    change mem f (Pi A.1 fun a => ap P.1 (ap (ap (C1 κ (.inhIntro i)) A) a,
      kap (kap (ev (rzC (.inhIntro i)) nil) A.2) a.2)) at hf
    change mem a A.1 at ha
    show ap (ap (ap (ap ∅ A) P) f) _ = ap f.1 a
    have h1 := Pi_elim hf ha
    have h2 := Pi_elim (Pi_elim (ok_inhIntro (κ := κ) i nilD) hA) ha
    have h3 := prf (fam hP h2) h1
    simp only [ap_empty]; exact h3.symm
  | eq i j =>
    refine tr_congr fun A hA => tr_congr fun a ha => tr_congr fun C hC => tr_congr fun d hd => ?_
    have h1 : mem (ap (ap (C1 κ (.refl i)) A) a, kap (kap (ev (rzC (.refl i)) nil) A.2) a.2)
      (ap (ap (ap (C1 κ (.eq i)) A) a) a) := (Pi_elim (Pi_elim (ok_refl (κ := κ) i nilD) hA) ha :)
    exact ap6 hA ha hC hd ha h1
  | tt j =>
    refine tr_congr fun P hP => tr_congr fun a ha => tr_congr fun b hb => ?_
    have h1 : mem ttD.{u} boolS := mem_boolS.2 (Or.inl rfl)
    exact (ap4 hP ha hb h1).trans (if_pos rfl)
  | ff j =>
    refine tr_congr fun P hP => tr_congr fun a ha => tr_congr fun b hb => ?_
    have h1 : mem ffD.{u} boolS := mem_boolS.2 (Or.inr rfl)
    exact (ap4 hP ha hb h1).trans (if_neg ttD_ne)
  | zero j =>
    refine tr_congr fun P hP => tr_congr fun z hz => tr_congr fun s hs => ?_
    have h1 : mem (natD.{u} 0) natS := mem_natS.2 ⟨0, rfl⟩
    refine (ap4 hP hz hs h1).trans ?_
    show natR z s (natOf (natD 0)) = z.1
    rw [natOf_natD]; rfl
  | succ j =>
    refine tr_congr fun P hP => tr_congr fun z hz => tr_congr fun s hs => tr_congr fun x hx => ?_
    change mem x natS at hx
    have h0 := succ_val (κ := κ) hx
    have h1 : mem (ap (C1 κ .succ) x, kap (ev (rzC .succ) nil) x.2) natS := by
      rw [h0]; exact mem_natS.2 ⟨_, rfl⟩
    have h2 : ap (ap (ap (ap (C1 κ (.natRec j)) P) z) s) x = natR z s (natOf x) := ap4 hP hz hs hx
    refine (ap4 hP hz hs h1).trans ?_
    show natR z s (natOf (ap (C1 κ .succ) x, kap (ev (rzC .succ) nil) x.2)) =
      ap (ap s.1 x) (ap (ap (ap (ap (C1 κ (.natRec j)) P) z) s) x,
        kap (kap (kap (kap (ev (rzC (.natRec j)) nil) P.2) z.2) s.2) x.2)
    rw [h0, h2, natOf_natD]
    obtain ⟨n, rfl⟩ := mem_natS.1 hx
    rw [natOf_natD]
    simp only [rzC, ev_beta, ev_var, ev_app, scons]; rfl
  | sig i j =>
    refine tr_congr fun A hA => tr_congr fun B hB => tr_congr fun C hC => tr_congr fun f hf =>
      tr_congr fun a ha => tr_congr fun b hb => ?_
    have h1 : mem (ap (ap (ap (ap (C1 κ (.pair i)) A) B) a) b,
      kap (kap (kap (kap (ev (rzC (.pair i)) nil) A.2) B.2) a.2) b.2) (ap (ap (C1 κ (.sig i)) A) B) :=
      (Pi_elim (Pi_elim (Pi_elim (Pi_elim (ok_pair (κ := κ) i nilD) hA) hB) ha) hb :)
    refine (ap5 hA hB hC hf h1).trans ?_
    show sigR f _ = ap (ap f.1 a) b
    rw [← sigR_pair]
    exact congrArg _ (pair_val hA hB ha hb)
  | w i j =>
    have hi : i < N := (le_max_left _ _).trans hk
    refine tr_congr fun A hA => tr_congr fun B hB => tr_congr fun C hC => tr_congr fun s hs =>
      tr_congr fun a ha => tr_congr fun f hf => ?_
    change mem A (U κ (i + 1)) at hA
    change mem B (Pi A.1 fun _ => U κ (i + 1)) at hB
    change mem a A.1 at ha
    change mem f (Pi (ap B.1 a) fun _ => ap (ap (C1 κ (.W i)) A) B) at hf
    have h1 : mem (ap (ap (ap (ap (C1 κ (.sup i)) A) B) a) f,
      kap (kap (kap (kap (ev (rzC (.sup i)) nil) A.2) B.2) a.2) f.2) (ap (ap (C1 κ (.W i)) A) B) :=
      (Pi_elim (Pi_elim (Pi_elim (Pi_elim (ok_sup g i hi nilD) hA) hB) ha) hf :)
    have h2 : ∀ x, mem x (ap (ap (C1 κ (.W i)) A) B) →
      ap (ap (ap (ap (ap (C1 κ (.wRec i j)) A) B) C) s) x = wR (ap B.1) s x.1 :=
      fun x hx => ap5 hA hB hC hs hx
    refine (h2 _ h1).trans ?_
    show wR (ap B.1) s (ap (ap (ap (ap (C1 κ (.sup i)) A) B) a) f) = ap (ap (ap s.1 a) f)
      (tr (ap B.1 a) fun y => ap (ap (ap (ap (ap (C1 κ (.wRec i j)) A) B) C) s) (ap f.1 y, kap f.2 y.2), _)
    have h3 := congrArg Prod.fst (sup_val hA hB ha hf)
    have h4 : ap (ap (ap (ap (C1 κ (.sup i)) A) B) a) f = (supD a f).1 := h3
    rw [h4, wR_sup]
    congr 1
    refine Prod.ext (tr_congr fun y hy => (h2 _ (Pi_elim hf hy :)).symm) ?_
    simp only [rz, rzC, ev_beta, ev_var, ev_app, scons]; rfl

/-! ### Soundness -/

set_option maxHeartbeats 4000000 in
theorem sound {N : ℕ} (g : Good κ N) {Γ t t' A} (h : Der N Γ t t' A) : ∀ ρ : ℕ → D.{u}, Ctx κ Γ ρ →
    sem κ t ρ = sem κ t' ρ ∧ mem (sem κ t ρ) (vl κ A ρ) := by
  have key : ∀ {Γ t t' A}, Der N Γ t t' A → ∀ ρ : ℕ → D.{u}, vl κ t ρ = vl κ t' ρ → sem κ t ρ = sem κ t' ρ :=
    fun h ρ h' => Prod.ext h' (rz_der h _)
  induction h with
  | var h =>
    intro ρ hρ
    refine ⟨rfl, ?_⟩
    have := hρ _ _ h
    rw [vl, vG_ren]; exact this
  | sort hi => intro ρ _; exact ⟨rfl, U_mem g hi⟩
  | const k hk => intro ρ _; exact ⟨rfl, ok_const g k hk ρ⟩
  | @pi Γ A A' B B' i hi h1 h2 ih1 ih2 =>
    intro ρ hρ
    have e1 : vl κ A ρ = vl κ A' ρ := congrArg Prod.fst (ih1 ρ hρ).1
    have hA : sem κ A ρ = (vl κ A ρ, bot) := Prod.ext rfl (U_bot (ih1 ρ hρ).2)
    refine ⟨key (.pi hi h1 h2) ρ ?_, U_Pi g hi (hA ▸ (ih1 ρ hρ).2) fun a ha => ?_⟩
    · show Pi (vl κ A ρ) _ = Pi (vl κ A' ρ) _
      rw [← e1]
      exact Pi_congr fun a ha => congrArg Prod.fst (ih2 _ (Ctx_cons hρ ha)).1
    · have h3 := (ih2 _ (Ctx_cons hρ ha)).2
      have hB : sem κ B (scons a ρ) = (vl κ B (scons a ρ), bot) := Prod.ext rfl (U_bot h3)
      exact hB ▸ h3
  | @piProp Γ A A' B B' i h1 h2 ih1 ih2 =>
    intro ρ hρ
    have e1 : vl κ A ρ = vl κ A' ρ := congrArg Prod.fst (ih1 ρ hρ).1
    refine ⟨key (.piProp h1 h2) ρ ?_, U_Pi0 fun a ha => ?_⟩
    · show Pi (vl κ A ρ) _ = Pi (vl κ A' ρ) _
      rw [← e1]
      exact Pi_congr fun a ha => congrArg Prod.fst (ih2 _ (Ctx_cons hρ ha)).1
    · have h3 := (ih2 _ (Ctx_cons hρ ha)).2
      have hB : sem κ B (scons a ρ) = (vl κ B (scons a ρ), bot) := Prod.ext rfl (U_bot h3)
      exact hB ▸ h3
  | @lam Γ A A' t t' B i h1 h2 ih1 ih2 =>
    intro ρ hρ
    have e1 : vl κ A ρ = vl κ A' ρ := congrArg Prod.fst (ih1 ρ hρ).1
    refine ⟨key (.lam h1 h2) ρ ?_, Pi_intro fun a ha => ?_⟩
    · show tr (vl κ A ρ) _ = tr (vl κ A' ρ) _
      rw [← e1]
      exact tr_congr fun a ha => congrArg Prod.fst (ih2 _ (Ctx_cons hρ ha)).1
    · have h3 := (ih2 _ (Ctx_cons hρ ha)).2
      rw [rz_beta, ← rz_scons]
      exact h3
  | @app Γ A B f f' a a' h1 h2 ih1 ih2 =>
    intro ρ hρ
    have e1 : vl κ f ρ = vl κ f' ρ := congrArg Prod.fst (ih1 ρ hρ).1
    have e2 := (ih2 ρ hρ).1
    refine ⟨key (.app h1 h2) ρ ?_, ?_⟩
    · show ap (vl κ f ρ) (sem κ a ρ) = ap (vl κ f' ρ) (sem κ a' ρ)
      rw [e1, e2]
    · rw [vl_inst]
      have h3 : mem (sem κ f ρ) (Pi (vl κ A ρ) fun d => vl κ B (scons d ρ)) := (ih1 ρ hρ).2
      exact (Pi_elim h3 (ih2 ρ hρ).2 :)
  | @beta Γ A B t a i h1 h2 h3 ih1 ih2 ih3 =>
    intro ρ hρ
    have ha := (ih3 ρ hρ).2
    have e1 : vl κ (.app (.lam A t) a) ρ = vl κ (t.inst a) ρ := by
      rw [vl_inst]; exact ap_tr (a := sem κ a ρ) ha
    have e2 := key (.beta h1 h2 h3) ρ e1
    refine ⟨e2, ?_⟩
    rw [e2, vl_inst]
    have h4 := (ih2 _ (Ctx_cons hρ ha)).2
    have e3 : sem κ (t.inst a) ρ = sem κ t (scons (sem κ a ρ) ρ) := by
      refine Prod.ext (vl_inst t a ρ) ?_
      show rz _ _ = rz _ _
      rw [rz_inst, rz_scons]; rfl
    rw [e3]; exact h4
  | @eta Γ A B f h1 ih1 =>
    intro ρ hρ
    have h2 := (ih1 ρ hρ).2
    refine ⟨key (.eta h1) ρ ?_, h2⟩
    refine (mem_Pi.1 h2).1.trans ?_
    show tr _ _ = tr _ _
    refine tr_congr fun a ha => ?_
    show ap (vl κ f ρ) a = ap (vl κ (f.ren (· + 1)) (scons a ρ)) a
    rw [vl, vG_ren]; rfl
  | iota hi hk h1 ih1 =>
    intro ρ hρ
    exact ⟨key (.iota hi hk h1) ρ (iota_ok g hi hk ρ), (ih1 ρ hρ).2⟩
  | symm _ ih => intro ρ hρ; have := ih ρ hρ; exact ⟨this.1.symm, this.1 ▸ this.2⟩
  | trans _ _ ih1 ih2 => intro ρ hρ; exact ⟨(ih1 ρ hρ).1.trans (ih2 ρ hρ).1, (ih1 ρ hρ).2⟩
  | @conv Γ t u A B i _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 : vl κ A ρ = vl κ B ρ := congrArg Prod.fst (ih2 ρ hρ).1
    have h3 := (ih1 ρ hρ).2
    rw [e1] at h3
    exact ⟨(ih1 ρ hρ).1, h3⟩
  | cumul hi _ ih => intro ρ hρ; exact ⟨(ih ρ hρ).1, U_cumul g hi (ih ρ hρ).2⟩

/-! ### Choice holds and excluded middle fails -/

set_option maxHeartbeats 4000000 in
theorem AC_true {N : ℕ} (g : Good κ N) {l} (hl : l < N) (ρ : ℕ → D.{u}) :
    mem (∅, ev (.lam (.lam (.lam (.var 0)))) nil) (vl κ (AC l) ρ) := by
  refine Pi_intro0 fun I hI => Pi_intro0 fun X hX => Pi_intro0 fun h hh => ?_
  change mem I (U κ (l + 1)) at hI
  change mem X (Pi I.1 fun _ => U κ (l + 1)) at hX
  change mem h (Pi I.1 fun i => ap (C1 κ (.inh l)) (ap X.1 i, kap X.2 i.2)) at hh
  show mem _ (ap (C1 κ (.inh l)) (Pi I.1 fun i => ap X.1 i, bot))
  simp only [ev_beta, ev_var, scons]
  have h1 : mem (Pi I.1 fun i => ap X.1 i, bot) (U κ (l + 1)) := by
    refine U_Pi g (Nat.succ_le_of_lt hl) ?_ fun i hi => fam hX hi
    have : I = (I.1, bot) := Prod.ext rfl (U_bot hI)
    exact this ▸ hI
  rw [inh_eq h1, inhS, mem_ty]
  refine ⟨rfl, ?_⟩
  have h2 : ∀ i, mem i I.1 → ∃ x, mem (x, kap h.2 i.2) (ap X.1 i) := by
    intro i hi
    have h3 := Pi_elim hh hi
    have h5 : mem (ap X.1 i, kap X.2 i.2) (U κ (l + 1)) := (Pi_elim hX hi :)
    change mem (ap h.1 i, kap h.2 i.2) (ap (C1 κ (.inh l)) (ap X.1 i, kap X.2 i.2)) at h3
    rw [inh_eq h5, inhS, mem_ty] at h3
    obtain ⟨_, a, ha, h4⟩ := h3
    change kap h.2 i.2 = a.2 at h4
    exact ⟨a.1, by rw [h4]; exact ha⟩
  choose! x hx using h2
  exact ⟨(tr I.1 x, h.2), Pi_intro hx, rfl⟩

set_option maxHeartbeats 4000000 in
theorem LEM_false {ρ : ℕ → D.{u}} {d : D.{u}} (h : mem d (vl κ LEM ρ)) : False := by
  have key : ∀ P : Set K, kap d.2 bot ∈ {k | (∃ a, mem.{u} a (ty P) ∧ k = inlK a.2) ∨
      (∃ b, mem.{u} b (Pi (ty P) fun _ => ty ∅) ∧ k = inrK b.2)} := by
    intro P
    have h1 : mem (ty P, bot) (U κ 0) := ty_mem P
    have h2 : mem (Pi (ty P) fun _ => ty ∅, bot) (U κ 0) := U_Pi0 fun _ _ => ty_mem ∅
    have h3 : mem (ap d.1 (ty P, bot), kap d.2 bot)
      (ap (ap (C1 κ .or) (ty P, bot)) (Pi (ty P) fun _ => ty ∅, bot)) := (Pi_elim h h1 :)
    rw [or_eq h1 h2, orS, mem_ty] at h3
    exact h3.2
  have hne : ∀ p q, inlK p ≠ inrK q := by
    intro p q h
    have h1 : ∀ x y : K, kap x p = kap y q := by
      intro x y
      have h2 : kap (kap (inlK p) x) y = kap (kap (inrK q) x) y := by rw [h]
      simpa only [inlK, inrK, ev_beta, ev_var, ev_app, scons] using h2
    have h2 := h1 (ev (.lam (.var 1)) (scons bot nil)) (ev (.lam (.var 1)) (scons ⟨Set.univ, by simp⟩ nil))
    simp only [ev_beta, ev_var, scons] at h2
    have h3 : (0 : ℕ) ∈ bot.1 := by rw [h2]; exact Set.mem_univ _
    exact h3
  rcases key Set.univ with ⟨a, _, h1⟩ | ⟨b, hb, _⟩
  · rcases key ∅ with ⟨b, hb, _⟩ | ⟨b, _, h2⟩
    · exact (mem_ty.1 hb).2
    · exact hne _ _ (h1.symm.trans h2)
  · have h3 : mem ((∅, bot) : D.{u}) (ty Set.univ) := mem_ty.2 ⟨rfl, trivial⟩
    exact (mem_ty.1 (Pi_elim hb h3)).2

theorem unprovable {N : ℕ} (g : Good κ N) {l} (hl : l < N) : ¬ Provable N (imp (AC l) LEM) := by
  rintro ⟨t, h⟩
  have h1 := (sound g h nilD (fun n A h => by simp at h)).2
  have h2 := Pi_elim h1 (AC_true g hl nilD)
  exact LEM_false (κ := κ) (ρ := nilD) h2
end subst

/-- three inaccessible cardinals -/
theorem good3 : ∃ κ : ℕ → Cardinal.{3}, Good κ 3 := by
  refine ⟨fun n => match n with
    | 0 => Cardinal.univ.{0, 3}
    | 1 => Cardinal.univ.{1, 3}
    | _ => Cardinal.univ.{2, 3}, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact Cardinal.IsInaccessible.univ
    | 1 => exact Cardinal.IsInaccessible.univ
    | 2 => exact Cardinal.IsInaccessible.univ
  · have h1 : Cardinal.univ.{0, 3} < Cardinal.univ.{1, 3} := by
      have := Cardinal.lift_lt_univ'.{1, 3} Cardinal.univ.{0, 1}
      rwa [Cardinal.lift_univ] at this
    have h2 : Cardinal.univ.{1, 3} < Cardinal.univ.{2, 3} := by
      have := Cardinal.lift_lt_univ'.{2, 3} Cardinal.univ.{1, 2}
      rwa [Cardinal.lift_univ] at this
    intro i j hij hj
    have h3 : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h1.trans h2
    · exact h2

theorem final :
    (∀ (N : ℕ) (κ : ℕ → Cardinal.{u}), (∀ i < N, (κ i).IsInaccessible) →
      (∀ i j, i < j → j < N → κ i < κ j) → ∀ l < N, ¬ Provable N (imp (AC l) LEM)) ∧
    (∀ l < 3, ¬ Provable 3 (imp (AC l) LEM)) := by
  refine ⟨fun N κ h1 h2 l hl => unprovable ⟨h1, h2⟩ hl, fun l hl => ?_⟩
  obtain ⟨κ, h⟩ := good3
  exact unprovable h hl

end OMA.P

theorem OMA.solution : type_of% @OMA.S_mo_486335_c2.main := OMA.P.final
