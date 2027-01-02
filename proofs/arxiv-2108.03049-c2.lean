import OMAStatements.S_arxiv_2108_03049_c2
import Mathlib

/-!
Proof of arxiv-2108.03049-c2: the variety of rational Goedel algebras is Q-universal.
The question is from J. Gispert, Z. Hanikova, T. Moraschini, M. Stronkowski, arXiv 2108.03049. The argument is not
from the paper; it was worked out for this submission by an AI model (claude-opus-5-6).

Outline. Let M be a quasivariety in a finite language; its subquasivarieties K are coded by the families Del K of sets
of equations that fail under some assignment in some member of K. Fix an enumeration c of all equations in which each
equation occurs infinitely often. For a set N of natural numbers let AM N be the rational Goedel algebra of all tuples
indexed by N whose coordinate i lies in the chain of the rationals below the threshold r i, with 1 added, such that the
coordinates i and k, for i below k, agree below the height v (i+1); here v increases, r decreases and v is below r.
Finitely many equations in variables y 0, ..., y n describe the map to the tree of such tuples, and in AM N a tuple
satisfying them can hit the branch i only if i is in N and all branches j of N below i are hit as well (rigid). A
subquasivariety C of RGA is related to K when AM (preimage of X under c) is in C for all X in Del K and, conversely,
late hits in members of C come, up to finitely many equations, from members of Del K. The relation is closed under
joins (transferH, sat_transfer) and under meets (an ultrafilter argument, meet_core), it is functional and onto, hence
it is the graph of a homomorphism from a sublattice onto the lattice of subquasivarieties of M.
-/

namespace OMA.S_arxiv_2108_03049_c2

namespace QUProof

section generic
variable {τ : Signature}

/-- The equation `e` holds in `A` under `h`. -/
def Holds {τ : Signature} (A : Alg τ) (h : ℕ → A.carrier) (e : Term τ × Term τ) : Prop :=
  e.1.eval A h = e.2.eval A h

/-- The equations that fail in `A` under `h`. -/
def Fals {τ : Signature} (A : Alg τ) (h : ℕ → A.carrier) : Set (Term τ × Term τ) := {e | ¬ Holds A h e}

/-- The sets of equations that fail under some assignment in some member of `K`. -/
def Del {τ : Signature} (K : Quasivar τ) : Set (Set (Term τ × Term τ)) :=
  {X | ∃ A ∈ K.carrier, ∃ h : ℕ → A.carrier, X = Fals A h}

/-- Finite approximability of `X` by members of `D`. -/
def Closes {E : Type} (D : Set (Set E)) (X : Set E) : Prop :=
  ∀ e ∈ X, ∀ F : List E, ∃ V ∈ D, e ∈ V ∧ ∀ e' ∈ F, e' ∈ V → e' ∈ X

theorem closes_self {E : Type} {D : Set (Set E)} {X : Set E} (h : X ∈ D) : Closes D X :=
  fun _ he _ => ⟨X, h, he, fun _ _ h => h⟩

/-- Substitution in terms. -/
def subst {τ : Signature} (g : ℕ → Term τ) : Term τ → Term τ
  | .var n => g n
  | .app f ts => .app f fun i => subst g (ts i)

theorem subst_var (t : Term τ) : subst Term.var t = t := by
  induction t with
  | var n => rfl
  | app f ts ih => simp only [subst, ih]

theorem eval_subst (A : Alg τ) (k : ℕ → A.carrier) (g : ℕ → Term τ) (t : Term τ) :
    (subst g t).eval A k = t.eval A (fun n => (g n).eval A k) := by
  induction t with
  | var n => rfl
  | app f ts ih => simp only [subst, Term.eval, ih]

theorem eval_hom (A B : Alg τ) (φ : A.carrier → B.carrier)
    (hφ : ∀ f a, φ (A.op f a) = B.op f (fun i => φ (a i))) (h : ℕ → A.carrier) (t : Term τ) :
    φ (t.eval A h) = t.eval B (fun n => φ (h n)) := by
  induction t with
  | var n => rfl
  | app f ts ih => simp only [Term.eval, hφ, ih]

theorem canon (X : Set (Term τ × Term τ))
    (hX : ∀ e ∈ X, ∀ F : List (Term τ × Term τ), ∃ A : Alg τ, ∃ h : ℕ → A.carrier,
      e ∈ Fals A h ∧ ∀ e' ∈ F, e' ∈ Fals A h → e' ∈ X) :
    ∃ Q : Alg τ, ∃ h₀ : ℕ → Q.carrier, Fals Q h₀ = X ∧
      ∀ K : Quasivar τ, Closes (Del K) X → Q ∈ K.carrier := by
  classical
  have key : ∀ (P : List (Term τ × Term τ)) (e : Term τ × Term τ), (∀ p ∈ P, p ∉ X) →
      (∀ (A : Alg τ) (h : ℕ → A.carrier), (∀ p ∈ P, Holds A h p) → Holds A h e) → e ∉ X := by
    intro P e hP hI he
    obtain ⟨A, h, h1, h2⟩ := hX e he P
    exact h1 (hI A h fun p hp => by
      by_contra hc
      exact hP p hp (h2 p hp hc))
  let S : Setoid (Term τ) :=
    { r := fun s t => (s, t) ∉ X
      iseqv :=
        { refl := fun s => key [] _ (by simp) (fun A h _ => rfl)
          symm := fun {s t} h => key [(s, t)] _ (by simpa using h)
            (fun A k hk => by have := hk (s, t) (by simp); exact this.symm)
          trans := fun {s t u} h1 h2 => key [(s, t), (t, u)] _ (by simpa using ⟨h1, h2⟩)
            (fun A k hk => by
              have a1 := hk (s, t) (by simp)
              have a2 := hk (t, u) (by simp)
              exact Eq.trans a1 a2) } }
  let Q : Alg τ :=
    { carrier := Quotient S
      nonempty := ⟨Quotient.mk S (.var 0)⟩
      op := fun f a => Quotient.mk S (.app f fun i => (a i).out) }
  have hop : ∀ (f : τ.Op) (ts : Fin (τ.arity f) → Term τ),
      Q.op f (fun i => Quotient.mk S (ts i)) = Quotient.mk S (.app f ts) := by
    intro f ts
    apply Quotient.sound
    refine key (List.ofFn fun i => ((Quotient.mk S (ts i)).out, ts i)) _ ?_ ?_
    · intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact Quotient.mk_out (s := S) (ts i)
    · intro A h hh
      show Term.eval A h _ = Term.eval A h _
      simp only [Term.eval]
      congr 1
      funext i
      exact hh _ (by rw [List.mem_ofFn]; exact ⟨i, rfl⟩)
  have hev : ∀ (g : ℕ → Term τ) (t : Term τ),
      t.eval Q (fun n => Quotient.mk S (g n)) = Quotient.mk S (subst g t) := by
    intro g t
    induction t with
    | var n => rfl
    | app f ts ih =>
      simp only [Term.eval, subst]
      rw [← hop]
      congr 1
      funext i
      exact ih i
  refine ⟨Q, fun n => Quotient.mk S (.var n), ?_, ?_⟩
  · ext ⟨s, t⟩
    show ¬ (s.eval Q _ = t.eval Q _) ↔ _
    rw [hev Term.var s, hev Term.var t, subst_var, subst_var, Quotient.eq]
    exact not_not
  · intro K hK
    obtain ⟨Ax, hAx⟩ := K.axiomatized
    rw [hAx]
    intro q hq h hprem
    obtain ⟨g, rfl⟩ : ∃ g : ℕ → Term τ, h = fun n => Quotient.mk S (g n) :=
      ⟨fun n => (h n).out, funext fun n => ((h n).out_eq).symm⟩
    rw [hev, hev]
    apply Quotient.sound
    show (_, _) ∉ X
    intro hc
    obtain ⟨V, ⟨A, hA, k, rfl⟩, hV1, hV2⟩ := hK _ hc (q.prem.map fun e => (subst g e.1, subst g e.2))
    rw [hAx] at hA
    apply hV1
    show (subst g _).eval A k = (subst g _).eval A k
    rw [eval_subst, eval_subst]
    apply hA q hq
    intro e he
    by_contra hne
    have h1 := hV2 (subst g e.1, subst g e.2) (List.mem_map.2 ⟨e, he, rfl⟩) (by
      show ¬ ((subst g _).eval A k = (subst g _).eval A k)
      rw [eval_subst, eval_subst]; exact hne)
    have h2 := hprem e he
    rw [hev, hev, Quotient.eq] at h2
    exact h2 h1

theorem Del_closed (K : Quasivar τ) {X} (h : Closes (Del K) X) : X ∈ Del K := by
  obtain ⟨Q, h₀, h1, h2⟩ := canon X (fun e he F => by
    obtain ⟨V, ⟨A, _, k, rfl⟩, h1, h2⟩ := h e he F
    exact ⟨A, k, h1, h2⟩)
  exact ⟨Q, h2 K h, h₀, h1.symm⟩

theorem Del_inf (K₁ K₂ : Quasivar τ) {X} (h₁ : X ∈ Del K₁) (h₂ : X ∈ Del K₂) : X ∈ Del (K₁ ⊓ K₂) := by
  obtain ⟨Q, h₀, h1, h2⟩ := canon X (fun e he F => by
    obtain ⟨V, ⟨A, _, k, rfl⟩, h1, h2⟩ := closes_self h₁ e he F
    exact ⟨A, k, h1, h2⟩)
  exact ⟨Q, ⟨h2 K₁ (closes_self h₁), h2 K₂ (closes_self h₂)⟩, h₀, h1.symm⟩

theorem Del_mono {K₁ K₂ : Quasivar τ} (h : K₁ ≤ K₂) : Del K₁ ⊆ Del K₂ := by
  rintro X ⟨A, hA, k, rfl⟩
  exact ⟨A, h hA, k, rfl⟩

theorem Del_le {K₁ K₂ : Quasivar τ} (h : Del K₁ ⊆ Del K₂) : K₁ ≤ K₂ := by
  intro A hA
  obtain ⟨Ax, hAx⟩ := K₂.axiomatized
  show A ∈ K₂.carrier
  rw [hAx]
  intro q hq k hk
  obtain ⟨B, hB, k', e⟩ := h ⟨A, hA, k, rfl⟩
  rw [hAx] at hB
  have hiff : ∀ e, Holds A k e ↔ Holds B k' e := fun x => by
    have : x ∈ Fals A k ↔ x ∈ Fals B k' := by rw [e]
    exact not_iff_not.1 this
  exact (hiff q.concl).2 (hB q hq k' fun x hx => (hiff x).1 (hk x hx))

theorem Del_sup {K₁ K₂ : Quasivar τ} {X} (h : X ∈ Del (K₁ ⊔ K₂)) : Closes (Del K₁ ∪ Del K₂) X := by
  classical
  obtain ⟨A, hA, k, rfl⟩ := h
  intro e he F
  by_contra hc
  apply he
  refine hA ⟨F.filter (fun x => Holds A k x), e⟩ ?_ k ?_
  · intro B hB k' hk'
    by_contra hne
    apply hc
    refine ⟨Fals B k', ?_, hne, ?_⟩
    · exact hB.elim (fun h => .inl ⟨B, h, k', rfl⟩) (fun h => .inr ⟨B, h, k', rfl⟩)
    · intro x hx hxV hxA
      exact hxV (hk' x (by simp [hx, hxA]))
  · intro x hx
    have h2 := (List.mem_filter.1 hx).2
    exact (by simpa using h2 : Holds A k x)

/-- The shape of a well-founded tree coding terms. -/
def shape (τ : Signature) : ℕ ⊕ τ.Op → Type
  | .inl _ => Fin 0
  | .inr f => Fin (τ.arity f)

/-- Coding of terms by well-founded trees. -/
def code {τ : Signature} : Term τ → WType (shape τ)
  | .var n => ⟨.inl n, fun i => i.elim0⟩
  | .app f ts => ⟨.inr f, fun i => code (ts i)⟩

theorem code_inj : Function.Injective (code (τ := τ)) := by
  intro s
  induction s with
  | var n =>
    intro t h
    cases t with
    | var m => simp only [code, WType.mk.injEq, Sum.inl.injEq] at h; rw [h.1]
    | app f ts => simp [code] at h
  | app f ts ih =>
    intro t h
    cases t with
    | var m => simp [code] at h
    | app g us =>
      simp only [code, WType.mk.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h := eq_of_heq h
      congr 1
      funext i
      exact ih i (congrFun h i)

theorem term_countable [Finite τ.Op] : Countable (Term τ) := by
  have : Countable τ.Op := Finite.to_countable
  have : Encodable τ.Op := Encodable.ofCountable _
  have : ∀ a, Fintype (shape τ a) := fun a => by cases a <;> (simp only [shape]; infer_instance)
  have : ∀ a, Encodable (shape τ a) := fun a => by cases a <;> (simp only [shape]; infer_instance)
  exact code_inj.countable

theorem exists_colouring [Finite τ.Op] :
    ∃ c : ℕ → Term τ × Term τ, ∀ e N, ∃ j, N ≤ j ∧ c j = e := by
  have := term_countable (τ := τ)
  have : Nonempty (Term τ × Term τ) := ⟨(.var 0, .var 0)⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Term τ × Term τ)
  refine ⟨fun n => g n.unpair.1, fun e N => ?_⟩
  obtain ⟨a, rfl⟩ := hg e
  exact ⟨Nat.pair a N, Nat.right_le_pair a N, by simp⟩

theorem meet_core {E : Type} (c : ℕ → E) (D₁ D₂ D : Set (Set E))
    (hc₁ : ∀ X, Closes D₁ X → X ∈ D₁) (hc₂ : ∀ X, Closes D₂ X → X ∈ D₂)
    (hD : ∀ X, X ∈ D₁ → X ∈ D₂ → X ∈ D) (H : ℕ → Set ℕ)
    (h₁ : ∀ (F : List E) (γ : ℕ) (e : E), ∃ β, ∀ b, ∀ i ∈ H b, β ≤ i → c i = e →
      ∃ V ∈ D₁, e ∈ V ∧ ∀ e' ∈ F, e' ∈ V → ∃ j ∈ H b, γ ≤ j ∧ c j = e')
    (h₂ : ∀ (F : List E) (γ : ℕ) (e : E), ∃ β, ∀ b, ∀ i ∈ H b, β ≤ i → c i = e →
      ∃ V ∈ D₂, e ∈ V ∧ ∀ e' ∈ F, e' ∈ V → ∃ j ∈ H b, γ ≤ j ∧ c j = e')
    (e : E) (he : ∀ b, ∃ i ∈ H b, b ≤ i ∧ c i = e) (F : List E) (γ : ℕ) :
    ∃ b, ∃ V ∈ D, e ∈ V ∧ ∀ e' ∈ F, e' ∈ V → ∃ j ∈ H b, γ ≤ j ∧ c j = e' := by
  classical
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let X : Set E := {x | ∀ g, ∀ᶠ b in (U : Filter ℕ), ∃ j ∈ H b, g ≤ j ∧ c j = x}
  have hge : ∀ N, ∀ᶠ b in (U : Filter ℕ), N ≤ b := fun N => by
    have : (U : Filter ℕ) ≤ Filter.atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
    exact this (Filter.eventually_ge_atTop N)
  have heX : e ∈ X := fun g => by
    filter_upwards [hge g] with b hb
    obtain ⟨i, hi, h1, h2⟩ := he b
    exact ⟨i, hi, hb.trans h1, h2⟩
  have hbad : ∀ F : List E, ∃ g, ∀ᶠ b in (U : Filter ℕ), ∀ x ∈ F, x ∉ X → ∀ j ∈ H b, g ≤ j → c j ≠ x := by
    intro F
    induction F with
    | nil => exact ⟨0, by simp⟩
    | cons a F ih =>
      obtain ⟨g, hg⟩ := ih
      by_cases ha : a ∈ X
      · refine ⟨g, ?_⟩
        filter_upwards [hg] with b hb x hx hxX
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd ha hxX
        · exact hb x hx hxX
      · have ha' : ¬ ∀ g, ∀ᶠ b in (U : Filter ℕ), ∃ j ∈ H b, g ≤ j ∧ c j = a := ha
        push Not at ha'
        obtain ⟨g', hg'⟩ := ha'
        refine ⟨max g g', ?_⟩
        filter_upwards [hg, hg'] with b hb hb' x hx hxX j hj hjg hjx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hb' j hj ((le_max_right _ _).trans hjg) hjx
        · exact hb x hx hxX j hj ((le_max_left _ _).trans hjg) hjx
  have hcl : ∀ D' : Set (Set E), (∀ (F : List E) (γ : ℕ) (e : E), ∃ β, ∀ b, ∀ i ∈ H b, β ≤ i → c i = e →
      ∃ V ∈ D', e ∈ V ∧ ∀ e' ∈ F, e' ∈ V → ∃ j ∈ H b, γ ≤ j ∧ c j = e') → Closes D' X := by
    intro D' hD' x hx F'
    obtain ⟨g, hg⟩ := hbad F'
    obtain ⟨β, hβ⟩ := hD' F' g x
    obtain ⟨b, hb1, j, hj, hjβ, hjx⟩ := (hg.and (hx β)).exists
    obtain ⟨V, hV, hxV, hV'⟩ := hβ b j hj hjβ hjx
    refine ⟨V, hV, hxV, fun y hy hyV => ?_⟩
    by_contra hyX
    obtain ⟨k, hk, hkg, hky⟩ := hV' y hy hyV
    exact hb1 y hy hyX k hk hkg hky
  have hXD : X ∈ D := hD X (hc₁ X (hcl D₁ h₁)) (hc₂ X (hcl D₂ h₂))
  have hfin : ∀ᶠ b in (U : Filter ℕ), ∀ x ∈ {x | x ∈ F}, x ∈ X → ∃ j ∈ H b, γ ≤ j ∧ c j = x := by
    rw [Filter.eventually_all_finite (List.finite_toSet F)]
    intro x _
    by_cases hx : x ∈ X
    · filter_upwards [hx γ] with b hb _ using hb
    · exact Filter.Eventually.of_forall fun b h => absurd h hx
  obtain ⟨b, hb⟩ := hfin.exists
  exact ⟨b, X, hXD, heX, hb⟩

/-- Passing from a lattice relation to a sublattice and a homomorphism. -/
theorem hom_of_rel {L₁ L₂ : Type 1} [Lattice L₁] [Lattice L₂] (R : L₁ → L₂ → Prop)
    (hsup : ∀ a b x y, R a x → R b y → R (a ⊔ b) (x ⊔ y))
    (hinf : ∀ a b x y, R a x → R b y → R (a ⊓ b) (x ⊓ y))
    (hfun : ∀ a x y, R a x → R a y → x = y) (hsurj : ∀ x, ∃ a, R a x) :
    ∃ (S : Sublattice L₁) (f : LatticeHom S L₂), Function.Surjective f := by
  classical
  let S : Sublattice L₁ :=
    { carrier := {a | ∃ x, R a x}
      supClosed' := fun a ⟨x, hx⟩ b ⟨y, hy⟩ => ⟨_, hsup a b x y hx hy⟩
      infClosed' := fun a ⟨x, hx⟩ b ⟨y, hy⟩ => ⟨_, hinf a b x y hx hy⟩ }
  have hS : ∀ a : S, ∃ x, R a x := fun a => a.2
  choose f hf using hS
  refine ⟨S, { toFun := f
               map_sup' := fun a b => hfun _ _ _ (hf _) (hsup _ _ _ _ (hf a) (hf b))
               map_inf' := fun a b => hfun _ _ _ (hf _) (hinf _ _ _ _ (hf a) (hf b)) }, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hsurj x
  exact ⟨⟨a, x, ha⟩, hfun _ _ _ (hf _) ha⟩

end generic

section rational

/-- The increasing splitting heights. -/
def v (i : ℕ) : ℚ := 1 / 2 - 1 / ((i : ℚ) + 4)
/-- The decreasing thresholds. -/
def r (i : ℕ) : ℚ := 1 / 2 + 1 / ((i : ℚ) + 4)

theorem v_lt {i j : ℕ} (h : i < j) : v i < v j := by
  have h1 : (i : ℚ) < j := by exact_mod_cast h
  have : 1 / ((j : ℚ) + 4) < 1 / ((i : ℚ) + 4) := by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
  unfold v; linarith
theorem r_lt {i j : ℕ} (h : i < j) : r j < r i := by
  have h1 : (i : ℚ) < j := by exact_mod_cast h
  have : 1 / ((j : ℚ) + 4) < 1 / ((i : ℚ) + 4) := by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
  unfold r; linarith
theorem v_le {i j : ℕ} (h : i ≤ j) : v i ≤ v j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (v_lt h).le
theorem r_le {i j : ℕ} (h : i ≤ j) : r j ≤ r i := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (r_lt h).le
theorem quarter (i : ℕ) : 0 < 1 / ((i : ℚ) + 4) ∧ 1 / ((i : ℚ) + 4) ≤ 1 / 4 := by
  constructor
  · positivity
  · have : (0 : ℚ) ≤ i := by positivity
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
theorem v_lt_r (i j : ℕ) : v i < r j := by
  have h1 := quarter i; have h2 := quarter j; unfold v r; linarith
theorem v_nonneg (i : ℕ) : 0 ≤ v i := by
  have h1 := quarter i; unfold v; linarith
theorem r_lt_one (i : ℕ) : r i < 1 := by
  have h1 := quarter i; unfold r; linarith
theorem v_lt_one (i : ℕ) : v i < 1 := (v_lt_r i i).trans (r_lt_one i)
theorem r_nonneg (i : ℕ) : 0 ≤ r i := (v_nonneg i).trans (v_lt_r i i).le

/-- Goedel implication on rationals. -/
def gimp (a b : ℚ) : ℚ := if a ≤ b then 1 else b

/-- Truncation at a threshold. -/
def tr (ρ a : ℚ) : ℚ := if a < ρ then a else 1

theorem gimp_compat {a b a' b' s : ℚ} (ha : min a s = min a' s) (hb : min b s = min b' s) (hs : s ≤ 1) :
    min (gimp a b) s = min (gimp a' b') s := by
  unfold gimp
  simp only [min_def] at *
  split_ifs at * <;> linarith

theorem tr_gimp {a b ρ : ℚ} (ha : a ≤ 1) (hρ : ρ ≤ 1) : tr ρ (gimp a b) = gimp (tr ρ a) (tr ρ b) := by
  unfold gimp tr
  split_ifs <;> first | rfl | (exfalso; linarith) | linarith
theorem tr_min {a b ρ : ℚ} (ha : a ≤ 1) (hb : b ≤ 1) : tr ρ (min a b) = min (tr ρ a) (tr ρ b) := by
  unfold tr
  simp only [min_def]
  split_ifs <;> first | rfl | (exfalso; linarith) | linarith
theorem tr_max {a b ρ : ℚ} (ha : a ≤ 1) (hb : b ≤ 1) : tr ρ (max a b) = max (tr ρ a) (tr ρ b) := by
  unfold tr
  simp only [max_def]
  split_ifs <;> first | rfl | (exfalso; linarith) | linarith
theorem tr_min_low {a s ρ : ℚ} (hs : s < ρ) (hρ : ρ ≤ 1) : min (tr ρ a) s = min a s := by
  unfold tr
  simp only [min_def]
  split_ifs <;> linarith

/-- The universe of the algebra of the index set `M`. -/
def AC (M : Set ℕ) : Set (ℕ → ℚ) :=
  {x | (∀ i ∈ M, 0 ≤ x i ∧ (x i < r i ∨ x i = 1)) ∧ (∀ i ∉ M, x i = 1) ∧
    ∀ i ∈ M, ∀ k ∈ M, i < k → min (x i) (v (i + 1)) = min (x k) (v (i + 1))}

/-- The coordinates of an element. -/
abbrev co {M : Set ℕ} (x : AC M) (i : ℕ) : ℚ := x.1 i

theorem AC_bd {M : Set ℕ} (x : AC M) (i : ℕ) : 0 ≤ x.1 i ∧ x.1 i ≤ 1 := by
  by_cases h : i ∈ M
  · have h1 := x.2.1 i h
    have h2 := r_lt_one i
    exact ⟨h1.1, by rcases h1.2 with h | h <;> linarith⟩
  · have := x.2.2.1 i h
    rw [this]; norm_num

/-- Meet. -/
def aMin {M : Set ℕ} (x y : AC M) : AC M := ⟨fun i => min (x.1 i) (y.1 i), by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi k hk hik => ?_⟩
  · have h1 := x.2.1 i hi; have h2 := y.2.1 i hi
    rcases min_choice (x.1 i) (y.1 i) with h | h <;> simp only [h] <;> assumption
  · simp only [x.2.2.1 i hi, y.2.2.1 i hi, min_self]
  · have h1 := x.2.2.2 i hi k hk hik; have h2 := y.2.2.2 i hi k hk hik
    show min (min _ _) _ = min (min _ _) _
    have e : ∀ a b s : ℚ, min (min a b) s = min (min a s) (min b s) := fun a b s => by
      simp only [min_def]; split_ifs <;> linarith
    rw [e, h1, h2, ← e]⟩

/-- Join. -/
def aMax {M : Set ℕ} (x y : AC M) : AC M := ⟨fun i => max (x.1 i) (y.1 i), by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi k hk hik => ?_⟩
  · have h1 := x.2.1 i hi; have h2 := y.2.1 i hi
    rcases max_choice (x.1 i) (y.1 i) with h | h <;> simp only [h] <;> assumption
  · simp only [x.2.2.1 i hi, y.2.2.1 i hi, max_self]
  · have h1 := x.2.2.2 i hi k hk hik; have h2 := y.2.2.2 i hi k hk hik
    show min (max _ _) _ = min (max _ _) _
    rw [min_comm, min_comm (max _ _), min_max_distrib_left, min_max_distrib_left, min_comm _ (x.1 i), h1,
      min_comm _ (y.1 i), h2, min_comm _ (x.1 k), min_comm _ (y.1 k)]⟩

/-- Implication. -/
def aImp {M : Set ℕ} (x y : AC M) : AC M := ⟨fun i => gimp (x.1 i) (y.1 i), by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi k hk hik => ?_⟩
  · have h2 := y.2.1 i hi
    show 0 ≤ gimp _ _ ∧ (gimp _ _ < _ ∨ gimp _ _ = _)
    unfold gimp
    split_ifs
    · norm_num
    · exact h2
  · simp only [x.2.2.1 i hi, y.2.2.1 i hi, gimp, le_refl, if_true]
  · exact gimp_compat (x.2.2.2 i hi k hk hik) (y.2.2.2 i hi k hk hik) (v_lt_one _).le⟩

open Classical in
/-- Constants. -/
noncomputable def aCst (M : Set ℕ) (q : Set.Icc (0 : ℚ) 1) : AC M :=
  ⟨fun i => if i ∈ M ∧ q.1 < r i then q.1 else 1, by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi k hk hik => ?_⟩
  · beta_reduce
    split_ifs with h
    · exact ⟨q.2.1, .inl h.2⟩
    · norm_num
  · simp [hi]
  · have h1 := v_lt_r (i + 1) i; have h2 := v_lt_r (i + 1) k; have h3 := v_lt_one (i + 1)
    beta_reduce
    simp only [hi, hk, true_and]
    simp only [min_def]
    split_ifs <;> linarith⟩

/-- The rational Goedel algebra of the index set `M`. -/
noncomputable def AM (M : Set ℕ) : Alg rgSig where
  carrier := AC M
  nonempty := ⟨aCst M 0⟩
  op
    | .meet => fun (a : Fin 2 → AC M) => aMin (a 0) (a 1)
    | .mul => fun (a : Fin 2 → AC M) => aMin (a 0) (a 1)
    | .join => fun (a : Fin 2 → AC M) => aMax (a 0) (a 1)
    | .imp => fun (a : Fin 2 → AC M) => aImp (a 0) (a 1)
    | .zero => fun _ => aCst M 0
    | .one => fun _ => aCst M 1
    | .const q => fun _ => aCst M q

/-- Evaluation with values in `AC M`. -/
noncomputable def ev {M : Set ℕ} (h : ℕ → AC M) (t : Term rgSig) : AC M := t.eval (AM M) h

theorem ev_meet {M} (h : ℕ → AC M) (s t) : ev h (tmeet s t) = aMin (ev h s) (ev h t) := rfl
theorem ev_mul {M} (h : ℕ → AC M) (s t) : ev h (tmul s t) = aMin (ev h s) (ev h t) := rfl
theorem ev_join {M} (h : ℕ → AC M) (s t) : ev h (tjoin s t) = aMax (ev h s) (ev h t) := rfl
theorem ev_imp {M} (h : ℕ → AC M) (s t) : ev h (timp s t) = aImp (ev h s) (ev h t) := rfl
theorem ev_zero {M} (h : ℕ → AC M) : ev h tzero = aCst M 0 := rfl
theorem ev_one {M} (h : ℕ → AC M) : ev h tone = aCst M 1 := rfl
theorem ev_const {M} (h : ℕ → AC M) (q) : ev h (tconst q) = aCst M q := rfl
theorem ev_var {M} (h : ℕ → AC M) (n) : ev h (Term.var n) = h n := rfl

theorem co_min {M} (x y : AC M) (i) : (aMin x y).1 i = min (x.1 i) (y.1 i) := rfl
theorem co_max {M} (x y : AC M) (i) : (aMax x y).1 i = max (x.1 i) (y.1 i) := rfl
theorem co_imp {M} (x y : AC M) (i) : (aImp x y).1 i = gimp (x.1 i) (y.1 i) := rfl
open Classical in
theorem co_cst {M} (q) (i) : (aCst M q).1 i = if i ∈ M ∧ q.1 < r i then q.1 else 1 := rfl
theorem co_one {M} (i) : (aCst M 1).1 i = 1 := by
  rw [co_cst]; split_ifs <;> rfl

theorem AM_mem (M : Set ℕ) : AM M ∈ RGA.carrier := by
  intro q hq (h : ℕ → AC M) hprem
  replace hprem : ∀ e ∈ q.prem, ev h e.1 = ev h e.2 := hprem
  show ev h q.concl.1 = ev h q.concl.2
  have hb : ∀ n i, 0 ≤ (h n).1 i ∧ (h n).1 i ≤ 1 := fun n i => AC_bd (h n) i
  cases hq <;>
    simp only [tle, ev_meet, ev_mul, ev_join, ev_imp, ev_zero, ev_one, ev_const, ev_var, List.mem_singleton,
      forall_eq] at hprem ⊢ <;> refine Subtype.ext (funext fun i => ?_) <;>
    (try simp only [co_min, co_max, co_imp, co_one])
  case meet_comm => exact min_comm _ _
  case join_comm => exact max_comm _ _
  case meet_assoc => exact min_assoc _ _ _
  case join_assoc => exact max_assoc _ _ _
  case meet_join => exact min_eq_left (le_max_left _ _)
  case join_meet => exact max_eq_left (min_le_left _ _)
  case zero_le =>
    by_cases hi : i ∈ M
    · rw [co_cst]
      have h1 : (0 : ℚ) < r i := (v_nonneg i).trans_lt (v_lt_r i i)
      rw [if_pos ⟨hi, h1⟩]
      exact min_eq_left (hb 0 i).1
    · rw [(aCst M 0).2.2.1 i hi, (h 0).2.2.1 i hi, min_self]
  case le_one => exact min_eq_left (hb 0 i).2
  case mul_comm => exact min_comm _ _
  case mul_assoc => exact min_assoc _ _ _
  case mul_one => exact min_eq_left (hb 0 i).2
  case residuation =>
    have h0 := congrFun (congrArg Subtype.val hprem) i
    simp only [co_min] at h0
    have := (hb 0 i).2
    unfold gimp
    split_ifs with h1
    · exact min_eq_left this
    · rw [min_eq_left_iff] at h0 ⊢
      rcases min_le_iff.1 h0 with h2 | h2
      · exact h2
      · exact absurd h2 h1
  case residuation' =>
    have h0 := congrFun (congrArg Subtype.val hprem) i
    simp only [co_min, co_imp] at h0
    unfold gimp at h0
    rw [min_eq_left_iff] at h0 ⊢
    split_ifs at h0 with h1
    · exact (min_le_right _ _).trans h1
    · exact (min_le_left _ _).trans h0
  case prelinear =>
    have h0 := hb 0 i; have h1 := hb 1 i
    unfold gimp
    rcases le_total ((h 0).1 i) ((h 1).1 i) with h2 | h2
    · rw [if_pos h2]; apply max_eq_left; split_ifs <;> [exact le_rfl; exact h0.2]
    · rw [if_pos h2]; apply max_eq_right; split_ifs <;> [exact le_rfl; exact h1.2]
  case divisible =>
    have h0 := hb 0 i; have h1 := hb 1 i
    unfold gimp
    split_ifs with h2
    · rw [min_eq_left h2, min_eq_left h0.2]
    · rfl
  case idempotent => exact min_self _
  case const_mul p q =>
    have h2 := r_lt_one i
    have hp := p.2.2; have hq := q.2.2
    have hc : ((min p q : Set.Icc (0 : ℚ) 1) : ℚ) = min p.1 q.1 := by
      rcases le_total p q with h | h
      · rw [min_eq_left h, min_eq_left (show p.1 ≤ q.1 from h)]
      · rw [min_eq_right h, min_eq_right (show q.1 ≤ p.1 from h)]
    simp only [co_cst]
    generalize (min p q : Set.Icc (0 : ℚ) 1) = m at hc ⊢
    by_cases hi : i ∈ M
    · simp only [hi, true_and]
      simp only [min_def] at hc ⊢
      split_ifs at hc ⊢ <;> linarith
    · simp [hi]
  case const_imp p q =>
    have h2 := r_lt_one i
    have hp := p.2.2; have hq := q.2.2
    have hc : ((ratImp p q : Set.Icc (0 : ℚ) 1) : ℚ) = gimp p.1 q.1 := by
      unfold ratImp gimp
      by_cases h : p ≤ q
      · rw [if_pos h, if_pos (show p.1 ≤ q.1 from h)]; rfl
      · rw [if_neg h, if_neg (show ¬ p.1 ≤ q.1 from h)]
    simp only [co_cst]
    generalize (ratImp p q : Set.Icc (0 : ℚ) 1) = m at hc ⊢
    by_cases hi : i ∈ M
    · simp only [hi, true_and]
      simp only [gimp] at hc ⊢
      split_ifs at hc ⊢ <;> linarith
    · simp [hi, gimp]

open Classical in
/-- Extension of a tuple beyond the coordinate `i` by truncation. -/
noncomputable def ext (M M' : Set ℕ) (i : ℕ) (hi : i ∈ M) (hM : ∀ k ∈ M', k ≤ i → k ∈ M) (x : AC M) : AC M' :=
  ⟨fun k => if k ∈ M' then (if k ≤ i then x.1 k else tr (r k) (x.1 i)) else 1, by
  have hb := AC_bd x i
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl hkl => ?_⟩
  · simp only [hk, if_true]
    split_ifs with h
    · exact x.2.1 k (hM k hk h)
    · unfold tr
      split_ifs with h'
      · exact ⟨hb.1, .inl h'⟩
      · norm_num
  · simp [hk]
  · simp only [hk, hl, if_true]
    have e1 := tr_min_low (a := x.1 i) (v_lt_r (k + 1) k) (r_lt_one k).le
    have e2 := tr_min_low (a := x.1 i) (v_lt_r (k + 1) l) (r_lt_one l).le
    by_cases h1 : l ≤ i
    · have h2 : k ≤ i := hkl.le.trans h1
      rw [if_pos h1, if_pos h2]
      exact x.2.2.2 k (hM k hk h2) l (hM l hl h1) hkl
    · rw [if_neg h1, e2]
      by_cases h2 : k ≤ i
      · rw [if_pos h2]
        rcases h2.eq_or_lt with rfl | h3
        · rfl
        · exact x.2.2.2 k (hM k hk h2) i hi h3
      · rw [if_neg h2, e1]⟩

theorem ext_at (M M' : Set ℕ) (i : ℕ) (hi : i ∈ M) (hi' : i ∈ M') (hM : ∀ k ∈ M', k ≤ i → k ∈ M) (x : AC M) :
    (ext M M' i hi hM x).1 i = x.1 i := by
  simp [ext, hi']

open Classical in
theorem ext_hom (M M' : Set ℕ) (i : ℕ) (hi : i ∈ M) (hM : ∀ k ∈ M', k ≤ i → k ∈ M) (f : rgSig.Op)
    (a : Fin (rgSig.arity f) → (AM M).carrier) :
    ext M M' i hi hM ((AM M).op f a) = (AM M').op f (fun j => ext M M' i hi hM (a j)) := by
  have hcst : ∀ q, ext M M' i hi hM (aCst M q) = aCst M' q := by
    intro q
    refine Subtype.ext (funext fun k => ?_)
    show (if k ∈ M' then (if k ≤ i then _ else _) else _) = _
    rw [co_cst, co_cst, co_cst]
    by_cases hk : k ∈ M'
    · simp only [hk, hi, true_and, if_true]
      by_cases h1 : k ≤ i
      · simp only [h1, hM k hk h1, true_and, if_true]
      · have h2 := r_lt (not_le.1 h1)
        have h3 := r_lt_one k
        simp only [h1, if_false]
        unfold tr
        split_ifs <;> first | rfl | (exfalso; linarith)
    · simp [hk]
  cases f with
  | zero => exact hcst 0
  | one => exact hcst 1
  | const q => exact hcst q
  | meet =>
    refine Subtype.ext (funext fun k => ?_)
    show (if k ∈ M' then (if k ≤ i then min _ _ else tr _ (min _ _)) else _) =
      min (if k ∈ M' then (if k ≤ i then _ else _) else _) (if k ∈ M' then (if k ≤ i then _ else _) else _)
    split_ifs
    · rfl
    · exact tr_min (AC_bd _ i).2 (AC_bd _ i).2
    · simp
  | mul =>
    refine Subtype.ext (funext fun k => ?_)
    show (if k ∈ M' then (if k ≤ i then min _ _ else tr _ (min _ _)) else _) =
      min (if k ∈ M' then (if k ≤ i then _ else _) else _) (if k ∈ M' then (if k ≤ i then _ else _) else _)
    split_ifs
    · rfl
    · exact tr_min (AC_bd _ i).2 (AC_bd _ i).2
    · simp
  | join =>
    refine Subtype.ext (funext fun k => ?_)
    show (if k ∈ M' then (if k ≤ i then max _ _ else tr _ (max _ _)) else _) =
      max (if k ∈ M' then (if k ≤ i then _ else _) else _) (if k ∈ M' then (if k ≤ i then _ else _) else _)
    split_ifs
    · rfl
    · exact tr_max (AC_bd _ i).2 (AC_bd _ i).2
    · simp
  | imp =>
    refine Subtype.ext (funext fun k => ?_)
    show (if k ∈ M' then (if k ≤ i then gimp _ _ else tr _ (gimp _ _)) else _) =
      gimp (if k ∈ M' then (if k ≤ i then _ else _) else _) (if k ∈ M' then (if k ≤ i then _ else _) else _)
    split_ifs
    · rfl
    · exact tr_gimp (AC_bd _ i).2 (r_lt_one k).le
    · simp [gimp]

/-- A quasiequation valid in `AM M'` transfers, at the coordinate `i`, to `AM M`. -/
theorem sat_transfer {M M' : Set ℕ} {q : QuasiEq rgSig} (hq : (AM M').Sat q) (x : ℕ → AC M)
    (hx : ∀ e ∈ q.prem, Holds (AM M) x e) (i : ℕ) (hi : i ∈ M) (hi' : i ∈ M') (hM : ∀ k ∈ M', k ≤ i → k ∈ M) :
    (ev x q.concl.1).1 i = (ev x q.concl.2).1 i := by
  have hev := fun t => eval_hom (AM M) (AM M') (ext M M' i hi hM) (ext_hom M M' i hi hM) x t
  have h := hq (fun n => ext M M' i hi hM (x n)) (fun e he => by
    rw [← hev, ← hev]
    exact congrArg _ (hx e he))
  rw [← hev, ← hev] at h
  have h' := congrFun (congrArg Subtype.val h) i
  have e1 := ext_at M M' i hi hi' hM (ev x q.concl.1)
  have e2 := ext_at M M' i hi hi' hM (ev x q.concl.2)
  exact e1.symm.trans (h'.trans e2)

end rational

section final

/-- The thresholds as elements of the unit interval. -/
def R (i : ℕ) : Set.Icc (0 : ℚ) 1 := ⟨r i, r_nonneg i, (r_lt_one i).le⟩
/-- The heights as elements of the unit interval. -/
def W (i : ℕ) : Set.Icc (0 : ℚ) 1 := ⟨v i, v_nonneg i, (v_lt_one i).le⟩
/-- The term detecting the branch `i`. -/
def eT (i : ℕ) : Term rgSig := tjoin (.var i) (tconst (R (i + 1)))
/-- First family of equations. -/
def good2 (i k : ℕ) : Term rgSig × Term rgSig := (tjoin (timp (.var i) (tconst (W i))) (eT k), tone)
/-- Second family of equations. -/
def good4 (i : ℕ) : Term rgSig × Term rgSig := (tjoin (.var i) (tconst (R i)), tone)
/-- The equation whose failure means that the branch `i` is hit. -/
def hit (i : ℕ) : Term rgSig × Term rgSig := (eT i, tone)

/-- The defining relations up to `n`. -/
structure Good (T : Alg rgSig) (y : ℕ → T.carrier) (n : ℕ) : Prop where
  two : ∀ k ≤ n, ∀ i ≤ k, Holds T y (good2 i k)
  four : ∀ i ≤ n, Holds T y (good4 i)

/-- The branches that are hit. -/
def HH (T : Alg rgSig) (y : ℕ → T.carrier) (n : ℕ) : Set ℕ := {i | i ≤ n ∧ ¬ Holds T y (hit i)}

theorem holds_one {M : Set ℕ} (h : ℕ → AC M) (t : Term rgSig) :
    Holds (AM M) h (t, tone) ↔ ∀ l, (ev h t).1 l = 1 := by
  show ev h t = aCst M 1 ↔ _
  constructor
  · intro e l
    rw [e, co_one]
  · intro e
    exact Subtype.ext (funext fun l => by rw [e l, co_one])

theorem holds_hit {M : Set ℕ} (h : ℕ → AC M) (i : ℕ) :
    Holds (AM M) h (hit i) ↔ ∀ l, max ((h i).1 l) ((aCst M (R (i + 1))).1 l) = 1 := holds_one h _
theorem holds_four {M : Set ℕ} (h : ℕ → AC M) (i : ℕ) :
    Holds (AM M) h (good4 i) ↔ ∀ l, max ((h i).1 l) ((aCst M (R i)).1 l) = 1 := holds_one h _
theorem holds_two {M : Set ℕ} (h : ℕ → AC M) (i k : ℕ) :
    Holds (AM M) h (good2 i k) ↔ ∀ l, max (gimp ((h i).1 l) ((aCst M (W i)).1 l))
      (max ((h k).1 l) ((aCst M (R (k + 1))).1 l)) = 1 := holds_one h _

theorem rigid {M : Set ℕ} (h : ℕ → AC M) {n : ℕ} (hg : Good (AM M) h n) {i : ℕ} (hi : i ∈ HH (AM M) h n) :
    i ∈ M ∧ ∀ j ∈ M, j ≤ i → j ∈ HH (AM M) h n := by
  obtain ⟨hin, hne⟩ := hi
  have hne0 := hne
  rw [holds_hit] at hne
  push Not at hne
  obtain ⟨l, hl⟩ := hne
  have hc : (aCst M (R (i + 1))).1 l ≠ 1 := fun hc => hl (by rw [hc]; exact max_eq_right (AC_bd (h i) l).2)
  have hy : (h i).1 l ≠ 1 := fun hy => hl (by rw [hy]; exact max_eq_left (AC_bd _ l).2)
  rw [co_cst] at hc
  have hcond : l ∈ M ∧ r (i + 1) < r l := by
    by_contra hcon
    exact hc (if_neg hcon)
  have hli : l ≤ i := by
    by_contra hcon
    have := r_le (show i + 1 ≤ l by omega)
    linarith [hcond.2]
  have hil : l = i := by
    by_contra hcon
    have hlt := r_lt (show l < i by omega)
    have h4 := (holds_four h i).1 (hg.four i hin) l
    rw [co_cst, if_pos ⟨hcond.1, hlt⟩] at h4
    have h5 := r_lt_one i
    rcases max_choice ((h i).1 l) (R i).1 with e | e
    · exact hy (e.symm.trans h4)
    · have e' : (R i).1 = 1 := e.symm.trans h4
      have : r i = 1 := e'
      linarith
  subst hil
  refine ⟨hcond.1, fun j hj hjl => ?_⟩
  rcases hjl.eq_or_lt with rfl | hlt
  · exact ⟨hin, hne0⟩
  have h2 := (holds_two h j l).1 (hg.two l hin j hjl) l
  have h3 : gimp ((h j).1 l) ((aCst M (W j)).1 l) = 1 := by
    rcases max_choice (gimp ((h j).1 l) ((aCst M (W j)).1 l)) (max ((h l).1 l) ((aCst M (R (l + 1))).1 l)) with e | e
    · exact e.symm.trans h2
    · exact absurd (e.symm.trans h2) hl
  rw [co_cst, if_pos ⟨hcond.1, v_lt_r j l⟩] at h3
  have h4 : (h j).1 l ≤ v j := by
    by_contra hcon
    have hcon' : ¬ (h j).1 l ≤ (W j).1 := hcon
    unfold gimp at h3
    rw [if_neg hcon'] at h3
    have : v j = 1 := h3
    linarith [v_lt_one j]
  have h5 := (h j).2.2.2 j hj l hcond.1 hlt
  have h6 := v_lt (show j < j + 1 by omega)
  have h7 : (h j).1 j ≤ v j := by
    simp only [min_def] at h5
    split_ifs at h5 <;> linarith
  refine ⟨hjl.trans hin, fun hh => ?_⟩
  have h8 := (holds_hit h j).1 hh j
  rw [co_cst, if_pos ⟨hj, r_lt (show j < j + 1 by omega)⟩] at h8
  have h9 : max ((h j).1 j) (R (j + 1)).1 < 1 :=
    max_lt (h7.trans_lt (v_lt_one j)) (r_lt_one (j + 1))
  exact absurd h8 h9.ne

open Classical in
/-- The canonical tuple of generators. -/
noncomputable def yy (M : Set ℕ) (i : ℕ) : AC M := ⟨fun l => if l ∈ M ∧ i ≤ l then v i else 1, by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl k hk hlk => ?_⟩
  · beta_reduce
    split_ifs
    · exact ⟨v_nonneg i, .inl (v_lt_r i l)⟩
    · norm_num
  · simp [hl]
  · beta_reduce
    simp only [hl, hk, true_and]
    by_cases h1 : i ≤ l
    · rw [if_pos h1, if_pos (h1.trans hlk.le)]
    · rw [if_neg h1]
      by_cases h2 : i ≤ k
      · rw [if_pos h2, min_eq_right (v_lt_one _).le, min_eq_right (v_le (by omega))]
      · rw [if_neg h2]⟩

open Classical in
theorem yy_at (M : Set ℕ) (i l : ℕ) : (yy M i).1 l = if l ∈ M ∧ i ≤ l then v i else 1 := rfl

theorem yy_good (M : Set ℕ) (n : ℕ) : Good (AM M) (yy M) n := by
  refine ⟨fun k _ i hik => (holds_two _ i k).2 fun l => ?_, fun i _ => (holds_four _ i).2 fun l => ?_⟩
  · have hb : max ((yy M k).1 l) ((aCst M (R (k + 1))).1 l) ≤ 1 := max_le (AC_bd _ l).2 (AC_bd _ l).2
    by_cases h1 : l ∈ M ∧ i ≤ l
    · have : gimp ((yy M i).1 l) ((aCst M (W i)).1 l) = 1 := by
        rw [yy_at, if_pos h1, co_cst, if_pos ⟨h1.1, v_lt_r i l⟩]
        exact if_pos le_rfl
      rw [this]; exact max_eq_left hb
    · have h2 : (yy M k).1 l = 1 := by
        rw [yy_at, if_neg]; exact fun h => h1 ⟨h.1, hik.trans h.2⟩
      have h3 : max ((yy M k).1 l) ((aCst M (R (k + 1))).1 l) = 1 := by
        rw [h2]; exact max_eq_left (AC_bd _ l).2
      rw [h3]
      apply max_eq_right
      unfold gimp
      split_ifs
      · exact le_rfl
      · exact (AC_bd _ l).2
  · by_cases h1 : l ∈ M ∧ i ≤ l
    · have : (aCst M (R i)).1 l = 1 := by
        rw [co_cst, if_neg]
        rintro ⟨_, h⟩
        have h' : r i < r l := h
        linarith [r_le h1.2]
      rw [this]; exact max_eq_right (AC_bd _ l).2
    · rw [yy_at, if_neg h1]; exact max_eq_left (AC_bd _ l).2

theorem yy_hit {M : Set ℕ} {i n : ℕ} (hi : i ∈ M) (hn : i ≤ n) : i ∈ HH (AM M) (yy M) n := by
  refine ⟨hn, fun hh => ?_⟩
  have h8 := (holds_hit (yy M) i).1 hh i
  rw [yy_at, if_pos ⟨hi, le_rfl⟩, co_cst, if_pos ⟨hi, r_lt (show i < i + 1 by omega)⟩] at h8
  have h9 : max (v i) (R (i + 1)).1 < 1 := max_lt (v_lt_one i) (r_lt_one (i + 1))
  exact absurd h8 h9.ne

theorem transferH (G : Set (Alg rgSig)) (T : Alg rgSig)
    (hT : ∀ q : QuasiEq rgSig, (∀ B ∈ G, B.Sat q) → T.Sat q) (y : ℕ → T.carrier) (n : ℕ) (hg : Good T y n)
    (i : ℕ) (hi : i ∈ HH T y n) :
    ∃ B ∈ G, ∃ y' : ℕ → B.carrier, Good B y' n ∧ HH B y' n ⊆ HH T y n ∧ i ∈ HH B y' n := by
  classical
  by_contra hcon
  let L1 := (List.range (n + 1)).flatMap fun k => (List.range (k + 1)).map fun i => good2 i k
  let L2 := (List.range (n + 1)).map good4
  let L3 := ((List.range (n + 1)).filter fun j => j ∉ HH T y n).map hit
  have hmem : ∀ e, e ∈ L1 ++ L2 ++ L3 ↔ (∃ k ≤ n, ∃ i ≤ k, good2 i k = e) ∨ (∃ i ≤ n, good4 i = e) ∨
      (∃ j, (j ≤ n ∧ j ∉ HH T y n) ∧ hit j = e) := by
    intro e
    simp only [L1, L2, L3, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter,
      decide_eq_true_eq, Nat.lt_succ_iff, or_assoc]
  apply hi.2
  refine hT ⟨L1 ++ L2 ++ L3, hit i⟩ ?_ y ?_
  · intro B hB y' hy'
    by_contra hne
    have hy'' : ∀ e ∈ L1 ++ L2 ++ L3, Holds B y' e := hy'
    refine hcon ⟨B, hB, y', ⟨?_, ?_⟩, ?_, hi.1, hne⟩
    · exact fun k hk i hi => hy'' _ ((hmem _).2 (.inl ⟨k, hk, i, hi, rfl⟩))
    · exact fun i hi => hy'' _ ((hmem _).2 (.inr (.inl ⟨i, hi, rfl⟩)))
    · intro j hj
      by_contra hj'
      exact hj.2 (hy'' _ ((hmem _).2 (.inr (.inr ⟨j, ⟨hj.1, hj'⟩, rfl⟩))))
  · intro e he
    show Holds T y e
    rcases (hmem e).1 he with ⟨k, hk, i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, ⟨hj, hj'⟩, rfl⟩
    · exact hg.two k hk i hi
    · exact hg.four i hi
    · by_contra hc
      exact hj' ⟨hj, hc⟩

variable {τ : Signature}

/-- The relation between subquasivarieties of rational Goedel algebras and subquasivarieties of the target. -/
structure Rel (c : ℕ → Term τ × Term τ) (C : Quasivar rgSig) (K : Quasivar τ) : Prop where
  low : ∀ X ∈ Del K, AM (c ⁻¹' X) ∈ C.carrier
  up : ∀ (F : List (Term τ × Term τ)) (γ : ℕ) (e : Term τ × Term τ), ∃ β, ∀ T ∈ C.carrier,
    ∀ (n : ℕ) (y : ℕ → T.carrier), Good T y n → ∀ i ∈ HH T y n, β ≤ i → c i = e →
      ∃ V ∈ Del K, e ∈ V ∧ ∀ e' ∈ F, e' ∈ V → ∃ j ∈ HH T y n, γ ≤ j ∧ c j = e'

theorem rel_sup {c : ℕ → Term τ × Term τ} {C₁ C₂ : Quasivar rgSig} {K₁ K₂ : Quasivar τ}
    (h₁ : Rel c C₁ K₁) (h₂ : Rel c C₂ K₂) : Rel c (C₁ ⊔ C₂) (K₁ ⊔ K₂) := by
  constructor
  · intro X hX q hq (h : ℕ → AC (c ⁻¹' X)) hprem
    show ev h q.concl.1 = ev h q.concl.2
    by_contra hne
    have : ∃ i, (ev h q.concl.1).1 i ≠ (ev h q.concl.2).1 i := by
      by_contra hcon
      push Not at hcon
      exact hne (Subtype.ext (funext hcon))
    obtain ⟨i, hi⟩ := this
    have hiM : i ∈ c ⁻¹' X := by
      by_contra hcon
      exact hi (((ev h q.concl.1).2.2.1 i hcon).trans ((ev h q.concl.2).2.2.1 i hcon).symm)
    obtain ⟨V, hV, hiV, hV'⟩ := Del_sup hX (c i) hiM ((List.range (i + 1)).map c)
    have hmem : AM (c ⁻¹' V) ∈ C₁.carrier ∪ C₂.carrier :=
      hV.elim (fun h => .inl (h₁.low V h)) (fun h => .inr (h₂.low V h))
    refine hi (sat_transfer (hq _ hmem) h hprem i hiM hiV fun k hk hki => ?_)
    exact hV' (c k) (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩) hk
  · intro F γ e
    obtain ⟨β₁, hβ₁⟩ := h₁.up F γ e
    obtain ⟨β₂, hβ₂⟩ := h₂.up F γ e
    refine ⟨max β₁ β₂, fun T hT n y hg i hi hβ hc => ?_⟩
    obtain ⟨B, hB, y', hg', hsub, hi'⟩ := transferH (C₁.carrier ∪ C₂.carrier) T hT y n hg i hi
    rcases hB with hB | hB
    · obtain ⟨V, hV, he, hV'⟩ := hβ₁ B hB n y' hg' i hi' ((le_max_left _ _).trans hβ) hc
      refine ⟨V, Del_mono le_sup_left hV, he, fun e' h1 h2 => ?_⟩
      obtain ⟨j, hj, h3⟩ := hV' e' h1 h2
      exact ⟨j, hsub hj, h3⟩
    · obtain ⟨V, hV, he, hV'⟩ := hβ₂ B hB n y' hg' i hi' ((le_max_right _ _).trans hβ) hc
      refine ⟨V, Del_mono le_sup_right hV, he, fun e' h1 h2 => ?_⟩
      obtain ⟨j, hj, h3⟩ := hV' e' h1 h2
      exact ⟨j, hsub hj, h3⟩

theorem rel_inf {c : ℕ → Term τ × Term τ} {C₁ C₂ : Quasivar rgSig} {K₁ K₂ : Quasivar τ}
    (h₁ : Rel c C₁ K₁) (h₂ : Rel c C₂ K₂) : Rel c (C₁ ⊓ C₂) (K₁ ⊓ K₂) := by
  constructor
  · intro X hX
    exact ⟨h₁.low X (Del_mono inf_le_left hX), h₂.low X (Del_mono inf_le_right hX)⟩
  · intro F γ e
    by_contra hcon
    push Not at hcon
    choose T hT n y hg i hi hβ hc hbad using hcon
    obtain ⟨b, V, hV, he, hV'⟩ := meet_core c (Del K₁) (Del K₂) (Del (K₁ ⊓ K₂))
      (fun X => Del_closed K₁) (fun X => Del_closed K₂) (fun X => Del_inf K₁ K₂)
      (fun b => HH (T b) (y b) (n b))
      (fun F γ e => by
        obtain ⟨β, h⟩ := h₁.up F γ e
        exact ⟨β, fun b i hi => h (T b) (hT b).1 (n b) (y b) (hg b) i hi⟩)
      (fun F γ e => by
        obtain ⟨β, h⟩ := h₂.up F γ e
        exact ⟨β, fun b i hi => h (T b) (hT b).2 (n b) (y b) (hg b) i hi⟩)
      e (fun b => ⟨i b, hi b, hβ b, hc b⟩) F γ
    obtain ⟨e', h1, h2, h3⟩ := hbad b V hV he
    obtain ⟨j, hj, hj1, hj2⟩ := hV' e' h1 h2
    exact h3 j hj hj1 hj2

theorem rel_fun {c : ℕ → Term τ × Term τ} (hcol : ∀ e N, ∃ j, N ≤ j ∧ c j = e) {C : Quasivar rgSig}
    {K K' : Quasivar τ} (h : Rel c C K) (h' : Rel c C K') : K ≤ K' := by
  refine Del_le fun X hX => Del_closed K' fun e he F => ?_
  obtain ⟨β, hβ⟩ := h'.up F 0 e
  obtain ⟨i, hi, rfl⟩ := hcol e β
  obtain ⟨V, hV, h1, h2⟩ := hβ (AM (c ⁻¹' X)) (h.low X hX) i (yy _) (yy_good _ i) i
    (yy_hit (show i ∈ c ⁻¹' X from he) le_rfl) hi rfl
  refine ⟨V, hV, h1, fun e' h3 h4 => ?_⟩
  obtain ⟨j, hj, _, rfl⟩ := h2 e' h3 h4
  exact (rigid _ (yy_good _ i) hj).1

theorem rel_surj {c : ℕ → Term τ × Term τ} (hcol : ∀ e N, ∃ j, N ≤ j ∧ c j = e) (K : Quasivar τ) :
    ∃ C : Quasivar rgSig, C ≤ RGA ∧ Rel c C K := by
  refine ⟨⟨{A | ∀ q ∈ {q : QuasiEq rgSig | ∀ B ∈ {B | ∃ X ∈ Del K, B = AM (c ⁻¹' X)}, B.Sat q}, A.Sat q},
    ⟨_, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro A hA q hq
    refine hA q ?_
    rintro B ⟨X, _, rfl⟩
    exact AM_mem _ q hq
  · intro X hX q hq
    exact hq _ ⟨X, hX, rfl⟩
  · intro F γ e
    have hβ : ∃ β, ∀ e' ∈ F, ∃ j, γ ≤ j ∧ j < β ∧ c j = e' := by
      induction F with
      | nil => exact ⟨0, by simp⟩
      | cons a F ih =>
        obtain ⟨β, h⟩ := ih
        obtain ⟨j, hj, hj'⟩ := hcol a γ
        refine ⟨max β (j + 1), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨j, hj, by omega, hj'⟩
        · obtain ⟨k, h1, h2, h3⟩ := h x hx
          exact ⟨k, h1, by omega, h3⟩
    obtain ⟨β, hβ⟩ := hβ
    refine ⟨β, fun T hT n y hg i hi hiβ hc => ?_⟩
    obtain ⟨B, ⟨X, hX, rfl⟩, y', hg', hsub, hi'⟩ := transferH _ T hT y n hg i hi
    obtain ⟨h1, h2⟩ := rigid y' hg' hi'
    refine ⟨X, hX, by rw [← hc]; exact h1, fun e' he' heX => ?_⟩
    obtain ⟨j, hj1, hj2, rfl⟩ := hβ e' he'
    exact ⟨j, hsub (h2 j heX (by omega)), hj1, rfl⟩

theorem rga_universal : IsQUniversal RGA := by
  intro τ _ M
  obtain ⟨c, hc⟩ := exists_colouring (τ := τ)
  refine hom_of_rel (fun (a : SubQuasivar RGA) (x : SubQuasivar M) => Rel c a.1 x.1) ?_ ?_ ?_ ?_
  · exact fun a b x y h1 h2 => rel_sup h1 h2
  · exact fun a b x y h1 h2 => rel_inf h1 h2
  · exact fun a x y h1 h2 => Subtype.ext (le_antisymm (rel_fun hc h1 h2) (rel_fun hc h2 h1))
  · intro x
    obtain ⟨C, h1, h2⟩ := rel_surj hc x.1
    exact ⟨⟨C, h1⟩, h2⟩

end final

end QUProof

end OMA.S_arxiv_2108_03049_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049_c2.main :=
  OMA.S_arxiv_2108_03049_c2.QUProof.rga_universal
