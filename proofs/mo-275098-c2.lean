import OMAStatements.S_mo_275098_c2

namespace OMA.S_mo_275098_c2
open Filter
open scoped Topology

def control (body : Test) : Test :=
  .allE (.imp (.lt (.base .zero) .eps)
    (.exD (.conj (.lt (.base .zero) .delta) body)))

def nearTest (a b : Term) (y : Expr) : Test :=
  let distX : Expr := .abs (.sub .x (.base a))
  control (.allX (.imp (.lt (.base .zero) distX)
    (.imp (.lt distX .delta) (.lt (.abs (.sub y (.base b))) .eps))))

def expand : Atom → Test
  | .lt u v => .lt (.base u) (.base v)
  | .mem u i => .mem u i
  | .lim i a b => nearTest a b (.app i .x)
  | .deriv i a b => nearTest a b
      (.div (.sub (.app i .x) (.app i (.base a))) (.sub .x (.base a)))
  | .integral i a b v => .conj (.le (.base a) (.base b))
      (control (.allP (.imp (.fine a b) (.lt (.abs (.sub (.total i) (.base v))) .eps))))

def translate : Formula Atom → Formula Test
  | .atom a => .atom (expand a)
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .realQ i p => .realQ i (translate p)
  | .funQ i p => .funQ i (translate p)
  | .setQ i p => .setQ i (translate p)

lemma expand_correct (ρ : Full) (w : LocalVars) (a : Atom) :
    (expand a).holds ρ w ↔ a.holds ρ := by
  cases a <;>
    simp [expand, Atom.holds, nearTest, control, Test.holds, Expr.val, Term.val,
      Riemann, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds,
      Real.dist_eq, slope_def_field, abs_pos, sub_ne_zero]

lemma map_update {α β : Type} (g : α → β) (u : ℕ → α) (i : ℕ) (v : α) :
    g ∘ Function.update u i v = Function.update (g ∘ u) i (g v) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

lemma correct {F S : Type} (ev : F → ℝ → ℝ) (belongs : S → ℝ → Prop)
    (hf : Function.Surjective ev) (hs : Function.Surjective belongs)
    (φ : Formula Atom) (ρ : Env F S) (w : LocalVars) :
    (translate φ).holds (fun σ => Test.holds (σ.read ev belongs) w) ρ ↔
      φ.holds Atom.holds (ρ.read ev belongs) := by
  induction φ generalizing ρ with
  | atom a => exact expand_correct _ _ _
  | neg p ih => exact not_congr (ih ρ)
  | conj p q hp hq => exact and_congr (hp ρ) (hq ρ)
  | realQ i p ih =>
    simp only [translate, Formula.holds]
    exact forall_congr' fun x => ih _
  | funQ i p ih =>
    simp only [translate, Formula.holds]
    rw [hf.forall]
    apply forall_congr'
    intro x
    rw [ih]
    simp only [Env.read, map_update]
  | setQ i p ih =>
    simp only [translate, Formula.holds]
    have hs' : Function.Surjective (show S → Set ℝ from belongs) := hs
    rw [hs'.forall]
    apply forall_congr'
    intro x
    rw [ih]
    have eq : (fun j => {y | belongs (Function.update ρ.s i x j) y}) =
        Function.update (fun j => {y | belongs (ρ.s j) y}) i (belongs x) :=
      map_update (show S → Set ℝ from belongs) ρ.s i x
    simp only [Env.read, eq]

end OMA.S_mo_275098_c2

open OMA.S_mo_275098_c2

theorem OMA.solution : type_of% @OMA.S_mo_275098_c2.main := by
  refine ⟨⟨translate, fun _ _ ev belongs => correct ev belongs⟩, ?_, ?_⟩
  · intro ev h
    obtain ⟨a, ha⟩ := h (fun x => ev x x + 1)
    have e : ev a a = ev a a + 1 := congrFun ha a
    linarith
  · intro belongs h
    obtain ⟨a, ha⟩ := h (fun x => ¬ belongs x x)
    exact iff_not_self (Iff.of_eq (congrFun ha a))
