import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1

/-!
Schaefer (1978) reduction from Search Positive 1-in-3 SAT (Monotone 1-in-3 SAT) to Search
3-Uniform Hypergraph 2-Colorability (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1`):
given an instance `(vs, E)` on `n = vs.length` variables (in unary via `vs : List Bool`) and
triple list `E : List (ℕ × ℕ × ℕ)`, introduce a single global anchor vertex `0` (representing the
truth color `T`) and shift variable `v` to `v + 1`, replacing each valid triple `(u, v, w)` with
the four hyperedges `(u + 1, v + 1, w + 1)`, `(u + 1, v + 1, 0)`, `(u + 1, w + 1, 0)`, and
`(v + 1, w + 1, 0)`. The first hyperedge forbids `(0, 0, 0)` and `(1, 1, 1)`, while the three
anchor hyperedges forbid any pair of variables from both matching the anchor color `c[0]`, forcing
exactly one of `u, v, w` to match `c[0]`.

Both completeness and soundness are proved inline below (`pos1in3_to_hyp2col_spec`), cleanly
splitting into:
* `H1`: Search Positive 1-in-3 SAT is not in `P`.
* `H2`: Polynomial-time computability of the linear-size Schaefer 1-in-3 → 3-Uniform Hypergraph
  2-Colorability compiler `enc`.
* `H3`: Polynomial-time closure of composing any poly-time Search 3-Uniform Hypergraph
  2-Colorability solver with `enc` and extracting the assignment relative to the anchor vertex `0`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private lemma pos1in3_to_hyp2col_spec (p : List Bool × List (ℕ × ℕ × ℕ)) :
    let n := p.1.length
    let E := p.2
    let encE : List (ℕ × ℕ × ℕ) :=
      E.flatMap fun e =>
        if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
          [(e.1 + 1, e.2.1 + 1, e.2.2 + 1),
           (e.1 + 1, e.2.1 + 1, 0),
           (e.1 + 1, e.2.2 + 1, 0),
           (e.2.1 + 1, e.2.2 + 1, 0)]
        else []
    let valid1in3 := fun a : List Bool =>
      a.length = n ∧
      ∀ e ∈ E, e.1 < n → e.2.1 < n → e.2.2 < n →
        ((a[e.1]?.getD false = true ∧ a[e.2.1]?.getD false = false ∧ a[e.2.2]?.getD false = false) ∨
         (a[e.1]?.getD false = false ∧ a[e.2.1]?.getD false = true ∧ a[e.2.2]?.getD false = false) ∨
         (a[e.1]?.getD false = false ∧ a[e.2.1]?.getD false = false ∧ a[e.2.2]?.getD false = true))
    let validHyp := fun cs : List Bool =>
      cs.length = (false :: p.1).length ∧
      ∀ f ∈ encE, f.1 < (false :: p.1).length → f.2.1 < (false :: p.1).length →
        f.2.2 < (false :: p.1).length →
        ¬ (cs[f.1]?.getD false = cs[f.2.1]?.getD false ∧
           cs[f.2.1]?.getD false = cs[f.2.2]?.getD false)
    ((∃ a, valid1in3 a) → ∃ cs, validHyp cs) ∧
    (∀ cs, validHyp cs →
      valid1in3 ((List.range n).map fun v => decide (cs[v + 1]?.getD false = cs[0]?.getD false))) := by
  intro n E encE valid1in3 validHyp
  constructor
  · rintro ⟨a, halen, ha1⟩
    refine ⟨true :: a, by simp [halen, n], ?_⟩
    intro f hf _ _ _ hsame
    rcases List.mem_flatMap.mp hf with ⟨e, heE, hfe⟩
    by_cases hb : e.1 < n ∧ e.2.1 < n ∧ e.2.2 < n
    · have hcond : (decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n)) = true := by
        simp [hb.1, hb.2.1, hb.2.2]
      rw [if_pos hcond] at hfe
      have h1 := ha1 e heE hb.1 hb.2.1 hb.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl | rfl | rfl <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hsame <;>
        rcases h1 with ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩ <;>
        simp [h0, h1', h2] at hsame
    · have hcond : ¬ (decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        tauto
      rw [if_neg hcond] at hfe
      exact List.not_mem_nil hfe
  · intro cs ⟨hclen, hchyp⟩
    refine ⟨by simp [n], ?_⟩
    intro e heE hu0 hu1 hu2
    have hcond : (decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n)) = true := by
      simp [hu0, hu1, hu2]
    have hmem : ∀ f ∈ [(e.1 + 1, e.2.1 + 1, e.2.2 + 1), (e.1 + 1, e.2.1 + 1, 0),
        (e.1 + 1, e.2.2 + 1, 0), (e.2.1 + 1, e.2.2 + 1, 0)], f ∈ encE := by
      intro f hf
      refine List.mem_flatMap.mpr ⟨e, heE, ?_⟩
      rwa [if_pos hcond]
    have hlen1 : (false :: p.1).length = n + 1 := by simp [n]
    have h012 := hchyp (e.1 + 1, e.2.1 + 1, e.2.2 + 1) (hmem _ (by simp))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    have h01t := hchyp (e.1 + 1, e.2.1 + 1, 0) (hmem _ (by simp))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    have h02t := hchyp (e.1 + 1, e.2.2 + 1, 0) (hmem _ (by simp))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    have h12t := hchyp (e.2.1 + 1, e.2.2 + 1, 0) (hmem _ (by simp))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    have hget : ∀ v < n, ((List.range n).map fun w =>
        decide (cs[w + 1]?.getD false = cs[0]?.getD false))[v]?.getD false =
        decide (cs[v + 1]?.getD false = cs[0]?.getD false) := by
      intro v hv
      simp [List.getElem?_range hv]
    rw [hget e.1 hu0, hget e.2.1 hu1, hget e.2.2 hu2]
    generalize cs[0]?.getD false = t at h01t h02t h12t ⊢
    generalize cs[e.1 + 1]?.getD false = b0 at h012 h01t h02t ⊢
    generalize cs[e.2.1 + 1]?.getD false = b1 at h012 h01t h12t ⊢
    generalize cs[e.2.2 + 1]?.getD false = b2 at h012 h02t h12t ⊢
    cases t <;> cases b0 <;> cases b1 <;> cases b2 <;> simp_all

/-- Search Positive 1-in-3 SAT (Monotone 1-in-3 SAT, Schaefer 1978) is not in `P`: no
polynomial-time algorithm produces a truth assignment satisfying exactly one variable per
valid triple on every satisfiable instance `(vs, E)` with `n = vs.length` variables. -/
def H1 : Prop :=
  let valid1in3 := fun (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.length = n ∧
    ∀ e ∈ E, e.1 < n → e.2.1 < n → e.2.2 < n →
      ((a[e.1]?.getD false = true ∧ a[e.2.1]?.getD false = false ∧ a[e.2.2]?.getD false = false) ∨
       (a[e.1]?.getD false = false ∧ a[e.2.1]?.getD false = true ∧ a[e.2.2]?.getD false = false) ∨
       (a[e.1]?.getD false = false ∧ a[e.2.1]?.getD false = false ∧ a[e.2.2]?.getD false = true))
  ¬ ∃ S : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime S ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, valid1in3 p.1.length p.2 a) → valid1in3 p.1.length p.2 (S p)

/-- Polynomial-time computability of the Schaefer (1978) Positive 1-in-3 SAT → 3-Uniform
Hypergraph 2-Colorability compiler adding one global anchor vertex `0` and four hyperedges
per valid triple. -/
def H2 : Prop :=
  IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
    let n := p.1.length
    (false :: p.1,
     p.2.flatMap fun e =>
       if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
         [(e.1 + 1, e.2.1 + 1, e.2.2 + 1),
          (e.1 + 1, e.2.1 + 1, 0),
          (e.1 + 1, e.2.2 + 1, 0),
          (e.2.1 + 1, e.2.2 + 1, 0)]
       else []))

/-- Polynomial-time closure of composing any poly-time Search 3-Uniform Hypergraph 2-Colorability
solver with a poly-time compiler and extracting the Positive 1-in-3 SAT assignment relative to
the global anchor vertex `0`. -/
def H3 : Prop :=
  ∀ (A : List Bool × List (ℕ × ℕ × ℕ) → List Bool)
    (enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ)),
    IsPolyTime A → IsPolyTime enc →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
      let cs := A (enc p)
      (List.range p.1.length).map fun v => decide (cs[v + 1]?.getD false = cs[0]?.getD false))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨A, hA, hA_spec⟩
  let enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ) := fun p =>
    let n := p.1.length
    (false :: p.1,
     p.2.flatMap fun e =>
       if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
         [(e.1 + 1, e.2.1 + 1, e.2.2 + 1),
          (e.1 + 1, e.2.1 + 1, 0),
          (e.1 + 1, e.2.2 + 1, 0),
          (e.2.1 + 1, e.2.2 + 1, 0)]
       else [])
  apply h1
  refine ⟨fun p =>
    let cs := A (enc p)
    (List.range p.1.length).map fun v => decide (cs[v + 1]?.getD false = cs[0]?.getD false),
    h3 A enc hA h2, fun p hp => ?_⟩
  obtain ⟨hcomp, hsound⟩ := pos1in3_to_hyp2col_spec p
  exact hsound (A (enc p)) (hA_spec (enc p) (hcomp hp))

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
