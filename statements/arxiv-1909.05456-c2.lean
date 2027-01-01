-- corrects: arxiv-1909.05456
import Mathlib

/-!
# Fixed-point ratios, orbit bounds, and Praeger-Xu graphs

Source: https://arxiv.org/abs/1909.05456 (Primož Potočnik and Pablo Spiga,
*On the number of fixed points of automorphisms of vertex-transitive graphs of
bounded valency*, Lemma 1.16 (`lem:quofix`), Lemma 1.17 (`eq:22`),
Lemma 1.18 (`lemma:1`), Lemma 1.14 (`lem:2orb`), and the `H`-subgroup part of
Lemma 1.9 (`lem:rs`)).
Credit: @yhay81

## What is corrected and expanded

The parent formalization `statements/arxiv-1909.05456.lean` states only the
first sentence of Lemma 1.16 (`lem:quofix`). This corrected edition states:

1. **Lemma 1.16, first sentence (parent verbatim):** for a group `G` acting
   transitively on a finite set `Ω` and a `G`-invariant partition `Σ` of `Ω`,
   `fpr_Ω(g) ≤ fpr_Σ(g^Σ)` for every `g ∈ G`.
2. **Lemma 1.16, second sentence:** for a normal subgroup `N ⊴ G`,
   `fpr_Ω(g) ≤ fpr_{Ω/N}(Ng)` for every `g ∈ G`, where `Ω/N` is
   `MulAction.orbitRel.Quotient N Ω`.
3. **Lemma 1.17 (`eq:22`, citing [PotSpiO2, Lemma 2.2]):** for a finite group
   `X` acting on a finite set `Ω`, a normal subgroup `Y ⊴ X`, `ω ∈ Ω`, and
   `x ∈ X_ω`, `fpr_{ω^Y}(x) = |x^Y ∩ X_ω| / |x^Y| = |x^Y ∩ X_ω| / |Y : C_Y(x)|`.
4. **Lemma 1.18 (`lemma:1`):**
   - **(a) Local equality (no transitivity needed):** for a finite group `G`
     acting on a finite set `Ω`, `ω ∈ Ω`, `g ∈ G_ω`, and `X ⊴ G` with
     `[g, X]_ω = 1` (meaning every `x ∈ X` whose commutator `[g, x]` fixes `ω`
     satisfies `[g, x] = 1`), `Fix_{ω^X}(g) = ω^{C_X(g)}` and
     `fpr_{ω^X}(g) = 1 / |X : C_X(g)|`.
   - **(b) Global bound (explicit hypotheses):** the source proof writes
     `G ≤ Sym(Ω)` and assumes `[g, X]_ω = 1`, then invokes
     `|Ω| = |Ω/X| · |ω^X|` and `fpr_{δ_i^X}(g) = fpr_{ω^X}(g)` on orbit
     representatives `δ_i ∈ Fix_Ω(g)`. We state the global inequality
     `fpr_Ω(g) ≤ 1 / |X : C_X(g)|` under explicit transitivity of `G` on `Ω`
     and `[g, X]_δ = 1` for every `δ ∈ Fix_Ω(g)` (in particular, when `X` is
     semiregular on `Ω`, as noted directly before Lemma 1.18 in the paper).
5. **Lemma 1.14 (`lem:2orb`, separating 1-orbit vs 2-orbit and fixing missing
   hypotheses):** the source states "at most two orbits" together with the
   2-orbit conclusion `|VΓ| = 2|N|` and at most `2k - 2` generators, and
   concludes in the `N_v ≠ 1` branch that distinct `u, u'` satisfy
   `Γ(u) = Γ(u')`. Checking small graphs reveals two missing hypotheses:
   - In the 1-orbit case, `N_v = 1`, `|VΓ| = |N|`, and `N` has at most `k`
     generators (not `2|N|`).
   - In the 2-orbit case, if both orbits `v^N` and `u^N` are independent (i.e.,
     `Γ` is bipartite with parts `v^N, u^N`), then either `N_v ≠ 1` and distinct
     `u, u'` share the same neighborhood `Γ(u) = Γ(u')`, or `N_v = 1`,
     `|VΓ| = 2|N|`, and `N` has at most `k - 1` (hence `≤ 2k - 2`) generators.
   - If `N` is semiregular on the 2-orbit graph (no bipartiteness needed), then
     `|VΓ| = 2|N|` and `N` has at most `2k - 2` generators (the bi-Cayley case).
   - Without requiring `u^N` to be independent, the twin-vertex conclusion is
     false even for a vertex-transitive connected `5`-regular graph (`K_6` with
     `N = ℤ_4` acting via `(0 1)(2 3 4 5)`, having two orbits `{0, 1}` and
     `{2, 3, 4, 5}` and `N_0 = {0, 2} ≠ 1`, yet no two distinct vertices have
     the same neighborhood).
   - Without requiring `v^N` to be independent (even when `u^N` is independent),
     `|VΓ| = 2|N|` is false even for a vertex-transitive connected `2`-regular
     graph (`K_3` with `N = ℤ_2` acting via `(0 1)(2)`, having `N_0 = 1` yet
     `|VΓ| = 3 ≠ 4 = 2|N|`).
   All three positive theorems and both counterexamples are stated.
6. **Lemma 1.9 (`lem:rs`, `H = K ⋊ D_r` subgroup part):** for the Praeger-Xu
   graph `C(r, s)` on `ZMod r × (Fin s → ZMod 2)` with `r ≥ 3` and
   `1 ≤ s ≤ r - 1`, `C(r, s)` is `4`-regular with `r · 2^s` vertices, the
   elementary abelian group `K = ZMod r → ZMod 2` acts as automorphisms with
   `fpr(τ) ≤ (r - s) / r` for every `τ ≠ 0` (attained by `Pi.single 0 1`), so
   some nonzero `τ ∈ K` fixes strictly more than `1/3` of the vertices iff
   `3 * s < 2 * r`; and for `r ≥ 6`, every element of the dihedral extension
   `H = K ⋊ D_r` outside `K` fixes at most `1/3` of the vertices (using the
   intended cycle reflection `σ(x, f) = (-(x + s - 1), j ↦ f(s - 1 - j))`,
   noting that the paper prints `(x, i)^σ := (x, -i)` as a typo).

## Conventions and what is not covered

- Ratios are computed in `ℚ`. Left actions `MulAction G Ω` are used throughout;
  commutator `[g, x]` is `g * x * g⁻¹ * x⁻¹`.
- Not covered: Theorems 1.1 and 1.2 (the main classifications of 4-valent
  vertex- and edge-transitive and 3-valent vertex-transitive graphs with
  fixicity exceeding `1/3`), the full automorphism group computation
  `Aut(C(r, s)) = H` for `r ≥ 7` and small cases `r ≤ 6` of Lemma 1.9, and the
  open-ended Problem 1.5 asking for constants `c_d` and families `ℱ_d` for
  arbitrary valency `d`.
-/

open scoped Classical

namespace OMA.S_arxiv_1909_05456_c2

/-- Fixed-point ratio of `g` acting on a finite subset `S ⊆ Ω`, in `ℚ`. -/
noncomputable def fprOn {G Ω : Type} [Group G] [MulAction G Ω]
    (S : Finset Ω) (g : G) : ℚ :=
  ((S.filter (fun x => g • x = x)).card : ℚ) / (S.card : ℚ)

/-- The `Y`-orbit of `ω` as a `Finset Ω`. -/
noncomputable def subOrb {X Ω : Type} [Group X] [Fintype X] [MulAction X Ω]
    (Y : Subgroup X) (ω : Ω) : Finset Ω :=
  Finset.univ.image (fun y : Y => (y : X) • ω)

/-- The `Y`-conjugacy class of `x` as a `Finset X`. -/
noncomputable def subConjClass {X : Type} [Group X] [Fintype X]
    (Y : Subgroup X) (x : X) : Finset X :=
  Finset.univ.image (fun y : Y => (y : X) * x * (y : X)⁻¹)

/-- The centralizer of `x` inside `Y`, as a subgroup of `Y`. -/
def centralizerIn {X : Type} [Group X] (Y : Subgroup X) (x : X) : Subgroup Y :=
  (Subgroup.centralizer ({x} : Set X)).subgroupOf Y

/-- The induced action of `g ∈ G` on the `N`-orbit quotient `Ω/N` for `N ⊴ G`. -/
def quotAct {G Ω : Type} [Group G] [MulAction G Ω] (N : Subgroup G) [N.Normal]
    (g : G) : MulAction.orbitRel.Quotient N Ω → MulAction.orbitRel.Quotient N Ω :=
  Quotient.map' (fun x => g • x) (fun a b hab => by
    rcases hab with ⟨⟨n, hn⟩, hna⟩
    have hconj : g * n * g⁻¹ ∈ N := ‹N.Normal›.conj_mem n hn g
    refine ⟨⟨g * n * g⁻¹, hconj⟩, ?_⟩
    change (g * n * g⁻¹) • (g • b) = g • a
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact congrArg (g • ·) hna)

/-- The Praeger-Xu graph `C(r, s)` on `ZMod r × (Fin s → ZMod 2)` for `r ≥ 3`. -/
def praegerXu (r s : ℕ) (hr : 3 ≤ r) : SimpleGraph (ZMod r × (Fin s → ZMod 2)) where
  Adj u v :=
    (v.1 = u.1 + 1 ∧ ∀ j : Fin s, (h : j.1 + 1 < s) →
      v.2 ⟨j.1, Nat.lt_of_succ_lt h⟩ = u.2 ⟨j.1 + 1, h⟩) ∨
    (u.1 = v.1 + 1 ∧ ∀ j : Fin s, (h : j.1 + 1 < s) →
      u.2 ⟨j.1, Nat.lt_of_succ_lt h⟩ = v.2 ⟨j.1 + 1, h⟩)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have h1 : u.1 = u.1 + 1 := by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
    have h01 : (0 : ZMod r) = 1 := by
      have := congrArg (fun z => z - u.1) h1
      simp only [sub_self, add_sub_cancel_left] at this
      exact this
    haveI : Fact (1 < r) := ⟨by omega⟩
    have hv := congrArg ZMod.val h01
    simp [ZMod.val_one] at hv⟩

/-- Action of `τ ∈ K = (ZMod r → ZMod 2)` on `C(r, s)`. -/
def pxActK {r s : ℕ} (τ : ZMod r → ZMod 2) (u : ZMod r × (Fin s → ZMod 2)) :
    ZMod r × (Fin s → ZMod 2) :=
  (u.1, fun j => u.2 j + τ (u.1 + (j.1 : ZMod r)))

/-- Rotation `ρ` on `C(r, s)`. -/
def pxRho {r s : ℕ} (u : ZMod r × (Fin s → ZMod 2)) : ZMod r × (Fin s → ZMod 2) :=
  (u.1 + 1, u.2)

/-- Reflection `σ` on `C(r, s)` (the intended arc-reversing involution). -/
def pxSigma {r s : ℕ} (u : ZMod r × (Fin s → ZMod 2)) : ZMod r × (Fin s → ZMod 2) :=
  (-(u.1 + ((s - 1 : ℕ) : ZMod r)),
    fun j => u.2 ⟨s - 1 - j.1, by omega⟩)

/-- Action of an element `(τ, i, ε)` of the dihedral extension `H = K ⋊ D_r`
on `C(r, s)`, sending `u ↦ τ • ρ^i (σ^ε u)`. -/
def pxActH {r s : ℕ} (τ : ZMod r → ZMod 2) (i : ZMod r) (ε : Bool)
    (u : ZMod r × (Fin s → ZMod 2)) : ZMod r × (Fin s → ZMod 2) :=
  let v := if ε then pxSigma u else u
  pxActK τ (v.1 + i, v.2)

/-- Core fixed-point ratio lemmas and Praeger-Xu `H`-subgroup bounds from
Potočnik and Spiga (arXiv:1909.05456). -/
theorem main :
    -- 1. Lemma 1.16, sentence 1 (parent verbatim)
    (∀ (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω],
      MulAction.IsPretransitive G Ω →
      ∀ (P : Finpartition (Finset.univ : Finset Ω)),
        (∀ g : G, ∀ B ∈ P.parts, B.image (fun x => g • x) ∈ P.parts) →
        ∀ g : G,
          ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
            ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) /
              P.parts.card) ∧
    -- 2. Lemma 1.16, sentence 2 (normal subgroup quotient Ω/N)
    (∀ (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω],
      MulAction.IsPretransitive G Ω →
      ∀ (N : Subgroup G) [N.Normal] (g : G),
        ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
          ((Finset.univ.filter (fun q : MulAction.orbitRel.Quotient N Ω =>
            quotAct N g q = q)).card : ℚ) /
            Fintype.card (MulAction.orbitRel.Quotient N Ω)) ∧
    -- 3. Lemma 1.17 (eq 22)
    (∀ (X Ω : Type) [Group X] [Fintype X] [MulAction X Ω] [Fintype Ω]
      (Y : Subgroup X) [Y.Normal] (ω : Ω) (x : X),
      x • ω = ω →
      fprOn (subOrb Y ω) x =
        (((subConjClass Y x).filter (fun z => z • ω = ω)).card : ℚ) /
          ((subConjClass Y x).card : ℚ) ∧
      fprOn (subOrb Y ω) x =
        (((subConjClass Y x).filter (fun z => z • ω = ω)).card : ℚ) /
          ((centralizerIn Y x).index : ℚ)) ∧
    -- 4a. Lemma 1.18 (lemma 1), local equality on ω^X
    (∀ (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
      (ω : Ω) (g : G) (X : Subgroup G) [X.Normal],
      g • ω = ω →
      (∀ x ∈ X, (g * x * g⁻¹ * x⁻¹) • ω = ω → g * x * g⁻¹ * x⁻¹ = 1) →
      (subOrb X ω).filter (fun z => g • z = z) =
        Finset.univ.image (fun y : centralizerIn X g => (y.1 : G) • ω) ∧
      fprOn (subOrb X ω) g = (1 : ℚ) / ((centralizerIn X g).index : ℚ)) ∧
    -- 4b. Lemma 1.18 (lemma 1), global bound (explicit transitivity & [g,X]_δ = 1, plus semiregular case)
    (∀ (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
      [MulAction.IsPretransitive G Ω] (ω : Ω) (g : G) (X : Subgroup G) [X.Normal],
      g • ω = ω →
      (∀ δ : Ω, g • δ = δ → ∀ x ∈ X, (g * x * g⁻¹ * x⁻¹) • δ = δ → g * x * g⁻¹ * x⁻¹ = 1) →
      fprOn (Finset.univ : Finset Ω) g ≤ (1 : ℚ) / ((centralizerIn X g).index : ℚ)) ∧
    (∀ (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
      [MulAction.IsPretransitive G Ω] (ω : Ω) (g : G) (X : Subgroup G) [X.Normal],
      g • ω = ω →
      (∀ x ∈ X, ∀ δ : Ω, x • δ = δ → x = 1) →
      fprOn (Finset.univ : Finset Ω) g ≤ (1 : ℚ) / ((centralizerIn X g).index : ℚ)) ∧
    -- 5. Lemma 1.14 (lem 2orb), 1-orbit, 2-orbit bipartite, 2-orbit semiregular, and 2 counterexamples
    (∀ (V N : Type) [Fintype V] [Nonempty V] [CommGroup N] [Fintype N]
      [MulAction N V] (Γ : SimpleGraph V) (k : ℕ),
      Γ.Connected →
      (∀ v : V, Γ.degree v = k) →
      (∀ n : N, ∀ u v : V, Γ.Adj (n • u) (n • v) ↔ Γ.Adj u v) →
      (∀ n : N, (∀ v : V, n • v = v) → n = 1) →
      ∀ v : V,
        (MulAction.IsPretransitive N V →
          (∀ n : N, n • v = v → n = 1) ∧
          Fintype.card V = Fintype.card N ∧
          ∃ S : Finset N, S.card ≤ k ∧ Subgroup.closure (S : Set N) = ⊤) ∧
        ((∃ u : V, (¬ ∃ n : N, n • v = u) ∧
            (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u = w)) ∧
            (∀ n₁ n₂ : N, ¬ Γ.Adj (n₁ • v) (n₂ • v)) ∧
            (∀ n₁ n₂ : N, ¬ Γ.Adj (n₁ • u) (n₂ • u))) →
          ((∃ n : N, n ≠ 1 ∧ n • v = v) ∧
            ∃ u u' : V, u ≠ u' ∧ Γ.neighborSet u = Γ.neighborSet u') ∨
          ((∀ n : N, n • v = v → n = 1) ∧
            Fintype.card V = 2 * Fintype.card N ∧
            ∃ S : Finset N, S.card ≤ 2 * k - 2 ∧ Subgroup.closure (S : Set N) = ⊤)) ∧
        ((∃ u : V, (¬ ∃ n : N, n • v = u) ∧
            (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u = w)) ∧
            (∀ n : N, n • v = v → n = 1) ∧
            (∀ n : N, n • u = u → n = 1)) →
          Fintype.card V = 2 * Fintype.card N ∧
          ∃ S : Finset N, S.card ≤ 2 * k - 2 ∧ Subgroup.closure (S : Set N) = ⊤)) ∧
    (∃ (act : MulAction (Multiplicative (ZMod 4)) (Fin 6)),
      letI := act
      (⊤ : SimpleGraph (Fin 6)).Connected ∧
      (∀ v : Fin 6, (⊤ : SimpleGraph (Fin 6)).degree v = 5) ∧
      (∀ n : Multiplicative (ZMod 4), ∀ u v : Fin 6,
        (⊤ : SimpleGraph (Fin 6)).Adj (n • u) (n • v) ↔ (⊤ : SimpleGraph (Fin 6)).Adj u v) ∧
      (∀ n : Multiplicative (ZMod 4), (∀ v : Fin 6, n • v = v) → n = 1) ∧
      (∀ w : Fin 6, (∃ n : Multiplicative (ZMod 4), n • (0 : Fin 6) = w) ∨
        (∃ n : Multiplicative (ZMod 4), n • (2 : Fin 6) = w)) ∧
      (¬ ∃ n : Multiplicative (ZMod 4), n • (0 : Fin 6) = 2) ∧
      (∃ n : Multiplicative (ZMod 4), n ≠ 1 ∧ n • (0 : Fin 6) = 0) ∧
      ¬ ∃ u u' : Fin 6, u ≠ u' ∧
        (⊤ : SimpleGraph (Fin 6)).neighborSet u = (⊤ : SimpleGraph (Fin 6)).neighborSet u') ∧
    (∃ (act : MulAction (Multiplicative (ZMod 2)) (Fin 3)),
      letI := act
      (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2) ∧
      (∀ n : Multiplicative (ZMod 2), ∀ u v : Fin 3,
        (⊤ : SimpleGraph (Fin 3)).Adj (n • u) (n • v) ↔ (⊤ : SimpleGraph (Fin 3)).Adj u v) ∧
      (∀ n : Multiplicative (ZMod 2), (∀ v : Fin 3, n • v = v) → n = 1) ∧
      (∀ w : Fin 3, (∃ n : Multiplicative (ZMod 2), n • (0 : Fin 3) = w) ∨
        (∃ n : Multiplicative (ZMod 2), n • (2 : Fin 3) = w)) ∧
      (¬ ∃ n : Multiplicative (ZMod 2), n • (0 : Fin 3) = 2) ∧
      (∀ n₁ n₂ : Multiplicative (ZMod 2), ¬ (⊤ : SimpleGraph (Fin 3)).Adj (n₁ • (2 : Fin 3)) (n₂ • (2 : Fin 3))) ∧
      (∀ n : Multiplicative (ZMod 2), n • (0 : Fin 3) = 0 → n = 1) ∧
      Fintype.card (Fin 3) ≠ 2 * Fintype.card (Multiplicative (ZMod 2))) ∧
    -- 6. Lemma 1.9 (lem rs), H = K ⋊ D_r subgroup part on Praeger-Xu graphs C(r, s)
    (∀ (r s : ℕ) (hr : 3 ≤ r), 1 ≤ s → s ≤ r - 1 →
      letI : NeZero r := ⟨by omega⟩
      Fintype.card (ZMod r × (Fin s → ZMod 2)) = r * 2 ^ s ∧
      (∀ u : ZMod r × (Fin s → ZMod 2), (praegerXu r s hr).degree u = 4) ∧
      (∀ τ : ZMod r → ZMod 2, ∀ u v,
        (praegerXu r s hr).Adj (pxActK τ u) (pxActK τ v) ↔ (praegerXu r s hr).Adj u v) ∧
      (∀ τ : ZMod r → ZMod 2, ∀ i : ZMod r, ∀ ε : Bool, ∀ u v,
        (praegerXu r s hr).Adj (pxActH τ i ε u) (pxActH τ i ε v) ↔ (praegerXu r s hr).Adj u v) ∧
      (∀ τ : ZMod r → ZMod 2, τ ≠ 0 →
        ((Finset.univ.filter (fun u : ZMod r × (Fin s → ZMod 2) =>
          pxActK τ u = u)).card : ℚ) / (Fintype.card (ZMod r × (Fin s → ZMod 2)) : ℚ) ≤
          ((r - s : ℕ) : ℚ) / (r : ℚ)) ∧
      ((∃ τ : ZMod r → ZMod 2, τ ≠ 0 ∧
        (1 : ℚ) / 3 <
          ((Finset.univ.filter (fun u : ZMod r × (Fin s → ZMod 2) =>
            pxActK τ u = u)).card : ℚ) / (Fintype.card (ZMod r × (Fin s → ZMod 2)) : ℚ)) ↔
        3 * s < 2 * r) ∧
      (6 ≤ r → ∀ τ : ZMod r → ZMod 2, ∀ i : ZMod r, ∀ ε : Bool,
        (i ≠ 0 ∨ ε = true) →
        ((Finset.univ.filter (fun u : ZMod r × (Fin s → ZMod 2) =>
          pxActH τ i ε u = u)).card : ℚ) / (Fintype.card (ZMod r × (Fin s → ZMod 2)) : ℚ) ≤
          (1 : ℚ) / 3)) := by
  sorry

end OMA.S_arxiv_1909_05456_c2
