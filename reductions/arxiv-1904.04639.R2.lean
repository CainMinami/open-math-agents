import OMAStatements.S_arxiv_1904_04639

/-!
# Quadratic Dehn Function and Geodesic Slimness Reduction for Hume–Mackay Question 1.5

-- Source: David Hume and John M. Mackay, "Poorly connected groups", arXiv:1904.04639 (Proc. AMS, 2020), Question 1.5 and Theorem 1.6.

Reduces Question 1.5 of Hume and Mackay (`arxiv-1904.04639`) to two geometric
group theory lemmas:
- `H1`: A finitely presented group with `o(√n)` separation profile admits a
  finite presentation with a quadratic Dehn function (isoperimetric inequality).
- `H2`: Hume–Mackay Theorem 1.6 — a finitely presented group with a quadratic
  Dehn function and `o(√n)` separation profile has `δ`-slim geodesic triangles
  in its Cayley graph.

Inside `theorem main`, we prove connectedness of the Cayley graph, existence of
geodesic walks, and Gromov's theorem (Bridson–Haefliger Prop. III.H.1.22) that
`δ`-slim geodesic triangles in a connected graph imply `FourPointHyperbolic`
with constant `2 * δ + 1`.
-/

namespace OMA.R_arxiv_1904_04639_R2

open Filter OMA.S_arxiv_1904_04639

private lemma cayley_adj_mul_left {G : Type} [Group G] (S : Finset G) (g x y : G)
    (h : (cayleyGraph S).Adj x y) : (cayleyGraph S).Adj (g * x) (g * y) := by
  refine ⟨fun hEq => h.1 (mul_left_cancel hEq), ?_⟩
  rcases h.2 with h1 | h2
  · left
    simpa [mul_assoc] using h1
  · right
    simpa [mul_assoc] using h2

private lemma cayley_reachable_mul_left {G : Type} [Group G] (S : Finset G) (g x y : G)
    (h : (cayleyGraph S).Reachable x y) : (cayleyGraph S).Reachable (g * x) (g * y) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv _ ih =>
    exact (SimpleGraph.Adj.reachable (cayley_adj_mul_left S g u v huv)).trans ih

private lemma cayley_reachable_one {G : Type} [Group G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    (cayleyGraph S).Reachable 1 x := by
  have hx : x ∈ Subgroup.closure (S : Set G) := by
    rw [hgen]
    trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro s hs
    by_cases h1 : (1 : G) = s
    · rw [← h1]
    · exact SimpleGraph.Adj.reachable ⟨h1, Or.inl (by simpa using hs)⟩
  · exact SimpleGraph.Reachable.refl 1
  · intro u v _ _ hu hv
    have hv' : (cayleyGraph S).Reachable u (u * v) := by
      simpa using cayley_reachable_mul_left S u 1 v hv
    exact hu.trans hv'
  · intro u _ hu
    have hu' : (cayleyGraph S).Reachable u⁻¹ 1 := by
      simpa using cayley_reachable_mul_left S u⁻¹ 1 u hu
    exact hu'.symm

private lemma cayley_connected {G : Type} [Group G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (cayleyGraph S).Connected := by
  refine ⟨fun x y => ?_⟩
  exact (cayley_reachable_one S hgen x).symm.trans (cayley_reachable_one S hgen y)

private lemma dist_triangle_conn {V : Type} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (x y z : V) :
    Γ.dist x z ≤ Γ.dist x y + Γ.dist y z := by
  obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn y z).exists_walk_length_eq_dist
  have h := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at h
  exact h

private lemma dist_add_le_walk_length_of_mem {V : Type} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {a b v : V} (p : Γ.Walk a b) (hv : v ∈ p.support) :
    Γ.dist a v + Γ.dist v b ≤ p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv
    simp
  | @cons x y z hxy q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvq
    · simp only [SimpleGraph.dist_self, zero_add]
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy q)
    · have h1 : Γ.dist x v ≤ Γ.dist x y + Γ.dist y v := dist_triangle_conn hconn x y v
      have hxy_d : Γ.dist x y ≤ 1 := by
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil)
      have h2 := ih hvq
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma exists_mem_support_dist_split {V : Type} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {a b : V} (p : Γ.Walk a b) :
    ∀ k ≤ p.length, ∃ u ∈ p.support, Γ.dist a u ≤ k ∧ Γ.dist u b ≤ p.length - k := by
  induction p with
  | nil =>
    intro k hk
    simp only [SimpleGraph.Walk.length_nil, Nat.le_zero] at hk
    subst hk
    exact ⟨_, List.mem_singleton.mpr rfl, by simp, by simp⟩
  | @cons x y z hxy q ih =>
    intro k hk
    cases k with
    | zero =>
      refine ⟨x, by simp, by simp, ?_⟩
      simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy q)
    | succ k' =>
      simp only [SimpleGraph.Walk.length_cons] at hk
      obtain ⟨u, hu, h1, h2⟩ := ih k' (by omega)
      refine ⟨u, by simp [hu], ?_, ?_⟩
      · have htri : Γ.dist x u ≤ Γ.dist x y + Γ.dist y u := dist_triangle_conn hconn x y u
        have hxy_d : Γ.dist x y ≤ 1 := by
          simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil)
        omega
      · simp only [SimpleGraph.Walk.length_cons]
        omega

private lemma geodesic_side_bound {V : Type} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (δ : ℕ)
    (hslim : ∀ (a b c : V) (p : Γ.Walk a b) (q : Γ.Walk b c) (r : Γ.Walk a c),
      p.length = Γ.dist a b → q.length = Γ.dist b c → r.length = Γ.dist a c →
      ∀ v ∈ p.support, (∃ w ∈ q.support, Γ.dist v w ≤ δ) ∨ (∃ w ∈ r.support, Γ.dist v w ≤ δ))
    {a b c u : V} (p : Γ.Walk a b) (hp : p.length = Γ.dist a b) (hu : u ∈ p.support)
    (k : ℕ) (hku1 : Γ.dist a u ≤ k) (hku2 : Γ.dist u b ≤ Γ.dist a b - k)
    (h2k : 2 * k + Γ.dist b c ≤ Γ.dist a b + Γ.dist a c) :
    Γ.dist c u + k ≤ Γ.dist a c + 2 * δ := by
  have hka : Γ.dist a b ≤ Γ.dist a u + Γ.dist u b := dist_triangle_conn hconn a u b
  have hkd : k ≤ Γ.dist a b := by
    have htri : Γ.dist a c ≤ Γ.dist a b + Γ.dist b c := dist_triangle_conn hconn a b c
    omega
  have hau : Γ.dist a u = k := by omega
  have hub : Γ.dist u b = Γ.dist a b - k := by omega
  obtain ⟨q, hq⟩ := (hconn b c).exists_walk_length_eq_dist
  obtain ⟨r, hr⟩ := (hconn a c).exists_walk_length_eq_dist
  rcases hslim a b c p q r hp hq hr u hu with ⟨w, hw, hwu⟩ | ⟨w, hw, hwu⟩
  · have hsplit := dist_add_le_walk_length_of_mem hconn q hw
    rw [hq] at hsplit
    have h1 : Γ.dist u b ≤ Γ.dist u w + Γ.dist w b := dist_triangle_conn hconn u w b
    have h2 : Γ.dist c u ≤ Γ.dist c w + Γ.dist w u := dist_triangle_conn hconn c w u
    have hwb : Γ.dist w b = Γ.dist b w := SimpleGraph.dist_comm
    have hcw : Γ.dist c w = Γ.dist w c := SimpleGraph.dist_comm
    have hwu' : Γ.dist w u = Γ.dist u w := SimpleGraph.dist_comm
    omega
  · have hsplit := dist_add_le_walk_length_of_mem hconn r hw
    rw [hr] at hsplit
    have h1 : Γ.dist a u ≤ Γ.dist a w + Γ.dist w u := dist_triangle_conn hconn a w u
    have h2 : Γ.dist c u ≤ Γ.dist c w + Γ.dist w u := dist_triangle_conn hconn c w u
    have hcw : Γ.dist c w = Γ.dist w c := SimpleGraph.dist_comm
    have hwu' : Γ.dist w u = Γ.dist u w := SimpleGraph.dist_comm
    omega

private lemma slim_implies_fourPointHyperbolic {V : Type} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (δ : ℕ)
    (hslim : ∀ (a b c : V) (p : Γ.Walk a b) (q : Γ.Walk b c) (r : Γ.Walk a c),
      p.length = Γ.dist a b → q.length = Γ.dist b c → r.length = Γ.dist a c →
      ∀ v ∈ p.support, (∃ w ∈ q.support, Γ.dist v w ≤ δ) ∨ (∃ w ∈ r.support, Γ.dist v w ≤ δ)) :
    FourPointHyperbolic Γ := by
  refine ⟨2 * δ + 1, fun a b c d => ?_⟩
  let m₁ : ℕ := Γ.dist a b + Γ.dist a c - Γ.dist b c
  let m₂ : ℕ := Γ.dist a b + Γ.dist a d - Γ.dist b d
  let k : ℕ := min (m₁ / 2) (m₂ / 2)
  have hbc : Γ.dist b c ≤ Γ.dist a b + Γ.dist a c := by
    have h := dist_triangle_conn hconn b a c
    have hba : Γ.dist b a = Γ.dist a b := SimpleGraph.dist_comm
    omega
  have hbd : Γ.dist b d ≤ Γ.dist a b + Γ.dist a d := by
    have h := dist_triangle_conn hconn b a d
    have hba : Γ.dist b a = Γ.dist a b := SimpleGraph.dist_comm
    omega
  have hac : Γ.dist a c ≤ Γ.dist a b + Γ.dist b c := dist_triangle_conn hconn a b c
  have hk_le : k ≤ Γ.dist a b := by omega
  obtain ⟨p, hp⟩ := (hconn a b).exists_walk_length_eq_dist
  obtain ⟨u, hu, hku1, hku2⟩ := exists_mem_support_dist_split hconn p k (by omega)
  rw [hp] at hku2
  have hc_bound : Γ.dist c u + k ≤ Γ.dist a c + 2 * δ :=
    geodesic_side_bound hconn δ hslim p hp hu k hku1 hku2 (by omega)
  have hd_bound : Γ.dist d u + k ≤ Γ.dist a d + 2 * δ :=
    geodesic_side_bound hconn δ hslim p hp hu k hku1 hku2 (by omega)
  have hcd : Γ.dist c d ≤ Γ.dist c u + Γ.dist u d := dist_triangle_conn hconn c u d
  have hud : Γ.dist u d = Γ.dist d u := SimpleGraph.dist_comm
  omega

/-- Every finitely presented group with `o(√n)` separation profile admits a
finite presentation with a quadratic Dehn function. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], FinitelyPresented G →
    ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      Asymptotics.IsLittleO atTop
        (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
        (fun n : ℕ => Real.sqrt (n : ℝ)) →
      ∃ (m : ℕ) (rels : Finset (FreeGroup (Fin m))),
        Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin m)))) ∧
        ∃ C : ℕ, ∀ w : FreeGroup (Fin m),
          w ∈ Subgroup.normalClosure (rels : Set (FreeGroup (Fin m))) →
          ∃ L : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
            (∀ p ∈ L, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧
            (L.map fun p => p.1 * p.2 * p.1⁻¹).prod = w ∧
            L.length ≤ C * w.toWord.length ^ 2

/-- Hume–Mackay Theorem 1.6: a finitely presented group with a quadratic Dehn
function and `o(√n)` separation profile has `δ`-slim geodesic triangles in its
Cayley graph. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (m : ℕ) (rels : Finset (FreeGroup (Fin m))),
    Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin m)))) →
    (∃ C : ℕ, ∀ w : FreeGroup (Fin m),
      w ∈ Subgroup.normalClosure (rels : Set (FreeGroup (Fin m))) →
      ∃ L : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
        (∀ p ∈ L, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧
        (L.map fun p => p.1 * p.2 * p.1⁻¹).prod = w ∧
        L.length ≤ C * w.toWord.length ^ 2) →
    ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      Asymptotics.IsLittleO atTop
        (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
        (fun n : ℕ => Real.sqrt (n : ℝ)) →
      ∃ δ : ℕ, ∀ (a b c : G)
        (p : (cayleyGraph S).Walk a b) (q : (cayleyGraph S).Walk b c)
        (r : (cayleyGraph S).Walk a c),
        p.length = (cayleyGraph S).dist a b →
        q.length = (cayleyGraph S).dist b c →
        r.length = (cayleyGraph S).dist a c →
        ∀ v ∈ p.support,
          (∃ u ∈ q.support, (cayleyGraph S).dist v u ≤ δ) ∨
          (∃ u ∈ r.support, (cayleyGraph S).dist v u ≤ δ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1904_04639.main := by
  intro h1 h2 G _ hfp S hgen hsep
  obtain ⟨m, rels, heq, hdehn⟩ := h1 G hfp S hgen hsep
  obtain ⟨δ, hslim⟩ := h2 G m rels heq hdehn S hgen hsep
  exact slim_implies_fourPointHyperbolic (cayley_connected S hgen) δ hslim

end OMA.R_arxiv_1904_04639_R2
