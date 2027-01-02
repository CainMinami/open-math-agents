import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2605.14138 (three-legged spiders)
-- Source: https://arxiv.org/abs/2402.08418 (TAS trees conjecture)

/-
Each test uses only injective copies in labeled tournaments at ONE order n.
The orientation may vary with n, the error is n⁻¹ in normalized counts,
and successful orders need only be unbounded. No compatibility or bound
on their gaps is needed. The transfer below works for every digraph.
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R2

open Filter Topology
open scoped Classical

/-- Finite tests for three-legged spiders (Chen, Clemen and Noel). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 7 ≤ Fintype.card V →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∃ z : V, 3 ≤ T.degree z) → (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    (∃ z : V, T.degree z = 3 ∧ ∀ x : V, x ≠ z → T.degree x ≤ 2) →
    ∃ᶠ n : ℕ in atTop, ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ G : Digraph (Fin n), G.IsTournament →
        (Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → G.Adj (f x) (f y)} : ℝ)
          ≤ ((1 / 2 : ℝ) ^ T.edgeFinset.card + 1 / (n : ℝ)) * (n : ℝ)^Fintype.card V

/-- The remaining trees, with more branching. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 7 ≤ Fintype.card V →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∃ z : V, 3 ≤ T.degree z) → (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    (¬ ∃ z : V, T.degree z = 3 ∧ ∀ x : V, x ≠ z → T.degree x ≤ 2) →
    ∃ᶠ n : ℕ in atTop, ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ G : Digraph (Fin n), G.IsTournament →
        (Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → G.Adj (f x) (f y)} : ℝ)
          ≤ ((1 / 2 : ℝ) ^ T.edgeFinset.card + 1 / (n : ℝ)) * (n : ℝ)^Fintype.card V

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]

/-- Each homomorphism has at least a falling factorial of distinct lifts. -/
theorem count_lifts (D : Digraph V) (G : Digraph W) [DecidableRel G.Adj]
    (n k : ℕ) (J : Digraph (Fin n)) (e : W × Fin k ↪ Fin n)
    (pres : ∀ x y, G.Adj x y → ∀ i j, J.Adj (e (x,i)) (e (y,j))) :
    D.homCount G * (k - Fintype.card V)^Fintype.card V ≤
      Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → J.Adj (f x) (f y)} := by
  let enc (f : (D →g G) × (V ↪ Fin k)) :
      {g : V ↪ Fin n // ∀ x y, D.Adj x y → J.Adj (g x) (g y)} :=
    ⟨⟨fun x => e (f.1 x, f.2 x), fun _ _ h =>
      f.2.injective (congrArg Prod.snd (e.injective h))⟩, by
      intro x y h
      exact pres _ _ (f.1.map_adj' h) _ _⟩
  have hinj : Function.Injective enc := by
    rintro ⟨f,a⟩ ⟨g,b⟩ h
    have hh (x : V) : (f x, a x) = (g x, b x) :=
      e.injective (congrArg (fun z : {g : V ↪ Fin n // ∀ x y, D.Adj x y → J.Adj (g x) (g y)} =>
        z.val x) h)
    have hfg : f.toFun = g.toFun := funext fun x => congrArg Prod.fst (hh x)
    have hab : a = b := Function.Embedding.ext fun x => congrArg Prod.snd (hh x)
    refine Prod.ext ?_ hab
    cases f
    cases g
    congr
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin k] at hcard
  have hp : (k - Fintype.card V)^Fintype.card V ≤ k.descFactorial (Fintype.card V) :=
    (Nat.pow_le_pow_left (by omega : k - Fintype.card V ≤ k+1-Fintype.card V) _).trans
      (Nat.pow_sub_le_descFactorial _ _)
  exact (Nat.mul_le_mul_left (D.homCount G) hp).trans hcard

/-- Embed equal classes into an arbitrary finite order. Assign any leftover
positions to arbitrary classes, and order vertices inside each class. -/
theorem lift_count (D : Digraph V) (G : Digraph W) [DecidableRel G.Adj]
    (hg : G.IsTournament) (n k : ℕ) (hk : 0 < k) (hle : Fintype.card W*k ≤ n) :
    ∃ J : Digraph (Fin n), J.IsTournament ∧
      D.homCount G * (k - Fintype.card V)^Fintype.card V ≤
        Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → J.Adj (f x) (f y)} := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (W × Fin k) ≤ Fintype.card (Fin n) by simpa using hle)
  let π := fun i : Fin n => (Function.invFun e i).1
  have he (w : W) (j : Fin k) : π (e (w,j)) = w := by
    unfold π
    rw [Function.leftInverse_invFun e.injective (w,j)]
  let J : Digraph (Fin n) := ⟨fun i j => G.Adj (π i) (π j) ∨ (π i = π j ∧ i < j)⟩
  have hj : J.IsTournament := by
    constructor
    · intro i
      exact fun h => h.elim (hg.1 _) (fun g => (lt_irrefl i) g.2)
    · intro i j hij
      change (G.Adj (π i) (π j) ∨ (π i = π j ∧ i < j)) ↔
        ¬(G.Adj (π j) (π i) ∨ (π j = π i ∧ j < i))
      by_cases h : π i = π j
      · simp only [h, hg.1 _, false_or, true_and, not_lt]
        exact lt_iff_le_and_ne.trans (and_iff_left hij)
      · simp only [h, Ne.symm h, false_and, or_false]
        exact hg.2 _ _ h
  refine ⟨J,hj,count_lifts D G n k J e ?_⟩
  intro x y h i j
  left
  rw [he, he]
  exact h

/-- Losing fewer than m labels and avoiding collisions between the v
second coordinates both have vanishing cost. -/
theorem amplification (m v a : ℕ) (hm : 0 < m) (b : ℝ)
    (h : b < (a : ℝ)/(m : ℝ)^v) :
    ∀ᶠ n : ℕ in atTop, 0 < n/m ∧
      (b + 1/(n : ℝ)) * (n : ℝ)^v < (a : ℝ)*((↑(n/m-v) : ℝ)^v) := by
  let c := m*(v+1)
  have hc : Tendsto (fun n : ℕ => (c : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ((a : ℝ)/(m : ℝ)^v)*(1-(c : ℝ)/n)^v)
      atTop (𝓝 ((a : ℝ)/(m : ℝ)^v)) := by
    simpa using (tendsto_const_nhds (x := (a : ℝ)/(m : ℝ)^v)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hc).pow v)
  have hb : Tendsto (fun n : ℕ => b + 1/(n : ℝ)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [hb.eventually_lt ht h, eventually_ge_atTop c, eventually_ge_atTop m]
    with n hn hcn hmn
  refine ⟨Nat.div_pos hmn hm, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm.trans_le hmn)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc' : (c : ℝ) ≤ n := by exact_mod_cast hcn
  have bound : n ≤ c + m*(n/m-v) := by
    have hu := Nat.div_add_mod n m
    have hr := Nat.mod_lt n hm
    have hv := Nat.mul_le_mul_left m (show n/m ≤ v + (n/m-v) by omega)
    unfold c
    rw [mul_add] at hv
    rw [mul_add, mul_one]
    omega
  have hreal : (n : ℝ) ≤ (c : ℝ) + (m : ℝ)*(↑(n/m-v) : ℝ) := by exact_mod_cast bound
  apply (lt_div_iff₀ (pow_pos hn0 v)).mp
  apply lt_of_lt_of_le hn
  have hlo : (0 : ℝ) ≤ 1 - (c : ℝ)/n := sub_nonneg.mpr ((div_le_one hn0).mpr hc')
  have hhi : 1 - (c : ℝ)/n ≤ (m : ℝ)*(↑(n/m-v) : ℝ)/n := by
    rw [← div_self hn0.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hhi v)
    (by positivity : 0 ≤ (a : ℝ)/(m : ℝ)^v))
  rw [div_pow, mul_pow]
  exact le_of_eq (by field_simp)

/-- A fixed orientation occurs for unboundedly many successful orders.
Any one violating tournament would contradict all sufficiently large tests. -/
theorem transfer (T : SimpleGraph V) (b : ℝ)
    (test : ∃ᶠ n : ℕ in atTop, ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ J : Digraph (Fin n), J.IsTournament →
        (Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → J.Adj (f x) (f y)} : ℝ)
          ≤ (b + 1 / (n : ℝ)) * (n : ℝ)^Fintype.card V) :
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] (G : Digraph U)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ b := by
  let : Finite (Digraph V) := Finite.of_injective (fun d : Digraph V => d.Adj)
    (by intro d e h; cases d; cases e; congr)
  obtain ⟨D,hD⟩ := frequently_exists.mp test
  obtain ⟨_,ho,_⟩ := hD.exists
  refine ⟨D,ho,?_⟩
  intro U _ _ _ G _ hg
  by_contra! h
  have ha := amplification (Fintype.card U) (Fintype.card V) (D.homCount G)
    Fintype.card_pos b h
  obtain ⟨n,⟨_,ht⟩,hk,hl⟩ := (hD.and_eventually ha).exists
  obtain ⟨J,hj,hcount⟩ := lift_count D G hg n (n / Fintype.card U) hk
    (Nat.mul_div_le n _)
  have hc := (ht J hj).trans_lt hl
  exact (not_lt_of_ge hcount) (by exact_mod_cast hc)

theorem main : H1 → H2 →
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1.H2 := by
  intro h₁ h₂ V _ _ T _ ht hn hl hd hr
  apply transfer T
  by_cases h : ∃ z : V, T.degree z = 3 ∧ ∀ x : V, x ≠ z → T.degree x ≤ 2
  · exact h₁ T ht hn hl hd hr h
  · exact h₂ T ht hn hl hd hr h

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R2
