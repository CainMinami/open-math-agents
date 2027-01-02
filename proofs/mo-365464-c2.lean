import OMAStatements.S_mo_365464_c2
import Mathlib

/-!
Proof of mo-365464-c2.

Source of the argument: Engström, Färnqvist, Jonsson and Thapper, Graph homomorphisms, circular
colouring, and fractional covering by H-cuts, https://arxiv.org/abs/0904.4600 , Section 4 (the linear
program for the covering number and its dual), following Šámal, https://arxiv.org/abs/0911.2589 .

1. Pulling a random colouring of `G` back along a homomorphism from a subgraph of `H` to `G` gives
   `p * mc_G(H, ω) ≤ mc_{K_n}(H, ω)` for every reachable threshold `p`, so `p ≤ s(K_n, G)`.
2. The minimax theorem for the game (random colouring against random edge) gives a reachable threshold
   `t` and a probability weight on the edges of `G` itself for which no `n`-cut weighs more than `t`,
   so `s(K_n, G) ≤ t`. Hence `s(K_n, G)` is the largest reachable threshold.
3. A uniformly random member of an `N/k`-cover by `n`-cuts is a strategy with threshold `k/N`;
   conversely, repeating each colouring `c` about `M * μ(c)` times turns a strategy `μ` with threshold
   `s` into covers whose ratio tends to `1/s` as `M` grows.
-/

namespace MO365464

open OMA.S_mo_365464_c2

universe u v w

open Classical in
/-- Indicator that the colouring `c` separates the ends of the edge `e`. -/
noncomputable def ind {V : Type u} {n : ℕ} (c : V → Fin n) (e : Sym2 V) : ℝ :=
  if e.map c ∈ (⊤ : SimpleGraph (Fin n)).edgeSet then 1 else 0

theorem ind_nonneg {V : Type u} {n : ℕ} (c : V → Fin n) (e : Sym2 V) : 0 ≤ ind c e := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one {V : Type u} {n : ℕ} (c : V → Fin n) (e : Sym2 V) : ind c e ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mk {V : Type u} {n : ℕ} (c : V → Fin n) (x y : V) :
    ind c s(x, y) = if c x ≠ c y then 1 else 0 := by
  unfold ind
  simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]

theorem ind_comp {V : Type u} {W : Type w} {n : ℕ} (c : V → Fin n) (g : W → V) (e : Sym2 W) :
    ind c (e.map g) = ind (c ∘ g) e := by
  unfold ind
  rw [Sym2.map_map]

open Classical in
theorem col_iff {V : Type u} [Fintype V] (G : SimpleGraph V) (n : ℕ) (p : ℝ) :
    IsInteractivelyColorable G n p ↔
      ∃ μ : (V → Fin n) → ℝ, (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1 ∧
        ∀ e ∈ G.edgeSet, p ≤ ∑ c, μ c * ind c e := by
  unfold IsInteractivelyColorable
  have key : ∀ (μ : (V → Fin n) → ℝ) (x y : V),
      (∑ c with c x ≠ c y, μ c) = ∑ c, μ c * ind c s(x, y) := by
    intro μ x y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ind_mk]
    split_ifs <;> simp
  constructor
  · rintro ⟨μ, h0, h1, h⟩
    refine ⟨μ, h0, h1, ?_⟩
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      have := h x y he
      rwa [key] at this
  · rintro ⟨μ, h0, h1, h⟩
    refine ⟨μ, h0, h1, ?_⟩
    intro x y hxy
    rw [key]
    exact h s(x, y) hxy

theorem mem_comap {A : Type v} {W : Type w} (M : SimpleGraph A) (f : W → A) (e : Sym2 W) :
    e ∈ (M.comap f).edgeSet ↔ e.map f ∈ M.edgeSet := by
  induction e using Sym2.ind with
  | _ x y => simp

section mc

variable {A : Type v} {W : Type w} [Fintype W] (M : SimpleGraph A) (H : SimpleGraph W)
  (ω : Sym2 W → ℝ)

theorem mc_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ H' : SimpleGraph W, H' ≤ H → ∀ _ : H' →g M,
      (∑ e : Sym2 W, H'.edgeSet.indicator ω e) ≤ b) : maxColorableWeight M H ω ≤ b := by
  classical
  unfold maxColorableWeight
  refine Real.sSup_le ?_ hb
  rintro t ⟨H', hH, ⟨g⟩, rfl⟩
  have := h H' hH g
  refine le_trans (le_of_eq ?_) this
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Set.indicator_apply]

theorem le_mc (hω : ∀ e, 0 ≤ ω e) (H' : SimpleGraph W) (hH : H' ≤ H) (g : H' →g M) :
    (∑ e : Sym2 W, H'.edgeSet.indicator ω e) ≤ maxColorableWeight M H ω := by
  classical
  unfold maxColorableWeight
  refine le_csSup ⟨∑ e : Sym2 W, ω e, ?_⟩ ⟨H', hH, ⟨g⟩, ?_⟩
  · rintro t ⟨H'', -, -, rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hω e
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Set.indicator_apply]

theorem mc_nonneg (hω : ∀ e, 0 ≤ ω e) : 0 ≤ maxColorableWeight M H ω := by
  unfold maxColorableWeight
  refine Real.sSup_nonneg ?_
  rintro t ⟨H'', -, -, rfl⟩
  exact Finset.sum_nonneg fun e _ => hω e

end mc

/-- Random colourings of `G` pulled back along a partial homomorphism. -/
theorem col_mul_le {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ} {p : ℝ}
    (hp : IsInteractivelyColorable G n p) {W : Type w} [Fintype W] (H : SimpleGraph W)
    (ω : Sym2 W → ℝ) (hω : ∀ e, 0 ≤ ω e) :
    p * maxColorableWeight G H ω ≤ maxColorableWeight (⊤ : SimpleGraph (Fin n)) H ω := by
  classical
  have h0 := mc_nonneg (⊤ : SimpleGraph (Fin n)) H ω hω
  rcases le_or_gt p 0 with hp0 | hp0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hp0 (mc_nonneg G H ω hω)) h0
  rw [mul_comm, ← le_div_iff₀ hp0]
  refine mc_le _ _ _ (div_nonneg h0 hp0.le) ?_
  intro H' hH g
  rw [le_div_iff₀ hp0]
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := (col_iff G n p).1 hp
  calc (∑ e : Sym2 W, H'.edgeSet.indicator ω e) * p
      ≤ ∑ e : Sym2 W, H'.edgeSet.indicator ω e * ∑ c, μ c * ind c (e.map g) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : e ∈ H'.edgeSet
        · rw [Set.indicator_of_mem he]
          refine mul_le_mul_of_nonneg_left (hμ _ ?_) (hω e)
          exact g.map_mem_edgeSet he
        · rw [Set.indicator_of_notMem he]; simp
    _ = ∑ c, μ c * ∑ e : Sym2 W, H'.edgeSet.indicator ω e * ind (c ∘ g) e := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        rw [ind_comp]; ring
    _ ≤ ∑ c, μ c * maxColorableWeight (⊤ : SimpleGraph (Fin n)) H ω := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hμ0 c)
        refine le_trans (le_of_eq ?_) (le_mc (⊤ : SimpleGraph (Fin n)) H ω hω
          (H' ⊓ (⊤ : SimpleGraph (Fin n)).comap (c ∘ g)) (le_trans inf_le_left hH)
          ⟨c ∘ g, fun h => h.2⟩)
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [SimpleGraph.edgeSet_inf]
        unfold ind
        by_cases h1 : e ∈ H'.edgeSet <;>
          by_cases h2 : e.map (c ∘ g) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet
        · rw [if_pos h2, Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_inter h1
            ((mem_comap _ _ _).2 h2)), mul_one]
        · rw [if_neg h2, mul_zero, Set.indicator_of_notMem]
          exact fun h => h2 ((mem_comap _ _ _).1 (Set.mem_of_mem_inter_right h))
        · rw [Set.indicator_of_notMem h1, zero_mul, Set.indicator_of_notMem]
          exact fun h => h1 (Set.mem_of_mem_inter_left h)
        · rw [Set.indicator_of_notMem h1, zero_mul, Set.indicator_of_notMem]
          exact fun h => h1 (Set.mem_of_mem_inter_left h)
    _ = maxColorableWeight (⊤ : SimpleGraph (Fin n)) H ω := by
        rw [← Finset.sum_mul, hμ1, one_mul]

/-- Von Neumann's minimax theorem for a finite matrix, from Sion's theorem. -/
theorem matrix_game {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : A → B → ℝ) :
    ∃ μ ∈ stdSimplex ℝ A, ∃ w ∈ stdSimplex ℝ B, ∃ t : ℝ,
      (∀ b, t ≤ ∑ a, μ a * M a b) ∧ ∀ a, (∑ b, w b * M a b) ≤ t := by
  classical
  let f : (B → ℝ) → (A → ℝ) → ℝ := fun w μ => ∑ a, ∑ b, μ a * w b * M a b
  have hX : (stdSimplex ℝ B).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary B)⟩
  have hY : (stdSimplex ℝ A).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary A)⟩
  have e1 : ∀ w μ, f w μ = ∑ b, w b * ∑ a, μ a * M a b := by
    intro w μ
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∀ w μ, f w μ = ∑ a, μ a * ∑ b, w b * M a b := by
    intro w μ
    simp only [f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have c1 : ∀ μ, Continuous fun w => f w μ := by intro μ; fun_prop
  have c2 : ∀ w, Continuous fun μ => f w μ := by intro w; fun_prop
  have l1 : ∀ μ, IsLinearMap ℝ fun w => f w μ := by
    intro μ
    constructor
    · intro x y
      simp only [e1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · intro r x
      simp only [e1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have l2 : ∀ w, IsLinearMap ℝ fun μ => f w μ := by
    intro w
    constructor
    · intro x y
      simp only [e2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · intro r x
      simp only [e2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  obtain ⟨w, hw, μ, hμ, h⟩ := Sion.exists_isSaddlePointOn (f := f) hX (convex_stdSimplex ℝ B)
    (isCompact_stdSimplex ℝ B) (fun μ _ => (c1 μ).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun μ _ => ((l1 μ).mk' _).convexOn (convex_stdSimplex ℝ B) |>.quasiconvexOn)
    (convex_stdSimplex ℝ A) hY (isCompact_stdSimplex ℝ A)
    (fun w _ => (c2 w).upperSemicontinuous.upperSemicontinuousOn _)
    (fun w _ => ((l2 w).mk' _).concaveOn (convex_stdSimplex ℝ A) |>.quasiconcaveOn)
  refine ⟨μ, hμ, w, hw, f w μ, fun b => ?_, fun a => ?_⟩
  · have := h _ (single_mem_stdSimplex ℝ b) μ hμ
    rw [e1 (Pi.single b 1)] at this
    simpa [Pi.single_apply] using this
  · have := h w hw _ (single_mem_stdSimplex ℝ a)
    rw [e2 w (Pi.single a 1)] at this
    simpa [Pi.single_apply] using this

theorem exists_edge {V : Type u} {G : SimpleGraph V} (hG : G ≠ ⊥) : ∃ e, e ∈ G.edgeSet := by
  by_contra h
  push Not at h
  exact hG (SimpleGraph.edgeSet_eq_empty.1 (Set.eq_empty_of_forall_notMem h))

/-- The optimal strategies of both sides. -/
theorem game {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (t : ℝ) (ω : Sym2 V → ℝ), IsInteractivelyColorable G n t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ e, 0 ≤ ω e) ∧ (∑ e, G.edgeSet.indicator ω e) = 1 ∧
      ∀ c : V → Fin n, (∑ e, G.edgeSet.indicator ω e * ind c e) ≤ t := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_edge hG
  haveI : Nonempty {e // e ∈ G.edgeSet} := ⟨⟨e₀, he₀⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ, w, hw, t, h1, h2⟩ :=
    matrix_game (A := V → Fin n) (B := {e // e ∈ G.edgeSet}) (fun c e => ind c e.1)
  let ω : Sym2 V → ℝ := fun e => if h : e ∈ G.edgeSet then w ⟨e, h⟩ else 0
  have hsum : ∀ F : Sym2 V → ℝ,
      (∑ e, G.edgeSet.indicator ω e * F e) = ∑ e : {e // e ∈ G.edgeSet}, w e * F e.1 := by
    intro F
    have a1 : (∑ e, G.edgeSet.indicator ω e * F e)
        = ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet), ω e * F e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ G.edgeSet
      · rw [Set.indicator_of_mem he, if_pos he]
      · rw [Set.indicator_of_notMem he, if_neg he, zero_mul]
    rw [a1, Finset.sum_subtype (p := fun e => e ∈ G.edgeSet) _ (by intro x; simp)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : ω e.1 = w e := by simp only [ω]; rw [dif_pos e.2]
    rw [this]
  refine ⟨t, ω, (col_iff G n t).2 ⟨μ, hμ.1, hμ.2, fun e he => h1 ⟨e, he⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (h2 (Classical.arbitrary _))
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hw.1 e) (ind_nonneg _ _)
  · refine le_trans (h1 ⟨e₀, he₀⟩) ?_
    rw [← hμ.2]
    refine Finset.sum_le_sum fun c _ => ?_
    exact mul_le_of_le_one_right (hμ.1 c) (ind_le_one _ _)
  · intro e
    simp only [ω]
    split_ifs with h
    · exact hw.1 _
    · exact le_rfl
  · have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; exact hw.2
  · intro c
    rw [hsum (ind c)]
    exact h2 c

theorem mc_self {V : Type u} [Fintype V] {G : SimpleGraph V} {ω : Sym2 V → ℝ}
    (hω : ∀ e, 0 ≤ ω e) (h1 : (∑ e, G.edgeSet.indicator ω e) = 1) :
    maxColorableWeight G G ω = 1 := by
  classical
  refine le_antisymm (mc_le _ _ _ zero_le_one ?_) ?_
  · intro H' hH _
    rw [← h1]
    refine Finset.sum_le_sum fun e _ => ?_
    exact Set.indicator_le_indicator_of_subset (SimpleGraph.edgeSet_mono hH) hω e
  · rw [← h1]
    exact le_mc G G ω hω G le_rfl SimpleGraph.Hom.id

theorem sep_bdd {A : Type v} {B : Type u} (M : SimpleGraph A) (N : SimpleGraph B) :
    BddBelow {r : ℝ | ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (ω : Sym2 W → ℝ),
    (∀ e, 0 ≤ ω e) ∧ 0 < maxColorableWeight N H ω ∧
      r = maxColorableWeight M H ω / maxColorableWeight N H ω} := by
  refine ⟨0, ?_⟩
  rintro r ⟨W, _, H, ω, hω, h, rfl⟩
  exact div_nonneg (mc_nonneg _ _ _ hω) h.le

/-- `s(K_n, G)` is the value of the game. -/
theorem sep_spec {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) {n : ℕ} (hn : 1 ≤ n) :
    IsInteractivelyColorable G n (separation (⊤ : SimpleGraph (Fin n)) G) ∧
    0 ≤ separation (⊤ : SimpleGraph (Fin n)) G ∧ separation (⊤ : SimpleGraph (Fin n)) G ≤ 1 ∧
    ∀ p, IsInteractivelyColorable G n p → p ≤ separation (⊤ : SimpleGraph (Fin n)) G := by
  classical
  obtain ⟨t, ω, ht, ht0, ht1, hω, hω1, hc⟩ := game hG hn
  have hself := mc_self hω hω1
  have hle : ∀ p, IsInteractivelyColorable G n p →
      p ≤ separation (⊤ : SimpleGraph (Fin n)) G := by
    intro p hp
    refine le_csInf ⟨_, V, inferInstance, G, ω, hω, by rw [hself]; exact one_pos, rfl⟩ ?_
    rintro r ⟨W, _, H, ω', hω', hpos, rfl⟩
    rw [le_div_iff₀ hpos]
    exact col_mul_le hp H ω' hω'
  have hge : separation (⊤ : SimpleGraph (Fin n)) G ≤ t := by
    refine le_trans (csInf_le (sep_bdd _ _)
      ⟨V, inferInstance, G, ω, hω, by rw [hself]; exact one_pos, rfl⟩) ?_
    rw [hself, div_one]
    refine mc_le _ _ _ ht0 ?_
    intro H' hH g
    refine le_trans (Finset.sum_le_sum fun e _ => ?_) (hc g)
    by_cases he : e ∈ H'.edgeSet
    · have h2 : e.map g ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := g.map_mem_edgeSet he
      rw [Set.indicator_of_mem he, Set.indicator_of_mem (SimpleGraph.edgeSet_mono hH he)]
      unfold ind
      rw [if_pos h2, mul_one]
    · rw [Set.indicator_of_notMem he]
      exact mul_nonneg (Set.indicator_nonneg (fun e _ => hω e) _) (ind_nonneg _ _)
  have heq : separation (⊤ : SimpleGraph (Fin n)) G = t := le_antisymm hge (hle t ht)
  refine ⟨heq ▸ ht, heq ▸ ht0, heq ▸ ht1, hle⟩

theorem col_mono {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ} {p q : ℝ} (h : p ≤ q)
    (hq : IsInteractivelyColorable G n q) : IsInteractivelyColorable G n p := by
  obtain ⟨μ, h0, h1, h2⟩ := hq
  exact ⟨μ, h0, h1, fun x y hxy => h.trans (h2 x y hxy)⟩

/-- The set whose infimum is `χ_{K_n}(G)`. -/
def covers {V : Type u} (G : SimpleGraph V) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ N k : ℕ, 0 < k ∧ r = (N : ℝ) / k ∧ ∃ X : Fin N → Set (Sym2 V),
    (∀ i, IsHCut (⊤ : SimpleGraph (Fin n)) G (X i)) ∧
      ∀ e ∈ G.edgeSet, k ≤ {i : Fin N | e ∈ X i}.ncard}

theorem mem_covers {V : Type u} {G : SimpleGraph V} {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → V → Fin n) {k : ℕ} (hk : 0 < k)
    (h : ∀ e ∈ G.edgeSet, (k : ℝ) ≤ ∑ i, ind (f i) e) :
    (Fintype.card ι : ℝ) / k ∈ covers G n := by
  classical
  let g := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, k, hk, rfl,
    fun i => {e | e ∈ G.edgeSet ∧ e.map (f (g i)) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet},
    fun i => ⟨f (g i), rfl⟩, ?_⟩
  intro e he
  have h1 := h e he
  rw [← Equiv.sum_comp g] at h1
  have h2 : (∑ i, ind (f (g i)) e) = (({i : Fin (Fintype.card ι) | e ∈ {e | e ∈ G.edgeSet ∧
      e.map (f (g i)) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}}.ncard : ℕ) : ℝ) := by
    rw [Set.ncard_eq_toFinset_card']
    unfold ind
    rw [Finset.sum_boole]
    congr 2
    ext i
    simp [he]
  rw [h2] at h1
  exact_mod_cast h1

/-- A cover gives a strategy. -/
theorem col_of_cover {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) {n N k : ℕ}
    (hk : 0 < k) (X : Fin N → Set (Sym2 V))
    (hX : ∀ i, IsHCut (⊤ : SimpleGraph (Fin n)) G (X i))
    (h : ∀ e ∈ G.edgeSet, k ≤ {i : Fin N | e ∈ X i}.ncard) :
    0 < N ∧ IsInteractivelyColorable G n ((k : ℝ) / N) := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_edge hG
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have := h e₀ he₀
      have h2 : {i : Fin 0 | e₀ ∈ X i} = ∅ := Set.eq_empty_of_isEmpty _
      rw [h2, Set.ncard_empty] at this
      omega
    · exact h0
  refine ⟨hN, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  choose f hf using hX
  have hsw : ∀ F : (V → Fin n) → ℝ,
      (∑ c, (∑ i, if f i = c then 1 / (N : ℝ) else 0) * F c) = ∑ i, 1 / (N : ℝ) * F (f i) := by
    intro F
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine (col_iff G n _).2 ⟨fun c => ∑ i, if f i = c then 1 / (N : ℝ) else 0, ?_, ?_, ?_⟩
  · intro c
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  · have := hsw (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp [hN'.ne']
  · intro e he
    rw [hsw (fun c => ind c e), ← Finset.mul_sum]
    have h2 : (∑ i, ind (f i) e) = (({i : Fin N | e ∈ X i}.ncard : ℕ) : ℝ) := by
      rw [Set.ncard_eq_toFinset_card']
      unfold ind
      rw [Finset.sum_boole]
      congr 2
      ext i
      simp [hf i, he]
    rw [h2, div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast h e he

/-- For two or more colours there is a cover. -/
theorem covers_nonempty {V : Type u} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n) :
    (covers G n).Nonempty := by
  classical
  refine ⟨_, mem_covers (ι := V → Fin n) (fun c => c) (k := 1) one_pos ?_⟩
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    have hxy : x ≠ y := G.ne_of_adj he
    let c : V → Fin n := fun z => if z = x then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hc : ind c s(x, y) = 1 := by
      rw [ind_mk, if_pos]
      simp [c, hxy.symm]
    push_cast
    rw [← hc]
    exact Finset.single_le_sum (f := fun c : V → Fin n => ind c s(x, y))
      (fun c _ => ind_nonneg _ _) (Finset.mem_univ c)

/-- A strategy gives covers whose ratio is as close as we like to the reciprocal. -/
theorem cover_le {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ} {s : ℝ} (hs : 0 < s)
    (h : IsInteractivelyColorable G n s) : sInf (covers G n) ≤ 1 / s := by
  classical
  obtain ⟨μ, h0, h1, h2⟩ := (col_iff G n s).1 h
  have hb : BddBelow (covers G n) := by
    refine ⟨0, ?_⟩
    rintro r ⟨N, k, _, rfl, _⟩
    positivity
  set K : ℝ := (Fintype.card (V → Fin n) : ℝ) with hK
  have hstep : ∀ M : ℕ, 0 < M → sInf (covers G n) * s ≤ 1 + K / M := by
    intro M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    let m : (V → Fin n) → ℕ := fun c => ⌈(M : ℝ) * μ c⌉₊
    have hk : 0 < ⌈(M : ℝ) * s⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hmem := mem_covers (G := G) (ι := Σ c : V → Fin n, Fin (m c)) (fun i => i.1)
      (k := ⌈(M : ℝ) * s⌉₊) hk (by
        intro e he
        have e1 : (∑ i : (Σ c : V → Fin n, Fin (m c)), ind i.1 e) = ∑ c, (m c : ℝ) * ind c e := by
          rw [Fintype.sum_sigma]
          simp
        have e2 : (∑ c, (m c : ℝ) * ind c e)
            = ((∑ c, m c * (if e.map c ∈ (⊤ : SimpleGraph (Fin n)).edgeSet then 1 else 0) : ℕ) : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold ind
          split_ifs <;> simp
        have e3 : (M : ℝ) * s ≤ ∑ c, (m c : ℝ) * ind c e := by
          refine le_trans (mul_le_mul_of_nonneg_left (h2 e he) hM'.le) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (ind_nonneg _ _)
        rw [e1, e2]
        rw [e2] at e3
        exact_mod_cast Nat.ceil_le.2 e3)
    have hcard : (Fintype.card (Σ c : V → Fin n, Fin (m c)) : ℝ) ≤ M + K := by
      rw [Fintype.card_sigma]
      push_cast
      calc (∑ c, (Fintype.card (Fin (m c)) : ℝ)) ≤ ∑ c, ((M : ℝ) * μ c + 1) := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [Fintype.card_fin]
            exact (Nat.ceil_lt_add_one (mul_nonneg hM'.le (h0 c))).le
        _ = M + K := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
            simp [hK]
    have hk' : (M : ℝ) * s ≤ (⌈(M : ℝ) * s⌉₊ : ℝ) := Nat.le_ceil _
    have hMs : 0 < (M : ℝ) * s := by positivity
    have hK0 : 0 ≤ K := by positivity
    have h3 : sInf (covers G n) ≤ (M + K) / (M * s) := by
      refine le_trans (csInf_le hb hmem) ?_
      exact div_le_div₀ (by positivity) hcard hMs hk'
    calc sInf (covers G n) * s ≤ (M + K) / (M * s) * s := mul_le_mul_of_nonneg_right h3 hs.le
      _ = 1 + K / M := by field_simp
  rw [le_div_iff₀ hs]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (K / ε)
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg hK0 hε.le) hM
  have hM0 : 0 < M := by exact_mod_cast hMpos
  refine (hstep M hM0).trans ?_
  have : K / M ≤ ε := by
    rw [div_le_iff₀ hMpos]
    rw [div_lt_iff₀ hε] at hM
    linarith
  linarith

theorem cover_spec {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) {n : ℕ}
    (hn : 2 ≤ n) :
    0 < separation (⊤ : SimpleGraph (Fin n)) G ∧
    cutCoveringNumber (⊤ : SimpleGraph (Fin n)) G = 1 / separation (⊤ : SimpleGraph (Fin n)) G := by
  obtain ⟨h1, -, -, h4⟩ := sep_spec hG (show 1 ≤ n by omega)
  have hpos : 0 < separation (⊤ : SimpleGraph (Fin n)) G := by
    obtain ⟨r, N, k, hk, -, X, hX, hc⟩ := covers_nonempty G hn
    obtain ⟨hN, hcol⟩ := col_of_cover hG hk X hX hc
    refine lt_of_lt_of_le ?_ (h4 _ hcol)
    positivity
  refine ⟨hpos, le_antisymm (cover_le hpos h1) ?_⟩
  refine le_csInf (covers_nonempty G hn) ?_
  rintro r ⟨N, k, hk, rfl, X, hX, hc⟩
  obtain ⟨hN, hcol⟩ := col_of_cover hG hk X hX hc
  have h5 := h4 _ hcol
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ hpos hk']
  rw [div_le_iff₀ hN'] at h5
  linarith

theorem not_col_small {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) {n : ℕ}
    (hn : n ≤ 1) {p : ℝ} (hp : 0 < p) : ¬ IsInteractivelyColorable G n p := by
  classical
  intro h
  obtain ⟨μ, -, -, h2⟩ := (col_iff G n p).1 h
  obtain ⟨e, he⟩ := exists_edge hG
  have h3 := h2 e he
  haveI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  have : (∑ c, μ c * ind c e) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [ind_mk, if_neg (by simpa using Subsingleton.elim (c x) (c y)), mul_zero]
  linarith

theorem sep_zero {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    separation (⊤ : SimpleGraph (Fin 0)) G ≤ 0 := by
  classical
  obtain ⟨t, ω, -, -, -, hω, hω1, -⟩ := game hG le_rfl
  have hself := mc_self hω hω1
  refine le_trans (csInf_le (sep_bdd _ _)
      ⟨V, inferInstance, G, ω, hω, by rw [hself]; exact one_pos, rfl⟩) ?_
  rw [hself, div_one]
  refine mc_le _ _ _ le_rfl ?_
  intro H' _ g
  obtain ⟨e, -⟩ := exists_edge hG
  induction e using Sym2.ind with
  | _ x y => exact (g x).elim0

theorem col_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    IsInteractivelyColorable G (Fintype.card V) 1 := by
  classical
  refine (col_iff G _ _).2 ⟨fun c => if c = Fintype.equivFin V then 1 else 0, ?_, ?_, ?_⟩
  · intro c; dsimp only; split_ifs <;> norm_num
  · simp
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      have hxy : x ≠ y := G.ne_of_adj he
      have h1 : (∑ c : V → Fin (Fintype.card V),
          (if c = Fintype.equivFin V then (1 : ℝ) else 0) * ind c s(x, y)) = 1 := by
        rw [Finset.sum_eq_single (⇑(Fintype.equivFin V))]
        · rw [if_pos rfl, ind_mk, if_pos (fun h => hxy ((Fintype.equivFin V).injective h)), one_mul]
        · intro c _ hc
          rw [if_neg hc, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      exact h1.ge

end MO365464

open OMA.S_mo_365464_c2 MO365464 in
theorem OMA.solution : type_of% @OMA.S_mo_365464_c2.main := by
  intro V _ G hG
  refine ⟨fun n hn => ?_, fun p hp0 hp1 => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sep_spec hG hn
    have hmax : maxThreshold G n = separation (⊤ : SimpleGraph (Fin n)) G :=
      IsGreatest.csSup_eq ⟨⟨h2, h3, h1⟩, fun p hp => h4 p hp.2.2⟩
    refine ⟨hmax ▸ h1, hmax, fun hn2 => ?_⟩
    rw [(cover_spec hG hn2).2, one_div_one_div, hmax]
  · have hS1 : {n : ℕ | p ≤ separation (⊤ : SimpleGraph (Fin n)) G}
        = {n : ℕ | IsInteractivelyColorable G n p} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        constructor
        · intro h
          have := sep_zero hG
          linarith
        · intro h
          exact absurd h (not_col_small hG (by omega) hp0)
      · obtain ⟨h1, h2, h3, h4⟩ := sep_spec hG h0
        exact ⟨fun h => col_mono h h1, h4 p⟩
    have hS2 : {n : ℕ | 2 ≤ n ∧ cutCoveringNumber (⊤ : SimpleGraph (Fin n)) G ≤ 1 / p}
        = {n : ℕ | IsInteractivelyColorable G n p} := by
      rw [← hS1]
      ext n
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hn, h⟩
        obtain ⟨h5, h6⟩ := cover_spec hG hn
        rw [h6] at h
        exact (one_div_le_one_div h5 hp0).1 h
      · intro h
        have hn : 2 ≤ n := by
          by_contra hlt
          have h7 : n ∈ {n : ℕ | IsInteractivelyColorable G n p} := by rw [← hS1]; exact h
          exact not_col_small hG (by omega) hp0 h7
        obtain ⟨h5, h6⟩ := cover_spec hG hn
        refine ⟨hn, ?_⟩
        rw [h6]
        exact (one_div_le_one_div h5 hp0).2 h
    have hleast : IsLeast {n : ℕ | IsInteractivelyColorable G n p}
        (interactiveChromaticNumber G p) :=
      ⟨Nat.sInf_mem ⟨Fintype.card V, col_mono hp1 (col_card G)⟩, fun n hn => Nat.sInf_le hn⟩
    rw [hS1, hS2]
    exact ⟨hleast, hleast⟩
