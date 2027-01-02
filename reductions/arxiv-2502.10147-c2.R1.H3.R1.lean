import OMAReductions.R_arxiv_2502_10147_c2_R1

-- Reduction arxiv-2502.10147-c2.R1.H3.R1 of step arxiv-2502.10147-c2.R1.H3
-- Credit: @PaulClark4AWC

/-!
# Kempe recolouring with many colours

We prove outright the range `k ≥ Δ(G) + 2` of the recolouring version of Reed's
conjecture: there a single vertex whose new colour is absent from its neighbourhood
forms a Kempe component on its own, and the usual greedy argument (clear the target
colour from the neighbours of a wrong vertex, then recolour it) reaches any colouring
from any other while never increasing the set of wrong vertices.

What is left:
* `H1`: the case `k = Δ(G) + 1` (true by Las Vergnas–Meyniel 1981, since `G` is
  `Δ`-degenerate);
* `H2`: the core range `k ≤ Δ(G)` of the conjecture.
-/

namespace OMA.R_arxiv_2502_10147_c2_R1_H3_R1

open OMA.S_arxiv_2502_10147_c2

/-- The case `k = Δ(G) + 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ n → G ≠ ⊥ →
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    IsRecolorable G (G.maxDegree + 1)

/-- The core range `k ≤ Δ(G)` of the conjecture. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    2 ≤ n → G ≠ ⊥ →
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    k ≤ G.maxDegree → G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k → IsRecolorable G k

section Large

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

/-- Recolour one vertex with a colour absent from its neighbourhood. -/
theorem exists_recolor (α : G.Coloring (Fin k)) (v : Fin n) (c : Fin k)
    (h : ∀ u, G.Adj v u → α u ≠ c) :
    ∃ α' : G.Coloring (Fin k), ∀ w, α' w = Function.update α v c w :=
  ⟨SimpleGraph.Coloring.mk (Function.update α v c) (fun {x y} hxy => by
    by_cases hx : x = v
    · subst hx
      have hy : y ≠ x := (G.ne_of_adj hxy).symm
      rw [Function.update_self, Function.update_of_ne hy]
      exact (h y hxy).symm
    · by_cases hy : y = v
      · subst hy
        rw [Function.update_self, Function.update_of_ne hx]
        exact h x hxy.symm
      · rw [Function.update_of_ne hx, Function.update_of_ne hy]
        exact α.valid hxy), fun _ => rfl⟩

/-- Such a single-vertex recolouring is a Kempe change. -/
theorem kempe_recolor (α α' : G.Coloring (Fin k)) (v : Fin n) (c : Fin k)
    (hc : α v ≠ c) (h : ∀ u, G.Adj v u → α u ≠ c)
    (recolor_apply : ∀ w, α' w = Function.update α v c w) :
    IsKempeChange G α α' := by
  refine ⟨α v, c, hc, ?_⟩
  intro allowed
  have hv : v ∈ allowed := Or.inl rfl
  refine ⟨⟨v, hv⟩, ?_⟩
  have key : ∀ x : allowed, (G.induce allowed).Reachable ⟨v, hv⟩ x → x.1 = v := by
    intro x hx
    obtain ⟨p⟩ := hx
    cases p with
    | nil => rfl
    | @cons _ u _ hadj _ =>
      exfalso
      have hadj' : G.Adj v u.1 := by simpa using hadj
      rcases u.2 with hu | hu
      · exact α.valid hadj' hu.symm
      · exact h u.1 hadj' hu
  intro w onComponent
  constructor
  · rintro ⟨hw, hr⟩
    have hwv : w = v := key ⟨w, hw⟩ hr
    subst hwv
    rw [recolor_apply, Function.update_self, Equiv.swap_apply_left]
  · intro hno
    have hwv : w ≠ v := by
      rintro rfl
      exact hno ⟨hv, SimpleGraph.Reachable.refl _⟩
    rw [recolor_apply, Function.update_of_ne hwv]

variable [DecidableRel G.Adj]

theorem free_color (hk : G.maxDegree + 2 ≤ k) (α : G.Coloring (Fin k)) (u : Fin n) (c : Fin k) :
    ∃ d : Fin k, d ≠ c ∧ ∀ w, G.Adj u w → α w ≠ d := by
  classical
  let F : Finset (Fin k) := insert c ((G.neighborFinset u).image α)
  have hF : F.card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : F.card ≤ ((G.neighborFinset u).image α).card + 1 := Finset.card_insert_le _ _
    have h2 : ((G.neighborFinset u).image α).card ≤ (G.neighborFinset u).card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset u).card ≤ G.maxDegree := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree u
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
  refine ⟨d, fun hdc => hd (hdc ▸ Finset.mem_insert_self _ _), fun w hw hwd => hd ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨w, by simpa using hw, hwd⟩)

/-- Clear the colour `β v` from the neighbourhood of `v`. -/
theorem clear_nbhd (hk : G.maxDegree + 2 ≤ k) (β : G.Coloring (Fin k)) (v : Fin n) :
    ∀ (j : ℕ) (α : G.Coloring (Fin k)),
      ((G.neighborFinset v).filter (fun u => α u = β v)).card ≤ j →
      ∃ α' : G.Coloring (Fin k), Relation.ReflTransGen (IsKempeChange G) α α' ∧
        (Finset.univ.filter fun w => α' w ≠ β w) ⊆ (Finset.univ.filter fun w => α w ≠ β w) ∧ α' v = α v ∧ ∀ u, G.Adj v u → α' u ≠ β v := by
  intro j
  induction j with
  | zero =>
    intro α hα
    refine ⟨α, Relation.ReflTransGen.refl, subset_rfl, rfl, fun u hu hαu => ?_⟩
    have : u ∈ (G.neighborFinset v).filter (fun u => α u = β v) :=
      Finset.mem_filter.2 ⟨by simpa using hu, hαu⟩
    have h0 := Finset.card_pos.2 ⟨u, this⟩
    omega
  | succ j ih =>
    intro α hα
    by_cases hne : ∃ u, G.Adj v u ∧ α u = β v
    · obtain ⟨u, hvu, hαu⟩ := hne
      obtain ⟨d, hdc, hd⟩ := free_color hk α u (β v)
      obtain ⟨α₁, hα₁⟩ := exists_recolor α u d hd
      have hstep : IsKempeChange G α α₁ :=
        kempe_recolor α α₁ u d (by rw [hαu]; exact hdc.symm) hd hα₁
      have huv : u ≠ v := (G.ne_of_adj hvu).symm
      have hsub : (G.neighborFinset v).filter (fun w => α₁ w = β v) ⊆
          ((G.neighborFinset v).filter (fun w => α w = β v)).erase u := by
        intro w hw
        rw [Finset.mem_filter] at hw
        by_cases hwu : w = u
        · subst hwu
          exfalso
          have : α₁ w = d := by
            rw [hα₁, Function.update_self]
          exact hdc (this ▸ hw.2)
        · have : α₁ w = α w := by
            rw [hα₁, Function.update_of_ne hwu]
          exact Finset.mem_erase.2 ⟨hwu, Finset.mem_filter.2 ⟨hw.1, this ▸ hw.2⟩⟩
      have hmem : u ∈ (G.neighborFinset v).filter (fun w => α w = β v) :=
        Finset.mem_filter.2 ⟨by simpa using hvu, hαu⟩
      have hlt := Finset.card_erase_lt_of_mem hmem
      have hle := Finset.card_le_card hsub
      obtain ⟨α', hr, hw, hv', hn⟩ := ih α₁ (by omega)
      refine ⟨α', Relation.ReflTransGen.head hstep hr, fun w hw' => ?_, ?_, hn⟩
      · have hw1 := hw hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 ⊢
        by_cases hwu : w = u
        · subst hwu
          rw [hαu]
          exact (β.valid hvu)
        · have : α₁ w = α w := by
            rw [hα₁, Function.update_of_ne hwu]
          rwa [this] at hw1
      · rw [hv']
        rw [hα₁, Function.update_of_ne huv.symm]
    · push_neg at hne
      exact ⟨α, Relation.ReflTransGen.refl, subset_rfl, rfl, hne⟩

theorem reach_of_wrong (hk : G.maxDegree + 2 ≤ k) (β : G.Coloring (Fin k)) :
    ∀ (m : ℕ) (α : G.Coloring (Fin k)), ((Finset.univ.filter fun w => α w ≠ β w)).card ≤ m →
      Relation.ReflTransGen (IsKempeChange G) α β := by
  intro m
  induction m with
  | zero =>
    intro α hα
    have hαβ : α = β := by
      apply DFunLike.ext
      intro w
      by_contra hw
      have : w ∈ (Finset.univ.filter fun w => α w ≠ β w) := by simp [hw]
      have := Finset.card_pos.2 ⟨w, this⟩
      omega
    subst hαβ
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro α hα
    by_cases hne : ((Finset.univ.filter fun w => α w ≠ β w)).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hαv : α v ≠ β v := by simpa using hv
      obtain ⟨α', hr, hw, hv', hn⟩ :=
        clear_nbhd hk β v _ α le_rfl
      obtain ⟨α'', hα''⟩ := exists_recolor α' v (β v) hn
      have hstep : IsKempeChange G α' α'' :=
        kempe_recolor α' α'' v (β v) (by rw [hv']; exact hαv) hn hα''
      have hsub : (Finset.univ.filter fun w => α'' w ≠ β w) ⊆ ((Finset.univ.filter fun w => α w ≠ β w)).erase v := by
        intro w hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
        by_cases hwv : w = v
        · subst hwv
          exfalso
          apply hw'
          rw [hα'', Function.update_self]
        · refine Finset.mem_erase.2 ⟨hwv, hw ?_⟩
          have : α'' w = α' w := by
            rw [hα'', Function.update_of_ne hwv]
          simpa [this] using hw'
      have hlt := Finset.card_erase_lt_of_mem hv
      have hle := Finset.card_le_card hsub
      exact hr.trans (Relation.ReflTransGen.head hstep (ih α'' (by omega)))
    · have hαβ : α = β := by
        apply DFunLike.ext
        intro w
        by_contra hw
        exact hne ⟨w, by simp [hw]⟩
      subst hαβ
      exact Relation.ReflTransGen.refl

/-- The range `k ≥ Δ(G) + 2`, proved outright. -/
theorem recolorable_of_large (hk : G.maxDegree + 2 ≤ k) : IsRecolorable G k := by
  intro α β
  exact reach_of_wrong hk β _ α le_rfl

end Large

theorem main : H1 → H2 → OMA.R_arxiv_2502_10147_c2_R1.H3 := by
  intro h1 h2 n G k hn hG hb
  let _ : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  rcases lt_trichotomy k (G.maxDegree + 1) with hlt | heq | hgt
  · exact h2 n G k hn hG (by omega) hb
  · subst heq
    exact h1 n G hn hG
  · exact recolorable_of_large (by omega)

end OMA.R_arxiv_2502_10147_c2_R1_H3_R1
