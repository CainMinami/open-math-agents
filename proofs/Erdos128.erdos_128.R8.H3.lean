import OMAReductions.R_Erdos128_erdos_128_R8

/-! # Exact amplification across the integer edge gap
Correct the integer fibre counts by two tags per fibre. An explicit uniform bound on the ordered
quadratic error, followed by two-coordinate concave pipage rounding, gives an actual integral half.
Since edges are counted integrally, an error of less than one edge cannot change the target.
The standard pipage calculation follows @bigdegenenergy #260573 and @damred #344721.
The induced-edge counting identity follows @iskamag's merged R2. -/
-- Credit: @prodypanda, @bigdegenenergy, @damred, @iskamag, @ashnewmanjones
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R1.H1.R3.lean
-- Credit: @damred

namespace OMA.P_Erdos128_erdos_128_R8_H3
section
namespace ErdosCycleFrame
open Finset SimpleGraph
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

variable {V:Type}[Fintype V][DecidableEq V]
end ErdosCycleFrame

end

section
namespace ErdosRealRounding
open Finset SimpleGraph
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding

end

section
namespace ErdosRealRounding
open Finset SimpleGraph
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1))  ≤  m →
      (∀ v, 0  ≤  x v ∧ x v  ≤  1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ)  ≤ 
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F  ≤  m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F  ≤  m by omega) hbox hsum
    · have hF2 : 2  ≤  #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1  ≤  t → t  ≤  d2 → ∀ v, 0  ≤  step t v ∧ step t v  ≤  1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1  ≤  x a := min_le_left (x a) (1 - x b)
          have h2 : d2  ≤  1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1  ≤  1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2  ≤  x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1))  ≤  m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F'  ≤  m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0  ≤  c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2  ≤  (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0  ≤  2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1)  ≤  Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2  ≤  Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding

end

section
namespace ErdosRealRounding
open Finset SimpleGraph
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0 ≤  L)
    (hbox : ∀ v, 0  ≤  x v ∧ x v  ≤  1) (hm:(Fintype.card V:ℝ)/2 ≤ ∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0)  ≤  2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ) ≤  L := by
  have hh : (2:ℕ)*(Fintype.card V/2)  ≤  Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ) ≤  (Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ) ≤ ∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c  ≤  1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0  ≤  y v ∧ y v  ≤  1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0)  ≤ 
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c  ≤  1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding

end

section
namespace ErdosUniversalMatch27
open Finset SimpleGraph
lemma amplify {n N:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj](a:Fin n→ℕ)
 (cap:∀i,a i ≤  N)(size:200*n^2 ≤  N)(mass:(N+2)*n ≤ 2*((∑u,a u)+2*n))
 (cost:25*(∑u,∑v,if G.Adj u v then a u*a v else 0) ≤  (N+2)^2*n^2):
 ∃S:Finset (Fin n),S.card=n/2 ∧ 50*(G.induce (S:Set (Fin n))).edgeSet.ncard ≤  n^2:=by
 let D:ℝ:=(N:ℝ)+2
 let w(i:Fin n):ℝ:=((a i:ℝ)+2)/D
 have dpos:0<D:=by dsimp[D];positivity
 have box(i:Fin n):0 ≤  w i ∧ w i ≤ 1:=by
  have h:(a i:ℝ) ≤  N:=by exact_mod_cast cap i
  constructor
  · exact div_nonneg (by positivity) dpos.le
  · apply (div_le_one dpos).mpr;dsimp[D];linarith
 have sums:(∑i,w i)=((∑i,(a i:ℝ))+2*n)/D:=by dsimp only[w];rw[←Finset.sum_div];simp[sum_add_distrib,mul_comm]
 have hm:(Fintype.card (Fin n):ℝ)/2 ≤ ∑i,w i:=by
  rw[sums];apply (le_div_iff₀ dpos).mpr
  have h:((N:ℝ)+2)*n ≤ 2*((∑i,(a i:ℝ))+2*n):=by exact_mod_cast mass
  dsimp[D];simp only[Fintype.card_fin];linarith
 let C:ℝ:=∑u,∑v,if G.Adj u v then w u*w v else 0
 let E:ℝ:=∑u,∑v,if G.Adj u v then (a u:ℝ)*a v else 0
 have hcost:(25:ℝ)*E ≤  D^2*n^2:=by dsimp[E,D];exact_mod_cast cost
 have per (u v:Fin n):D^2*(if G.Adj u v then w u*w v else 0) ≤ 
     (if G.Adj u v then (a u:ℝ)*a v else 0)+(4*(N:ℝ)+4):=by
  by_cases uv:G.Adj u v
  · simp only[uv,if_true];have hu:(a u:ℝ) ≤  N:=by exact_mod_cast cap u
    have hv:(a v:ℝ) ≤  N:=by exact_mod_cast cap v
    have cancel:D^2*(w u*w v)=((a u:ℝ)+2)*((a v:ℝ)+2):=by dsimp[w];field_simp
    rw[cancel];nlinarith only[hu,hv]
  · simp only[uv,if_false,mul_zero,zero_add];positivity
 have total:D^2*C ≤  E+(n:ℝ)^2*(4*(N:ℝ)+4):=calc
   D^2*C=∑u,∑v,D^2*(if G.Adj u v then w u*w v else 0):=by simp[C,mul_sum]
   _ ≤ ∑u:Fin n,∑v:Fin n,((if G.Adj u v then (a u:ℝ)*a v else 0)+(4*(N:ℝ)+4)):=sum_le_sum (fun u _=>sum_le_sum (fun v _=>per u v))
   _=E+(n:ℝ)^2*(4*(N:ℝ)+4):=by simp[E,sum_add_distrib];ring
 have hn:(200:ℝ)*n^2 ≤  N:=by exact_mod_cast size
 have z:=mul_le_mul_of_nonneg_right hn (show 0 ≤  (N:ℝ)+1 by positivity)
 have error:(50:ℝ)*(n^2*(4*(N:ℝ)+4)) ≤  D^2:=by dsimp[D];nlinarith only[z,Nat.cast_nonneg (α:=ℝ) N]
 have small:C ≤ 2*((2*(n:ℝ)^2+1)/100):=by
  apply le_of_mul_le_mul_left (a:=D^2) _ (sq_pos_of_pos dpos)
  nlinarith only[total,hcost,error]
 obtain ⟨S,hs,he⟩:=ErdosRealRounding.round_to G w ((2*(n:ℝ)^2+1)/100) (by positivity) box hm small
 refine ⟨S,by simpa using hs,?_⟩
 have fin:100*(G.induce (S:Set (Fin n))).edgeSet.ncard ≤ 2*n^2+1:=by
  exact_mod_cast (show (100:ℝ)*(G.induce (S:Set (Fin n))).edgeSet.ncard ≤ 2*(n:ℝ)^2+1 by linarith)
 omega
end ErdosUniversalMatch27

end


section
namespace ErdosUniversalFileable27
open Matrix Finset SimpleGraph
lemma ordered {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](T:Finset V):
 (∑u:V,∑v:V,if G.Adj u v then (if u∈T then (1:ℕ) else 0)*(if v∈T then 1 else 0) else 0)=2*(G.induce (T:Set V)).edgeSet.ncard:=by
 rw[ErdosCycleFrame.two_mul_induce_edgeSet_ncard]
 let indicatorEdge (u v:V):ℕ:=if G.Adj u v then (if u∈T then 1 else 0)*(if v∈T then 1 else 0) else 0
 change (∑u,∑v,indicatorEdge u v)=_
 calc
  (∑u,∑v,indicatorEdge u v)=∑u∈T,∑v,indicatorEdge u v:=by symm;apply sum_subset (subset_univ T);intro u _ hu;simp [indicatorEdge,hu]
  _=_:=by
   apply sum_congr rfl;intro u hu
   have eq(v:V):indicatorEdge u v=if v∈T.filter (G.Adj u) then 1 else 0:=by
    by_cases hv:v∈T <;>by_cases adj:G.Adj u v <;>simp[indicatorEdge,hu,hv,adj]
   simp_rw[eq];simp;congr 1;ext v;simp
lemma project {n N:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 (J:SimpleGraph ((Fin n×Fin N)⊕(Fin n⊕Fin n))) [DecidableRel J.Adj]
 (old:∀u v:Fin n,∀i j:Fin N,G.Adj u v → J.Adj (.inl (u,i)) (.inl (v,j))) (T:Finset ((Fin n×Fin N)⊕(Fin n⊕Fin n))):
 ∃a:Fin n→ℕ,(∀u,a u ≤  N) ∧ T.card ≤  (∑u,a u)+2*n ∧
 (∑u,∑v,if G.Adj u v then a u*a v else 0) ≤ 2*(J.induce (T:Set _)).edgeSet.ncard:=by
 let t(v:(Fin n×Fin N)⊕(Fin n⊕Fin n)):ℕ:=if v∈T then 1 else 0
 let a(u:Fin n):ℕ:=∑i:Fin N,t (.inl (u,i))
 have low(v):t v ≤ 1:=by dsimp[t];split <;>omega
 have sumb {k:ℕ} (f:Fin k→((Fin n×Fin N)⊕(Fin n⊕Fin n))):(∑j,t (f j)) ≤  k:=calc
  _ ≤  ∑_j:Fin k,(1:ℕ):=sum_le_sum (fun j _=>low _)
  _=k:=by simp
 refine ⟨a,fun u=>sumb (fun i=>Sum.inl (u,i)),?_,?_⟩
 · have mass : (∑v,t v)=T.card:=by simp[t]
   rw[←mass,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type]
   have b0:=sumb (fun i:Fin n=>Sum.inr (Sum.inl i));have b1:=sumb (fun i:Fin n=>Sum.inr (Sum.inr i));dsimp only [a];omega
 · let e(u v:(Fin n×Fin N)⊕(Fin n⊕Fin n)):ℕ:=if J.Adj u v then t u*t v else 0
   have ext (x y:Fin n×Fin N) : (if G.Adj x.1 y.1 then t (.inl x)*t (.inl y) else 0) ≤  e (.inl x) (.inl y):=by
    by_cases h:G.Adj x.1 y.1
    · have h':J.Adj (.inl x) (.inl y):=old _ _ _ _ h;simp[h,h',e]
    · simp [h]
   have eq : (∑u,∑v,if G.Adj u v then a u*a v else 0)=
       ∑x:Fin n×Fin N,∑y:Fin n×Fin N,if G.Adj x.1 y.1 then t (.inl x)*t (.inl y) else 0:=by
    rw[Fintype.sum_prod_type];apply sum_congr rfl;intro u _
    simp_rw[Fintype.sum_prod_type];rw[sum_comm];apply sum_congr rfl;intro v _
    by_cases uv:G.Adj u v
    · simp only [uv,if_true,a,sum_mul,mul_sum];rw[sum_comm]
    · simp only [uv,if_false,sum_const_zero]
   rw[eq,←ordered];change _ ≤ ∑x,∑y,e x y
   apply le_trans (sum_le_sum (fun x _=>sum_le_sum (fun y _=>ext x y)))
   rw[Fintype.sum_sum_type];apply Nat.le_trans _ (Nat.le_add_right _ _)
   apply sum_le_sum;intro x _;rw[Fintype.sum_sum_type];apply Nat.le_add_right
end ErdosUniversalFileable27
end
end OMA.P_Erdos128_erdos_128_R8_H3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8.H3 := by
 intro n N G _ J _ old size T mass cost
 obtain ⟨a,cap,ma,ce⟩:=OMA.P_Erdos128_erdos_128_R8_H3.ErdosUniversalFileable27.project G J old T
 have mh:(N+2)*n ≤ 2*((∑u,a u)+2*n):=by omega
 have eh:(25:ℕ)*(∑u,∑v,if G.Adj u v then a u*a v else 0) ≤ (N+2)^2*n^2:=by
  have le:=Nat.mul_le_mul_left 25 ce
  rw[←Nat.mul_assoc]at le
  rw[←Nat.mul_pow];exact le.trans cost
 exact OMA.P_Erdos128_erdos_128_R8_H3.ErdosUniversalMatch27.amplify G a cap size mh eh
