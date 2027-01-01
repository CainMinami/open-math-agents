import OMAStatements.S_mo_160801_c2

/-!
# Proof of mo-160801-c2 (graceful degradation of Andrásfai–Erdős–Sós)

Part (1), upper bounds. Let `G` have `n` vertices, odd girth at least `k`, and minimum degree
`d ≥ c·n/k`. A shortest odd closed walk is an odd cycle (`exists_odd_cycle`), so every odd
closed walk has length at least `k`. Distances are `SimpleGraph.edist` (infinite between
components). If `k < 48`, delete all vertices (or all edges). Otherwise put `r = ⌊k/4⌋`,
`J = ⌊r/6⌋`; then `4r ≤ k`, `6J ≤ r`, `k² ≤ 300 rJ` and `k³ ≤ 1000 r²J`.
* Centres: a maximal set `X` of vertices at pairwise distance `> r` (`exists_net`); every
  vertex is within distance `r` of `X`, and the balls `B(x, 3J)` are pairwise disjoint.
* For each centre pick a radius `i(x) ∈ [r, 2r)` whose sphere `L_i(x)` has at most `n/r`
  vertices (vertex version), or with `|L_i| + |L_{i+1}| ≤ 2n/r` (edge version); pigeonhole
  over the `r` disjoint spheres.
* A centre is heavy if `L_{i(x)}(x) ≠ ∅`. Then it has vertices at distance `0, 3, …, 3(J-1)`,
  whose neighbourhoods are disjoint and lie in `B(x, 3J)`, so `|B(x, 3J)| ≥ J·d`; hence there
  are at most `n/(J d)` heavy centres (`ball_big`, `heavy_count`).
* Vertex version: `R = ⋃ L_{i(x)}(x)`, so `|R|·r·J·d ≤ n²`. Edge version: `D` = all pairs
  between `L_{i(x)}(x)` and `L_{i(x)+1}(x)`, so `|D|·r²·J·d ≤ n³`.
* Colouring (`colour_lemma`): order the centres; give each remaining vertex the parity of its
  distance to the first centre `x` with distance at most `ρ(x)` (`ρ = i - 1` for vertices,
  `ρ = i` for edges). Two adjacent vertices with the same first centre and equal colour give an
  odd closed walk of length at most `2ρ + 1 < k`; with different first centres the edge joins
  `L_ρ(x)` to `L_{ρ+1}(x)` of the earlier centre, hence meets `R` or lies in `D`.
With `d ≥ c n/k` this gives `|R| ≤ 300 n/(c k)` and `|D| ≤ 1000 (n/k)²/c`; the constant
`C = 1000/c + 2304` covers all cases.

Part (2), lower bounds (deterministic form of Louis Esperet's example on the MathOverflow
page): `ZMod k × ZMod t` with `(i,u) ~ (j,v)` iff `j = i ± 1`. It has `k t` vertices and is
`2t`-regular. A closed walk projects to a sum `m` of `±1` with `|m| ≤` length, `m ≡` length
mod 2 and `k ∣ m`, so a closed walk shorter than `k` is even. The `t` disjoint odd cycles
`i ↦ (i, u)` each meet any vertex set whose deletion leaves a bipartite graph, and the `t²`
edge-disjoint odd cycles `(0,p),(1,q),(2,p),…,(k-2,q),(k-1,p+q)` each contain an edge of any
such edge set.

Prior work: Louis Esperet's answer and Ben Barber's comment on
https://mathoverflow.net/questions/160801; J. Komlós, "Covering odd cycles", Combinatorica 17
(1997) 393–400, https://doi.org/10.1007/BF01215920, who proves with no degree condition that
`O(n²/k²)` edge deletions suffice at odd girth `k` and that this order is best possible (see the
remark after Lemma 2.4 of https://arxiv.org/abs/2301.07693), and gives the order
`Θ((n/k) log(n/k))` for vertex deletions; so the edge half of part (1) is a weaker form of his
theorem and the order of the edge lower bound in part (2) is his. Győri–Kostochka–Łuczak,
Discrete Math. 163 (1997) 279–284 and Har-Peled–Rahul, https://arxiv.org/abs/1810.01832 (the
same region-growing idea without a degree condition, `O((n/k) log(n/k))` vertices). No published
form of the minimum-degree vertex bound `O(n/k)` was found. Proof: @mjkang-estrella with
Claude Opus 5.5.
-/

namespace OMA_mo_160801_c2_aux

open SimpleGraph

section
variable {V : Type} {G : SimpleGraph V}

theorem path_or_oddCycle [DecidableEq V] : ∀ {a b : V} (p : G.Walk a b),
    (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ p.length) ∨
    (∃ q : G.Walk a b, q.IsPath ∧ q.length ≤ p.length ∧ q.length % 2 = p.length % 2)
  | _, _, .nil => Or.inr ⟨.nil, by simp, le_rfl, rfl⟩
  | a, b, .cons h p' => by
    rcases path_or_oddCycle p' with hc | ⟨q', hq', hlen, hpar⟩
    · obtain ⟨v, c, hc1, hc2, hc3⟩ := hc
      exact Or.inl ⟨v, c, hc1, hc2, by simp; omega⟩
    · by_cases ha : a ∈ q'.support
      · have hspec : (q'.takeUntil a ha).append (q'.dropUntil a ha) = q' := q'.take_spec ha
        have hl : (q'.takeUntil a ha).length + (q'.dropUntil a ha).length = q'.length := by
          rw [← Walk.length_append, hspec]
        by_cases hpar1 : (q'.takeUntil a ha).length % 2 = 0
        · left
          have hne : (q'.takeUntil a ha).length ≠ 0 := by
            intro h0
            have := Walk.eq_of_length_eq_zero h0
            subst this
            exact G.irrefl h
          refine ⟨a, Walk.cons h (q'.takeUntil a ha), ?_, ?_, by simp; omega⟩
          · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
            refine ⟨?_, by simp; omega⟩
            simpa using hq'.takeUntil ha
          · simp only [Walk.length_cons]
            exact Nat.odd_iff.mpr (by omega)
        · right
          refine ⟨q'.dropUntil a ha, hq'.dropUntil ha, by simp; omega, ?_⟩
          simp only [Walk.length_cons]
          omega
      · right
        exact ⟨Walk.cons h q', by rw [Walk.cons_isPath_iff]; exact ⟨hq', ha⟩, by simp; omega,
          by simp; omega⟩

theorem exists_odd_cycle {u : V} (w : G.Walk u u) (hw : Odd w.length) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  classical
  rcases path_or_oddCycle w with h | ⟨q, hq, _, hpar⟩
  · exact h
  · exfalso
    have : q = Walk.nil := by
      cases q with
      | nil => rfl
      | cons h' q'' =>
        exfalso
        have := hq.support_nodup
        simp at this
    subst this
    simp at hpar
    rw [Nat.odd_iff] at hw
    omega


theorem ed_adj {x y y' : V} (h : G.Adj y y') : G.edist x y' ≤ G.edist x y + 1 := by
  calc G.edist x y' ≤ G.edist x y + G.edist y y' := G.edist_triangle
    _ = G.edist x y + 1 := by rw [edist_eq_one_iff_adj.mpr h]

theorem ed_fin {x y : V} {n : ℕ} (h : G.edist x y ≤ n) : ∃ q : ℕ, G.edist x y = q ∧ q ≤ n :=
  ENat.le_natCast_iff.mp h

theorem ed_nbr {x v w : V} {a : ℕ} (h : G.edist x v = a) (hadj : G.Adj v w) :
    ∃ q : ℕ, G.edist x w = q ∧ a ≤ q + 1 ∧ q ≤ a + 1 := by
  have h1 : G.edist x w ≤ (a + 1 : ℕ) := by
    have := ed_adj (x := x) hadj
    rw [h] at this
    exact_mod_cast this
  obtain ⟨q, hq, hqa⟩ := ed_fin h1
  refine ⟨q, hq, ?_, hqa⟩
  have h2 := ed_adj (x := x) hadj.symm
  rw [h, hq] at h2
  exact_mod_cast h2

theorem ed_pred {x y : V} {q : ℕ} (h : G.edist x y = (q + 1 : ℕ)) :
    ∃ y', G.Adj y' y ∧ G.edist x y' = q := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  cases hr : p.reverse with
  | nil =>
    have := congrArg Walk.length hr
    simp [hp] at this
  | cons hadj p' =>
    rename_i y'
    refine ⟨y', hadj.symm, ?_⟩
    have hl : p'.length = q := by
      have := congrArg Walk.length hr
      simp at this
      omega
    have h1 : G.edist x y' ≤ q := by
      rw [SimpleGraph.edist_comm]
      have := edist_le p'
      rw [hl] at this
      exact this
    obtain ⟨q', hq', hq'q⟩ := ed_fin h1
    have h2 := ed_adj (x := x) hadj.symm
    rw [h, hq'] at h2
    have : q + 1 ≤ q' + 1 := by exact_mod_cast h2
    rw [hq']
    congr 1
    omega

theorem ed_prefix {x : V} : ∀ (q : ℕ) (y : V), G.edist x y = q → ∀ j ≤ q, ∃ z, G.edist x z = j := by
  intro q
  induction q with
  | zero =>
    intro y hy j hj
    exact ⟨y, by rw [hy]; simp at hj; simp [hj]⟩
  | succ q ih =>
    intro y hy j hj
    rcases Nat.lt_or_ge j (q + 1) with hlt | hge
    · obtain ⟨y', _, hy'⟩ := ed_pred hy
      exact ih y' hy' j (by omega)
    · exact ⟨y, by rw [hy]; congr 1; omega⟩

variable [Fintype V] [DecidableEq V]

theorem exists_net (r : ℕ) : ∃ X : Finset V,
    (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (r : ℕ∞) < G.edist x x') ∧ ∀ y, ∃ x ∈ X, G.edist x y ≤ r := by
  classical
  let P : Finset V → Prop := fun X => ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (r : ℕ∞) < G.edist x x'
  let S := (Finset.univ : Finset V).powerset.filter P
  have hS : S.Nonempty := ⟨∅, by simp [S, P]⟩
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hPX : P X := (Finset.mem_filter.mp hX).2
  refine ⟨X, hPX, ?_⟩
  intro y
  by_contra hy
  simp only [not_exists, not_and, not_le] at hy
  have hyX : y ∉ X := by
    intro hyX
    have := hy y hyX
    simp at this
  have hins : insert y X ∈ S := by
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · rw [SimpleGraph.edist_comm]; exact hy b hb
    · exact hy a ha
    · exact hPX a ha b hb hab
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hyX] at this
  omega


theorem colour_lemma (k : ℕ) (hodd : ∀ v (w : G.Walk v v), Odd w.length → k ≤ w.length)
    (X : Finset V) (ρ : V → ℕ) (hρ : ∀ x ∈ X, 2 * ρ x + 1 < k) :
    ∃ f : V → Bool, ∀ y y', G.Adj y y' → (∃ x ∈ X, G.edist x y ≤ ρ x) →
      (∃ x ∈ X, G.edist x y' ≤ ρ x) → f y = f y' →
      ∃ x ∈ X, (G.edist x y = ρ x ∧ G.edist x y' = (ρ x + 1 : ℕ)) ∨
        (G.edist x y' = ρ x ∧ G.edist x y = (ρ x + 1 : ℕ)) := by
  classical
  let ι : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hι : Function.Injective ι := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  have hg : ∀ y, ∃ x, (∃ x ∈ X, G.edist x y ≤ ρ x) →
      (x ∈ X ∧ G.edist x y ≤ ρ x ∧ ∀ x' ∈ X, G.edist x' y ≤ ρ x' → ι x ≤ ι x') := by
    intro y
    by_cases h : ∃ x ∈ X, G.edist x y ≤ ρ x
    · have hne : (X.filter (fun x => G.edist x y ≤ ρ x)).Nonempty := by
        obtain ⟨x, hx, hxy⟩ := h; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
      obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ ι hne
      rw [Finset.mem_filter] at hx
      exact ⟨x, fun _ => ⟨hx.1, hx.2, fun x' hx' hx'y =>
        hmin x' (Finset.mem_filter.mpr ⟨hx', hx'y⟩)⟩⟩
    · exact ⟨y, fun h' => absurd h' h⟩
  choose g hg using hg
  refine ⟨fun y => decide ((G.edist (g y) y).toNat % 2 = 0), ?_⟩
  intro y y' hadj hy hy' hf
  obtain ⟨hgX, hgy, hgmin⟩ := hg y hy
  obtain ⟨hgX', hgy', hgmin'⟩ := hg y' hy'
  obtain ⟨a, ha, haρ⟩ := ed_fin hgy
  obtain ⟨b, hb, hbρ⟩ := ed_fin hgy'
  simp only [ha, hb, ENat.toNat_natCast] at hf
  have hpar : a % 2 = b % 2 := by
    by_cases h1 : a % 2 = 0 <;> by_cases h2 : b % 2 = 0 <;> simp_all <;> omega
  by_cases heq : g y = g y'
  · exfalso
    rw [heq] at ha haρ
    obtain ⟨c, hc, hca, hcb⟩ := ed_nbr ha hadj
    have hcb' : c = b := by rw [hb] at hc; exact_mod_cast hc.symm
    have hab : a = b := by omega
    subst hab
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe ha
    obtain ⟨q, hq⟩ := exists_walk_of_edist_eq_coe hb
    let w : G.Walk (g y') (g y') := p.append (Walk.cons hadj q.reverse)
    have hw : w.length = 2 * a + 1 := by simp [w, hp, hq]; omega
    have h1 := hodd _ w (by rw [hw]; exact odd_two_mul_add_one a)
    have h2 := hρ _ hgX'
    omega
  · have hne : ι (g y) ≠ ι (g y') := fun h => heq (hι h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hnot : ¬ G.edist (g y) y' ≤ ρ (g y) := fun h => by
        have := hgmin' (g y) hgX h; omega
      obtain ⟨c, hc, hca, hcb⟩ := ed_nbr ha hadj
      rw [hc] at hnot
      have hnot' : ¬ c ≤ ρ (g y) := by exact_mod_cast hnot
      refine ⟨g y, hgX, Or.inl ⟨?_, ?_⟩⟩
      · rw [ha]; congr 1; omega
      · rw [hc]; congr 1; omega
    · have hnot : ¬ G.edist (g y') y ≤ ρ (g y') := fun h => by
        have := hgmin (g y') hgX' h; omega
      obtain ⟨c, hc, hca, hcb⟩ := ed_nbr hb hadj.symm
      rw [hc] at hnot
      have hnot' : ¬ c ≤ ρ (g y') := by exact_mod_cast hnot
      refine ⟨g y', hgX', Or.inr ⟨?_, ?_⟩⟩
      · rw [hb]; congr 1; omega
      · rw [hc]; congr 1; omega


/-- sphere of radius `i` around `x` -/
noncomputable def sph (G : SimpleGraph V) (x : V) (i : ℕ) : Finset V :=
  Finset.univ.filter (fun y => G.edist x y = i)

/-- closed ball of radius `m` around `x` -/
noncomputable def ball (G : SimpleGraph V) (x : V) (m : ℕ) : Finset V :=
  Finset.univ.filter (fun y => G.edist x y ≤ m)

theorem mem_sph {x y : V} {i : ℕ} : y ∈ sph G x i ↔ G.edist x y = i := by simp [sph]

theorem mem_ball {x y : V} {m : ℕ} : y ∈ ball G x m ↔ G.edist x y ≤ m := by simp [ball]

theorem sum_sph_le (x : V) (S : Finset ℕ) (e : ℕ) :
    ∑ i ∈ S, (sph G x (i + e)).card ≤ Fintype.card V := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [mem_sph] at hy hy'
    rw [hy] at hy'
    have : i + e = j + e := by exact_mod_cast hy'
    exact hij (by omega)

theorem exists_thin_sph (x : V) (r : ℕ) (hr : 1 ≤ r) :
    ∃ i, r ≤ i ∧ i < 2 * r ∧ r * (sph G x i).card ≤ Fintype.card V := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Ico r (2 * r))
    (fun i => (sph G x i).card) ⟨r, by simp; omega⟩
  refine ⟨i, (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2, ?_⟩
  have h1 := Finset.card_nsmul_le_sum (Finset.Ico r (2 * r)) (fun i => (sph G x i).card) _ hmin
  have h2 := sum_sph_le (G := G) x (Finset.Ico r (2 * r)) 0
  simp only [add_zero] at h2
  simp only [Nat.card_Ico, smul_eq_mul] at h1
  have : 2 * r - r = r := by omega
  rw [this] at h1
  omega

theorem exists_thin_sph2 (x : V) (r : ℕ) (hr : 1 ≤ r) :
    ∃ i, r ≤ i ∧ i < 2 * r ∧
      r * ((sph G x i).card + (sph G x (i + 1)).card) ≤ 2 * Fintype.card V := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Ico r (2 * r))
    (fun i => (sph G x i).card + (sph G x (i + 1)).card) ⟨r, by simp; omega⟩
  refine ⟨i, (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2, ?_⟩
  have h1 := Finset.card_nsmul_le_sum (Finset.Ico r (2 * r))
    (fun i => (sph G x i).card + (sph G x (i + 1)).card) _ hmin
  have h2 := sum_sph_le (G := G) x (Finset.Ico r (2 * r)) 0
  have h3 := sum_sph_le (G := G) x (Finset.Ico r (2 * r)) 1
  simp only [add_zero] at h2
  simp only [Nat.card_Ico, smul_eq_mul, Finset.sum_add_distrib] at h1
  have : 2 * r - r = r := by omega
  rw [this] at h1
  omega

variable [DecidableRel G.Adj]

theorem ball_big (x z : V) (i : ℕ) (hz : G.edist x z = i) (J d : ℕ) (hJ : 3 * J ≤ i)
    (hd : ∀ v, d ≤ G.degree v) : J * d ≤ (ball G x (3 * J)).card := by
  have hpick : ∀ j, ∃ v, j < J → G.edist x v = (3 * j : ℕ) := by
    intro j
    by_cases hj : j < J
    · obtain ⟨v, hv⟩ := ed_prefix i z hz (3 * j) (by omega)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨x, fun h => absurd h hj⟩
  choose v hv using hpick
  have hsub : (Finset.range J).biUnion (fun j => G.neighborFinset (v j)) ⊆ ball G x (3 * J) := by
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_neighborFinset] at hw
    obtain ⟨j, hj, hadj⟩ := hw
    obtain ⟨q, hq, h1, h2⟩ := ed_nbr (hv j hj) hadj
    rw [mem_ball, hq]
    exact_mod_cast (by omega : q ≤ 3 * J)
  have hcard : ((Finset.range J).biUnion (fun j => G.neighborFinset (v j))).card =
      ∑ j ∈ Finset.range J, (G.neighborFinset (v j)).card := by
    rw [Finset.card_biUnion]
    intro j hj j' hj' hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    rw [mem_neighborFinset] at hw hw'
    obtain ⟨q, hq, h1, h2⟩ := ed_nbr (hv j (by simpa using hj)) hw
    obtain ⟨q', hq', h1', h2'⟩ := ed_nbr (hv j' (by simpa using hj')) hw'
    rw [hq] at hq'
    have : q = q' := by exact_mod_cast hq'
    omega
  have hsum : J * d ≤ ∑ j ∈ Finset.range J, (G.neighborFinset (v j)).card := by
    have := Finset.card_nsmul_le_sum (Finset.range J) (fun j => (G.neighborFinset (v j)).card) d
      (fun j _ => by rw [card_neighborFinset_eq_degree]; exact hd _)
    simpa using this
  calc J * d ≤ _ := hsum
    _ = _ := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

theorem heavy_count (X : Finset V) (r J d : ℕ) (hJ : 6 * J ≤ r)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (r : ℕ∞) < G.edist x x')
    (hd : ∀ v, d ≤ G.degree v) (H : Finset V) (hH : H ⊆ X)
    (hbig : ∀ x ∈ H, ∃ z i, G.edist x z = (i : ℕ) ∧ 3 * J ≤ i) :
    H.card * (J * d) ≤ Fintype.card V := by
  have hdisj : (H : Set V).PairwiseDisjoint (fun x => ball G x (3 * J)) := by
    intro x hx x' hx' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [mem_ball] at hz hz'
    have hsep := hX x (hH hx) x' (hH hx') hne
    have h3 : G.edist x x' ≤ G.edist x z + G.edist z x' := G.edist_triangle
    rw [SimpleGraph.edist_comm (u := z)] at h3
    obtain ⟨a, ha, haJ⟩ := ed_fin hz
    obtain ⟨b, hb, hbJ⟩ := ed_fin hz'
    rw [ha, hb] at h3
    have h4 : (r : ℕ∞) < ((a + b : ℕ) : ℕ∞) := lt_of_lt_of_le hsep (by push_cast; exact h3)
    have h5 : r < a + b := by exact_mod_cast h4
    omega
  calc H.card * (J * d) ≤ ∑ x ∈ H, (ball G x (3 * J)).card := by
        have := Finset.card_nsmul_le_sum H (fun x => (ball G x (3 * J)).card) (J * d)
          (fun x hx => by
            obtain ⟨z, i, hz, hi⟩ := hbig x hx
            exact ball_big x z i hz J d (by omega) hd)
        simpa using this
    _ = (H.biUnion (fun x => ball G x (3 * J))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_univ _


theorem core_vertex (k : ℕ) (hodd : ∀ v (w : G.Walk v v), Odd w.length → k ≤ w.length)
    (d : ℕ) (hd : ∀ v, d ≤ G.degree v) (r J : ℕ) (hr : 1 ≤ r) (hrk : 4 * r ≤ k)
    (hJ : 6 * J ≤ r) :
    ∃ R : Finset V, R.card * r * J * d ≤ Fintype.card V * Fintype.card V ∧
      ∃ f : V → Bool, ∀ y y', y ∉ R → y' ∉ R → G.Adj y y' → f y ≠ f y' := by
  obtain ⟨X, hXsep, hXcov⟩ := exists_net (G := G) r
  have hi : ∀ x, ∃ i, r ≤ i ∧ i < 2 * r ∧ r * (sph G x i).card ≤ Fintype.card V :=
    fun x => exists_thin_sph x r hr
  choose i hi1 hi2 hi3 using hi
  set n := Fintype.card V with hn
  let R := X.biUnion (fun x => sph G x (i x))
  let H := X.filter (fun x => (sph G x (i x)).Nonempty)
  have hHc : H.card * (J * d) ≤ n := heavy_count X r J d hJ hXsep hd H
    (Finset.filter_subset _ _) (by
      intro x hx
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨z, i x, mem_sph.mp hz, by have := hi1 x; omega⟩)
  have hRc : R.card ≤ ∑ x ∈ H, (sph G x (i x)).card := by
    calc R.card ≤ ∑ x ∈ X, (sph G x (i x)).card := Finset.card_biUnion_le
      _ = ∑ x ∈ H, (sph G x (i x)).card := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        exact Finset.card_pos.mp (Nat.pos_of_ne_zero hx)
  have hRr : R.card * r ≤ H.card * n := by
    calc R.card * r ≤ (∑ x ∈ H, (sph G x (i x)).card) * r := Nat.mul_le_mul_right _ hRc
      _ = ∑ x ∈ H, r * (sph G x (i x)).card := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ ∑ x ∈ H, n := Finset.sum_le_sum (fun x _ => hi3 x)
      _ = H.card * n := by simp
  refine ⟨R, ?_, ?_⟩
  · calc R.card * r * J * d = (R.card * r) * (J * d) := by ring
      _ ≤ (H.card * n) * (J * d) := Nat.mul_le_mul_right _ hRr
      _ = (H.card * (J * d)) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hHc
  · obtain ⟨f, hf⟩ := colour_lemma k hodd X (fun x => i x - 1)
      (by intro x _; have := hi1 x; have := hi2 x; omega)
    refine ⟨f, fun y y' hy hy' hadj hfe => ?_⟩
    have hcov : ∀ z, z ∉ R → ∃ x ∈ X, G.edist x z ≤ ((i x - 1 : ℕ) : ℕ∞) := by
      intro z hz
      obtain ⟨x, hx, hxz⟩ := hXcov z
      refine ⟨x, hx, ?_⟩
      obtain ⟨q, hq, hqr⟩ := ed_fin hxz
      have hne : q ≠ i x := by
        intro h; apply hz; exact Finset.mem_biUnion.mpr ⟨x, hx, mem_sph.mpr (by rw [hq, h])⟩
      rw [hq]; have := hi1 x; exact_mod_cast (by omega : q ≤ i x - 1)
    obtain ⟨x, hx, h | h⟩ := hf y y' hadj (hcov y hy) (hcov y' hy') hfe
    · apply hy'
      refine Finset.mem_biUnion.mpr ⟨x, hx, mem_sph.mpr ?_⟩
      rw [h.2]; congr 1; have := hi1 x; omega
    · apply hy
      refine Finset.mem_biUnion.mpr ⟨x, hx, mem_sph.mpr ?_⟩
      rw [h.2]; congr 1; have := hi1 x; omega

theorem core_edge (k : ℕ) (hodd : ∀ v (w : G.Walk v v), Odd w.length → k ≤ w.length)
    (d : ℕ) (hd : ∀ v, d ≤ G.degree v) (r J : ℕ) (hr : 1 ≤ r) (hrk : 4 * r ≤ k)
    (hJ : 6 * J ≤ r) :
    ∃ D : Finset (Sym2 V),
      D.card * r * r * J * d ≤ Fintype.card V * Fintype.card V * Fintype.card V ∧
      ∃ f : V → Bool, ∀ y y', G.Adj y y' → s(y, y') ∉ D → f y ≠ f y' := by
  obtain ⟨X, hXsep, hXcov⟩ := exists_net (G := G) r
  have hi : ∀ x, ∃ i, r ≤ i ∧ i < 2 * r ∧
      r * ((sph G x i).card + (sph G x (i + 1)).card) ≤ 2 * Fintype.card V :=
    fun x => exists_thin_sph2 x r hr
  choose i hi1 hi2 hi3 using hi
  set n := Fintype.card V with hn
  let E : V → Finset (Sym2 V) := fun x =>
    ((sph G x (i x)) ×ˢ (sph G x (i x + 1))).image (fun p => s(p.1, p.2))
  let D := X.biUnion E
  let H := X.filter (fun x => (sph G x (i x)).Nonempty)
  have hHc : H.card * (J * d) ≤ n := heavy_count X r J d hJ hXsep hd H
    (Finset.filter_subset _ _) (by
      intro x hx
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨z, i x, mem_sph.mp hz, by have := hi1 x; omega⟩)
  have hE : ∀ x, (E x).card ≤ (sph G x (i x)).card * (sph G x (i x + 1)).card := by
    intro x
    calc (E x).card ≤ ((sph G x (i x)) ×ˢ (sph G x (i x + 1))).card := Finset.card_image_le
      _ = _ := Finset.card_product _ _
  have hE2 : ∀ x, r * r * (sph G x (i x)).card * (sph G x (i x + 1)).card ≤ n * n := by
    intro x
    have h := hi3 x
    set a := (sph G x (i x)).card
    set b := (sph G x (i x + 1)).card
    have h1 : (r * (a + b)) * (r * (a + b)) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul h h
    have h2 : 4 * (r * r * a * b) ≤ (r * (a + b)) * (r * (a + b)) := by
      zify; nlinarith [sq_nonneg ((r : ℤ) * a - r * b)]
    nlinarith
  have hDc : D.card ≤ ∑ x ∈ H, (sph G x (i x)).card * (sph G x (i x + 1)).card := by
    calc D.card ≤ ∑ x ∈ X, (E x).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ X, (sph G x (i x)).card * (sph G x (i x + 1)).card := Finset.sum_le_sum (fun x _ => hE x)
      _ = ∑ x ∈ H, (sph G x (i x)).card * (sph G x (i x + 1)).card := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        apply Finset.card_pos.mp
        exact Nat.pos_of_ne_zero (fun h0 => hx (by rw [h0]; simp))
  have hDr : D.card * (r * r) ≤ H.card * (n * n) := by
    calc D.card * (r * r) ≤ (∑ x ∈ H, (sph G x (i x)).card * (sph G x (i x + 1)).card) * (r * r) :=
          Nat.mul_le_mul_right _ hDc
      _ = ∑ x ∈ H, r * r * (sph G x (i x)).card * (sph G x (i x + 1)).card := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ ∑ x ∈ H, n * n := Finset.sum_le_sum (fun x _ => hE2 x)
      _ = H.card * (n * n) := by simp
  refine ⟨D, ?_, ?_⟩
  · calc D.card * r * r * J * d = (D.card * (r * r)) * (J * d) := by ring
      _ ≤ (H.card * (n * n)) * (J * d) := Nat.mul_le_mul_right _ hDr
      _ = (H.card * (J * d)) * (n * n) := by ring
      _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hHc
      _ = n * n * n := by ring
  · obtain ⟨f, hf⟩ := colour_lemma k hodd X (fun x => i x)
      (by intro x _; have := hi1 x; have := hi2 x; omega)
    refine ⟨f, fun y y' hadj hyD hfe => ?_⟩
    have hcov : ∀ z, ∃ x ∈ X, G.edist x z ≤ ((i x : ℕ) : ℕ∞) := by
      intro z
      obtain ⟨x, hx, hxz⟩ := hXcov z
      refine ⟨x, hx, le_trans hxz ?_⟩
      exact_mod_cast hi1 x
    obtain ⟨x, hx, h | h⟩ := hf y y' hadj (hcov y) (hcov y') hfe
    · apply hyD
      refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨(y, y'), ?_, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨mem_sph.mpr h.1, mem_sph.mpr h.2⟩
    · apply hyD
      refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨(y', y), ?_, Sym2.eq_swap⟩⟩
      exact Finset.mem_product.mpr ⟨mem_sph.mpr h.1, mem_sph.mpr h.2⟩


end

section

theorem nat_param (k : ℕ) (hk : 48 ≤ k) :
    1 ≤ k / 4 ∧ 4 * (k / 4) ≤ k ∧ 6 * (k / 4 / 6) ≤ k / 4 ∧
      k * k ≤ 300 * ((k / 4) * (k / 4 / 6)) ∧
      k * k * k ≤ 1000 * ((k / 4) * (k / 4) * (k / 4 / 6)) := by
  set r := k / 4 with hr
  set J := r / 6 with hJ
  have h1 : k ≤ 4 * r + 3 := by omega
  have h2 : r ≤ 6 * J + 5 := by omega
  have h3 : 12 ≤ r := by omega
  have h4 : 2 ≤ J := by omega
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have a1 : k * k ≤ (4 * r + 3) * (4 * r + 3) := Nat.mul_le_mul h1 h1
    have a2 : r * r ≤ r * (6 * J + 5) := Nat.mul_le_mul_left r h2
    nlinarith
  · have a1 : k * k ≤ (4 * r + 3) * (4 * r + 3) := Nat.mul_le_mul h1 h1
    have a1' : k * k * k ≤ (4 * r + 3) * (4 * r + 3) * (4 * r + 3) := Nat.mul_le_mul a1 h1
    have a2 : r * r * r ≤ r * r * (6 * J + 5) := Nat.mul_le_mul_left (r * r) h2
    nlinarith

theorem real_v (R' P dd nn kk c : ℝ) (hc : 0 < c) (hk : 0 < kk) (hn : 0 < nn) (hR : 0 ≤ R')
    (hP : 0 ≤ P) (h1 : R' * P * dd ≤ nn * nn) (h2 : c * nn ≤ dd * kk)
    (h3 : kk * kk ≤ 300 * P) : R' * c * kk ≤ 300 * nn := by
  have e1 : (R' * c * kk) * (kk * nn) ≤ (300 * nn) * (kk * nn) := by
    calc (R' * c * kk) * (kk * nn) = (R' * c * nn) * (kk * kk) := by ring
      _ ≤ (R' * c * nn) * (300 * P) := by
        apply mul_le_mul_of_nonneg_left h3; positivity
      _ = 300 * P * R' * (c * nn) := by ring
      _ ≤ 300 * P * R' * (dd * kk) := by
        apply mul_le_mul_of_nonneg_left h2; positivity
      _ = 300 * kk * (R' * P * dd) := by ring
      _ ≤ 300 * kk * (nn * nn) := by
        apply mul_le_mul_of_nonneg_left h1; positivity
      _ = (300 * nn) * (kk * nn) := by ring
  exact le_of_mul_le_mul_right e1 (by positivity)

theorem real_e (D' P dd nn kk c : ℝ) (hc : 0 < c) (hk : 0 < kk) (hn : 0 < nn) (hD : 0 ≤ D')
    (hP : 0 ≤ P) (h1 : D' * P * dd ≤ nn * nn * nn) (h2 : c * nn ≤ dd * kk)
    (h3 : kk * kk * kk ≤ 1000 * P) : D' * c * (kk * kk) ≤ 1000 * (nn * nn) := by
  have e1 : (D' * c * (kk * kk)) * (kk * nn) ≤ (1000 * (nn * nn)) * (kk * nn) := by
    calc (D' * c * (kk * kk)) * (kk * nn) = (D' * c * nn) * (kk * kk * kk) := by ring
      _ ≤ (D' * c * nn) * (1000 * P) := by
        apply mul_le_mul_of_nonneg_left h3; positivity
      _ = 1000 * P * D' * (c * nn) := by ring
      _ ≤ 1000 * P * D' * (dd * kk) := by
        apply mul_le_mul_of_nonneg_left h2; positivity
      _ = 1000 * kk * (D' * P * dd) := by ring
      _ ≤ 1000 * kk * (nn * nn * nn) := by
        apply mul_le_mul_of_nonneg_left h1; positivity
      _ = (1000 * (nn * nn)) * (kk * nn) := by ring
  exact le_of_mul_le_mul_right e1 (by positivity)

variable {V : Type} {G : SimpleGraph V}

theorem bip_induce (R : Finset V) (f : V → Bool)
    (hf : ∀ y y', y ∉ R → y' ∉ R → G.Adj y y' → f y ≠ f y') :
    (G.induce ((↑R : Set V)ᶜ)).IsBipartite := by
  have := (Coloring.mk (G := G.induce ((↑R : Set V)ᶜ)) (fun a => f a.1) (by
    intro a b hab
    exact hf a.1 b.1 a.2 b.2 hab)).colorable
  simpa using this

theorem bip_delete (D : Finset (Sym2 V)) (f : V → Bool)
    (hf : ∀ y y', G.Adj y y' → s(y, y') ∉ D → f y ≠ f y') :
    (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite := by
  have := (Coloring.mk (G := G.deleteEdges (↑D : Set (Sym2 V))) f (by
    intro a b hab
    rw [deleteEdges_adj] at hab
    exact hf a b hab.1 (by simpa using hab.2))).colorable
  simpa using this


theorem part1 : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ), 0 < k → OMA.S_mo_160801_c2.OddGirthAtLeast G k →
    (∀ v : V, c * (Fintype.card V : ℝ) / k ≤ G.degree v) →
    (∃ R : Finset V, (R.card : ℝ) ≤ C * (Fintype.card V : ℝ) / k ∧
        (G.induce ((↑R : Set V)ᶜ)).IsBipartite) ∧
    (∃ D : Finset (Sym2 V), (D.card : ℝ) ≤ C * ((Fintype.card V : ℝ) / k) ^ 2 ∧
        (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite) := by
  intro c hc
  refine ⟨1000 / c + 2304, ?_⟩
  intro V _ G _ k hk hog hdeg
  classical
  have hodd : ∀ v (w : G.Walk v v), Odd w.length → k ≤ w.length := by
    intro v w hw
    obtain ⟨u, cyc, hcyc, hodd', hle⟩ := exists_odd_cycle w hw
    exact le_trans (hog u cyc hcyc hodd') hle
  set n := Fintype.card V with hn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hC : (2304 : ℝ) ≤ 1000 / c + 2304 := by
    have : 0 ≤ 1000 / c := by positivity
    linarith
  rcases Nat.lt_or_ge k 48 with hsmall | hbig
  · -- small k: delete everything
    have hk48 : (k : ℝ) ≤ 48 := by exact_mod_cast hsmall.le
    refine ⟨⟨Finset.univ, ?_, ?_⟩, ⟨G.edgeFinset, ?_, ?_⟩⟩
    · rw [Finset.card_univ, le_div_iff₀ hkpos]
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    · exact bip_induce _ (fun _ => true) (fun y _ hy _ _ => absurd (Finset.mem_univ y) hy)
    · have h1 : G.edgeFinset.card ≤ n * n := by
        calc G.edgeFinset.card ≤ n.choose 2 := G.card_edgeFinset_le_card_choose_two
          _ ≤ n * n := by rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have h1' : (G.edgeFinset.card : ℝ) ≤ n * n := by exact_mod_cast h1
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := by positivity
      have hk2 : (k : ℝ) ^ 2 ≤ 2304 := by nlinarith
      calc (G.edgeFinset.card : ℝ) * k ^ 2 ≤ (n * n) * 2304 := by
            apply mul_le_mul h1' hk2 (by positivity) (by positivity)
        _ ≤ (1000 / c + 2304) * n ^ 2 := by nlinarith
    · exact bip_delete _ (fun _ => true) (fun y y' hadj hy _ => absurd (by simpa using hadj) hy)
  · obtain ⟨hr1, hr4, hJ6, hkk, hkkk⟩ := nat_param k hbig
    set r := k / 4
    set J := r / 6
    set d := G.minDegree
    have hd : ∀ v, d ≤ G.degree v := G.minDegree_le_degree
    obtain ⟨R, hRb, f, hf⟩ := core_vertex k hodd d hd r J hr1 hr4 hJ6
    obtain ⟨D, hDb, g, hg⟩ := core_edge k hodd d hd r J hr1 hr4 hJ6
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · have hR0 : R.card = 0 := by
        have := Finset.card_le_univ R; omega
      have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp (by rw [← hn]; exact hn0)
      have hD0 : D.card = 0 := by
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro e _
        induction e using Sym2.ind with
        | h a b => exact isEmptyElim a
      refine ⟨⟨R, by rw [hR0, hn0]; simp, bip_induce R f hf⟩, ⟨D, by rw [hD0, hn0]; simp, bip_delete D g hg⟩⟩
    · have hne : Nonempty V := Fintype.card_pos_iff.mp hnpos
      obtain ⟨v0, hv0⟩ := G.exists_minimal_degree_vertex
      have hdr : c * (n : ℝ) ≤ (d : ℝ) * k := by
        have := hdeg v0
        rw [div_le_iff₀ hkpos] at this
        rw [← hv0] at this
        exact this
      have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
      refine ⟨⟨R, ?_, bip_induce R f hf⟩, ⟨D, ?_, bip_delete D g hg⟩⟩
      · have h1 : (R.card : ℝ) * ((r : ℝ) * J) * d ≤ n * n := by
          have : R.card * (r * J) * d ≤ n * n := by
            calc R.card * (r * J) * d = R.card * r * J * d := by ring
              _ ≤ n * n := hRb
          exact_mod_cast this
        have h3 : (k : ℝ) * k ≤ 300 * ((r : ℝ) * J) := by exact_mod_cast hkk
        have key := real_v (R.card : ℝ) ((r : ℝ) * J) d n k c hc hkpos hnr (by positivity)
          (by positivity) h1 hdr h3
        rw [le_div_iff₀ hkpos]
        have : (R.card : ℝ) * k * c ≤ 300 * n := by linarith
        have h4 : (R.card : ℝ) * k ≤ 300 / c * n := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
        have h5 : 300 / c * (n : ℝ) ≤ 1000 / c * n := by
          apply mul_le_mul_of_nonneg_right _ hnr.le
          exact div_le_div_of_nonneg_right (by norm_num) hc.le
        nlinarith
      · have h1 : (D.card : ℝ) * ((r : ℝ) * r * J) * d ≤ n * n * n := by
          have : D.card * (r * r * J) * d ≤ n * n * n := by
            calc D.card * (r * r * J) * d = D.card * r * r * J * d := by ring
              _ ≤ n * n * n := hDb
          exact_mod_cast this
        have h3 : (k : ℝ) * k * k ≤ 1000 * ((r : ℝ) * r * J) := by exact_mod_cast hkkk
        have key := real_e (D.card : ℝ) ((r : ℝ) * r * J) d n k c hc hkpos hnr (by positivity)
          (by positivity) h1 hdr h3
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
        have h4 : (D.card : ℝ) * (k * k) ≤ 1000 / c * (n * n) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith

end

section


theorem fin2_aux : ∀ a b c : Fin 2, a ≠ b → c ≠ b → a = c := by decide

theorem alt (g : ℕ → Fin 2) (m : ℕ) (h : ∀ j < m, g (j + 1) ≠ g j) :
    ∀ j ≤ m, (g j = g 0 ↔ Even j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hne := h j (by omega)
    rw [Nat.even_add_one]
    constructor
    · intro hg hev
      exact hne (hg.trans (ih'.mpr hev).symm)
    · intro hnev
      have : g j ≠ g 0 := fun h' => hnev (ih'.mp h')
      exact fin2_aux _ _ _ hne this.symm

theorem no_alt (g : ℕ → Fin 2) (m : ℕ) (hm : Odd m) (h : ∀ j < m, g (j + 1) ≠ g j)
    (hend : g m = g 0) : False := by
  have := (alt g m h m le_rfl).mp hend
  exact (Nat.not_even_iff_odd.mpr hm) this

/-- the blow-up of the cycle `C_k` with parts of size `t` -/
def blowup (k t : ℕ) : SimpleGraph (ZMod k × ZMod t) :=
  SimpleGraph.fromRel (fun a b => b.1 = a.1 + 1)

theorem blowup_one_ne {k : ℕ} (hk : 3 ≤ k) : (1 : ZMod k) ≠ 0 := by
  intro h
  have : ((1 : ℕ) : ZMod k) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem blowup_two_ne {k : ℕ} (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod k) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem blowup_adj {k t : ℕ} (hk : 3 ≤ k) (a b : ZMod k × ZMod t) :
    (blowup k t).Adj a b ↔ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) := by
  simp only [blowup, fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h <;>
    · apply blowup_one_ne hk
      linear_combination -h

theorem blowup_walk {k t : ℕ} (hk : 3 ≤ k) : ∀ {a b : ZMod k × ZMod t} (w : (blowup k t).Walk a b),
    ∃ m : ℤ, -(w.length : ℤ) ≤ m ∧ m ≤ w.length ∧ (m + w.length) % 2 = 0 ∧
      b.1 = a.1 + (m : ZMod k)
  | _, _, .nil => ⟨0, by simp⟩
  | a, b, .cons h p => by
    obtain ⟨m, h1, h2, h3, h4⟩ := blowup_walk hk p
    rw [blowup_adj hk] at h
    simp only [Walk.length_cons]
    push_cast
    rcases h with h | h
    · refine ⟨m + 1, by omega, by omega, by omega, ?_⟩
      rw [h4, h]; push_cast; ring
    · refine ⟨m - 1, by omega, by omega, by omega, ?_⟩
      rw [h4, h]; push_cast; ring

theorem blowup_oddGirth {k t : ℕ} (hk : 3 ≤ k) : OMA.S_mo_160801_c2.OddGirthAtLeast (blowup k t) k := by
  intro v c _ hodd
  by_contra hlt
  push Not at hlt
  obtain ⟨m, h1, h2, h3, h4⟩ := blowup_walk hk c
  have h5 : ((m : ℤ) : ZMod k) = 0 := by linear_combination -h4
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
  have h6 : |m| < (k : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have h7 := Int.eq_zero_of_abs_lt_dvd h5 h6
  subst h7
  rw [Nat.odd_iff] at hodd
  omega


noncomputable instance blowupDec (k t : ℕ) : DecidableRel (blowup k t).Adj := Classical.decRel _

theorem blowup_degree {k t : ℕ} [NeZero k] [NeZero t] (hk : 3 ≤ k) (v : ZMod k × ZMod t) :
    (blowup k t).degree v = 2 * t := by
  classical
  have hN : (blowup k t).neighborFinset v =
      ({v.1 + 1, v.1 - 1} : Finset (ZMod k)) ×ˢ (Finset.univ : Finset (ZMod t)) := by
    ext w
    rw [mem_neighborFinset, blowup_adj hk, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    simp only [Finset.mem_univ, and_true]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h]; ring
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h]; ring
  rw [← card_neighborFinset_eq_degree, hN, Finset.card_product, Finset.card_univ, ZMod.card,
    Finset.card_pair]
  intro h
  apply blowup_two_ne hk
  linear_combination h

theorem blowup_card {k t : ℕ} [NeZero k] [NeZero t] :
    Fintype.card (ZMod k × ZMod t) = k * t := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

theorem blowup_vertex {k t : ℕ} [NeZero k] [NeZero t] (hk : 3 ≤ k) (hodd : Odd k)
    (R : Finset (ZMod k × ZMod t))
    (hb : ((blowup k t).induce ((↑R : Set (ZMod k × ZMod t))ᶜ)).IsBipartite) : t ≤ R.card := by
  classical
  obtain ⟨col⟩ := hb
  have hmeet : ∀ u : ZMod t, ∃ i : ZMod k, (i, u) ∈ R := by
    intro u
    by_contra hno
    push Not at hno
    have hmem : ∀ j : ℕ, (((j : ZMod k), u) : ZMod k × ZMod t) ∈ ((↑R : Set _)ᶜ) := by
      intro j; simpa using hno (j : ZMod k)
    let g : ℕ → Fin 2 := fun j => col ⟨((j : ZMod k), u), hmem j⟩
    apply no_alt g k hodd
    · intro j _
      apply col.valid
      rw [induce_adj, blowup_adj hk]
      right
      push_cast
      ring
    · show col _ = col _
      congr 1
      apply Subtype.ext
      simp
  choose i hi using hmeet
  calc t = (Finset.univ : Finset (ZMod t)).card := by rw [Finset.card_univ, ZMod.card]
    _ ≤ R.card := by
      apply Finset.card_le_card_of_injOn (fun u => (i u, u))
      · intro u _; exact hi u
      · intro u _ u' _ h
        exact (Prod.ext_iff.mp h).2


/-- second coordinate of the `j`-th vertex of the odd cycle indexed by `pq` -/
def cyc2 (k t : ℕ) (pq : ZMod t × ZMod t) (j : ℕ) : ZMod t :=
  if j = k - 1 then pq.1 + pq.2 else if j = k then pq.1 else if j % 2 = 0 then pq.1 else pq.2

theorem cyc2_decode {k t : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (pq pq' : ZMod t × ZMod t) (j : ℕ)
    (hj : j < k) (h1 : cyc2 k t pq j = cyc2 k t pq' j)
    (h2 : cyc2 k t pq (j + 1) = cyc2 k t pq' (j + 1)) : pq = pq' := by
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨p, q⟩ := pq
  obtain ⟨p', q'⟩ := pq'
  simp only [cyc2] at h1 h2
  rw [Prod.mk.injEq]
  split_ifs at h1 h2 <;> first
    | omega
    | exact ⟨by linear_combination h2, by linear_combination h1 - h2⟩
    | exact ⟨by linear_combination h2 - h1, by linear_combination h1⟩
    | exact ⟨by linear_combination h1, by linear_combination h2⟩
    | exact ⟨by linear_combination h2, by linear_combination h1⟩

theorem blowup_edge {k t : ℕ} [NeZero k] [NeZero t] (hk : 3 ≤ k) (hodd : Odd k)
    (D : Finset (Sym2 (ZMod k × ZMod t)))
    (hb : ((blowup k t).deleteEdges (↑D : Set (Sym2 (ZMod k × ZMod t)))).IsBipartite) :
    t ^ 2 ≤ D.card := by
  classical
  obtain ⟨col⟩ := hb
  let w : ZMod t × ZMod t → ℕ → ZMod k × ZMod t := fun pq j => ((j : ZMod k), cyc2 k t pq j)
  have hadj : ∀ pq j, (blowup k t).Adj (w pq (j + 1)) (w pq j) := by
    intro pq j
    rw [blowup_adj hk]; right; simp [w]
  have hex : ∀ pq, ∃ j, j < k ∧ s(w pq j, w pq (j + 1)) ∈ D := by
    intro pq
    by_contra hno
    push Not at hno
    let g : ℕ → Fin 2 := fun j => col (w pq j)
    apply no_alt g k hodd
    · intro j hj
      apply col.valid
      rw [deleteEdges_adj]
      refine ⟨hadj pq j, ?_⟩
      rw [Sym2.eq_swap]
      simpa using hno j hj
    · show col _ = col _
      congr 1
      have hk1 : k ≠ k - 1 := by omega
      have h01 : (0 : ℕ) ≠ k - 1 := by omega
      simp [w, cyc2, hk1, h01]
  choose j hj hjD using hex
  have hinj : ∀ pq pq', s(w pq (j pq), w pq (j pq + 1)) = s(w pq' (j pq'), w pq' (j pq' + 1)) →
      pq = pq' := by
    intro pq pq' h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have f1 := (Prod.ext_iff.mp e1).1
      simp only [w] at f1
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hj pq), Nat.mod_eq_of_lt (hj pq')] at f1
      have g1 := (Prod.ext_iff.mp e1).2
      have g2 := (Prod.ext_iff.mp e2).2
      simp only [w] at g1 g2
      rw [← f1] at g1 g2
      exact cyc2_decode hk hodd pq pq' (j pq) (hj pq) g1 g2
    · exfalso
      have f1 := (Prod.ext_iff.mp e1).1
      have f2 := (Prod.ext_iff.mp e2).1
      simp only [w] at f1 f2
      push_cast at f1 f2
      apply blowup_two_ne hk
      linear_combination f2 - f1
  calc t ^ 2 = (Finset.univ : Finset (ZMod t × ZMod t)).card := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    _ ≤ D.card := Finset.card_le_card_of_injOn (fun pq => s(w pq (j pq), w pq (j pq + 1)))
        (fun pq _ => hjD pq) (fun pq _ pq' _ h => hinj pq pq' h)

end

theorem part2 : ∀ k t : ℕ, 3 ≤ k → Odd k → 1 ≤ t →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = k * t ∧ OMA.S_mo_160801_c2.OddGirthAtLeast G k ∧
      (∀ v : V, G.degree v = 2 * t) ∧
      (∀ R : Finset V, (G.induce ((↑R : Set V)ᶜ)).IsBipartite → t ≤ R.card) ∧
      (∀ D : Finset (Sym2 V), (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite →
        t ^ 2 ≤ D.card) := by
  intro k t hk hodd ht
  have : NeZero k := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  exact ⟨ZMod k × ZMod t, inferInstance, blowup k t, blowupDec k t, blowup_card,
    blowup_oddGirth hk, blowup_degree hk, blowup_vertex hk hodd, blowup_edge hk hodd⟩

end OMA_mo_160801_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_160801_c2.main :=
  ⟨OMA_mo_160801_c2_aux.part1, OMA_mo_160801_c2_aux.part2⟩
