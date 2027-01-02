import OMAStatements.S_arxiv_2610_32789_c2

-- Reduction arxiv-2610.32789-c2.R2
-- Credit: @flash631

namespace OMA.R_arxiv_2610_32789_c2_R2

open OMA.S_arxiv_2610_32789_c2 Filter Finset

/-- Finite incidence problem. Index the arcs i → j of each directed graph
by the two sets left after removing i and j. Look for a directed triangle
in one of these graphs in every sufficiently large subfamily. -/
def H1 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ (m : ℕ) (I : Finset (Finset (Fin m) × Finset (Fin m))),
    I.Nonempty ∧ (∀ p ∈ I, Disjoint p.1 p.2) ∧
    ∀ D ⊆ I, I.card < K * D.card →
      ∃ (S T : Finset (Fin m)) (i j k : Fin m),
        i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        (insert i S, insert j T) ∈ D ∧
        (insert j S, insert k T) ∈ D ∧
        (insert k S, insert i T) ∈ D

/-- Average a finite list of words over distance-preserving embeddings.
Repeated words in the list are counted with their multiplicities. -/
def H2 : Prop :=
  ∀ (m n : ℕ), m ≤ n → ∀ (α : Type) (I : Finset α)
    (c : α → Fin m → Fin 3) (A : Finset (Fin n → Fin 3)),
    ∃ e : (Fin m → Fin 3) → Fin n → Fin 3,
      (∀ x y, hammingDist (e x) (e y) = hammingDist x y) ∧
      I.card * A.card ≤ 3 ^ n * (I.filter fun i => e (c i) ∈ A).card

/-- Record membership in the first set by 1 and in the second by 2.
Successive arcs in a directed triangle differ at exactly its three vertices. -/
theorem arc_distance {m : ℕ} {S T : Finset (Fin m)} {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (a : Disjoint (insert i S) (insert j T))
    (b : Disjoint (insert j S) (insert k T))
    (c : Disjoint (insert k S) (insert i T)) :
    hammingDist
      (fun t => if t ∈ insert i S then (1 : Fin 3) else if t ∈ insert j T then 2 else 0)
      (fun t => if t ∈ insert j S then (1 : Fin 3) else if t ∈ insert k T then 2 else 0) = 3 := by
  have hi : i ∉ S := fun h => disjoint_left.mp c (show i ∈ insert k S by simp [h]) (by simp)
  have hj : j ∉ S := fun h => disjoint_left.mp a (show j ∈ insert i S by simp [h]) (by simp)
  have hk : k ∉ S := fun h => disjoint_left.mp b (show k ∈ insert j S by simp [h]) (by simp)
  have ht : k ∉ T := fun h => disjoint_left.mp c (mem_insert_self k S) (by simp [h])
  unfold hammingDist
  trans ({i, j, k} : Finset (Fin m)).card
  · congr 1
    ext t
    by_cases ti : t = i
    · subst t
      simp [hij, hi, hki.symm]
      split <;> decide
    by_cases tj : t = j
    · subst t
      simp [hij.symm, hj]
    by_cases tk : t = k
    · subst t
      simp [hki, hjk.symm, hk, ht]
    simp [ti, tj, tk]
  · simp [hij, hjk, hki.symm]

theorem no_triangle {n : ℕ} {A : Finset (Fin n → Fin 3)}
    (hA : ((hammingGraph 3 n 3).induce (A : Set (Fin n → Fin 3))).CliqueFree 3)
    {x y z : Fin n → Fin 3} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : hammingDist x y = 3) (hyz : hammingDist y z = 3)
    (hzx : hammingDist z x = 3) : False := by
  let V : Set (Fin n → Fin 3) := A
  have edge {u v : V} (h : hammingDist u.val v.val = 3) :
      ((hammingGraph 3 n 3).induce V).Adj u v := by
    rw [SimpleGraph.induce_adj, hammingGraph, SimpleGraph.fromRel_adj]
    exact ⟨hammingDist_ne_zero.mp (by rw [h]; decide), Or.inl h⟩
  apply hA ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Finset V)
  exact SimpleGraph.is3Clique_triple_iff.mpr
    ⟨edge hxy, edge ((hammingDist_comm x z).trans hzx), edge hyz⟩

/-- A single finite system of pairs supplies a uniform bound at every
larger length. The only asymptotic choice is how small a fraction to test. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_32789_c2.main := by
  intro systems place
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  let K := r + 1
  have hK : 0 < K := Nat.succ_pos r
  obtain ⟨m, I, hI, disj, cycle⟩ := systems K hK
  let word (p : Finset (Fin m) × Finset (Fin m)) (t : Fin m) : Fin 3 :=
    if t ∈ p.1 then 1 else if t ∈ p.2 then 2 else 0
  refine eventually_atTop.mpr ⟨m, ?_⟩
  intro n hn
  have bound : T 3 n 3 ≤ 3 ^ n / K := by
    unfold T
    apply csSup_le
    · refine ⟨0, ∅, rfl, ?_⟩
      apply SimpleGraph.cliqueFree_of_card_lt
      simp
    · rintro _ ⟨A, rfl, hA⟩
      obtain ⟨e, iso, hits⟩ := place m n hn _ I word A
      let D := I.filter (fun p => e (word p) ∈ A)
      have small : K * D.card ≤ I.card := by
        by_contra! large
        obtain ⟨S, T, i, j, k, hij, hjk, hki, ha, hb, hc⟩ :=
          cycle D (filter_subset _ _) large
        obtain ⟨haI, haA⟩ := mem_filter.mp ha
        obtain ⟨hbI, hbA⟩ := mem_filter.mp hb
        obtain ⟨hcI, hcA⟩ := mem_filter.mp hc
        have a := disj _ haI
        have b := disj _ hbI
        have c := disj _ hcI
        apply no_triangle hA haA hbA hcA
        · rw [iso]
          exact arc_distance hij hjk hki a b c
        · rw [iso]
          exact arc_distance hjk hki hij b c a
        · rw [iso]
          exact arc_distance hki hij hjk c a b
      apply (Nat.le_div_iff_mul_le hK).mpr
      refine Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hI)
      calc
        I.card * (A.card * K) = I.card * A.card * K := (mul_assoc _ _ _).symm
        _ ≤ 3 ^ n * D.card * K := Nat.mul_le_mul_right _ hits
        _ = 3 ^ n * (K * D.card) := by ac_rfl
        _ ≤ 3 ^ n * I.card := Nat.mul_le_mul_left _ small
        _ = _ := mul_comm _ _
  have num := (Nat.le_div_iff_mul_le hK).mp bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ hr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  unfold K at num
  exact_mod_cast num

end OMA.R_arxiv_2610_32789_c2_R2
