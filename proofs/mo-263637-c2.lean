import OMAStatements.S_mo_263637_c2
import Mathlib

namespace P263637
open OMA.S_mo_263637_c2 Filter Topology

/-- sequences having a `false` value in every interval from the `N`-th on -/
def F (a : ℕ → ℕ) (N : ℕ) : Set (ℕ → Bool) :=
  {x | ∀ n, N ≤ n → ∃ m ∈ Finset.Ico (a n) (a (n + 1)), x m = false}

lemma F_closed (a : ℕ → ℕ) (N : ℕ) : IsClosed (F a N) := by
  have : F a N = ⋂ n, ⋂ (_ : N ≤ n), ⋃ m ∈ Finset.Ico (a n) (a (n + 1)), {x : ℕ → Bool | x m = false} := by
    ext x; simp [F]
  rw [this]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_biUnion_finset fun m _ => ?_
  exact isClosed_singleton.preimage (continuous_apply m)

lemma F_nowhereDense {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) : IsNowhereDense (F a N) := by
  rw [(F_closed a N).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hlim : Tendsto (fun j : ℕ => fun i : ℕ => if i < a j then x i else true) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with j hj
    rw [if_pos (hj.trans_le (ha.id_le j))]
  obtain ⟨j, hj, hj2⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hx)).and (eventually_ge_atTop N)).exists
  obtain ⟨m, hm, hm2⟩ := hj j hj2
  rw [Finset.mem_Ico] at hm
  simp [not_lt.2 hm.1] at hm2

lemma meagre_of_partition {I : Set (Set ℕ)} {a : ℕ → ℕ} (ha : StrictMono a)
    (h : ∀ A ∈ I, {n | Set.Ico (a n) (a (n + 1)) ⊆ A}.Finite) : IsMeagre (cantor I) := by
  refine (isMeagre_iUnion fun N => (F_nowhereDense ha N).isMeagre).mono ?_
  intro x hx
  obtain ⟨N, hN⟩ := (h _ hx).bddAbove
  refine Set.mem_iUnion.2 ⟨N + 1, fun n hn => ?_⟩
  by_contra hc
  push Not at hc
  have : n ≤ N := hN (show Set.Ico (a n) (a (n + 1)) ⊆ {n | x n = true} from fun m hm => by
    have := hc m (Finset.mem_Ico.2 hm)
    simpa using this)
  omega

lemma exists_cylinder {V : Set (ℕ → Bool)} (hV : IsOpen V) {z : ℕ → Bool} (hz : z ∈ V) :
    ∃ k, ∀ x : ℕ → Bool, (∀ i < k, x i = z i) → x ∈ V := by
  obtain ⟨_, ⟨w, k, rfl⟩, h1, h2⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hz hV
  exact ⟨k, fun x hx => h2 fun i hi => (hx i hi).trans (h1 i hi)⟩

/-- one block forces membership in a dense open set, whatever comes before it -/
lemma block {V : Set (ℕ → Bool)} (hV : IsOpen V) (hd : Dense V) (m : ℕ) :
    ∃ (m' : ℕ) (s : ℕ → Bool), m < m' ∧ ∀ x : ℕ → Bool, (∀ i, m ≤ i → i < m' → x i = s i) → x ∈ V := by
  classical
  have key : ∀ T : Finset (Fin m → Bool), ∃ (m' : ℕ) (s : ℕ → Bool), m < m' ∧
      ∀ x : ℕ → Bool, (fun i : Fin m => x i) ∈ T → (∀ i, m ≤ i → i < m' → x i = s i) → x ∈ V := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨m + 1, fun _ => true, Nat.lt_succ_self m, fun x hx => absurd hx (Finset.notMem_empty _)⟩
    | insert p T _ ih =>
      obtain ⟨m', s, hm, hs⟩ := ih
      let y : ℕ → Bool := fun i => if h : i < m then p ⟨i, h⟩ else s i
      have hopen : IsOpen {x : ℕ → Bool | ∀ i ∈ Finset.range m', x i = y i} := by
        have : {x : ℕ → Bool | ∀ i ∈ Finset.range m', x i = y i} =
            ⋂ i ∈ Finset.range m', {x : ℕ → Bool | x i = y i} := by ext x; simp
        rw [this]
        exact isOpen_biInter_finset fun i _ => (isOpen_discrete ({y i} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)
      obtain ⟨z, hz1, hz2⟩ := hd.inter_open_nonempty _ hopen ⟨y, fun _ _ => rfl⟩
      obtain ⟨k, hk⟩ := exists_cylinder hV hz2
      refine ⟨max m' k, z, lt_max_of_lt_left hm, fun x hx hxz => ?_⟩
      have hzy : ∀ i, i < m' → z i = y i := fun i hi => hz1 i (Finset.mem_range.2 hi)
      rcases Finset.mem_insert.1 hx with h | h
      · refine hk x fun i hi => ?_
        rcases Nat.lt_or_ge i m with h1 | h1
        · rw [hzy i (h1.trans hm)]
          simp only [y, dif_pos h1]
          rw [← h]
        · exact hxz i h1 (lt_max_of_lt_right hi)
      · refine hs x h fun i h1 h2 => ?_
        rw [hxz i h1 (lt_max_of_lt_left h2), hzy i h2]
        simp only [y, dif_neg (not_lt.2 h1)]
  obtain ⟨m', s, h1, h2⟩ := key Finset.univ
  exact ⟨m', s, h1, fun x hx => h2 x (Finset.mem_univ _) hx⟩

lemma interval_unique {a : ℕ → ℕ} (ha : StrictMono a) {n n' i : ℕ} (h : i ∈ Set.Ico (a n) (a (n + 1)))
    (h' : i ∈ Set.Ico (a n') (a (n' + 1))) : n = n' := by
  have h1 := ha.lt_iff_lt.1 (h.1.trans_lt h'.2)
  have h2 := ha.lt_iff_lt.1 (h'.1.trans_lt h.2)
  omega

lemma partition_of_meagre {I : Set (Set ℕ)} (hI : ∀ A ∈ I, ∀ B ⊆ A, B ∈ I) (hM : IsMeagre (cantor I)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ ∀ A ∈ I, {n | Set.Ico (a n) (a (n + 1)) ⊆ A}.Finite := by
  classical
  obtain ⟨t, hts, htG, htd⟩ := mem_residual.1 hM
  obtain ⟨f, hfo, rfl⟩ := htG.eq_iInter_nat
  have hVo : ∀ n, IsOpen (⋂ j ∈ Finset.range (n + 1), f j) := fun n => isOpen_biInter_finset fun j _ => hfo j
  have hVd : ∀ n, Dense (⋂ j ∈ Finset.range (n + 1), f j) := fun n =>
    htd.mono fun x hx => Set.mem_iInter₂.2 fun j _ => Set.mem_iInter.1 hx j
  choose next s hlt hs using fun n m => block (hVo n) (hVd n) m
  let a : ℕ → ℕ := fun n => Nat.rec 0 (fun n m => next n m) n
  have ha1 : ∀ n, a (n + 1) = next n (a n) := fun n => rfl
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => by rw [ha1]; exact hlt n _
  refine ⟨a, ha, rfl, fun A hA => ?_⟩
  by_contra hinf
  let y : ℕ → Bool := fun i =>
    @decide (∃ n, Set.Ico (a n) (a (n + 1)) ⊆ A ∧ i ∈ Set.Ico (a n) (a (n + 1)) ∧ s n (a n) i = true)
      (Classical.propDecidable _)
  have hyI : y ∈ cantor I := by
    refine hI A hA _ fun i hi => ?_
    obtain ⟨n, h1, h2, _⟩ := @of_decide_eq_true _ (Classical.propDecidable _) (show y i = true from hi)
    exact h1 h2
  refine hts ?_ hyI
  refine Set.mem_iInter.2 fun N => ?_
  obtain ⟨n, hn, hNn⟩ := (Set.not_finite.1 hinf).exists_gt N
  have hmem := hs n (a n) y fun i h1 h2 => by
    have hi : i ∈ Set.Ico (a n) (a (n + 1)) := ⟨h1, h2⟩
    by_cases hc : s n (a n) i = true
    · rw [hc]
      exact decide_eq_true ⟨n, hn, hi, hc⟩
    · rw [Bool.not_eq_true] at hc
      rw [hc]
      refine decide_eq_false ?_
      rintro ⟨n', _, h3, h4⟩
      obtain rfl := interval_unique ha hi h3
      rw [hc] at h4
      exact absurd h4 (by decide)
  exact Set.mem_iInter₂.1 hmem N (Finset.mem_range.2 (by omega))

/-- for a countably generated ideal: an infinite set meeting every member in a finite set -/
lemma orthogonal {I G : Set (Set ℕ)} (hI : IsIdeal I) (hG : G.Countable) (h : GeneratedBy I G) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ A ∈ I, {n | c n ∈ A}.Finite := by
  obtain ⟨hfin, hdown, hun, huniv⟩ := hI
  obtain ⟨g, hg⟩ := (hG.insert ∅).exists_eq_range ⟨∅, Set.mem_insert _ _⟩
  have hgI : ∀ j, g j ∈ I := by
    intro j
    have : g j ∈ insert ∅ G := hg ▸ Set.mem_range_self j
    rcases this with h1 | h1
    · rw [h1]; exact hfin _ Set.finite_empty
    · exact (h _).2 ⟨{g j}, by simpa using h1, Set.finite_singleton _, by simp⟩
  have hB : ∀ n, (⋃ j ∈ Finset.range (n + 1), g j) ∈ I := by
    intro n
    induction n with
    | zero => simpa using hgI 0
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
      exact hun _ (hgI _) _ ih
  have hinf : ∀ n, (⋃ j ∈ Finset.range (n + 1), g j)ᶜ.Infinite := by
    intro n hf
    have := hun _ (hB n) _ (hfin _ hf)
    rw [Set.union_compl_self] at this
    exact huniv this
  obtain ⟨c, hc, hc2⟩ := extraction_forall_of_frequently
    (P := fun n k => k ∈ (⋃ j ∈ Finset.range (n + 1), g j)ᶜ) fun n => Nat.frequently_atTop_iff_infinite.2 (hinf n)
  refine ⟨c, hc, fun A hA => ?_⟩
  obtain ⟨T, hT, hTf, hAT⟩ := (h A).1 hA
  have hM : ∃ M, ⋃₀ T ⊆ ⋃ j ∈ Finset.range (M + 1), g j := by
    have h1 : ∀ B ∈ T, ∃ j, g j = B := fun B hB => by
      have : B ∈ insert ∅ G := Set.mem_insert_of_mem _ (hT hB)
      rw [hg] at this; exact this
    choose! idx hidx using h1
    obtain ⟨M, hM⟩ := (hTf.image idx).bddAbove
    refine ⟨M, ?_⟩
    rintro x ⟨B, hB, hx⟩
    refine Set.mem_iUnion₂.2 ⟨idx B, Finset.mem_range.2 (Nat.lt_succ_of_le (hM (Set.mem_image_of_mem _ hB))), ?_⟩
    rwa [hidx B hB]
  obtain ⟨M, hM⟩ := hM
  refine ((Set.finite_lt_nat M).union (hAT.preimage hc.injective.injOn)).subset fun n hn => ?_
  rcases Nat.lt_or_ge n M with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨hn, fun h2 => hc2 n ?_⟩
    obtain ⟨j, hj, hj2⟩ := Set.mem_iUnion₂.1 (hM h2)
    exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega), hj2⟩

end P263637

open P263637 OMA.S_mo_263637_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_263637_c2.main := by
  intro I hI
  refine ⟨⟨partition_of_meagre hI.2.1, fun ⟨a, ha, _, h⟩ => meagre_of_partition ha h⟩, fun G hG h => ?_⟩
  obtain ⟨c, hc, hfin⟩ := orthogonal hI hG h
  constructor
  · refine meagre_of_partition hc fun A hA => (hfin A hA).subset fun n hn => ?_
    exact hn ⟨le_rfl, hc (Nat.lt_succ_self n)⟩
  · intro ht
    obtain ⟨B, hB, hBi, hBI⟩ := ht (Set.range c) (Set.infinite_range_of_injective hc.injective)
    refine hBi (((hfin B hBI).image c).subset fun x hx => ?_)
    obtain ⟨n, rfl⟩ := hB hx
    exact ⟨n, hx, rfl⟩
