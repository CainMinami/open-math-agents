import OMAReductions.R_arxiv_2306_12713_R1_H2_R1

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2306.12713
-- A normalized permutation certificate for the finite Oberwolfach step.

namespace OMA.R_arxiv_2306_12713_R1_H2_R1_H1_R2

open SimpleGraph OMA.S_arxiv_2306_12713

/-- Count the unused neighbours at each vertex of a packing, for any order. -/
def H1 : Prop :=
  ∀ (v k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
    (∀ i x, ((H i).neighborSet x).ncard = 2) →
    Pairwise (fun i j => Disjoint (H i) (H j)) →
    ∀ x, 2 * k + (((⨆ i, H i)ᶜ).neighborSet x).ncard = v - 1

/-- The only search variables are permutations of the vertices. Fix the first
permutation to the identity and forbid two indices from using the same edge. -/
def H2 : Prop :=
  ∀ v : ℕ, v ≤ 300 → ∀ F : SimpleGraph (Fin v), 6 ≤ v →
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    cycleType F ∉ ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ π : Fin ((v - 1) / 2) → Equiv.Perm (Fin v),
      (∀ i, i.val = 0 → π i = 1) ∧
      ∀ i j, i ≠ j → ∀ x y, F.Adj (π i x) (π i y) → ¬ F.Adj (π j x) (π j y)

theorem valence {v : ℕ} {F G : SimpleGraph (Fin v)} (e : F ≃g G)
    (reg : ∀ x, (F.neighborSet x).ncard = 2) (x : Fin v) :
    (G.neighborSet x).ncard = 2 := by
  obtain ⟨y, rfl⟩ := e.surjective x
  have he : G.neighborSet (e y) = e '' F.neighborSet y := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    constructor
    · exact fun h => ⟨w, e.map_adj_iff.mp h, rfl⟩
    · rintro ⟨u, hu, he⟩
      have uw := e.injective he
      subst u
      exact e.map_adj_iff.mpr hu
  rw [he, Set.ncard_image_of_injective _ e.injective, reg]

theorem balance {v k : ℕ} {H : Fin k → SimpleGraph (Fin v)}
    (reg : ∀ i x, ((H i).neighborSet x).ncard = 2)
    (pair : Pairwise (fun i j => Disjoint (H i) (H j)))
    (M : SimpleGraph (Fin v)) (sep : ∀ i, Disjoint (H i) M)
    (all : (⨆ i, H i) ⊔ M = ⊤) (x : Fin v) :
    2 * k + (M.neighborSet x).ncard = v - 1 := by
  have dh : Pairwise (fun i j => Disjoint ((H i).neighborSet x) ((H j).neighborSet x)) :=
    fun i j h => Set.disjoint_left.mpr fun y => SimpleGraph.disjoint_left.mp (pair h) x y
  have count : ((⨆ i, H i).neighborSet x).ncard = 2 * k := by
    rw [neighborSet_iSup, Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) dh,
      finsum_eq_sum_of_fintype]
    simp [reg, mul_comm]
  have dm : Disjoint ((⨆ i, H i).neighborSet x) (M.neighborSet x) := by
    apply Set.disjoint_left.mpr
    intro y hy
    obtain ⟨i, hi⟩ := iSup_adj.mp hy
    exact SimpleGraph.disjoint_left.mp (sep i) x y hi
  have total : (((⨆ i, H i) ⊔ M).neighborSet x).ncard = v - 1 := by
    rw [all, neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  rwa [neighborSet_sup, Set.ncard_union_eq dm, count] at total

theorem unused : H1 := by
  intro v k H reg pair
  exact balance reg pair _ (fun i => disjoint_compl_right.mono_left (le_iSup H i))
    sup_compl_eq_top

theorem main : H1 → H2 → OMA.R_arxiv_2306_12713_R1_H2_R1.H1 := by
  intro count pack v small F hv reg disc allowed
  obtain ⟨π, _, avoid⟩ := pack v small F hv reg disc allowed
  let k := (v - 1) / 2
  let H : Fin k → SimpleGraph (Fin v) := fun i => SimpleGraph.comap (π i) F
  have iso (i : Fin k) : F ≃g H i := (Iso.comap (π i) F).symm
  have pair : Pairwise (fun i j => Disjoint (H i) (H j)) :=
    fun i j h => SimpleGraph.disjoint_left.mpr (avoid i j h)
  let M := (⨆ i, H i)ᶜ
  have c (x : Fin v) : 2 * k + (M.neighborSet x).ncard = v - 1 :=
    count v k H (fun i => valence (iso i) reg) pair x
  refine ⟨M, k, H, ?_, ?_, fun i => ⟨iso i⟩, pair,
    fun i => disjoint_compl_right.mono_left (le_iSup H i), sup_compl_eq_top⟩
  · intro odd
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [bot_adj, iff_false, ← mem_neighborSet]
    have zero : (M.neighborSet x).ncard = 0 := by specialize c x; unfold k at c; omega
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mp zero]
    simp
  · intro even x
    specialize c x
    unfold k at c
    omega

/-- Relabel the vertices by the first copy. This loses no solutions and
removes a common permutation from the certificate. -/
theorem necessary (h : OMA.R_arxiv_2306_12713_R1_H2_R1.H1) : H2 := by
  classical
  intro v small F hv reg disc allowed
  obtain ⟨M, k, H, odd, even, iso, pair, sep, cover⟩ := h v small F hv reg disc allowed
  let e (i : Fin k) := Classical.choice (iso i)
  let x : Fin v := ⟨0, by omega⟩
  have bal := balance (fun i => valence (e i) reg) pair M sep cover x
  have size : k = (v - 1) / 2 := by
    rcases (show v % 2 = 1 ∨ v % 2 = 0 by omega) with p | p
    · have empty : (M.neighborSet x).ncard = 0 := by
        rw [odd p]
        simp
      omega
    · have one := even p x
      omega
  rw [← size]
  let z : Fin k := ⟨0, by omega⟩
  let π := fun i : Fin k => (e z).toEquiv.trans (e i).toEquiv.symm
  refine ⟨π, ?_, ?_⟩
  · intro i hi
    have iz : i = z := Fin.ext hi
    subst i
    apply Equiv.ext
    intro y
    exact (e z).toEquiv.symm_apply_apply y
  · intro i j hij u w hu hw
    have hi : (H i).Adj (e z u) (e z w) := (e i).symm.map_adj_iff.mp hu
    have hj : (H j).Adj (e z u) (e z w) := (e j).symm.map_adj_iff.mp hw
    exact SimpleGraph.disjoint_left.mp (pair hij) _ _ hi hj

end OMA.R_arxiv_2306_12713_R1_H2_R1_H1_R2
