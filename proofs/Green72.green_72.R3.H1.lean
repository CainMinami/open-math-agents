import OMAReductions.R_Green72_green_72_R3
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
Proof of Green72.green_72.R3.H1
Credit: @para1lel

Koenig's 2-factorization theorem for 2-regular bipartite graphs on Fin N x Fin N:
using Hall's marriage theorem (Finset.all_card_le_biUnion_card_iff_exists_injective),
any 2-regular bipartite graph has a perfect matching (a permutation pi1 : Equiv.Perm (Fin N)),
and removing its graph leaves a 1-regular bipartite graph (a second permutation pi2
pointwise disjoint from pi1).
-/

theorem OMA.solution : OMA.R_Green72_green_72_R3.H1 := by
  classical
  intro N s hcol hrow
  -- Define for each row x the Finset of column neighbors in s.
  let t : Fin N → Finset (Fin N) := fun x =>
    (s.filter (fun p => p.1 = x)).image Prod.snd
  have ht_mem : ∀ x y : Fin N, y ∈ t x ↔ (x, y) ∈ s := by
    intro x y
    simp only [t, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩
      exact hmem
    · intro hmem
      exact ⟨x, y, ⟨hmem, rfl⟩, rfl⟩
  have ht_card : ∀ x : Fin N, (t x).card = 2 := by
    intro x
    have hinj : Set.InjOn Prod.snd (s.filter (fun p => p.1 = x) : Set (Fin N × Fin N)) := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hb
      have h1' : a1 = x := (Finset.mem_filter.mp h1).2
      have h2' : a2 = x := (Finset.mem_filter.mp h2).2
      exact Prod.ext (h1'.trans h2'.symm) hb
    rw [Finset.card_image_of_injOn hinj]
    exact hcol x
  -- Verify Hall's marriage condition: for every A : Finset (Fin N), A.card <= (A.biUnion t).card.
  have hhall : ∀ A : Finset (Fin N), A.card ≤ (A.biUnion t).card := by
    intro A
    let E : Finset (Fin N × Fin N) := s.filter (fun p => p.1 ∈ A)
    have hE_left : E.card = 2 * A.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := E) (t := A) (f := Prod.fst) (fun p hp => (Finset.mem_filter.mp hp).2)
      rw [hfib]
      have hterm : ∀ x ∈ A, (E.filter (fun p => p.1 = x)).card = 2 := by
        intro x hx
        have heq : E.filter (fun p => p.1 = x) = s.filter (fun p => p.1 = x) := by
          ext p
          simp only [E, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hp, _⟩, hpx⟩; exact ⟨hp, hpx⟩
          · rintro ⟨hp, hpx⟩; exact ⟨⟨hp, hpx ▸ hx⟩, hpx⟩
        rw [heq]
        exact hcol x
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hE_right : E.card ≤ 2 * (A.biUnion t).card := by
      have hmaps : ∀ p ∈ E, p.2 ∈ A.biUnion t := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨p.1, hp'.2, (ht_mem p.1 p.2).mpr hp'.1⟩
      have hfib := Finset.card_eq_sum_card_fiberwise (s := E) (t := A.biUnion t) (f := Prod.snd) hmaps
      rw [hfib]
      calc ∑ y ∈ A.biUnion t, (E.filter (fun p => p.2 = y)).card
          ≤ ∑ y ∈ A.biUnion t, (s.filter (fun p => p.2 = y)).card := by
            refine Finset.sum_le_sum fun y _ => Finset.card_le_card ?_
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp'.1).1, hp'.2⟩
        _ = ∑ _y ∈ A.biUnion t, 2 := Finset.sum_congr rfl fun y _ => hrow y
        _ = 2 * (A.biUnion t).card := by simp [mul_comm]
    omega
  -- Apply Hall's marriage theorem to get an injective selector f1 : Fin N -> Fin N.
  obtain ⟨f1, hf1_inj, hf1_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let π₁ : Equiv.Perm (Fin N) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
  have hπ1_mem : ∀ x : Fin N, (x, π₁ x) ∈ s := fun x => (ht_mem x (π₁ x)).mp (hf1_mem x)
  -- For each x, (t x).erase (π₁ x) has cardinality 1, defining f2 x != π₁ x.
  have hrem_card : ∀ x : Fin N, ((t x).erase (π₁ x)).card = 1 := by
    intro x
    rw [Finset.card_erase_of_mem ((ht_mem x (π₁ x)).mpr (hπ1_mem x)), ht_card x]
  let f2 : Fin N → Fin N := fun x =>
    Classical.choose (Finset.card_eq_one.mp (hrem_card x))
  have hf2_eq : ∀ x : Fin N, (t x).erase (π₁ x) = {f2 x} := fun x =>
    Classical.choose_spec (Finset.card_eq_one.mp (hrem_card x))
  have hf2_mem_erase : ∀ x : Fin N, f2 x ∈ (t x).erase (π₁ x) := by
    intro x; rw [hf2_eq x]; exact Finset.mem_singleton_self _
  have hdisj : ∀ x : Fin N, π₁ x ≠ f2 x := by
    intro x h
    exact (Finset.mem_erase.mp (hf2_mem_erase x)).1 h.symm
  have hf2_mem : ∀ x : Fin N, (x, f2 x) ∈ s := fun x =>
    (ht_mem x (f2 x)).mp (Finset.mem_erase.mp (hf2_mem_erase x)).2
  -- Show f2 is injective: each column y has degree 2 in s, one of which is (π₁.symm y, y).
  have hf2_inj : Function.Injective f2 := by
    intro x1 x2 h12
    by_contra hne
    let y := f2 x1
    have h1 : (x1, y) ∈ s.filter (fun p => p.2 = y) :=
      Finset.mem_filter.mpr ⟨hf2_mem x1, rfl⟩
    have h2 : (x2, y) ∈ s.filter (fun p => p.2 = y) := by
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      change (x2, f2 x1) ∈ s
      rw [h12]
      exact hf2_mem x2
    have h3 : (π₁.symm y, y) ∈ s.filter (fun p => p.2 = y) := by
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      simpa using hπ1_mem (π₁.symm y)
    have hne13 : (x1, y) ≠ (π₁.symm y, y) := by
      intro heq
      have hx : x1 = π₁.symm y := congrArg Prod.fst heq
      have : π₁ x1 = y := by rw [hx, Equiv.apply_symm_apply]
      exact hdisj x1 this
    have hne23 : (x2, y) ≠ (π₁.symm y, y) := by
      intro heq
      have hx : x2 = π₁.symm y := congrArg Prod.fst heq
      have : π₁ x2 = f2 x2 :=
        (congrArg π₁ hx).trans ((Equiv.apply_symm_apply π₁ y).trans h12)
      exact hdisj x2 this
    have hne12 : (x1, y) ≠ (x2, y) := fun heq => hne (congrArg Prod.fst heq)
    have hsub : ({(x1, y), (x2, y), (π₁.symm y, y)} : Finset (Fin N × Fin N)) ⊆
        s.filter (fun p => p.2 = y) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    have h3card : ({(x1, y), (x2, y), (π₁.symm y, y)} : Finset (Fin N × Fin N)).card = 3 := by
      simp [hne12, hne13, hne23]
    have hle := Finset.card_le_card hsub
    rw [h3card, hrow y] at hle
    omega
  let π₂ : Equiv.Perm (Fin N) := Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
  refine ⟨π₁, π₂, hdisj, fun x y => ?_⟩
  constructor
  · intro hxy
    by_cases h1 : y = π₁ x
    · exact Or.inl h1
    · right
      have hy_erase : y ∈ (t x).erase (π₁ x) :=
        Finset.mem_erase.mpr ⟨h1, (ht_mem x y).mpr hxy⟩
      rw [hf2_eq x, Finset.mem_singleton] at hy_erase
      exact hy_erase
  · rintro (rfl | rfl)
    · exact hπ1_mem x
    · exact hf2_mem x
