import FormalConjectures.Wikipedia.ReconstructionConjecture
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

-- Reduction ReconstructionConjecture.reconstruction_conjecture.R3 of The reconstruction conjecture
-- Concrete same-vertex-set (Fin n) reduction with Kelly degree equality, complement symmetry,
-- isolated/universal vertex elimination, order n <= 4 closure, Bondy-Hemminger no-consecutive-degrees
-- subgoal (H1), and Kelly disconnected-graph subgoal (H2).

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R3

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

private lemma iso_degree {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (v : A) :
    G.degree v = H.degree (f v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact f.map_rel_iff.mpr hx
  · intro x _ y _ hxy
    exact f.injective hxy
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_neighborFinset]
    have h1 : H.Adj (f v) (f (f.symm y)) := by simpa using hy
    exact f.map_rel_iff.mp h1

private lemma iso_sum_degrees {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) :
    ∑ v : A, G.degree v = ∑ w : B, H.degree w := by
  refine Fintype.sum_equiv f.toEquiv _ _ (fun v => iso_degree G H f v)

private lemma induce_compl_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (u : ({v}ᶜ : Set (Fin n))) :
    (G.induce {v}ᶜ).degree u + (if G.Adj v u.1 then 1 else 0) = G.degree u.1 := by
  have hcard : (G.induce {v}ᶜ).degree u = ((G.neighborFinset u.1).erase v).card := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_erase, mem_neighborFinset]
      exact ⟨w.2, hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_erase, mem_neighborFinset] at hw
      refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw.2
  rw [hcard]
  by_cases hvu : G.Adj v u.1
  · have hvmem : v ∈ G.neighborFinset u.1 := (mem_neighborFinset G u.1 v).mpr hvu.symm
    rw [if_pos hvu]
    exact Finset.card_erase_add_one hvmem
  · have hvnot : v ∉ G.neighborFinset u.1 := fun h => hvu ((mem_neighborFinset G u.1 v).mp h).symm
    rw [if_neg hvu, add_zero, Finset.erase_eq_of_notMem hvnot]
    rfl

private lemma sum_induce_compl_degrees {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (∑ u : ({v}ᶜ : Set (Fin n)), (G.induce {v}ᶜ).degree u) + 2 * G.degree v =
      ∑ w : Fin n, G.degree w := by
  have h1 :
      (∑ u : ({v}ᶜ : Set (Fin n)), (G.induce {v}ᶜ).degree u) +
        (∑ u : ({v}ᶜ : Set (Fin n)), if G.Adj v u.1 then 1 else 0) =
      ∑ u : ({v}ᶜ : Set (Fin n)), G.degree u.1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => induce_compl_degree G v u
  have h2 : (∑ u : ({v}ᶜ : Set (Fin n)), if G.Adj v u.1 then 1 else 0) = G.degree v := by
    have hsub : (∑ u : ({v}ᶜ : Set (Fin n)), if G.Adj v u.1 then 1 else 0) =
        ∑ w ∈ (Finset.univ : Finset (Fin n)).erase v, if G.Adj v w then 1 else 0 := by
      refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
      · intro u _
        rfl
    rw [hsub]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun w => if G.Adj v w then 1 else 0) (Finset.mem_univ v)
    have hself : (if G.Adj v v then 1 else 0) = 0 := if_neg (fun h => G.ne_of_adj h rfl)
    rw [hself, zero_add] at hadd
    rw [hadd, Finset.sum_boole]
    simp only [Nat.cast_id, SimpleGraph.degree]
    congr 1
    ext w
    simp [mem_neighborFinset]
  have h3 : (∑ u : ({v}ᶜ : Set (Fin n)), G.degree u.1) + G.degree v =
      ∑ w : Fin n, G.degree w := by
    have hsub : (∑ u : ({v}ᶜ : Set (Fin n)), G.degree u.1) =
        ∑ w ∈ (Finset.univ : Finset (Fin n)).erase v, G.degree w := by
      refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
      · intro u _
        rfl
    rw [hsub, add_comm]
    exact Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun w => G.degree w)
      (Finset.mem_univ v)
  omega

private lemma kelly_degree_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hdeck : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)) :
    ∀ v : Fin n, G.degree v = H.degree v := by
  have hc : ∀ v : Fin n,
      ∑ u : ({v}ᶜ : Set (Fin n)), (G.induce {v}ᶜ).degree u =
      ∑ u : ({v}ᶜ : Set (Fin n)), (H.induce {v}ᶜ).degree u := by
    intro v
    obtain ⟨f⟩ := hdeck v
    exact iso_sum_degrees _ _ f
  have hSG : (∑ v : Fin n, ∑ u : ({v}ᶜ : Set (Fin n)), (G.induce {v}ᶜ).degree u) +
      2 * (∑ w : Fin n, G.degree w) = n * (∑ w : Fin n, G.degree w) := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun v _ => sum_induce_compl_degrees G v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hSH : (∑ v : Fin n, ∑ u : ({v}ᶜ : Set (Fin n)), (H.induce {v}ᶜ).degree u) +
      2 * (∑ w : Fin n, H.degree w) = n * (∑ w : Fin n, H.degree w) := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun v _ => sum_induce_compl_degrees H v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hsum_c : (∑ v : Fin n, ∑ u : ({v}ᶜ : Set (Fin n)), (G.induce {v}ᶜ).degree u) =
      (∑ v : Fin n, ∑ u : ({v}ᶜ : Set (Fin n)), (H.induce {v}ᶜ).degree u) :=
    Finset.sum_congr rfl fun v _ => hc v
  have hS_eq : ∑ w : Fin n, G.degree w = ∑ w : Fin n, H.degree w := by
    have hmul : (n - 2) * (∑ w : Fin n, G.degree w) = (n - 2) * (∑ w : Fin n, H.degree w) := by
      have h1 : (n - 2) * (∑ w : Fin n, G.degree w) =
          ∑ v : Fin n, ∑ u : ({v}ᶜ : Set (Fin n)), (G.induce {v}ᶜ).degree u := by
        rw [Nat.sub_mul]
        omega
      have h2 : (n - 2) * (∑ w : Fin n, H.degree w) =
          ∑ v : Fin n, ∑ u : ({v}ᶜ : Set (Fin n)), (H.induce {v}ᶜ).degree u := by
        rw [Nat.sub_mul]
        omega
      rw [h1, h2, hsum_c]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  intro v
  have hGv := sum_induce_compl_degrees G v
  have hHv := sum_induce_compl_degrees H v
  have hcv := hc v
  omega

private lemma compl_iso_iff {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) :
    Nonempty (G ≃g H) ↔ Nonempty (Gᶜ ≃g Hᶜ) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f.toEquiv, ?_⟩⟩
    intro a b
    have hmap : H.Adj (f.toEquiv a) (f.toEquiv b) ↔ G.Adj a b := f.map_rel_iff
    simp only [compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, hmap]
  · rintro ⟨f⟩
    refine ⟨⟨f.toEquiv, ?_⟩⟩
    intro a b
    by_cases hab : a = b
    · subst hab
      exact iff_of_false (fun h => H.ne_of_adj h rfl) (fun h => G.ne_of_adj h rfl)
    · have hfne : f a ≠ f b := fun h => hab (f.injective h)
      have h := f.map_rel_iff (a := a) (b := b)
      simp only [compl_adj, ne_eq, hab, hfne, not_false_eq_true, true_and] at h
      exact not_iff_not.mp h

private lemma compl_deck {n : ℕ} (G H : SimpleGraph (Fin n))
    (hdeck : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)) :
    ∀ v : Fin n, Nonempty (Gᶜ.induce {v}ᶜ ≃g Hᶜ.induce {v}ᶜ) := by
  intro v
  have hG : Gᶜ.induce {v}ᶜ = (G.induce {v}ᶜ)ᶜ := by
    ext a b
    simp [compl_adj, Subtype.ext_iff]
  have hH : Hᶜ.induce {v}ᶜ = (H.induce {v}ᶜ)ᶜ := by
    ext a b
    simp [compl_adj, Subtype.ext_iff]
  rw [hG, hH]
  exact (compl_iso_iff _ _).mp (hdeck v)

private lemma compl_degree_add {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Gᶜ.degree v + G.degree v + 1 = n := by
  simp only [SimpleGraph.degree]
  have hdisj : Disjoint (Gᶜ.neighborFinset v) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_neighborFinset, compl_adj] at hw1
    rw [mem_neighborFinset] at hw2
    exact hw1.2 hw2
  have hunion : Gᶜ.neighborFinset v ∪ G.neighborFinset v = (Finset.univ : Finset (Fin n)).erase v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (⟨hvw, _⟩ | hadj)
      · exact Ne.symm hvw
      · exact (G.ne_of_adj hadj).symm
    · intro hne
      by_cases hadj : G.Adj v w
      · exact Or.inr hadj
      · exact Or.inl ⟨Ne.symm hne, hadj⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  have herase := Finset.card_erase_add_one (Finset.mem_univ v)
  rw [Finset.card_univ, Fintype.card_fin] at herase
  omega

private lemma iso_of_isolated_vertex {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n)
    (hGv : G.degree v = 0) (hHv : H.degree v = 0)
    (hf : Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)) :
    Nonempty (G ≃g H) := by
  obtain ⟨f⟩ := hf
  have hGno : ∀ w : Fin n, ¬ G.Adj v w := by
    intro w hadj
    have hmem : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hadj
    have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  have hHno : ∀ w : Fin n, ¬ H.Adj v w := by
    intro w hadj
    have hmem : w ∈ H.neighborFinset v := (mem_neighborFinset H v w).mpr hadj
    have hpos : 0 < H.degree v := Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  let toFun : Fin n → Fin n := fun x => if h : x = v then v else (f ⟨x, h⟩).1
  let invFun : Fin n → Fin n := fun y => if h : y = v then v else (f.symm ⟨y, h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x = v
    · simp [toFun, invFun, hx]
    · have hne : (f ⟨x, hx⟩).1 ≠ v := (f ⟨x, hx⟩).2
      simp only [toFun, invFun, hx, ↓reduceDIte, hne]
      have h1 : (⟨(f ⟨x, hx⟩).1, hne⟩ : ({v}ᶜ : Set (Fin n))) = f ⟨x, hx⟩ := by
        apply Subtype.ext; rfl
      rw [h1, f.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy : y = v
    · simp [toFun, invFun, hy]
    · have hne : (f.symm ⟨y, hy⟩).1 ≠ v := (f.symm ⟨y, hy⟩).2
      simp only [toFun, invFun, hy, ↓reduceDIte, hne]
      have h1 : (⟨(f.symm ⟨y, hy⟩).1, hne⟩ : ({v}ᶜ : Set (Fin n))) = f.symm ⟨y, hy⟩ := by
        apply Subtype.ext; rfl
      rw [h1, f.apply_symm_apply]
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩⟩
  intro a b
  change H.Adj (toFun a) (toFun b) ↔ G.Adj a b
  by_cases ha : a = v
  · subst ha
    have hta : toFun a = a := by simp [toFun]
    rw [hta]
    exact iff_of_false (hHno _) (hGno _)
  · by_cases hb : b = v
    · subst hb
      have htb : toFun b = b := by simp [toFun]
      rw [htb]
      exact iff_of_false (fun h => hHno _ h.symm) (fun h => hGno _ h.symm)
    · have hta : toFun a = (f ⟨a, ha⟩).1 := by simp [toFun, ha]
      have htb : toFun b = (f ⟨b, hb⟩).1 := by simp [toFun, hb]
      rw [hta, htb]
      exact f.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

private def p4Graph : SimpleGraph (Fin 4) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma path4_iso_of_deg_1122 (G : SimpleGraph (Fin 4))
    (hbounds : ∀ v : Fin 4, 1 ≤ G.degree v ∧ G.degree v ≤ 2)
    (hconsec : ∃ u w : Fin 4, G.degree u + 1 = G.degree w) :
    Nonempty (G ≃g p4Graph) := by
  let S1 := (Finset.univ : Finset (Fin 4)).filter fun v => G.degree v = 1
  let S2 := (Finset.univ : Finset (Fin 4)).filter fun v => G.degree v = 2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    omega
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hv := hbounds v
    by_cases h1 : G.degree v = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
  have hpart : S1.card + S2.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ v : Fin 4, G.degree v = S1.card + 2 * S2.card := by
    have hsplit : ∑ v : Fin 4, G.degree v = (∑ v ∈ S1, G.degree v) + ∑ v ∈ S2, G.degree v := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    have hs1 : ∑ v ∈ S1, G.degree v = S1.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ S2, G.degree v = 2 * S2.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2]
  have heven : Even (∑ v : Fin 4, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  obtain ⟨u, w, huw⟩ := hconsec
  have hu1 : u ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
    have := hbounds u; have := hbounds w; omega⟩
  have hw2 : w ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
    have := hbounds u; have := hbounds w; omega⟩
  have hS1pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨u, hu1⟩
  have hS2pos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨w, hw2⟩
  have hS1card : S1.card = 2 := by
    rcases heven with ⟨k, hk⟩
    omega
  have hS2card : S2.card = 2 := by omega
  obtain ⟨a₀, a₁, ha_ne, hS1eq⟩ := Finset.card_eq_two.mp hS1card
  obtain ⟨b₀, b₁, hb_ne, hS2eq⟩ := Finset.card_eq_two.mp hS2card
  have ha0_deg : G.degree a₀ = 1 := (Finset.mem_filter.mp (show a₀ ∈ S1 by rw [hS1eq]; simp)).2
  have ha1_deg : G.degree a₁ = 1 := (Finset.mem_filter.mp (show a₁ ∈ S1 by rw [hS1eq]; simp)).2
  have hb0_deg : G.degree b₀ = 2 := (Finset.mem_filter.mp (show b₀ ∈ S2 by rw [hS2eq]; simp)).2
  have hb1_deg : G.degree b₁ = 2 := (Finset.mem_filter.mp (show b₁ ∈ S2 by rw [hS2eq]; simp)).2
  have hab00 : a₀ ≠ b₀ := fun h => by rw [h] at ha0_deg; omega
  have hab01 : a₀ ≠ b₁ := fun h => by rw [h] at ha0_deg; omega
  have hab10 : a₁ ≠ b₀ := fun h => by rw [h] at ha1_deg; omega
  have hab11 : a₁ ≠ b₁ := fun h => by rw [h] at ha1_deg; omega
  have hall : ∀ x : Fin 4, x = a₀ ∨ x = a₁ ∨ x = b₀ ∨ x = b₁ := by
    intro x
    have hx : x ∈ S1 ∪ S2 := by rw [hunion]; exact Finset.mem_univ x
    rw [hS1eq, hS2eq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  have hna01 : ¬ G.Adj a₀ a₁ := by
    intro hadj
    have hNa0 : G.neighborFinset a₀ = {a₁} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨(mem_neighborFinset G a₀ a₁).mpr hadj, fun x hx => ?_⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp ha0_deg
      rw [hz] at hx
      have h1 : a₁ ∈ ({z} : Finset (Fin 4)) := by
        rw [← hz]; exact (mem_neighborFinset G a₀ a₁).mpr hadj
      simp only [Finset.mem_singleton] at hx h1
      rw [hx, h1]
    have hNa1 : G.neighborFinset a₁ = {a₀} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨(mem_neighborFinset G a₁ a₀).mpr hadj.symm, fun x hx => ?_⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp ha1_deg
      rw [hz] at hx
      have h1 : a₀ ∈ ({z} : Finset (Fin 4)) := by
        rw [← hz]; exact (mem_neighborFinset G a₁ a₀).mpr hadj.symm
      simp only [Finset.mem_singleton] at hx h1
      rw [hx, h1]
    have hNb0_sub : G.neighborFinset b₀ ⊆ {b₁} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      rcases hall x with hx_eq | hx_eq | hx_eq | hx_eq
      · rw [hx_eq] at hx
        have hmem : b₀ ∈ G.neighborFinset a₀ := (mem_neighborFinset G a₀ b₀).mpr hx.symm
        rw [hNa0, Finset.mem_singleton] at hmem
        exact absurd hmem.symm hab10
      · rw [hx_eq] at hx
        have hmem : b₀ ∈ G.neighborFinset a₁ := (mem_neighborFinset G a₁ b₀).mpr hx.symm
        rw [hNa1, Finset.mem_singleton] at hmem
        exact absurd hmem.symm hab00
      · rw [hx_eq] at hx
        exact absurd rfl (G.ne_of_adj hx)
      · rw [hx_eq]; simp
    have hle := Finset.card_le_card hNb0_sub
    simp only [Finset.card_singleton] at hle
    change G.degree b₀ ≤ 1 at hle
    omega
  have ha0_has : (G.neighborFinset a₀).Nonempty := Finset.card_pos.mp (by omega : 0 < G.degree a₀)
  obtain ⟨c₀, hc₀⟩ := ha0_has
  have hc₀_adj : G.Adj a₀ c₀ := (mem_neighborFinset G a₀ c₀).mp hc₀
  have hc₀_b : c₀ = b₀ ∨ c₀ = b₁ := by
    rcases hall c₀ with h | h | h | h
    · rw [h] at hc₀_adj; exact absurd rfl (G.ne_of_adj hc₀_adj)
    · rw [h] at hc₀_adj; exact absurd hc₀_adj hna01
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨c₁, hc_ne, hc1_deg, hc0_deg, hac1, hca01, hca11, hall'⟩ :
      ∃ c₁ : Fin 4, c₀ ≠ c₁ ∧ G.degree c₁ = 2 ∧ G.degree c₀ = 2 ∧
        a₀ ≠ c₁ ∧ a₁ ≠ c₀ ∧ a₁ ≠ c₁ ∧
        (∀ x : Fin 4, x = a₀ ∨ x = c₀ ∨ x = c₁ ∨ x = a₁) := by
    rcases hc₀_b with rfl | rfl
    · refine ⟨b₁, hb_ne, hb1_deg, hb0_deg, hab01, hab10, hab11, fun x => ?_⟩
      rcases hall x with h | h | h | h <;> tauto
    · refine ⟨b₀, hb_ne.symm, hb0_deg, hb1_deg, hab00, hab11, hab10, fun x => ?_⟩
      rcases hall x with h | h | h | h <;> tauto
  have hac0 : a₀ ≠ c₀ := G.ne_of_adj hc₀_adj
  have hna0c1 : ¬ G.Adj a₀ c₁ := by
    intro hadj
    have hsub : ({c₀, c₁} : Finset (Fin 4)) ⊆ G.neighborFinset a₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hc_ne] at hle
    change 2 ≤ G.degree a₀ at hle
    omega
  have hNc1_sub : G.neighborFinset c₁ ⊆ {c₀, a₁} := by
    intro x hx
    rw [mem_neighborFinset] at hx
    rcases hall' x with hx_eq | hx_eq | hx_eq | hx_eq
    · rw [hx_eq] at hx; exact absurd hx.symm hna0c1
    · rw [hx_eq]; simp
    · rw [hx_eq] at hx; exact absurd rfl (G.ne_of_adj hx)
    · rw [hx_eq]; simp
  have hNc1_eq : G.neighborFinset c₁ = {c₀, a₁} :=
    Finset.eq_of_subset_of_card_le hNc1_sub (by
      rw [Finset.card_pair hca01.symm]
      change 2 ≤ G.degree c₁
      omega)
  have hc0c1 : G.Adj c₀ c₁ := ((mem_neighborFinset G c₁ c₀).mp (by rw [hNc1_eq]; simp)).symm
  have hc1a1 : G.Adj c₁ a₁ := (mem_neighborFinset G c₁ a₁).mp (by rw [hNc1_eq]; simp)
  have hnc0a1 : ¬ G.Adj c₀ a₁ := by
    intro hadj
    have hsub : ({c₁, c₀} : Finset (Fin 4)) ⊆ G.neighborFinset a₁ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hc1a1.symm
      · exact hadj.symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hc_ne.symm] at hle
    change 2 ≤ G.degree a₁ at hle
    omega
  let invF : Fin 4 → Fin 4 := fun i =>
    if i = 0 then a₀ else if i = 1 then c₀ else if i = 2 then c₁ else a₁
  have hinv_inj : Function.Injective invF := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [invF] at hij
    all_goals first
      | rfl
      | exact absurd hij hac0
      | exact absurd hij hac1
      | exact absurd hij ha_ne
      | exact absurd hij.symm hac0
      | exact absurd hij hc_ne
      | exact absurd hij.symm hca01
      | exact absurd hij.symm hac1
      | exact absurd hij.symm hc_ne
      | exact absurd hij.symm hca11
      | exact absurd hij.symm ha_ne
      | exact absurd hij hca01
      | exact absurd hij hca11
  have hbij : Function.Bijective invF := Finite.injective_iff_bijective.mp hinv_inj
  let e : Fin 4 ≃ Fin 4 := (Equiv.ofBijective invF hbij).symm
  have hinv_adj : ∀ i j : Fin 4, p4Graph.Adj i j ↔ G.Adj (invF i) (invF j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [invF, p4Graph]
    all_goals first
      | exact iff_of_false (by decide) (fun h => G.ne_of_adj h rfl)
      | exact iff_of_true (by decide) hc₀_adj
      | exact iff_of_true (by decide) hc₀_adj.symm
      | exact iff_of_false (by decide) hna0c1
      | exact iff_of_false (by decide) (fun h => hna0c1 h.symm)
      | exact iff_of_false (by decide) hna01
      | exact iff_of_false (by decide) (fun h => hna01 h.symm)
      | exact iff_of_true (by decide) hc0c1
      | exact iff_of_true (by decide) hc0c1.symm
      | exact iff_of_false (by decide) hnc0a1
      | exact iff_of_false (by decide) (fun h => hnc0a1 h.symm)
      | exact iff_of_true (by decide) hc1a1
      | exact iff_of_true (by decide) hc1a1.symm
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  have hx : invF (e x) = x := Equiv.apply_symm_apply (Equiv.ofBijective invF hbij) x
  have hy : invF (e y) = y := Equiv.apply_symm_apply (Equiv.ofBijective invF hbij) y
  have h := hinv_adj (e x) (e y)
  rwa [hx, hy] at h

/-- Bondy-Hemminger no-consecutive-degrees reconstructibility: if two deck-matched graphs on
`Fin n` (`4 <= n`) share vertex degrees and contain no two vertices with consecutive degrees
(covering all regular graphs, all Eulerian/all-even-degree graphs, all all-odd-degree graphs,
and all gap >= 2 multiregular graphs), then they are isomorphic. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    4 ≤ n →
    (∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)) →
    (∀ v : Fin n, G.degree v = H.degree v) →
    (∀ u w : Fin n, G.degree u + 1 ≠ G.degree w) →
    Nonempty (G ≃g H)

/-- Kelly (1957) / Harary (1964) disconnected-graph reconstructibility: if two deck-matched
graphs on `Fin n` (`4 <= n`) have identical degrees in `[1, n - 2]` and `G` is disconnected,
then `G` and `H` are isomorphic. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    4 ≤ n →
    (∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)) →
    (∀ v : Fin n, G.degree v = H.degree v) →
    (∀ v : Fin n, 1 ≤ G.degree v ∧ G.degree v + 2 ≤ n) →
    ¬ G.Connected →
    Nonempty (G ≃g H)

/-- Open core of the reconstruction conjecture: two deck-matched graphs on `Fin n` (`5 <= n`)
with equal degrees in `[1, n - 2]`, consecutive degrees present, and both `G` and `Gᶜ`
connected. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    5 ≤ n →
    (∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {v}ᶜ)) →
    (∀ v : Fin n, G.degree v = H.degree v) →
    (∀ v : Fin n, 1 ≤ G.degree v ∧ G.degree v + 2 ≤ n) →
    G.Connected →
    Gᶜ.Connected →
    (∃ u w : Fin n, G.degree u + 1 = G.degree w) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → type_of% @ReconstructionConjecture.reconstruction_conjecture := by
  intro h1 h2 h3 V W _ _ hV G H hhyp
  have solve_fin : ∀ (n : ℕ) (hn : 3 ≤ n) (G' H' : SimpleGraph (Fin n)),
      (∀ v : Fin n, Nonempty (G'.induce {v}ᶜ ≃g H'.induce {v}ᶜ)) →
      Nonempty (G' ≃g H') := by
    intro n hn G' H' hdeck
    have hdeg : ∀ v : Fin n, G'.degree v = H'.degree v := kelly_degree_eq hn G' H' hdeck
    by_cases hiso : ∃ v : Fin n, G'.degree v = 0
    · obtain ⟨v, hv⟩ := hiso
      exact iso_of_isolated_vertex G' H' v hv (by rw [← hdeg v]; exact hv) (hdeck v)
    · by_cases huniv : ∃ v : Fin n, G'.degree v + 1 = n
      · obtain ⟨v, hv⟩ := huniv
        apply (compl_iso_iff G' H').mpr
        have hGcv : G'ᶜ.degree v = 0 := by
          have hG := compl_degree_add G' v
          omega
        have hHcv : H'ᶜ.degree v = 0 := by
          have hH := compl_degree_add H' v
          have hGH := hdeg v
          omega
        exact iso_of_isolated_vertex G'ᶜ H'ᶜ v (by convert hGcv) (by convert hHcv)
          (compl_deck G' H' hdeck v)
      · have hbounds : ∀ v : Fin n, 1 ≤ G'.degree v ∧ G'.degree v + 2 ≤ n := by
          intro v
          have hlt : G'.degree v < n := by
            have := compl_degree_add G' v; omega
          have hne0 : G'.degree v ≠ 0 := fun h => hiso ⟨v, h⟩
          have hne1 : G'.degree v + 1 ≠ n := fun h => huniv ⟨v, h⟩
          omega
        have hn4 : 4 ≤ n := by
          by_contra hlt4
          have hn3 : n = 3 := by omega
          subst hn3
          have hall1 : ∀ v : Fin 3, G'.degree v = 1 := fun v => by have := hbounds v; omega
          have hsum3 : ∑ v : Fin 3, G'.degree v = 3 := by
            rw [Finset.sum_congr rfl (fun v _ => hall1 v)]
            simp
          have h2e := G'.sum_degrees_eq_twice_card_edges
          omega
        by_cases hgap : ∀ u w : Fin n, G'.degree u + 1 ≠ G'.degree w
        · exact h1 n G' H' hn4 hdeck hdeg hgap
        · push Not at hgap
          by_cases hconn : G'.Connected
          · by_cases hcconn : G'ᶜ.Connected
            · by_cases hn5 : 5 ≤ n
              · exact h3 n G' H' hn5 hdeck hdeg hbounds hconn hcconn hgap
              · have hn4eq : n = 4 := by omega
                subst hn4eq
                have hG4 : ∀ v : Fin 4, 1 ≤ G'.degree v ∧ G'.degree v ≤ 2 :=
                  fun v => by have := hbounds v; omega
                have hH4 : ∀ v : Fin 4, 1 ≤ H'.degree v ∧ H'.degree v ≤ 2 :=
                  fun v => by rw [← hdeg v]; exact hG4 v
                have hHgap : ∃ u w : Fin 4, H'.degree u + 1 = H'.degree w := by
                  obtain ⟨u, w, huw⟩ := hgap
                  exact ⟨u, w, by rw [← hdeg u, ← hdeg w]; exact huw⟩
                obtain ⟨fG⟩ := path4_iso_of_deg_1122 G' hG4 hgap
                obtain ⟨fH⟩ := path4_iso_of_deg_1122 H' hH4 hHgap
                exact ⟨fG.trans fH.symm⟩
            · apply (compl_iso_iff G' H').mpr
              have hcdeck := compl_deck G' H' hdeck
              have hcdeg : ∀ v : Fin n, G'ᶜ.degree v = H'ᶜ.degree v := by
                intro v
                have hG := compl_degree_add G' v
                have hH := compl_degree_add H' v
                have hGH := hdeg v
                omega
              have hcbounds : ∀ v : Fin n, 1 ≤ G'ᶜ.degree v ∧ G'ᶜ.degree v + 2 ≤ n := by
                intro v
                have hG := compl_degree_add G' v
                have hb := hbounds v
                omega
              refine h2 n G'ᶜ H'ᶜ hn4 hcdeck ?_ ?_ hcconn
              · intro v; convert hcdeg v
              · intro v; convert hcbounds v
          · exact h2 n G' H' hn4 hdeck hdeg hbounds hconn
  obtain ⟨σ, hσ⟩ := hhyp
  let n := Fintype.card V
  have hn : 3 ≤ n := hV
  let eV : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap eV.symm G
  let H' : SimpleGraph (Fin n) := SimpleGraph.comap (σ ∘ eV.symm) H
  have hGG' : G ≃g G' := {
    toEquiv := eV
    map_rel_iff' := by intro a b; simp [G']
  }
  have hHH' : H ≃g H' := {
    toEquiv := σ.symm.trans eV
    map_rel_iff' := by intro a b; simp [H']
  }
  have hdeck : ∀ v : Fin n, Nonempty (G'.induce {v}ᶜ ≃g H'.induce {v}ᶜ) := by
    intro v
    obtain ⟨f⟩ := hσ (eV.symm v)
    have h1G : G'.induce {v}ᶜ ≃g G.induce {eV.symm v}ᶜ := {
      toEquiv := Equiv.subtypeEquiv eV.symm (fun x => by
        simp [eV.symm_apply_eq])
      map_rel_iff' := by intro a b; rfl
    }
    have h2H : H.induce {σ (eV.symm v)}ᶜ ≃g H'.induce {v}ᶜ := {
      toEquiv := Equiv.subtypeEquiv (σ.symm.trans eV) (fun y => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Equiv.trans_apply]
        constructor
        · intro hy h
          apply hy
          have h1 : σ.symm y = eV.symm v := (eV.eq_symm_apply).mpr h
          exact (σ.symm_apply_eq).mp h1
        · intro hy h
          apply hy
          subst h
          simp)
      map_rel_iff' := by
        intro a b
        change H.Adj (σ (eV.symm (eV (σ.symm a.1)))) (σ (eV.symm (eV (σ.symm b.1)))) ↔ H.Adj a.1 b.1
        simp
    }
    exact ⟨(h1G.trans f).trans h2H⟩
  obtain ⟨f⟩ := solve_fin n hn G' H' hdeck
  exact ⟨(hGG'.trans f).trans hHH'.symm⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R3
