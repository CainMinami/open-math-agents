import OMAStatements.S_arxiv_2212_06248_c2
import Mathlib

/-
Route (Greene and Owens, Proposition 2.1 and the remark after it): the map `{0,1}^n → ℤ^n / L`,
`u ↦ u + L`, is onto when `L` is cubiquitous (the cube at `-y` gives a representative of `y + L`), so the
index is at most `2^n`; it is a bijection exactly when each unit cube holds one point of `L`.
-/

namespace K2_arxiv_2212_06248

open OMA.S_arxiv_2212_06248_c2

/-- The cube `{0,1}^n` indexed by `Fin n → Fin 2`. -/
def emb {n : ℕ} (w : Fin n → Fin 2) : Fin n → ℤ := fun i => ((w i : ℕ) : ℤ)

lemma emb_cube {n : ℕ} (w : Fin n → Fin 2) : InUnitCube (emb w) := by
  intro i
  have := (w i).isLt
  simp only [emb]
  omega

lemma cube_emb {n : ℕ} {u : Fin n → ℤ} (h : InUnitCube u) : ∃ w, emb w = u := by
  refine ⟨fun i => if u i = 0 then 0 else 1, ?_⟩
  funext i
  simp only [emb]
  rcases h i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma emb_inj {n : ℕ} : Function.Injective (@emb n) := by
  intro w w' h
  funext i
  have := congrFun h i
  simp only [emb, Nat.cast_inj] at this
  exact Fin.ext this

/-- The map from the cube to the quotient. -/
def cq {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (w : Fin n → Fin 2) : (Fin n → ℤ) ⧸ L :=
  (emb w : (Fin n → ℤ))

lemma cq_eq {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (w : Fin n → Fin 2) (x : Fin n → ℤ)
    (h : x + emb w ∈ L) : cq L w = ((-x : Fin n → ℤ) : (Fin n → ℤ) ⧸ L) := by
  unfold cq
  rw [QuotientAddGroup.eq]
  simpa [add_comm] using L.neg_mem h

lemma cq_surj {n : ℕ} {L : AddSubgroup (Fin n → ℤ)} (hL : Cubiquitous L) :
    Function.Surjective (cq L) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨u, hu, hmem⟩ := hL (-y)
    obtain ⟨w, rfl⟩ := cube_emb hu
    refine ⟨w, ?_⟩
    rw [cq_eq L w (-y) hmem, neg_neg]

lemma card_cube (n : ℕ) : Nat.card (Fin n → Fin 2) = 2 ^ n := by
  simp [Nat.card_eq_fintype_card]

lemma part1 (n : ℕ) (L : AddSubgroup (Fin n → ℤ)) (hL : Cubiquitous L) :
    L.index ≤ 2 ^ n ∧
      (L.index = 2 ^ n ↔ ∀ x : Fin n → ℤ, ∃! u, InUnitCube u ∧ x + u ∈ L) := by
  have hs := cq_surj hL
  have hle : L.index ≤ 2 ^ n := by
    rw [AddSubgroup.index_eq_card, ← card_cube]
    exact Nat.card_le_card_of_surjective _ hs
  refine ⟨hle, ⟨fun heq x => ?_, fun huniq => ?_⟩⟩
  · have hb : Function.Bijective (cq L) := by
      apply hs.bijective_of_nat_card_le
      rw [card_cube, ← AddSubgroup.index_eq_card, heq]
    obtain ⟨u, hu, hmem⟩ := hL x
    refine ⟨u, ⟨hu, hmem⟩, fun u' ⟨hu', hmem'⟩ => ?_⟩
    obtain ⟨w, rfl⟩ := cube_emb hu
    obtain ⟨w', rfl⟩ := cube_emb hu'
    have : cq L w' = cq L w := by rw [cq_eq L w x hmem, cq_eq L w' x hmem']
    rw [hb.1 this]
  · have hinj : Function.Injective (cq L) := by
      intro w w' h
      unfold cq at h
      rw [QuotientAddGroup.eq] at h
      obtain ⟨u, _, hu⟩ := huniq (-emb w)
      have h1 := hu (emb w) ⟨emb_cube w, by simp⟩
      have h2 := hu (emb w') ⟨emb_cube w', h⟩
      exact emb_inj (h1.trans h2.symm)
    rw [AddSubgroup.index_eq_card, ← card_cube]
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hs⟩)).symm

lemma mem_even {n : ℕ} (x : Fin n → ℤ) : x ∈ evenLattice n ↔ ∀ i, (2 : ℤ) ∣ x i := by
  simp [evenLattice, AddSubgroup.mem_pi, Int.mem_zmultiples_iff]

lemma even_uniq (n : ℕ) (x : Fin n → ℤ) : ∃! u, InUnitCube u ∧ x + u ∈ evenLattice n := by
  refine ⟨fun i => x i % 2, ⟨fun i => ?_, ?_⟩, fun u ⟨hu, hmem⟩ => ?_⟩
  · simp only; omega
  · rw [mem_even]; intro i; simp only [Pi.add_apply]; omega
  · rw [mem_even] at hmem
    funext i
    have := hmem i
    simp only [Pi.add_apply] at this
    rcases hu i with h | h <;> rw [h] <;> omega

end K2_arxiv_2212_06248

open OMA.S_arxiv_2212_06248_c2 K2_arxiv_2212_06248 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06248_c2.main := by
  refine ⟨part1, fun n => ?_⟩
  have hc : Cubiquitous (evenLattice n) := fun x => (even_uniq n x).exists
  exact ⟨hc, ((part1 n _ hc).2).2 (even_uniq n)⟩
