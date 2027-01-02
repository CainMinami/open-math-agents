import OMAStatements.S_mo_434721_c2

namespace OMA.S_mo_434721_c2

variable {d : ℕ} (C : ℕ → Region d)

private theorem monoPts {s t : Finset ℕ} (h : s ⊆ t) : points C s ⊆ points C t := by
  rintro x ⟨hx, i, hi, hxi⟩
  exact ⟨hx, i, h hi, hxi⟩

@[simp] private theorem emptyPts : points C ∅ = ∅ := by
  ext x
  simp [points]

private theorem unionPts (s t : Finset ℕ) :
    points C (s ∪ t) = points C s ∪ points C t := by
  ext x
  simp only [points, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_union]
  grind

private def Good (u o : Finset ℕ) (h : ℕ) (p : Finset ℕ × ℕ) : Prop :=
  p.1 ⊆ u ∧
  points C p.1 ∪ points C o = points C u ∪ points C o ∧
  (∀ i ∈ p.1, ∃ x ∈ points C {i}, x ∉ points C (p.1.erase i) ∪ points C o) ∧
  p.2 ≤ 1 + 2 * h * p.1.card

private theorem dropBlock {u o : Finset ℕ} {h : ℕ} (cov : points C u ⊆ points C o) :
    Good C u o h (∅, 1) := by
  simp [Good, Set.union_eq_self_of_subset_left cov]

private theorem combine {l r o : Finset ℕ} {a b : Finset ℕ × ℕ} {m n : ℕ}
    (fail : ¬ points C (l ∪ r) ⊆ points C o)
    (ha : Good C l (r ∪ o) m a) (hb : Good C r (a.1 ∪ o) n b) :
    Good C (l ∪ r) o (max m n + 1) (a.1 ∪ b.1, 1 + a.2 + b.2) := by
  obtain ⟨sa, ea, wa, ca⟩ := ha
  obtain ⟨sb, eb, wb, cb⟩ := hb
  rw [unionPts] at ea eb
  have eq : points C (a.1 ∪ b.1) ∪ points C o = points C (l ∪ r) ∪ points C o := by
    rw [unionPts, unionPts]
    calc
      _ = points C b.1 ∪ (points C a.1 ∪ points C o) := by ac_rfl
      _ = points C r ∪ (points C a.1 ∪ points C o) := eb
      _ = points C a.1 ∪ (points C r ∪ points C o) := by ac_rfl
      _ = _ := ea.trans (Set.union_assoc _ _ _).symm
  have dis : Disjoint a.1 b.1 := by
    apply Finset.disjoint_left.mpr
    intro i ia ib
    obtain ⟨x, hx, hn⟩ := wa i ia
    exact hn (Or.inr (monoPts C (Finset.singleton_subset_iff.mpr
      (Finset.mem_union_left o (sb ib))) hx))
  refine ⟨Finset.union_subset_union sa sb, eq, ?_, ?_⟩
  · change ∀ i ∈ a.1 ∪ b.1, ∃ x ∈ points C {i},
      x ∉ points C ((a.1 ∪ b.1).erase i) ∪ points C o
    intro i hi
    rcases Finset.mem_union.mp hi with ia | ib
    · obtain ⟨x, hx, hn⟩ := wa i ia
      rw [unionPts] at hn
      have sub : (a.1 ∪ b.1).erase i ⊆ a.1.erase i ∪ r := by
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_union] at hj ⊢
        exact hj.2.imp (fun h => ⟨hj.1, h⟩) (fun h => sb h)
      refine ⟨x, hx, fun h => hn ?_⟩
      rw [← Set.union_assoc, ← unionPts]
      exact Set.union_subset_union (monoPts C sub) (Set.Subset.rfl) h
    · obtain ⟨x, hx, hn⟩ := wb i ib
      rw [unionPts] at hn
      have sub : (a.1 ∪ b.1).erase i ⊆ b.1.erase i ∪ a.1 := by
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_union] at hj ⊢
        exact hj.2.symm.imp (fun h => ⟨hj.1, h⟩) id
      refine ⟨x, hx, fun h => hn ?_⟩
      rw [← Set.union_assoc, ← unionPts]
      exact Set.union_subset_union (monoPts C sub) (Set.Subset.rfl) h
  · have pos : 0 < (a.1 ∪ b.1).card := by
      by_contra! hz
      have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
      rw [he, emptyPts, Set.empty_union] at eq
      apply fail
      rw [eq]
      exact Set.subset_union_left
    change 1 + a.2 + b.2 ≤ 1 + 2 * (max m n + 1) * (a.1 ∪ b.1).card
    rw [Finset.card_union_of_disjoint dis] at pos ⊢
    have am := Nat.mul_le_mul_right a.1.card (Nat.mul_le_mul_left 2 (le_max_left m n))
    have bn := Nat.mul_le_mul_right b.1.card (Nat.mul_le_mul_left 2 (le_max_right m n))
    rw [Nat.mul_add 2, Nat.add_mul, Nat.mul_add (2 * max m n), Nat.mul_one]
    omega

private theorem runGood (test : Test)
    (ok : ∀ s t, test s t = true ↔ points C s ⊆ points C t)
    (tree : Block) (o : Finset ℕ) :
    Good C tree.ids o tree.height (prune test tree o) := by
  induction tree generalizing o with
  | leaf i =>
    rw [Block.ids, Block.height, prune]
    split
    · exact dropBlock C ((ok _ _).mp ‹_›)
    · rename_i h
      obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (mt (ok _ _).mpr h)
      simp [Good]
      exact ⟨x, hx, hn⟩
  | fork l r ihl ihr =>
    rw [Block.ids, Block.height, prune]
    split
    · exact dropBlock C ((ok _ _).mp ‹_›)
    · rename_i h
      exact combine C (mt (ok _ _).mpr h) (ihl _) (ihr _)

end OMA.S_mo_434721_c2

open OMA.S_mo_434721_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_434721_c2.main := by
  intro d C test ok tree
  simpa [Good] using runGood C test ok tree ∅
