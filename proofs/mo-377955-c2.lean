import OMAStatements.S_mo_377955_c2

open Finset

namespace OMA.S_mo_377955_c2

private def weight (i : ℕ) : ℕ := 2 ^ i

private lemma lower_bits (k : ℕ) : (∑ i ∈ range k, weight i) < weight k := by
  unfold weight
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

-- Compare the highest possible bit, then remove it from both sets.
private lemma unique_bits (k : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ range k) (ht : t ⊆ range k)
    (h : s.sum weight = t.sum weight) : s = t := by
  induction k generalizing s t with
  | zero =>
    simp at hs ht
    exact hs.trans ht.symm
  | succ k ih =>
    have splitBit (u : Finset ℕ) (hu : u ⊆ range (k+1)) :
        u.erase k ⊆ range k ∧
        u.sum weight = (u.erase k).sum weight + (if k ∈ u then weight k else 0) := by
      constructor
      · intro i hi
        obtain ⟨hne, hm⟩ := mem_erase.mp hi
        have := mem_range.mp (hu hm)
        exact mem_range.mpr (by omega)
      · by_cases hk : k ∈ u
        · rw [if_pos hk, sum_erase_add _ _ hk]
        · rw [if_neg hk, erase_eq_of_notMem hk, add_zero]
    obtain ⟨sa, sb⟩ := splitBit s hs
    obtain ⟨ta, tb⟩ := splitBit t ht
    have sl := lt_of_le_of_lt (sum_le_sum_of_subset sa) (lower_bits k)
    have tl := lt_of_le_of_lt (sum_le_sum_of_subset ta) (lower_bits k)
    change (s.erase k).sum weight < weight k at sl
    change (t.erase k).sum weight < weight k at tl
    rw [sb, tb] at h
    have same : k ∈ s ↔ k ∈ t := by split_ifs at h <;> first | tauto | omega
    rw [if_congr same rfl rfl] at h
    have eq := ih _ _ sa ta (Nat.add_right_cancel h)
    ext i
    by_cases hi : i = k
    · subst i; exact same
    · simpa [hi] using (show i ∈ s.erase k ↔ i ∈ t.erase k by rw [eq])

variable {n : ℕ}

private def pos (x : Fin n × Fin n) : ℕ := x.1.val * n + x.2.val

private lemma before (x y : Fin n × Fin n) (h : x.1.val < y.1.val) :
    pos x < y.1.val * n := by
  have a := Nat.mul_le_mul_right n (show x.1.val + 1 ≤ y.1.val from h)
  rw [Nat.succ_mul] at a
  unfold pos
  omega

private lemma distinct_pos : Function.Injective (@pos n) := by
  intro x y h
  have he : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with l | e | g
    · have := before x y l
      unfold pos at *
      omega
    · exact e
    · have := before y x g
      unfold pos at *
      omega
  unfold pos at h
  rw [he] at h
  exact Prod.ext (Fin.ext he) (Fin.ext (Nat.add_left_cancel h))

open Classical in
private noncomputable def bits (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) :=
  (univ.filter fun x : Fin n × Fin n => G.Adj (σ x.1) (σ x.2)).image pos

private lemma mem_bits (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (x : Fin n × Fin n) : pos x ∈ bits G σ ↔ G.Adj (σ x.1) (σ x.2) := by
  simp [bits, distinct_pos.eq_iff]

private lemma bounded (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    bits G σ ⊆ range (n*n) := by
  intro i hi
  obtain ⟨x, _, rfl⟩ := mem_image.mp hi
  have a := Nat.mul_le_mul_right n (show x.1.val + 1 ≤ n from x.1.isLt)
  rw [Nat.succ_mul] at a
  apply mem_range.mpr
  unfold pos
  omega

private lemma encode (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    objective G σ = (bits G σ).sum weight := by
  classical
  unfold bits
  rw [sum_image distinct_pos.injOn, sum_filter]
  apply sum_congr rfl
  intro x _
  simp [Matrix.mul_apply, P]
  simp [adjMat, pos, weight, mul_ite]

private lemma attainable (G : Digraph (Fin n)) : F G ∈ Set.range (objective G) :=
  Nat.sInf_mem (Set.range_nonempty _)

end OMA.S_mo_377955_c2

open OMA.S_mo_377955_c2

theorem OMA.solution : type_of% @OMA.S_mo_377955_c2.main := by
  intro n G H
  constructor
  · intro h
    obtain ⟨σ, hs⟩ := attainable G
    obtain ⟨τ, ht⟩ := attainable H
    rw [← hs, ← ht, encode, encode] at h
    have e := unique_bits _ _ _ (bounded G σ) (bounded H τ) h
    refine ⟨σ.symm.trans τ, fun i j => ?_⟩
    have a : pos (σ.symm i, σ.symm j) ∈ bits G σ ↔
        pos (σ.symm i, σ.symm j) ∈ bits H τ := by rw [e]
    simpa only [mem_bits, Equiv.apply_symm_apply, Equiv.trans_apply] using a
  · rintro ⟨ρ, hρ⟩
    have rel (σ : Equiv.Perm (Fin n)) :
        objective G σ = objective H (σ.trans ρ) := by
      rw [encode, encode]
      have e : bits G σ = bits H (σ.trans ρ) := by
        classical
        unfold bits
        apply congrArg (Finset.image pos)
        ext x
        rw [mem_filter, mem_filter]
        exact and_congr_right fun _ => hρ _ _
      rw [e]
    apply congrArg sInf
    ext v
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.trans ρ, (rel σ).symm⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨τ.trans ρ.symm, ?_⟩
      rw [rel]
      congr 1
      ext i
      simp
