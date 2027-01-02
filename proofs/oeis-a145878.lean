import OMAStatements.S_oeis_a145878
import Mathlib

/-!
Proof for A145878 (McGinnis recurrence and polynomial formulas).
Decomposition at the last strong fixed point m: a permutation of Fin (m+1+b) whose last strong fixed
point is m is a block sum of a permutation of Fin m, the fixed point m, and a permutation of Fin b with
no strong fixed point; strong fixed points of a block sum are those of the blocks.
The polynomial formulas follow from the recurrence by induction on k, with the values of T(r,0), r < 8,
from the row sum identity.
-/

namespace OMA.P_oeis_a145878
open OMA.S_oeis_a145878 Equiv Finset
open scoped Classical

variable {a b n : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) (p : Perm (Fin n))

/-- block sum of permutations -/
def bs : Perm (Fin (a + b)) := finSumFinEquiv.permCongr (σ.sumCongr τ)

@[simp] lemma bs_left (i : Fin a) : bs σ τ (Fin.castAdd b i) = Fin.castAdd b (σ i) := by
  simp [bs]

@[simp] lemma bs_right (i : Fin b) : bs σ τ (Fin.natAdd a i) = Fin.natAdd a (τ i) := by
  simp [bs]

lemma sf_left (j : Fin a) :
    IsStrongFixed (bs σ τ) (Fin.castAdd b j) ↔ IsStrongFixed σ j := by
  simp only [IsStrongFixed, Fin.forall_fin_add, bs_left, bs_right, Fin.lt_def, Fin.val_castAdd,
    Fin.val_natAdd]
  have := j.isLt
  exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, by omega⟩, h.2, by omega⟩⟩

lemma sf_right (j : Fin b) :
    IsStrongFixed (bs σ τ) (Fin.natAdd a j) ↔ IsStrongFixed τ j := by
  simp only [IsStrongFixed, Fin.forall_fin_add, bs_left, bs_right, Fin.lt_def, Fin.val_castAdd,
    Fin.val_natAdd, add_lt_add_iff_left]
  exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨fun i _ => Nat.lt_add_right _ (σ i).isLt, h.1⟩,
    fun i _ => by have := i.isLt; omega, h.2⟩⟩

lemma sfix_bs : sfix (bs σ τ) = sfix σ + sfix τ := by
  simp only [sfix, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fin.sum_univ_add,
    sf_left, sf_right]

lemma sf_one : IsStrongFixed (1 : Perm (Fin 1)) 0 := by simp [IsStrongFixed]

lemma sfix_one : sfix (1 : Perm (Fin 1)) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨0, sf_one⟩⟩

lemma T_eq (n k : ℕ) : T n k = #{p : Perm (Fin n) | sfix p = k} := Nat.subtype_card _ (by simp)

lemma sf_fixed (j : Fin n) (h : IsStrongFixed p j) : p j = j := by
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_)
  · simpa using Perm.perm_symm_on_of_perm_on_finite (p := (j < ·)) h.2 c
  · simpa using Perm.perm_symm_on_of_perm_on_finite (p := (· < j)) h.1 c

lemma split (p : Perm (Fin (a + b))) (h : ∀ i : Fin a, (p (Fin.castAdd b i) : ℕ) < a) :
    ∃ σ τ, bs σ τ = p := by
  obtain ⟨⟨σ, τ⟩, hq⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := finSumFinEquiv.symm.permCongr p) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, h i⟩, finSumFinEquiv.eq_symm_apply.2 rfl⟩)
  exact ⟨σ, τ, finSumFinEquiv.permCongr.eq_symm_apply.1 hq⟩

lemma bs_inj : Function.Injective2 (@bs a b) := fun _ _ _ _ h =>
  Prod.mk.inj <| Perm.sumCongrHom_injective <| finSumFinEquiv.permCongr.injective h

def IsLast (m : Fin n) : Prop := IsGreatest {j | IsStrongFixed p j} m

def phi : Perm (Fin (a + 1 + b)) := bs (bs σ 1) τ

lemma isLast_phi (h : a < a + 1 + b) : IsLast (phi σ τ) ⟨a, h⟩ ↔ sfix τ = 0 := by
  rw [sfix, Finite.card_eq_zero_iff, isEmpty_subtype]
  refine ⟨fun H j hj => ?_, fun H => ⟨(sf_left _ _ (Fin.last a)).2 ((sf_right _ _ 0).2 sf_one),
    fun j hj => ?_⟩⟩
  · have : a + 1 + (j : ℕ) ≤ a := H.2 ((sf_right _ _ _).2 hj)
    omega
  · induction j using Fin.addCases with
    | left i => exact i.is_le
    | right i => exact absurd ((sf_right _ _ _).1 hj) (H i)

lemma key (n m k : ℕ) (hm : m < n) :
    #{p : Perm (Fin n) | sfix p = k + 1 ∧ IsLast p ⟨m, hm⟩} = T m k * T (n - 1 - m) 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, n = m + 1 + b := ⟨n - 1 - m, by omega⟩
  rw [show m + 1 + b - 1 - m = b by omega, T_eq, T_eq, ← card_product]
  symm
  refine card_bij (fun x _ => phi x.1 x.2) (fun x hx => ?_)
    (fun x _ y _ h => Prod.ext (bs_inj (bs_inj h).1).1 (bs_inj h).2) fun p hp => ?_
  · simp at hx
    exact (mem_filter_univ _).2 ⟨by simp [phi, sfix_bs, sfix_one, hx], (isLast_phi _ _ _).2 hx.2⟩
  · simp at hp
    obtain ⟨hk, hl⟩ := hp
    obtain ⟨ρ, τ, rfl⟩ := split p fun i => Nat.lt_succ_of_le <|
      (show Fin.castAdd b i ≤ ⟨m, hm⟩ from i.is_le).lt_or_eq.elim (fun h => (hl.1.1 _ h).le)
        fun h => ((congrArg p h).trans (sf_fixed p _ hl.1)).le
    obtain ⟨σ, ρ', rfl⟩ := split ρ fun i => by
      have := hl.1.1 (Fin.castAdd b (Fin.castAdd 1 i)) i.isLt
      rw [bs_left] at this
      exact this
    obtain rfl := Subsingleton.elim ρ' 1
    have := (isLast_phi _ _ _).1 hl
    simp [sfix_bs, sfix_one] at hk
    exact ⟨(σ, τ), by simp; omega, rfl⟩

lemma sfix_le : sfix p ≤ n := (Finite.card_subtype_le _).trans_eq (Nat.card_fin n)

lemma T_zero_of_lt {n k : ℕ} (h : n < k) : T n k = 0 :=
  Nat.card_eq_zero.2 <| .inl ⟨fun p => ((sfix_le p.1).trans_lt h).ne p.2⟩

lemma recR (n k : ℕ) : T n (k + 1) = ∑ m ∈ range n, T m k * T (n - 1 - m) 0 := by
  rw [← Fin.sum_univ_eq_sum_range, ← sum_congr rfl fun (m : Fin n) _ => key n m k m.isLt, T_eq,
    ← card_biUnion]
  · congr 1
    ext p
    simp
    intro h
    obtain ⟨⟨j, hj⟩⟩ := (Nat.card_ne_zero.1 (show sfix p ≠ 0 by omega)).1
    exact Set.exists_max_image {j | IsStrongFixed p j} id (Set.toFinite _) ⟨j, hj⟩
  · exact fun x _ y _ hxy => disjoint_filter.2 fun p _ h1 h2 => hxy (h1.2.unique h2.2)

lemma rec2 (r k : ℕ) : T (r + (k + 1)) (k + 1) = ∑ j ∈ range (r + 1), T (r - j + k) k * T j 0 := by
  rw [recR, ← sum_range_reflect, ← sum_subset (range_subset_range.2 (show r + 1 ≤ r + (k + 1) by omega))
    fun j hj hj' => by
      simp at hj hj'
      rw [T_zero_of_lt (by omega), zero_mul]]
  refine sum_congr rfl fun j hj => ?_
  simp at hj
  congr 2 <;> omega

lemma recur (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    T n k = ∑ i ∈ Icc 1 (n - k + 1), T (n - i) (k - 1) * T (i - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [rec2, Nat.add_sub_cancel, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  simp at hj
  congr 2 <;> omega

lemma rowsum (m : ℕ) : ∑ k ∈ range (m + 1), T m k = m.factorial := by
  simp only [T_eq]
  rw [← card_eq_sum_card_fiberwise fun p _ => mem_range_succ_iff.2 (sfix_le p)]
  simp [Fintype.card_perm]

lemma row0 (n : ℕ) : T n 0 + ∑ m ∈ range n, m.factorial * T (n - 1 - m) 0 = n.factorial := by
  rw [← rowsum n, sum_range_succ', add_comm]
  simp only [recR]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  simp at hm
  rw [← sum_mul, ← rowsum m]
  congr 1
  exact sum_subset (range_subset_range.2 (by omega)) fun k _ hk => T_zero_of_lt (by simp at hk; omega)

lemma row0vals : T 0 0 = 1 ∧ T 1 0 = 0 ∧ T 2 0 = 1 ∧ T 3 0 = 3 ∧ T 4 0 = 14 ∧ T 5 0 = 77 ∧
    T 6 0 = 497 ∧ T 7 0 = 3676 := by
  have h0 := row0 0
  have h1 := row0 1
  have h2 := row0 2
  have h3 := row0 3
  have h4 := row0 4
  have h5 := row0 5
  have h6 := row0 6
  have h7 := row0 7
  simp [sum_range_succ, Nat.factorial] at *
  omega

lemma polys (k : ℕ) : (T (0 + k) k : ℚ) = 1 ∧ (T (1 + k) k : ℚ) = 0 ∧ (T (2 + k) k : ℚ) = k + 1 ∧
    (T (3 + k) k : ℚ) = 3 * k + 3 ∧
    (T (4 + k) k : ℚ) = (k + 1) * (k + 28) / 2 ∧
    (T (5 + k) k : ℚ) = (k + 1) * (3 * k + 77) ∧
    (T (6 + k) k : ℚ) = (k + 1) * (k ^ 2 + 110 * k + 2982) / 6 ∧
    (T (7 + k) k : ℚ) = (k + 1) * (3 * k ^ 2 + 235 * k + 7352) / 2 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := row0vals
  induction k with
  | zero => norm_num [*]
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    rw [zero_add] at h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [rec2]
      simp [sum_range_succ, *] <;> ring

end OMA.P_oeis_a145878

theorem OMA.solution : type_of% @OMA.S_oeis_a145878.main :=
  ⟨OMA.P_oeis_a145878.recur, by simpa only [forall_and] using fun k => (OMA.P_oeis_a145878.polys k).2.2.2⟩
