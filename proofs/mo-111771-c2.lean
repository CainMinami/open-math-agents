import OMAStatements.S_mo_111771_c2

open Finset
open scoped Pointwise

namespace CountOvergroups

variable {G : Type} [Group G] [Finite G]

private theorem growth {K L : Subgroup G} (h : K < L) :
    2 * Nat.card K ≤ Nat.card L := by
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le h.le
  have hm2 : 2 ≤ m := by
    by_contra! ht
    have e := Nat.mul_le_mul_left (Nat.card K) (show m ≤ 1 by omega)
    rw [mul_one, ← hm] at e
    exact h.ne (Subgroup.eq_of_le_of_card_ge h.le e)
  rw [hm, mul_comm 2]
  exact Nat.mul_le_mul_left _ hm2

private theorem bound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hg : Nat.card G = k * l) (n : ℕ) (K : Subgroup G)
    (S : Finset (Subgroup G)) (hs : ∀ L ∈ S, K ≤ L ∧ Nat.card L = k)
    (size : k < 2 ^ (n+1) * Nat.card K) :
    S.card ≤ (2*l)^n := by
  classical
  let := Fintype.ofFinite G
  induction n using Nat.strong_induction_on generalizing K S with
  | h n ih =>
    by_cases small : k ≤ Nat.card K
    · have sub : S ⊆ {K} := by
        intro L hL
        obtain ⟨hle, he⟩ := hs L hL
        exact mem_singleton.mpr (Subgroup.eq_of_le_of_card_ge hle (he.le.trans small)).symm
      exact (card_le_card sub).trans (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega))
    obtain hS | hS := S.eq_empty_or_nonempty
    · simp [hS]
    have half : 2 * Nat.card K ≤ k := by
      obtain ⟨L, hL⟩ := hS
      obtain ⟨hle, he⟩ := hs L hL
      exact (growth (lt_of_le_of_ne hle (by rintro rfl; omega))).trans he.le
    cases n with
    | zero => simp only [zero_add, pow_one] at size; omega
    | succ n =>
      let P := fun (L : Subgroup G) (x : G) => x ∈ L ∧ x ∉ K
      have row (L : Subgroup G) (hL : L ∈ S) :
          (∑ x : G, if P L x then 1 else 0 : ℕ) = k - Nat.card K := by
        obtain ⟨hle, he⟩ := hs L hL
        rw [sum_boole, Nat.cast_id]
        have eq : univ.filter (P L) = (L : Set G).toFinset \ (K : Set G).toFinset := by
          ext x
          simp [P]
        rw [eq, card_sdiff_of_subset, Set.toFinset_card, Set.toFinset_card,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        · exact congrArg (fun a => a - Nat.card K) he
        · simpa using (show (K : Set G) ⊆ (L : Set G) from hle)
      have col (x : G) :
          (∑ L ∈ S, if P L x then 1 else 0 : ℕ) ≤ (2*l)^n := by
        rw [sum_boole, Nat.cast_id]
        by_cases hx : x ∈ K
        · simp [P, hx]
        let J := K ⊔ Subgroup.closure ({x} : Set G)
        have lt : K < J := by
          refine ⟨le_sup_left, fun h => hx (h ?_)⟩
          exact (show Subgroup.closure ({x} : Set G) ≤ J from le_sup_right)
            (Subgroup.subset_closure (Set.mem_singleton x))
        apply ih n (Nat.lt_succ_self n) J
        · intro L hL
          obtain ⟨hS, hP⟩ := mem_filter.mp hL
          obtain ⟨hle, he⟩ := hs L hS
          refine ⟨sup_le hle ?_, he⟩
          rw [Subgroup.closure_le, Set.singleton_subset_iff]
          exact hP.1
        · rw [pow_succ 2 (n+1), mul_assoc] at size
          exact size.trans_le (Nat.mul_le_mul_left _ (growth lt))
      have count : S.card * (k - Nat.card K) ≤ k*l * (2*l)^n := by
        calc
          _ = ∑ L ∈ S, ∑ x : G, if P L x then 1 else 0 := by
            rw [sum_congr rfl row, sum_const, smul_eq_mul]
          _ ≤ ∑ _x : G, (2*l)^n := by rw [sum_comm]; exact sum_le_sum fun x _ => col x
          _ = _ := by rw [sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, hg]
      apply Nat.le_of_mul_le_mul_left _ hk
      calc
        k * S.card ≤ (2 * (k - Nat.card K)) * S.card := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (S.card * (k - Nat.card K)) := by ring
        _ ≤ 2 * (k*l * (2*l)^n) := Nat.mul_le_mul_left _ count
        _ = _ := by rw [pow_succ]; ring

end CountOvergroups

theorem OMA.solution : type_of% @OMA.S_mo_111771_c2.main := by
  classical
  intro G _ _ H k l _ hk hg
  have kp : 0 < k := hk ▸ Nat.card_pos (α := H)
  have lp : 0 < l := by
    have hp : 0 < Nat.card G := Nat.card_pos
    rw [hg] at hp
    exact Nat.pos_of_mul_pos_left hp
  let := Fintype.ofFinite (Subgroup G)
  let S := univ.filter fun L : Subgroup G => Nat.card L = k
  let f := fun L : Subgroup G => (L : Set G)
  have sub : MulAction.orbit (MulAut G) (H : Set G) ⊆ f '' (S : Set (Subgroup G)) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨H.map a.toMonoidHom, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact (Nat.card_congr (H.equivMapOfInjective a.toMonoidHom a.injective).toEquiv).symm.trans hk
  rw [MulAction.index_stabilizer]
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_image_le (f := f) (s := (S : Set (Subgroup G)))).trans
  rw [Set.ncard_coe_finset]
  apply CountOvergroups.bound kp lp hg _ ⊥
  · exact fun L hL => ⟨bot_le, (mem_filter.mp hL).2⟩
  · rw [Subgroup.card_bot, mul_one]
    exact Nat.lt_pow_succ_log_self (by decide) k
