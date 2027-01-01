import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1
-- Credit: @Zauberio

/-!
# Counting and Averaging Collision Bound (`R4.H1.R1.H2.R1.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H4`: for any length-compressing
function `h` with `(h z).length = z.length / 3` and any fixed-advice inverter `invert`
succeeding on `f z = [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z`
with probability `≥ 1 / n^k`, at most `2^(2 * (n / 3))` inputs can be fixed points of
`invert (n, f ·, r)`, and averaging over the `(n - n / 3)`-bit message yields a fixed `x0`
producing genuine `h`-collisions on at least a `1 / n^(k + 1)` fraction of keys `s`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R1_H4

private lemma exists_two_mul_pow_le_two_pow_div3 (k : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → 2 * n ^ k ≤ 2 ^ (n / 3) := by
  let C : ℕ := 2 * (6 * (k + 1)) ^ k
  refine ⟨max 2 (3 * (k + 1) * (C + 1)), le_max_left _ _, fun n hn => ?_⟩
  have hn_big : 3 * (k + 1) * (C + 1) ≤ n := le_trans (le_max_right _ _) hn
  let t : ℕ := n / (3 * (k + 1))
  have ht_ge : C + 1 ≤ t := by
    have hpos : 0 < 3 * (k + 1) := by positivity
    exact (Nat.le_div_iff_mul_le hpos).2 (by linarith)
  have ht_pos : 1 ≤ t := by omega
  have ht_C : C ≤ t := by omega
  have hn_le : n ≤ 6 * (k + 1) * t := by
    have hdiv : n < 3 * (k + 1) * t + 3 * (k + 1) := by
      have hpos : 0 < 3 * (k + 1) := by positivity
      have hdm : 3 * (k + 1) * t + n % (3 * (k + 1)) = n := Nat.div_add_mod n (3 * (k + 1))
      have hml := Nat.mod_lt n hpos
      omega
    nlinarith
  have h1 : 2 * n ^ k ≤ t ^ (k + 1) := by
    calc 2 * n ^ k
        ≤ 2 * (6 * (k + 1) * t) ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_le k)
      _ = C * t ^ k := by rw [mul_pow, ← mul_assoc]
      _ ≤ t * t ^ k := Nat.mul_le_mul_right _ ht_C
      _ = t ^ (k + 1) := by rw [pow_succ']
  have h2 : t ^ (k + 1) ≤ 2 ^ (t * (k + 1)) := by
    calc t ^ (k + 1)
        ≤ (2 ^ t) ^ (k + 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) (k + 1)
      _ = 2 ^ (t * (k + 1)) := by rw [← pow_mul]
  have h3 : t * (k + 1) ≤ n / 3 := by
    have hmul : 3 * (t * (k + 1)) ≤ n := by
      have hle : 3 * (k + 1) * t ≤ n := Nat.mul_div_le n (3 * (k + 1))
      linarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).2 (by linarith)
  exact le_trans (le_trans h1 h2) (Nat.pow_le_pow_right (by norm_num) h3)

private lemma decode_wrapped_eq (h : List Bool → List Bool)
    (hlen : ∀ z : List Bool, (h z).length = z.length / 3)
    {z z' : List Bool}
    (heq : [decide (z'.length % 3 = 1), decide (z'.length % 3 = 2)] ++ z'.take (z'.length / 3) ++ h z' =
           [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z) :
    z'.length = z.length ∧ z'.take (z.length / 3) = z.take (z.length / 3) ∧ h z' = h z := by
  have hlen_eq := congrArg List.length heq
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, hlen] at hlen_eq
  have hdiv : z'.length / 3 = z.length / 3 := by
    have h1 : min (z'.length / 3) z'.length = z'.length / 3 := Nat.min_eq_left (Nat.div_le_self _ _)
    have h2 : min (z.length / 3) z.length = z.length / 3 := Nat.min_eq_left (Nat.div_le_self _ _)
    omega
  have heq' : decide (z'.length % 3 = 1) :: decide (z'.length % 3 = 2) ::
      (z'.take (z'.length / 3) ++ h z') =
      decide (z.length % 3 = 1) :: decide (z.length % 3 = 2) ::
      (z.take (z.length / 3) ++ h z) := by
    simpa [List.append_assoc] using heq
  have hb1 : decide (z'.length % 3 = 1) = decide (z.length % 3 = 1) := (List.cons.inj heq').1
  have heq'' := (List.cons.inj heq').2
  have hb2 : decide (z'.length % 3 = 2) = decide (z.length % 3 = 2) := (List.cons.inj heq'').1
  have htail : z'.take (z'.length / 3) ++ h z' = z.take (z.length / 3) ++ h z := (List.cons.inj heq'').2
  have hmod : z'.length % 3 = z.length % 3 := by
    have h1 : z'.length % 3 = 1 ↔ z.length % 3 = 1 := by
      simpa only [decide_eq_decide] using hb1
    have h2 : z'.length % 3 = 2 ↔ z.length % 3 = 2 := by
      simpa only [decide_eq_decide] using hb2
    omega
  have hzlen : z'.length = z.length := by omega
  rw [hdiv] at htail
  have htake_len : (z'.take (z.length / 3)).length = (z.take (z.length / 3)).length := by
    simp [List.length_take, hzlen]
  obtain ⟨htake, hh⟩ := List.append_inj htail htake_len
  exact ⟨hzlen, htake, hh⟩

private def joinFn {n : ℕ} (s : Fin (n / 3) → Bool) (x0 : Fin (n - n / 3) → Bool) : Fin n → Bool :=
  fun i => if hi : i.val < n / 3 then s ⟨i.val, hi⟩ else x0 ⟨i.val - n / 3, by omega⟩

private lemma list_ofFn_joinFn {n : ℕ} (s : Fin (n / 3) → Bool) (x0 : Fin (n - n / 3) → Bool) :
    List.ofFn (joinFn s x0) = List.ofFn s ++ List.ofFn x0 := by
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_append]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, joinFn]
    by_cases hlt : i < n / 3
    · rw [dif_pos hlt, List.getElem_append_left (by simp [List.length_ofFn, hlt])]
      simp [List.getElem_ofFn]
    · rw [dif_neg hlt, List.getElem_append_right (by simp [List.length_ofFn]; omega)]
      simp [List.getElem_ofFn, List.length_ofFn]

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H4 := by
  intro h hlen invert k
  obtain ⟨N, hN2, hpow⟩ := exists_two_mul_pow_le_two_pow_div3 k
  refine ⟨N, by omega, fun n hn r hgood => ?_⟩
  let f : List Bool → List Bool := fun z =>
    [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z
  let Good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool => f (invert (n, f (List.ofFn x), r)) = f (List.ofFn x)
  let Self : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool =>
      f (invert (n, f (List.ofFn x), r)) = f (List.ofFn x) ∧
      invert (n, f (List.ofFn x), r) = List.ofFn x
  let Coll : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool =>
      f (invert (n, f (List.ofFn x), r)) = f (List.ofFn x) ∧
      invert (n, f (List.ofFn x), r) ≠ List.ofFn x
  -- 1. Good ⊆ Coll ∪ Self
  have hGood_sub : Good ⊆ Coll ∪ Self := by
    intro x hx
    simp only [Good, Coll, Self, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hfix : invert (n, f (List.ofFn x), r) = List.ofFn x
    · exact Or.inr ⟨hx, hfix⟩
    · exact Or.inl ⟨hx, hfix⟩
  have hGood_le : Good.card ≤ Coll.card + Self.card :=
    (Finset.card_le_card hGood_sub).trans (Finset.card_union_le Coll Self)
  -- 2. Bound Self.card ≤ 2 ^ (2 * (n / 3)) via injection into Fin (2 * (n / 3)) → Bool
  let imgCode : (Fin n → Bool) → (Fin (2 * (n / 3)) → Bool) := fun x i =>
    let body := (List.ofFn x).take (n / 3) ++ h (List.ofFn x)
    body[i.val]?.getD false
  have hbody_len : ∀ x : Fin n → Bool,
      ((List.ofFn x).take (n / 3) ++ h (List.ofFn x)).length = 2 * (n / 3) := by
    intro x
    simp only [List.length_append, List.length_take, hlen, List.length_ofFn]
    have : min (n / 3) n = n / 3 := Nat.min_eq_left (Nat.div_le_self _ _)
    omega
  have himg_inj : Set.InjOn imgCode (Self : Set (Fin n → Bool)) := by
    intro x1 hx1 x2 hx2 hcode
    simp only [Finset.mem_coe, Self, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hbody_eq :
        (List.ofFn x1).take (n / 3) ++ h (List.ofFn x1) =
        (List.ofFn x2).take (n / 3) ++ h (List.ofFn x2) := by
      apply List.ext_getElem
      · rw [hbody_len x1, hbody_len x2]
      · intro i hi1 hi2
        have hi : i < 2 * (n / 3) := by rw [← hbody_len x1]; exact hi1
        have hci := congrFun hcode ⟨i, hi⟩
        dsimp only [imgCode] at hci
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hci
        simpa using hci
    have hf_eq : f (List.ofFn x1) = f (List.ofFn x2) := by
      dsimp only [f]
      simp only [List.length_ofFn, List.append_assoc]
      rw [hbody_eq]
    have hx_list : List.ofFn x1 = List.ofFn x2 := by
      rw [← hx1.2, ← hx2.2, hf_eq]
    exact List.ofFn_injective hx_list
  have hSelf_le : Self.card ≤ 2 ^ (2 * (n / 3)) := by
    have hle := Finset.card_le_card_of_injOn imgCode (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) himg_inj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle
  -- 3. Relate Coll.card to sum over x0 of CollFor x0
  let CollFor : (Fin (n - n / 3) → Bool) → Finset (Fin (n / 3) → Bool) := fun x0 =>
    Finset.univ.filter fun s : Fin (n / 3) → Bool =>
      let z := List.ofFn s ++ List.ofFn x0
      let x2 := (invert (n, f z, r)).drop (n / 3)
      x2.length = n - n / 3 ∧ List.ofFn x0 ≠ x2 ∧
      h (List.ofFn s ++ List.ofFn x0) = h (List.ofFn s ++ x2)
  have hColl_le_sum : Coll.card ≤ ∑ x0 : Fin (n - n / 3) → Bool, (CollFor x0).card := by
    let Pairs : Finset ((Fin (n - n / 3) → Bool) × (Fin (n / 3) → Bool)) :=
      Finset.univ.sigma CollFor |>.map
        ⟨fun p => (p.1, p.2), fun a b hab => by cases a; cases b; simp_all⟩
    have hPairs_card : Pairs.card = ∑ x0 : Fin (n - n / 3) → Bool, (CollFor x0).card := by
      simp [Pairs, Finset.card_sigma]
    rw [← hPairs_card]
    let splitMap : (Fin n → Bool) → (Fin (n - n / 3) → Bool) × (Fin (n / 3) → Bool) := fun x =>
      (fun j => x ⟨n / 3 + j.val, by omega⟩, fun i => x ⟨i.val, by omega⟩)
    apply Finset.card_le_card_of_injOn splitMap
    · intro x hx
      simp only [Finset.mem_coe, Coll, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, Pairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
        true_and]
      refine ⟨⟨(splitMap x).1, (splitMap x).2⟩, ?_, rfl⟩
      simp only [CollFor, Finset.mem_filter, Finset.mem_univ, true_and]
      have hjoin_eq : joinFn (splitMap x).2 (splitMap x).1 = x := by
        funext i
        simp only [joinFn, splitMap]
        split_ifs with hlt
        · rfl
        · congr 1
          apply Fin.ext
          dsimp
          omega
      have hz_eq : List.ofFn (splitMap x).2 ++ List.ofFn (splitMap x).1 = List.ofFn x := by
        rw [← list_ofFn_joinFn, hjoin_eq]
      rw [hz_eq]
      let z := List.ofFn x
      let z' := invert (n, f z, r)
      have hz_len : z.length = n := List.length_ofFn
      have hdec := decode_wrapped_eq h hlen hx.1
      rw [hz_len] at hdec
      obtain ⟨hz'_len, hz'_take, hz'_h⟩ := hdec
      have hz_take : z.take (n / 3) = List.ofFn (splitMap x).2 := by
        dsimp only [z]
        rw [← hz_eq, List.take_left' List.length_ofFn]
      have hz'_decomp : List.ofFn (splitMap x).2 ++ z'.drop (n / 3) = z' := by
        rw [← hz_take, ← hz'_take, List.take_append_drop]
      refine ⟨?_, ?_, ?_⟩
      · simp [List.length_drop, hz'_len]
      · intro heq_x0
        apply hx.2
        change z' = z
        rw [← hz'_decomp, ← heq_x0, hz_eq]
      · rw [hz'_decomp]
        exact hz'_h.symm
    · intro x1 _ x2 _ hsp
      have h1 : joinFn (splitMap x1).2 (splitMap x1).1 = x1 := by
        funext i; simp only [joinFn, splitMap]; split_ifs with hlt
        · rfl
        · congr 1; apply Fin.ext; dsimp; omega
      have h2 : joinFn (splitMap x2).2 (splitMap x2).1 = x2 := by
        funext i; simp only [joinFn, splitMap]; split_ifs with hlt
        · rfl
        · congr 1; apply Fin.ext; dsimp; omega
      rw [← h1, ← h2, hsp]
  -- 4. Averaging contradiction
  by_contra hall
  push Not at hall
  have h2_div_pos : (0 : ℚ) < (2 : ℚ) ^ (n / 3) := by positivity
  have h2_n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 2 ≤ n := le_trans hN2 hn
    exact_mod_cast (by omega : 0 < n)
  have hsum_lt : (∑ x0 : Fin (n - n / 3) → Bool, ((CollFor x0).card : ℚ)) <
      (2 : ℚ) ^ n / (n : ℚ) ^ (k + 1) := by
    have hterm : ∀ x0 : Fin (n - n / 3) → Bool,
        ((CollFor x0).card : ℚ) < (2 : ℚ) ^ (n / 3) / (n : ℚ) ^ (k + 1) := by
      intro x0
      have hx0 := hall x0
      have := (div_lt_iff₀ h2_div_pos).mp hx0
      linarith [show (1 / (n : ℚ) ^ (k + 1)) * (2 : ℚ) ^ (n / 3) =
          (2 : ℚ) ^ (n / 3) / (n : ℚ) ^ (k + 1) by ring]
    have hne : (Finset.univ : Finset (Fin (n - n / 3) → Bool)).Nonempty :=
      Finset.univ_nonempty
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun x0 _ => hterm x0)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at hlt
    have hpow_eq : ((2 ^ (n - n / 3) : ℕ) : ℚ) * ((2 : ℚ) ^ (n / 3) / (n : ℚ) ^ (k + 1)) =
        (2 : ℚ) ^ n / (n : ℚ) ^ (k + 1) := by
      push_cast
      rw [← mul_div_assoc, ← pow_add]
      have hadd : n - n / 3 + n / 3 = n := Nat.sub_add_cancel (Nat.div_le_self _ _)
      rw [hadd]
    rwa [hpow_eq] at hlt
  have hColl_lt : (Coll.card : ℚ) / (2 : ℚ) ^ n < 1 / (n : ℚ) ^ (k + 1) := by
    have hcast : (Coll.card : ℚ) ≤ ∑ x0 : Fin (n - n / 3) → Bool, ((CollFor x0).card : ℚ) := by
      exact_mod_cast hColl_le_sum
    have hlt' : (Coll.card : ℚ) < (2 : ℚ) ^ n / (n : ℚ) ^ (k + 1) := lt_of_le_of_lt hcast hsum_lt
    rw [div_lt_iff₀ h2_n_pos]
    simpa [div_eq_mul_inv, mul_comm] using hlt'
  have hSelf_rat : (Self.card : ℚ) / (2 : ℚ) ^ n ≤ 1 / (2 : ℚ) ^ (n / 3) := by
    have h1 : (Self.card : ℚ) ≤ (2 : ℚ) ^ (2 * (n / 3)) := by exact_mod_cast hSelf_le
    rw [div_le_div_iff₀ h2_n_pos h2_div_pos, one_mul]
    calc (Self.card : ℚ) * (2 : ℚ) ^ (n / 3)
        ≤ (2 : ℚ) ^ (2 * (n / 3)) * (2 : ℚ) ^ (n / 3) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt h2_div_pos)
      _ = (2 : ℚ) ^ (2 * (n / 3) + n / 3) := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ n := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 2 * (n / 3) + n / 3 ≤ n)
  have hGood_split : (Good.card : ℚ) / (2 : ℚ) ^ n ≤
      (Coll.card : ℚ) / (2 : ℚ) ^ n + (Self.card : ℚ) / (2 : ℚ) ^ n := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt h2_n_pos)
    exact_mod_cast hGood_le
  -- 5. Combine with 1/n^(k+1) + 1/2^(n/3) ≤ 1/n^k
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_trans hN2 hn
  have hnk_pos : (0 : ℚ) < (n : ℚ) ^ k := by positivity
  have hterm1 : 1 / (n : ℚ) ^ (k + 1) ≤ 1 / (2 * (n : ℚ) ^ k) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hn2 (le_of_lt hnk_pos)
  have hterm2 : 1 / (2 : ℚ) ^ (n / 3) ≤ 1 / (2 * (n : ℚ) ^ k) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hpow n hn
  have hsum_half : 1 / (2 * (n : ℚ) ^ k) + 1 / (2 * (n : ℚ) ^ k) = 1 / (n : ℚ) ^ k := by
    field_simp
    ring
  linarith

end OMA.Proof_R4_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H4 :=
  OMA.Proof_R4_H1_R1_H2_R1_H4.h4_main
