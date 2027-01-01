import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R3.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R3
-- Credit: @Zauberio

/-!
# Randomized Counting and Measure-Transfer Bound (`R4.H1.R2.H1.R3.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3.H4`:
on `(Fin n → Bool) × (Fin (coins.eval n) → Bool)`, every input either fails to invert `f`,
is a fixed point of `invert (n, f ·, r)` (at most `2^(2*(n/3) + coins.eval n)` pairs), or
yields a genuine `h`-collision. Injecting `Coll × (Fin (n / 3) → Bool)` into the collision
finder's uniform sample space `(Fin (n / 3) → Bool) × (Fin (n + coins.eval n) → Bool)`
preserves exact probability mass, so a collision rate `≤ 1 - 1 / n^d` forces inversion
failure rate `≥ 1 / n^(d + 1)` once `2 * n^d ≤ 2^(n / 3)` and `n ≥ 2`.
-/

namespace OMA.Proof_R4_H1_R2_H1_R3_H4

private lemma exists_two_mul_pow_le_two_pow_div3 (d : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → 2 * n ^ d ≤ 2 ^ (n / 3) := by
  let C : ℕ := 2 * (6 * (d + 1)) ^ d
  refine ⟨max 2 (3 * (d + 1) * (C + 1)), le_max_left _ _, fun n hn => ?_⟩
  have hn_big : 3 * (d + 1) * (C + 1) ≤ n := le_trans (le_max_right _ _) hn
  let t : ℕ := n / (3 * (d + 1))
  have ht_ge : C + 1 ≤ t := by
    have hpos : 0 < 3 * (d + 1) := by positivity
    exact (Nat.le_div_iff_mul_le hpos).2 (by linarith)
  have ht_pos : 1 ≤ t := by omega
  have ht_C : C ≤ t := by omega
  have hn_le : n ≤ 6 * (d + 1) * t := by
    have hdiv : n < 3 * (d + 1) * t + 3 * (d + 1) := by
      have hpos : 0 < 3 * (d + 1) := by positivity
      have hdm : 3 * (d + 1) * t + n % (3 * (d + 1)) = n := Nat.div_add_mod n (3 * (d + 1))
      have hml := Nat.mod_lt n hpos
      omega
    nlinarith
  have h1 : 2 * n ^ d ≤ t ^ (d + 1) := by
    calc 2 * n ^ d
        ≤ 2 * (6 * (d + 1) * t) ^ d := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_le d)
      _ = C * t ^ d := by rw [mul_pow, ← mul_assoc]
      _ ≤ t * t ^ d := Nat.mul_le_mul_right _ ht_C
      _ = t ^ (d + 1) := by rw [pow_succ']
  have h2 : t ^ (d + 1) ≤ 2 ^ (t * (d + 1)) := by
    calc t ^ (d + 1)
        ≤ (2 ^ t) ^ (d + 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) (d + 1)
      _ = 2 ^ (t * (d + 1)) := by rw [← pow_mul]
  have h3 : t * (d + 1) ≤ n / 3 := by
    have hmul : 3 * (t * (d + 1)) ≤ n := by
      have hle : 3 * (d + 1) * t ≤ n := Nat.mul_div_le n (3 * (d + 1))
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

private def pack3 {n m : ℕ} (x0 : Fin (n - n / 3) → Bool) (pad : Fin (n / 3) → Bool)
    (r : Fin m → Bool) : Fin (n + m) → Bool := fun i =>
  if h1 : i.val < n - n / 3 then x0 ⟨i.val, h1⟩
  else if h2 : i.val < n then pad ⟨i.val - (n - n / 3), by omega⟩
  else r ⟨i.val - n, by omega⟩

private lemma list_ofFn_pack3 {n m : ℕ} (x0 : Fin (n - n / 3) → Bool) (pad : Fin (n / 3) → Bool)
    (r : Fin m → Bool) :
    List.ofFn (pack3 x0 pad r) = List.ofFn x0 ++ List.ofFn pad ++ List.ofFn r := by
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_append]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, pack3]
    by_cases h1 : i < n - n / 3
    · rw [dif_pos h1,
        List.getElem_append_left (by simp [List.length_append, List.length_ofFn]; omega),
        List.getElem_append_left (by simp [List.length_ofFn, h1])]
      simp [List.getElem_ofFn]
    · rw [dif_neg h1]
      by_cases h2 : i < n
      · rw [dif_pos h2,
          List.getElem_append_left (by simp [List.length_append, List.length_ofFn]; omega),
          List.getElem_append_right (by simp [List.length_ofFn]; omega)]
        simp [List.getElem_ofFn, List.length_ofFn]
      · rw [dif_neg h2,
          List.getElem_append_right (by simp [List.length_append, List.length_ofFn]; omega)]
        simp only [List.getElem_ofFn, List.length_append, List.length_ofFn]
        congr 1
        apply Fin.ext
        dsimp
        omega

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

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3.H4 := by
  intro h hlen invert coins d
  obtain ⟨N, hN2, hpow⟩ := exists_two_mul_pow_le_two_pow_div3 d
  refine ⟨N, fun n hn hcoll_le => ?_⟩
  let m : ℕ := coins.eval n
  have hXc : (Polynomial.X + coins).eval n = n + m := by
    simp [m, Polynomial.eval_add, Polynomial.eval_X]
  let f : List Bool → List Bool := fun z =>
    [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z
  let coll : ℕ × List Bool × List Bool → List Bool := fun p =>
    let x0 := p.2.2.take (p.1 - p.1 / 3)
    let r := p.2.2.drop p.1
    x0 ++ (invert (p.1, f (p.2.1 ++ x0), r)).drop (p.1 / 3)
  let Fail : Finset ((Fin n → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter fun z => f (invert (n, f (List.ofFn z.1), List.ofFn z.2)) ≠ f (List.ofFn z.1)
  let Self : Finset ((Fin n → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter fun z =>
      f (invert (n, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) ∧
      invert (n, f (List.ofFn z.1), List.ofFn z.2) = List.ofFn z.1
  let Coll : Finset ((Fin n → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter fun z =>
      f (invert (n, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) ∧
      invert (n, f (List.ofFn z.1), List.ofFn z.2) ≠ List.ofFn z.1
  let CollU : Finset ((Fin (n / 3) → Bool) × (Fin ((Polynomial.X + coins).eval n) → Bool)) :=
    Finset.univ.filter fun u =>
      let out := coll (n, List.ofFn u.1, List.ofFn u.2)
      let x1 := out.take (n - n / 3)
      let x2 := (out.drop (n - n / 3)).take (n - n / 3)
      x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
      x1 ≠ x2 ∧ h (List.ofFn u.1 ++ x1) = h (List.ofFn u.1 ++ x2)
  -- 1. Cover univ by Fail ∪ Coll ∪ Self
  have huniv_sub : (Finset.univ : Finset ((Fin n → Bool) × (Fin m → Bool))) ⊆
      Fail ∪ (Coll ∪ Self) := by
    intro z _
    simp only [Fail, Coll, Self, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hok : f (invert (n, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1)
    · by_cases hfix : invert (n, f (List.ofFn z.1), List.ofFn z.2) = List.ofFn z.1
      · exact Or.inr (Or.inr ⟨hok, hfix⟩)
      · exact Or.inr (Or.inl ⟨hok, hfix⟩)
    · exact Or.inl hok
  have hcover : 2 ^ (n + m) ≤ Fail.card + Coll.card + Self.card := by
    have h1 := Finset.card_le_card huniv_sub
    have h2 := Finset.card_union_le Fail (Coll ∪ Self)
    have h3 := Finset.card_union_le Coll Self
    have hcard_univ : (Finset.univ : Finset ((Fin n → Bool) × (Fin m → Bool))).card = 2 ^ (n + m) := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_add]
    omega
  -- 2. Bound Self.card ≤ 2 ^ (2 * (n / 3) + m)
  let imgCode : ((Fin n → Bool) × (Fin m → Bool)) →
      ((Fin (2 * (n / 3)) → Bool) × (Fin m → Bool)) := fun z =>
    (fun i => ((List.ofFn z.1).take (n / 3) ++ h (List.ofFn z.1))[i.val]?.getD false, z.2)
  have hbody_len : ∀ x : Fin n → Bool,
      ((List.ofFn x).take (n / 3) ++ h (List.ofFn x)).length = 2 * (n / 3) := by
    intro x
    simp only [List.length_append, List.length_take, hlen, List.length_ofFn]
    have : min (n / 3) n = n / 3 := Nat.min_eq_left (Nat.div_le_self _ _)
    omega
  have himg_inj : Set.InjOn imgCode (Self : Set ((Fin n → Bool) × (Fin m → Bool))) := by
    intro z1 hz1 z2 hz2 hcode
    simp only [Finset.mem_coe, Self, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    have h1 := congrArg Prod.fst hcode
    have h2 : z1.2 = z2.2 := by simpa [imgCode] using congrArg Prod.snd hcode
    have hbody_eq :
        (List.ofFn z1.1).take (n / 3) ++ h (List.ofFn z1.1) =
        (List.ofFn z2.1).take (n / 3) ++ h (List.ofFn z2.1) := by
      apply List.ext_getElem
      · rw [hbody_len z1.1, hbody_len z2.1]
      · intro i hi1 hi2
        have hi : i < 2 * (n / 3) := by rw [← hbody_len z1.1]; exact hi1
        have hci := congrFun h1 ⟨i, hi⟩
        dsimp only [imgCode] at hci
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hci
        simpa using hci
    have hf_eq : f (List.ofFn z1.1) = f (List.ofFn z2.1) := by
      dsimp only [f]
      simp only [List.length_ofFn, List.append_assoc]
      rw [hbody_eq]
    have hx_list : List.ofFn z1.1 = List.ofFn z2.1 := by
      rw [← hz1.2, ← hz2.2, hf_eq, h2]
    exact Prod.ext (List.ofFn_injective hx_list) h2
  have hSelf_le : Self.card ≤ 2 ^ (2 * (n / 3) + m) := by
    have hle := Finset.card_le_card_of_injOn imgCode
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) himg_inj
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add] using hle
  -- 3. Inject Coll ×ˢ univ (Fin (n / 3) → Bool) into CollU
  let liftMap : ((Fin n → Bool) × (Fin m → Bool)) × (Fin (n / 3) → Bool) →
      (Fin (n / 3) → Bool) × (Fin ((Polynomial.X + coins).eval n) → Bool) := fun q =>
    let x := q.1.1
    let r := q.1.2
    let pad := q.2
    let s : Fin (n / 3) → Bool := fun i => x ⟨i.val, by omega⟩
    let x0 : Fin (n - n / 3) → Bool := fun j => x ⟨n / 3 + j.val, by omega⟩
    let r_coll : Fin ((Polynomial.X + coins).eval n) → Bool := fun i => pack3 x0 pad r (i.cast hXc)
    (s, r_coll)
  have hlift_r : ∀ q : ((Fin n → Bool) × (Fin m → Bool)) × (Fin (n / 3) → Bool),
      let x0 : Fin (n - n / 3) → Bool := fun j => q.1.1 ⟨n / 3 + j.val, by omega⟩
      List.ofFn (liftMap q).2 = List.ofFn x0 ++ List.ofFn q.2 ++ List.ofFn q.1.2 := by
    intro q
    have h1 : List.ofFn (liftMap q).2 =
        List.ofFn (pack3 (fun j : Fin (n - n / 3) => q.1.1 ⟨n / 3 + j.val, by omega⟩) q.2 q.1.2) := by
      apply List.ext_getElem
      · simp [List.length_ofFn, hXc]
      · intro i hi1 hi2
        simp [liftMap, List.getElem_ofFn]
    exact h1.trans (list_ofFn_pack3 _ _ _)
  have hColl_mul_le : Coll.card * 2 ^ (n / 3) ≤ CollU.card := by
    have hcard_prod : (Coll ×ˢ (Finset.univ : Finset (Fin (n / 3) → Bool))).card =
        Coll.card * 2 ^ (n / 3) := by
      simp [Finset.card_product, Fintype.card_bool, Fintype.card_fin]
    rw [← hcard_prod]
    apply Finset.card_le_card_of_injOn liftMap
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, Coll,
        Finset.mem_filter, true_and] at hq
      simp only [Finset.mem_coe, CollU, Finset.mem_filter, Finset.mem_univ, true_and]
      let x := q.1.1
      let r := q.1.2
      let s : Fin (n / 3) → Bool := fun i => x ⟨i.val, by omega⟩
      let x0 : Fin (n - n / 3) → Bool := fun j => x ⟨n / 3 + j.val, by omega⟩
      have hjoin_eq : joinFn s x0 = x := by
        funext i; simp only [joinFn, s, x0]; split_ifs with hlt
        · rfl
        · congr 1; apply Fin.ext; dsimp; omega
      have hz_eq : List.ofFn s ++ List.ofFn x0 = List.ofFn x := by
        rw [← list_ofFn_joinFn, hjoin_eq]
      have hr_eq := hlift_r q
      have htake_r : (List.ofFn (liftMap q).2).take (n - n / 3) = List.ofFn x0 := by
        rw [hr_eq, List.append_assoc, List.take_left' List.length_ofFn]
      have hdrop_r : (List.ofFn (liftMap q).2).drop n = List.ofFn r := by
        rw [hr_eq]
        have hlen_pref : (List.ofFn x0 ++ List.ofFn q.2).length = n := by
          simp [List.length_append, List.length_ofFn]; omega
        exact List.drop_left' hlen_pref
      have hout : coll (n, List.ofFn (liftMap q).1, List.ofFn (liftMap q).2) =
          List.ofFn x0 ++ (invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3) := by
        dsimp only [coll]
        rw [htake_r, hdrop_r]
        change List.ofFn x0 ++ (invert (n, f (List.ofFn s ++ List.ofFn x0), List.ofFn r)).drop (n / 3) = _
        rw [hz_eq]
      rw [hout]
      have hdec := decode_wrapped_eq h hlen hq.1
      rw [List.length_ofFn] at hdec
      obtain ⟨hz'_len, hz'_take, hz'_h⟩ := hdec
      have hz_take : (List.ofFn x).take (n / 3) = List.ofFn s := by
        rw [← hz_eq, List.take_left' List.length_ofFn]
      have hz'_decomp : List.ofFn s ++ (invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3) =
          invert (n, f (List.ofFn x), List.ofFn r) := by
        rw [← hz_take, ← hz'_take, List.take_append_drop]
      have hx2len : ((invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3)).length = n - n / 3 := by
        dsimp only [x, r]
        simp [List.length_drop, hz'_len]
      have hx1_eq : (List.ofFn x0 ++
          (invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3)).take (n - n / 3) = List.ofFn x0 :=
        List.take_left' List.length_ofFn
      have hx2_eq : ((List.ofFn x0 ++
          (invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3)).drop (n - n / 3)).take (n - n / 3) =
          (invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3) := by
        rw [List.drop_left' List.length_ofFn, List.take_of_length_le hx2len.le]
      rw [hx1_eq, hx2_eq]
      refine ⟨List.length_ofFn, hx2len, ?_, ?_⟩
      · intro heq_x0
        apply hq.2
        rw [← hz'_decomp, ← heq_x0, hz_eq]
      · change h (List.ofFn s ++ List.ofFn x0) =
            h (List.ofFn s ++ (invert (n, f (List.ofFn x), List.ofFn r)).drop (n / 3))
        rw [hz_eq, hz'_decomp]
        exact hz'_h.symm
    · intro q1 _ q2 _ hEq
      have hs_eq : (liftMap q1).1 = (liftMap q2).1 := congrArg Prod.fst hEq
      have hr_list : List.ofFn (liftMap q1).2 = List.ofFn (liftMap q2).2 :=
        congrArg (fun p => List.ofFn p.2) hEq
      rw [hlift_r q1, hlift_r q2] at hr_list
      have hlen12 : (List.ofFn (fun j : Fin (n - n / 3) => q1.1.1 ⟨n / 3 + j.val, by omega⟩) ++
          List.ofFn q1.2).length =
          (List.ofFn (fun j : Fin (n - n / 3) => q2.1.1 ⟨n / 3 + j.val, by omega⟩) ++
          List.ofFn q2.2).length := by simp [List.length_append, List.length_ofFn]
      obtain ⟨hpref_eq, hr_eq_l⟩ := List.append_inj hr_list hlen12
      have hlen1 : (List.ofFn (fun j : Fin (n - n / 3) => q1.1.1 ⟨n / 3 + j.val, by omega⟩)).length =
          (List.ofFn (fun j : Fin (n - n / 3) => q2.1.1 ⟨n / 3 + j.val, by omega⟩)).length := by
        simp [List.length_ofFn]
      obtain ⟨hx0_eq_l, hpad_eq_l⟩ := List.append_inj hpref_eq hlen1
      have hr_eq : q1.1.2 = q2.1.2 := List.ofFn_injective hr_eq_l
      have hpad_eq : q1.2 = q2.2 := List.ofFn_injective hpad_eq_l
      have hx0_eq : (fun j : Fin (n - n / 3) => q1.1.1 ⟨n / 3 + j.val, by omega⟩) =
          (fun j : Fin (n - n / 3) => q2.1.1 ⟨n / 3 + j.val, by omega⟩) := List.ofFn_injective hx0_eq_l
      have hx_eq : q1.1.1 = q2.1.1 := by
        funext i
        by_cases hlt : i.val < n / 3
        · have := congrFun hs_eq ⟨i.val, hlt⟩
          simpa [liftMap] using this
        · have := congrFun hx0_eq ⟨i.val - n / 3, by omega⟩
          have hidx : (⟨n / 3 + (i.val - n / 3), by omega⟩ : Fin n) = i := by
            apply Fin.ext; dsimp; omega
          simpa [hidx] using this
      exact Prod.ext (Prod.ext hx_eq hr_eq) hpad_eq
  -- 4. Rational probability arithmetic
  have h2nm_pos : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  have h2div_pos : (0 : ℚ) < (2 : ℚ) ^ (n / 3) := by positivity
  have hColl_rat : (Coll.card : ℚ) / (2 : ℚ) ^ (n + m) ≤ 1 - 1 / (n : ℚ) ^ d := by
    have hmul_q : (Coll.card : ℚ) * (2 : ℚ) ^ (n / 3) ≤ (CollU.card : ℚ) := by
      exact_mod_cast hColl_mul_le
    have hpow_xc : (2 : ℚ) ^ (n / 3 + (Polynomial.X + coins).eval n) =
        (2 : ℚ) ^ (n / 3) * (2 : ℚ) ^ (n + m) := by
      rw [hXc, pow_add]
    have h1 : (Coll.card : ℚ) / (2 : ℚ) ^ (n + m) ≤
        (CollU.card : ℚ) / (2 : ℚ) ^ (n / 3 + (Polynomial.X + coins).eval n) := by
      rw [hpow_xc]
      rw [div_le_div_iff₀ h2nm_pos (by positivity)]
      calc (Coll.card : ℚ) * ((2 : ℚ) ^ (n / 3) * (2 : ℚ) ^ (n + m))
          = ((Coll.card : ℚ) * (2 : ℚ) ^ (n / 3)) * (2 : ℚ) ^ (n + m) := by ring
        _ ≤ (CollU.card : ℚ) * (2 : ℚ) ^ (n + m) :=
            mul_le_mul_of_nonneg_right hmul_q h2nm_pos.le
    exact h1.trans hcoll_le
  have hSelf_rat : (Self.card : ℚ) / (2 : ℚ) ^ (n + m) ≤ 1 / (2 : ℚ) ^ (n / 3) := by
    have h1 : (Self.card : ℚ) ≤ (2 : ℚ) ^ (2 * (n / 3) + m) := by exact_mod_cast hSelf_le
    rw [div_le_div_iff₀ h2nm_pos h2div_pos, one_mul]
    calc (Self.card : ℚ) * (2 : ℚ) ^ (n / 3)
        ≤ (2 : ℚ) ^ (2 * (n / 3) + m) * (2 : ℚ) ^ (n / 3) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt h2div_pos)
      _ = (2 : ℚ) ^ (2 * (n / 3) + m + n / 3) := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ (n + m) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 2 * (n / 3) + m + n / 3 ≤ n + m)
  have hcover_rat : (1 : ℚ) ≤ (Fail.card : ℚ) / (2 : ℚ) ^ (n + m) +
      (Coll.card : ℚ) / (2 : ℚ) ^ (n + m) + (Self.card : ℚ) / (2 : ℚ) ^ (n + m) := by
    have hcast : (2 : ℚ) ^ (n + m) ≤ (Fail.card : ℚ) + (Coll.card : ℚ) + (Self.card : ℚ) := by
      exact_mod_cast hcover
    rw [← add_div, ← add_div, le_div_iff₀ h2nm_pos, one_mul]
    exact hcast
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_trans hN2 hn
  have hnd_pos : (0 : ℚ) < (n : ℚ) ^ d := by positivity
  have hterm1 : 1 / (n : ℚ) ^ (d + 1) ≤ 1 / (2 * (n : ℚ) ^ d) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hn2 (le_of_lt hnd_pos)
  have hterm2 : 1 / (2 : ℚ) ^ (n / 3) ≤ 1 / (2 * (n : ℚ) ^ d) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hpow n hn
  have hsum_half : 1 / (2 * (n : ℚ) ^ d) + 1 / (2 * (n : ℚ) ^ d) = 1 / (n : ℚ) ^ d := by
    field_simp
    ring
  linarith

end OMA.Proof_R4_H1_R2_H1_R3_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3.H4 :=
  OMA.Proof_R4_H1_R2_H1_R3_H4.h4_main
