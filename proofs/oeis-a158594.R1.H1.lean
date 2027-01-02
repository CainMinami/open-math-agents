import OMAReductions.R_oeis_a158594_R1

/-!
# oeis-a158594.R1.H1: run-encoding arithmetic bridge

For a list of blocks `(k, d)` with `d < 10`, `d ≠ 3`, and a trailing run of
`tail3` digits `3`, let `rep3 k = (10 ^ k - 1) / 3`,
`step acc (k, d) = acc * 10 ^ (k + 1) + rep3 k * 10 + d`, and
`encode blocks tail3 = blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3`.

We prove:
1. The decimal-length lower bound `10 ^ (blen blocks + tail3 - 1) ≤ encode blocks tail3`.
2. Appending `3` increments `tail3`: `10 * encode blocks tail3 + 3 = encode blocks (tail3 + 1)`.
3. Inserting `3` immediately left of any non-`3` digit equals incrementing the
   corresponding block's `3`-run count by `1`.
-/

namespace OEIS_A158594_R1_H1

private def rep3 (k : ℕ) : ℕ := (10 ^ k - 1) / 3

private def step (acc : ℕ) (p : ℕ × ℕ) : ℕ :=
  acc * 10 ^ (p.1 + 1) + rep3 p.1 * 10 + p.2

private def encode (blocks : List (ℕ × ℕ)) (tail3 : ℕ) : ℕ :=
  blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3

private def blen (blocks : List (ℕ × ℕ)) : ℕ :=
  blocks.length + (blocks.map Prod.fst).sum

private def ins3fn (n j : ℕ) : ℕ :=
  (n / 10 ^ j) * 10 ^ (j + 1) + 3 * 10 ^ j + n % 10 ^ j

private lemma rep3_zero : rep3 0 = 0 := rfl

private lemma three_dvd_pow_sub_one (k : ℕ) : 3 ∣ 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    have hp : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    refine ⟨10 * q + 3, ?_⟩
    rw [pow_succ']
    omega

private lemma three_mul_rep3 (k : ℕ) : 3 * rep3 k + 1 = 10 ^ k := by
  unfold rep3
  have h1 : 3 * ((10 ^ k - 1) / 3) = 10 ^ k - 1 := Nat.mul_div_cancel' (three_dvd_pow_sub_one k)
  have hp : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
  omega

private lemma rep3_succ (k : ℕ) : rep3 (k + 1) = rep3 k * 10 + 3 := by
  have h1 : 3 * rep3 (k + 1) + 1 = 10 ^ (k + 1) := three_mul_rep3 (k + 1)
  have h2 : 3 * rep3 k + 1 = 10 ^ k := three_mul_rep3 k
  rw [pow_succ'] at h1
  omega

private lemma rep3_succ_left (k : ℕ) : rep3 (k + 1) = 3 * 10 ^ k + rep3 k := by
  have h1 : 3 * rep3 (k + 1) + 1 = 10 ^ (k + 1) := three_mul_rep3 (k + 1)
  have h2 : 3 * rep3 k + 1 = 10 ^ k := three_mul_rep3 k
  rw [pow_succ'] at h1
  omega

private lemma rep3_lt (k : ℕ) : rep3 k < 10 ^ k := by
  have h : 3 * rep3 k + 1 = 10 ^ k := three_mul_rep3 k
  omega

private lemma rep3_ge (k : ℕ) (hk : 1 ≤ k) : 10 ^ (k - 1) ≤ rep3 k := by
  cases k with
  | zero => omega
  | succ k' =>
    have h1 : 3 * rep3 (k' + 1) + 1 = 10 ^ (k' + 1) := three_mul_rep3 (k' + 1)
    rw [pow_succ'] at h1
    simp only [Nat.add_sub_cancel]
    omega

private lemma rep3_split (k j : ℕ) (hj : j ≤ k) :
    rep3 k = rep3 (k - j) * 10 ^ j + rep3 j := by
  induction j with
  | zero => simp [rep3_zero]
  | succ j ih =>
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [ih hj', hsub, rep3_succ, rep3_succ_left, pow_succ]
    ring

private lemma shift_div_mod_three (q r k j : ℕ) (hj : j < k) :
    ((q * 10 ^ k + r) / 10 ^ j) % 10 = (r / 10 ^ j) % 10 := by
  have hk : k = j + (k - j) := by omega
  have hdiv : (q * 10 ^ k + r) / 10 ^ j = q * 10 ^ (k - j) + r / 10 ^ j := by
    have hpow : 10 ^ k = 10 ^ (k - j) * 10 ^ j := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ (by positivity : 0 < 10 ^ j), add_comm]
  rw [hdiv]
  have hsub : k - j = (k - j - 1) + 1 := by omega
  rw [hsub, pow_succ, ← mul_assoc, Nat.mul_comm (q * 10 ^ (k - j - 1)) 10, Nat.mul_add_mod]

private lemma rep3_div_mod (k j : ℕ) (hj : j < k) : (rep3 k / 10 ^ j) % 10 = 3 := by
  have hsplit := rep3_split k j (Nat.le_of_lt hj)
  have hlt : rep3 j < 10 ^ j := rep3_lt j
  have hdiv : rep3 k / 10 ^ j = rep3 (k - j) + rep3 j / 10 ^ j := by
    rw [hsplit, add_comm, Nat.add_mul_div_right _ _ (by positivity : 0 < 10 ^ j), add_comm]
  have hq : rep3 j / 10 ^ j = 0 := Nat.div_eq_of_lt hlt
  rw [hdiv, hq, Nat.add_zero]
  have hsub : k - j = (k - j - 1) + 1 := by omega
  rw [hsub, rep3_succ, mul_comm (rep3 (k - j - 1)) 10, Nat.mul_add_mod]

private lemma ins3fn_shift (q r s t : ℕ) (hr : r < 10 ^ s) :
    ins3fn (q * 10 ^ s + r) (s + t) = ins3fn q t * 10 ^ s + r := by
  unfold ins3fn
  have hpow : 10 ^ (s + t) = 10 ^ t * 10 ^ s := by rw [pow_add, mul_comm]
  have hdiv : (q * 10 ^ s + r) / 10 ^ (s + t) = q / 10 ^ t := by
    rw [show s + t = s + t from rfl, pow_add, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 10 ^ s),
      Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (q * 10 ^ s + r) % 10 ^ (s + t) = (q % 10 ^ t) * 10 ^ s + r := by
    have h1 : q = 10 ^ t * (q / 10 ^ t) + q % 10 ^ t := (Nat.div_add_mod q (10 ^ t)).symm
    have hdecomp : q * 10 ^ s + r =
        10 ^ (s + t) * (q / 10 ^ t) + ((q % 10 ^ t) * 10 ^ s + r) := by
      rw [hpow]
      conv_lhs => rw [h1]
      ring
    have hlt : (q % 10 ^ t) * 10 ^ s + r < 10 ^ (s + t) := by
      have hm : q % 10 ^ t + 1 ≤ 10 ^ t := Nat.mod_lt q (by positivity)
      calc
        (q % 10 ^ t) * 10 ^ s + r < (q % 10 ^ t) * 10 ^ s + 10 ^ s :=
          Nat.add_lt_add_left hr _
        _ = (q % 10 ^ t + 1) * 10 ^ s := by ring
        _ ≤ 10 ^ t * 10 ^ s := Nat.mul_le_mul_right _ hm
        _ = 10 ^ (s + t) := hpow.symm
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hdiv, hmod, show s + t + 1 = (t + 1) + s by omega, pow_add, hpow]
  ring

private lemma step_zero_lt (p : ℕ × ℕ) (hd : p.2 < 10) : step 0 p < 10 ^ (p.1 + 1) := by
  unfold step
  have hr : rep3 p.1 < 10 ^ p.1 := rep3_lt p.1
  rw [pow_succ]
  omega

private lemma blen_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    blen (p :: l) = (p.1 + 1) + blen l := by
  unfold blen
  simp only [List.length_cons, List.map_cons, List.sum_cons]
  omega

private lemma blen_append_singleton (l : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    blen (l ++ [p]) = blen l + (p.1 + 1) := by
  unfold blen
  simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  omega

private lemma foldl_step_acc (l : List (ℕ × ℕ)) (acc : ℕ) :
    l.foldl step acc = acc * 10 ^ blen l + l.foldl step 0 := by
  induction l generalizing acc with
  | nil => simp [blen]
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (step acc p), ih (step 0 p), blen_cons, pow_add]
    unfold step
    ring

private lemma foldl_step_lt (l : List (ℕ × ℕ)) (hdig : ∀ p ∈ l, p.2 < 10 ∧ p.2 ≠ 3) :
    l.foldl step 0 < 10 ^ blen l := by
  induction l with
  | nil => simp [blen]
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [foldl_step_acc]
    have hp : step 0 p < 10 ^ (p.1 + 1) := step_zero_lt p (hdig p (by simp)).1
    have hl : l.foldl step 0 < 10 ^ blen l := ih (fun q hq => hdig q (by simp [hq]))
    rw [blen_cons, pow_add]
    have hp1 : step 0 p + 1 ≤ 10 ^ (p.1 + 1) := hp
    calc
      step 0 p * 10 ^ blen l + l.foldl step 0
          < step 0 p * 10 ^ blen l + 10 ^ blen l := Nat.add_lt_add_left hl _
      _ = (step 0 p + 1) * 10 ^ blen l := by ring
      _ ≤ 10 ^ (p.1 + 1) * 10 ^ blen l := Nat.mul_le_mul_right _ hp1

private lemma foldl_step_lower (l : List (ℕ × ℕ)) (hl : l ≠ [])
    (hlead : 1 ≤ (l.head hl).1 ∨ 1 ≤ (l.head hl).2) :
    10 ^ (blen l - 1) ≤ l.foldl step 0 := by
  cases l with
  | nil => contradiction
  | cons p l' =>
    simp only [List.head_cons] at hlead
    simp only [List.foldl_cons]
    rw [foldl_step_acc]
    have hstep : 10 ^ p.1 ≤ step 0 p := by
      unfold step
      simp only [zero_mul, zero_add]
      rcases hlead with hk | hd
      · have hg : 10 ^ (p.1 - 1) ≤ rep3 p.1 := rep3_ge p.1 hk
        have hpow : 10 ^ p.1 = 10 ^ (p.1 - 1) * 10 := by
          conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega]
          rw [pow_succ]
        omega
      · have hp : 10 ^ p.1 ≤ rep3 p.1 * 10 + p.2 := by
          cases h : p.1 with
          | zero => simp; omega
          | succ k =>
            have hg : 10 ^ k ≤ rep3 (k + 1) := rep3_ge (k + 1) (by omega)
            rw [pow_succ]
            omega
        exact hp
    have hsub : blen (p :: l') - 1 = p.1 + blen l' := by
      rw [blen_cons]
      omega
    rw [hsub, pow_add]
    calc
      10 ^ p.1 * 10 ^ blen l' ≤ step 0 p * 10 ^ blen l' := Nat.mul_le_mul_right _ hstep
      _ ≤ step 0 p * 10 ^ blen l' + l'.foldl step 0 := Nat.le_add_right _ _

private lemma foldl_insert_active (blocks : List (ℕ × ℕ))
    (hdig : ∀ p ∈ blocks, p.2 < 10 ∧ p.2 ≠ 3)
    (j : ℕ) (hj : j < blen blocks)
    (hne3 : (blocks.foldl step 0 / 10 ^ j) % 10 ≠ 3) :
    ∃ i : Fin blocks.length,
      ins3fn (blocks.foldl step 0) (j + 1) =
        (blocks.set i.val ((blocks[i]).1 + 1, (blocks[i]).2)).foldl step 0 := by
  induction blocks using List.reverseRecOn generalizing j with
  | nil =>
    simp [blen] at hj
  | append_singleton l p ih =>
    have hd : p.2 < 10 := (hdig p (by simp)).1
    have hdigl : ∀ q ∈ l, q.2 < 10 ∧ q.2 ≠ 3 := fun q hq => hdig q (by simp [hq])
    have hr : rep3 p.1 * 10 + p.2 < 10 ^ (p.1 + 1) := by
      simpa [step] using step_zero_lt p hd
    have hfold : (l ++ [p]).foldl step 0 = l.foldl step 0 * 10 ^ (p.1 + 1) + (rep3 p.1 * 10 + p.2) := by
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold step
      ring
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨⟨l.length, by simp⟩, ?_⟩
      have hset : (l ++ [p]).set l.length (((l ++ [p])[l.length]'(by simp)).1 + 1,
          ((l ++ [p])[l.length]'(by simp)).2) = l ++ [(p.1 + 1, p.2)] := by
        simp [List.set_append_right]
      simp only [Fin.getElem_fin]
      rw [hset, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep : step (l.foldl step 0) p =
          l.foldl step 0 * 10 ^ (p.1 + 1) + (rep3 p.1 * 10 + p.2) := by
        unfold step; ring
      rw [hstep]
      unfold ins3fn
      have hdiv : (l.foldl step 0 * 10 ^ (p.1 + 1) + (rep3 p.1 * 10 + p.2)) / 10 =
          l.foldl step 0 * 10 ^ p.1 + rep3 p.1 := by
        rw [pow_succ, ← mul_assoc,
          show l.foldl step 0 * 10 ^ p.1 * 10 + (rep3 p.1 * 10 + p.2) =
            p.2 + (l.foldl step 0 * 10 ^ p.1 + rep3 p.1) * 10 by ring,
          Nat.add_mul_div_right _ _ (by decide : 0 < 10),
          Nat.div_eq_of_lt hd, Nat.zero_add]
      have hmod : (l.foldl step 0 * 10 ^ (p.1 + 1) + (rep3 p.1 * 10 + p.2)) % 10 = p.2 := by
        rw [pow_succ, ← mul_assoc,
          show l.foldl step 0 * 10 ^ p.1 * 10 + (rep3 p.1 * 10 + p.2) =
            10 * (l.foldl step 0 * 10 ^ p.1 + rep3 p.1) + p.2 by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp only [Nat.zero_add, pow_one]
      rw [hdiv, hmod, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold step
      rw [rep3_succ, show p.1 + 1 + 1 = p.1 + 2 by omega, pow_succ 10 (p.1 + 1), pow_succ 10 p.1]
      ring
    · by_cases hlt : j < p.1 + 1
      · exfalso
        rw [hfold] at hne3
        have h1 := shift_div_mod_three (l.foldl step 0) (rep3 p.1 * 10 + p.2) (p.1 + 1) j hlt
        rw [h1] at hne3
        cases j with
        | zero => contradiction
        | succ j1 =>
          have hj1 : j1 < p.1 := by omega
          have h2 : (rep3 p.1 * 10 + p.2) / 10 ^ (j1 + 1) = rep3 p.1 / 10 ^ j1 := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul,
              Nat.mul_comm (rep3 p.1) 10, Nat.mul_add_div (by decide : 0 < 10),
              Nat.div_eq_of_lt hd, Nat.add_zero]
          rw [h2, rep3_div_mod p.1 j1 hj1] at hne3
          exact hne3 rfl
      · have hge : p.1 + 1 ≤ j := Nat.le_of_not_lt hlt
        set j' := j - (p.1 + 1) with hj'_def
        have hj_eq : j = (p.1 + 1) + j' := by omega
        have hj'_lt : j' < blen l := by
          rw [blen_append_singleton] at hj
          omega
        have hdiv : (l ++ [p]).foldl step 0 / 10 ^ j = l.foldl step 0 / 10 ^ j' := by
          rw [hfold, hj_eq, pow_add 10 (p.1 + 1) j', ← Nat.div_div_eq_div_mul, add_comm,
            Nat.add_mul_div_right _ _ (by positivity : 0 < 10 ^ (p.1 + 1)),
            Nat.div_eq_of_lt hr, Nat.zero_add]
        have hne3' : (l.foldl step 0 / 10 ^ j') % 10 ≠ 3 := by
          rwa [← hdiv]
        obtain ⟨i, hi⟩ := ih hdigl j' hj'_lt hne3'
        refine ⟨⟨i.val, by simp⟩, ?_⟩
        have hset : (l ++ [p]).set i.val (((l ++ [p])[i.val]'(by simp)).1 + 1,
            ((l ++ [p])[i.val]'(by simp)).2) =
            l.set i.val ((l[i]).1 + 1, (l[i]).2) ++ [p] := by
          rw [List.set_append_left _ _ i.isLt]
          congr 1
          simp [List.getElem_append_left i.isLt]
        simp only [Fin.getElem_fin]
        rw [hset, List.foldl_append, List.foldl_cons, List.foldl_nil,
          hj_eq, show (p.1 + 1) + j' + 1 = (p.1 + 1) + (j' + 1) by omega]
        have hstep : step (l.foldl step 0) p =
            l.foldl step 0 * 10 ^ (p.1 + 1) + (rep3 p.1 * 10 + p.2) := by
          unfold step; ring
        rw [hstep, ins3fn_shift (l.foldl step 0) (rep3 p.1 * 10 + p.2) (p.1 + 1) (j' + 1) hr, hi]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold step
        ring

end OEIS_A158594_R1_H1

open OEIS_A158594_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a158594_R1.H1 := by
  intro blocks hblocks tail3 hdig hlead
  refine ⟨?_, ?_, ?_⟩
  · change 10 ^ (blen blocks + tail3 - 1) ≤ encode blocks tail3
    unfold encode
    have hblen_pos : 1 ≤ blen blocks := by
      unfold blen
      have : 1 ≤ blocks.length := List.length_pos_of_ne_nil hblocks
      omega
    have hsub : blen blocks + tail3 - 1 = (blen blocks - 1) + tail3 := by omega
    rw [hsub, pow_add]
    calc
      10 ^ (blen blocks - 1) * 10 ^ tail3
          ≤ blocks.foldl step 0 * 10 ^ tail3 :=
            Nat.mul_le_mul_right _ (foldl_step_lower blocks hblocks hlead)
      _ ≤ blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3 := Nat.le_add_right _ _
  · change 10 * encode blocks tail3 + 3 = encode blocks (tail3 + 1)
    unfold encode
    rw [rep3_succ, pow_succ]
    ring
  · intro j hj hne3
    change j < (Nat.digits 10 (encode blocks tail3)).length at hj
    change (encode blocks tail3 / 10 ^ j) % 10 ≠ 3 at hne3
    have hlt_n : encode blocks tail3 < 10 ^ (blen blocks + tail3) := by
      unfold encode
      have hm : blocks.foldl step 0 < 10 ^ blen blocks := foldl_step_lt blocks hdig
      have hr : rep3 tail3 < 10 ^ tail3 := rep3_lt tail3
      rw [pow_add]
      have hm1 : blocks.foldl step 0 + 1 ≤ 10 ^ blen blocks := hm
      calc
        blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3
            < blocks.foldl step 0 * 10 ^ tail3 + 10 ^ tail3 := Nat.add_lt_add_left hr _
        _ = (blocks.foldl step 0 + 1) * 10 ^ tail3 := by ring
        _ ≤ 10 ^ blen blocks * 10 ^ tail3 := Nat.mul_le_mul_right _ hm1
    have hj_lt : j < blen blocks + tail3 := by
      have hlen_le : (Nat.digits 10 (encode blocks tail3)).length ≤ blen blocks + tail3 := by
        by_cases hn0 : encode blocks tail3 = 0
        · simp [hn0]
        · exact (Nat.length_digits 10 (encode blocks tail3) (by decide) hn0).symm ▸
            Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hn0 hlt_n)
      omega
    have hj_ge : tail3 ≤ j := by
      by_contra hlt_t
      push Not at hlt_t
      have h1 := shift_div_mod_three (blocks.foldl step 0) (rep3 tail3) tail3 j hlt_t
      unfold encode at hne3
      rw [h1, rep3_div_mod tail3 j hlt_t] at hne3
      exact hne3 rfl
    set j' := j - tail3 with hj'_def
    have hj_eq : j = tail3 + j' := by omega
    have hj'_lt : j' < blen blocks := by omega
    have hdiv : encode blocks tail3 / 10 ^ j = blocks.foldl step 0 / 10 ^ j' := by
      unfold encode
      rw [hj_eq, pow_add 10 tail3 j', ← Nat.div_div_eq_div_mul, add_comm,
        Nat.add_mul_div_right _ _ (by positivity : 0 < 10 ^ tail3),
        Nat.div_eq_of_lt (rep3_lt tail3), Nat.zero_add]
    have hne3' : (blocks.foldl step 0 / 10 ^ j') % 10 ≠ 3 := by
      rwa [← hdiv]
    obtain ⟨i, hi⟩ := foldl_insert_active blocks hdig j' hj'_lt hne3'
    refine ⟨i, ?_⟩
    change ins3fn (encode blocks tail3) (j + 1) =
      encode (blocks.set i.val ((blocks[i]).1 + 1, (blocks[i]).2)) tail3
    unfold encode
    rw [hj_eq, show tail3 + j' + 1 = tail3 + (j' + 1) by omega,
      ins3fn_shift (blocks.foldl step 0) (rep3 tail3) tail3 (j' + 1) (rep3_lt tail3), hi]
