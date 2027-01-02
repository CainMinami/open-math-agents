import OMAStatements.S_oeis_a206262

namespace OMA.S_oeis_a206262

open PowerSeries Finset

/-! ## Rows, the conditions on pairs and triples of rows -/

/-- A row. -/
abbrev Row := Fin 4 → Fin 2

/-- The conditions between two consecutive rows r (above) and s (below). -/
def Qpair (r s : Row) : Prop :=
  (∀ j j' j'' : Fin 4, j'.val = j.val + 1 → j''.val = j'.val + 1 → incr (r j) (r j') (s j) (s j') = incr (r j') (r j'') (s j') (s j''))

/-- The conditions on three consecutive rows r, s, t. -/
def Ttrip (r s t : Row) : Prop :=
  (∀ j j' : Fin 4, j'.val = j.val + 1 → incr (r j) (r j') (s j) (s j') = incr (s j) (s j') (t j) (t j'))

instance : DecidableRel Qpair := fun r s => by unfold Qpair; infer_instance

instance (r s t : Row) : Decidable (Ttrip r s t) := by unfold Ttrip; infer_instance

/-- Consecutive pairs and triples of rows satisfy the conditions. -/
def Valid {m : ℕ} (x : Fin m → Row) : Prop :=
  (∀ i i' : Fin m, i'.val = i.val + 1 → Qpair (x i) (x i')) ∧
    ∀ i i' i'' : Fin m, i'.val = i.val + 1 → i''.val = i'.val + 1 → Ttrip (x i) (x i') (x i'')

instance {m : ℕ} : DecidablePred (@Valid m) := fun x => by unfold Valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def cnt (n : ℕ) : ℕ := ((univ : Finset (Fin (n + 1) → Row)).filter Valid).card

lemma a_eq (n : ℕ) : a n = cnt n := by
  unfold a cnt
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

lemma valid_cons {m : ℕ} (r : Row) (g : Fin (m + 2) → Row) :
    Valid (Fin.cons r g : Fin (m + 3) → Row) ↔ Qpair r (g 0) ∧ Ttrip r (g 0) (g 1) ∧ Valid g := by
  simp [Valid, Fin.forall_fin_succ (n := m+2)]
  have h : (∀ i j : Fin (m+2), i = 0 → j.val = i.val + 1 → Ttrip r (g i) (g j)) ↔
      Ttrip r (g 0) (g 1) := by
    refine ⟨fun f => f 0 1 rfl rfl, ?_⟩
    rintro f _ j rfl hj
    rwa [show j = 1 from Fin.ext hj]
  rw [h]
  tauto

/-- W(n, r, s): valid arrays with n + 2 rows whose first two rows are r, s. -/
def W (n : ℕ) (r s : Row) : ℕ :=
  ((univ : Finset (Fin (n + 2) → Row)).filter (fun x => Valid x ∧ x 0 = r ∧ x 1 = s)).card

lemma W_zero (r s : Row) : W 0 r s = if Qpair r s then 1 else 0 := by
  unfold W
  split_ifs with hq
  · rw [Finset.card_eq_one]
    refine ⟨![r, s], ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    conv_rhs => rw [funext_iff]
    simp [Valid, Fin.forall_fin_succ]
    grind
  · rw [Finset.card_eq_zero]
    ext x
    simp [Valid, Fin.forall_fin_succ]
    grind

/-- Prepending the row r. -/
def consEmb (n : ℕ) (r : Row) : (Fin (n + 2) → Row) ↪ (Fin (n + 3) → Row) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Row) (g : Fin (n + 2) → Row) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r s : Row) :
    W (n + 1) r s = if Qpair r s then ∑ t : Row, (if Ttrip r s t then W n s t else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 3) → Row)).filter (fun x => Valid x ∧ x 0 = r ∧ x 1 = s)) =
      (((univ : Finset (Fin (n + 2) → Row)).filter
        (fun y => (Qpair r (y 0) ∧ Ttrip r (y 0) (y 1)) ∧ (Valid y ∧ y 0 = s))).map
          (consEmb n r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, h0, h1⟩
      refine ⟨Fin.tail x, ?_, ?_⟩
      · have hx : x = Fin.cons r (Fin.tail x) := by
          rw [← h0]; exact (Fin.cons_self_tail x).symm
        rw [hx, valid_cons] at hv
        have hs : Fin.tail x 0 = s := by
          rw [← h1]; rfl
        exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2, hs⟩
      · rw [← h0]; exact Fin.cons_self_tail x
    · rintro ⟨y, ⟨⟨hq, ht⟩, hv, hy0⟩, rfl⟩
      exact ⟨(valid_cons r y).2 ⟨hq, ht, hv⟩, by simp, by simpa using hy0⟩
  unfold W
  rw [e, Finset.card_map]
  split_ifs with hq
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun y => y 1) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs
    · congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      grind
    · rw [card_eq_zero]
      ext y
      simp only [mem_filter, mem_univ, true_and, notMem_empty]
      grind
  · rw [card_eq_zero]
    ext y
    simp only [mem_filter, mem_univ, true_and, notMem_empty]
    grind

lemma cnt_sum (n : ℕ) : cnt (n + 1) = ∑ r : Row, ∑ s : Row, W n r s := by
  unfold cnt W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 1) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  congr 1
  ext x
  simp [and_assoc]

lemma sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 2) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 2, f s = ∑ x : Fin 2, ∑ t : Fin m → Fin 2, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma sum_row (f : Row → ℕ) :
    ∑ s : Row, f s = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, f ![x0, x1, x2, x3] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x2 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x3 _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

/-! ## The kernel's numeric form -/

/-- The H3 condition on numbers, as a bit of a mask. -/
def gH3 (a b c d e f : ℕ) : Bool := Nat.beq (15085102003281517705 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma H3_iff : ∀ a b c d e f : Fin 2, (incr a b d e = incr b c e f) ↔ gH3 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

/-- The V2 condition on numbers, as a bit of a mask. -/
def gV2 (a b c d e f : ℕ) : Bool := Nat.beq (15353094253029099745 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma V2_iff : ∀ a b c d e f : Fin 2, (incr a b c d = incr c d e f) ↔ gV2 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

/-- Qpair on the entries of the two rows. -/
def QB (r0 r1 r2 r3 s0 s1 s2 s3 : ℕ) : Bool := gH3 r0 r1 r2 s0 s1 s2 && gH3 r1 r2 r3 s1 s2 s3

lemma Q_iff (r s : Row) : Qpair r s ↔ QB (r 0).val (r 1).val (r 2).val (r 3).val (s 0).val (s 1).val (s 2).val (s 3).val = true := by
  simp only [QB, Bool.and_eq_true, ← H3_iff]
  unfold Qpair
  constructor
  · intro h0
    exact ⟨h0 0 1 2 rfl rfl, h0 1 2 3 rfl rfl⟩
  · rintro ⟨k0, k1⟩
    intro j j' j'' hj hj'
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩; rcases j'' with ⟨j'', hj2⟩
    simp only at hj hj'; subst hj; subst hj'
    have hjw : j < 2 := by omega
    interval_cases j
    · exact k0
    · exact k1

lemma Ttrip_explicit (r s t : Row) : Ttrip r s t ↔
    gV2 (r 0).val (r 1).val (s 0).val (s 1).val (t 0).val (t 1).val = true ∧
    gV2 (r 1).val (r 2).val (s 1).val (s 2).val (t 1).val (t 2).val = true ∧
    gV2 (r 2).val (r 3).val (s 2).val (s 3).val (t 2).val (t 3).val = true := by
  simp only [← V2_iff]
  unfold Ttrip
  constructor
  · intro h0
    exact ⟨h0 0 1 rfl, h0 1 2 rfl, h0 2 3 rfl⟩
  · rintro ⟨k0, k1, k2⟩
    intro j j' hj
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩
    simp only at hj; subst hj
    have hjw : j < 3 := by omega
    interval_cases j
    · exact k0
    · exact k1
    · exact k2

/-- The sum of f over 0, ..., 1. -/
def sumK (f : ℕ → ℕ) : ℕ := f 0 + f 1

lemma sumK_fin (f : ℕ → ℕ) : ∑ x : Fin 2, f x.val = sumK f := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f x) 2]
  simp [Finset.sum_range_succ, sumK]


/-- The code of a row: its entries as base-K digits, r 0 the most significant. -/
def code (r : Row) : ℕ := (((r 0).val * 2 + (r 1).val) * 2 + (r 2).val) * 2 + (r 3).val

lemma code_lt (r : Row) : code r < 16 := by
  unfold code; omega

lemma dig0 (r : Row) : code r / 8 % 2 = (r 0).val := by
  unfold code; omega

lemma dig1 (r : Row) : code r / 4 % 2 = (r 1).val := by
  unfold code; omega

lemma dig2 (r : Row) : code r / 2 % 2 = (r 2).val := by
  unfold code; omega

lemma dig3 (r : Row) : code r % 2 = (r 3).val := by
  unfold code; omega

/-- The sum of g over all row codes. -/
def Ts (g : ℕ → ℕ) : ℕ := sumK (fun x0 => sumK (fun x1 => sumK (fun x2 => sumK (fun x3 => g (((x0 * 2 + x1) * 2 + x2) * 2 + x3)))))

lemma total (g : ℕ → ℕ) : (∑ s : Row, g (code s)) = Ts g := by
  rw [sum_row]
  simp only [code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Ts
  simp only [← sumK_fin]

def Tn (g : ℕ → ℕ) (r0 r1 r2 r3 s0 s1 s2 s3 : ℕ) : ℕ :=
  sumK (fun x0 =>
  sumK (fun x1 => bif gV2 r0 r1 s0 s1 x0 x1 then
    sumK (fun x2 => bif gV2 r1 r2 s1 s2 x1 x2 then
      sumK (fun x3 => bif gV2 r2 r3 s2 s3 x2 x3 then
        g (((x0 * 2 + x1) * 2 + x2) * 2 + x3) else 0) else 0) else 0))

lemma bridge (g : ℕ → ℕ) (r s : Row) :
    (∑ t : Row, if Ttrip r s t then g (code t) else 0) = Tn g (r 0).val (r 1).val (r 2).val (r 3).val (s 0).val (s 1).val (s 2).val (s 3).val := by
  rw [sum_row]
  simp only [Ttrip_explicit, code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold Tn
  simp only [Bool.cond_eq_ite, ← sumK_fin]

/-- The code of a pair of rows. -/
def pc (r s : Row) : ℕ := code r * 16 + code s

lemma pc_lt (r s : Row) : pc r s < 256 := by
  unfold pc; have := code_lt r; have := code_lt s; nlinarith

lemma pc_div (r s : Row) : pc r s / 16 = code r := by
  unfold pc; have := code_lt s; omega

lemma pc_mod (r s : Row) : pc r s % 16 = code s := by
  unfold pc; have := code_lt s; omega

lemma total2 (g : ℕ → ℕ) :
    (∑ r : Row, ∑ s : Row, g (code r * 16 + code s)) = Ts (fun x => Ts (fun y => g (x * 16 + y))) := by
  have h : ∀ r : Row, (∑ s : Row, g (code r * 16 + code s)) = Ts (fun y => g (code r * 16 + y)) :=
    fun r => total (fun y => g (code r * 16 + y))
  simp only [h]
  exact total (fun x => Ts (fun y => g (x * 16 + y)))

-- Equal path-count vectors share an index. Each column stores its
-- entries in fixed-width fields, checked below for each pair of rows.
def slot (c : ℕ) : ℕ := (0x8706000500000002070600050000000200000000000000000006000502000002000000000000000000000000004000000002000011000000000000051000000200000000000000000000000000002000000013000000000000001000000000000000002000000000001000000040000011000000110000001000000010000002 >>> (4 * c)) % 16

def getColumn (a b c : ℕ) : ℕ := (a >>> (b * slot c)) % 2 ^ b

def tab : ℕ → ℕ → ℕ
  | 0 => getColumn 0x1fe 1
  | 1 => getColumn 0x58d2240 3
  | 2 => getColumn 0xfa6312100 4
  | 3 => getColumn 0x2350a102041000 6
  | 4 => getColumn 0x46463c2810404000 7
  | 5 => getColumn 0x7e70543020204000 7
  | 6 => getColumn 0xd2541c070102010000 8
  | _ => fun _ => 0

def allowed (c : ℕ) : Bool := QB (c / 16 / 8 % 2) (c / 16 / 4 % 2) (c / 16 / 2 % 2) (c / 16 % 2) (c % 16 / 8 % 2) (c % 16 / 4 % 2) (c % 16 / 2 % 2) (c % 16 % 2)

def transfer (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  bif allowed c then Tn (fun t => g (c % 16 * 16 + t)) (c / 16 / 8 % 2) (c / 16 / 4 % 2) (c / 16 / 2 % 2) (c / 16 % 2) (c % 16 / 8 % 2) (c % 16 / 4 % 2) (c % 16 / 2 % 2) (c % 16 % 2) else 0

-- For all 16 × 16 pairs of rows check the initial condition, one
-- common transition law for the six steps, and the final dependence.
lemma row_ok : ∀ c < 256,
    tab 0 c = (bif allowed c then 1 else 0) ∧
    (∀ j < 6, tab (j+1) c = transfer (tab j) c) ∧
    transfer (tab 6) c + 5 * tab 5 c + 4 * tab 2 c =
      4 * tab 6 c + 5 * tab 3 c + tab 1 c := by
  decide +kernel

lemma transfer_eq {n : ℕ} {g : ℕ → ℕ} (ih : ∀ r s, W n r s = g (pc r s)) (r s : Row) :
    W (n+1) r s = transfer g (pc r s) := by
  rw [W_succ]
  conv_lhs => simp only [ih, pc]
  rw [bridge (fun t => g (code s * 16 + t)) r s]
  unfold transfer allowed
  simp only [Q_iff, pc_div, pc_mod, dig0, dig1, dig2, dig3, Bool.cond_eq_ite]

lemma Wtab (j : ℕ) (hj : j ≤ 6) : ∀ r s, W j r s = tab j (pc r s) := by
  induction j with
  | zero =>
    intro r s
    have h := (row_ok (pc r s) (pc_lt r s)).1
    unfold allowed at h
    simp only [pc_div, pc_mod, dig0, dig1, dig2, dig3, Bool.cond_eq_ite] at h
    simp only [W_zero, Q_iff]
    exact h.symm
  | succ j ih =>
    intro r s
    exact (transfer_eq (g := tab j) (ih (by omega)) r s).trans
      ((row_ok (pc r s) (pc_lt r s)).2.1 j hj).symm

lemma W_rec (k : ℕ) : ∀ r s : Row, W (k + 7) r s + 5 * W (k + 5) r s + 4 * W (k + 2) r s = 4 * W (k + 6) r s + 5 * W (k + 3) r s + W (k + 1) r s := by
  induction k with
  | zero =>
    intro r s
    simp only [Nat.zero_add, Wtab 1 (by decide), Wtab 2 (by decide),
      Wtab 3 (by decide), Wtab 5 (by decide), Wtab 6 le_rfl]
    rw [transfer_eq (n := 6) (g := tab 6) (Wtab 6 le_rfl)]
    exact (row_ok (pc r s) (pc_lt r s)).2.2
  | succ k ih =>
    intro r s
    rw [W_succ (k + 1), W_succ (k + 2), W_succ (k + 3), W_succ (k + 5), W_succ (k + 6), W_succ (k + 7)]
    split_ifs with hq
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs
      · exact ih s t
      · simp
    · simp

lemma cnt_rec (k : ℕ) : cnt (k + 8) + 5 * cnt (k + 6) + 4 * cnt (k + 3) = 4 * cnt (k + 7) + 5 * cnt (k + 4) + cnt (k + 2) := by
  rw [cnt_sum (k+1), cnt_sum (k+2), cnt_sum (k+3), cnt_sum (k+5), cnt_sum (k+6), cnt_sum (k+7)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  exact W_rec k r s

lemma small_count (j : ℕ) (hj : j ≤ 6) :
    cnt (j+1) = Ts (fun x => Ts (fun y => tab j (x * 16 + y))) := by
  rw [cnt_sum]
  simp only [Wtab j hj, pc]
  exact total2 (tab j)

lemma counts : cnt 1 = 34 ∧ cnt 2 = 44 ∧ cnt 3 = 78 ∧ cnt 4 = 135 ∧
    cnt 5 = 218 ∧ cnt 6 = 339 ∧ cnt 7 = 503 := by
  simp (disch := decide) only [small_count]
  decide +kernel

lemma a_cast (n : ℕ) : (a n : ℚ) = (cnt n : ℚ) := by
  rw [a_eq]

lemma a_rec (k : ℕ) : (a (k + 8) : ℚ) + 5 * (a (k + 6) : ℚ) + 4 * (a (k + 3) : ℚ) = 4 * (a (k + 7) : ℚ) + 5 * (a (k + 4) : ℚ) + (a (k + 2) : ℚ) := by
  simp only [a_cast]
  exact_mod_cast cnt_rec k

lemma initial : (a 1 : ℚ) = 34 ∧ (a 2 : ℚ) = 44 ∧ (a 3 : ℚ) = 78 ∧
    (a 4 : ℚ) = 135 ∧ (a 5 : ℚ) = 218 ∧ (a 6 : ℚ) = 339 ∧ (a 7 : ℚ) = 503 := by
  norm_num [a_cast, counts]

def closed_Q (n : ℕ) : ℚ := if n % 2 = 0 then (336 + 154 * n + 71 * n ^ 2 + 14 * n ^ 3 + n ^ 4) / 24 else (312 + 154 * n + 71 * n ^ 2 + 14 * n ^ 3 + n ^ 4) / 24

lemma closed_Q_rec (m : ℕ) (hm : 1 ≤ m) : closed_Q (m + 6) - 4 * closed_Q (m + 5) + 5 * closed_Q (m + 4) - 5 * closed_Q (m + 2) + 4 * closed_Q (m + 1) - 1 * closed_Q (m + 0) = 0 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t + 1 ∨ m = 2 * t + 2 := ⟨(m - 1) / 2, by omega⟩
  all_goals
    simp (disch := omega) only [closed_Q, if_pos, if_neg]
    push_cast
    ring

lemma closed_key (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = closed_Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> norm_num [closed_Q, initial]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h := a_rec m
      simp (disch := omega) only [ih] at h
      linear_combination h - closed_Q_rec (m + 2) (by omega)

end OMA.S_oeis_a206262

open OMA.S_oeis_a206262 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a206262.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Beyond the numerator the coefficient of the product is the row recurrence.
    ring_nf
    ext (_|_|_|_|_|_|_|_|k) <;>
      simp [initial, coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C] <;> try norm_num
    linarith only [a_rec k]
  · intro n hn hp
    rw [closed_key n hn, closed_Q, if_pos hp]
  · intro n hn hp
    rw [closed_key n hn, closed_Q, if_neg (by omega)]
