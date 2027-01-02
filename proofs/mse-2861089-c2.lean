import OMAStatements.S_mse_2861089_c2

open Filter Topology Set Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code
open OMA.S_mse_2861089_c2

namespace Specker

def seen (k i : ℕ) : Bool :=
  (evaln k (ofNat Code i) 0).isSome

def digit (k i : ℕ) : ℕ := bif seen k i then 2 else 1

def numerator (k n : ℕ) : ℕ :=
  Nat.rec 0 (fun i r => 2 * r + digit k i) n

def diag (n : ℕ) := numerator n n

theorem seen_pr : Primrec₂ seen :=
  Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.fst.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair (Primrec.const 0)))

theorem diag_pr : Primrec diag := by
  have hd : Primrec₂ digit :=
    Primrec.cond (seen_pr.comp Primrec.fst Primrec.snd) (Primrec.const 2) (Primrec.const 1)
  exact Primrec.nat_rec' (h := fun k p => 2 * p.2 + digit k p.1)
    Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      (hd.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))

theorem pow_pr : Primrec (fun n : ℕ => (2 : ℕ) ^ n) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

/- 第 k 次计算时，前 n 个位置的权重和。每个位置至少加一个单位，
   发现相应程序在输入 0 上停机时再加一个单位。 -/
noncomputable def row (k n : ℕ) : ℝ := height (numerator k) n

theorem step (k i : ℕ) :
    row k (i + 1) = row k i + (digit k i : ℝ) / 2 ^ (i + 1) := by
  have h : numerator k (i + 1) = 2 * numerator k i + digit k i := rfl
  unfold row height
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

theorem digit_bounds (k i : ℕ) : 1 ≤ (digit k i : ℝ) ∧ (digit k i : ℝ) ≤ 2 := by
  unfold digit
  cases seen k i <;> norm_num

theorem seen_mono {k m i : ℕ} (h : k ≤ m) (hs : seen k i = true) : seen m i = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Option.isSome_iff_exists.mpr ⟨v, evaln_mono h hv⟩

theorem digit_mono {k m : ℕ} (h : k ≤ m) (i : ℕ) :
    (digit k i : ℝ) ≤ digit m i := by
  cases e : seen k i with
  | false => simpa [digit, e] using (digit_bounds m i).1
  | true => simp [digit, e, seen_mono h e]

theorem row_strict (k : ℕ) : StrictMono (row k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step]
  exact lt_add_of_pos_right _ (div_pos (by linarith [(digit_bounds k i).1]) (by positivity))

theorem diff_mono {k m : ℕ} (h : k ≤ m) :
    Monotone (fun n => row m n - row k n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step, step k]
  linarith [div_le_div_of_nonneg_right (digit_mono h i) (show (0 : ℝ) ≤ 2 ^ (i+1) by positivity)]

@[simp] theorem row_zero (k : ℕ) : row k 0 = 0 := by
  simp [row, height, numerator]

theorem row_mono {k m : ℕ} (h : k ≤ m) (i : ℕ) : row k i ≤ row m i := by
  simpa using diff_mono h (Nat.zero_le i)

theorem diag_strict : StrictMono (height diag) := by
  intro k m h
  exact lt_of_le_of_lt (row_mono h.le k) (row_strict m h)

theorem row_bound (k n : ℕ) : row k n + 2 / 2 ^ n ≤ 2 := by
  induction n with
  | zero => simp
  | succ i ih =>
    have h := div_le_div_of_nonneg_right (digit_bounds k i).2
      (show (0 : ℝ) ≤ 2 ^ (i+1) by positivity)
    have e : (2 : ℝ) / 2 ^ i = 2 / 2 ^ (i+1) + 2 / 2 ^ (i+1) := by
      rw [pow_succ]
      field_simp
      ring
    rw [step]
    linarith

/- 若编号 i 的程序在 k 时尚未停机，到 m 时停机，则增长至少为该位的权重。
   k 过小时，该位可能尚未进入部分和。 -/
theorem jump {i k m : ℕ} (hkm : k ≤ m) (him : i < m)
    (hk : seen k i = false) (hm : seen m i = true) :
    height diag k + 1 / (2 : ℝ) ^ (i + 1) ≤ height diag m := by
  change row k k + _ ≤ row m m
  have dm : (digit m i : ℝ) = 2 := by simp [digit, hm]
  have dk : (digit k i : ℝ) = 1 := by simp [digit, hk]
  rcases le_total k i with h | h
  · apply le_trans _ ((row_strict m).monotone (show i+1 ≤ m from him))
    rw [step, dm]
    have b := ((row_strict k).monotone h).trans (row_mono hkm i)
    exact add_le_add b (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · have b := diff_mono hkm (show i+1 ≤ m from him)
    dsimp only at b
    rw [step, step k, dm, dk] at b
    have split : (2 : ℝ) / 2 ^ (i+1) = 1 / 2 ^ (i+1) + 1 / 2 ^ (i+1) := by
      rw [← add_div]
      norm_num
    rw [split] at b
    linarith [row_mono hkm i, (row_strict k).monotone hkm]

@[simp] theorem polygon_nat (a : ℕ → ℕ) (n : ℕ) :
    polygon a n = height a n := by
  simp [polygon]

theorem polygon_cont (a : ℕ → ℕ) : Continuous (polygon a) := by
  have h : ∀ n : ℕ, ContinuousOn (polygon a) (Iic (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      apply ContinuousOn.congr
        (f := fun x : ℝ => height a 0 + (x - (0 : ℕ)) * (height a (0+1) - height a 0))
        (by fun_prop)
      intro x hx
      have h0 : x < 1 := lt_of_le_of_lt hx (by norm_num)
      simp [polygon, Nat.floor_eq_zero.mpr h0]
    | succ n ih =>
      rw [← Iic_union_Icc_eq_Iic (show (n : ℝ) ≤ ↑(n+1 : ℕ) by simp)]
      refine ih.union_of_isClosed ?_ isClosed_Iic isClosed_Icc
      apply ContinuousOn.congr
        (f := fun x : ℝ => height a n + (x - n) * (height a (n+1) - height a n))
        (by fun_prop)
      intro x hx
      rcases hx.2.eq_or_lt with he | he
      · subst x
        rw [polygon_nat, Nat.cast_succ]
        ring
      · have hf := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hx.1)).2
          (show (n : ℝ) ≤ x ∧ x < n + 1 from ⟨hx.1, by simpa using he⟩)
        simp [polygon, hf]
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact (h n).continuousAt (Iic_mem_nhds hn)

theorem polygon_strict {a : ℕ → ℕ} (ha : StrictMono (height a)) :
    StrictMono (polygon a) := by
  have slope (n : ℕ) := sub_pos.mpr (ha (Nat.lt_succ_self n))
  intro x y h
  rcases (Nat.floor_mono h.le).eq_or_lt with he | he
  · simp only [polygon, he]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right h _) (slope _)) _
  · have hy : 0 ≤ y := by
      by_contra! hneg
      rw [Nat.floor_eq_zero.mpr (by linarith : y < 1)] at he
      omega
    calc
      polygon a x < height a (⌊x⌋₊ + 1) := by
        have b := mul_lt_mul_of_pos_right
          (show x - (⌊x⌋₊ : ℝ) < 1 by linarith [Nat.lt_floor_add_one x]) (slope ⌊x⌋₊)
        simp only [polygon]
        linarith
      _ ≤ height a ⌊y⌋₊ := ha.monotone he
      _ ≤ polygon a y := le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hy)) (slope _).le)

/- 将有理数比较化为自然数的严格不等式，以便可计算地搜索。
   w 同时编码上界的序号和下界的计算阶段。 -/
def closeTest (p q : ℕ → ℕ) (i w : ℕ) : Prop :=
  let u := w.unpair.1
  let k := w.unpair.2
  p u * (2 ^ k * 2 ^ (i + 1)) < (diag k * 2 ^ (i + 1) + 2 ^ k) * q u

instance (p q : ℕ → ℕ) : DecidableRel (closeTest p q) := fun i w => by
  unfold closeTest
  infer_instance

theorem close_iff {p q : ℕ → ℕ} (hq : ∀ u, 0 < q u) (i w : ℕ) :
    closeTest p q i w ↔ (p w.unpair.1 : ℝ) / q w.unpair.1 <
      height diag w.unpair.2 + 1 / 2 ^ (i + 1) := by
  have h : (0 : ℝ) < q w.unpair.1 := by exact_mod_cast hq _
  unfold height
  rw [div_add_div _ _ (by positivity) (by positivity), mul_one,
    div_lt_div_iff₀ h (by positivity)]
  simp only [closeTest]
  norm_cast

theorem test_comp {p q : ℕ → ℕ} (hp : Computable p) (hq : Computable q) :
    ComputablePred (fun z : ℕ × ℕ => closeTest p q z.1 z.2) := by
  have u : Computable (fun z : ℕ × ℕ => z.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have k : Computable (fun z : ℕ × ℕ => z.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have d := pow_pr.to_comp.comp k
  have b : Computable (fun z : ℕ × ℕ => (2 : ℕ) ^ (z.1+1)) :=
    pow_pr.to_comp.comp (Computable.succ.comp Computable.fst)
  have mul := Primrec.nat_mul.to_comp
  have add := Primrec.nat_add.to_comp
  have l := mul.comp (hp.comp u) (mul.comp d b)
  have r := mul.comp (add.comp (mul.comp (diag_pr.to_comp.comp k) b) d) (hq.comp u)
  exact Computable.computablePred (Primrec.nat_lt.decide.to_comp.comp l r)

theorem no_modulus {L : ℝ} (hub : ∀ k, height diag k ≤ L)
    (t : ℕ → ℕ) (ht : Computable t)
    (hc : ∀ i, L < height diag (t i) + 1 / 2 ^ (i + 1)) : False := by
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => seen (t (encode c)) (encode c),
    seen_pr.to_comp.comp (ht.comp Computable.encode) Computable.encode, ?_⟩
  funext c
  apply propext
  let i := encode c
  change (eval c 0).Dom ↔ seen (t i) i = true
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨k, hk⟩ := evaln_complete.mp hv
    have hs : seen k i = true := by
      unfold seen i
      rw [ofNat_encode]
      exact Option.isSome_iff_exists.mpr ⟨v, hk⟩
    let m := max (max k (t i)) (i+1)
    have hm : seen m i = true := seen_mono (by unfold m; omega) hs
    cases hn : seen (t i) i with
    | true => rfl
    | false =>
      exact False.elim ((not_le.mpr (hc i))
        ((jump (by unfold m; omega) (by unfold m; omega) hn hm).trans (hub m)))
  · intro hs
    unfold seen i at hs
    rw [ofNat_encode] at hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨v, evaln_sound hv⟩

theorem upper_gap {L : ℝ} (hub : ∀ k, height diag k ≤ L)
    (hlim : Tendsto (height diag) atTop (𝓝 L))
    (p q : ℕ → ℕ) (hp : Computable p) (hq : Computable q)
    (hpos : ∀ u, 0 < q u) (hu : ∀ u, L ≤ (p u : ℝ) / q u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, L + ε ≤ (p u : ℝ) / q u := by
  by_contra! hd
  have hex : ∀ i, ∃ w, closeTest p q i w := by
    intro i
    let δ : ℝ := 1 / 2 ^ (i+1)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨u, h⟩ := hd (δ / 2) (by positivity)
    obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (show L - δ / 2 < L by linarith))).exists
    refine ⟨Nat.pair u k, (close_iff hpos _ _).mpr ?_⟩
    rw [Nat.unpair_pair]
    change (p u : ℝ) / q u < height diag k + δ
    change L - δ / 2 < height diag k at hk
    linarith
  have hw := Computable.find (P := closeTest p q) (test_comp hp hq) hex
  apply no_modulus hub _ (Computable.snd.comp (Computable.unpair.comp hw))
  intro i
  exact lt_of_le_of_lt (hu _) ((close_iff hpos i _).mp (Nat.find_spec (hex i)))

end Specker

open Specker

theorem OMA.solution : type_of% @OMA.S_mse_2861089_c2.main := by
  have hs := polygon_strict diag_strict
  have h0 : polygon diag 0 = 0 := by
    simpa only [Nat.cast_zero] using (polygon_nat diag 0).trans (row_zero 0)
  have hbound : ∀ x, polygon diag x ≤ 2 := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    apply (hs hn).le.trans
    rw [polygon_nat]
    change row n n ≤ 2
    exact le_trans (le_add_of_nonneg_right (by positivity)) (row_bound n n)
  have hb : BddAbove (Set.range (polygon diag)) := ⟨2, by
    rintro _ ⟨x, rfl⟩
    exact hbound x⟩
  let L := ⨆ x, polygon diag x
  have hlim : Tendsto (polygon diag) atTop (𝓝 L) := tendsto_atTop_ciSup hs.monotone hb
  have hub (n : ℕ) : height diag n ≤ L := by
    rw [← polygon_nat]
    exact le_ciSup hb (n : ℝ)
  have hpos : 0 < L := by
    rw [← h0]
    exact (hs (show (0 : ℝ) < 1 by norm_num)).trans_le (le_ciSup hb 1)
  refine ⟨diag, L, diag_pr, polygon_cont diag, hs, h0, hpos, ciSup_le hbound, hlim,
    upper_gap hub ?_⟩
  simpa only [Function.comp_def, polygon_nat] using
    hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
