import OMAReductions.R_tcs500_0022_one_way_functions_from_p_ne_np_R1
import Mathlib

open OMA.S_tcs500_0022_one_way_functions_from_p_ne_np

private theorem replicate_true_false_append_inj :
    ∀ (a b : ℕ) (r₁ r₂ : Word),
      List.replicate a true ++ false :: r₁ = List.replicate b true ++ false :: r₂ →
      a = b ∧ r₁ = r₂
  | 0, 0, _, _, h => by simpa using h
  | 0, b + 1, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, r₁, r₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hab, hr⟩ := replicate_true_false_append_inj a b r₁ r₂ h
    exact ⟨congrArg Nat.succ hab, hr⟩

private theorem frame_append_inj (x y r₁ r₂ : Word)
    (h : frame x ++ r₁ = frame y ++ r₂) : x = y ∧ r₁ = r₂ := by
  simp only [frame, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hlen, htail⟩ := replicate_true_false_append_inj x.length y.length (x ++ r₁) (y ++ r₂) h
  exact List.append_inj htail hlen

private theorem tuple_inj :
    ∀ (xs ys : List Word), tuple xs = tuple ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by simp [tuple, frame] at h
  | x :: xs, [], h => by simp [tuple, frame] at h
  | x :: xs, y :: ys, h => by
    simp only [tuple, List.flatMap_cons] at h
    obtain ⟨hxy, hrest⟩ := frame_append_inj x y _ _ h
    rw [hxy, tuple_inj xs ys hrest]

private theorem indicator_bounds (P : Prop) : 0 ≤ indicator P ∧ indicator P ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

private theorem avg_bounds {n : ℕ} {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg n f ∧ avg n f ≤ 1 := by
  unfold avg
  have hden : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ => (h x).1) hden.le
  · rw [div_le_one hden]
    calc
      ∑ x : Cube n, f x ≤ ∑ _x : Cube n, (1 : ℝ) := Finset.sum_le_sum fun x _ => (h x).2
      _ = (2 : ℝ) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private theorem prob_bounds (f : Word → Word) (I : Sampler) (n : ℕ) :
    0 ≤ avg n (fun x =>
      let v := f (List.ofFn x)
      mean I (tuple [unary n, v, []]) (fun z => indicator (z.length = n ∧ f z = v))) ∧
    avg n (fun x =>
      let v := f (List.ofFn x)
      mean I (tuple [unary n, v, []]) (fun z => indicator (z.length = n ∧ f z = v))) ≤ 1 := by
  apply avg_bounds
  intro x
  unfold mean
  apply avg_bounds
  intro r
  exact indicator_bounds _

private theorem negligible_iff_mul_le_one (p : ℕ → ℝ) (_hnn : ∀ n, 0 ≤ p n) :
    negligible p ↔ ∀ d : ℕ, d ≥ 1 → ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ d * p n ≤ 1 := by
  constructor
  · intro h d hd
    obtain ⟨N, hN⟩ := h d hd
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ d := by
      have : 1 ≤ n := le_trans (le_max_right N 1) hn
      positivity
    have hle := hN n (le_trans (le_max_left N 1) hn)
    calc
      (n : ℝ) ^ d * p n ≤ (n : ℝ) ^ d * (1 / (n : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hle hn_pos.le
      _ = 1 := by field_simp [hn_pos.ne']
  · intro h d hd
    obtain ⟨N, hN⟩ := h d hd
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ d := by
      have : 1 ≤ n := le_trans (le_max_right N 1) hn
      positivity
    have hle := hN n (le_trans (le_max_left N 1) hn)
    rw [le_div_iff₀ hn_pos]
    linarith

private def copyUnaryTM : TM where
  states := 1
  symbols := 0
  tapes := 0
  table q sym _ :=
    if q.val = 0 then
      match (sym 0).val with
      | 2 => .step 0 sym (fun _ => .right) none
      | 1 => .step 1 sym (fun _ => .right) none
      | _ => .halt
    else
      match (sym 0).val with
      | 2 => .step 1 sym (fun _ => .right) (some false)
      | _ => .halt

private def leadTrues : Word → ℕ
  | true :: rest => leadTrues rest + 1
  | _ => 0

private def copyUnaryFn (w : Word) : Word :=
  List.replicate (leadTrues (w.dropWhile (· = true)).tail) false

private def tapeFn (w : Word) : Fin (copyUnaryTM.tapes + 1) → ℤ → Fin (copyUnaryTM.symbols + 3) :=
  fun _ z =>
    if z ≥ 0 then
      match w[z.toNat]? with
      | none => 0
      | some false => 1
      | some true => 2
    else 0

private theorem tapeFn_update (w : Word) (pos : ℕ) :
    (fun (i : Fin (copyUnaryTM.tapes + 1)) (j : ℤ) =>
      if j = (pos : ℤ) then tapeFn w i (pos : ℤ) else tapeFn w i j) = tapeFn w := by
  funext i j
  by_cases hj : j = (pos : ℤ)
  · subst hj; simp
  · simp [hj]

private theorem sim_copyUnary_s1_any (fuel : ℕ) (w : Word) (pos : ℕ) (rev : Word)
    (hfuel : w.length - pos + 1 ≤ fuel) :
    sim copyUnaryTM fuel (fun _ => false)
      ⟨1, fun _ => (pos : ℤ), tapeFn w, rev⟩ =
      some ((List.replicate (leadTrues (w.drop pos)) false).reverse ++ rev).reverse := by
  induction fuel generalizing pos rev with
  | zero => omega
  | succ fuel ih =>
    by_cases hlt : pos < w.length
    · cases hb : w[pos] with
      | false =>
        have hdrop : w.drop pos = false :: w.drop (pos + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hlt), hb]
        have htab : copyUnaryTM.table 1 (fun i => tapeFn w i (pos : ℤ)) false = .halt := by
          simp [copyUnaryTM, tapeFn, List.getElem?_eq_getElem hlt, hb]
        rw [sim, htab]
        simp [hdrop, leadTrues]
      | true =>
        have hdrop : w.drop pos = true :: w.drop (pos + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hlt), hb]
        have htab : copyUnaryTM.table 1 (fun i => tapeFn w i (pos : ℤ)) false =
            .step 1 (fun i => tapeFn w i (pos : ℤ)) (fun _ => .right) (some false) := by
          simp [copyUnaryTM, tapeFn, List.getElem?_eq_getElem hlt, hb]
          rfl
        rw [sim, htab]
        simp only [Option.toList_some, List.singleton_append, tapeFn_update,
          show (pos : ℤ) + 1 = ((pos + 1 : ℕ) : ℤ) by omega]
        rw [ih (pos := pos + 1) (rev := false :: rev) (by omega), hdrop, leadTrues]
        simp [List.replicate_succ]
    · have hnone : w[pos]? = none := List.getElem?_eq_none (by omega)
      have hdrop : w.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      have htab : copyUnaryTM.table 1 (fun i => tapeFn w i (pos : ℤ)) false = .halt := by
        simp [copyUnaryTM, tapeFn, hnone]
      rw [sim, htab]
      simp [hdrop, leadTrues]

private theorem sim_copyUnary_s0_any (fuel : ℕ) (w : Word) (pos : ℕ)
    (hfuel : w.length - pos + 1 ≤ fuel) :
    sim copyUnaryTM fuel (fun _ => false)
      ⟨0, fun _ => (pos : ℤ), tapeFn w, []⟩ =
      some (List.replicate (leadTrues ((w.drop pos).dropWhile (· = true)).tail) false) := by
  induction fuel generalizing pos with
  | zero => omega
  | succ fuel ih =>
    by_cases hlt : pos < w.length
    · cases hb : w[pos] with
      | false =>
        have hdrop : w.drop pos = false :: w.drop (pos + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hlt), hb]
        have htab : copyUnaryTM.table 0 (fun i => tapeFn w i (pos : ℤ)) false =
            .step 1 (fun i => tapeFn w i (pos : ℤ)) (fun _ => .right) none := by
          simp [copyUnaryTM, tapeFn, List.getElem?_eq_getElem hlt, hb]
          rfl
        rw [sim, htab]
        simp only [Option.toList_none, List.nil_append, tapeFn_update,
          show (pos : ℤ) + 1 = ((pos + 1 : ℕ) : ℤ) by omega]
        rw [sim_copyUnary_s1_any fuel w (pos + 1) [] (by omega), hdrop]
        simp
      | true =>
        have hdrop : w.drop pos = true :: w.drop (pos + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hlt), hb]
        have htab : copyUnaryTM.table 0 (fun i => tapeFn w i (pos : ℤ)) false =
            .step 0 (fun i => tapeFn w i (pos : ℤ)) (fun _ => .right) none := by
          simp [copyUnaryTM, tapeFn, List.getElem?_eq_getElem hlt, hb]
          rfl
        rw [sim, htab]
        simp only [Option.toList_none, List.nil_append, tapeFn_update,
          show (pos : ℤ) + 1 = ((pos + 1 : ℕ) : ℤ) by omega]
        rw [ih (pos := pos + 1) (by omega), hdrop]
        simp
    · have hnone : w[pos]? = none := List.getElem?_eq_none (by omega)
      have hdrop : w.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      have htab : copyUnaryTM.table 0 (fun i => tapeFn w i (pos : ℤ)) false = .halt := by
        simp [copyUnaryTM, tapeFn, hnone]
      rw [sim, htab]
      simp [hdrop, leadTrues]

private theorem fp_copyUnaryFn : FP copyUnaryFn := by
  refine ⟨copyUnaryTM, 1, 1, fun w => ?_⟩
  have hinit : initial copyUnaryTM w = ⟨0, fun _ => (0 : ℤ), tapeFn w, []⟩ := by
    unfold initial
    congr 1
    funext i z
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    simp [hi, tapeFn]
    rfl
  unfold det polyBound
  rw [hinit, one_mul, pow_one]
  simpa [copyUnaryFn] using sim_copyUnary_s0_any (w.length + 1) w 0 (by omega)

private theorem leadTrues_replicate_false (k : ℕ) (rest : Word) :
    leadTrues (List.replicate k true ++ false :: rest) = k := by
  induction k with
  | zero => simp [leadTrues]
  | succ k ih => simp [List.replicate_succ, leadTrues, ih]

private theorem dropWhile_true_replicate_false (k : ℕ) (rest : Word) :
    (List.replicate k true ++ false :: rest).dropWhile (· = true) = false :: rest := by
  induction k with
  | zero => simp
  | succ k _ => simp [List.replicate_succ]

private theorem avg_const_one (k : ℕ) : avg k (fun _ => (1 : ℝ)) = 1 := by
  unfold avg
  have hden : (2 : ℝ) ^ k ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self hden

private theorem not_oneWay_const_nil : ¬ OneWay (fun _ => []) := by
  rintro ⟨_, hinv⟩
  let inv : Sampler := ⟨0, 0, fun x r => copyUnaryFn (tuple [x, r])⟩
  have hfast : fastSampler inv := ⟨copyUnaryFn, fp_copyUnaryFn, fun _ _ _ => rfl⟩
  have hneg := hinv inv hfast
  obtain ⟨N, hN⟩ := hneg 1 (by decide)
  let n := max N 2
  have hn_ge : N ≤ n := le_max_left N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hcopy : copyUnaryFn (tuple [tuple [unary n, [], []], []]) = List.replicate n false := by
    unfold copyUnaryFn tuple frame unary
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [dropWhile_true_replicate_false]
    simp only [List.tail_cons]
    rw [leadTrues_replicate_false]
  have hmean_eq : (fun r : Cube (randLen inv (tuple [unary n, [], []])) =>
      indicator ((inv.sample (tuple [unary n, [], []]) (List.ofFn r)).length = n ∧ ([] : Word) = [])) =
      fun _ => (1 : ℝ) := by
    funext r
    have hr : List.ofFn r = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; simp [randLen, inv, polyBound])
    rw [hr]
    simp [inv, hcopy, indicator]
  have hval_eq : (fun _ : Cube n =>
      mean inv (tuple [unary n, [], []]) (fun z => indicator (z.length = n ∧ ([] : Word) = []))) =
      fun _ => (1 : ℝ) := by
    funext _
    unfold mean
    rw [hmean_eq, avg_const_one]
  have hle := hN n hn_ge
  dsimp only at hle
  rw [hval_eq, avg_const_one] at hle
  have hlt : 1 / (n : ℝ) ^ 1 < 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    rw [pow_one, div_lt_one (by linarith)]
    exact this
  linarith

theorem OMA.solution : OMA.R_tcs500_0022_one_way_functions_from_p_ne_np_R1.H1 :=
  ⟨tuple_inj, prob_bounds, not_oneWay_const_nil, negligible_iff_mul_le_one⟩
