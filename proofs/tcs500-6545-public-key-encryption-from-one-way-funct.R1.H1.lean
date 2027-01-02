import OMAReductions.R_tcs500_6545_public_key_encryption_from_one_way_funct_R1
import Mathlib

open OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct
open OMA.R_tcs500_6545_public_key_encryption_from_one_way_funct_R1

private theorem ones_cons_eq {m n : ℕ} {xs ys : Bits}
    (h : ones m ++ (false :: xs) = ones n ++ (false :: ys)) : m = n ∧ xs = ys := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa [ones] using h
    | succ n => simp [ones, List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [ones, List.replicate_succ] at h
    | succ n =>
      simp only [ones, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hxy⟩ := ih h
      exact ⟨rfl, hxy⟩

private theorem pack_inj : ∀ xs ys : List Bits, pack xs = pack ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    simp only [pack, ones, List.foldr_nil, List.foldr_cons] at h
    cases hy : y.length <;> simp [hy, List.replicate_succ] at h
  | x :: xs, [], h => by
    simp only [pack, ones, List.foldr_nil, List.foldr_cons] at h
    cases hx : x.length <;> simp [hx, List.replicate_succ] at h
  | x :: xs, y :: ys, h => by
    simp only [pack, List.foldr_cons, List.append_assoc, List.cons_append] at h
    obtain ⟨hlen, hrest⟩ := ones_cons_eq h
    have hsplit : x = y ∧ pack xs = pack ys := List.append_inj hrest hlen
    rw [hsplit.1, pack_inj xs ys hsplit.2]

private theorem uniformMean_nonneg (k : ℕ) (f : Bits → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ uniformMean k f := by
  unfold uniformMean
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf _) (by positivity)

private theorem uniformMean_le_one (k : ℕ) (f : Bits → ℝ) (hf : ∀ x, f x ≤ 1) :
    uniformMean k f ≤ 1 := by
  unfold uniformMean
  have hden : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_one hden]
  calc ∑ x : Fin k → Bool, f (List.ofFn x)
      ≤ ∑ _ : Fin k → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ => hf _
    _ = (2 : ℝ) ^ k := by
        simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem uniformMean_const (k : ℕ) (c : ℝ) : uniformMean k (fun _ => c) = c := by
  unfold uniformMean
  have hden : (2 : ℝ) ^ k ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private def copyUnaryFn (w : Bits) : Bits :=
  let afterOuter := (w.dropWhile (· == true)).tail
  List.replicate (afterOuter.takeWhile (· == true)).length false

private def copyUnaryProg : Program where
  states := 2
  extraTapes := 0
  extraSymbols := 0
  instruction q syms :=
    let c := (syms 0).val
    match q.val with
    | 0 => if c = 2 then some (0, fun i => (syms i, 2), none)
           else if c = 1 then some (1, fun i => (syms i, 2), none)
           else none
    | 1 => if c = 2 then some (1, fun i => (syms i, 2), some false)
           else none
    | _ => none

private def tapeOf (w : Bits) :
    Fin (copyUnaryProg.extraTapes + 1) → ℤ → Fin (copyUnaryProg.extraSymbols + 3) := fun _ z =>
  if 0 ≤ z then
    match w[z.toNat]? with
    | some true => 2
    | some false => 1
    | none => 0
  else 0

private theorem tapeOf_idx (w : Bits) (k : ℕ) :
    tapeOf w 0 (k : ℤ) =
      match w[k]? with
      | some true => 2
      | some false => 1
      | none => 0 := by
  simp [tapeOf]

private theorem takeWhile_length_le : ∀ l : List Bool, (l.takeWhile (· == true)).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: l => by
    cases b with
    | false => simp [List.takeWhile_cons]
    | true =>
      simp only [List.takeWhile_cons, beq_self_eq_true, ite_true, List.length_cons]
      exact Nat.succ_le_succ (takeWhile_length_le l)

private theorem sim_s1 (w : Bits) :
    ∀ (i fuel : ℕ) (out : Bits),
      ((w.drop i).takeWhile (· == true)).length < fuel →
      execute copyUnaryProg fuel ⟨1, fun _ => (i : ℤ), tapeOf w, out⟩ =
        some (out ++ List.replicate ((w.drop i).takeWhile (· == true)).length false)
  | i, 0, _, h => by omega
  | i, fuel + 1, out, h => by
    have hstep : copyUnaryProg.instruction 1 (fun j => tapeOf w j (i : ℤ)) =
        match w[i]? with
        | some true => some (1, fun j => (tapeOf w j (i : ℤ), 2), some false)
        | _ => none := by
      have h0 := tapeOf_idx w i
      change (if (tapeOf w 0 (i : ℤ)).val = 2 then
          some (1, fun j => (tapeOf w j (i : ℤ), 2), some false) else none) = _
      rw [h0]
      cases w[i]? with
      | none => rfl
      | some b => cases b <;> rfl
    have hdrop : w.drop i = match w[i]? with | none => [] | some b => b :: w.drop (i + 1) := by
      by_cases hi : i < w.length
      · rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi]
      · have hge : w.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem?_eq_none hge, List.drop_eq_nil_of_le hge]
    rw [execute]
    simp only [hstep]
    cases hw : w[i]? with
    | none =>
      rw [hw] at hdrop; rw [hdrop]; simp
    | some b =>
      cases b with
      | false =>
        rw [hw] at hdrop; rw [hdrop]; simp
      | true =>
        rw [hw] at hdrop
        rw [hdrop] at h ⊢
        simp only [List.takeWhile_cons, beq_self_eq_true, ite_true, List.length_cons] at h ⊢
        have hmem : (fun (a : Fin (copyUnaryProg.extraTapes + 1)) (z : ℤ) =>
            if z = (i : ℤ) then tapeOf w a (i : ℤ) else tapeOf w a z) = tapeOf w := by
          funext a z; by_cases hz : z = (i : ℤ) <;> simp [hz]
        have hpos : (fun (_ : Fin (copyUnaryProg.extraTapes + 1)) => (i : ℤ) + ((2 : Fin 3).val : ℤ) - 1) =
            fun _ => ((i + 1 : ℕ) : ℤ) := by
          funext _; omega
        rw [hmem, hpos]
        have hih := sim_s1 w (i + 1) fuel (out ++ [false]) (by omega)
        simpa [List.replicate_succ, List.append_assoc] using hih

private theorem sim_s0 (w : Bits) :
    ∀ (i fuel : ℕ) (out : Bits),
      (w.drop i).length < fuel →
      execute copyUnaryProg fuel ⟨0, fun _ => (i : ℤ), tapeOf w, out⟩ =
        some (out ++ List.replicate (((w.drop i).dropWhile (· == true)).tail.takeWhile (· == true)).length false)
  | i, 0, _, h => by omega
  | i, fuel + 1, out, h => by
    have hstep : copyUnaryProg.instruction 0 (fun j => tapeOf w j (i : ℤ)) =
        match w[i]? with
        | some true => some (0, fun j => (tapeOf w j (i : ℤ), 2), none)
        | some false => some (1, fun j => (tapeOf w j (i : ℤ), 2), none)
        | none => none := by
      have h0 := tapeOf_idx w i
      change (if (tapeOf w 0 (i : ℤ)).val = 2 then
          some (0, fun j => (tapeOf w j (i : ℤ), 2), none)
        else if (tapeOf w 0 (i : ℤ)).val = 1 then
          some (1, fun j => (tapeOf w j (i : ℤ), 2), none)
        else none) = _
      rw [h0]
      cases w[i]? with
      | none => rfl
      | some b => cases b <;> rfl
    have hdrop : w.drop i = match w[i]? with | none => [] | some b => b :: w.drop (i + 1) := by
      by_cases hi : i < w.length
      · rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi]
      · have hge : w.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem?_eq_none hge, List.drop_eq_nil_of_le hge]
    rw [execute]
    simp only [hstep]
    cases hw : w[i]? with
    | none =>
      rw [hw] at hdrop; rw [hdrop]; simp
    | some b =>
      have hmem : (fun (a : Fin (copyUnaryProg.extraTapes + 1)) (z : ℤ) =>
          if z = (i : ℤ) then tapeOf w a (i : ℤ) else tapeOf w a z) = tapeOf w := by
        funext a z; by_cases hz : z = (i : ℤ) <;> simp [hz]
      have hpos : (fun (_ : Fin (copyUnaryProg.extraTapes + 1)) => (i : ℤ) + ((2 : Fin 3).val : ℤ) - 1) =
          fun _ => ((i + 1 : ℕ) : ℤ) := by
        funext _; omega
      rw [hw] at hdrop
      cases b with
      | true =>
        rw [hdrop] at h ⊢
        simp only [List.length_cons, List.dropWhile_cons, beq_self_eq_true, ite_true] at h ⊢
        rw [hmem, hpos]
        simpa using sim_s0 w (i + 1) fuel out (by omega)
      | false =>
        rw [hdrop] at h ⊢
        simp only [List.length_cons, List.dropWhile_cons] at h ⊢
        rw [hmem, hpos]
        have htw_le := takeWhile_length_le (w.drop (i + 1))
        simpa using sim_s1 w (i + 1) fuel out (by omega)

private theorem polynomialTime_copyUnaryFn : polynomialTime copyUnaryFn := by
  refine ⟨copyUnaryProg, ⟨1, 1⟩, fun w => ?_⟩
  have hload : load copyUnaryProg w = ⟨0, fun _ => (0 : ℤ), tapeOf w, []⟩ := by
    simp only [load]
    congr 1
    funext i z
    fin_cases i
    simp [tapeOf]; rfl
  have hbud : (⟨1, 1⟩ : Budget).atSize w.length = w.length + 1 := by
    simp [Budget.atSize]
  rw [hload, hbud]
  have := sim_s0 w 0 (w.length + 1) [] (by simp)
  simpa [copyUnaryFn] using this

private theorem dropWhile_true_replicate_false (k : ℕ) (rest : Bits) :
    (List.replicate k true ++ false :: rest).dropWhile (· == true) = false :: rest := by
  induction k with
  | zero => simp
  | succ k _ => simp [List.replicate_succ]

private theorem takeWhile_true_replicate_false (k : ℕ) (rest : Bits) :
    (List.replicate k true ++ false :: rest).takeWhile (· == true) = List.replicate k true := by
  induction k with
  | zero => simp
  | succ k _ => simp [List.replicate_succ]

private theorem not_oneWay_const_nil : ¬ oneWay (fun _ => []) := by
  rintro ⟨_, hinv⟩
  let d : Draw Bits Bits := ⟨⟨0, 0⟩, fun x r => copyUnaryFn (pack [x, r])⟩
  have hfeas : feasible d id id := ⟨copyUnaryFn, polynomialTime_copyUnaryFn, fun _ _ _ => rfl⟩
  have hadv : uniformAdvice (fun _ => []) := ⟨⟨⟨0, 0⟩, fun _ => by simp [Budget.atSize]⟩, fun _ => rfl⟩
  obtain ⟨cutoff, hcut⟩ := hinv d hfeas (fun _ => []) hadv 1 (by decide)
  let n := max cutoff 2
  have hcopy : copyUnaryFn (pack [pack [ones n, [], []], []]) = List.replicate n false := by
    unfold copyUnaryFn pack ones
    simp only [List.foldr_cons, List.foldr_nil, List.append_nil, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [dropWhile_true_replicate_false]
    simp only [List.tail_cons]
    rw [takeWhile_true_replicate_false, List.length_replicate]
  have hexp : ∀ _ : Bits, expected d id (pack [ones n, [], []])
      (fun z => if z.length = n ∧ ([] : Bits) = [] then (1 : ℝ) else 0) = 1 := by
    intro _
    unfold expected
    dsimp only [id]
    have hsz : d.coins.atSize (pack [ones n, [], []]).length = 0 := by simp [d, Budget.atSize]
    rw [hsz]
    unfold uniformMean
    simp [d, hcopy]
  have hle := hcut n (le_max_left cutoff 2)
  dsimp only at hle
  have hmean : uniformMean n (fun _ =>
      expected d id (pack [ones n, [], []]) (fun z => if z.length = n ∧ ([] : Bits) = [] then (1 : ℝ) else 0)) = 1 := by
    have : (fun _ : Bits => expected d id (pack [ones n, [], []])
        (fun z => if z.length = n ∧ ([] : Bits) = [] then (1 : ℝ) else 0)) = fun _ => 1 := funext hexp
    rw [this, uniformMean_const]
  rw [hmean] at hle
  have hlt : 1 / (n : ℝ) ^ 1 < 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    rw [pow_one, div_lt_one (by linarith)]
    exact this
  linarith

private theorem negligible_iff_mul_le_one (a : ℕ → ℝ) :
    negligible a ↔ ∀ k : ℕ, 1 ≤ k → ∃ cutoff : ℕ, ∀ n ≥ cutoff, (n : ℝ) ^ k * a n ≤ 1 := by
  constructor
  · intro hn k hk
    obtain ⟨cutoff, hcut⟩ := hn k hk
    refine ⟨max cutoff 1, fun n hge => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hle := hcut n (le_trans (le_max_left cutoff 1) hge)
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)
    rwa [mul_one_div_cancel (ne_of_gt hn_pos)] at this
  · intro hm k hk
    obtain ⟨cutoff, hcut⟩ := hm k hk
    refine ⟨max cutoff 1, fun n hge => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hle := hcut n (le_trans (le_max_left cutoff 1) hge)
    exact (le_div_iff₀' hn_pos).mpr hle

theorem OMA.solution : OMA.R_tcs500_6545_public_key_encryption_from_one_way_funct_R1.H1 :=
  ⟨pack_inj, uniformMean_nonneg, uniformMean_le_one, not_oneWay_const_nil, negligible_iff_mul_le_one⟩
