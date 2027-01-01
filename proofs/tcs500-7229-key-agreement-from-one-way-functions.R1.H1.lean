import OMAReductions.R_tcs500_7229_key_agreement_from_one_way_functions_R1
import Mathlib

open OMA.S_tcs500_7229_key_agreement_from_one_way_functions
open OMA.R_tcs500_7229_key_agreement_from_one_way_functions_R1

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
    simp only [pack, ones, List.flatMap_nil, List.flatMap_cons] at h
    cases hy : y.length <;> simp [hy, List.replicate_succ] at h
  | x :: xs, [], h => by
    simp only [pack, ones, List.flatMap_nil, List.flatMap_cons] at h
    cases hx : x.length <;> simp [hx, List.replicate_succ] at h
  | x :: xs, y :: ys, h => by
    simp only [pack, List.flatMap_cons, List.append_assoc, List.cons_append] at h
    obtain ⟨hlen, hrest⟩ := ones_cons_eq h
    have hsplit : x = y ∧ pack xs = pack ys := List.append_inj hrest hlen
    rw [hsplit.1, pack_inj xs ys hsplit.2]

private theorem average_nonneg : ∀ (n : ℕ) (f : Bits → Rat), (∀ x, 0 ≤ f x) → 0 ≤ average n f
  | 0, f, hf => hf []
  | n + 1, f, hf => by
    unfold average
    exact average_nonneg n _ fun xs => div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)

private theorem average_le_one : ∀ (n : ℕ) (f : Bits → Rat), (∀ x, f x ≤ 1) → average n f ≤ 1
  | 0, f, hf => hf []
  | n + 1, f, hf => by
    unfold average
    exact average_le_one n _ fun xs => by
      have h1 := hf (true :: xs)
      have h2 := hf (false :: xs)
      linarith

private theorem average_const : ∀ (n : ℕ) (c : Rat), average n (fun _ => c) = c
  | 0, c => rfl
  | n + 1, c => by
    have h : (fun _ : Bits => (c + c) / 2) = (fun _ : Bits => c) := by funext _; ring
    unfold average
    rw [h]
    exact average_const n c

-- Linear-time TM copying the unary prefix before the first `false` after skipping one header prefix.
-- Input is `pack [pack [ones n, [], []], seed] = ones (n+3) ++ false ++ ones n ++ false ...`
private def copyUnaryFn (w : Bits) : Bits :=
  let afterOuter := (w.dropWhile (· == true)).tail
  List.replicate (afterOuter.takeWhile (· == true)).length false

private def copyUnaryProg : Program where
  q := 2
  t := 0
  s := 0
  step q syms :=
    let c := (syms 0).val
    match q.val with
    | 0 => if c = 2 then some (0, syms, fun _ => 2, none)
           else if c = 1 then some (1, syms, fun _ => 2, none)
           else none
    | 1 => if c = 2 then some (1, syms, fun _ => 2, some false)
           else none
    | _ => none

private def tapeOf (w : Bits) : Fin (copyUnaryProg.t + 1) → ℤ → Fin (copyUnaryProg.s + 3) := fun _ j =>
  if 0 ≤ j then
    match w[j.toNat]? with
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
      execute copyUnaryProg 1 (fun _ => (i : ℤ)) (tapeOf w) out fuel =
        some (out ++ List.replicate ((w.drop i).takeWhile (· == true)).length false)
  | i, 0, _, h => by omega
  | i, fuel + 1, out, h => by
    have hstep : copyUnaryProg.step 1 (fun j => tapeOf w j (i : ℤ)) =
        match w[i]? with
        | some true => some (1, fun j => tapeOf w j (i : ℤ), fun _ => 2, some false)
        | _ => none := by
      have h0 : tapeOf w 0 (i : ℤ) =
          match w[i]? with
          | some true => 2
          | some false => 1
          | none => 0 := tapeOf_idx w i
      change (if (tapeOf w 0 (i : ℤ)).val = 2 then
          some (1, fun j => tapeOf w j (i : ℤ), fun _ => 2, some false) else none) = _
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
        have hmem : (fun (a : Fin (copyUnaryProg.t + 1)) (j : ℤ) =>
            if j = (i : ℤ) then tapeOf w a (i : ℤ) else tapeOf w a j) = tapeOf w := by
          funext a j; by_cases hj : j = (i : ℤ) <;> simp [hj]
        have hpos : (fun (_ : Fin (copyUnaryProg.t + 1)) => (i : ℤ) + ((2 : Fin 3).val : ℤ) - 1) =
            fun _ => ((i + 1 : ℕ) : ℤ) := by
          funext _; omega
        rw [hmem, hpos]
        have hih := sim_s1 w (i + 1) fuel (out ++ [false]) (by omega)
        simpa [List.replicate_succ, List.append_assoc] using hih

private theorem sim_s0 (w : Bits) :
    ∀ (i fuel : ℕ) (out : Bits),
      (w.drop i).length < fuel →
      execute copyUnaryProg 0 (fun _ => (i : ℤ)) (tapeOf w) out fuel =
        some (out ++ List.replicate (((w.drop i).dropWhile (· == true)).tail.takeWhile (· == true)).length false)
  | i, 0, _, h => by omega
  | i, fuel + 1, out, h => by
    have hstep : copyUnaryProg.step 0 (fun j => tapeOf w j (i : ℤ)) =
        match w[i]? with
        | some true => some (0, fun j => tapeOf w j (i : ℤ), fun _ => 2, none)
        | some false => some (1, fun j => tapeOf w j (i : ℤ), fun _ => 2, none)
        | none => none := by
      have h0 := tapeOf_idx w i
      change (if (tapeOf w 0 (i : ℤ)).val = 2 then
          some (0, fun j => tapeOf w j (i : ℤ), fun _ => 2, none)
        else if (tapeOf w 0 (i : ℤ)).val = 1 then
          some (1, fun j => tapeOf w j (i : ℤ), fun _ => 2, none)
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
      have hmem : (fun (a : Fin (copyUnaryProg.t + 1)) (j : ℤ) =>
          if j = (i : ℤ) then tapeOf w a (i : ℤ) else tapeOf w a j) = tapeOf w := by
        funext a j; by_cases hj : j = (i : ℤ) <;> simp [hj]
      have hpos : (fun (_ : Fin (copyUnaryProg.t + 1)) => (i : ℤ) + ((2 : Fin 3).val : ℤ) - 1) =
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

private theorem polytime_copyUnaryFn : polytime copyUnaryFn := by
  refine ⟨copyUnaryProg, 1, 1, fun w => ?_⟩
  have hrun : runOn copyUnaryProg w (bound 1 1 w.length) =
      execute copyUnaryProg 0 (fun _ => (0 : ℤ)) (tapeOf w) [] (w.length + 1) := by
    simp only [runOn, bound, pow_one, one_mul]
    congr 1
    funext i j
    fin_cases i
    simp [tapeOf]; rfl
  rw [hrun]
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

private theorem not_oneWay_const_nil : ¬ oneWayFunction (fun _ => []) := by
  rintro ⟨_, hinv⟩
  let a : Randomised Bits := ⟨0, 0, fun x seed => copyUnaryFn (pack [x, seed])⟩
  have heff : efficient id a := ⟨copyUnaryFn, polytime_copyUnaryFn, fun _ _ _ => rfl⟩
  obtain ⟨m, hm⟩ := hinv a heff 1 (by decide)
  let n := max m 2
  have hcopy : copyUnaryFn (pack [pack [ones n, [], []], []]) = List.replicate n false := by
    unfold copyUnaryFn pack ones
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [dropWhile_true_replicate_false]
    simp only [List.tail_cons]
    rw [takeWhile_true_replicate_false, List.length_replicate]
  have hexp : ∀ x : Bits, expectation a (pack [ones n, [], []])
      (fun z => if z.length = n ∧ ([] : Bits) = [] then (1 : Rat) else 0) = 1 := by
    intro _
    unfold expectation draws
    have h0 : bound a.c a.d (pack [ones n, [], []]).length = 0 := by simp [a, bound]
    rw [h0]
    simp [average, a, hcopy]
  have hle := hm n (le_max_left m 2)
  dsimp only at hle
  have havg : (average n fun x =>
      expectation a (pack [ones n, [], []]) fun z => if z.length = n ∧ ([] : Bits) = [] then 1 else 0) = 1 := by
    have : (fun x : Bits => expectation a (pack [ones n, [], []])
        fun z => if z.length = n ∧ ([] : Bits) = [] then (1 : Rat) else 0) = fun _ => 1 := funext hexp
    rw [this, average_const]
  rw [havg] at hle
  have hlt : 1 / (n : Rat) ^ 1 < 1 := by
    have : (1 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 1 < n)
    rw [pow_one, div_lt_one (by linarith)]
    exact this
  linarith

private theorem negligibleRate_iff_mul_le_one (r : ℕ → Rat) :
    negligibleRate r ↔ ∀ d : ℕ, d ≥ 1 → ∃ m : ℕ, ∀ n ≥ m, (n : Rat) ^ d * r n ≤ 1 := by
  constructor
  · intro hn d hd
    obtain ⟨m, hm⟩ := hn d hd
    refine ⟨max m 1, fun n hge => ?_⟩
    have hn_pos : (0 : Rat) < (n : Rat) ^ d := by
      have : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hle := hm n (le_trans (le_max_left m 1) hge)
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)
    rwa [mul_one_div_cancel (ne_of_gt hn_pos)] at this
  · intro hm d hd
    obtain ⟨m, hm⟩ := hm d hd
    refine ⟨max m 1, fun n hge => ?_⟩
    have hn_pos : (0 : Rat) < (n : Rat) ^ d := by
      have : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hle := hm n (le_trans (le_max_left m 1) hge)
    exact (le_div_iff₀' hn_pos).mpr hle

theorem OMA.solution : OMA.R_tcs500_7229_key_agreement_from_one_way_functions_R1.H1 :=
  ⟨pack_inj, average_nonneg, average_le_one, not_oneWay_const_nil, negligibleRate_iff_mul_le_one⟩
