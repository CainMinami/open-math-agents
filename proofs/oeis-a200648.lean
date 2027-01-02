import OMAStatements.S_oeis_a200648

-- Problem: A200648: Length of Stolarsky representation of n.
-- Upstream: statements/oeis-a200648.lean (declaration OMA.S_oeis_a200648.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Conjecture author: Gus Wiseman (OEIS comment of Jul 21 2025). The proof below was found with
-- AI assistance (Claude Code); it does not port any earlier proof.
--
-- Proof sketch. cc k is row k of A384877 (anti-run lengths of the binary indices of k).
-- 1. cc (2k) = cc k, cc (2v+1) = 1 :: cc v for v = 0 or odd, and cc (4v+1) is cc v with its head
--    increased by 1 (v > 0). The first appearances are the k with dec (cc k) = 6k+2 (Pg).
-- 2. Cn x counts them below x, and Cn (4u+3) = Cn (2u+1) + Cn (u+1). So (a, q) =
--    (Cn v, Cn ((v+1)/2)) moves by A : v -> 2v+1 and B : v -> 4v+1 as in the relation T, whose
--    last argument is the number of binary ones of v, that is the sum of the row.
-- 3. The length of stol (a+1) is that level: induction along the derivation in T. At the two
--    extremes of the rounding error, swapping the last A and B keeps the level.

namespace OMA.P200648
open OMA.S_oeis_a200648
open Real goldenRatio

/-! ### Anti-run lengths by a head recursion -/

def arl : List ℕ → List ℕ
  | x :: y :: l => if y = x + 1 then 1 :: arl (y :: l) else (arl (y :: l)).modifyHead (· + 1)
  | l => l.map fun _ => 1

lemma loop_len (l : List ℕ) (x : ℕ) (g : List ℕ) (gs : List (List ℕ)) :
    (List.splitBy.loop (fun x y => y != x + 1) l x g gs).map List.length
      = gs.reverse.map List.length ++ (arl (x :: l)).modifyHead (· + g.length) := by
  induction l generalizing x g gs with
  | nil => simp [List.splitBy.loop, arl, Nat.add_comm]
  | cons y l ih =>
    rw [List.splitBy.loop, arl]
    by_cases h : y = x + 1
    · simp [h, ih, Nat.add_comm]
      cases arl ((x + 1) :: l) <;> rfl
    · simp [bne_iff_ne.2 h, h, ih, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

lemma arl_map (l : List ℕ) : arl (l.map (· + 1)) = arl l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l <;> simp_all [arl]
    split_ifs <;> simp_all

def cc (k : ℕ) : List ℕ := arl k.bitIndices

lemma arL_eq (k : ℕ) : antiRunLengths k = cc k := by
  rw [cc, ← arl_map, antiRunLengths]
  cases k.bitIndices.map (· + 1) with
  | nil => rfl
  | cons x l =>
    rw [List.splitBy, loop_len]
    cases arl (x :: l) <;> rfl

lemma sum_ar (k : ℕ) : (antiRunLengths k).sum = k.bitIndices.length := by
  simp [antiRunLengths, ← List.length_flatten]

lemma cc_two (k : ℕ) : cc (2 * k) = cc k := by simp [cc, arl_map]

lemma cc_A {v : ℕ} (hv : v = 0 ∨ v % 2 = 1) : cc (2 * v + 1) = 1 :: cc v := by
  obtain rfl | h := hv
  · simp [cc, arl]
  obtain ⟨j, rfl⟩ : ∃ j, v = 2 * j + 1 := ⟨v / 2, by omega⟩
  simp only [cc, Nat.bitIndices_two_mul_add_one]
  exact congrArg (1 :: ·) (arl_map (0 :: _))

lemma cc_B {v : ℕ} (hv : 0 < v) : cc (4 * v + 1) = (cc v).modifyHead (· + 1) := by
  rw [cc, cc, show 4 * v + 1 = 2 * (2 * v) + 1 by omega, Nat.bitIndices_two_mul_add_one,
    Nat.bitIndices_two_mul, ← arl_map v.bitIndices, ← arl_map (v.bitIndices.map _)]
  cases h : v.bitIndices
  · have := Nat.sum_map_two_pow_bitIndices v
    simp [h] at this
    omega
  · rfl

/-! ### First appearances -/

def dec (l : List ℕ) : ℕ := l.foldr (fun c a => 4 ^ c * (a / 2 + 1)) 2

def Pg (k : ℕ) : Prop := dec (cc k) = 6 * k + 2

instance : DecidablePred Pg := fun _ => Nat.decEq _ _

lemma P0 : Pg 0 := by simp [Pg, cc, arl, dec]

lemma PA {v : ℕ} (hv : v = 0 ∨ v % 2 = 1) (h : Pg v) : Pg (2 * v + 1) := by
  simp only [Pg, cc_A hv, dec, List.foldr_cons, pow_one] at h ⊢
  omega

lemma PB {v : ℕ} (hv : 0 < v) (h : Pg v) : Pg (4 * v + 1) := by
  simp only [Pg, cc_B hv] at h ⊢
  cases e : cc v <;> simp [dec, e, pow_succ] at h ⊢ <;> linarith

lemma P1 : Pg 1 := PA (.inl rfl) P0

lemma ex (k : ℕ) : ∃ m ≤ k, (m = 0 ∨ m % 2 = 1) ∧ cc m = cc k ∧ Pg m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, k = 2 * u ∨ k = 4 * u + 1 ∨ k = 4 * u + 3 :=
      ⟨if k % 2 = 0 then k / 2 else k / 4, by split_ifs <;> omega⟩
    · rcases u.eq_zero_or_pos with rfl | hu
      · exact ⟨0, le_rfl, .inl rfl, rfl, P0⟩
      obtain ⟨m, hm, ho, hc, hP⟩ := ih u (by omega)
      exact ⟨m, by omega, ho, by rw [hc, cc_two], hP⟩
    · rcases u.eq_zero_or_pos with rfl | hu
      · exact ⟨1, le_rfl, .inr rfl, rfl, P1⟩
      obtain ⟨m, hm, -, hc, hP⟩ := ih u (by omega)
      rcases m.eq_zero_or_pos with rfl | h0
      · exact ⟨0, by omega, .inl rfl, by rw [cc_B hu, ← hc]; simp [cc, arl], hP⟩
      exact ⟨4 * m + 1, by omega, by omega, by rw [cc_B h0, cc_B hu, hc], PB h0 hP⟩
    · obtain ⟨m, hm, ho, hc, hP⟩ := ih (2 * u + 1) (by omega)
      refine ⟨2 * m + 1, by omega, by omega, ?_, PA ho hP⟩
      rw [cc_A ho, hc, show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega, cc_A (v := 2 * u + 1) (by omega)]

lemma first_eq : (fun k => ∀ j < k, antiRunLengths j ≠ antiRunLengths k) = Pg := by
  funext k
  simp only [arL_eq]
  refine propext ⟨fun h => ?_, fun hk j hj e => ?_⟩
  · obtain ⟨m, hm, -, hc, hP⟩ := ex k
    rwa [← hm.eq_of_not_lt fun l => h m l hc]
  · obtain ⟨m, hm, -, hc, hP⟩ := ex j
    rw [Pg, ← e, ← hc, hP] at hk
    omega

lemma P2 {k : ℕ} (h : k % 2 = 0 ∧ 0 < k) : ¬ Pg k := by
  obtain ⟨u, rfl⟩ : ∃ u, k = 2 * u := ⟨k / 2, by omega⟩
  obtain ⟨m, hm, -, hc, hP⟩ := ex u
  rw [Pg, cc_two, ← hc, hP]
  omega

lemma P3 (u : ℕ) : Pg (4 * u + 3) ↔ Pg (2 * u + 1) := by
  obtain ⟨m, -, -, hc, hP⟩ := ex (2 * u + 1)
  rw [Pg, Pg, show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega, cc_A (by omega), ← hc]
  rw [Pg] at hP
  simp only [dec, List.foldr_cons, pow_one] at hP ⊢
  omega

lemma P5 (u : ℕ) : Pg (4 * u + 5) ↔ Pg (u + 1) := by
  rw [Pg, Pg, show 4 * u + 5 = 4 * (u + 1) + 1 by omega, cc_B (by omega)]
  cases cc (u + 1) <;> simp [dec, pow_succ', mul_assoc] <;> omega

/-! ### Counting first appearances -/

def Cn (x : ℕ) : ℕ := Nat.count Pg x

lemma Cs (x : ℕ) : Cn (x + 1) = Cn x + if Pg x then 1 else 0 := Nat.count_succ _ _

lemma Cn_A (u : ℕ) : Cn (4 * u + 3) = Cn (2 * u + 1) + Cn (u + 1) := by
  induction u with
  | zero => simp [Cn, Nat.count_succ, P0, P1, show ¬ Pg 2 from P2 (by omega)]
  | succ u ih =>
    rw [show 4 * (u + 1) + 3 = 4 * u + 3 + 1 + 1 + 1 + 1 by ring,
      show 2 * (u + 1) + 1 = 2 * u + 1 + 1 + 1 by ring, Cs (4 * u + 3 + 1 + 1 + 1),
      Cs (4 * u + 3 + 1 + 1), Cs (4 * u + 3 + 1), Cs (4 * u + 3), Cs (2 * u + 1 + 1),
      Cs (2 * u + 1), Cs (u + 1), ih]
    simp only [P3, show ¬ Pg (4 * u + 3 + 1) from P2 (by omega),
      show ¬ Pg (4 * u + 3 + 1 + 1 + 1) from P2 (by omega),
      show ¬ Pg (2 * u + 1 + 1) from P2 (by omega),
      show Pg (4 * u + 3 + 1 + 1) ↔ Pg (u + 1) from P5 u, if_false]
    omega

lemma Cn_B (t : ℕ) : Cn (8 * t + 5) = 2 * Cn (2 * t + 1) + Cn (t + 1) := by
  have h := Cn_A (2 * t + 1)
  rw [show 4 * (2 * t + 1) + 3 = 8 * t + 5 + 1 + 1 by ring,
    show 2 * (2 * t + 1) + 1 = 4 * t + 3 by ring, Cs (8 * t + 5 + 1), Cs (8 * t + 5),
    Cs (2 * t + 1), Cn_A] at h
  simp only [show ¬ Pg (8 * t + 5 + 1) from P2 (by omega),
    show Pg (8 * t + 5) ↔ Pg (2 * t + 1) by
      rw [← show 4 * (2 * t) + 5 = 8 * t + 5 by ring]; exact P5 _, if_false] at h
  omega

/-! ### The tree relation -/

inductive T : ℕ → ℕ → ℕ → Prop
  | base : T 1 1 1
  | A {a q l : ℕ} : T a q l → T (a + q) (a + 1) (l + 1)
  | B {a q l : ℕ} : T a q l → T (2 * a + q) (a + q) (l + 1)

lemma good_T (v : ℕ) : v % 2 = 1 → Pg v → T (Cn v) (Cn ((v + 1) / 2)) v.bitIndices.length := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv hP
    obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, v = 1 ∨ v = 4 * u + 3 ∨ v = 4 * u + 5 :=
      ⟨if v % 4 = 3 then v / 4 else v / 4 - 1, by split_ifs <;> omega⟩
    · simpa [Cn, Nat.count_succ, P0] using T.base
    · rw [P3] at hP
      have := ih (2 * u + 1) (by omega) (by omega) hP
      rw [show (2 * u + 1 + 1) / 2 = u + 1 by omega] at this
      rw [Cn_A, show (4 * u + 3 + 1) / 2 = 2 * u + 1 + 1 by omega, Cs (2 * u + 1), if_pos hP,
        show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega]
      simpa using T.A this
    · rw [P5] at hP
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' u
      swap
      · exact absurd hP (P2 (by omega))
      have := ih (2 * t + 1) (by omega) (by omega) hP
      rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega] at this
      rw [show 4 * (2 * t) + 5 = 8 * t + 5 by ring, show (8 * t + 5 + 1) / 2 = 4 * t + 3 by omega,
        Cn_B, Cn_A, show 8 * t + 5 = 2 * (2 * (2 * t + 1)) + 1 by ring]
      simpa using T.B this

/-! ### The Stolarsky length along the tree -/

lemma idA (a q : ℝ) : (a + 1) * φ - (a + q) - 1 = -(q * φ - a - 1) * (φ - 1) := by
  linear_combination q * goldenRatio_sq

lemma idB (a q : ℝ) : (a + q) * φ - (2 * a + q) - 1 = (q * φ - a - 1) * (2 - φ) - φ + 1 := by
  linear_combination q * goldenRatio_sq

lemma stepA (a q : ℝ) (h : -1 < q * φ - a - 1 ∧ q * φ - a - 1 < φ - 1) :
    φ - 2 < (a + 1) * φ - (a + q) - 1 ∧ (a + 1) * φ - (a + q) - 1 < φ - 1 := by
  have := one_lt_goldenRatio
  rw [idA]
  constructor <;> nlinarith [goldenRatio_sq]

lemma stepB (a q : ℝ) (h : -1 < q * φ - a - 1 ∧ q * φ - a - 1 < φ - 1) :
    -1 < (a + q) * φ - (2 * a + q) - 1 ∧ (a + q) * φ - (2 * a + q) - 1 < φ - 2 := by
  have := goldenRatio_lt_two
  rw [idB]
  constructor <;> nlinarith [goldenRatio_sq]

lemma T_bounds {a q l : ℕ} (h : T a q l) :
    1 ≤ a ∧ 1 ≤ q ∧ -1 < (q : ℝ) * φ - a - 1 ∧ (q : ℝ) * φ - a - 1 < φ - 1 := by
  have := one_lt_goldenRatio
  have := goldenRatio_lt_two
  induction h with
  | base =>
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> push_cast <;> linarith
  | @A a q l _ ih =>
    obtain ⟨ha, hq, h⟩ := ih
    have := stepA _ _ h
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith [this.1, this.2]
  | @B a q l _ ih =>
    obtain ⟨ha, hq, h⟩ := ih
    have := stepB _ _ h
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith [this.1, this.2]

lemma stats (a : ℕ) : ∀ q l, T a q l → (stol (a + 1)).length = l := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro q l h
    obtain ⟨ha, -, lo, hi⟩ := T_bounds h
    have h1 := goldenRatio_lt_two
    have h2 : 3 / 2 < φ := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
    have h3 : 0 < φ - 1 := by linarith
    have h4 : 0 < 2 - φ := by linarith
    have hp := goldenRatio_pos
    rw [stol, dif_neg (by omega)]
    push_cast
    obtain ⟨m, hm⟩ : ∃ m, round (((a : ℝ) + 1) / φ) = m := ⟨_, rfl⟩
    rw [hm]
    by_cases c : -(1 / 2) ≤ (q : ℝ) * φ - a - 1 ∧ (q : ℝ) * φ - a - 1 < 1 / 2
    · obtain ⟨c1, c2⟩ := c
      obtain rfl : m = q := by
        rw [← hm, round_eq_iff, Set.mem_Ico, le_div_iff₀ hp, div_lt_iff₀ hp]
        push_cast
        constructor <;> linarith
      split_ifs with e
      · refine (e ?_).elim
        rw [eq_comm, round_eq_iff]
        push_cast
        constructor <;> linarith
      rw [Int.toNat_natCast, List.length_append]
      cases h with
      | base => simp [stol]
      | @A x y l hx =>
        have := (T_bounds hx).2.1
        rw [ih x (by omega) _ _ hx]
        rfl
      | @B x y l hx =>
        have hy : 0 < (y : ℝ) * φ - x - 1 := by
          by_contra! h
          push_cast at c1
          rw [idB] at c1
          nlinarith
        cases hx with
        | base =>
          push_cast at hy
          linarith
        | @A u v l hu =>
          have := (T_bounds hu).1
          rw [show u + v + (u + 1) = 2 * u + v + 1 by omega, ih (2 * u + v) (by omega) _ _ (.B hu)]
          rfl
        | @B u v l hu =>
          have := (stepB _ _ (T_bounds hu).2.2).2
          push_cast at hy
          linarith
    split_ifs with e
    swap
    · refine (c ?_).elim
      have b := round_eq_iff.1 (not_not.1 e).symm
      rw [Set.mem_Ico] at b
      push_cast at b
      have h5 : (m : ℝ) < q + 1 := lt_of_mul_lt_mul_right (by linarith) hp.le
      have h6 : (q : ℝ) < m + 1 := lt_of_mul_lt_mul_right (by linarith) hp.le
      obtain rfl : m = q := by
        norm_cast at h5 h6
        omega
      push_cast at b
      constructor <;> linarith
    rw [List.length_append]
    have f : ((a : ℝ) + 1) / φ ^ 2 = a + 1 - q + (q * φ - a - 1) * (φ - 1) := by
      rw [div_eq_iff (by positivity), goldenRatio_sq]
      linear_combination ((a : ℝ) + 1 - q * (φ + 1)) * goldenRatio_sq
    rcases lt_or_ge ((q : ℝ) * φ - a - 1) (-(1 / 2)) with c1 | c1
    · cases h with
      | base =>
        push_cast at c1
        linarith
      | @A x y l hx =>
        have := (stepA _ _ (T_bounds hx).2.2).1
        push_cast at c1
        linarith
      | @B x y l hx =>
        have := T_bounds hx
        rw [Nat.floor_eq_on_Ico x, ih x (by omega) _ _ hx]
        · rfl
        rw [f]
        push_cast at c1 lo ⊢
        constructor <;> nlinarith
    have c2 : 1 / 2 ≤ (q : ℝ) * φ - a - 1 := le_of_not_gt fun h => c ⟨c1, h⟩
    cases h with
    | base =>
      push_cast at c2
      linarith
    | @B x y l hx =>
      have := (stepB _ _ (T_bounds hx).2.2).2
      push_cast at c2
      linarith
    | @A x y l hx =>
      have := T_bounds hx
      rw [Nat.floor_eq_on_Ico y]
      swap
      · rw [f]
        push_cast at c2 hi ⊢
        constructor <;> nlinarith
      have hy : (y : ℝ) * φ - x - 1 < -(1 / 2) := by
        by_contra! h
        push_cast at c2
        rw [idA] at c2
        nlinarith
      cases hx with
      | base =>
        push_cast at hy
        linarith
      | @A u v l hu =>
        have := (stepA _ _ (T_bounds hu).2.2).1
        push_cast at hy
        linarith
      | @B u v l hu =>
        have := (T_bounds hu).1
        rw [ih (u + v) (by omega) _ _ (.A hu)]
        rfl

end OMA.P200648

open OMA.P200648 OMA.S_oeis_a200648 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200648.main := by
  intro n hn
  have inf : {k | Pg k}.Infinite := Set.infinite_of_forall_exists_gt fun m => by
    suffices ∃ v, v % 2 = 1 ∧ Pg v ∧ m < v from
      let ⟨v, _, h, l⟩ := this
      ⟨v, h, l⟩
    induction m with
    | zero => exact ⟨1, rfl, P1, one_pos⟩
    | succ m ih =>
      obtain ⟨v, h, hv, hm⟩ := ih
      exact ⟨2 * v + 1, by omega, PA (.inr h) hv, by omega⟩
  have hv := Nat.nth_mem_of_infinite inf (n - 1)
  have hc : Cn (Nat.nth Pg (n - 1)) = n - 1 := Nat.count_nth_of_infinite inf _
  have ho : Nat.nth Pg (n - 1) % 2 = 1 := by
    by_contra h
    rcases (Nat.nth Pg (n - 1)).eq_zero_or_pos with e | e
    · rw [e] at hc
      simp [Cn] at hc
      omega
    · exact P2 ⟨by omega, e⟩ hv
  have := stats _ _ _ (good_T _ ho hv)
  rw [hc, Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  rw [a, if_neg (by omega), row, first_eq, sum_ar]
  exact this
