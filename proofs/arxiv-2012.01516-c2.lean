import OMAStatements.S_arxiv_2012_01516_c2

open OMA.S_arxiv_2012_01516_c2

private theorem localExpr {n} {S : Finset (Fin n)} {L} (h : Expr S L)
    {a b : Fin n → ℝ} (e : ∀ i ∈ S, a i = b i) : L a = L b := by
  induction h with
  | var i => exact e i (by simp)
  | add S T L M _ _ _ ihL ihM =>
    exact congrArg₂ (· + ·) (ihL (fun i hi => e i (Finset.mem_union_left _ hi)))
      (ihM (fun i hi => e i (Finset.mem_union_right _ hi)))
  | mul S T L M _ _ _ ihL ihM =>
    exact congrArg₂ (· * ·) (ihL (fun i hi => e i (Finset.mem_union_left _ hi)))
      (ihM (fun i hi => e i (Finset.mem_union_right _ hi)))

private theorem monoExpr {n} {S : Finset (Fin n)} {L} (h : Expr S L)
    {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : a ≤ b) :
    0 ≤ L a ∧ L a ≤ L b := by
  induction h with
  | var i => exact ⟨ha i, hab i⟩
  | add S T L M _ _ _ ihL ihM => exact
      ⟨add_nonneg ihL.1 ihM.1, add_le_add ihL.2 ihM.2⟩
  | mul S T L M _ _ _ ihL ihM => exact
      ⟨mul_nonneg ihL.1 ihM.1, mul_le_mul ihL.2 ihM.2 ihM.1 (ihL.1.trans ihL.2)⟩

private def Ordered {n} (lo hi : Fin n → ℝ) (S : Finset (Fin n))
    (L : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ z, (∀ q, 0 ≤ z q) → z i = lo i → z j = lo j →
    L (Function.update z i (hi i)) ≤ L (Function.update z j (hi j))

private theorem combine {n} {lo hi : Fin n → ℝ} {S T L M}
    (hp : ∀ i, 0 ≤ hi i) (hd : Disjoint S T) (hL : Expr S L) (hM : Expr T M)
    {op : ℝ → ℝ → ℝ} (hm : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ c → a ≤ b → c ≤ d →
      op a c ≤ op b d)
    (eL : (∃ i, S = {i} ∧ L = (fun z => z i)) ∨ Ordered lo hi S L)
    (eM : (∃ i, T = {i} ∧ M = (fun z => z i)) ∨ Ordered lo hi T M) :
    Ordered lo hi (S ∪ T) (fun z => op (L z) (M z)) := by
  have pos (z : Fin n → ℝ) (hz : ∀ q, 0 ≤ z q) (i : Fin n) :
      ∀ q, 0 ≤ Function.update z i (hi i) q := by
    intro q
    by_cases e : q = i
    · subst q
      simpa using hp i
    · simpa [Function.update_of_ne e] using hz q
  have unchanged {U F} (hF : Expr U F) {z : Fin n → ℝ} {i : Fin n} (h : i ∉ U) :
      F (Function.update z i (hi i)) = F z := by
    apply localExpr hF
    intro q hq
    have hqi : q ≠ i := by intro e; subst q; exact h hq
    exact Function.update_of_ne hqi _ _
  rcases eL with ⟨i, rfl, rfl⟩ | ⟨i, hiS, j, hjS, hne, h⟩
  · rcases eM with ⟨j, rfl, rfl⟩ | ⟨j, hjT, k, hkT, hne, h⟩
    · have hij : i ≠ j := fun e => (Finset.disjoint_left.mp hd (by simp : i ∈ ({i} : Finset _))) (by simp [e])
      rcases le_total (op (hi i) (lo j)) (op (lo i) (hi j)) with h | h
      · refine ⟨i, by simp, j, by simp, hij, ?_⟩
        intro z _ zi zj
        simpa [Function.update_of_ne hij, Function.update_of_ne hij.symm, zi, zj] using h
      · refine ⟨j, by simp, i, by simp, hij.symm, ?_⟩
        intro z _ zj zi
        simpa [Function.update_of_ne hij, Function.update_of_ne hij.symm, zi, zj] using h
    · refine ⟨j, Finset.mem_union_right _ hjT, k, Finset.mem_union_right _ hkT, hne, ?_⟩
      intro z hz zj zk
      apply hm ((monoExpr hL (pos z hz j) le_rfl).1) ((monoExpr hM (pos z hz j) le_rfl).1) _ (h z hz zj zk)
      exact le_of_eq ((unchanged hL (z := z) (fun h => Finset.disjoint_left.mp hd h hjT)).trans
        (unchanged hL (z := z) (fun h => Finset.disjoint_left.mp hd h hkT)).symm)
  · refine ⟨i, Finset.mem_union_left _ hiS, j, Finset.mem_union_left _ hjS, hne, ?_⟩
    intro z hz zi zj
    apply hm ((monoExpr hL (pos z hz i) le_rfl).1) ((monoExpr hM (pos z hz i) le_rfl).1) (h z hz zi zj)
    exact le_of_eq ((unchanged hM (z := z) (Finset.disjoint_left.mp hd hiS)).trans
      (unchanged hM (z := z) (Finset.disjoint_left.mp hd hjS)).symm)

private theorem dichotomy {n} {lo hi : Fin n → ℝ} (hp : ∀ i, 0 ≤ hi i)
    {S L} (h : Expr S L) :
    (∃ i, S = {i} ∧ L = (fun z => z i)) ∨ Ordered lo hi S L := by
  induction h with
  | var i => exact Or.inl ⟨i, rfl, rfl⟩
  | add S T L M hd hL hM ihL ihM =>
    exact Or.inr (combine hp hd hL hM (op := (· + ·)) (fun _ _ => add_le_add) ihL ihM)
  | mul S T L M hd hL hM ihL ihM =>
    exact Or.inr (combine hp hd hL hM (op := (· * ·))
      (fun ha hc hab hcd => mul_le_mul hab hcd hc (ha.trans hab)) ihL ihM)

private theorem comparison (n k : ℕ) (f : Fin k → (Fin n → Bool) → Bool)
    (hn : 2 ≤ n) (h : AlgRealizable f) :
    ∃ i j, i ≠ j ∧ ∀ l x, x i = false → x j = false →
      f l (Function.update x i true) = true → f l (Function.update x j true) = true := by
  obtain ⟨lo, hi, hpos, S, L, he, t, ht⟩ := h
  have hp i := (hpos i).1.trans (hpos i).2.le
  have enc_up (x : Fin n → Bool) (i : Fin n) :
      enc lo hi (Function.update x i true) = Function.update (enc lo hi x) i (hi i) := by
    funext q
    by_cases e : q = i
    · subst q
      simp [enc]
    · simp [enc, Function.update_of_ne e]
  suffices ∃ i j, i ≠ j ∧ ∀ x, x i = false → x j = false →
      L (Function.update (enc lo hi x) i (hi i)) ≤ L (Function.update (enc lo hi x) j (hi j)) by
    obtain ⟨i, j, hne, h⟩ := this
    exact ⟨i, j, hne, fun l x xi xj hx => (ht _ _).2
      (((ht _ _).1 hx).trans_le (by simpa only [enc_up] using h x xi xj))⟩
  rcases dichotomy (lo := lo) hp he with ⟨j, _, rfl⟩ | ⟨i, _, j, _, hne, h⟩
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a, b] at this
    obtain ⟨i, hne⟩ : ∃ i, i ≠ j := by
      by_cases e : a = j
      · exact ⟨b, fun h => hab (e.trans h.symm)⟩
      · exact ⟨a, e⟩
    refine ⟨i, j, hne, fun x _ xj => ?_⟩
    simpa [Function.update_of_ne hne.symm, enc, xj] using (hpos j).2.le
  · refine ⟨i, j, hne, fun x xi xj => h _ ?_ (by simp [enc, xi]) (by simp [enc, xj])⟩
    intro q
    cases hq : x q <;> simp [enc, hq, hp, (hpos q).1]

private def score (w : Fin 7 → ℕ) (x : Fin 7 → Bool) :=
  ∑ i, if x i then w i else 0

private theorem sumCut (w : Fin 7 → ℕ) (m : ℕ) (hw : ∀ i, 0 < w i) :
    SumRealizable ![fun x => decide (m ≤ score w x)] := by
  refine ⟨fun _ => 0, fun i => w i, fun i => ⟨le_rfl, by change (0 : ℝ) < (w i : ℝ); exact_mod_cast hw i⟩,
    fun _ => (m : ℝ) - 1 / 2, ?_⟩
  intro l x
  have hl : l = 0 := Subsingleton.elim _ _
  subst l
  have he : (∑ i, enc (fun _ => 0) (fun i => (w i : ℝ)) x i) = (score w x : ℝ) := by
    simp only [score, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hx : x i <;> simp [enc, hx]
  change decide (m ≤ score w x) = true ↔ (m : ℝ) - 1 / 2 < ∑ i, enc (fun _ => 0) (fun i => (w i : ℝ)) x i
  rw [he]
  change decide (m ≤ score w x) = true ↔ (m : ℝ) - 1 / 2 < (score w x : ℝ)
  rw [decide_eq_true_eq]
  constructor
  · intro h
    have h' : (m : ℝ) ≤ (score w x : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    by_contra hn
    have h' : (score w x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show score w x + 1 ≤ m by omega)
    linarith

private theorem noBoolDown : ¬ true ≤ false := by decide

private theorem monoScore (w : Fin 7 → ℕ) (m : ℕ) :
    Monotone (fun x => decide (m ≤ score w x)) := by
  intro x y hxy
  have hs : score w x ≤ score w y := by
    apply Finset.sum_le_sum
    intro i _
    have h := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact (noBoolDown h).elim
  change decide (m ≤ score w x) ≤ decide (m ≤ score w y)
  by_cases hx : m ≤ score w x
  · simp [hx, hx.trans hs]
  · by_cases hy : m ≤ score w y <;> simp [hx, hy]

private theorem nested : ∀ x, fEx x = true → gEx x = true := by
  intro x
  have e : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5, x 6 = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private def witnesses (i j : Fin 7) : Fin 2 × ℕ :=
  ![![(0, 0), (0, 56), (0, 56), (0, 50), (0, 42), (0, 26), (0, 22)],
    ![(1, 40), (0, 0), (0, 97), (0, 52), (0, 44), (0, 28), (0, 25)],
    ![(1, 24), (1, 24), (0, 0), (0, 50), (0, 42), (0, 26), (0, 25)],
    ![(1, 20), (1, 20), (1, 34), (0, 0), (0, 70), (0, 69), (0, 22)],
    ![(1, 12), (1, 12), (1, 33), (1, 33), (0, 0), (0, 69), (0, 37)],
    ![(1, 10), (1, 12), (1, 10), (1, 17), (1, 10), (0, 0), (0, 22)],
    ![(1, 6), (1, 9), (1, 9), (1, 6), (1, 6), (1, 6), (0, 0)]] i j

private theorem opposed : ∀ i j : Fin 7, i ≠ j →
    ∃ l x, x i = false ∧ x j = false ∧
      (![fEx, gEx] : Fin 2 → _) l (Function.update x i true) = true ∧
      (![fEx, gEx] : Fin 2 → _) l (Function.update x j true) = false := by
  intro i j h
  refine ⟨(witnesses i j).1, fun q => (witnesses i j).2.testBit q.val, ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516_c2.main := by
  refine ⟨comparison, monoScore _ _, monoScore _ _, nested, ?_, ?_, ?_, ?_⟩
  · let R (x : Fin 7 → Bool) : ℝ := 1 + (if gEx x then 1 else 0) + (if fEx x then 1 else 0)
    refine ⟨R, ?_, ?_, ![5 / 2, 3 / 2], ?_⟩
    · intro x y hxy
      have hf := monoScore (fun i => 10 - (i : ℕ)) 28 hxy
      have hg := monoScore (fun i => 4 + (i : ℕ)) 21 hxy
      change fEx x ≤ fEx y at hf
      change gEx x ≤ gEx y at hg
      change R x ≤ R y
      dsimp only [R]
      cases hfx : fEx x <;> cases hfy : fEx y <;> cases hgx : gEx x <;>
        cases hgy : gEx y <;> norm_num [hfx, hfy, hgx, hgy] at * <;>
        first | exact noBoolDown hf | exact noBoolDown hg
    · intro x
      dsimp only [R]
      cases hf : fEx x <;> cases hg : gEx x <;> norm_num [R, hf, hg]
    · intro l x
      have h := nested x
      fin_cases l
      · change fEx x = true ↔ (5 : ℝ) / 2 < R x
        dsimp only [R]
        cases hf : fEx x <;> cases hg : gEx x <;> norm_num [R, hf, hg] at *
      · change gEx x = true ↔ (3 : ℝ) / 2 < R x
        dsimp only [R]
        cases hf : fEx x <;> cases hg : gEx x <;> norm_num [R, hf, hg] at *
  · exact sumCut _ _ (by decide)
  · exact sumCut _ _ (by decide)
  · intro h
    obtain ⟨i, j, hij, hc⟩ := comparison 7 2 _ (by decide) h
    obtain ⟨l, x, xi, xj, hf, hg⟩ := opposed i j hij
    simpa [hg] using hc l x xi xj hf
