import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

private abbrev MaskTriple := ℕ × ℕ × ℕ

private theorem maskTrans {a b c : ℕ} (hab : a &&& b = a) (hbc : b &&& c = b) :
    a &&& c = a := by
  calc
    a &&& c = (a &&& b) &&& c := congrArg (fun x => x &&& c) hab.symm
    _ = a := by rw [Nat.and_assoc, hbc, hab]

private theorem maskLeft (a b : ℕ) : (a &&& b) &&& a = a &&& b := by
  rw [Nat.and_comm (a &&& b), ← Nat.and_assoc, Nat.and_self]

private theorem maskMeet (q a b : ℕ) :
    q &&& (a &&& b) = q ↔ q &&& a = q ∧ q &&& b = q := by
  constructor
  · intro h
    exact ⟨maskTrans h (maskLeft a b), maskTrans h (by rw [Nat.and_assoc, Nat.and_self])⟩
  · rintro ⟨ha, hb⟩
    rw [← Nat.and_assoc, ha, hb]

private def coord {V : Finset ℕ} (f : V → ℚ) (q : ℕ) : ℚ :=
  ∑ s : V, if q &&& s.val = q then f s else 0

private def signedForm {A : Type} [AddCommGroup A] (B : List ℕ) (G : List MaskTriple)
    (N : List ℕ) (g : ℕ → A) : A :=
  (B.map g).sum + (G.map fun r => g r.1 - g r.2.1 - g r.2.2).sum - (N.map g).sum

private def indicatorInt (x q : ℕ) : ℤ := if q &&& x = q then 1 else 0

private def weightSum (B : List ℕ) (G : List MaskTriple) (N : List ℕ) (x : ℕ) : ℤ :=
  signedForm B G N (indicatorInt x)

-- Evaluate the same signed sum on integer matrices, on their entries and on
-- their quadratic forms. Both evaluations preserve addition and subtraction.
private theorem signedMap {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (B : List ℕ) (G : List MaskTriple) (N : List ℕ) (φ : A →+ C) (g : ℕ → A) :
    φ (signedForm B G N g) = signedForm B G N (fun q => φ (g q)) := by
  simp only [signedForm, map_sub, map_add, map_list_sum, List.map_map, Function.comp_def]

private def entryHom {ι : Type} (s t : ι) : (ι → ι → ℤ) →+ ℤ where
  toFun K := K s t
  map_zero' := rfl
  map_add' _ _ := rfl

private def quadHom {ι : Type} [Fintype ι] (f : ι → ℚ) : (ι → ι → ℤ) →+ ℚ where
  toFun K := ∑ s : ι, ∑ t : ι, (K s t : ℚ) * (f s * f t)
  map_zero' := by simp
  map_add' _ _ := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private def meetMatrix {V : Finset ℕ} (q : ℕ) (s t : V) : ℤ :=
  indicatorInt (s.val &&& t.val) q

private theorem columnSquare {V : Finset ℕ} (f : V → ℚ) (q : ℕ) :
    coord f q ^ 2 = quadHom f (meetMatrix q) := by
  change coord f q ^ 2 =
    ∑ s : V, ∑ t : V, (meetMatrix q s t : ℚ) * (f s * f t)
  rw [coord, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [meetMatrix, indicatorInt, maskMeet]
  by_cases hs : q &&& s.val = q <;> by_cases ht : q &&& t.val = q <;> simp [*]

private theorem expandSigned (B : List ℕ) (G : List MaskTriple) (N : List ℕ)
    {V : Finset ℕ} (f : V → ℚ) :
    signedForm B G N (fun q => coord f q ^ 2) =
      ∑ s : V, ∑ t : V, (weightSum B G N (s.val &&& t.val) : ℚ) * (f s * f t) := by
  have entries : signedForm B G N (meetMatrix (V := V)) =
      fun s t : V => weightSum B G N (s.val &&& t.val) := by
    funext s t
    exact signedMap B G N (entryHom s t) (meetMatrix (V := V))
  calc
    _ = signedForm B G N (fun q => quadHom f (meetMatrix q)) :=
      congrArg (signedForm B G N) (funext (columnSquare f))
    _ = quadHom f (signedForm B G N (meetMatrix (V := V))) :=
      (signedMap B G N (quadHom f) (meetMatrix (V := V))).symm
    _ = _ := congrArg (quadHom f) entries

private def meetsIn (V : Finset ℕ) (M : List ℕ) : Prop :=
  ∀ s ∈ V, ∀ t ∈ V, s ≠ t → s &&& t ∈ M ∧ s &&& t ≠ 0

private def diagSpec (M : List ℕ) (d : ℕ → ℤ) : Prop :=
  ∀ x : ℕ, x < 8192 → 0 ≤ d x ∧ (d x = 0 ↔ x ∈ M ∧ x ≠ 0)

private theorem diagonalize {M : List ℕ} {d : ℕ → ℤ} (hd : diagSpec M d)
    {V : Finset ℕ} (hb : ∀ s ∈ V, s < 8192) (hm : meetsIn V M) (f : V → ℚ) :
    (∑ s : V, ∑ t : V, (d (s.val &&& t.val) : ℚ) * (f s * f t)) =
      ∑ s : V, (d s.val : ℚ) * f s ^ 2 := by
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · rw [Nat.and_self, pow_two]
  · intro t _ hne
    have hst : s.val ≠ t.val := fun e => hne (Subtype.ext e.symm)
    have hlt : s.val &&& t.val < 8192 :=
      lt_of_le_of_lt Nat.and_le_left (hb s.val s.property)
    have hz := (hd _ hlt).2.mpr (hm _ s.property _ t.property hst)
    rw [hz, Int.cast_zero, zero_mul]

-- The two smaller masks are covered by the large mask in the inclusion
-- order on M. Test both implications in a single traversal of M.
private def checkTriple (M : List ℕ) (r : MaskTriple) : Bool :=
  decide (r.1 ∈ M ∧ r.2.1 ≠ 0 ∧ r.2.1 &&& r.1 = r.2.1 ∧ r.2.2 &&& r.1 = r.2.2) &&
  M.all fun x => decide (x &&& r.1 = x →
    (r.2.1 &&& x = r.2.1 → x = r.2.1 ∨ x = r.1) ∧
    (r.2.2 &&& x = r.2.2 → x = r.2.2 ∨ x = r.1))

private def hasTrace (V : Finset ℕ) (p q : ℕ) : Prop :=
  ∃ s ∈ V, p &&& s = q

private theorem missingTrace {V : Finset ℕ} (f : V → ℚ) {M : List ℕ} {p q : ℕ}
    (ht : ∀ s ∈ V, p &&& s ∈ M) (hqp : q &&& p = q)
    (hcov : ∀ x ∈ M, x &&& p = x → q &&& x = q → x = q ∨ x = p)
    (hmiss : ¬ hasTrace V p q) : coord f q = coord f p := by
  unfold coord
  apply Finset.sum_congr rfl
  intro s _
  have he : q &&& s.val = q ↔ p &&& s.val = p := by
    constructor
    · intro h
      have hx := (maskMeet q p s.val).mpr ⟨hqp, h⟩
      exact (hcov _ (ht _ s.property) (maskLeft p s.val) hx).resolve_left
        (fun e => hmiss ⟨s.val, s.property, e⟩)
    · exact maskTrans hqp
  simp only [he]

private theorem traceCases {V : Finset ℕ} {M : List ℕ}
    (hc : ∀ p ∈ M, ∀ q ∈ M, p &&& q ∈ M) (hm : meetsIn V M)
    (f : V → ℚ) (r : MaskTriple) (hr : checkTriple M r = true)
    (hw : (r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2], hasTrace V r.1 q) → coord f r.1 = 0) :
    coord f r.1 = 0 ∨ coord f r.2.1 = coord f r.1 ∨ coord f r.2.2 = coord f r.1 := by
  simp only [checkTriple, Bool.and_eq_true_iff, decide_eq_true_iff, List.all_eq_true] at hr
  obtain ⟨⟨hp, hn, hl, hu⟩, hcov⟩ := hr
  by_cases ht : hasTrace V r.1 r.1
  · have hall : ∀ s ∈ V, r.1 &&& s ∈ M := by
      obtain ⟨t, htv, he⟩ := ht
      intro s hs
      by_cases h : t = s
      · subst s
        rwa [he]
      · have hmem := hc _ hp _ (hm t htv s hs h).1
        rwa [← Nat.and_assoc, he] at hmem
    by_cases h₁ : hasTrace V r.1 r.2.1
    · by_cases h₂ : hasTrace V r.1 r.2.2
      · left
        apply hw
        refine ⟨hn, ?_⟩
        rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
        exact ⟨ht, h₁, h₂⟩
      · exact Or.inr (Or.inr (missingTrace f hall hu (fun x hx h => (hcov x hx h).2) h₂))
    · exact Or.inr (Or.inl (missingTrace f hall hl (fun x hx h => (hcov x hx h).1) h₁))
  · left
    unfold coord
    apply Finset.sum_eq_zero
    intro s _
    exact if_neg (fun e => ht ⟨s.val, s.property, e⟩)

private def groupTerm (v : ℕ → ℚ) (r : MaskTriple) : ℚ :=
  v r.1 ^ 2 - v r.2.1 ^ 2 - v r.2.2 ^ 2

private theorem groupEstimate (a b c : ℚ) (h : a = 0 ∨ b = a ∨ c = a) :
    a ^ 2 - b ^ 2 - c ^ 2 ≤ 0 ∧
    (a ^ 2 - b ^ 2 - c ^ 2 = 0 →
      (b = 0 ∨ c = 0) ∧ (a = 0 → b = 0 ∧ c = 0)) := by
  constructor
  · rcases h with e | e | e <;> rw [e] <;> linarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · intro he
    have both (ha : a = 0) : b = 0 ∧ c = 0 := by
      rw [ha] at he
      exact ⟨sq_eq_zero_iff.mp (by linarith only [he, sq_nonneg b, sq_nonneg c]),
        sq_eq_zero_iff.mp (by linarith only [he, sq_nonneg b, sq_nonneg c])⟩
    refine ⟨?_, both⟩
    rcases h with e | e | e
    · exact Or.inl (both e).1
    · rw [e] at he
      exact Or.inr (sq_eq_zero_iff.mp (by linarith only [he]))
    · rw [e] at he
      exact Or.inl (sq_eq_zero_iff.mp (by linarith only [he]))

private theorem listEstimate {α : Type} (l : List α) (u : α → ℚ)
    (h : ∀ a ∈ l, 0 ≤ u a) :
    0 ≤ (l.map u).sum ∧ ((l.map u).sum = 0 → ∀ a ∈ l, u a = 0) := by
  have hn : ∀ x ∈ l.map u, 0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha
  refine ⟨List.sum_nonneg hn, ?_⟩
  intro he a ha
  exact List.all_zero_of_le_zero_le_of_sum_eq_zero hn he (List.mem_map.mpr ⟨a, ha, rfl⟩)

-- The sum on the diagonal is nonnegative. Once the base vanishes, the
-- other side has only nonpositive contributions, so equality is termwise.
private theorem forceZeros (B : List ℕ) (G : List MaskTriple) (N : List ℕ)
    (v : ℕ → ℚ) (hb : ∀ q ∈ B, v q = 0) (hg : ∀ r ∈ G, groupTerm v r ≤ 0)
    (h : 0 ≤ signedForm B G N (fun q => v q ^ 2)) :
    signedForm B G N (fun q => v q ^ 2) = 0 ∧
    (∀ q ∈ N, v q = 0) ∧ (∀ r ∈ G, groupTerm v r = 0) := by
  let u := fun q => v q ^ 2
  have hB : (B.map u).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact sq_eq_zero_iff.mpr (hb q hq)
  have hN := listEstimate N u (fun q _ => sq_nonneg (v q))
  have hG := listEstimate G (fun r => -groupTerm v r) (fun r hr => neg_nonneg.mpr (hg r hr))
  have hflip : -(G.map (groupTerm v)).sum = (G.map fun r => -groupTerm v r).sum := by
    simp only [List.sum_neg, List.map_map, Function.comp_def]
  rw [← hflip] at hG
  change 0 ≤ (B.map u).sum + (G.map (groupTerm v)).sum - (N.map u).sum at h
  have hn : (N.map u).sum = 0 := by linarith only [h, hB, hG.1, hN.1]
  have hg' : -(G.map (groupTerm v)).sum = 0 := by linarith only [h, hB, hG.1, hn]
  refine ⟨?_, fun q hq => sq_eq_zero_iff.mp (hN.2 hn q hq),
    fun r hr => neg_eq_zero.mp (hG.2 hg' r hr)⟩
  change (B.map u).sum + (G.map (groupTerm v)).sum - (N.map u).sum = 0
  rw [hB, neg_eq_zero.mp hg', hn, zero_add, sub_zero]

private theorem signedKernel (B : List ℕ) (G : List MaskTriple) (N M : List ℕ)
    (hcheck : G.all (checkTriple M) = true)
    (hc : ∀ p ∈ M, ∀ q ∈ M, p &&& q ∈ M) (hd : diagSpec M (weightSum B G N))
    (V : Finset ℕ) (hb : ∀ s ∈ V, s < 8192) (hm : meetsIn V M)
    (f : V → ℚ) (hz : ∀ q ∈ B, coord f q = 0)
    (hw : ∀ r ∈ G, (r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2], hasTrace V r.1 q) →
      coord f r.1 = 0) :
    (∀ s : V, f s ≠ 0 → s.val ∈ M) ∧
    ((∀ q ∈ N, coord f q = 0) ∧
      ∀ r ∈ G, (coord f r.2.1 = 0 ∨ coord f r.2.2 = 0) ∧
        (coord f r.1 = 0 → coord f r.2.1 = 0 ∧ coord f r.2.2 = 0)) := by
  have eg (r : MaskTriple) (hr : r ∈ G) :=
    groupEstimate _ _ _ (traceCases hc hm f r (List.all_eq_true.mp hcheck r hr) (hw r hr))
  have he := (expandSigned B G N f).trans (diagonalize hd hb hm f)
  have nn (s : V) (_ : s ∈ Finset.univ) : 0 ≤ (weightSum B G N s.val : ℚ) * f s ^ 2 :=
    mul_nonneg (Int.cast_nonneg (hd s.val (hb _ s.property)).1) (sq_nonneg _)
  have hform : 0 ≤ signedForm B G N (fun q => coord f q ^ 2) := by
    rw [he]
    exact Finset.sum_nonneg nn
  obtain ⟨hzero, hn, hg⟩ :=
    forceZeros B G N (coord f) hz (fun r hr => (eg r hr).1) hform
  refine ⟨?_, hn, fun r hr => (eg r hr).2 (hg r hr)⟩
  intro s hs
  rw [he] at hzero
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg nn).mp hzero s (Finset.mem_univ s)
  have hcast := (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 hs)
  exact ((hd _ (hb s.val s.property)).2.mp (Int.cast_eq_zero.mp hcast)).1

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1.H2 := by
  delta OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1.H2
  intro G B N _F M _d
  exact signedKernel B G N M (by decide +kernel)
