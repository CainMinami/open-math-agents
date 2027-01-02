import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

private def longL : List (ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(127,73,85,126,[73,85,341,585,4681]),(254,146,170,252,[146,170,682,1170]),
    (508,292,340,504,[292,340,341,1364,2340]),
    (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),
    (2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),
    (2047,1057,1365,2047,[1057,1365]),(4064,2336,2720,4032,[2336,2340,2720,2728,2730]),
    (4094,2114,2730,4094,[2114,2730]),(5461,4161,4369,5460,[4161,4369,4681]),
    (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),
    (8188,4228,5460,8188,[4228,5460,5461]),(511,0,0,510,[273,341,4369]),
    (1022,0,0,1020,[546,682]),(1023,0,0,1023,[585,4681]),
    (2044,0,0,2040,[1092,1364,1365]),(2046,0,0,2046,[1170]),
    (4088,0,0,4080,[2184,2728,2730]),(4092,0,0,4092,[2340]),
    (8176,0,0,8160,[4368,4369,5456,5460,5461]),(8184,0,0,8184,[4680,4681]),
    (8191,0,0,8191,[8191])]

private def longG : List (ℕ × ℕ × ℕ) :=
  (longL.filter fun r => r.2.1 != 0).map fun r => (r.1,r.2.1,r.2.2.1)

private def longB : List ℕ :=
  0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)

private def longN : List ℕ :=
  [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]

private def longF : List ℕ :=
  [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]

private def longTail : List ℕ := [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]

private def longM : List ℕ :=
  longB ++ longN ++ longG.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ longF ++ longTail

private def longSum (g : ℕ → ℚ) (q : ℕ) : ℚ :=
  ∑ t ∈ longM.toFinset with q &&& t = q, g t

private def longData (V : Finset ℕ) (g : ℕ → ℚ) : Prop :=
  (∀ t : ℕ, g t ≠ 0 → t ∈ V) ∧
  (∀ q ∈ longN, longSum g q = 0) ∧
  (∀ r ∈ longG, (longSum g r.2.1 = 0 ∨ longSum g r.2.2 = 0) ∧
    (longSum g r.1 = 0 → longSum g r.2.1 = 0 ∧ longSum g r.2.2 = 0)) ∧
  (∀ r ∈ longL, (r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V) →
    longSum g r.1 = 0)

-- For each eliminated mask we retain both the row and the column equation.
private def clearedRows (g : ℕ → ℚ) (d : List ℕ) : Prop :=
  ∀ t ∈ d, g t = 0 ∧ longSum g t = 0

private def zeroColumn (d : List ℕ) (q : ℕ) : Bool :=
  longN.contains q || longG.any fun r =>
    d.contains r.1 && (q == r.2.1 || q == r.2.2)

private theorem zeroColumn_sound {V : Finset ℕ} {g : ℕ → ℚ} {d : List ℕ} {q : ℕ}
    (h : longData V g) (hd : clearedRows g d) (hc : zeroColumn d q = true) :
    longSum g q = 0 := by
  unfold zeroColumn at hc
  rcases Bool.or_eq_true_iff.mp hc with hn | hg
  · exact h.2.1 q (List.contains_iff_mem.mp hn)
  obtain ⟨r, hr, ht⟩ := List.any_eq_true.mp hg
  obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp ht
  have hz := (h.2.2.1 r hr).2 (hd r.1 (List.contains_iff_mem.mp hp)).2
  rcases Bool.or_eq_true_iff.mp hq with hl | hr'
  · rw [beq_iff_eq.mp hl]
    exact hz.1
  · rw [beq_iff_eq.mp hr']
    exact hz.2

-- In column q the only possible contributions are p and members of c.
private def coversColumn (d : List ℕ) (p : ℕ) (c : List ℕ) (q : ℕ) : Bool :=
  (q &&& p == q) && longM.all fun t =>
    decide (q &&& t ≠ q) || (t == p || (d.contains t || c.contains t))

private theorem singleContribution {g : ℕ → ℚ} {d c : List ℕ} {p q : ℕ}
    (hd : clearedRows g d) (hp : p ∈ longM) (hc : coversColumn d p c q = true)
    (hz : ∀ t ∈ c, g t = 0) : longSum g q = g p := by
  unfold coversColumn at hc
  obtain ⟨hqp, hall⟩ := Bool.and_eq_true_iff.mp hc
  unfold longSum
  apply Finset.sum_eq_single_of_mem p
  · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, beq_iff_eq.mp hqp⟩
  intro t ht hne
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp ht
  have htest := List.all_eq_true.mp hall t (List.mem_toFinset.mp hm)
  rcases Bool.or_eq_true_iff.mp htest with h | h
  · have hmiss : q &&& t ≠ q := of_decide_eq_true h
    exact False.elim (hmiss he)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact False.elim (hne (beq_iff_eq.mp h))
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (hd t (List.contains_iff_mem.mp h)).1
  · exact hz t (List.contains_iff_mem.mp h)

-- A nonzero row p forces a member of c into V. The witness can be p itself,
-- a consequence of one zero column, or a consequence of either side of a pair.
private def forcesMember (d : List ℕ) (p : ℕ) (c : List ℕ) : Bool :=
  c.contains p ||
    ((c.any fun q => zeroColumn d q && coversColumn d p c q) ||
      longG.any fun r => (p == r.1) &&
        (coversColumn d p c r.2.1 && coversColumn d p c r.2.2))

private theorem forcesMember_sound {V : Finset ℕ} {g : ℕ → ℚ} {d c : List ℕ} {p : ℕ}
    (h : longData V g) (hd : clearedRows g d) (hp : p ∈ longM) (hn : g p ≠ 0)
    (hc : forcesMember d p c = true) : ∃ s ∈ c, s ∈ V := by
  unfold forcesMember at hc
  rcases Bool.or_eq_true_iff.mp hc with hs | ht
  · exact ⟨p, List.contains_iff_mem.mp hs, h.1 p hn⟩
  by_contra hm
  have hz (t : ℕ) (htc : t ∈ c) : g t = 0 := by
    by_contra hne
    exact hm ⟨t, htc, h.1 t hne⟩
  have hcontra (q : ℕ) (hq : longSum g q = 0) (hcov : coversColumn d p c q = true) :
      False := hn ((singleContribution hd hp hcov hz).symm.trans hq)
  rcases Bool.or_eq_true_iff.mp ht with hq | hg
  · obtain ⟨q, _, htest⟩ := List.any_eq_true.mp hq
    obtain ⟨hzero, hcov⟩ := Bool.and_eq_true_iff.mp htest
    exact hcontra q (zeroColumn_sound h hd hzero) hcov
  obtain ⟨r, hr, htest⟩ := List.any_eq_true.mp hg
  obtain ⟨_, hcov⟩ := Bool.and_eq_true_iff.mp htest
  obtain ⟨hl, hr'⟩ := Bool.and_eq_true_iff.mp hcov
  rcases (h.2.2.1 r hr).1 with hz₁ | hz₂
  · exact hcontra r.2.1 hz₁ hl
  · exact hcontra r.2.2 hz₂ hr'

private def canClear (d : List ℕ) (p : ℕ) : Bool :=
  longM.contains p && (coversColumn d p [] p &&
    (zeroColumn d p || longL.any fun r =>
      (p == r.1) && (forcesMember d p [r.2.2.2.1] && forcesMember d p r.2.2.2.2)))

private theorem clearNext {V : Finset ℕ} {g : ℕ → ℚ} {d : List ℕ}
    (h : longData V g) (hd : clearedRows g d) (p : ℕ) (hc : canClear d p = true) :
    clearedRows g (p :: d) := by
  unfold canClear at hc
  obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.mp hc
  have hp := List.contains_iff_mem.mp hm
  obtain ⟨hcov, hcase⟩ := Bool.and_eq_true_iff.mp ht
  have he : longSum g p = g p := singleContribution hd hp hcov (by simp)
  have hv : longSum g p = 0 := by
    rcases Bool.or_eq_true_iff.mp hcase with hz | hw
    · exact zeroColumn_sound h hd hz
    by_contra hn
    have hgp : g p ≠ 0 := fun e => hn (he.trans e)
    obtain ⟨r, hr, htest⟩ := List.any_eq_true.mp hw
    obtain ⟨heq, hboth⟩ := Bool.and_eq_true_iff.mp htest
    obtain ⟨hu, hc'⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨s, hs, hsV⟩ := forcesMember_sound h hd hp hgp hu
    rw [List.mem_singleton.mp hs] at hsV
    have hpV := h.1 p hgp
    rw [beq_iff_eq.mp heq] at hpV hn
    exact hn (h.2.2.2 r hr ⟨hpV, hsV, forcesMember_sound h hd hp hgp hc'⟩)
  intro t ht'
  rcases List.mem_cons.mp ht' with rfl | htd
  · exact ⟨he.symm.trans hv, hv⟩
  · exact hd t htd

-- Remove the full mask and the two twelve-term intervals.
private def stage1 : List ℕ := 4095 :: 8190 :: 8191 :: []

private theorem clearStage1 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage1 := by
  have h0 : clearedRows g [] := by simp [clearedRows]
  have h1 := clearNext h h0 8191 (by decide +kernel)
  have h2 := clearNext h h1 8190 (by decide +kernel)
  exact clearNext h h2 4095 (by decide +kernel)

-- Clear 8188 before 5461 to make the column at 5460 available.
private def stage2 : List ℕ := 2047 :: 4094 :: 5461 :: 8188 :: stage1

private theorem clearStage2 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage2 := by
  have h0 := clearStage1 h
  have h1 := clearNext h h0 8188 (by decide +kernel)
  have h2 := clearNext h h1 5461 (by decide +kernel)
  have h3 := clearNext h h2 4094 (by decide +kernel)
  exact clearNext h h3 2047 (by decide +kernel)

-- The length-ten intervals each have a zero column among their witnesses.
private def stage3 : List ℕ := 1023 :: 2046 :: 4092 :: 8184 :: stage2

private theorem clearStage3 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage3 := by
  have h0 := clearStage2 h
  have h1 := clearNext h h0 8184 (by decide +kernel)
  have h2 := clearNext h h1 4092 (by decide +kernel)
  have h3 := clearNext h h2 2046 (by decide +kernel)
  exact clearNext h h3 1023 (by decide +kernel)

-- Remove the three remaining long progressions of step two.
private def stage4 : List ℕ := 5460 :: 2730 :: 1365 :: stage3

private theorem clearStage4 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage4 := by
  have h0 := clearStage3 h
  have h1 := clearNext h h0 1365 (by decide +kernel)
  have h2 := clearNext h h1 2730 (by decide +kernel)
  exact clearNext h h2 5460 (by decide +kernel)

-- Clear the length-nine intervals using their right windows.
private def stage5 : List ℕ := 511 :: 1022 :: 2044 :: 4088 :: 8176 :: stage4

private theorem clearStage5 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage5 := by
  have h0 := clearStage4 h
  have h1 := clearNext h h0 8176 (by decide +kernel)
  have h2 := clearNext h h1 4088 (by decide +kernel)
  have h3 := clearNext h h2 2044 (by decide +kernel)
  have h4 := clearNext h h3 1022 (by decide +kernel)
  exact clearNext h h4 511 (by decide +kernel)

-- The eight-term intervals now have no surviving strict supersets.
private def stage6 : List ℕ := 255 :: 510 :: 1020 :: 2040 :: 4080 :: 8160 :: stage5

private theorem clearStage6 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage6 := by
  have h0 := clearStage5 h
  have h1 := clearNext h h0 8160 (by decide +kernel)
  have h2 := clearNext h h1 4080 (by decide +kernel)
  have h3 := clearNext h h2 2040 (by decide +kernel)
  have h4 := clearNext h h3 1020 (by decide +kernel)
  have h5 := clearNext h h4 510 (by decide +kernel)
  exact clearNext h h5 255 (by decide +kernel)

-- Use the paired alternatives for the seven-term intervals.
private def stage7 : List ℕ := 127 :: 254 :: 508 :: 1016 :: 2032 :: 4064 :: 8128 :: stage6

private theorem clearStage7 {V : Finset ℕ} {g : ℕ → ℚ} (h : longData V g) :
    clearedRows g stage7 := by
  have h0 := clearStage6 h
  have h1 := clearNext h h0 8128 (by decide +kernel)
  have h2 := clearNext h h1 4064 (by decide +kernel)
  have h3 := clearNext h h2 2032 (by decide +kernel)
  have h4 := clearNext h h3 1016 (by decide +kernel)
  have h5 := clearNext h h4 508 (by decide +kernel)
  have h6 := clearNext h h5 254 (by decide +kernel)
  exact clearNext h h6 127 (by decide +kernel)

private theorem longResult (V : Finset ℕ) (g : ℕ → ℚ)
    (hs : ∀ t : ℕ, g t ≠ 0 → t ∈ V)
    (hb : ∀ q ∈ longB, longSum g q = 0)
    (hn : (∀ q ∈ longN, longSum g q = 0) ∧
      ∀ r ∈ longG, (longSum g r.2.1 = 0 ∨ longSum g r.2.2 = 0) ∧
        (longSum g r.1 = 0 → longSum g r.2.1 = 0 ∧ longSum g r.2.2 = 0))
    (he : ∀ r ∈ longL, (r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V) →
      longSum g r.1 = 0) : ∀ q ∈ longM, q ∉ longF → longSum g q = 0 := by
  have hd := clearStage7 (V := V) (g := g) ⟨hs, hn.1, hn.2, he⟩
  have hg : (longG.all fun r => stage7.contains r.1) = true := by decide +kernel
  have ht : (longTail.all fun q => stage7.contains q) = true := by decide +kernel
  intro q hq hf
  unfold longM at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact hb q hq
        · exact hn.1 q hq
      · obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
        have hp := (hd r.1 (List.contains_iff_mem.mp (List.all_eq_true.mp hg r hr))).2
        have hz := (hn.2 r hr).2 hp
        rcases List.mem_cons.mp hqr with rfl | hqr
        · exact hp
        rcases List.mem_cons.mp hqr with rfl | hqr
        · exact hz.1
        rw [List.mem_singleton.mp hqr]
        exact hz.2
    · exact False.elim (hf hq)
  · exact (hd q (List.contains_iff_mem.mp (List.all_eq_true.mp ht q hq))).2

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1.H3 := by
  exact longResult
