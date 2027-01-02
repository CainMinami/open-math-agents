import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Credit: @Qwert-ly

/-! Certificate verification for the Erdos 1052 sharp-cover state 11743. -/

open private W281Red.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
open W281Red (of_check)

private abbrev Covers := W281Red.Covers
private abbrev S := ℕ × ℕ × List ℕ × ℕ × ℕ

private theorem nilCov : ∀ z ∈ ([] : List S), Covers z := by simp

private theorem consCov {x : S} {xs : List S} (h : Covers x)
    (hs : ∀ z ∈ xs, Covers z) : ∀ z ∈ x :: xs, Covers z := by
  intro z hz
  rcases List.mem_cons.mp hz with e | e
  · exact e.symm ▸ h
  · exact hs z e

private theorem c0 : Covers (146511072875629458236957719019913216,91466306374024278999378296356088053,[208807,131071,31231,11743,281,127],208807,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c1 : Covers (367869034595504087008821925354930176,229659903020100222520064216533182973,[524287,131071,31231,11743,607,281,127,43],524287,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c2 : Covers (701654500189788984315532541952,438042337536693113733631038979,[131071,31231,11743,607,281,127,43],131071,5) := by
  refine of_check (consCov c1 (consCov c0 nilCov)) ?_
  decide +kernel

private theorem c3 : Covers (5353199006574928164028416,3342023312072793476311549,[31231,11743,607,281,127,43],31231,5) := by
  refine of_check (consCov c2 nilCov) ?_
  decide +kernel

private theorem c4 : Covers (923134797069453623222345094343861332562005677705787891082321723392,576308576077337651387786197433659699221756832721355970622127083627,[9018487,4194271,524287,499711,52201,281,127],9018487,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c5 : Covers (24736651677703625197481820585769326237708189696,15442994606576935252050992583535825503120277421,[570991,524287,131071,70457,52201,61],570991,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c6 : Covers (82630612614234602078473736605925376,51586156052861749200306215259154013,[131071,70457,52201,281,127,61],131071,6) := by
  refine of_check (consCov c5 (consCov c4 nilCov)) ?_
  decide +kernel

private theorem c7 : Covers (171401095241256665088,107009807949562725379,[11743,607,281,127,61,43],11743,5) := by
  refine of_check (consCov c6 (consCov c3 nilCov)) ?_
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := c7
