import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Credit: @Qwert-ly

/-! Certificate verification for the Erdos 1052 sharp-cover state 15493. -/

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

private theorem c0 : Covers (473955225037672287725628162048,295889718196138442587541302001,[107903,19423,15493,367,43],107903,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c1 : Covers (147607478480743613330429025341284791877632,92150686180056633650571092638351229508361,[1650031,155383,131071,15493,43],1650031,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c2 : Covers (89457342936830081677463846362546176,55847851452522185128989147863495431,[155383,131071,15493,367,281,43],155383,5) := by
  refine of_check (consCov c1 nilCov) ?_
  decide +kernel

private theorem c3 : Covers (111302381167246859590052582566920192,69485706787497708786881994742063039,[193327,131071,19423,15493,367],193327,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c4 : Covers (575717853426543799087833022464,359420602334374964629265414257,[131071,19423,15493,367,281,43],131071,5) := by
  refine of_check (consCov c3 (consCov c2 nilCov)) ?_
  decide +kernel

private theorem c5 : Covers (69178436781165944122162921958313308454912,43187837434306429507316222067665455055689,[524287,193327,155383,15493,367],524287,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c6 : Covers (682505362982407239360533495808,426088543251536839796668583161,[155383,15493,367,281,43],155383,5) := by
  refine of_check (consCov c5 nilCov) ?_
  decide +kernel

private theorem c7 : Covers (4392378642475462334349312,2742182499060623361607567,[19423,15493,367,281,43],19423,5) := by
  refine of_check (consCov c6 (consCov c4 (consCov c0 nilCov))) ?_
  decide +kernel

private theorem c8 : Covers (226131519896800985088,141182232356516674129,[15493,607,367,281,43],15493,5) := by
  refine of_check (consCov c7 nilCov) ?_
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := c8
