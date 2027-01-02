import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Credit: @Qwert-ly

/-! Certificate verification for the Erdos 1052 sharp-cover state 19423. -/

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

private theorem c0 : Covers (290107824578219336259103358976,181115014285718652866117397659,[48767,20983,19423,367,281],48767,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c1 : Covers (320946057899526116097669464064,200367792477060451550841752027,[53951,20983,19423,367,127],53951,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c2 : Covers (13073090415338446133322126984248184274944,8161538789050005980676827605230565197683,[155383,131071,107903,20983,367,127],155383,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c3 : Covers (641892115799052232195338928128,400739298838802874899269291931,[107903,20983,19423,367,127],107903,6) := by
  refine of_check (consCov c2 nilCov) ?_
  decide +kernel

private theorem c4 : Covers (5948733279573067098488832,3713884681971797585787877,[20983,19423,367,281,127],20983,5) := by
  refine of_check (consCov c3 (consCov c1 (consCov c0 nilCov))) ?_
  decide +kernel

private theorem c5 : Covers (10192146543139756119954885779497842651639163033967449595479828173122234065354752,6362906916953783571175060808695080039355072913147301515962939720335571696912577,[67631071,4194271,3300061,524287,155383,31231,127],67631071,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c6 : Covers (5955002039727121370338904818447571484672,3717691631399547380917881760813820601371,[155383,131071,33023,31231,367,281,127],155383,6) := by
  refine of_check (consCov c5 nilCov) ?_
  decide +kernel

private theorem c7 : Covers (8853928602155262658215936,5527728756739322804257789,[31231,19423,367,281,127,43],31231,5) := by
  refine of_check (consCov c6 nilCov) ?_
  decide +kernel

private theorem c8 : Covers (283489004935811432448,176994933135004412419,[19423,367,281,127,61,43],19423,5) := by
  refine of_check (consCov c7 (consCov c4 nilCov)) ?_
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := c8
