import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/- The frontier is inferred from the proofs of its entries. -/
namespace FrontierG2H3

open private No43Via4773367.Covers No43Via4773367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private theorem noCases :
    ∀ s ∈ ([] : List (ℕ × ℕ × List ℕ × ℕ × ℕ)), No43Via4773367.Covers s := by
  simp

private theorem addCase {s : ℕ × ℕ × List ℕ × ℕ × ℕ} {rest : List (ℕ × ℕ × List ℕ × ℕ × ℕ)}
    (hs : No43Via4773367.Covers s) (hr : ∀ z ∈ rest, No43Via4773367.Covers z) :
    ∀ z ∈ s :: rest, No43Via4773367.Covers z := by
  intro z hz
  rcases List.mem_cons.mp hz with h | h
  · subst z
    exact hs
  · exact hr z h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b0 : No43Via4773367.Covers (558917772338075781958182584602436023057478044307088438762405888, 348930125252072785507979226301373563846643299394846401986827567, [524287, 391711, 262111, 131071, 6143, 5827, 367, 127, 73, 11], 524287, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (1426679328100356440236402656746762847694115292346954285056, 890672460298708285746029302834645069466922807708530943251, [524221, 131071, 12241, 6143, 5827, 367, 127, 73, 11], 524221, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (795098231318073926299869737691824581818031808299019809616560128, 496377201768966703439175471804767682871232926846472573662419287, [524287, 391711, 372871, 131071, 8191, 6143, 5827, 73, 11], 524287, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (1552304919129101642022946289667642060306639136751616, 969099277302779477642279179852926483619296905346863, [149503, 131071, 12241, 8191, 6143, 5827, 367, 127, 11], 149503, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (2721517464166624903640828993721672970028185181749248, 1699040023766137346168942684163063039189431189724431, [262111, 131071, 12241, 6143, 5827, 367, 127, 73, 11], 262111, 6) := by
  refine No43Via4773367.of_check (addCase b1 (addCase b0 noCases)) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (10383032688952146043068722506873676024097275904, 6482139337021862287996088238048243069498919121, [131071, 12241, 8191, 6143, 5827, 367, 127, 73, 11], 131071, 6) := by
  refine No43Via4773367.of_check (addCase b3 (addCase b4 (addCase b2 noCases))) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (79216252814881485313939838461865814392832, 49455175721722290117540022110522106869551, [12241, 8191, 6143, 5827, 367, 127, 73, 11], 12241, 6) := by
  refine No43Via4773367.of_check (addCase b5 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (75993765157488005516003060194098360090624, 47443193244031112887041293982833191811873, [11743, 8191, 6143, 6121, 5827, 127, 73, 11], 11743, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (113563924933834004336780940294940444852224, 70902121533649391024772094209241119192599, [12241, 8807, 8191, 5827, 127, 73, 11], 12241, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (106660560099807615934508170707563969435688972428834130622414848, 66587746842285199545298146292643846869946884239016668994749197, [786431, 524287, 131071, 16381, 12241, 9343, 5827, 367, 127, 11], 786431, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (135625915654255696531306165959121665237031265804079857664, 84670806265629406197489857714972892561390489742922988787, [524287, 131071, 16381, 12241, 9343, 5827, 367, 127, 11], 524287, 5) := by
  refine No43Via4773367.of_check (addCase b9 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (258685904797088044226276714246981935953199893577728, 161497054601066603210626732524309953444183223583501, [131071, 16381, 12241, 9343, 5827, 367, 127, 11], 131071, 5) := by
  refine No43Via4773367.of_check (addCase b10 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No43Via4773367.Covers (2949462041733682962755810086277252445030580224, 1841394055248032762517585397862754930322172431, [24481, 9343, 8191, 5827, 367, 127, 11], 24481, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : No43Via4773367.Covers (115573851177013008388921320711857922637824, 72157212189318360361977341637898504167073, [11743, 9343, 8191, 6121, 5827, 127, 11], 11743, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : No43Via4773367.Covers (120970923888532848485751532142995315036815341125632, 75522567342888302069201931942098422169602354658477, [48767, 16381, 12241, 11743, 5827, 73, 11], 48767, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : No43Via4773367.Covers (2480538957688091545393527151882285823425511424, 1548640829718627392892774456950364430241810131, [16381, 12241, 11743, 5827, 127, 73, 11], 16381, 5) := by
  refine No43Via4773367.of_check (addCase b14 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : No43Via4773367.Covers (12368776881101563397786956411799863296, 7723130920402264835917514892207910111, [11743, 8191, 6121, 5827, 127, 73, 11], 11743, 5) := by
  refine No43Via4773367.of_check (addCase b15 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : No43Via4773367.Covers (9841097681966366518130221450260381696, 6144700007606093873965540461372605311, [9343, 8191, 6121, 5827, 367, 127, 11], 9343, 5) := by
  refine No43Via4773367.of_check (addCase b13 (addCase b12 (addCase b11 noCases))) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : No43Via4773367.Covers (1053199666306332033190306233974784, 657679546998404567479989346181377, [8191, 6121, 5827, 367, 127, 73, 11], 8191, 5) := by
  refine No43Via4773367.of_check (addCase b16 (addCase b17 (addCase b8 noCases))) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : No43Via4773367.Covers (21000394052745781120598016, 13117619541309521553405607, [5827, 3061, 367, 127, 73, 11], 5827, 5) := by
  refine No43Via4773367.of_check (addCase b18 (addCase b6 (addCase b7 noCases))) ?_
  decide +kernel

theorem doneCases : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact b19 p hp high residue far T allowed balance inv

end FrontierG2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := FrontierG2H3.doneCases
