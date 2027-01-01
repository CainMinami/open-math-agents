import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/- The frontier is inferred from the proofs of its entries. -/
namespace FrontierG1H2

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
private theorem b0 : No43Via4773367.Covers (5423179913281462565652500352426414477433697030501360080112320512, 3385664552455593450730638579751108722531629435166745003391747003, [38273023, 33554167, 770047, 524287, 8191, 3967, 761, 383, 367, 11], 38273023, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (141697188946487807330105411906475288637597515955398770688, 88460860602926334058604113392117176699933774114648456261, [33554167, 770047, 524287, 8191, 3967, 761, 383, 367, 73, 11], 33554167, 6) := by
  refine No43Via4773367.of_check (addCase b0 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (2784321805341829334227380471645365376237082509312, 1738238666966708950942081467521001828887321690819, [2031103, 1048447, 524287, 131071, 761, 383, 367, 73, 47, 11], 2031103, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (2874509472528462294380489008298116091169768210432, 1794542420099730654854920717794477231327521372489, [2096893, 524287, 131071, 3967, 761, 383, 367, 73, 47, 11], 2096893, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (2784656418548657970932407950298982261421093421056, 1738447564576256982771843679883579666613444043721, [2031103, 1048573, 131071, 8191, 761, 383, 367, 73, 47, 11], 2031103, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (1371006319001221981214358275252760204017664, 855913050483533815257938016872398724542007, [1048573, 131071, 8191, 3967, 761, 383, 367, 73, 47, 11], 1048573, 6) := by
  refine No43Via4773367.of_check (addCase b4 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (1006834685901284014471228698348268686409728, 628562128517226520078172331424269002384573, [770047, 524287, 131071, 8191, 3967, 761, 383, 367, 73, 11], 770047, 6) := by
  refine No43Via4773367.of_check (addCase b1 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (1307496007912862593593163930492993536, 816264628674907531719716239949339459, [524287, 131071, 8191, 3967, 761, 383, 367, 73, 47, 11], 524287, 6) := by
  refine No43Via4773367.of_check (addCase b5 (addCase b6 (addCase b2 (addCase b3 noCases)))) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (2493850723100400149523094044672, 1556904193075371946509671687357, [131071, 8191, 3967, 761, 383, 367, 73, 47, 11], 131071, 6) := by
  refine No43Via4773367.of_check (addCase b7 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (2415309037729318211220242694144, 1507870459381304338913850149981, [126943, 8191, 761, 383, 367, 73, 47, 11], 126943, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (8619948241127077273571501449150464, 5381444863473883995508705286459369, [16381, 11743, 9343, 761, 383, 47, 31, 11], 16381, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (4795002789459690258432, 2994284588044414359101, [8191, 761, 383, 367, 73, 47, 31, 11], 8191, 6) := by
  refine No43Via4773367.of_check (addCase b10 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No43Via4773367.Covers (585327488947716096, 365557879141059011, [761, 383, 367, 73, 47, 31, 11], 761, 6) := by
  refine No43Via4773367.of_check (addCase b11 (addCase b8 (addCase b9 noCases))) ?_
  decide +kernel

theorem doneCases : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact b12 p hp high residue far T allowed balance inv

end FrontierG1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := FrontierG1H2.doneCases
