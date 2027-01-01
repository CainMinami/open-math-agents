import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/- The frontier is inferred from the proofs of its entries. -/
namespace FrontierG2H2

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
private theorem b0 : No43Via4773367.Covers (1986977622893087918539952978127818211686618082147950532898062336, 1240461094868270399610489773215097882045768508303685120478477501, [786271, 524287, 262111, 131071, 7933, 3061, 367, 127, 73, 47, 11], 786271, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (2527086838769647041405458897338094465638631519560598028288, 1577650828872323155261340903092060984120956398371153356131, [524287, 262111, 131071, 24571, 7933, 3061, 367, 127, 73, 47, 11], 524287, 6) := by
  refine No43Via4773367.of_check (addCase b0 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (2107921566678052007754346770794259583984642501103552660179614613635072, 1315965575740450928677036439687780927398145070484751323852129680554801, [786271, 745741, 524287, 131071, 8191, 7933, 3061, 73, 47, 11], 786271, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (2064426542694259228952855019836110155427391524421305246614392823349248, 1288811801150248471932661740382459279052844906007688573886561890394257, [770047, 745741, 524287, 131071, 24571, 8191, 7933, 3061, 73, 11], 770047, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (2680906310638115064194511277006251760185587813254894820341579776, 1673679400283681998543805430554835327003215266091145831211032431, [745741, 524287, 131071, 24571, 8191, 7933, 3061, 73, 47, 11], 745741, 6) := by
  refine No43Via4773367.of_check (addCase b2 (addCase b3 noCases)) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (2826609694342080783641456121278216305350432858955982980949999616, 1764641578967028671719855069907355137236849080960750882480820661, [786271, 524287, 372871, 131071, 8191, 7933, 3061, 73, 47, 11], 786271, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (3594951485417362927385759789587084756102764512733485334528, 2244317263344354137084866502652845058811591780646559370091, [524287, 372871, 131071, 24571, 8191, 7933, 3061, 73, 47, 11], 524287, 6) := by
  refine No43Via4773367.of_check (addCase b4 (addCase b5 noCases)) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (6856825800738073210498351649450463783460167909113856, 4280703628631558930671305034557112914895070411142293, [372871, 131071, 24571, 8191, 7933, 3061, 73, 47, 11], 372871, 6) := by
  refine No43Via4773367.of_check (addCase b6 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (9641248164027770729327382559127756324161547428429824, 6019018007150875603318215958475840327651095903533821, [524287, 131071, 24571, 8191, 7933, 3061, 367, 127, 73, 47, 11], 524287, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (4820035626925748904047887606311978274609816588517376, 3009135890976360572093797677783467803170699251309213, [262111, 131071, 24571, 7933, 3061, 367, 127, 73, 47, 11], 262111, 6) := by
  refine No43Via4773367.of_check (addCase b1 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (6418794544506495339609492372567485047266457468010496, 4007240794477109446188493322401567351864422875685233, [349051, 131071, 24571, 8191, 3061, 367, 127, 73, 47], 349051, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (20975205778301574684408275092134660830014734336, 13094829496366455926138915513198959103632092419, [149503, 24571, 8191, 7933, 3061, 367, 127, 47, 11], 149503, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No43Via4773367.Covers (18389221504264394243864789121871483467410178048, 11480387663914755855701583213918789379960014083, [131071, 24571, 8191, 7933, 3061, 367, 127, 73, 47, 11], 131071, 6) := by
  refine No43Via4773367.of_check (addCase b7 (addCase b8 (addCase b9 (addCase b10 noCases)))) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : No43Via4773367.Covers (105869165020951660590236526549412740071424, 66093730073616583060938946172557251813083, [18541, 8191, 7933, 6143, 3061, 367, 47, 11], 18541, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : No43Via4773367.Covers (5709695017848757447429431914001334272, 3564733837097059654869691288094345063, [8191, 7933, 6143, 3061, 367, 127, 73, 47, 11], 8191, 6) := by
  refine No43Via4773367.of_check (addCase b13 (addCase b11 (addCase b12 noCases))) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : No43Via4773367.Covers (148123629245214347545990420552500704472311627678098463343492144683852557713408, 92472856477484900712524054769318127544734097176676162635041854846164979762723, [16777183, 4194271, 745741, 16381, 9343, 6143, 3967, 3061, 47, 11], 16777183, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : No43Via4773367.Covers (2104983449748081034748176485314539000133029361115508100296605696, 1314131252654800406673660799089175758316451284890666795863597411, [745741, 524287, 131071, 16381, 9343, 6143, 3967, 3061, 47, 11], 745741, 6) := by
  refine No43Via4773367.of_check (addCase b15 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : No43Via4773367.Covers (14438776456538856029256496950434213223053918208, 9014113586619919016555324206812392729157397223, [131071, 16381, 9343, 6143, 3967, 3061, 367, 127, 47, 11], 131071, 6) := by
  refine No43Via4773367.of_check (addCase b16 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : No43Via4773367.Covers (93103242450932467685900581848924452175437240359508297732063232, 58123974445120527666239563100601076760183917449938822929643183, [524287, 131071, 126943, 64591, 24571, 9343, 8191, 3061, 127, 47], 524287, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : No43Via4773367.Covers (165231958803106682351338189218353453727744, 103157031232192945987860979968402264365183, [24571, 9343, 8191, 3967, 3061, 367, 127, 47, 11], 24571, 6) := by
  refine No43Via4773367.of_check (addCase b18 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : No43Via4773367.Covers (11789289612099614885781315051067539456, 7360885539579848002826221226556594791, [16381, 6143, 3967, 3061, 367, 127, 73, 47, 11], 16381, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : No43Via4773367.Covers (8451557636704790454072504209482186752, 5276776685873033093046109264602532973, [11743, 8191, 6143, 3967, 3061, 127, 73, 47, 11], 11743, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : No43Via4773367.Covers (87847776040898777331032653824, 54859611575984698594559420621, [6143, 3967, 3061, 367, 127, 73, 47, 11], 6143, 6) := by
  refine No43Via4773367.of_check (addCase b20 (addCase b21 (addCase b19 (addCase b17 (addCase b14 noCases))))) ?_
  decide +kernel

theorem doneCases : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact b22 p hp high residue far T allowed balance inv

end FrontierG2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := FrontierG2H2.doneCases
