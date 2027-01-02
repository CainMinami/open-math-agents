import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The eight original states above 367 without 43 split after four checked transitions.
The four hypotheses cover disjoint groups of 23, 23, 19 and 22 roots.
Each group contains exactly 57 nodes in the archived forest. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

open private No43Via4773367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private theorem nilClosed :
    ∀ t ∈ ([] : List (Nat × Nat × List Nat × Nat × Nat)), No43Via4773367.Covers t := by
  intro t h
  exact (List.not_mem_nil h).elim

private theorem extend {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (hs : No43Via4773367.Covers s) (ht : ∀ t ∈ ss, No43Via4773367.Covers t) :
    ∀ t ∈ s :: ss, No43Via4773367.Covers t := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h'
  · exact hs
  · exact ht t h'

private theorem takeFirst {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (cover : ∀ t ∈ s :: ss, No43Via4773367.Covers t) : No43Via4773367.Covers s :=
  cover s (List.mem_cons.mpr (.inl rfl))

private theorem takeRest {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (cover : ∀ t ∈ s :: ss, No43Via4773367.Covers t) :
    ∀ t ∈ ss, No43Via4773367.Covers t :=
  fun t h ↦ cover t (List.mem_cons.mpr (.inr h))

def H1 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (13512670201579565949667450922066096102282625024,8435951808951680512673739146634015501506025541,[131071,12241,11743,8191,3967,127,73,47,11],131071,5)
  ∀ s ∈ ([walk [391711,524287,783421,4291583], walk [391711,524287,783421,4933631],
       walk [391711,524287,783421,3176447], walk [391711,524287,783421,2031103],
       walk [391711,524287,783421,1742947], walk [391711,524287,783421,3587657],
       walk [391711,524287,783421,1714477], walk [391711,524287,783421,3022853],
       walk [391711,524287,2792767], walk [391711,524287,2031103],
       walk [391711,524287,536447], walk [391711,524287,658751],
       walk [391711,524287,780287], walk [391711,775037], walk [391711,787907],
       walk [391711,780287], walk [524287], walk [787907], walk [563663],
       walk [780287], walk [407923], walk [770047],
       (284572397185486999379075289237474710126592,177668985973317040939871092205516431277621,[33791,11743,8191,6121,3967,127,73,47],33791,6)] : List (Nat × Nat × List Nat × Nat × Nat)),
    No43Via4773367.Covers s

def H2 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (13512670201579565949667450922066096102282625024,8435951808951680512673739146634015501506025541,[131071,12241,11743,8191,3967,127,73,47,11],131071,5)
  ∀ s ∈ ([walk [391711,524287,783421,1048573], walk [391711,524287,783421,4324847],
       walk [391711,524287,783421,4194271], walk [391711,524287,783421,3289087],
       walk [391711,524287,783421,905783], walk [391711,524287,783421,1155071],
       walk [391711,524287,783421,3145721], walk [391711,524287,3022853],
       walk [391711,524287,787907], walk [391711,524287,1155071],
       walk [391711,524287,786431], walk [391711,524287,794111], walk [391711,770047],
       walk [391711,786431], walk [391711,905783], walk [391711,616703],
       walk [794111], walk [616703], walk [786431], walk [288767], walk [195071],
       (13295951123507750508537639618968813568,8301654834343583578644172979022915697,[18541,8191,6121,3967,367,47,11],18541,5),
       (324590390539696108666757751786494591238144,202654426515035326239100692695605924972133,[38543,11743,8191,6121,3967,127,47],38543,6)] : List (Nat × Nat × List Nat × Nat × Nat)),
    No43Via4773367.Covers s

def H3 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (13512670201579565949667450922066096102282625024,8435951808951680512673739146634015501506025541,[131071,12241,11743,8191,3967,127,73,47,11],131071,5)
  ∀ s ∈ ([walk [391711,524287,783421,1048447], walk [391711,524287,783421,2792767],
       walk [391711,524287,783421,2066767], walk [391711,524287,1811567],
       walk [391711,524287,3100151], walk [391711,524287,1742947],
       walk [391711,524287,770047], walk [391711,524287,905783],
       walk [391711,524287,1048573], walk [391711,524287,616703],
       walk [391711,1048447], walk [391711,563663], walk [391711,536447],
       walk [905783], walk [658751], walk [301927], walk [149503],
       (42054309687111990817658578872168656817837047808,26254615969688156569885098106464339979254316033,[407923,12241,11743,8191,3967,47],407923,5),
       (12020996906185089500869646778793721856,7505562806110861956141107364616856471,[16763,8191,6121,3967,367,73,47],16763,6)] : List (Nat × Nat × List Nat × Nat × Nat)),
    No43Via4773367.Covers s

def H4 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (13512670201579565949667450922066096102282625024,8435951808951680512673739146634015501506025541,[131071,12241,11743,8191,3967,127,73,47,11],131071,5)
  ∀ s ∈ ([walk [391711,524287,783421,3100151], walk [391711,524287,783421,4235263],
       walk [391711,524287,783421,1811567], walk [391711,524287,783421,2635007],
       walk [391711,524287,2635007], walk [391711,524287,1048447],
       walk [391711,524287,1714477], walk [391711,524287,2066767],
       walk [391711,524287,775037], walk [391711,524287,563663],
       walk [391711,1155071], walk [391711,794111], walk [391711,783421],
       walk [391711,407923], walk [391711,658751], walk [262111], walk [536447],
       walk [775037], walk [196583], walk [146891],
       (236065738574324442666732910390177884536832,147383603498506998152926121914498863163061,[28031,11743,8191,6121,3967,127,47,11],28031,6),
       (17067750439096725143145987391365316608,10656797730015189728456391838289435117,[23801,8191,6121,367,127,73,47,11],23801,6)] : List (Nat × Nat × List Nat × Nat × Nat)),
    No43Via4773367.Covers s

section Assembly
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4

  -- Extract group 1 in its original order.
  unfold H1 at h1
  have b29 := takeFirst h1
  have rem1_1 := takeRest h1
  have b31 := takeFirst rem1_1
  have rem1_2 := takeRest rem1_1
  have b58 := takeFirst rem1_2
  have rem1_3 := takeRest rem1_2
  have b61 := takeFirst rem1_3
  have rem1_4 := takeRest rem1_3
  have b64 := takeFirst rem1_4
  have rem1_5 := takeRest rem1_4
  have b68 := takeFirst rem1_5
  have rem1_6 := takeRest rem1_5
  have b69 := takeFirst rem1_6
  have rem1_7 := takeRest rem1_6
  have b74 := takeFirst rem1_7
  have rem1_8 := takeRest rem1_7
  have b78 := takeFirst rem1_8
  have rem1_9 := takeRest rem1_8
  have b99 := takeFirst rem1_9
  have rem1_10 := takeRest rem1_9
  have b119 := takeFirst rem1_10
  have rem1_11 := takeRest rem1_10
  have b123 := takeFirst rem1_11
  have rem1_12 := takeRest rem1_11
  have b127 := takeFirst rem1_12
  have rem1_13 := takeRest rem1_12
  have b140 := takeFirst rem1_13
  have rem1_14 := takeRest rem1_13
  have b144 := takeFirst rem1_14
  have rem1_15 := takeRest rem1_14
  have b150 := takeFirst rem1_15
  have rem1_16 := takeRest rem1_15
  have b154 := takeFirst rem1_16
  have rem1_17 := takeRest rem1_16
  have b186 := takeFirst rem1_17
  have rem1_18 := takeRest rem1_17
  have b209 := takeFirst rem1_18
  have rem1_19 := takeRest rem1_18
  have b213 := takeFirst rem1_19
  have rem1_20 := takeRest rem1_19
  have b220 := takeFirst rem1_20
  have rem1_21 := takeRest rem1_20
  have b224 := takeFirst rem1_21
  have rem1_22 := takeRest rem1_21
  have b228 := takeFirst rem1_22

  -- Extract group 2 in its original order.
  unfold H2 at h2
  have b4 := takeFirst h2
  have rem2_1 := takeRest h2
  have b30 := takeFirst rem2_1
  have rem2_2 := takeRest rem2_1
  have b56 := takeFirst rem2_2
  have rem2_3 := takeRest rem2_2
  have b59 := takeFirst rem2_3
  have rem2_4 := takeRest rem2_3
  have b65 := takeFirst rem2_4
  have rem2_5 := takeRest rem2_4
  have b71 := takeFirst rem2_5
  have rem2_6 := takeRest rem2_5
  have b75 := takeFirst rem2_6
  have rem2_7 := takeRest rem2_6
  have b79 := takeFirst rem2_7
  have rem2_8 := takeRest rem2_7
  have b100 := takeFirst rem2_8
  have rem2_9 := takeRest rem2_8
  have b120 := takeFirst rem2_9
  have rem2_10 := takeRest rem2_9
  have b124 := takeFirst rem2_10
  have rem2_11 := takeRest rem2_10
  have b128 := takeFirst rem2_11
  have rem2_12 := takeRest rem2_11
  have b131 := takeFirst rem2_12
  have rem2_13 := takeRest rem2_12
  have b141 := takeFirst rem2_13
  have rem2_14 := takeRest rem2_13
  have b145 := takeFirst rem2_14
  have rem2_15 := takeRest rem2_14
  have b151 := takeFirst rem2_15
  have rem2_16 := takeRest rem2_15
  have b187 := takeFirst rem2_16
  have rem2_17 := takeRest rem2_16
  have b210 := takeFirst rem2_17
  have rem2_18 := takeRest rem2_17
  have b214 := takeFirst rem2_18
  have rem2_19 := takeRest rem2_18
  have b215 := takeFirst rem2_19
  have rem2_20 := takeRest rem2_19
  have b221 := takeFirst rem2_20
  have rem2_21 := takeRest rem2_20
  have b225 := takeFirst rem2_21
  have rem2_22 := takeRest rem2_21
  have b229 := takeFirst rem2_22

  -- Extract group 3 in its original order.
  unfold H3 at h3
  have b32 := takeFirst h3
  have rem3_1 := takeRest h3
  have b66 := takeFirst rem3_1
  have rem3_2 := takeRest rem3_1
  have b72 := takeFirst rem3_2
  have rem3_3 := takeRest rem3_2
  have b76 := takeFirst rem3_3
  have rem3_4 := takeRest rem3_3
  have b80 := takeFirst rem3_4
  have rem3_5 := takeRest rem3_4
  have b101 := takeFirst rem3_5
  have rem3_6 := takeRest rem3_5
  have b103 := takeFirst rem3_6
  have rem3_7 := takeRest rem3_6
  have b121 := takeFirst rem3_7
  have rem3_8 := takeRest rem3_7
  have b125 := takeFirst rem3_8
  have rem3_9 := takeRest rem3_8
  have b129 := takeFirst rem3_9
  have rem3_10 := takeRest rem3_9
  have b142 := takeFirst rem3_10
  have rem3_11 := takeRest rem3_10
  have b148 := takeFirst rem3_11
  have rem3_12 := takeRest rem3_11
  have b152 := takeFirst rem3_12
  have rem3_13 := takeRest rem3_12
  have b188 := takeFirst rem3_13
  have rem3_14 := takeRest rem3_13
  have b211 := takeFirst rem3_14
  have rem3_15 := takeRest rem3_14
  have b218 := takeFirst rem3_15
  have rem3_16 := takeRest rem3_15
  have b222 := takeFirst rem3_16
  have rem3_17 := takeRest rem3_16
  have b226 := takeFirst rem3_17
  have rem3_18 := takeRest rem3_17
  have b230 := takeFirst rem3_18

  -- Extract group 4 in its original order.
  unfold H4 at h4
  have b57 := takeFirst h4
  have rem4_1 := takeRest h4
  have b60 := takeFirst rem4_1
  have rem4_2 := takeRest rem4_1
  have b67 := takeFirst rem4_2
  have rem4_3 := takeRest rem4_2
  have b73 := takeFirst rem4_3
  have rem4_4 := takeRest rem4_3
  have b77 := takeFirst rem4_4
  have rem4_5 := takeRest rem4_4
  have b81 := takeFirst rem4_5
  have rem4_6 := takeRest rem4_5
  have b98 := takeFirst rem4_6
  have rem4_7 := takeRest rem4_6
  have b102 := takeFirst rem4_7
  have rem4_8 := takeRest rem4_7
  have b122 := takeFirst rem4_8
  have rem4_9 := takeRest rem4_8
  have b126 := takeFirst rem4_9
  have rem4_10 := takeRest rem4_9
  have b130 := takeFirst rem4_10
  have rem4_11 := takeRest rem4_10
  have b143 := takeFirst rem4_11
  have rem4_12 := takeRest rem4_11
  have b146 := takeFirst rem4_12
  have rem4_13 := takeRest rem4_12
  have b149 := takeFirst rem4_13
  have rem4_14 := takeRest rem4_13
  have b153 := takeFirst rem4_14
  have rem4_15 := takeRest rem4_14
  have b189 := takeFirst rem4_15
  have rem4_16 := takeRest rem4_15
  have b208 := takeFirst rem4_16
  have rem4_17 := takeRest rem4_16
  have b212 := takeFirst rem4_17
  have rem4_18 := takeRest rem4_17
  have b219 := takeFirst rem4_18
  have rem4_19 := takeRest rem4_18
  have b223 := takeFirst rem4_19
  have rem4_20 := takeRest rem4_19
  have b227 := takeFirst rem4_20
  have rem4_21 := takeRest rem4_20
  have b231 := takeFirst rem4_21

  -- Recover the transition with last prime 783421.
  have b3 : No43Via4773367.Covers (2174071056624742110242141863663667132745037259595530718746247168,1357263455442913494218437177609934807220793591386401816487863377,[783421,524287,131071,11743,8191,3967,127,73,47,11],783421,5) :=
    No43Via4773367.of_check
      (extend b4 (extend b29 (extend b30 (extend b31 (extend b32 (extend b56 (extend b57 (extend b58 (extend b59 (extend b60 (extend b61 (extend b64 (extend b65 (extend b66 (extend b67 (extend b68 (extend b69 (extend b71 (extend b72 (extend b73 (extend b74 (extend b75 nilClosed))))))))))))))))))))))
      (by decide +kernel)

  -- Recover the transition with last prime 524287.
  have b2 : No43Via4773367.Covers (2775095742300755033994631071968450123617969956926829625344,1732482860994169794042331233921397061376697320325089340837,[524287,391711,131071,11743,8191,3967,127,73,47,11],524287,5) :=
    No43Via4773367.of_check
      (extend b3 (extend b76 (extend b77 (extend b78 (extend b79 (extend b80 (extend b81 (extend b98 (extend b99 (extend b100 (extend b101 (extend b102 (extend b103 (extend b119 (extend b120 (extend b121 (extend b122 (extend b123 (extend b124 (extend b125 (extend b126 (extend b127 (extend b128 (extend b129 nilClosed))))))))))))))))))))))))
      (by decide +kernel)

  -- Recover the transition with last prime 391711.
  have b1 : No43Via4773367.Covers (5293075070001134937276136535584354636417331613401088,3304455119036271725299943034867156846110426770690651,[391711,131071,11743,8191,3967,127,73,47,11],391711,5) :=
    No43Via4773367.of_check
      (extend b2 (extend b130 (extend b131 (extend b140 (extend b141 (extend b142 (extend b143 (extend b144 (extend b145 (extend b146 (extend b148 (extend b149 (extend b150 (extend b151 (extend b152 (extend b153 nilClosed))))))))))))))))
      (by decide +kernel)

  -- Recover the transition with last prime 131071.
  have b0 : No43Via4773367.Covers (13512670201579565949667450922066096102282625024,8435951808951680512673739146634015501506025541,[131071,12241,11743,8191,3967,127,73,47,11],131071,5) :=
    No43Via4773367.of_check
      (extend b1 (extend b154 (extend b186 (extend b187 (extend b188 (extend b189 (extend b208 (extend b209 (extend b210 (extend b211 (extend b212 (extend b213 (extend b214 (extend b215 (extend b218 (extend b219 (extend b220 (extend b221 (extend b222 (extend b223 (extend b224 nilClosed)))))))))))))))))))))
      (by decide +kernel)

  intro p hp high residue far T allowed balance st member inv
  have cover := (extend b0 (extend b225 (extend b226 (extend b227 (extend b228 (extend b229 (extend b230 (extend b231 nilClosed))))))))
  exact cover st member p hp high residue far T allowed balance inv
end Assembly

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
