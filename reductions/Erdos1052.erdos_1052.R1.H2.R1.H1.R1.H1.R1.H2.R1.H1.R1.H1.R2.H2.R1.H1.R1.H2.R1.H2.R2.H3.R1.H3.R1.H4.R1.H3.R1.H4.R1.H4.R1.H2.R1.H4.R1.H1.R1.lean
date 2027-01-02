import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-! The single state through 751 in the window through 383 without 37 has 48 successors.
The four hypotheses cover disjoint groups of 6, 7, 18 and 17 roots.
Their subtrees contain respectively 66, 66, 66 and 65 nodes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1

open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

private theorem nilClosed :
    ∀ t ∈ ([] : List (Nat × Nat × List Nat × Nat × Nat)), No37Window383.Covers t := by
  intro t h
  exact (List.not_mem_nil h).elim

private theorem extend {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (hs : No37Window383.Covers s) (ht : ∀ t ∈ ss, No37Window383.Covers t) :
    ∀ t ∈ s :: ss, No37Window383.Covers t := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h'
  · exact hs
  · exact ht t h'

private theorem takeFirst {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (cover : ∀ t ∈ s :: ss, No37Window383.Covers t) : No37Window383.Covers s :=
  cover s (List.mem_cons.mpr (.inl rfl))

private theorem takeRest {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (cover : ∀ t ∈ s :: ss, No37Window383.Covers t) :
    ∀ t ∈ ss, No37Window383.Covers t :=
  fun t h ↦ cover t (List.mem_cons.mpr (.inr h))

def H1 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (1532017720701222912,958404796695334349,[751,487,383,127,43,23,19],751,5)
  ∀ s ∈ ([walk [1471,1531,3061,6121,8191,12241], walk [1471,1531,3061,6121,9011],
       walk [1471,1531,3061,6121,8191,48767], walk [1471,1531,3061,4127],
       walk [1471,1531,2063], walk [1471,1531,4127]] : List (Nat × Nat × List Nat × Nat × Nat)),
    No37Window383.Covers s

def H2 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (1532017720701222912,958404796695334349,[751,487,383,127,43,23,19],751,5)
  ∀ s ∈ ([walk [1531], walk [2297], walk [1471,1531,8191], walk [1471,1531,3061,6121,14591],
       walk [1471,1531,3061,6121,8191,28537], walk [1471,1531,3061,6121,12241],
       walk [1747]] : List (Nat × Nat × List Nat × Nat × Nat)),
    No37Window383.Covers s

def H3 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (1532017720701222912,958404796695334349,[751,487,383,127,43,23,19],751,5)
  ∀ s ∈ ([walk [1471,1531,3061,6121,8191,55897], walk [1471,1531,3061,9011],
       walk [1471,1531,5843], walk [1471,1823], walk [1471,2297], walk [2063],
       walk [1471,1523], walk [1471,1531,3061,6121,8191,9803],
       walk [1471,1531,3061,6121,8191,33023], walk [1471,1531,3061,6143], walk [1523],
       walk [1471,1531,3061,6007], walk [761], walk [1471,1531,3061,6121,8191,9011],
       walk [1471,1531,6007], walk [1471,1531,3061,6121,8191,15583],
       walk [1471,1531,3061,8191], walk [1471,1531,3061,6121,15583]] : List (Nat × Nat × List Nat × Nat × Nat)),
    No37Window383.Covers s

def H4 : Prop :=
  let step := fun (s : Nat × Nat × List Nat × Nat × Nat) (r : Nat) ↦
    (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
      r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))
  let walk := fun (xs : List Nat) ↦ xs.foldl step
    (1532017720701222912,958404796695334349,[751,487,383,127,43,23,19],751,5)
  ∀ s ∈ ([walk [1471,1531,3061,9803], walk [1471,1531,6143], walk [1471,2063], walk [1823],
       walk [2207], walk [1471,1531,3061,6121,8191,16381], walk [1471,1531,3061,5843],
       walk [1471,1531,3061,6121,8191,46751], walk [1471,1531,3061,5503], walk [1103],
       walk [1471,1531,1823], walk [1471,1531,3061,6121,8191,14591],
       walk [1471,1531,5503], walk [1471,1531,3061,6121,6143], walk [1031],
       walk [911], walk [1471,1531,3061,6121,9803]] : List (Nat × Nat × List Nat × Nat × Nat)),
    No37Window383.Covers s

section Assembly
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4

  -- Extract group 1 in its original order.
  unfold H1 at h1
  have b73 := takeFirst h1
  have rem1_1 := takeRest h1
  have b140 := takeFirst rem1_1
  have rem1_2 := takeRest rem1_1
  have b144 := takeFirst rem1_2
  have rem1_3 := takeRest rem1_2
  have b201 := takeFirst rem1_3
  have rem1_4 := takeRest rem1_3
  have b257 := takeFirst rem1_4
  have rem1_5 := takeRest rem1_4
  have b261 := takeFirst rem1_5

  -- Extract group 2 in its original order.
  unfold H2 at h2
  have b1 := takeFirst h2
  have rem2_1 := takeRest h2
  have b72 := takeFirst rem2_1
  have rem2_2 := takeRest rem2_1
  have b141 := takeFirst rem2_2
  have rem2_3 := takeRest rem2_2
  have b145 := takeFirst rem2_3
  have rem2_4 := takeRest rem2_3
  have b202 := takeFirst rem2_4
  have rem2_5 := takeRest rem2_4
  have b258 := takeFirst rem2_5
  have rem2_6 := takeRest rem2_5
  have b262 := takeFirst rem2_6

  -- Extract group 3 in its original order.
  unfold H3 at h3
  have b61 := takeFirst h3
  have rem3_1 := takeRest h3
  have b62 := takeFirst rem3_1
  have rem3_2 := takeRest rem3_1
  have b64 := takeFirst rem3_2
  have rem3_3 := takeRest rem3_2
  have b66 := takeFirst rem3_3
  have rem3_4 := takeRest rem3_3
  have b68 := takeFirst rem3_4
  have rem3_5 := takeRest rem3_4
  have b70 := takeFirst rem3_5
  have rem3_6 := takeRest rem3_5
  have b134 := takeFirst rem3_6
  have rem3_7 := takeRest rem3_6
  have b138 := takeFirst rem3_7
  have rem3_8 := takeRest rem3_7
  have b142 := takeFirst rem3_8
  have rem3_9 := takeRest rem3_8
  have b146 := takeFirst rem3_9
  have rem3_10 := takeRest rem3_9
  have b169 := takeFirst rem3_10
  have rem3_11 := takeRest rem3_10
  have b188 := takeFirst rem3_11
  have rem3_12 := takeRest rem3_11
  have b195 := takeFirst rem3_12
  have rem3_13 := takeRest rem3_12
  have b199 := takeFirst rem3_13
  have rem3_14 := takeRest rem3_13
  have b203 := takeFirst rem3_14
  have rem3_15 := takeRest rem3_14
  have b240 := takeFirst rem3_15
  have rem3_16 := takeRest rem3_15
  have b259 := takeFirst rem3_16
  have rem3_17 := takeRest rem3_16
  have b263 := takeFirst rem3_17

  -- Extract group 4 in its original order.
  unfold H4 at h4
  have b63 := takeFirst h4
  have rem4_1 := takeRest h4
  have b65 := takeFirst rem4_1
  have rem4_2 := takeRest rem4_1
  have b67 := takeFirst rem4_2
  have rem4_3 := takeRest rem4_2
  have b69 := takeFirst rem4_3
  have rem4_4 := takeRest rem4_3
  have b71 := takeFirst rem4_4
  have rem4_5 := takeRest rem4_4
  have b136 := takeFirst rem4_5
  have rem4_6 := takeRest rem4_5
  have b139 := takeFirst rem4_6
  have rem4_7 := takeRest rem4_6
  have b143 := takeFirst rem4_7
  have rem4_8 := takeRest rem4_7
  have b180 := takeFirst rem4_8
  have rem4_9 := takeRest rem4_8
  have b197 := takeFirst rem4_9
  have rem4_10 := takeRest rem4_9
  have b200 := takeFirst rem4_10
  have rem4_11 := takeRest rem4_10
  have b204 := takeFirst rem4_11
  have rem4_12 := takeRest rem4_11
  have b205 := takeFirst rem4_12
  have rem4_13 := takeRest rem4_12
  have b226 := takeFirst rem4_13
  have rem4_14 := takeRest rem4_13
  have b249 := takeFirst rem4_14
  have rem4_15 := takeRest rem4_14
  have b253 := takeFirst rem4_15
  have rem4_16 := takeRest rem4_15
  have b260 := takeFirst rem4_16

  -- Recover the transition with last prime 751.
  have b0 : No37Window383.Covers (1532017720701222912,958404796695334349,[751,487,383,127,43,23,19],751,5) :=
    No37Window383.of_check
      (extend b1 (extend b61 (extend b62 (extend b63 (extend b64 (extend b65 (extend b66 (extend b67 (extend b68 (extend b69 (extend b70 (extend b71 (extend b72 (extend b73 (extend b134 (extend b136 (extend b138 (extend b139 (extend b140 (extend b141 (extend b142 (extend b143 (extend b144 (extend b145 (extend b146 (extend b169 (extend b180 (extend b188 (extend b195 (extend b197 (extend b199 (extend b200 (extend b201 (extend b202 (extend b203 (extend b204 (extend b205 (extend b226 (extend b240 (extend b249 (extend b253 (extend b257 (extend b258 (extend b259 (extend b260 (extend b261 (extend b262 (extend b263 nilClosed))))))))))))))))))))))))))))))))))))))))))))))))
      (by decide +kernel)

  intro p hp high residue far T allowed balance st member inv
  have cover := (extend b0 nilClosed)
  exact cover st member p hp high residue far T allowed balance inv
end Assembly

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
