import OMAReductions.R_oeis_a215486_R2_H1_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_701 :
    ((List.range 20).map fun k => 701 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_701 :
    ∀ n, 700 < n → n ≤ 720 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 701 < 20 := by omega
  have hn : n = 701 + (n - 701) := by omega
  have hall := List.all_eq_true.mp raw_701
  have hmem : n ∈ (List.range 20).map (fun k => 701 + k) := by
    exact List.mem_map.mpr ⟨n - 701, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_721 :
    ((List.range 20).map fun k => 721 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_721 :
    ∀ n, 720 < n → n ≤ 740 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 721 < 20 := by omega
  have hn : n = 721 + (n - 721) := by omega
  have hall := List.all_eq_true.mp raw_721
  have hmem : n ∈ (List.range 20).map (fun k => 721 + k) := by
    exact List.mem_map.mpr ⟨n - 721, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_741 :
    ((List.range 20).map fun k => 741 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_741 :
    ∀ n, 740 < n → n ≤ 760 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 741 < 20 := by omega
  have hn : n = 741 + (n - 741) := by omega
  have hall := List.all_eq_true.mp raw_741
  have hmem : n ∈ (List.range 20).map (fun k => 741 + k) := by
    exact List.mem_map.mpr ⟨n - 741, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_761 :
    ((List.range 20).map fun k => 761 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_761 :
    ∀ n, 760 < n → n ≤ 780 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 761 < 20 := by omega
  have hn : n = 761 + (n - 761) := by omega
  have hall := List.all_eq_true.mp raw_761
  have hmem : n ∈ (List.range 20).map (fun k => 761 + k) := by
    exact List.mem_map.mpr ⟨n - 761, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_781 :
    ((List.range 20).map fun k => 781 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_781 :
    ∀ n, 780 < n → n ≤ 800 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 781 < 20 := by omega
  have hn : n = 781 + (n - 781) := by omega
  have hall := List.all_eq_true.mp raw_781
  have hmem : n ∈ (List.range 20).map (fun k => 781 + k) := by
    exact List.mem_map.mpr ⟨n - 781, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_801 :
    ((List.range 20).map fun k => 801 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_801 :
    ∀ n, 800 < n → n ≤ 820 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 801 < 20 := by omega
  have hn : n = 801 + (n - 801) := by omega
  have hall := List.all_eq_true.mp raw_801
  have hmem : n ∈ (List.range 20).map (fun k => 801 + k) := by
    exact List.mem_map.mpr ⟨n - 801, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_821 :
    ((List.range 20).map fun k => 821 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_821 :
    ∀ n, 820 < n → n ≤ 840 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 821 < 20 := by omega
  have hn : n = 821 + (n - 821) := by omega
  have hall := List.all_eq_true.mp raw_821
  have hmem : n ∈ (List.range 20).map (fun k => 821 + k) := by
    exact List.mem_map.mpr ⟨n - 821, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_841 :
    ((List.range 20).map fun k => 841 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_841 :
    ∀ n, 840 < n → n ≤ 860 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 841 < 20 := by omega
  have hn : n = 841 + (n - 841) := by omega
  have hall := List.all_eq_true.mp raw_841
  have hmem : n ∈ (List.range 20).map (fun k => 841 + k) := by
    exact List.mem_map.mpr ⟨n - 841, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_861 :
    ((List.range 20).map fun k => 861 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_861 :
    ∀ n, 860 < n → n ≤ 880 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 861 < 20 := by omega
  have hn : n = 861 + (n - 861) := by omega
  have hall := List.all_eq_true.mp raw_861
  have hmem : n ∈ (List.range 20).map (fun k => 861 + k) := by
    exact List.mem_map.mpr ⟨n - 861, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_881 :
    ((List.range 20).map fun k => 881 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_881 :
    ∀ n, 880 < n → n ≤ 900 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 881 < 20 := by omega
  have hn : n = 881 + (n - 881) := by omega
  have hall := List.all_eq_true.mp raw_881
  have hmem : n ∈ (List.range 20).map (fun k => 881 + k) := by
    exact List.mem_map.mpr ⟨n - 881, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_901 :
    ((List.range 20).map fun k => 901 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_901 :
    ∀ n, 900 < n → n ≤ 920 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 901 < 20 := by omega
  have hn : n = 901 + (n - 901) := by omega
  have hall := List.all_eq_true.mp raw_901
  have hmem : n ∈ (List.range 20).map (fun k => 901 + k) := by
    exact List.mem_map.mpr ⟨n - 901, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_921 :
    ((List.range 20).map fun k => 921 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_921 :
    ∀ n, 920 < n → n ≤ 940 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 921 < 20 := by omega
  have hn : n = 921 + (n - 921) := by omega
  have hall := List.all_eq_true.mp raw_921
  have hmem : n ∈ (List.range 20).map (fun k => 921 + k) := by
    exact List.mem_map.mpr ⟨n - 921, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_941 :
    ((List.range 20).map fun k => 941 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_941 :
    ∀ n, 940 < n → n ≤ 960 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 941 < 20 := by omega
  have hn : n = 941 + (n - 941) := by omega
  have hall := List.all_eq_true.mp raw_941
  have hmem : n ∈ (List.range 20).map (fun k => 941 + k) := by
    exact List.mem_map.mpr ⟨n - 941, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_961 :
    ((List.range 20).map fun k => 961 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_961 :
    ∀ n, 960 < n → n ≤ 980 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 961 < 20 := by omega
  have hn : n = 961 + (n - 961) := by omega
  have hall := List.all_eq_true.mp raw_961
  have hmem : n ∈ (List.range 20).map (fun k => 961 + k) := by
    exact List.mem_map.mpr ⟨n - 961, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_981 :
    ((List.range 20).map fun k => 981 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_981 :
    ∀ n, 980 < n → n ≤ 1000 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 981 < 20 := by omega
  have hn : n = 981 + (n - 981) := by omega
  have hall := List.all_eq_true.mp raw_981
  have hmem : n ∈ (List.range 20).map (fun k => 981 + k) := by
    exact List.mem_map.mpr ⟨n - 981, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1001 :
    ((List.range 20).map fun k => 1001 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1001 :
    ∀ n, 1000 < n → n ≤ 1020 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1001 < 20 := by omega
  have hn : n = 1001 + (n - 1001) := by omega
  have hall := List.all_eq_true.mp raw_1001
  have hmem : n ∈ (List.range 20).map (fun k => 1001 + k) := by
    exact List.mem_map.mpr ⟨n - 1001, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1021 :
    ((List.range 20).map fun k => 1021 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1021 :
    ∀ n, 1020 < n → n ≤ 1040 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1021 < 20 := by omega
  have hn : n = 1021 + (n - 1021) := by omega
  have hall := List.all_eq_true.mp raw_1021
  have hmem : n ∈ (List.range 20).map (fun k => 1021 + k) := by
    exact List.mem_map.mpr ⟨n - 1021, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1041 :
    ((List.range 20).map fun k => 1041 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1041 :
    ∀ n, 1040 < n → n ≤ 1060 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1041 < 20 := by omega
  have hn : n = 1041 + (n - 1041) := by omega
  have hall := List.all_eq_true.mp raw_1041
  have hmem : n ∈ (List.range 20).map (fun k => 1041 + k) := by
    exact List.mem_map.mpr ⟨n - 1041, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1061 :
    ((List.range 20).map fun k => 1061 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1061 :
    ∀ n, 1060 < n → n ≤ 1080 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1061 < 20 := by omega
  have hn : n = 1061 + (n - 1061) := by omega
  have hall := List.all_eq_true.mp raw_1061
  have hmem : n ∈ (List.range 20).map (fun k => 1061 + k) := by
    exact List.mem_map.mpr ⟨n - 1061, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1081 :
    ((List.range 20).map fun k => 1081 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1081 :
    ∀ n, 1080 < n → n ≤ 1100 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1081 < 20 := by omega
  have hn : n = 1081 + (n - 1081) := by omega
  have hall := List.all_eq_true.mp raw_1081
  have hmem : n ∈ (List.range 20).map (fun k => 1081 + k) := by
    exact List.mem_map.mpr ⟨n - 1081, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1101 :
    ((List.range 20).map fun k => 1101 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1101 :
    ∀ n, 1100 < n → n ≤ 1120 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1101 < 20 := by omega
  have hn : n = 1101 + (n - 1101) := by omega
  have hall := List.all_eq_true.mp raw_1101
  have hmem : n ∈ (List.range 20).map (fun k => 1101 + k) := by
    exact List.mem_map.mpr ⟨n - 1101, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1121 :
    ((List.range 20).map fun k => 1121 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1121 :
    ∀ n, 1120 < n → n ≤ 1140 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1121 < 20 := by omega
  have hn : n = 1121 + (n - 1121) := by omega
  have hall := List.all_eq_true.mp raw_1121
  have hmem : n ∈ (List.range 20).map (fun k => 1121 + k) := by
    exact List.mem_map.mpr ⟨n - 1121, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1141 :
    ((List.range 20).map fun k => 1141 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1141 :
    ∀ n, 1140 < n → n ≤ 1160 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1141 < 20 := by omega
  have hn : n = 1141 + (n - 1141) := by omega
  have hall := List.all_eq_true.mp raw_1141
  have hmem : n ∈ (List.range 20).map (fun k => 1141 + k) := by
    exact List.mem_map.mpr ⟨n - 1141, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1161 :
    ((List.range 20).map fun k => 1161 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1161 :
    ∀ n, 1160 < n → n ≤ 1180 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1161 < 20 := by omega
  have hn : n = 1161 + (n - 1161) := by omega
  have hall := List.all_eq_true.mp raw_1161
  have hmem : n ∈ (List.range 20).map (fun k => 1161 + k) := by
    exact List.mem_map.mpr ⟨n - 1161, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1181 :
    ((List.range 20).map fun k => 1181 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1181 :
    ∀ n, 1180 < n → n ≤ 1200 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1181 < 20 := by omega
  have hn : n = 1181 + (n - 1181) := by omega
  have hall := List.all_eq_true.mp raw_1181
  have hmem : n ∈ (List.range 20).map (fun k => 1181 + k) := by
    exact List.mem_map.mpr ⟨n - 1181, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1201 :
    ((List.range 20).map fun k => 1201 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1201 :
    ∀ n, 1200 < n → n ≤ 1220 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1201 < 20 := by omega
  have hn : n = 1201 + (n - 1201) := by omega
  have hall := List.all_eq_true.mp raw_1201
  have hmem : n ∈ (List.range 20).map (fun k => 1201 + k) := by
    exact List.mem_map.mpr ⟨n - 1201, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1221 :
    ((List.range 20).map fun k => 1221 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1221 :
    ∀ n, 1220 < n → n ≤ 1240 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1221 < 20 := by omega
  have hn : n = 1221 + (n - 1221) := by omega
  have hall := List.all_eq_true.mp raw_1221
  have hmem : n ∈ (List.range 20).map (fun k => 1221 + k) := by
    exact List.mem_map.mpr ⟨n - 1221, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1241 :
    ((List.range 20).map fun k => 1241 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1241 :
    ∀ n, 1240 < n → n ≤ 1260 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1241 < 20 := by omega
  have hn : n = 1241 + (n - 1241) := by omega
  have hall := List.all_eq_true.mp raw_1241
  have hmem : n ∈ (List.range 20).map (fun k => 1241 + k) := by
    exact List.mem_map.mpr ⟨n - 1241, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1261 :
    ((List.range 20).map fun k => 1261 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1261 :
    ∀ n, 1260 < n → n ≤ 1280 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1261 < 20 := by omega
  have hn : n = 1261 + (n - 1261) := by omega
  have hall := List.all_eq_true.mp raw_1261
  have hmem : n ∈ (List.range 20).map (fun k => 1261 + k) := by
    exact List.mem_map.mpr ⟨n - 1261, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1281 :
    ((List.range 20).map fun k => 1281 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1281 :
    ∀ n, 1280 < n → n ≤ 1300 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1281 < 20 := by omega
  have hn : n = 1281 + (n - 1281) := by omega
  have hall := List.all_eq_true.mp raw_1281
  have hmem : n ∈ (List.range 20).map (fun k => 1281 + k) := by
    exact List.mem_map.mpr ⟨n - 1281, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1301 :
    ((List.range 20).map fun k => 1301 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1301 :
    ∀ n, 1300 < n → n ≤ 1320 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1301 < 20 := by omega
  have hn : n = 1301 + (n - 1301) := by omega
  have hall := List.all_eq_true.mp raw_1301
  have hmem : n ∈ (List.range 20).map (fun k => 1301 + k) := by
    exact List.mem_map.mpr ⟨n - 1301, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1321 :
    ((List.range 20).map fun k => 1321 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1321 :
    ∀ n, 1320 < n → n ≤ 1340 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1321 < 20 := by omega
  have hn : n = 1321 + (n - 1321) := by omega
  have hall := List.all_eq_true.mp raw_1321
  have hmem : n ∈ (List.range 20).map (fun k => 1321 + k) := by
    exact List.mem_map.mpr ⟨n - 1321, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1341 :
    ((List.range 20).map fun k => 1341 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1341 :
    ∀ n, 1340 < n → n ≤ 1360 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1341 < 20 := by omega
  have hn : n = 1341 + (n - 1341) := by omega
  have hall := List.all_eq_true.mp raw_1341
  have hmem : n ∈ (List.range 20).map (fun k => 1341 + k) := by
    exact List.mem_map.mpr ⟨n - 1341, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1361 :
    ((List.range 20).map fun k => 1361 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1361 :
    ∀ n, 1360 < n → n ≤ 1380 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1361 < 20 := by omega
  have hn : n = 1361 + (n - 1361) := by omega
  have hall := List.all_eq_true.mp raw_1361
  have hmem : n ∈ (List.range 20).map (fun k => 1361 + k) := by
    exact List.mem_map.mpr ⟨n - 1361, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma raw_1381 :
    ((List.range 20).map fun k => 1381 + k).all
        (fun n => decide ((n - 1) % Nat.totient n = 0 → n.Prime)) =
      true := by
  decide +kernel

private lemma win_1381 :
    ∀ n, 1380 < n → n ≤ 1400 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n _ _
  have hidx : n - 1381 < 20 := by omega
  have hn : n = 1381 + (n - 1381) := by omega
  have hall := List.all_eq_true.mp raw_1381
  have hmem : n ∈ (List.range 20).map (fun k => 1381 + k) := by
    exact List.mem_map.mpr ⟨n - 1381, List.mem_range.mpr hidx, hn.symm⟩
  exact hall n hmem

private lemma covers :
    ∀ n, 700 < n → n ≤ 1400 →
      decide ((n - 1) % Nat.totient n = 0 → n.Prime) = true := by
  intro n hlo hhi
  by_cases h0 : n ≤ 720
  · exact win_701 n hlo h0
  ·
    by_cases h1 : n ≤ 740
    · have hgt : 720 < n := by omega
      exact win_721 n hgt h1
    ·
      by_cases h2 : n ≤ 760
      · have hgt : 740 < n := by omega
        exact win_741 n hgt h2
      ·
        by_cases h3 : n ≤ 780
        · have hgt : 760 < n := by omega
          exact win_761 n hgt h3
        ·
          by_cases h4 : n ≤ 800
          · have hgt : 780 < n := by omega
            exact win_781 n hgt h4
          ·
            by_cases h5 : n ≤ 820
            · have hgt : 800 < n := by omega
              exact win_801 n hgt h5
            ·
              by_cases h6 : n ≤ 840
              · have hgt : 820 < n := by omega
                exact win_821 n hgt h6
              ·
                by_cases h7 : n ≤ 860
                · have hgt : 840 < n := by omega
                  exact win_841 n hgt h7
                ·
                  by_cases h8 : n ≤ 880
                  · have hgt : 860 < n := by omega
                    exact win_861 n hgt h8
                  ·
                    by_cases h9 : n ≤ 900
                    · have hgt : 880 < n := by omega
                      exact win_881 n hgt h9
                    ·
                      by_cases h10 : n ≤ 920
                      · have hgt : 900 < n := by omega
                        exact win_901 n hgt h10
                      ·
                        by_cases h11 : n ≤ 940
                        · have hgt : 920 < n := by omega
                          exact win_921 n hgt h11
                        ·
                          by_cases h12 : n ≤ 960
                          · have hgt : 940 < n := by omega
                            exact win_941 n hgt h12
                          ·
                            by_cases h13 : n ≤ 980
                            · have hgt : 960 < n := by omega
                              exact win_961 n hgt h13
                            ·
                              by_cases h14 : n ≤ 1000
                              · have hgt : 980 < n := by omega
                                exact win_981 n hgt h14
                              ·
                                by_cases h15 : n ≤ 1020
                                · have hgt : 1000 < n := by omega
                                  exact win_1001 n hgt h15
                                ·
                                  by_cases h16 : n ≤ 1040
                                  · have hgt : 1020 < n := by omega
                                    exact win_1021 n hgt h16
                                  ·
                                    by_cases h17 : n ≤ 1060
                                    · have hgt : 1040 < n := by omega
                                      exact win_1041 n hgt h17
                                    ·
                                      by_cases h18 : n ≤ 1080
                                      · have hgt : 1060 < n := by omega
                                        exact win_1061 n hgt h18
                                      ·
                                        by_cases h19 : n ≤ 1100
                                        · have hgt : 1080 < n := by omega
                                          exact win_1081 n hgt h19
                                        ·
                                          by_cases h20 : n ≤ 1120
                                          · have hgt : 1100 < n := by omega
                                            exact win_1101 n hgt h20
                                          ·
                                            by_cases h21 : n ≤ 1140
                                            · have hgt : 1120 < n := by omega
                                              exact win_1121 n hgt h21
                                            ·
                                              by_cases h22 : n ≤ 1160
                                              · have hgt : 1140 < n := by omega
                                                exact win_1141 n hgt h22
                                              ·
                                                by_cases h23 : n ≤ 1180
                                                · have hgt : 1160 < n := by omega
                                                  exact win_1161 n hgt h23
                                                ·
                                                  by_cases h24 : n ≤ 1200
                                                  · have hgt : 1180 < n := by omega
                                                    exact win_1181 n hgt h24
                                                  ·
                                                    by_cases h25 : n ≤ 1220
                                                    · have hgt : 1200 < n := by omega
                                                      exact win_1201 n hgt h25
                                                    ·
                                                      by_cases h26 : n ≤ 1240
                                                      · have hgt : 1220 < n := by omega
                                                        exact win_1221 n hgt h26
                                                      ·
                                                        by_cases h27 : n ≤ 1260
                                                        · have hgt : 1240 < n := by omega
                                                          exact win_1241 n hgt h27
                                                        ·
                                                          by_cases h28 : n ≤ 1280
                                                          · have hgt : 1260 < n := by omega
                                                            exact win_1261 n hgt h28
                                                          ·
                                                            by_cases h29 : n ≤ 1300
                                                            · have hgt : 1280 < n := by omega
                                                              exact win_1281 n hgt h29
                                                            ·
                                                              by_cases h30 : n ≤ 1320
                                                              · have hgt : 1300 < n := by omega
                                                                exact win_1301 n hgt h30
                                                              ·
                                                                by_cases h31 : n ≤ 1340
                                                                · have hgt : 1320 < n := by omega
                                                                  exact win_1321 n hgt h31
                                                                ·
                                                                  by_cases h32 : n ≤ 1360
                                                                  · have hgt : 1340 < n := by omega
                                                                    exact win_1341 n hgt h32
                                                                  ·
                                                                    by_cases h33 : n ≤ 1380
                                                                    · have hgt : 1360 < n := by omega
                                                                      exact win_1361 n hgt h33
                                                                    ·
                                                                      have hgt : 1380 < n := by omega
                                                                      exact win_1381 n hgt hhi

theorem OMA.solution : OMA.R_oeis_a215486_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ hcomp _ _
  have hp : (n - 1) % Nat.totient n = 0 → n.Prime :=
    of_decide_eq_true (covers n hlo hhi)
  intro hdiv
  exact hcomp (hp hdiv)
