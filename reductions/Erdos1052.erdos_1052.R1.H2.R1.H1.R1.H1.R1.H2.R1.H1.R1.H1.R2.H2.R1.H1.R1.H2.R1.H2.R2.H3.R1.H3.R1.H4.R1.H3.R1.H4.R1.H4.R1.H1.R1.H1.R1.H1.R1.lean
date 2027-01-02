import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Split the exact window 367, 383, 733. The first case continues through 1531, 3061.
Each path updates both products, the open primes, the horizon and the count at three.
At each interior vertex the kernel checks the complete list of allowed continuations. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  No37Window367.Covers (5289735495784283919876096,3303608992558635563655977,[3061,733,127,61,47,43,19],3061,5)

def H2 : Prop :=
  No37Window367.Covers (32609517841287881064933737444951455488012038701056,20357961492176604310291098853084694567318840941037,[1048573,131071,16381,1951,1531,733,127,47,43,19],1048573,5)

def H3 : Prop :=
  ∀ st ∈ ([[131071,524287,7504961],[131071,524287,2204863],[131071,524287,2069503],[131071,524287,3145721],[131071,524287,1853183],[131071,524287,4605247],[131071,524287,4468367],[131071,524287,6692863],[131071,524287,4226297],[131071,524287,3135487],[131071,524287,2097023],[131071,524287,2509823],[131071,524287,2200727],[131071,524287,4194271],[131071,524287,4619441],[131071,524287,5443727],[131071,524287,7186331],[131071,524287,3079627],[131071,524287,1155071],[131071,524287,1175807],[131071,524287,3995647],[131071,524287,1779311],[131071,524287,1371647],[131071,524287,2721863],[131071,524287,3734867],[131071,2200727],[131071,770047],[131071,453643],[131071,930847],[131071,460787],[131071,1175807],[131071,1853183],[131071,2069503],[131071,1371647],[131071,2204863],[131071,562943],[131071,786431],[131071,418303],[131071,393143],[131071,413411],[131071,528383],[131071,749183],[131071,1779311],[131071,2097023],[131071,622477],[131071,699007],[131071,366787],[131071,744727],[131071,780287],[131071,1008607],[131071,1026667],[131071,550181],[131071,1155071],[195967],[97007],[453643],[622477],[230393],[528383],[562943],[550181],[460787],[249727],[144383],[207517],[366787],[524287],[288767],[313727],[393143],[334247],[413411],[137803],[252151],[232711],[195071],[131063],[296551],[262127],[174533],[115823],[418303]] : List (List ℕ)).map
    (fun path ↦ path.foldl
      (fun (s : ℕ × ℕ × List ℕ × ℕ × ℕ) (r : ℕ) ↦
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t ↦ (r+1)%t != 0),r,
         s.2.2.2.2 + (if (r+1)%3=0 then 1 else 0)))
      (452548832284929498666205974626304,282526972479590179528745123794097,[16381,1951,1531,733,127,47,43,19],16381,5)),
    No37Window367.Covers st

def H4 : Prop :=
  ∀ st ∈ ([[1531,1951,8191,15607],[1531,1951,8191,18047],[1531,1951,8191,14591],[1531,1951,8191,24251],[1531,1951,8191,18371],[1531,1951,8191,33023],[1531,1951,8191,48767],[1531,1951,8191,48991],[1531,1951,8191,42863],[1531,1951,8191,58367],[1531,1951,8191,66047],[1531,1951,8191,83561],[1531,1951,5503],[1531,1951,6143],[1531,1951,9803],[1531,1951,15607],[1531,1951,14591],[1531,1951,18047],[1531,1951,18371],[1531,1823],[1531,3571],[1531,2063],[1531,2927],[1531,4397],[1531,5503],[1531,8191],[1531,6143],[1531,4127],[751],[1523],[1951],[911],[1823],[761],[1031],[2297],[3571],[2063],[2927]] : List (List ℕ)).map
    (fun path ↦ path.foldl
      (fun (s : ℕ × ℕ × List ℕ × ℕ × ℕ) (r : ℕ) ↦
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t ↦ (r+1)%t != 0),r,
         s.2.2.2.2 + (if (r+1)%3=0 then 1 else 0)))
      (1127638784481951744,704936697035871647,[733,383,127,61,47,43,19],733,5)),
    No37Window367.Covers st

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  have c1060 : No37Window367.Covers (31098918952108178406992484502716504021663744,19414920556009552325199198198966304270011569,[524287,131071,16381,1951,1531,733,127,47,43,19],524287,5) := by
    refine No37Window367.of_check (frontier :=
      ([1048573,7504961,2204863,2069503,3145721,1853183,4605247,4468367,6692863,4226297,3135487,2097023,2509823,2200727,4194271,4619441,5443727,7186331,3079627,1155071,1175807,3995647,1779311,1371647,2721863,3734867] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (31098918952108178406992484502716504021663744,19414920556009552325199198198966304270011569,[524287,131071,16381,1951,1531,733,127,47,43,19],524287,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
  have c1095 : No37Window367.Covers (59316480545250279249176949506218917888,37031092809872364421012152120816087887,[131071,16381,1951,1531,733,127,47,43,19],131071,5) := by
    refine No37Window367.of_check (frontier :=
      ([524287,2200727,770047,453643,930847,460787,1175807,1853183,2069503,1371647,2204863,562943,786431,418303,393143,413411,528383,749183,1779311,2097023,622477,699007,366787,744727,780287,1008607,1026667,550181,1155071] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (59316480545250279249176949506218917888,37031092809872364421012152120816087887,[131071,16381,1951,1531,733,127,47,43,19],131071,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1060
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
  have c1133 : No37Window367.Covers (452548832284929498666205974626304,282526972479590179528745123794097,[16381,1951,1531,733,127,47,43,19],16381,5) := by
    refine No37Window367.of_check (frontier :=
      ([131071,195967,97007,453643,622477,230393,528383,562943,550181,460787,249727,144383,207517,366787,524287,288767,313727,393143,334247,413411,137803,252151,232711,195071,131063,296551,262127,174533,115823,418303] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (452548832284929498666205974626304,282526972479590179528745123794097,[16381,1951,1531,733,127,47,43,19],16381,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1095
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
    · exact h3 _ (by decide +kernel)
  have c1188 : No37Window367.Covers (27624760852455713506666217472,17247235973358780265474948037,[8191,1951,1531,733,127,47,43,19],8191,5) := by
    refine No37Window367.of_check (frontier :=
      ([16381,15607,18047,14591,24251,18371,33023,48767,48991,42863,58367,66047,83561] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (27624760852455713506666217472,17247235973358780265474948037,[8191,1951,1531,733,127,47,43,19],8191,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1133
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
  have c1217 : No37Window367.Covers (3372163189997035340169216,2105632520248904928027707,[1951,1531,733,127,47,43,19],1951,5) := by
    refine No37Window367.of_check (frontier :=
      ([8191,5503,6143,9803,15607,14591,18047,18371] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (3372163189997035340169216,2105632520248904928027707,[1951,1531,733,127,47,43,19],1951,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1188
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
  have c1245 : No37Window367.Covers (1727542617826350071808,1079258083161919491557,[1531,733,127,61,47,43,19],1531,5) := by
    refine No37Window367.of_check (frontier :=
      ([3061,1951,1823,3571,2063,2927,4397,5503,8191,6143,4127] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (1727542617826350071808,1079258083161919491557,[1531,733,127,61,47,43,19],1531,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact c1217
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
  have c1273 : No37Window367.Covers (1127638784481951744,704936697035871647,[733,383,127,61,47,43,19],733,5) := by
    refine No37Window367.of_check (frontier :=
      ([1531,751,1523,1951,911,1823,761,1031,2297,3571,2063,2927] : List ℕ).map (fun r =>
        let s : ℕ × ℕ × List ℕ × ℕ × ℕ := (1127638784481951744,704936697035871647,[733,383,127,61,47,43,19],733,5)
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t => (r+1)%t != 0),r,
         s.2.2.2.2 + if (r+1)%3=0 then 1 else 0))) ?_ (by decide +kernel)
    intro st member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1245
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
    · exact h4 _ (by decide +kernel)
  intro p hp high mod3 far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact c1273 p hp high mod3 far T allowed balance inv

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
