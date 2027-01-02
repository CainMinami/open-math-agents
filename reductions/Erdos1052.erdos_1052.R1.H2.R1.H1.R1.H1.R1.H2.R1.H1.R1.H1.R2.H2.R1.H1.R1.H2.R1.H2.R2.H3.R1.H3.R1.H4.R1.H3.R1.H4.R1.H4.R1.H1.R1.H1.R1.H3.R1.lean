import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! In the 607 branch, keep two transitions above four independent sets of descendants.
The first two hypotheses are single subtrees. The other two list the paths from a fixed
prefix to the remaining frontier states. A step updates both products, the unused primes,
the last prime, and the exact count of threes on the listed paths. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  No37Window367.Covers (7876163348307722511581184,4918237980362218387390409,[5503,1531,607,367,127,61,47],5503,5)

def H2 : Prop :=
  No37Window367.Covers (1823296664364757549056,1138917077792101294763,[1951,607,383,367,127,47,43],1951,5)

def H3 : Prop :=
  ∀ st ∈ ([[6143],
      [3061],
      [2927],
      [8191],
      [7283],
      [4127],
      [11743],
      [8807],
      [11467],
      [15493]] : List (List ℕ)).map
    (fun path ↦ path.foldl
      (fun (s : ℕ × ℕ × List ℕ × ℕ × ℕ) (r : ℕ) ↦
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t ↦ (r+1)%t != 0),r,
         s.2.2.2.2 + (if (r+1)%9=0 then 2 else if (r+1)%3=0 then 1 else 0)))
      (1430988980433815863296,893737594105436741303,[1531,607,367,127,61,47,43],1531,5)),
    No37Window367.Covers st

def H4 : Prop :=
  ∀ st ∈ ([[1213],
      [1523],
      [1031],
      [2297],
      [5503],
      [2063],
      [2927],
      [4127]] : List (List ℕ)).map
    (fun path ↦ path.foldl
      (fun (s : ℕ × ℕ × List ℕ × ℕ × ℕ) (r : ℕ) ↦
        (s.1*(r+1),s.2.1*r,r :: s.2.2.1.filter (fun t ↦ (r+1)%t != 0),r,
         s.2.2.2.2 + (if (r+1)%9=0 then 2 else if (r+1)%3=0 then 1 else 0)))
      (934065914121289728,583760675444439413,[607,383,367,127,61,47,43],607,5)),
    No37Window367.Covers st

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  have c256 : No37Window367.Covers (1430988980433815863296,893737594105436741303,[1531,607,367,127,61,47,43],1531,5) := by
    refine No37Window367.of_check (frontier := [
      (7876163348307722511581184,4918237980362218387390409,[5503,1531,607,367,127,61,47],5503,5),
      (8791996295785364664090624,5490230040589697901824329,[6143,1531,607,367,127,61,47,43],6143,6),
      (4381688258088344173412352,2735730775556741865128483,[3061,607,367,127,61,47,43],3061,5),
      (4189935734710212847730688,2615969937946613341793881,[2927,1531,607,367,127,47,43],2927,6),
      (11722661727713819552120832,7320604633317632348012873,[8191,1531,607,367,127,61,47,43],8191,5),
      (10423323733479914748248064,6509090897869895786909749,[7283,1531,367,127,61,47,43],7283,6),
      (5907122511230791883685888,3688455050873137431357481,[4127,1531,607,367,127,61,47],4127,6),
      (16805534586214733498548224,10495160567580143653121129,[11743,1531,607,127,61,47,43],11743,5),
      (12604150939661050123911168,7871146991286581380655521,[8807,1531,607,127,61,47,43],8807,6),
      (16410581627615000320278528,10248488991607043112521501,[11467,1531,607,367,127,43],11467,5),
      (22171743262841542985908224,13846676545475531433007379,[15493,1531,607,367,47,43],15493,5)]) ?_ (by decide +kernel)
    intro st member
    simp at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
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
  have c474 : No37Window367.Covers (934065914121289728,583760675444439413,[607,383,367,127,61,47,43],607,5) := by
    refine No37Window367.of_check (frontier := [
      (1430988980433815863296,893737594105436741303,[1531,607,367,127,61,47,43],1531,5),
      (1823296664364757549056,1138917077792101294763,[1951,607,383,367,127,47,43],1951,5),
      (1133956019743245729792,708101699314105007969,[1213,383,367,127,61,47,43],1213,5),
      (1423516453120845545472,889067508701881225999,[1523,607,383,367,61,47,43],1523,6),
      (963956023373170999296,601857256383217034803,[1031,607,383,367,127,61,47],1031,6),
      (2146483470650723794944,1340898271495877331661,[2297,607,367,127,61,47,43],2297,6),
      (5141098791323578662912,3212434996970750089739,[5503,607,383,367,127,61,47],5503,5),
      (1927912046746341998592,1204298273441878509019,[2063,607,383,367,127,61,47],2063,6),
      (2734944996547136323584,1708667497025874161851,[2927,607,383,367,127,47,43],2927,6),
      (3855824093492683997184,2409180307559201457451,[4127,607,383,367,127,61,47],4127,6)]) ?_ (by decide +kernel)
    intro st member
    simp at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c256
    · exact h2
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
  exact c474 p hp high mod3 far T allowed balance inv

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
