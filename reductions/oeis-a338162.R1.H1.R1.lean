import OMAReductions.R_oeis_a338162_R1
import Mathlib

/-!
For t = floor(sqrt(n)), put r = n-t². A whole band needs at most
2t+1 output bits. The small coordinate and the admissible norm shifts
enter two reusable tables P,Q. Given a candidate a = t-i for the large
coordinate, the two right shifts read the tables at n-a² and n-a(a+1).
The first table also includes unshifted squares for the direct branch.
The remaining certificate can choose the coordinate bounds, the cutoff
on shifts and the depth of the scan independently in every band.
-/

namespace OMA.R_oeis_a338162_R1_H1_R1

def H1 : Prop :=
  ∀ s j : ℕ, s ∈ ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ) →
    ∃ a b k : ℕ, a^2+7*b^2 = 2^k ∧ a^2+b^2 = s*4^j

def H2 : Prop :=
  ∀ b c : ℕ,
    let S := (fun (b : ℕ) => ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ).flatMap
      (fun s => ((List.range 15).map (fun j => s*4^j)).filter (fun z => decide (z ≤ b)))) c
    let add := (fun (xs : List ℕ) (f : ℕ → ℕ) (m : ℕ) =>
      xs.foldr (fun i acc => (m <<< f i) ||| acc) 0)
    let X := add (List.range (b+1)) (fun j => j^2) 1
    let Y := add (List.range (b+1)) (fun j => j*(j+1)) 1
    let P := X ||| add S id Y
    let Q := add S id X
    ∀ z : ℕ,
    (P.testBit z = true →
      (∃ u : ℕ, z = u^2) ∨ ∃ s ∈ S, ∃ u : ℕ, z = s + u*(u+1)) ∧
    (Q.testBit z = true → ∃ s ∈ S, ∃ u : ℕ, z = s + u^2)

def H3 : Prop :=
  ∀ t d P Q : ℕ,
    let M := (List.range (d+1)).foldr (fun i acc =>
      let a := t-i
      let w := t^2-a^2
      (P >>> w) ||| ((Q <<< a) >>> w) ||| acc) 0
    ∀ r : ℕ, M.testBit r = true →
      (∃ a z : ℕ, t^2+r = a^2+z ∧ P.testBit z = true) ∨
      (∃ a z : ℕ, t^2+r = a*(a+1)+z ∧ Q.testBit z = true)

def H4 : Prop :=
  ∀ t : ℕ, 1414 ≤ t → t ≤ 31622 →
    ∃ b c d : ℕ, b ≤ t ∧ c ≤ 1000000000 ∧ d ≤ t ∧
    let S := (fun (b : ℕ) => ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ).flatMap
      (fun s => ((List.range 15).map (fun j => s*4^j)).filter (fun z => decide (z ≤ b)))) c
    let add := (fun (xs : List ℕ) (f : ℕ → ℕ) (m : ℕ) =>
      xs.foldr (fun i acc => (m <<< f i) ||| acc) 0)
    let X := add (List.range (b+1)) (fun j => j^2) 1
    let Y := add (List.range (b+1)) (fun j => j*(j+1)) 1
    let P := X ||| add S id Y
    let Q := add S id X
    let M := (List.range (d+1)).foldr (fun i acc =>
      let a := t-i
      let w := t^2-a^2
      (P >>> w) ||| ((Q <<< a) >>> w) ||| acc) 0
    let want := 2^(min (2*t+1) (1000000001-t^2))-1
    want &&& M = want

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a338162_R1.H1 := by
  intro h1 h2 h3 h4 n hn hlo
  let t := n.sqrt
  have ht : 1414 ≤ t := Nat.le_sqrt.mpr (by omega)
  have ht' : t ≤ 31622 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega))
  let r := n-t^2
  have he : n = t^2+r := by
    have hh : t^2 ≤ n := by rw [pow_two]; exact Nat.sqrt_le _
    omega
  have hr : r < min (2*t+1) (1000000001-t^2) := by
    have hh : n < t^2+2*t+1 := by
      rw [show t^2+2*t+1 = t.succ*t.succ by rw [Nat.succ_eq_add_one]; ring]
      exact Nat.lt_succ_sqrt _
    omega
  obtain ⟨b,c,d,_,_,_,hcov⟩ := h4 t ht ht'
  let S := (fun (b : ℕ) => ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ).flatMap
    (fun s => ((List.range 15).map (fun j => s*4^j)).filter (fun z => decide (z ≤ b)))) c
  let add := (fun (xs : List ℕ) (f : ℕ → ℕ) (m : ℕ) =>
    xs.foldr (fun i acc => (m <<< f i) ||| acc) 0)
  let X := add (List.range (b+1)) (fun j => j^2) 1
  let Y := add (List.range (b+1)) (fun j => j*(j+1)) 1
  let P := X ||| add S id Y
  let Q := add S id X
  let M := (List.range (d+1)).foldr (fun i acc =>
    let a := t-i
    let w := t^2-a^2
    (P >>> w) ||| ((Q <<< a) >>> w) ||| acc) 0
  let want : ℕ := 2^(min (2*t+1) (1000000001-t^2))-1
  change want &&& M = want at hcov
  have hw : want.testBit r = true := by
    exact (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hr)
  have hm := congrArg (fun v : ℕ => v.testBit r) hcov
  change (want &&& M).testBit r = want.testBit r at hm
  rw [Nat.testBit_and,hw,Bool.true_and] at hm
  have hh : ∀ s ∈ S, ∀ u v : ℕ, n = s + u^2 + v*(v+1) →
      ∃ a b k : ℕ, a^2 + 7*b^2 = 2^k ∧ a^2+b^2 ≤ n ∧
        ∀ q ∈ (4*(n-(a^2+b^2))+1).primeFactors, q%4=3 →
          Even (padicValNat q (4*(n-(a^2+b^2))+1)) := by
    intro s hs u v heq
    obtain ⟨z,hz,hzs⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.mem_filter.mp hzs).1
    obtain ⟨a,b,k,hpow,hval⟩ := h1 z j hz
    have hsum : a^2+b^2 = s := hval.trans hj
    refine ⟨a,b,k,hpow,by omega,Nat.eq_sq_add_sq_iff.mp ?_⟩
    refine ⟨2*u,2*v+1,?_⟩
    rw [show n-(a^2+b^2) = u^2 + v*(v+1) by omega]
    ring
  rcases h3 t d P Q r hm with ⟨a,z,hz,hp⟩|⟨a,z,hz,hq⟩
  · rcases (h2 b c z).1 hp with ⟨u,hu⟩|⟨s,hs,u,hu⟩
    · exact Or.inl (Nat.eq_sq_add_sq_iff.mp ⟨a,u,by omega⟩)
    · exact Or.inr (hh s hs a u (by omega))
  · obtain ⟨s,hs,u,hu⟩ := (h2 b c z).2 hq
    exact Or.inr (hh s hs u a (by omega))

end OMA.R_oeis_a338162_R1_H1_R1
