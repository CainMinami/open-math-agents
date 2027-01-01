import OMAStatements.S_mo_513707_c2
import Mathlib

/-!
The derivations of `t³ = 1` and of the collapse for `t = 1` were found by Knuth-Bendix completion. Each is stored as a
list of critical pairs; `run` replays it, and `run_sound` shows that every rule it produces holds in every group in
which the starting rules hold.
-/

namespace TorsionCheck

/-- Words: `0, 2, 4, 6` stand for `a, b, c, d`, and `1, 3, 5, 7` for their inverses. -/
abbrev Word := List ℕ

/-- Apply rewriting moves `(position, rule)` to a word. -/
def moves (R : List (Word × Word)) : Word → List (ℕ × ℕ) → Option Word
  | w, [] => some w
  | w, (i, k) :: ms =>
    match R[k]? with
    | none => none
    | some (l, r) =>
      if (w.drop i).take l.length = l then moves R (w.take i ++ (r ++ (w.drop i).drop l.length)) ms else none

/-- Each entry `(w, A, B)` adds the rule `A(w) = B(w)`. -/
def run : List (Word × Word) → List (Word × List (ℕ × ℕ) × List (ℕ × ℕ)) → Option (List (Word × Word))
  | R, [] => some R
  | R, (w, A, B) :: cs =>
    match moves R w A, moves R w B with
    | some u, some v => run (R ++ [(u, v)]) cs
    | _, _ => none

section
variable {H : Type*} [Group H] (a b c d : H)

def letter : ℕ → H
  | 0 => a | 1 => a⁻¹ | 2 => b | 3 => b⁻¹ | 4 => c | 5 => c⁻¹ | 6 => d | 7 => d⁻¹ | _ => 1

def ev (w : Word) : H := (w.map (letter a b c d)).prod

def Good (R : List (Word × Word)) : Prop := ∀ p ∈ R, ev a b c d p.1 = ev a b c d p.2

lemma ev_append (u v : Word) : ev a b c d (u ++ v) = ev a b c d u * ev a b c d v := by
  simp [ev]

lemma moves_sound {R : List (Word × Word)} (hR : Good a b c d R) :
    ∀ (ms : List (ℕ × ℕ)) (w u : Word), moves R w ms = some u → ev a b c d w = ev a b c d u := by
  intro ms
  induction ms with
  | nil => intro w u h; simp only [moves, Option.some.injEq] at h; rw [h]
  | cons m ms ih =>
    obtain ⟨i, k⟩ := m
    intro w u h
    rw [moves] at h
    split at h
    · exact absurd h (by simp)
    · rename_i l r hk
      split_ifs at h with hl
      rw [← ih _ _ h]
      have h1 := hR (l, r) (List.mem_of_getElem? hk)
      have h2 : w = w.take i ++ (l ++ (w.drop i).drop l.length) := by
        conv_lhs => rw [← List.take_append_drop i w, ← List.take_append_drop l.length (w.drop i), hl]
      conv_lhs => rw [h2]
      rw [ev_append, ev_append, ev_append, ev_append]
      simp only at h1
      rw [h1]

lemma run_sound : ∀ (cs : List (Word × List (ℕ × ℕ) × List (ℕ × ℕ))) (R S : List (Word × Word)),
    Good a b c d R → run R cs = some S → Good a b c d S := by
  intro cs
  induction cs with
  | nil => intro R S hR h; simp only [run, Option.some.injEq] at h; exact h ▸ hR
  | cons x cs ih =>
    obtain ⟨w, A, B⟩ := x
    intro R S hR h
    rw [run] at h
    split at h
    · rename_i u v hu hv
      refine ih _ _ ?_ h
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hR p hp
      · rw [List.mem_singleton.1 hp]
        exact (moves_sound a b c d hR A w u hu).symm.trans (moves_sound a b c d hR B w v hv)
    · exact absurd h (by simp)

/-- Replaying a certificate proves every rule it ends with. -/
lemma cert_sound (R : List (Word × Word)) (cs : List (Word × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hR : Good a b c d R) (p : Word × Word) (h : ((run R cs).any fun S => decide (p ∈ S)) = true) :
    ev a b c d p.1 = ev a b c d p.2 := by
  rw [Option.any_eq_true] at h
  obtain ⟨S, hS, hp⟩ := h
  exact run_sound a b c d cs R S hR hS p (by simpa using hp)

end

/-- Trivial cancellations and the seven relators, each split into two halves. -/
def base : List (Word × Word) :=
  [([0,1],[]),
   ([1,0],[]),
   ([2,3],[]),
   ([3,2],[]),
   ([4,5],[]),
   ([5,4],[]),
   ([6,7],[]),
   ([7,6],[]),
   ([6,4,2,5,7],[0,0,2,1,3]),
   ([4,6,5,7,1,3],[2,2,7,5,1]),
   ([2,0,2,6,2,2],[6,4,0,0,4,6]),
   ([6,4,6,3,7,1,5],[0,4,6,3,3,7]),
   ([6,4,6,0,4,6,3],[4,6,2,0,6,2]),
   ([6,4,0,2,7,3,3],[2,2,7,5,1,6]),
   ([2,0,6,4,3,7,1],[6,2,2,7,5,1,4])]

def cubeCert : List (Word × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([2,0,6,4,3,7,1],[(0,14)],[]),([6,4,6,0,4,6,3],[],[(0,12)]),([6,4,6,3,7,1,5],[],[(0,11)]),
   ([2,0,2,6,2,2],[(0,10)],[]),([4,6,5,7,1,3],[],[(0,9)]),([7,6],[],[(0,7)]),([6,7],[],[(0,6)]),([5,4],[],[(0,5)]),
   ([4,5],[],[(0,4)]),([3,2],[],[(0,3)]),([2,3],[],[(0,2)]),([1,0],[],[(0,1)]),([0,1],[],[(0,0)]),
   ([7,6,4,0,0,4,6],[(1,18)],[(0,20)]),([6,4,0,0,4,6,7],[(0,18)],[(5,21)]),([7,6,4,6,0,4,6,3],[(1,16)],[(0,20)]),
   ([6,2,2,7,5,1,4,5],[(0,15)],[(6,23)]),([7,2,0,2,6,2,2,3],[(6,25)],[(0,28)]),([7,2,0,2,6,2,3],[(0,32)],[(5,25)]),
   ([3,2,0,2,6,2,2,7],[(1,29)],[(0,24)]),([3,6,4,0,0,4,5],[(0,34)],[(5,23)]),([7,4,6,2,0,6,2,3],[(0,30)],[(6,25)]),
   ([5,4,0,0,4,6,3,3],[(1,33)],[(0,22)]),([5,7,2,0,2,6,7],[(0,37)],[(5,21)]),([1,0,2,6,2,2,7,5],[(0,26)],[(1,35)]),
   ([3,2,6,2,2,7,5],[(1,39)],[(0,24)]),([5,4,6,0,4,6,3,3],[(1,36)],[(0,22)]),([1,0,0,4,6,3,3,7],[(1,38)],[(0,26)]),
   ([1,5,7,2,0,2,3],[(0,42)],[(5,25)]),([3,1,3,6,4,0,0,1],[(0,40)],[(6,27)]),([5,7,4,6,2,0,6,7],[(0,41)],[(6,21)]),
   ([1,0,4,6,3,3,7,3],[(0,26)],[(1,43)]),([7,6,0,4,6,3,3,7],[(1,45)],[(0,20)]),
   ([7,5,7,4,6,2,0,1],[(0,47)],[(6,27)]),([3,2,0,6,4,3,7,1,5],[(1,31),(1,44)],[(0,24)]),
   ([3,3,1,3,6,4,0,1],[(0,49)],[(6,27)]),([1,0,6,4,3,7,1,5,1],[(0,26)],[(1,50)]),
   ([7,6,4,3,7,1,5,1],[(1,51)],[(0,20)]),([7,1,3,3,1,3,6,4,5],[(7,23)],[(0,52)]),
   ([7,1,3,3,1,3,6,7],[(0,53)],[(6,21)]),([5,4,3,7,1,5,1,5,7],[(1,54)],[(0,22)]),
   ([4,6,5,7,1,3,3,1,3],[(2,55)],[(0,19)]),([6,4,6,3,7,1,5,1,5,7],[(1,56),(0,44)],[(0,17),(0,48)]),
   ([3,1,3,7,6,6,4,0,3,1,3,7,6,6,4,0,3,1,3,7,6,6,4,0],[],[(3,20),(0,57),(8,20),(7,20),(6,22),(0,47),(1,46),(0,27),(4,27),(3,25),(3,20),(2,20),(1,22),(0,26)])]

def trivCert : List (Word × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([3,1,3,7,6,6,4,0],[],[(0,15)]),([2,0,6,4,3,7,1],[(0,14)],[]),([2,0,2,6,2,2],[(0,10)],[]),
   ([4,6,5,7,1,3],[],[(0,9)]),([6,4,2,5,7],[],[(0,8)]),([7,6],[],[(0,7)]),([3,1,3,7,6,6,4,0],[(3,21)],[(0,16)]),
   ([6,7],[],[(0,6)]),([5,4],[],[(0,5)]),([4,5],[],[(0,4)]),([3,2],[],[(0,3)]),([2,3],[],[(0,2)]),
   ([1,0],[],[(0,1)]),([0,1],[],[(0,0)]),([7,6,4,2,5,7],[(1,20)],[(0,21)]),([4,6,5,7,1,3,2],[(0,19)],[(5,26)]),
   ([2,3,1,3,6,4,0],[(0,27)],[(1,22)]),([1,3,6,4,0,1],[(4,29)],[(0,32)]),([1,3,6,4,5],[(0,33)],[(3,25)]),
   ([3,2,1,5],[(1,34)],[(0,26)]),([0,1,3,6,4],[(0,29)],[(1,33)]),([2,3,6,4],[(1,36)],[(0,27)]),
   ([3,1,3,6,7],[(3,23)],[(0,35)]),([3,1,3,2],[(0,38)],[(2,26)]),([2,0,2,1,0],[(0,37)],[(3,28)]),
   ([6,4,0,0,4,6],[(0,18)],[(0,40)]),([0,1,5,7,2],[(0,29)],[(1,39)]),([4,5,7,2],[(1,42)],[(0,25)]),
   ([7,0,0,2,1,3,2],[(5,26)],[(0,30),(2,42)]),([7,0,0,2,1,0],[(4,28)],[(0,44),(4,28)]),
   ([6,7,0,0,2],[(1,45)],[(0,23)]),([7,0,0,2,3],[(0,45)],[(3,27)]),([6,4,2,0,3,2],[(4,26)],[(0,46)]),
   ([6,4,2,0,1],[(0,48)],[(3,29)]),([3,6,4,2,0],[(1,48)],[(0,36)]),([5,4,2,0,3,3],[(1,47)],[(0,24)]),
   ([5,7,0,0,1],[(0,51)],[(3,29)]),([1,0,0,2,2,1],[(1,49)],[(0,28)]),([1,6,4,2,3],[(0,53)],[(3,27)]),
   ([3,2,0,3,3,1],[(1,52)],[(0,26)]),([3,5,7,0,1],[(0,55)],[(3,29)]),([1,0,2,2,1,3],[(0,28)],[(1,54)]),
   ([3,2,2,1,3],[(1,57)],[(0,26)]),([1,0,3,3,1,1],[(0,28)],[(1,56)]),([2,3,3,1,1],[(1,59)],[(0,27)]),
   ([2,2,1,3,1,3],[(3,38)],[(0,57)]),([3,1,1,6,4,5],[(4,25)],[(0,58)]),([3,2,0,2,6,2,2],[(0,26)],[(1,41),(0,26)]),
   ([1,0,2,6,2,2],[(0,28)],[(1,63),(0,28)]),([3,2,6,2,2],[(0,26)],[(1,64),(0,26)]),
   ([6,2,2,7,5,1,4],[(0,17)],[(0,65),(2,23),(1,25),(0,29)]),([7,6,2,2],[(1,65)],[(0,21)]),
   ([6,2,2,3],[(0,65)],[(2,27)]),([6,2,2,1,5],[(2,34)],[(0,65)]),([6,2,2,1,3],[(1,57)],[(0,65)]),
   ([7,0,4,6,7],[(3,23)],[(0,67)]),([7,0,4,5],[(0,71)],[(2,25)]),([2,2,7,5,1,2],[(0,31)],[(0,72),(1,29)]),
   ([1,0,4,6,3],[(0,28)],[(1,68)]),([5,4,6,3],[(1,74)],[(0,24)]),([3,2,2,7,5],[(1,72)],[(0,26)]),
   ([3,6,4,6,3],[(2,74)],[(0,36)]),([4,6,3,7,0],[(2,76)],[(0,74)]),([5,4,6,5,7,1],[(0,24)],[(1,73),(0,42)]),
   ([6,5,7,1,0],[(3,28)],[(0,79),(2,28)]),([6,5,7,6],[(0,80)],[(2,21)]),([7,6,5,7],[(1,80)],[(0,21)]),
   ([1,0,3,6],[(1,81)],[(0,28)]),([7,0,3,2],[(0,82),(0,42)],[(2,26)]),([4,0,3,1],[(1,84)],[(0,43)]),
   ([1,6,5,4],[(0,83),(0,36)],[(2,24)]),([2,0,2,1],[(1,86)],[(0,37)]),([1,0,3,1],[(1,84)],[(0,28)]),
   ([4,7,0,4],[(1,71)],[(0,85)]),([0,2,1,0],[(0,86)],[(2,28)]),([1,0,2,1],[(1,86)],[(0,28)]),
   ([6,1,1,6,4],[(0,70)],[(1,91)]),([3,1,1,6],[(0,62)],[(1,91),(0,26)]),([2,1,3,5,7],[(0,60)],[(0,93)]),
   ([2,1,6,7],[(0,87)],[(2,23)]),([0,2,1,6],[(0,86)],[(1,87)]),([1,7,0,4],[(1,71)],[(0,88)]),
   ([0,1,6,0],[(1,90)],[(0,29)]),([3,0,0,2,2],[(1,98)],[(0,50),(0,86)]),([0,0,2,2,1],[(0,49)],[(0,98),(1,86)]),
   ([1,6,4,2],[(1,100)],[(0,53)]),([1,1,6,7],[(0,91)],[(2,23)]),([2,1,6,6],[(1,96)],[(0,87)]),
   ([2,0,6,4,3,7,1],[(0,103),(1,74)],[(0,66)]),([7,6,4,2],[(0,21)],[(1,100),(0,21)]),([4,2,2,7],[(0,105)],[(0,89)]),
   ([6,1,6,2,7,1],[(1,106),(0,23)],[(0,104)]),([5,4,2],[(1,105)],[(0,24)]),([5,1,6,2],[(0,75)],[(0,108)]),
   ([4,2,3],[(0,105),(1,109)],[(1,27)]),([1,2,2,7],[(0,97)],[(0,110)]),([7,6,3],[(1,109)],[(0,21)]),
   ([3,6,4,2],[(2,105)],[(0,36),(0,86)]),([3,6,1,6,2],[(0,77),(0,86),(0,96)],[(0,113),(1,65),(0,28)]),
   ([4,2,1,6],[(0,105),(0,101)],[(1,87)]),([4,2,1,7],[(0,105)],[(1,102)]),([3,2,4,1],[(0,26)],[(1,107)]),
   ([5,4,1],[(1,117)],[(0,24)]),([4,1,0],[(0,117)],[(1,28)]),([5,1,6,7],[(2,23)],[(0,108)]),
   ([5,1,0],[(0,120)],[(1,28)]),([6,3,6,4],[(0,109)],[(1,36),(1,86)]),([6,3,1,3],[(1,38)],[(0,109),(0,57),(0,91)]),
   ([6,3,7,0],[(1,76)],[(0,109),(1,121)]),([4,6,2,7,5],[(0,78),(0,106)],[(1,124),(0,105),(0,83)]),
   ([0,3,6,3],[(0,81)],[(2,109),(1,26)]),([2,1,6,3],[(0,87)],[(2,109),(1,110)]),([0,6,4,3],[(1,127)],[(0,114)]),
   ([1,1,6,3],[(0,91)],[(2,109),(1,110)]),([6,2,1,3,6],[(0,69)],[(1,129)]),([6,3,1,1],[(0,109)],[(1,94)]),
   ([2,2,1,1,5,7],[(0,131)],[(0,61),(0,91),(2,117),(0,129)]),([1,2,2,3],[(0,110)],[(2,27)]),
   ([5,4,3],[(1,133),(0,120)],[(0,24)]),([0,1,2,2],[(0,29)],[(1,110)]),
   ([2,2,1,1],[(0,135),(1,117),(2,117)],[(0,131)]),([2,2,6,4],[(0,135)],[(0,122)]),
   ([0,2,2,1],[(1,135),(2,117)],[(0,115)]),([7,2,2],[(1,135),(0,71),(0,135)],[(0,112)]),
   ([2,2,7,5],[(0,72)],[(0,135),(0,139)]),([1,7,0],[(1,140)],[(0,88)]),([4,7,0],[(1,140),(0,133)],[(0,85)]),
   ([3,2,2],[(1,135)],[(0,26)]),([4,2,2],[(1,135)],[(0,105)]),([2,3,1,4],[(1,111)],[(0,27)]),
   ([3,1,4,2],[(0,111)],[(2,105),(0,94),(1,21)]),([6,3,1,4],[(0,109),(0,135),(1,117)],[(1,111),(0,95)]),
   ([3,6,4,1],[(0,36),(0,86)],[(2,117),(1,109),(0,26)]),([1,6,1,7],[(0,116),(0,117),(1,117)],[(0,148),(0,145)]),
   ([0,3,3,4],[(0,136)],[(1,149),(0,29)]),([6,1,7,5,7],[(0,132),(2,133),(1,117),(2,105)],[(0,150),(0,25)]),
   ([1,6,1,6],[(0,101),(1,135),(2,117),(0,138)],[(0,148)]),([0,4,6,4],[(0,137)],[(1,152),(0,128)]),
   ([3,6,1,6],[(1,153)],[(0,113)]),([4,1,1,6],[(0,117),(1,117),(0,149)],[(1,91),(0,105),(0,148)]),
   ([5,3,4,5],[(2,25)],[(0,118)]),([6,5,3],[(1,156)],[(0,126)]),([0,4,6,1,5],[(2,157)],[(0,130),(1,155)]),
   ([6,1,5,7],[(0,123)],[(0,157)]),([5,3,2],[(0,156)],[(1,26)]),([2,3,4,0],[(0,27)],[(1,119)]),
   ([0,4,0,2],[(0,158)],[(1,161),(0,128)]),([4,0,4],[(0,161)],[(0,144)]),
   ([7,2,4,0],[(0,125)],[(2,161),(1,135),(0,140),(1,24)]),([3,6,0,2],[(0,99)],[(0,164),(1,161),(0,26),(0,105)]),
   ([0,3,6],[(1,164)],[(0,81)]),([0,3,4,4],[(0,147)],[(0,166),(1,24)]),([2,1,4],[(0,159)],[(0,167)]),
   ([2,1,3],[(0,129)],[(0,167),(0,109),(0,135)]),([1,4,6],[(0,169)],[(0,155)]),
   ([0,4,6,1,3],[(0,92),(1,167)],[(0,170),(1,117),(0,27),(0,133)]),([3,1,4],[(0,111)],[(1,169),(0,143)]),
   ([4,7,2],[(0,172),(0,135)],[(0,146)]),([0,4,6],[(0,170)],[(0,173)]),([2,4,4],[(0,174)],[(0,163)]),
   ([6,2,4],[(1,174),(0,153)],[(0,162)]),([3,4,6,6],[(1,176)],[(0,154)]),([0,2,4],[(0,128)],[(1,174),(0,29)]),
   ([3,4,6,2],[(1,178),(0,164),(1,105)],[(0,177)]),([1,3,1,6],[(1,179),(0,91),(0,167)],[(0,151)]),
   ([1,6,2,0],[(1,180),(1,140),(0,141)],[(0,165)]),([3,1,6],[(0,181),(0,96)],[(0,179),(1,180)]),
   ([2,0,6,4],[(0,103),(1,178)],[(1,182),(0,167),(0,23)]),([6,6,4],[(0,171)],[(0,183)]),
   ([1,2,5],[(0,142)],[(0,184),(0,25)]),([2,7,2],[(0,134)],[(1,185)]),([3,1],[(0,181)],[(0,186),(0,167)]),
   ([1,6,4],[(0,187)],[(0,175),(0,187),(0,180)]),([0,6,4],[(0,182)],[(1,188)]),([6,1,7],[(1,189)],[(0,150)]),
   ([1,6,1],[(0,187)],[(0,148),(0,174),(0,187)]),([6,1,5],[(0,191)],[(0,157)]),
   ([6,5,7],[(0,80),(1,186)],[(0,192),(0,168),(0,188)]),([0,2,7],[(0,193)],[(0,168),(0,188)]),
   ([0,0,2],[(0,98)],[(1,193)]),([6,0,7],[(0,195),(1,194)],[(0,190)]),
   ([1,6,0],[(0,90),(0,193)],[(0,187),(0,195),(0,196)]),([0,7],[(0,196)],[(1,197),(0,173)]),
   ([6,4],[(1,198),(0,191)],[(0,188),(0,197),(0,198)]),([6,5],[(0,199)],[(0,192),(0,193),(0,197),(0,198)]),
   ([1,5,2],[(0,160)],[(0,200),(0,184),(0,198)]),([1,5],[(1,201)],[(0,200)]),
   ([6,6],[(0,199),(1,199),(0,202)],[(0,183)]),([1,2],[(0,203)],[(0,184),(0,198),(0,203)]),
   ([0,2],[(1,204)],[(0,193),(0,197),(0,198),(0,203)])]

lemma cube_check : ((run base cubeCert).any fun S =>
    decide (([3,1,3,7,6,6,4,0,3,1,3,7,6,6,4,0,3,1,3,7,6,6,4,0], []) ∈ S)) = true := by decide +kernel

lemma triv_check : ∀ p ∈ [(([0] : Word), ([] : Word)), ([2], []), ([4], [1]), ([6], [1])],
    ((run (base ++ [([3,1,3,7,6,6,4,0], [])]) trivCert).any fun S => decide (p ∈ S)) = true := by
  decide +kernel

/-- The seven relations in a group. -/
structure Rel {H : Type*} [Group H] (a b c d : H) : Prop where
  h1 : d * c * b * c⁻¹ * d⁻¹ * b * a * b⁻¹ * a⁻¹ ^ 2 = 1
  h2 : c * d * c⁻¹ * d⁻¹ * a⁻¹ * b⁻¹ * a * c * d * b⁻¹ ^ 2 = 1
  h3 : b * a * b * d * b ^ 2 * d⁻¹ * c⁻¹ * a⁻¹ ^ 2 * c⁻¹ * d⁻¹ = 1
  h4 : d * c * d * b⁻¹ * d⁻¹ * a⁻¹ * c⁻¹ * d * b ^ 2 * d⁻¹ * c⁻¹ * a⁻¹ = 1
  h5 : d * c * d * a * c * d * b⁻¹ ^ 2 * d⁻¹ * a⁻¹ * b⁻¹ * d⁻¹ * c⁻¹ = 1
  h6 : d * c * a * b * d⁻¹ * b⁻¹ ^ 2 * d⁻¹ * a * c * d * b⁻¹ ^ 2 = 1
  h7 : b * a * d * c * b⁻¹ * d⁻¹ * a⁻¹ * c⁻¹ * a * c * d * b⁻¹ ^ 2 * d⁻¹ = 1

variable {H : Type*} [Group H] {a b c d : H}

lemma good_base (h : Rel a b c d) : Good a b c d base := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have aux : ∀ x y z : H, z = 1 → x * y⁻¹ = z → x = y := fun x y z hz h => by
    rw [hz] at h; exact mul_inv_eq_one.1 h
  intro p hp
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals (simp [ev, letter]; done)
  · refine aux _ _ _ h1 ?_; simp [ev, letter, mul_assoc, pow_two]
  · refine aux _ _ _ h2 ?_; simp [ev, letter, mul_assoc, pow_two]
  · refine aux _ _ _ h3 ?_; simp [ev, letter, mul_assoc, pow_two]
  · refine aux _ _ _ h4 ?_; simp [ev, letter, mul_assoc, pow_two]
  · refine aux _ _ _ h5 ?_; simp [ev, letter, mul_assoc, pow_two]
  · refine aux _ _ _ h6 ?_; simp [ev, letter, mul_assoc, pow_two]
  · refine aux _ _ _ h7 ?_; simp [ev, letter, mul_assoc, pow_two]

lemma ev_t (a b c d : H) : ev a b c d [3,1,3,7,6,6,4,0] = (d * b * a * b)⁻¹ * (d ^ 2 * c * a) := by
  simp [ev, letter, mul_assoc, pow_two]

/-- The relations force `t³ = 1`. -/
lemma cube (h : Rel a b c d) : ((d * b * a * b)⁻¹ * (d ^ 2 * c * a)) ^ 3 = 1 := by
  have := cert_sound a b c d base cubeCert (good_base h) _ cube_check
  rw [← ev_t, pow_succ, pow_two, ← ev_append, ← ev_append]
  simpa [ev] using this

/-- The relations together with `t = 1` force all generators to be trivial. -/
lemma collapse (h : Rel a b c d) (ht : (d * b * a * b)⁻¹ * (d ^ 2 * c * a) = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have hg : Good a b c d (base ++ [([3,1,3,7,6,6,4,0], [])]) := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact good_base h p hp
    · rw [List.mem_singleton.1 hp]
      simp only
      rw [ev_t, ht]
      simp [ev]
  have key := fun p hp => cert_sound a b c d _ trivCert hg p (triv_check p hp)
  have ha := key ([0], []) (by simp)
  have hb := key ([2], []) (by simp)
  have hc := key ([4], [1]) (by simp)
  have hd := key ([6], [1]) (by simp)
  simp only [ev, letter, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ha hb hc hd
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [hc, ha, inv_one]
  · rw [hd, ha, inv_one]

open OMA.S_mo_513707_c2 in
/-- The relations hold for the images of the generators under every homomorphism. -/
lemma rel_map (f : G →* H) :
    Rel (f (PresentedGroup.of 0)) (f (PresentedGroup.of 1)) (f (PresentedGroup.of 2)) (f (PresentedGroup.of 3)) := by
  have h : ∀ r ∈ relators, f (PresentedGroup.mk relators r) = 1 := fun r hr => by
    rw [PresentedGroup.one_of_mem hr, map_one]
  constructor
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inl rfl)
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inr (Or.inl rfl))
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inr (Or.inr (Or.inl rfl)))
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · simpa [PresentedGroup.of, a, b, c, d] using h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

open OMA.S_mo_513707_c2 in
lemma map_t (f : G →* H) : f t =
    (f (PresentedGroup.of 3) * f (PresentedGroup.of 1) * f (PresentedGroup.of 0) * f (PresentedGroup.of 1))⁻¹ *
      (f (PresentedGroup.of 3) ^ 2 * f (PresentedGroup.of 2) * f (PresentedGroup.of 0)) := by
  simp only [t, map_mul, map_inv, map_pow, PresentedGroup.of, a, b, c, d]

open OMA.S_mo_513707_c2 in
/-- A homomorphism that kills `t` is trivial. -/
lemma trivial_of_map_t (f : G →* H) (ht : f t = 1) (g : G) : f g = 1 := by
  rw [map_t] at ht
  obtain ⟨h0, h1, h2, h3⟩ := collapse (rel_map f) ht
  have : f = 1 := by
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    exacts [h0, h1, h2, h3]
  rw [this, MonoidHom.one_apply]

end TorsionCheck

open TorsionCheck OMA.S_mo_513707_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_513707_c2.main := by
  have h3 : t ^ 3 = 1 := by
    have h := cube (rel_map (MonoidHom.id G))
    rw [← map_t] at h
    exact h
  have h1 : t = 1 → Subsingleton G := fun ht =>
    ⟨fun x y => (trivial_of_map_t (MonoidHom.id G) ht x).trans (trivial_of_map_t (MonoidHom.id G) ht y).symm⟩
  refine ⟨h3, ?_, fun hn => ?_, fun h => h1 (h t ?_), fun h g _ => Subsingleton.elim _ _⟩
  · rw [eq_top_iff]
    intro g _
    refine (QuotientGroup.eq_one_iff g).1 (trivial_of_map_t (QuotientGroup.mk' (Subgroup.normalClosure {t})) ?_ g)
    exact (QuotientGroup.eq_one_iff t).2 (Subgroup.subset_normalClosure rfl)
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime h3 fun ht => not_subsingleton G (h1 ht)
  · exact isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, h3⟩
