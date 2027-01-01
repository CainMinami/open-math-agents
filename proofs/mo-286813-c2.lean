import OMAStatements.S_mo_286813_c2

open OMA.S_mo_286813_c2
open WeierstrassCurve WeierstrassCurve.Projective

namespace ChordExample
noncomputable section

def word : FreeMagma (Fin 4) :=
  let a := FreeMagma.of (0 : Fin 4)
  let b := FreeMagma.of (1 : Fin 4)
  let c := FreeMagma.of (2 : Fin 4)
  let d := FreeMagma.of (3 : Fin 4)
  ((a * b) * (c * d)) * ((a * c) * (b * d))

def G : Cubic ℂ 4 :=
  [(1,0,0,1),(1,0,0,2),(1,1,1,2),(1,2,2,3),(1,3,3,1)]

def basisPts : Fin 4 → Vec ℂ 4 :=
  fun i j => if i = j then 1 else 0

lemma witness : value G basisPts word ≠ 0 := by
  have hab : chord G (basisPts 0) (basisPts 1) = basisPts 1 := by
    simp +decide [chord, polar, G, basisPts]
  have hcd : chord G (basisPts 2) (basisPts 3) = basisPts 3 := by
    simp +decide [chord, polar, G, basisPts]
  have hac : chord G (basisPts 0) (basisPts 2) = basisPts 2 := by
    simp +decide [chord, polar, G, basisPts]
  have hbd : chord G (basisPts 1) (basisPts 3) = -basisPts 1 := by
    simp +decide [chord, polar, G, basisPts]
  have hcb : chord G (basisPts 2) (-basisPts 1) = -basisPts 2 := by
    simp +decide [chord, polar, G, basisPts]
  change chord G (chord G (chord G (basisPts 0) (basisPts 1)) (chord G (basisPts 2) (basisPts 3)))
    (chord G (chord G (basisPts 0) (basisPts 2)) (chord G (basisPts 1) (basisPts 3))) ≠ 0
  rw [hab, hcd, hac, hbd, hcb]
  intro h
  have := congrFun h 2
  simp +decide [chord, polar, G, basisPts] at this

def F : Cubic ℂ 3 := [(1,1,1,2),(-1,0,0,0),(-1,2,2,2)]
def W : Projective ℂ := ⟨0,0,0,0,1⟩

lemma deriv (p q : Vec ℂ 3) : polar F p q =
    -3 * p 0 ^ 2 * q 0 + 2 * p 1 * p 2 * q 1 + (p 1 ^ 2 - 3 * p 2 ^ 2) * q 2 := by
  simp [polar, F]
  ring

lemma regular (p : Vec ℂ 3) (hp : p ≠ 0) :
    -3 * p 0 ^ 2 ≠ 0 ∨ 2 * p 1 * p 2 ≠ 0 ∨ p 1 ^ 2 - 3 * p 2 ^ 2 ≠ 0 := by
  by_contra! h
  rcases h with ⟨hx, hy, hz⟩
  norm_num at hx hy
  apply hp
  rcases hy with h | h
  · rw [h] at hz
    norm_num at hz
    funext i
    fin_cases i <;> simp_all
  · rw [h] at hz
    norm_num at hz
    funext i
    fin_cases i <;> simp_all

lemma smoothF : Smooth F := by
  intro p hp
  rcases regular p hp.1 with h | h | h
  · exact ⟨![1,0,0], by simpa [deriv] using h⟩
  · exact ⟨![0,1,0], by simpa [deriv] using h⟩
  · exact ⟨![0,0,1], by simpa [deriv] using h⟩

lemma liftPt (p : Vec ℂ 3) (hp : OnCubic F p) : ∃ A : W.Point, A.point = ⟦p⟧ := by
  refine ⟨Point.mk (point := ⟦p⟧) ?_, rfl⟩
  rw [nonsingularLift_iff, nonsingular_iff, equation_iff]
  constructor
  · have he := hp.2
    simp [F, form] at he
    simp [W]
    linear_combination he
  · simpa [W] using regular p hp.1

lemma formula (p q : Vec ℂ 3) : chord F p q = W.neg (W.addXYZ p q) := by
  funext i
  fin_cases i <;>
    simp [chord, deriv, Projective.neg, addXYZ, addX, addY, negY, negAddY, addZ, W] <;> ring

lemma collapsed {p q : Vec ℂ 3} (h : p ≈ q) : chord F p q = 0 := by
  rcases h with ⟨u, rfl⟩
  change chord F ((u : ℂ) • q) q = 0
  funext i
  simp [chord, deriv]
  ring

def Rep (p : Vec ℂ 3) (A : W.Point) : Prop := p = 0 ∨ A.point = ⟦p⟧

lemma combine {p q : Vec ℂ 3} {A B : W.Point} (ha : Rep p A) (hb : Rep q B) :
    Rep (chord F p q) (-(A + B)) := by
  rcases ha with rfl | ha
  · left
    simp [chord, deriv]
  rcases hb with rfl | hb
  · left
    simp [chord, deriv]
  by_cases h : p ≈ q
  · exact Or.inl (collapsed h)
  right
  rw [Point.neg_point, Point.add_point, ha, hb, addMap_eq, add_of_not_equiv h, negMap_eq, formula]

lemma impossible (x : Fin 4 → Vec ℂ 3) (hx : ∀ i, OnCubic F (x i)) :
    value F x word = 0 := by
  obtain ⟨A, ha⟩ := liftPt _ (hx 0)
  obtain ⟨B, hb⟩ := liftPt _ (hx 1)
  obtain ⟨C, hc⟩ := liftPt _ (hx 2)
  obtain ⟨D, hd⟩ := liftPt _ (hx 3)
  have a : Rep (x 0) A := Or.inr ha
  have b : Rep (x 1) B := Or.inr hb
  have c : Rep (x 2) C := Or.inr hc
  have d : Rep (x 3) D := Or.inr hd
  have l := combine (combine a b) (combine c d)
  have r := combine (combine a c) (combine b d)
  have eq : -(-(A+B) + -(C+D)) = -(-(A+C) + -(B+D)) := by abel
  rw [eq] at l
  change chord F (chord F (chord F (x 0) (x 1)) (chord F (x 2) (x 3)))
    (chord F (chord F (x 0) (x 2)) (chord F (x 1) (x 3))) = 0
  rcases l with l | l
  · rw [l]
    simp [chord, deriv]
  rcases r with r | r
  · rw [r]
    simp [chord, deriv]
  exact collapsed (Quotient.exact (l.symm.trans r))

end
end ChordExample

open ChordExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286813_c2.main) := by
  intro h
  have ex : GenerallyDefined F word := by
    refine h 4 word ?_ ℂ 3 F (by decide) ?_ smoothF
    · refine ⟨ℂ, inferInstance, inferInstance, 4, G, basisPts, ⟨fun _ => 1, ?_⟩, ?_, witness⟩
      · norm_num [form, G]
      · intro i
        constructor
        · intro he
          have := congrFun he i
          fin_cases i <;> norm_num [basisPts] at this
        · fin_cases i <;> simp +decide [basisPts, form, G]
    · exact ⟨![1,0,0], by norm_num [form, F, show (![1,0,0] : Fin 3 → ℂ) 2 = 0 from rfl]⟩
  have pt : OnCubic F ![0,1,0] := by
    constructor
    · intro he
      have := congrFun he 1
      norm_num at this
    · norm_num [form, F, show (![0,1,0] : Fin 3 → ℂ) 2 = 0 from rfl]
  obtain ⟨x, hx, _, hn⟩ := ex 1 ⟨fun _ => ![0,1,0], fun _ => pt, by simp⟩
  exact hn (impossible x hx)
