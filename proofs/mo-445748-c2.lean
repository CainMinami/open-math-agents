import OMAStatements.S_mo_445748_c2

/-!
The example was obtained by taking a connected sum of the Regina closed
nonorientable census triangulation gvLQQcedffefqsqsqjs with S² × S¹,
simplifying, then ordering the tetrahedra compatibly. The tables below
are checked directly, independently of this description or any census data.
The two connectivity proofs propagate equalities along spanning trees.
-/

open OMA.S_mo_445748_c2

namespace MO445748

private def space : Gluing 12 where
  edges := ![(0, 1, 0), (0, 2, 1), (1, 2, 0), (0, 1, 0),
    (0, 1, 0), (3, 4, 5), (3, 5, 6), (4, 5, 7),
    (5, 6, 7), (7, 8, 6), (7, 4, 8), (4, 8, 3),
    (8, 6, 3), (3, 9, 3), (4, 6, 9), (7, 9, 7),
    (9, 4, 6), (3, 5, 6), (10, 6, 6), (0, 11, 6),
    (0, 0, 10), (1, 1, 10), (3, 3, 10), (12, 3, 1)]
  faces := ![(3, 2, 1, 0), (4, 2, 1, 4), (8, 7, 6, 5),
    (12, 11, 9, 10), (13, 12, 14, 11), (15, 8, 14, 7),
    (17, 16, 5, 13), (9, 16, 10, 15), (18, 19, 19, 20),
    (20, 21, 0, 3), (18, 6, 17, 22), (21, 22, 23, 23)]

private def twist : Edge 12 → ℤ :=
  ![1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1]

private def orientation : Fin 12 → ℤ :=
  ![1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1]

private def alpha : Edge 12 → ℤ :=
  ![-1, -2, -3, 1, 0, 1, 0, 1, 1, 0, 0, -1, -1]

private def halfSquare : Face 12 → ℤ :=
  ![1, 1, 1, 1, 1, -1, 0, 0, -1, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -2]

private def adjustment : Edge 12 → ℤ :=
  ![0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1]

/-- In each row, the negative and positive occurrences of a triangle. -/
private def occurrences (f : Face 12) (b : Bool) : Fin 12 × Fin 4 :=
  let row : Face 12 → (Fin 12 × Fin 4) × (Fin 12 × Fin 4) :=
    ![((0, 3), (9, 2)), ((1, 2), (0, 2)), ((0, 1), (1, 1)),
    ((9, 3), (0, 0)), ((1, 0), (1, 3)), ((2, 3), (6, 2)),
    ((10, 1), (2, 2)), ((2, 1), (5, 3)), ((2, 0), (5, 1)),
    ((3, 2), (7, 0)), ((7, 2), (3, 3)), ((4, 3), (3, 1)),
    ((4, 1), (3, 0)), ((6, 3), (4, 0)), ((5, 2), (4, 2)),
    ((5, 0), (7, 3)), ((6, 1), (7, 1)), ((6, 0), (10, 2)),
    ((10, 0), (8, 0)), ((8, 1), (8, 2)), ((8, 3), (9, 0)),
    ((9, 1), (11, 0)), ((10, 3), (11, 1)), ((11, 2), (11, 3))]
  if b then (row f).2 else (row f).1

private theorem edgeLinks : CircleLinks space := by
  constructor
  · intro e
    fin_cases e
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨13, by decide⟩
    · exact ⟨18, by decide⟩
    · exact ⟨19, by decide⟩
    · exact ⟨23, by decide⟩
  intro s h
  have h0_0 : (s 1).1 = (s 0).1 := (h 0).1
  have h9_0 : (s 0).1 = (s 3).1 := (h 9).1
  have h1_0 : (s 1).1 = (s 4).1 := (h 1).1
  have h0_3 : (s 3).1 = (s 0).2.2 := (h 0).2.2.2.1
  have h1_3 : (s 4).1 = (s 4).2.2 := (h 1).2.2.2.1
  have h9_4 : (s 20).2.1 = (s 0).2.2 := (h 9).2.2.2.2.1
  have h1_5 : (s 4).2.2 = (s 2).2.2 := (h 1).2.2.2.2.2
  have h8_1 : (s 19).1 = (s 20).2.1 := (h 8).2.1
  have h0_5 : (s 3).2.2 = (s 2).2.2 := (h 0).2.2.2.2.2
  have h8_0 : (s 19).1 = (s 20).1 := (h 8).1
  have h0_1 : (s 2).1 = (s 0).2.1 := (h 0).2.1
  have h9_2 : (s 21).2.1 = (s 0).2.1 := (h 9).2.2.1
  have h1_1 : (s 2).1 = (s 4).2.1 := (h 1).2.1
  have h11_4 : (s 21).2.1 = (s 23).2.2 := (h 11).2.2.2.2.1
  have h1_4 : (s 4).2.1 = (s 1).2.2 := (h 1).2.2.2.2.1
  have h11_3 : (s 21).1 = (s 23).2.2 := (h 11).2.2.2.1
  have h0_4 : (s 3).2.1 = (s 1).2.2 := (h 0).2.2.2.2.1
  have h0_2 : (s 2).2.1 = (s 1).2.1 := (h 0).2.2.1
  have h2_0 : (s 6).1 = (s 5).1 := (h 2).1
  have h6_0 : (s 5).1 = (s 13).1 := (h 6).1
  have h10_1 : (s 6).1 = (s 22).2.1 := (h 10).2.1
  have h4_3 : (s 13).1 = (s 11).2.2 := (h 4).2.2.2.1
  have h11_2 : (s 22).2.1 = (s 23).2.1 := (h 11).2.2.1
  have h3_5 : (s 12).2.2 = (s 11).2.2 := (h 3).2.2.2.2.2
  have h11_1 : (s 22).1 = (s 23).2.1 := (h 11).2.1
  have h4_5 : (s 13).2.2 = (s 12).2.2 := (h 4).2.2.2.2.2
  have h10_0 : (s 17).1 = (s 22).1 := (h 10).1
  have h2_1 : (s 7).1 = (s 5).2.1 := (h 2).2.1
  have h6_2 : (s 16).2.1 = (s 5).2.1 := (h 6).2.2.1
  have h5_0 : (s 14).1 = (s 7).1 := (h 5).1
  have h7_2 : (s 16).2.1 = (s 10).2.1 := (h 7).2.2.1
  have h4_0 : (s 14).1 = (s 11).1 := (h 4).1
  have h2_3 : (s 8).1 = (s 5).2.2 := (h 2).2.2.2.1
  have h6_4 : (s 17).2.1 = (s 5).2.2 := (h 6).2.2.2.2.1
  have h5_1 : (s 8).1 = (s 7).2.1 := (h 5).2.1
  have h10_2 : (s 6).2.1 = (s 17).2.1 := (h 10).2.2.1
  have h2_4 : (s 8).2.1 = (s 6).2.2 := (h 2).2.2.2.2.1
  have h10_5 : (s 18).2.2 = (s 6).2.2 := (h 10).2.2.2.2.2
  have h5_2 : (s 8).2.1 = (s 14).2.1 := (h 5).2.2.1
  have h8_5 : (s 18).2.2 = (s 19).2.2 := (h 8).2.2.2.2.2
  have h4_2 : (s 12).2.1 = (s 14).2.1 := (h 4).2.2.1
  have h8_4 : (s 18).2.1 = (s 19).2.2 := (h 8).2.2.2.2.1
  have h3_4 : (s 12).2.1 = (s 9).2.2 := (h 3).2.2.2.2.1
  have h10_4 : (s 18).2.1 = (s 17).2.2 := (h 10).2.2.2.2.1
  have h7_5 : (s 9).2.2 = (s 16).2.2 := (h 7).2.2.2.2.2
  have h2_5 : (s 8).2.2 = (s 7).2.2 := (h 2).2.2.2.2.2
  have h5_3 : (s 15).1 = (s 7).2.2 := (h 5).2.2.2.1
  have h5_5 : (s 15).2.2 = (s 8).2.2 := (h 5).2.2.2.2.2
  have h7_0 : (s 10).1 = (s 15).1 := (h 7).1
  have h7_3 : (s 9).1 = (s 15).2.2 := (h 7).2.2.2.1
  have h3_2 : (s 11).2.1 = (s 9).2.1 := (h 3).2.2.1
  have h7_4 : (s 9).2.1 = (s 10).2.2 := (h 7).2.2.2.2.1
  have h4_1 : (s 12).1 = (s 11).2.1 := (h 4).2.1
  have h4_4 : (s 13).2.1 = (s 14).2.2 := (h 4).2.2.2.2.1
  have h6_1 : (s 16).1 = (s 13).2.1 := (h 6).2.1
  have h5_4 : (s 15).2.1 = (s 14).2.2 := (h 5).2.2.2.2.1
  have h8_3 : (s 18).1 = (s 20).2.2 := (h 8).2.2.2.1
  have h10_3 : (s 18).1 = (s 22).2.2 := (h 10).2.2.2.1
  have h9_5 : (s 20).2.2 = (s 21).2.2 := (h 9).2.2.2.2.2
  refine ⟨![(s 0).1, (s 0).2.1, (s 1).2.1, (s 5).1,
    (s 5).2.1, (s 5).2.2, (s 6).2.2, (s 7).2.2,
    (s 9).2.1, (s 13).2.1, (s 18).1, (s 19).2.1,
    (s 23).1], ?_⟩
  intro f
  fin_cases f
  · exact Prod.ext (rfl) (Prod.ext (rfl) (h0_3.symm.trans (h9_0.symm)))
  · exact Prod.ext (h0_0) (Prod.ext (rfl) (h1_4.symm.trans (h1_1.symm.trans (h0_1))))
  · exact Prod.ext (h0_1) (Prod.ext (h0_2) (h1_5.symm.trans (h1_3.symm.trans (h1_0.symm.trans (h0_0)))))
  · exact Prod.ext (h9_0.symm) (Prod.ext (h0_4.trans (h1_4.symm.trans (h1_1.symm.trans (h0_1)))) (h0_5.trans (h1_5.symm.trans (h1_3.symm.trans (h1_0.symm.trans (h0_0))))))
  · exact Prod.ext (h1_0.symm.trans (h0_0)) (Prod.ext (h1_1.symm.trans (h0_1)) (h1_3.symm.trans (h1_0.symm.trans (h0_0))))
  · exact Prod.ext (rfl) (Prod.ext (rfl) (rfl))
  · exact Prod.ext (h2_0) (Prod.ext (h10_2.trans (h6_4)) (rfl))
  · exact Prod.ext (h2_1) (Prod.ext (h5_1.symm.trans (h2_3)) (rfl))
  · exact Prod.ext (h2_3) (Prod.ext (h2_4) (h2_5))
  · exact Prod.ext (h7_3.trans (h5_5.trans (h2_5))) (Prod.ext (rfl) (h3_4.symm.trans (h4_2.trans (h5_2.symm.trans (h2_4)))))
  · exact Prod.ext (h7_0.trans (h5_3)) (Prod.ext (h7_2.symm.trans (h6_2)) (h7_4.symm))
  · exact Prod.ext (h4_0.symm.trans (h5_0.trans (h2_1))) (Prod.ext (h3_2) (h4_3.symm.trans (h6_0.symm)))
  · exact Prod.ext (h4_1.trans (h3_2)) (Prod.ext (h4_2.trans (h5_2.symm.trans (h2_4))) (h3_5.trans (h4_3.symm.trans (h6_0.symm))))
  · exact Prod.ext (h6_0.symm) (Prod.ext (rfl) (h4_5.trans (h3_5.trans (h4_3.symm.trans (h6_0.symm)))))
  · exact Prod.ext (h5_0.trans (h2_1)) (Prod.ext (h5_2.symm.trans (h2_4)) (h4_4.symm))
  · exact Prod.ext (h5_3) (Prod.ext (h5_4.trans (h4_4.symm)) (h5_5.trans (h2_5)))
  · exact Prod.ext (h6_1) (Prod.ext (h6_2) (h7_5.symm.trans (h3_4.symm.trans (h4_2.trans (h5_2.symm.trans (h2_4))))))
  · exact Prod.ext (h10_0.trans (h11_1.trans (h11_2.symm.trans (h10_1.symm.trans (h2_0))))) (Prod.ext (h6_4) (h10_4.symm.trans (h8_4.trans (h8_5.symm.trans (h10_5)))))
  · exact Prod.ext (rfl) (Prod.ext (h8_4.trans (h8_5.symm.trans (h10_5))) (h10_5))
  · exact Prod.ext (h8_1.trans (h9_4.trans (h0_3.symm.trans (h9_0.symm)))) (Prod.ext (rfl) (h8_5.symm.trans (h10_5)))
  · exact Prod.ext (h8_0.symm.trans (h8_1.trans (h9_4.trans (h0_3.symm.trans (h9_0.symm))))) (Prod.ext (h9_4.trans (h0_3.symm.trans (h9_0.symm))) (h8_3.symm))
  · exact Prod.ext (h11_3.trans (h11_4.symm.trans (h9_2))) (Prod.ext (h9_2) (h9_5.symm.trans (h8_3.symm)))
  · exact Prod.ext (h11_1.trans (h11_2.symm.trans (h10_1.symm.trans (h2_0)))) (Prod.ext (h10_1.symm.trans (h2_0)) (h10_3.symm))
  · exact Prod.ext (rfl) (Prod.ext (h11_2.symm.trans (h10_1.symm.trans (h2_0))) (h11_4.symm.trans (h9_2)))

private theorem vertexLink : ConnectedLink space := by
  intro p q h
  have h6_1 : q 3 = p 6 := (h 6).2.1
  have h8_0 : p 5 = p 6 := (h 8).1
  have h9_1 : q 7 = p 6 := (h 9).2.1
  have h12_0 : p 8 = p 6 := (h 12).1
  have h14_0 : p 4 = p 6 := (h 14).1
  have h16_1 : q 9 = p 6 := (h 16).2.1
  have h18_0 : p 10 = p 6 := (h 18).1
  have h18_1 : q 10 = p 6 := (h 18).2.1
  have h19_1 : q 0 = p 6 := (h 19).2.1
  have h11_2 : q 8 = q 3 := (h 11).2.2
  have h12_2 : q 6 = q 3 := (h 12).2.2
  have h13_1 : q 3 = p 3 := (h 13).2.1
  have h23_2 : q 3 = q 1 := (h 23).2.2
  have h7_2 : q 5 = q 7 := (h 7).2.2
  have h15_1 : q 7 = p 7 := (h 15).2.1
  have h16_0 : p 9 = p 4 := (h 16).1
  have h0_1 : q 0 = p 0 := (h 0).2.1
  have h1_1 : q 0 = p 1 := (h 1).2.1
  have h2_2 : q 2 = q 0 := (h 2).2.2
  have h10_2 : q 4 = q 8 := (h 10).2.2
  have h19_2 : q 11 = q 6 := (h 19).2.2
  have h23_0 : p 12 = p 3 := (h 23).1
  have h1_0 : p 0 = p 2 := (h 1).1
  have h19_0 : p 0 = p 11 := (h 19).1
  have h23_1 : q 12 = p 1 := (h 23).2.1
  refine ⟨p 6, ?_⟩
  intro e
  fin_cases e
  · exact ⟨h0_1.symm.trans (h19_1), h19_1⟩
  · exact ⟨h1_1.symm.trans (h19_1), h23_2.symm.trans (h6_1)⟩
  · exact ⟨h1_0.symm.trans (h0_1.symm.trans (h19_1)), h2_2.trans (h19_1)⟩
  · exact ⟨h13_1.symm.trans (h6_1), h6_1⟩
  · exact ⟨h14_0, h10_2.trans (h11_2.trans (h6_1))⟩
  · exact ⟨h8_0, h7_2.trans (h9_1)⟩
  · exact ⟨rfl, h12_2.trans (h6_1)⟩
  · exact ⟨h15_1.symm.trans (h9_1), h9_1⟩
  · exact ⟨h12_0, h11_2.trans (h6_1)⟩
  · exact ⟨h16_0.trans (h14_0), h16_1⟩
  · exact ⟨h18_0, h18_1⟩
  · exact ⟨h19_0.symm.trans (h0_1.symm.trans (h19_1)), h19_2.trans (h12_2.trans (h6_1))⟩
  · exact ⟨h23_0.trans (h13_1.symm.trans (h6_1)), h23_1.trans (h1_1.symm.trans (h19_1))⟩

private theorem manifold : ClosedThreeManifold space twist := by
  refine ⟨by decide, ?_, edgeLinks, vertexLink, by decide, ?_, orientation,
    by decide, occurrences, ?_, ?_⟩
  · intro t
    fin_cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro f
    fin_cases f <;> rfl
  · intro t i
    fin_cases t <;> fin_cases i <;> rfl
  · intro f b
    fin_cases f <;> cases b <;> rfl

/-- Edge 0 has trivial transport and evaluates to -1. -/
private theorem primitiveAlpha : Primitive space twist alpha := by
  rintro m hm b _ ⟨v, hv⟩
  have eq : (-1 : ℤ) = m * b 0 + (1 - 1) * v := hv 0
  have hd : m ∣ (-1 : ℤ) := ⟨b 0, by simpa using eq⟩
  have h1 : m ∣ (1 : ℤ) := by simpa using hd
  exact (not_le.mpr hm) (Int.le_of_dvd (by decide) h1)

/-- Faces 14 and 16 force the value on edge 9 to vanish. Face 13
would then require twice an integer to equal -1. -/
private theorem nonzero :
    ¬ ∃ g, cupSquare space twist alpha = coboundary space g := by
  rintro ⟨g, hg⟩
  have h13 : (-1 : ℤ) = g 3 - g 9 + g 3 := congrFun hg 13
  have h14 : (0 : ℤ) = g 9 - g 6 + g 4 := congrFun hg 14
  have h16 : (0 : ℤ) = g 6 - g 4 + g 9 := congrFun hg 16
  omega

end MO445748

open MO445748

theorem OMA.solution : type_of% @OMA.S_mo_445748_c2.main := by
  refine ⟨12, space, twist, alpha, manifold, ?_, primitiveAlpha, ?_, nonzero,
    halfSquare, adjustment, ?_, ?_⟩
  · intro f
    fin_cases f <;> rfl
  · intro t
    fin_cases t <;> rfl
  · intro t
    fin_cases t <;> rfl
  · intro f
    fin_cases f <;> rfl
