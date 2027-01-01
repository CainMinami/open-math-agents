import OMAStatements.S_oeis_a079438_c2

open OMA.S_oeis_a079438_c2 OMA.S_oeis_a079438_c2.Forest


private def examples26 : List Forest :=
  [(cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil),
   (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) nil) nil) (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) nil) nil) nil)) nil) nil) nil) nil) nil) nil) nil) nil),
   (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) nil) nil))))) nil) nil) nil) nil) nil) nil) nil),
   (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil) nil)))))))) nil) nil) nil) nil) nil) nil),
   (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil) nil))))))))))) nil) nil) nil) nil) nil),
   (cons (cons (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons nil nil) nil) nil) nil) nil)))))))))))))) nil) nil) nil) nil),
   (cons (cons (cons (cons (cons (cons (cons nil nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons nil nil) nil) nil) nil))))))))))))))))) nil) nil) nil),
   (cons (cons (cons (cons (cons nil nil) nil) (cons (cons (cons (cons (cons nil (cons (cons (cons nil nil) nil) nil)) nil) (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons nil nil) nil) (cons nil nil)) nil) nil)))))) nil) (cons (cons (cons nil nil) nil) nil))) nil) nil),
   (cons (cons (cons (cons (cons nil nil) nil) (cons nil (cons (cons (cons (cons (cons nil (cons nil (cons (cons (cons nil nil) nil) nil))) nil) (cons (cons (cons (cons (cons nil nil) nil) (cons nil (cons nil nil))) nil) nil)) nil) (cons nil (cons (cons (cons nil nil) nil) nil))))) nil) nil),
   (cons (cons (cons (cons (cons nil nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons nil nil) nil) nil)))))))))))))))))))) nil) nil),
   (cons (cons (cons nil nil) (cons (cons (cons nil (cons (cons nil nil) nil)) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons nil nil) (cons nil nil)) nil)))))))))))))) (cons (cons nil nil) nil))) nil),
   (cons (cons (cons nil nil) (cons nil (cons (cons (cons nil (cons nil (cons (cons nil nil) nil))) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons nil nil) (cons nil (cons nil nil))) nil)))))))))) (cons nil (cons (cons nil nil) nil))))) nil),
   (cons (cons (cons nil nil) (cons nil (cons nil (cons (cons (cons nil (cons nil (cons nil (cons (cons nil nil) nil)))) (cons nil (cons nil (cons nil (cons nil (cons (cons (cons nil nil) (cons nil (cons nil (cons nil nil)))) nil)))))) (cons nil (cons nil (cons (cons nil nil) nil))))))) nil),
   (cons (cons (cons nil nil) (cons nil (cons nil (cons nil (cons (cons (cons nil (cons nil (cons nil (cons nil (cons (cons nil nil) nil))))) (cons (cons (cons nil nil) (cons nil (cons nil (cons nil (cons nil nil))))) nil)) (cons nil (cons nil (cons nil (cons (cons nil nil) nil))))))))) nil),
   (cons (cons (cons nil nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons nil nil) nil))))))))))))))))))))))) nil),
   (cons nil (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil nil)) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) (cons nil nil))),
   (cons nil (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil nil)) nil) nil) nil) (cons (cons nil (cons (cons (cons (cons (cons nil nil) nil) nil) nil) (cons nil nil))) (cons (cons (cons (cons (cons nil (cons nil nil)) nil) nil) nil) nil))) nil) nil) nil) (cons nil nil))),
   (cons nil (cons (cons (cons (cons (cons (cons (cons nil (cons nil nil)) nil) nil) (cons (cons (cons (cons (cons (cons nil (cons (cons (cons (cons nil nil) nil) nil) (cons nil nil))) nil) nil) nil) nil) (cons (cons (cons (cons nil (cons nil nil)) nil) nil) nil))) nil) nil) (cons nil nil))),
   (cons nil (cons (cons (cons (cons (cons nil (cons nil nil)) nil) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons (cons (cons nil nil) nil) (cons nil nil))) nil) nil) nil) nil) nil) nil) nil) nil) (cons (cons (cons nil (cons nil nil)) nil) nil))) nil) (cons nil nil))),
   (cons nil (cons (cons (cons nil (cons nil nil)) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons (cons nil nil) (cons nil nil))) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) (cons (cons nil (cons nil nil)) nil))) (cons nil nil))),
   (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil (cons nil nil))) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) (cons nil (cons nil nil))))),
   (cons nil (cons nil (cons (cons (cons (cons (cons nil (cons nil (cons nil nil))) nil) (cons nil (cons (cons nil (cons nil (cons (cons (cons nil nil) nil) (cons nil (cons nil nil))))) (cons nil (cons (cons (cons nil (cons nil (cons nil nil))) nil) nil))))) nil) (cons nil (cons nil nil))))),
   (cons nil (cons nil (cons (cons (cons nil (cons nil (cons nil nil))) (cons nil (cons (cons (cons (cons (cons (cons nil (cons nil (cons (cons nil nil) (cons nil (cons nil nil))))) nil) nil) nil) nil) (cons nil (cons (cons nil (cons nil (cons nil nil))) nil))))) (cons nil (cons nil nil))))),
   (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil (cons nil (cons nil nil)))) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil nil))))))),
   (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil (cons nil (cons nil (cons nil nil))))) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil nil))))))))),
   (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil)))))) nil) nil) nil) nil) nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))))))),
   (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))) nil) nil) nil) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))))))))),
   (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons (cons (cons (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil)))))))) nil) nil) nil) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))))))))))),
   (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))))) (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))))))))))))),
   (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil (cons nil nil))))))))))))))))))))))))))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checks :
    ∀ t ∈ examples26, t.edges = 26 ∧ t.donaghey.donaghey = t := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem distinct26 : examples26.Nodup := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079438_c2.main) := by
  intro h
  let s : Finset Forest := ⟨examples26, distinct26⟩
  have sub : (s : Set Forest) ⊆ fixed 26 := by
    intro t ht
    exact checks t ht
  have bound := Set.encard_mono sub
  rw [h 26, Set.encard_coe_eq_coe_finsetCard] at bound
  have bad : s.card ≤ a 26 := by exact_mod_cast bound
  exact (by decide : ¬ (30 ≤ a 26)) bad
