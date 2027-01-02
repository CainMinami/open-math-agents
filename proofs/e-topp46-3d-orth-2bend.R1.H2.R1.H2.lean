import OMAReductions.R_e_topp46_3d_orth_2bend_R1_H2_R1

open SimpleGraph Finset OMA.S_e_topp46_3d_orth_2bend

namespace OMA_H2_Proof

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · omega

private lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))
  · omega

private lemma fin9_cases (x : Fin 9) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  · omega

/-! ### Part 1: Kernel-Verified 3D Orthogonal 2-Bend Drawing of K_{3,3,3} -/

private def k333Adj (u v : Fin 9) : Bool :=
  decide (u.val / 3 ≠ v.val / 3)

private def k333Pos : Fin 9 → Point :=
  ![![2, 6, 6], ![6, 10, 6], ![8, 4, 8], ![6, 2, 6], ![6, 6, 10], ![8, 8, 4], ![6, 6, 2], ![10, 6, 6], ![4, 8, 8]]

private def k333Nlinks : Fin 9 → Fin 9 → Fin 3 :=
  ![
    ![0, 0, 0, 2, 2, 2, 2, 0, 2],
    ![0, 0, 0, 2, 2, 2, 2, 2, 2],
    ![0, 0, 0, 2, 2, 2, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 2, 2, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def k333C : Fin 9 → Fin 9 → Point :=
  ![
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![2, 3, 6], ![2, 6, 11], ![2, 6, 4], ![1, 6, 6], ![0, 0, 0], ![2, 8, 6]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 10, 6], ![6, 7, 6], ![8, 10, 6], ![6, 10, 0], ![6, 11, 6], ![6, 10, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 2, 8], ![8, 6, 8], ![8, 4, 11], ![8, 4, 2], ![10, 4, 8], ![5, 4, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![6, 2, 3], ![6, 1, 6], ![6, 2, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![6, 0, 10], ![11, 6, 10], ![4, 6, 10]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 8, 2], ![10, 8, 4], ![4, 8, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

private def k333D : Fin 9 → Fin 9 → Point :=
  ![
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![6, 3, 6], ![6, 6, 11], ![8, 6, 4], ![1, 6, 2], ![0, 0, 0], ![2, 8, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 2, 6], ![6, 7, 10], ![8, 10, 4], ![6, 6, 0], ![10, 11, 6], ![4, 10, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 2, 6], ![6, 6, 8], ![8, 8, 11], ![8, 6, 2], ![10, 6, 8], ![5, 8, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![6, 6, 3], ![10, 1, 6], ![4, 2, 8]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![6, 0, 2], ![11, 6, 6], ![4, 8, 10]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![6, 8, 2], ![10, 6, 4], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

private def k333Ax : Fin 9 → Fin 9 → Fin 3 → Fin 3 :=
  ![
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 1], ![2, 0, 2], ![2, 0, 1], ![0, 2, 0], ![0, 0, 0], ![1, 2, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1, 2, 1], ![0, 2, 1], ![2, 1, 2], ![1, 0, 1], ![2, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 2, 0], ![1, 0, 2], ![2, 1, 2], ![2, 1, 0], ![0, 1, 2], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![2, 1, 2], ![1, 0, 1], ![2, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 2, 1], ![0, 2, 0], ![0, 1, 2]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![2, 0, 1], ![0, 1, 2], ![0, 2, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

private def linkA (u v : Fin 9) (s : Fin 3) : Point :=
  if s = 0 then k333Pos u else if s = 1 then k333C u v else k333D u v

private def linkB (u v : Fin 9) (s : Fin 3) : Point :=
  if s = k333Nlinks u v then k333Pos v else if s = 0 then k333C u v else k333D u v

private def boxApart (a1 b1 a2 b2 : Point) : Prop :=
  ∃ i : Fin 3, max (a1 i) (b1 i) < min (a2 i) (b2 i) ∨ max (a2 i) (b2 i) < min (a1 i) (b1 i)

private def boxMeet (a1 b1 a2 b2 q : Point) : Prop :=
  ∀ i : Fin 3,
    max (min (a1 i) (b1 i)) (min (a2 i) (b2 i)) = q i ∧
    min (max (a1 i) (b1 i)) (max (a2 i) (b2 i)) = q i

private def ValidK333 : Prop :=
  (∀ u i, 0 ≤ k333Pos u i ∧ k333Pos u i ≤ 11) ∧
  (∀ u v, u < v → k333Adj u v = true → ∀ s, s ≤ k333Nlinks u v →
    ∀ i, 0 ≤ linkA u v s i ∧ linkA u v s i ≤ 11 ∧ 0 ≤ linkB u v s i ∧ linkB u v s i ≤ 11) ∧
  (∀ u v, (∀ i, k333Pos u i = k333Pos v i) → u = v) ∧
  (∀ u v, u < v → k333Adj u v = true →
    (∀ s, s ≤ k333Nlinks u v →
      linkA u v s (k333Ax u v s) ≠ linkB u v s (k333Ax u v s) ∧
      ∀ i, i ≠ k333Ax u v s → linkA u v s i = linkB u v s i) ∧
    (1 ≤ k333Nlinks u v → k333Ax u v 0 ≠ k333Ax u v 1) ∧
    (k333Nlinks u v = 2 → k333Ax u v 1 ≠ k333Ax u v 2 ∧
      boxApart (linkA u v 0) (linkB u v 0) (linkA u v 2) (linkB u v 2))) ∧
  (∀ u v, u < v → k333Adj u v = true → ∀ w s, s ≤ k333Nlinks u v →
    (∀ i, min (linkA u v s i) (linkB u v s i) ≤ k333Pos w i ∧
      k333Pos w i ≤ max (linkA u v s i) (linkB u v s i)) → w = u ∨ w = v) ∧
  (∀ u v, u < v → k333Adj u v = true → ∀ x y, x < y → k333Adj x y = true → (u = x → v ≠ y) →
    ∀ s t, s ≤ k333Nlinks u v → t ≤ k333Nlinks x y →
      boxApart (linkA u v s) (linkB u v s) (linkA x y t) (linkB x y t) ∨
      ((u = x ∨ u = y) ∧ boxMeet (linkA u v s) (linkB u v s) (linkA x y t) (linkB x y t) (k333Pos u)) ∨
      ((v = x ∨ v = y) ∧ boxMeet (linkA u v s) (linkB u v s) (linkA x y t) (linkB x y t) (k333Pos v)))

private instance (a1 b1 a2 b2 : Point) : Decidable (boxApart a1 b1 a2 b2) := by
  unfold boxApart; infer_instance

private instance (a1 b1 a2 b2 q : Point) : Decidable (boxMeet a1 b1 a2 b2 q) := by
  unfold boxMeet; infer_instance

set_option synthInstance.maxSize 12000 in
private instance : Decidable ValidK333 := by
  unfold ValidK333; infer_instance

set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma valid_k333 : ValidK333 := by decide +kernel

private lemma segment_symm (a b : Point) : segment a b = segment b a := by
  ext p; simp only [segment, Set.mem_setOf_eq, min_comm, max_comm]

private lemma along_symm {a b : Point} {i : Fin 3} (h : Along a b i) : Along b a i :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

private lemma route_symm {a b : Point} {P : Set Point} (h : Route a b P) : Route b a P := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨c, i, j, h1, h2, hij, rfl⟩ | ⟨c, d, i, j, k, h1, h2, h3, hij, hjk, hdisj, rfl⟩
  · exact .inl ⟨i, along_symm hi, segment_symm a b⟩
  · refine .inr (.inl ⟨c, j, i, along_symm h2, along_symm h1, hij.symm, ?_⟩)
    rw [Set.union_comm, segment_symm a c, segment_symm c b]
  · refine .inr (.inr ⟨d, c, k, j, i, along_symm h3, along_symm h2, along_symm h1, hjk.symm, hij.symm, ?_, ?_⟩)
    · rw [segment_symm b d, segment_symm c a]; exact hdisj.symm
    · rw [segment_symm a c, segment_symm c d, segment_symm d b]
      ext p; simp only [Set.mem_union]; tauto

private lemma disjoint_of_boxApart {a1 b1 a2 b2 : Point} (h : boxApart a1 b1 a2 b2) :
    Disjoint (segment a1 b1) (segment a2 b2) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases h with ⟨i, hi | hi⟩
  · have := (hp1 i).2; have := (hp2 i).1; omega
  · have := (hp2 i).2; have := (hp1 i).1; omega

private lemma eq_of_boxMeet {a1 b1 a2 b2 q p : Point} (h : boxMeet a1 b1 a2 b2 q)
    (hp1 : p ∈ segment a1 b1) (hp2 : p ∈ segment a2 b2) : p = q := by
  funext i
  have h1 := hp1 i; have h2 := hp2 i; have hm := h i
  omega

private def k333PathRaw (u v : Fin 9) : Set Point :=
  if k333Nlinks u v = 0 then segment (k333Pos u) (k333Pos v)
  else if k333Nlinks u v = 1 then segment (k333Pos u) (k333C u v) ∪ segment (k333C u v) (k333Pos v)
  else segment (k333Pos u) (k333C u v) ∪ segment (k333C u v) (k333D u v) ∪ segment (k333D u v) (k333Pos v)

private def k333Path (u v : Fin 9) : Set Point :=
  if u < v then k333PathRaw u v else k333PathRaw v u

private lemma k333Path_symm (u v : Fin 9) : k333Path u v = k333Path v u := by
  unfold k333Path
  by_cases h : u < v
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
  · by_cases h2 : v < u
    · rw [if_neg h, if_pos h2]
    · have : u = v := le_antisymm (not_lt.mp h2) (not_lt.mp h)
      subst this; rfl

private lemma mem_k333PathRaw_iff {u v : Fin 9} {p : Point} :
    p ∈ k333PathRaw u v ↔ ∃ s : Fin 3, s ≤ k333Nlinks u v ∧ p ∈ segment (linkA u v s) (linkB u v s) := by
  unfold k333PathRaw
  rcases fin3_cases (k333Nlinks u v) with hnl | hnl | hnl
  · simp only [hnl, ↓reduceIte]
    constructor
    · intro hp; exact ⟨0, le_refl _, by simpa [linkA, linkB, hnl] using hp⟩
    · rintro ⟨s, hs, hp⟩
      rcases fin3_cases s with rfl | rfl | rfl
      · simpa [linkA, linkB, hnl] using hp
      · exact absurd hs (by decide)
      · exact absurd hs (by decide)
  · simp only [hnl, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    constructor
    · rintro (hp | hp)
      · exact ⟨0, by decide, by simpa [linkA, linkB, hnl] using hp⟩
      · exact ⟨1, by decide, by simpa [linkA, linkB, hnl] using hp⟩
    · rintro ⟨s, hs, hp⟩
      rcases fin3_cases s with rfl | rfl | rfl
      · exact .inl (by simpa [linkA, linkB, hnl] using hp)
      · exact .inr (by simpa [linkA, linkB, hnl] using hp)
      · exact absurd hs (by decide)
  · simp only [hnl, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    constructor
    · rintro ((hp | hp) | hp)
      · exact ⟨0, by decide, by simpa [linkA, linkB, hnl] using hp⟩
      · exact ⟨1, by decide, by simpa [linkA, linkB, hnl] using hp⟩
      · exact ⟨2, by decide, by simpa [linkA, linkB, hnl] using hp⟩
    · rintro ⟨s, _, hp⟩
      rcases fin3_cases s with rfl | rfl | rfl
      · exact .inl (.inl (by simpa [linkA, linkB, hnl] using hp))
      · exact .inl (.inr (by simpa [linkA, linkB, hnl] using hp))
      · exact .inr (by simpa [linkA, linkB, hnl] using hp)

private lemma k333_pos_inj : Function.Injective k333Pos := by
  intro u v h
  exact valid_k333.2.2.1 u v (fun i => congrFun h i)

private lemma k333_pos_x_nonneg (u : Fin 9) : 0 ≤ k333Pos u 0 :=
  (valid_k333.1 u 0).1

private lemma k333_pathRaw_x_nonneg {u v : Fin 9} (huv : u < v) (hadj : k333Adj u v = true)
    {p : Point} (hp : p ∈ k333PathRaw u v) : 0 ≤ p 0 := by
  obtain ⟨s, hs, hseg⟩ := mem_k333PathRaw_iff.mp hp
  have hb := valid_k333.2.1 u v huv hadj s hs 0
  have hp0 := (hseg 0).1
  omega

private lemma k333_path_x_nonneg {u v : Fin 9} (hadj : k333Adj u v = true)
    {p : Point} (hp : p ∈ k333Path u v) : 0 ≤ p 0 := by
  unfold k333Path at hp
  by_cases h : u < v
  · rw [if_pos h] at hp; exact k333_pathRaw_x_nonneg h hadj hp
  · rw [if_neg h] at hp
    have hvu : v < u := by
      have hne : u ≠ v := by intro heq; subst heq; simp [k333Adj] at hadj
      omega
    have hadj' : k333Adj v u = true := by simp [k333Adj] at hadj ⊢; omega
    exact k333_pathRaw_x_nonneg hvu hadj' hp

private lemma k333_routeRaw {u v : Fin 9} (huv : u < v) (hadj : k333Adj u v = true) :
    Route (k333Pos u) (k333Pos v) (k333PathRaw u v) := by
  obtain ⟨hal, hne01, hnl2⟩ := valid_k333.2.2.2.1 u v huv hadj
  unfold k333PathRaw
  rcases fin3_cases (k333Nlinks u v) with hnl | hnl | hnl
  · simp only [hnl, ↓reduceIte]
    have h0 := hal 0 (by rw [hnl])
    simp only [linkA, linkB, hnl, ↓reduceIte] at h0
    exact .inl ⟨k333Ax u v 0, h0, rfl⟩
  · simp only [hnl, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    have h0 := hal 0 (by rw [hnl]; decide)
    have h1 := hal 1 (by rw [hnl])
    simp only [linkA, linkB, hnl, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 0 by decide] at h0 h1
    exact .inr (.inl ⟨k333C u v, k333Ax u v 0, k333Ax u v 1, h0, h1, hne01 (by rw [hnl]), rfl⟩)
  · simp only [hnl, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    have h0 := hal 0 (by rw [hnl]; decide)
    have h1 := hal 1 (by rw [hnl]; decide)
    have h2 := hal 2 (by rw [hnl])
    have h2p := hnl2 hnl
    simp only [linkA, linkB, hnl, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2 h2p
    exact .inr (.inr ⟨k333C u v, k333D u v, k333Ax u v 0, k333Ax u v 1, k333Ax u v 2,
      h0, h1, h2, hne01 (by rw [hnl]; decide), h2p.1, disjoint_of_boxApart h2p.2, rfl⟩)

private lemma k333_route {u v : Fin 9} (hadj : k333Adj u v = true) :
    Route (k333Pos u) (k333Pos v) (k333Path u v) := by
  unfold k333Path
  by_cases h : u < v
  · rw [if_pos h]; exact k333_routeRaw h hadj
  · rw [if_neg h]
    have hvu : v < u := by
      have hne : u ≠ v := by intro heq; subst heq; simp [k333Adj] at hadj
      omega
    have hadj' : k333Adj v u = true := by simp [k333Adj] at hadj ⊢; omega
    exact route_symm (k333_routeRaw hvu hadj')

private lemma k333_no_hit {u v w : Fin 9} (hadj : k333Adj u v = true)
    (hw : k333Pos w ∈ k333Path u v) : w = u ∨ w = v := by
  unfold k333Path at hw
  by_cases h : u < v
  · rw [if_pos h] at hw
    obtain ⟨s, hs, hseg⟩ := mem_k333PathRaw_iff.mp hw
    exact valid_k333.2.2.2.2.1 u v h hadj w s hs hseg
  · rw [if_neg h] at hw
    have hvu : v < u := by
      have hne : u ≠ v := by intro heq; subst heq; simp [k333Adj] at hadj
      omega
    have hadj' : k333Adj v u = true := by simp [k333Adj] at hadj ⊢; omega
    obtain ⟨s, hs, hseg⟩ := mem_k333PathRaw_iff.mp hw
    exact (valid_k333.2.2.2.2.1 v u hvu hadj' w s hs hseg).symm

private lemma k333_interRaw {u v x y : Fin 9} (huv : u < v) (hadj1 : k333Adj u v = true)
    (hxy : x < y) (hadj2 : k333Adj x y = true) (hne : (u, v) ≠ (x, y))
    {p : Point} (hp1 : p ∈ k333PathRaw u v) (hp2 : p ∈ k333PathRaw x y) :
    ∃ w, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ p = k333Pos w := by
  obtain ⟨s, hs, hseg1⟩ := mem_k333PathRaw_iff.mp hp1
  obtain ⟨t, ht, hseg2⟩ := mem_k333PathRaw_iff.mp hp2
  have hne' : u = x → v ≠ y := fun h1 h2 => hne (Prod.ext h1 h2)
  rcases valid_k333.2.2.2.2.2 u v huv hadj1 x y hxy hadj2 hne' s t hs ht with hba | ⟨hu, hm⟩ | ⟨hv, hm⟩
  · exact ((Set.disjoint_left.mp (disjoint_of_boxApart hba)) hseg1 hseg2).elim
  · exact ⟨u, .inl rfl, hu, eq_of_boxMeet hm hseg1 hseg2⟩
  · exact ⟨v, .inr rfl, hv, eq_of_boxMeet hm hseg1 hseg2⟩

private lemma k333_inter {u v x y : Fin 9} (hadj1 : k333Adj u v = true) (hadj2 : k333Adj x y = true)
    (hne : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))
    {p : Point} (hp1 : p ∈ k333Path u v) (hp2 : p ∈ k333Path x y) :
    ∃ w, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ p = k333Pos w := by
  have huv_ne : u ≠ v := by intro h; subst h; simp [k333Adj] at hadj1
  have hxy_ne : x ≠ y := by intro h; subst h; simp [k333Adj] at hadj2
  have hadj1' : k333Adj v u = true := by simp [k333Adj] at hadj1 ⊢; omega
  have hadj2' : k333Adj y x = true := by simp [k333Adj] at hadj2 ⊢; omega
  unfold k333Path at hp1 hp2
  by_cases h1 : u < v <;> by_cases h2 : x < y
  · rw [if_pos h1] at hp1; rw [if_pos h2] at hp2
    exact k333_interRaw h1 hadj1 h2 hadj2 (fun h => hne (.inl (Prod.mk.inj h))) hp1 hp2
  · rw [if_pos h1] at hp1; rw [if_neg h2] at hp2
    have h2' : y < x := by omega
    obtain ⟨w, hw1, hw2, hpw⟩ := k333_interRaw h1 hadj1 h2' hadj2'
      (fun h => hne (.inr (Prod.mk.inj h))) hp1 hp2
    exact ⟨w, hw1, hw2.symm, hpw⟩
  · rw [if_neg h1] at hp1; rw [if_pos h2] at hp2
    have h1' : v < u := by omega
    obtain ⟨w, hw1, hw2, hpw⟩ := k333_interRaw h1' hadj1' h2 hadj2
      (fun h => hne (.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)) hp1 hp2
    exact ⟨w, hw1.symm, hw2, hpw⟩
  · rw [if_neg h1] at hp1; rw [if_neg h2] at hp2
    have h1' : v < u := by omega
    have h2' : y < x := by omega
    obtain ⟨w, hw1, hw2, hpw⟩ := k333_interRaw h1' hadj1' h2' hadj2'
      (fun h => hne (.inl ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)) hp1 hp2
    exact ⟨w, hw1.symm, hw2.symm, hpw⟩

/-! ### Part 2: Shifting and Disjoint Union of Drawings -/

private def shiftX (M : ℤ) (q : Point) : Point :=
  ![q 0 + M, q 1, q 2]

private lemma shiftX_apply (M : ℤ) (q : Point) (i : Fin 3) :
    shiftX M q i = if i = 0 then q 0 + M else q i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

private lemma shiftX_inj (M : ℤ) : Function.Injective (shiftX M) := by
  intro p q h
  funext i
  have hi := congrFun h i
  rw [shiftX_apply, shiftX_apply] at hi
  split_ifs at hi with h0
  · subst h0; omega
  · exact hi

private lemma shiftX_along (M : ℤ) {a b : Point} {i : Fin 3} (h : Along a b i) :
    Along (shiftX M a) (shiftX M b) i := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1; rw [shiftX_apply, shiftX_apply]; split_ifs with h0
    · subst h0; omega
    · exact h1
  · intro j hj; have h2 := h.2 j hj; rw [shiftX_apply, shiftX_apply]; split_ifs with h0
    · subst h0; omega
    · exact h2

private lemma shiftX_segment (M : ℤ) (a b : Point) :
    shiftX M '' segment a b = segment (shiftX M a) (shiftX M b) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩ i
    rw [shiftX_apply, shiftX_apply, shiftX_apply]
    have hqi := hq i
    split_ifs with h0
    · subst h0; omega
    · exact hqi
  · intro hp
    refine ⟨![p 0 - M, p 1, p 2], ?_, ?_⟩
    · intro i
      have hpi := hp i
      rw [shiftX_apply, shiftX_apply] at hpi
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · simp at hpi ⊢; omega
      · simp at hpi ⊢; exact hpi
      · simp at hpi ⊢; exact hpi
      · omega
    · funext i
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · simp [shiftX]
      · simp [shiftX]
      · simp [shiftX]
      · omega

private lemma shiftX_route (M : ℤ) {a b : Point} {P : Set Point} (h : Route a b P) :
    Route (shiftX M a) (shiftX M b) (shiftX M '' P) := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨c, i, j, h1, h2, hij, rfl⟩ | ⟨c, d, i, j, k, h1, h2, h3, hij, hjk, hdisj, rfl⟩
  · exact .inl ⟨i, shiftX_along M hi, shiftX_segment M a b⟩
  · refine .inr (.inl ⟨shiftX M c, i, j, shiftX_along M h1, shiftX_along M h2, hij, ?_⟩)
    rw [Set.image_union, shiftX_segment, shiftX_segment]
  · refine .inr (.inr ⟨shiftX M c, shiftX M d, i, j, k,
      shiftX_along M h1, shiftX_along M h2, shiftX_along M h3, hij, hjk, ?_, ?_⟩)
    · rw [← shiftX_segment, ← shiftX_segment]
      exact Set.disjoint_image_of_injective (shiftX_inj M) hdisj
    · rw [Set.image_union, Set.image_union, shiftX_segment, shiftX_segment, shiftX_segment]

private lemma route_x_bound {a b : Point} {P : Set Point} (h : Route a b P) :
    ∃ M : ℤ, ∀ q ∈ P, q 0 ≤ M := by
  rcases h with ⟨i, _, rfl⟩ | ⟨c, _, _, _, _, _, rfl⟩ | ⟨c, d, _, _, _, _, _, _, _, _, _, rfl⟩
  · refine ⟨max (a 0) (b 0), fun q hq => (hq 0).2⟩
  · refine ⟨max (max (a 0) (c 0)) (b 0), fun q hq => ?_⟩
    rcases hq with h1 | h2
    · have := (h1 0).2; omega
    · have := (h2 0).2; omega
  · refine ⟨max (max (a 0) (c 0)) (max (d 0) (b 0)), fun q hq => ?_⟩
    rcases hq with (h1 | h2) | h3
    · have := (h1 0).2; omega
    · have := (h2 0).2; omega
    · have := (h3 0).2; omega

private lemma drawing_x_bound {n : ℕ} {F : SimpleGraph (Fin n)} {pF : Fin n → Point}
    {rF : Fin n → Fin n → Set Point} (hF : Drawing F pF rF) :
    ∃ M : ℤ, (∀ u, pF u 0 < M) ∧ (∀ u v, u < v → F.Adj u v → ∀ q ∈ rF u v, q 0 < M) := by
  classical
  have hbound : ∀ e : Fin n × Fin n, ∃ M : ℤ,
      e.1 < e.2 → F.Adj e.1 e.2 → ∀ q ∈ rF e.1 e.2, q 0 ≤ M := by
    intro ⟨u, v⟩
    by_cases h : u < v ∧ F.Adj u v
    · obtain ⟨M, hM⟩ := route_x_bound (hF.2 u v h.1 h.2).1
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose f hf using hbound
  let B1 : ℤ := Finset.univ.fold max (0 : ℤ) (fun u : Fin n => pF u 0)
  let B2 : ℤ := Finset.univ.fold max (0 : ℤ) f
  refine ⟨max B1 B2 + 1, ?_, ?_⟩
  · intro u
    have hle : pF u 0 ≤ B1 := by rw [Finset.le_fold_max]; exact .inr ⟨u, mem_univ u, le_refl _⟩
    omega
  · intro u v huv hadj q hq
    have h1 : q 0 ≤ f (u, v) := hf (u, v) huv hadj q hq
    have h2 : f (u, v) ≤ B2 := by rw [Finset.le_fold_max]; exact .inr ⟨(u, v), mem_univ (u, v), le_refl _⟩
    omega

private lemma combine_with_k333 {n : ℕ} {G F : SimpleGraph (Fin n)}
    (e : Fin 9 → Fin n) (he_inj : Function.Injective e)
    (hK_adj : ∀ i j, G.Adj (e i) (e j) ↔ k333Adj i j = true)
    (hK_closed : ∀ i w, G.Adj (e i) w → ∃ j, e j = w)
    (hF_sub : ∀ x y, (∀ i, e i ≠ x) → G.Adj x y → F.Adj x y)
    {pF : Fin n → Point} {rF : Fin n → Fin n → Set Point} (hF : Drawing F pF rF) :
    ∃ p r, Drawing G p r := by
  classical
  obtain ⟨M, hMp, hMr⟩ := drawing_x_bound hF
  let idx : ∀ z : Fin n, (∃ i, e i = z) → Fin 9 := fun z hz => Classical.choose hz
  have hidx_eq : ∀ z (hz : ∃ i, e i = z), e (idx z hz) = z := fun z hz => Classical.choose_spec hz
  have hidx_e : ∀ i (hz : ∃ j, e j = e i), idx (e i) hz = i := fun i hz => he_inj (hidx_eq (e i) hz)
  let p : Fin n → Point := fun z =>
    if hz : ∃ i, e i = z then shiftX M (k333Pos (idx z hz)) else pF z
  let r : Fin n → Fin n → Set Point := fun u v =>
    if hu : ∃ i, e i = u then
      if hv : ∃ j, e j = v then shiftX M '' k333Path (idx u hu) (idx v hv) else ∅
    else rF u v
  have hp_in : ∀ z (hz : ∃ i, e i = z), M ≤ p z 0 := by
    intro z hz
    simp only [p, dif_pos hz, shiftX_apply, ↓reduceIte]
    have := k333_pos_x_nonneg (idx z hz); omega
  have hp_out : ∀ z, ¬ (∃ i, e i = z) → p z 0 < M := by
    intro z hz; simp only [p, dif_neg hz]; exact hMp z
  refine ⟨p, r, ?_, ?_⟩
  · intro u v huv
    by_cases hu : ∃ i, e i = u <;> by_cases hv : ∃ j, e j = v
    · simp only [p, dif_pos hu, dif_pos hv] at huv
      have h1 := k333_pos_inj (shiftX_inj M huv)
      rw [← hidx_eq u hu, ← hidx_eq v hv, h1]
    · exfalso; have h1 := hp_in u hu; have h2 := hp_out v hv; rw [huv] at h1; omega
    · exfalso; have h1 := hp_out u hu; have h2 := hp_in v hv; rw [huv] at h1; omega
    · simp only [p, dif_neg hu, dif_neg hv] at huv
      exact hF.1 huv
  · intro u v huv hadj
    by_cases hu : ∃ i, e i = u
    · have hv : ∃ j, e j = v := by
        obtain ⟨i, rfl⟩ := hu; exact hK_closed i v hadj
      have hadjK : k333Adj (idx u hu) (idx v hv) = true := by
        rw [← hK_adj, hidx_eq u hu, hidx_eq v hv]; exact hadj
      have hr_eq : r u v = shiftX M '' k333Path (idx u hu) (idx v hv) := by
        simp only [r, dif_pos hu, dif_pos hv]
      have hp_u : p u = shiftX M (k333Pos (idx u hu)) := by simp only [p, dif_pos hu]
      have hp_v : p v = shiftX M (k333Pos (idx v hv)) := by simp only [p, dif_pos hv]
      refine ⟨?_, ?_, ?_⟩
      · rw [hp_u, hp_v, hr_eq]; exact shiftX_route M (k333_route hadjK)
      · intro w hw
        rw [hr_eq] at hw
        obtain ⟨q, hq, hqw⟩ := hw
        have hq0 : 0 ≤ q 0 := k333_path_x_nonneg hadjK hq
        have hpw0 : M ≤ p w 0 := by rw [← hqw, shiftX_apply]; simp; omega
        have hwK : ∃ k, e k = w := by
          by_contra hnot; have := hp_out w hnot; omega
        simp only [p, dif_pos hwK] at hqw
        have hq_eq : k333Pos (idx w hwK) = q := shiftX_inj M hqw.symm
        rw [← hq_eq] at hq
        rcases k333_no_hit hadjK hq with h1 | h2
        · left; rw [← hidx_eq w hwK, ← hidx_eq u hu, h1]
        · right; rw [← hidx_eq w hwK, ← hidx_eq v hv, h2]
      · intro s t hst hadjst hne pt hpt1 hpt2
        rw [hr_eq] at hpt1
        obtain ⟨q1, hq1, rfl⟩ := hpt1
        have hq1_0 : 0 ≤ q1 0 := k333_path_x_nonneg hadjK hq1
        have hpt0 : M ≤ shiftX M q1 0 := by rw [shiftX_apply]; simp; omega
        by_cases hs : ∃ i, e i = s
        · have ht : ∃ j, e j = t := by
            obtain ⟨i, rfl⟩ := hs; exact hK_closed i t hadjst
          have hadjK2 : k333Adj (idx s hs) (idx t ht) = true := by
            rw [← hK_adj, hidx_eq s hs, hidx_eq t ht]; exact hadjst
          simp only [r, dif_pos hs, dif_pos ht] at hpt2
          obtain ⟨q2, hq2, hq12⟩ := hpt2
          have hqq : q2 = q1 := shiftX_inj M hq12
          subst hqq
          have hne_idx : ¬ ((idx u hu = idx s hs ∧ idx v hv = idx t ht) ∨
                            (idx u hu = idx t ht ∧ idx v hv = idx s hs)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · apply hne; apply Prod.ext
              · rw [← hidx_eq u hu, ← hidx_eq s hs, h1]
              · rw [← hidx_eq v hv, ← hidx_eq t ht, h2]
            · have hus : u = t := by rw [← hidx_eq u hu, ← hidx_eq t ht, h1]
              have hvs : v = s := by rw [← hidx_eq v hv, ← hidx_eq s hs, h2]
              omega
          obtain ⟨w0, hw1, hw2, hqw0⟩ := k333_inter hadjK hadjK2 hne_idx hq1 hq2
          refine ⟨e w0, ?_, ?_, ?_⟩
          · rcases hw1 with rfl | rfl
            · exact .inl (hidx_eq u hu)
            · exact .inr (hidx_eq v hv)
          · rcases hw2 with rfl | rfl
            · exact .inl (hidx_eq s hs)
            · exact .inr (hidx_eq t ht)
          · have hew0 : ∃ k, e k = e w0 := ⟨w0, rfl⟩
            simp only [p, dif_pos hew0, hidx_e w0 hew0, hqw0]
        · simp only [r, dif_neg hs] at hpt2
          have hadjFst : F.Adj s t := hF_sub s t (fun i hi => hs ⟨i, hi⟩) hadjst
          have := hMr s t hst hadjFst (shiftX M q1) hpt2
          omega
    · have hv : ¬ ∃ j, e j = v := by
        intro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := hK_closed j u (hj.symm ▸ hadj.symm)
        exact hu ⟨i, hi⟩
      have hadjF : F.Adj u v := hF_sub u v (fun i hi => hu ⟨i, hi⟩) hadj
      have hr_eq : r u v = rF u v := by simp only [r, dif_neg hu]
      have hp_u : p u = pF u := by simp only [p, dif_neg hu]
      have hp_v : p v = pF v := by simp only [p, dif_neg hv]
      obtain ⟨hrouteF, hnohitF, hinterF⟩ := hF.2 u v huv hadjF
      refine ⟨?_, ?_, ?_⟩
      · rw [hp_u, hp_v, hr_eq]; exact hrouteF
      · intro w hw
        rw [hr_eq] at hw
        have hpw0 : p w 0 < M := hMr u v huv hadjF (p w) hw
        have hw_out : ¬ ∃ k, e k = w := by
          intro hwK; have := hp_in w hwK; omega
        simp only [p, dif_neg hw_out] at hw
        exact hnohitF w hw
      · intro s t hst hadjst hne pt hpt1 hpt2
        rw [hr_eq] at hpt1
        have hpt0 : pt 0 < M := hMr u v huv hadjF pt hpt1
        by_cases hs : ∃ i, e i = s
        · have ht : ∃ j, e j = t := by
            obtain ⟨i, rfl⟩ := hs; exact hK_closed i t hadjst
          have hadjK2 : k333Adj (idx s hs) (idx t ht) = true := by
            rw [← hK_adj, hidx_eq s hs, hidx_eq t ht]; exact hadjst
          simp only [r, dif_pos hs, dif_pos ht] at hpt2
          obtain ⟨q2, hq2, rfl⟩ := hpt2
          have := k333_path_x_nonneg hadjK2 hq2
          rw [shiftX_apply] at hpt0; simp at hpt0; omega
        · simp only [r, dif_neg hs] at hpt2
          have hadjFst : F.Adj s t := hF_sub s t (fun i hi => hs ⟨i, hi⟩) hadjst
          obtain ⟨w, hw1, hw2, hpw⟩ := hinterF s t hst hadjFst hne pt hpt1 hpt2
          have hw_out : ¬ ∃ k, e k = w := by
            rcases hw1 with rfl | rfl <;> assumption
          refine ⟨w, hw1, hw2, ?_⟩
          simp only [p, dif_neg hw_out, hpw]

/-! ### Part 3: Graph-Theoretic Forcing of a Closed K_{3,3,3} Component -/

private def swap6 {n : ℕ} (a0 a1 a2 a3 a4 a5 : Fin n) (x : Fin n) : Fin n :=
  if x = a0 then a1 else if x = a1 then a0
  else if x = a2 then a3 else if x = a3 then a2
  else if x = a4 then a5 else if x = a5 then a4
  else x

private lemma swap6_involutive {n : ℕ} {a0 a1 a2 a3 a4 a5 : Fin n}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    Function.Involutive (swap6 a0 a1 a2 a3 a4 a5) := by
  intro x; unfold swap6; grind

private lemma no_zero_pairing {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 6)
    (hblock : ∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) → ∃ x, G.Adj x (f x))
    {v a0 a1 a2 a3 a4 a5 : Fin n}
    (ha0 : G.Adj v a0) (ha1 : G.Adj v a1) (ha2 : G.Adj v a2)
    (ha3 : G.Adj v a3) (ha4 : G.Adj v a4) (ha5 : G.Adj v a5)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    G.Adj a0 a1 ∨ G.Adj a2 a3 ∨ G.Adj a4 a5 := by
  by_contra hno
  push_neg at hno
  obtain ⟨hn01, hn23, hn45⟩ := hno
  let S : Finset (Fin n) := {a0, a1, a2, a3, a4, a5}
  have hS_card : S.card = 6 := by
    simp [S, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hS_sub : S ⊆ G.neighborFinset v := by
    intro x hx
    simp only [S, mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    grind
  have hS_eq : S = G.neighborFinset v :=
    eq_of_subset_of_card_le hS_sub (by rw [card_neighborFinset_eq_degree, hreg v, hS_card])
  let f := swap6 a0 a1 a2 a3 a4 a5
  have hinv := swap6_involutive h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hmv : ∀ x, f x ≠ x ↔ G.Adj v x := by
    intro x
    rw [← mem_neighborFinset, ← hS_eq]
    simp only [S, f, swap6, mem_insert, mem_singleton]
    grind
  obtain ⟨x, hx⟩ := hblock v f hinv hmv
  have hne : f x ≠ x := hx.ne.symm
  simp only [f, swap6] at hx hne
  have hn10 : ¬ G.Adj a1 a0 := fun h => hn01 h.symm
  have hn32 : ¬ G.Adj a3 a2 := fun h => hn23 h.symm
  have hn54 : ¬ G.Adj a5 a4 := fun h => hn45 h.symm
  grind

/-! #### 6-vertex complement classification: H on Fin 6 with min-deg >= 1, no I_4, no PM -/

set_option maxHeartbeats 1200000 in
private lemma fin6_no_pm_class (H : Fin 6 → Fin 6 → Prop) [DecidableRel H]
    (hsym : ∀ i j, H i j → H j i)
    (hirr : ∀ i, ¬ H i i)
    (hmin : ∀ i, ∃ j, H i j)
    (hnoI4 : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H a b ∨ H a c ∨ H a d ∨ H b c ∨ H b d ∨ H c d)
    (hnoPM : ∀ a0 a1 a2 a3 a4 a5 : Fin 6,
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 → a0 ≠ a5 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a1 ≠ a5 →
      a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 →
      a3 ≠ a4 → a3 ≠ a5 → a4 ≠ a5 →
      ¬ (H a0 a1 ∧ H a2 a3 ∧ H a4 a5)) :
    -- Case 1: H = K_3 + K_3 (so complement is K_{3,3})
    (∃ b0 b1 b2 c0 c1 c2 : Fin 6,
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧
      b0 ≠ c0 ∧ b0 ≠ c1 ∧ b0 ≠ c2 ∧ b1 ≠ c0 ∧ b1 ≠ c1 ∧ b1 ≠ c2 ∧ b2 ≠ c0 ∧ b2 ≠ c1 ∧ b2 ≠ c2 ∧
      H b0 b1 ∧ H b0 b2 ∧ H b1 b2 ∧ H c0 c1 ∧ H c0 c2 ∧ H c1 c2 ∧
      ¬ H b0 c0 ∧ ¬ H b0 c1 ∧ ¬ H b0 c2 ∧ ¬ H b1 c0 ∧ ¬ H b1 c1 ∧ ¬ H b1 c2 ∧ ¬ H b2 c0 ∧ ¬ H b2 c1 ∧ ¬ H b2 c2) ∨
    -- Case 2 (#1-#3): u has exactly 2 neighbors in H (deg 3 in A), with A-neighbors a,b,c where H a b, H a c, and b has deg 1 in H (deg 4 in A)
    (∃ u a b c d1 d2 : Fin 6,
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d1 ∧ u ≠ d2 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d1 ∧ a ≠ d2 ∧
      b ≠ c ∧ b ≠ d1 ∧ b ≠ d2 ∧ c ≠ d1 ∧ c ≠ d2 ∧ d1 ≠ d2 ∧
      ¬ H u a ∧ ¬ H u b ∧ ¬ H u c ∧ H u d1 ∧ H u d2 ∧
      H a b ∧ H a c ∧ ¬ H b u ∧ ¬ H b c ∧ ¬ H b d1 ∧ ¬ H b d2) ∨
    -- Case 3 (#4): u has 3 neighbors in H (deg 2 in A), with A-neighbors b, c each having deg 1 in H (deg 4 in A)
    (∃ u a b c d1 d2 : Fin 6,
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d1 ∧ u ≠ d2 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d1 ∧ a ≠ d2 ∧
      b ≠ c ∧ b ≠ d1 ∧ b ≠ d2 ∧ c ≠ d1 ∧ c ≠ d2 ∧ d1 ≠ d2 ∧
      H u a ∧ H u d1 ∧ H u d2 ∧ ¬ H u b ∧ ¬ H u c ∧
      ¬ H b u ∧ ¬ H b c ∧ ¬ H b d1 ∧ ¬ H b d2 ∧
      ¬ H c u ∧ ¬ H c b ∧ ¬ H c d1 ∧ ¬ H c d2) := by
  classical
  -- Helper: extract remaining elements of Fin 6
  have rest5 : ∀ x : Fin 6, ∃ y0 y1 y2 y3 y4 : Fin 6,
      x ≠ y0 ∧ x ≠ y1 ∧ x ≠ y2 ∧ x ≠ y3 ∧ x ≠ y4 ∧
      y0 ≠ y1 ∧ y0 ≠ y2 ∧ y0 ≠ y3 ∧ y0 ≠ y4 ∧
      y1 ≠ y2 ∧ y1 ≠ y3 ∧ y1 ≠ y4 ∧ y2 ≠ y3 ∧ y2 ≠ y4 ∧ y3 ≠ y4 := by
    intro x
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 2, 3, 4, 5, by decide⟩
    · exact ⟨0, 2, 3, 4, 5, by decide⟩
    · exact ⟨0, 1, 3, 4, 5, by decide⟩
    · exact ⟨0, 1, 2, 4, 5, by decide⟩
    · exact ⟨0, 1, 2, 3, 5, by decide⟩
    · exact ⟨0, 1, 2, 3, 4, by decide⟩
  have rest4 : ∀ x y : Fin 6, x ≠ y → ∃ z0 z1 z2 z3 : Fin 6,
      x ≠ z0 ∧ x ≠ z1 ∧ x ≠ z2 ∧ x ≠ z3 ∧
      y ≠ z0 ∧ y ≠ z1 ∧ y ≠ z2 ∧ y ≠ z3 ∧
      z0 ≠ z1 ∧ z0 ≠ z2 ∧ z0 ≠ z3 ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 := by
    intro x y hxy
    have hcard : ((Finset.univ.erase x).erase y).card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
      decide
    obtain ⟨z0, z1, z2, z3, h01, h02, h03, h12, h13, h23, heq⟩ :=
      Finset.card_eq_four.mp hcard
    have hm : ∀ z ∈ ({z0, z1, z2, z3} : Finset (Fin 6)), z ≠ y ∧ z ≠ x := by
      intro z hz; rw [← heq] at hz
      have h1 := mem_erase.mp hz; have h2 := mem_erase.mp h1.2
      exact ⟨h1.1, h2.1⟩
    have hz0 := hm z0 (by simp); have hz1 := hm z1 (by simp)
    have hz2 := hm z2 (by simp); have hz3 := hm z3 (by simp)
    exact ⟨z0, z1, z2, z3, hz0.2.symm, hz1.2.symm, hz2.2.symm, hz3.2.symm,
      hz0.1.symm, hz1.1.symm, hz2.1.symm, hz3.1.symm, h01, h02, h03, h12, h13, h23⟩
  -- Check if there is a vertex of degree 5 in H
  by_cases hdeg5 : ∃ a : Fin 6, ∀ x, x ≠ a → H a x
  · obtain ⟨a, ha⟩ := hdeg5
    obtain ⟨y0, y1, y2, y3, y4, hay0, hay1, hay2, hay3, hay4,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := rest5 a
    -- In {y0..y4}, there can be no 2 disjoint edges (else pair a with the 5th -> PM!)
    have hno2m : ∀ p0 p1 p2 p3 p4 : Fin 6,
        a ≠ p0 → a ≠ p1 → a ≠ p2 → a ≠ p3 → a ≠ p4 →
        p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 →
        p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
        ¬ (H p0 p1 ∧ H p2 p3) := by
      intro p0 p1 p2 p3 p4 ha0 ha1 ha2 ha3 ha4 hp01 hp02 hp03 hp04 hp12 hp13 hp14 hp23 hp24 hp34 ⟨h1, h2⟩
      exact hnoPM a p4 p0 p1 p2 p3 ha4 ha0 ha1 ha2 ha3 hp04.symm hp14.symm hp24.symm hp34.symm
        hp01 hp02 hp03 hp12 hp13 hp23 ⟨ha p4 ha4.symm, h1, h2⟩
    -- There is at least one edge among {y0, y1, y2, y3} (by hnoI4)
    have hedge : ∃ p0 p1 p2 p3 p4 : Fin 6,
        a ≠ p0 ∧ a ≠ p1 ∧ a ≠ p2 ∧ a ≠ p3 ∧ a ≠ p4 ∧
        p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧
        p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 ∧ H p0 p1 := by
      rcases hnoI4 y0 y1 y2 y3 h01 h02 h03 h12 h13 h23 with h | h | h | h | h | h
      · exact ⟨y0, y1, y2, y3, y4, hay0, hay1, hay2, hay3, hay4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, h⟩
      · exact ⟨y0, y2, y1, y3, y4, hay0, hay2, hay1, hay3, hay4, h02, h01, h03, h04, h12.symm, h23, h24, h13, h14, h34, h⟩
      · exact ⟨y0, y3, y1, y2, y4, hay0, hay3, hay1, hay2, hay4, h03, h01, h02, h04, h13.symm, h23.symm, h34, h12, h14, h24, h⟩
      · exact ⟨y1, y2, y0, y3, y4, hay1, hay2, hay0, hay3, hay4, h12, h01.symm, h13, h14, h02.symm, h23, h24, h03, h04, h34, h⟩
      · exact ⟨y1, y3, y0, y2, y4, hay1, hay3, hay0, hay2, hay4, h13, h01.symm, h12, h14, h03.symm, h23.symm, h34, h02, h04, h24, h⟩
      · exact ⟨y2, y3, y0, y1, y4, hay2, hay3, hay0, hay1, hay4, h23, h02.symm, h12.symm, h24, h03.symm, h13.symm, h34, h01, h04, h14, h⟩
    obtain ⟨p0, p1, p2, p3, p4, ha0, ha1, ha2, ha3, ha4,
      h01', h02', h03', h04', h12', h13', h14', h23', h24', h34', hp01⟩ := hedge
    -- {p2, p3, p4} has NO edges (else 2-matching with p0-p1!)
    have hn23 : ¬ H p2 p3 := fun h => hno2m p0 p1 p2 p3 p4 ha0 ha1 ha2 ha3 ha4 h01' h02' h03' h04' h12' h13' h14' h23' h24' h34' ⟨hp01, h⟩
    have hn24 : ¬ H p2 p4 := fun h => hno2m p0 p1 p2 p4 p3 ha0 ha1 ha2 ha4 ha3 h01' h02' h04' h03' h12' h14' h13' h24' h23' h34'.symm ⟨hp01, h⟩
    have hn34 : ¬ H p3 p4 := fun h => hno2m p0 p1 p3 p4 p2 ha0 ha1 ha3 ha4 ha2 h01' h03' h04' h02' h13' h14' h12' h34' h23'.symm h24'.symm ⟨hp01, h⟩
    -- By hnoI4 on {p0, p2, p3, p4}, p0 is adj to some q in {p2, p3, p4}
    -- By hnoI4 on {p1, p2, p3, p4}, p1 is adj to some r in {p2, p3, p4}
    -- If q ≠ r, then {p0-q, p1-r} is a 2-matching! So q = r!
    -- Thus {p0, p1, q} is a triangle and the other two {b, c} have NO edges in {y0..y4}!
    have htri : ∃ q b c : Fin 6,
        a ≠ p0 ∧ a ≠ p1 ∧ a ≠ q ∧ a ≠ b ∧ a ≠ c ∧
        p0 ≠ p1 ∧ p0 ≠ q ∧ p0 ≠ b ∧ p0 ≠ c ∧
        p1 ≠ q ∧ p1 ≠ b ∧ p1 ≠ c ∧ q ≠ b ∧ q ≠ c ∧ b ≠ c ∧
        H p0 q ∧ H p1 q ∧ ¬ H b p0 ∧ ¬ H b p1 ∧ ¬ H b q ∧ ¬ H b c ∧
        ¬ H c p0 ∧ ¬ H c p1 ∧ ¬ H c q ∧ ¬ H c b := by
      have h0q : H p0 p2 ∨ H p0 p3 ∨ H p0 p4 := by
        rcases hnoI4 p0 p2 p3 p4 h02' h03' h04' h23' h24' h34' with h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact (hn23 h).elim
        · exact (hn24 h).elim
        · exact (hn34 h).elim
      have h1r : H p1 p2 ∨ H p1 p3 ∨ H p1 p4 := by
        rcases hnoI4 p1 p2 p3 p4 h12' h13' h14' h23' h24' h34' with h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact (hn23 h).elim
        · exact (hn24 h).elim
        · exact (hn34 h).elim
      have mk : ∀ q b c : Fin 6,
          a ≠ q → a ≠ b → a ≠ c → p0 ≠ q → p0 ≠ b → p0 ≠ c → p1 ≠ q → p1 ≠ b → p1 ≠ c →
          q ≠ b → q ≠ c → b ≠ c → H p0 q → H p1 q → ¬ H q b → ¬ H q c → ¬ H b c →
          ∃ q b c : Fin 6,
            a ≠ p0 ∧ a ≠ p1 ∧ a ≠ q ∧ a ≠ b ∧ a ≠ c ∧
            p0 ≠ p1 ∧ p0 ≠ q ∧ p0 ≠ b ∧ p0 ≠ c ∧
            p1 ≠ q ∧ p1 ≠ b ∧ p1 ≠ c ∧ q ≠ b ∧ q ≠ c ∧ b ≠ c ∧
            H p0 q ∧ H p1 q ∧ ¬ H b p0 ∧ ¬ H b p1 ∧ ¬ H b q ∧ ¬ H b c ∧
            ¬ H c p0 ∧ ¬ H c p1 ∧ ¬ H c q ∧ ¬ H c b := by
        intro q b c haq hab hac h0q' h0b h0c h1q' h1b h1c hqb hqc hbc h0q1 h1q1 hnqb hnqc hnbc
        have hnb0 : ¬ H b p0 := fun h => hno2m b p0 p1 q c hab ha0 ha1 haq hac h0b.symm h1b.symm hqb.symm hbc h01' h0q' h0c h1q' h1c hqc ⟨h, h1q1⟩
        have hnb1 : ¬ H b p1 := fun h => hno2m b p1 p0 q c hab ha1 ha0 haq hac h1b.symm h0b.symm hqb.symm hbc h01'.symm h1q' h1c h0q' h0c hqc ⟨h, h0q1⟩
        have hnc0 : ¬ H c p0 := fun h => hno2m c p0 p1 q b hac ha0 ha1 haq hab h0c.symm h1c.symm hqc.symm hbc.symm h01' h0q' h0b h1q' h1b hqb ⟨h, h1q1⟩
        have hnc1 : ¬ H c p1 := fun h => hno2m c p1 p0 q b hac ha1 ha0 haq hab h1c.symm h0c.symm hqc.symm hbc.symm h01'.symm h1q' h1b h0q' h0b hqb ⟨h, h0q1⟩
        exact ⟨q, b, c, ha0, ha1, haq, hab, hac, h01', h0q', h0b, h0c, h1q', h1b, h1c, hqb, hqc, hbc,
          h0q1, h1q1, hnb0, hnb1, fun h => hnqb (hsym _ _ h), hnbc, hnc0, hnc1, fun h => hnqc (hsym _ _ h), fun h => hnbc (hsym _ _ h)⟩
      rcases h0q with h02 | h03 | h04 <;> rcases h1r with h12 | h13 | h14
      · exact mk p2 p3 p4 ha2 ha3 ha4 h02' h03' h04' h12' h13' h14' h23' h24' h34' h02 h12 hn23 hn24 hn34
      · exact (hno2m p0 p2 p1 p3 p4 ha0 ha2 ha1 ha3 ha4 h02' h01' h03' h04' h12'.symm h23' h24' h13' h14' h34' ⟨h02, h13⟩).elim
      · exact (hno2m p0 p2 p1 p4 p3 ha0 ha2 ha1 ha4 ha3 h02' h01' h04' h03' h12'.symm h24' h23' h14' h13' h34'.symm ⟨h02, h14⟩).elim
      · exact (hno2m p0 p3 p1 p2 p4 ha0 ha3 ha1 ha2 ha4 h03' h01' h02' h04' h13'.symm h23'.symm h34' h12' h14' h24' ⟨h03, h12⟩).elim
      · exact mk p3 p2 p4 ha3 ha2 ha4 h03' h02' h04' h13' h12' h14' h23'.symm h34' h24' h03 h13 (fun h => hn23 (hsym _ _ h)) hn34 hn24
      · exact (hno2m p0 p3 p1 p4 p2 ha0 ha3 ha1 ha4 ha2 h03' h01' h04' h02' h13'.symm h34' h23'.symm h14' h12' h24'.symm ⟨h03, h14⟩).elim
      · exact (hno2m p0 p4 p1 p2 p3 ha0 ha4 ha1 ha2 ha3 h04' h01' h02' h03' h14'.symm h24'.symm h34'.symm h12' h13' h23' ⟨h04, h12⟩).elim
      · exact (hno2m p0 p4 p1 p3 p2 ha0 ha4 ha1 ha3 ha2 h04' h01' h03' h02' h14'.symm h34'.symm h24'.symm h13' h12' h23'.symm ⟨h04, h13⟩).elim
      · exact mk p4 p2 p3 ha4 ha2 ha3 h04' h02' h03' h14' h12' h13' h24'.symm h34'.symm h23' h04 h14 (fun h => hn24 (hsym _ _ h)) (fun h => hn34 (hsym _ _ h)) hn23
    obtain ⟨q, b, c, ha0, ha1, haq, hab, hac, h01', h0q', h0b, h0c, h1q', h1b, h1c, hqb, hqc, hbc,
      h0q1, _, hnb0, hnb1, hnbq, hnbc, hnc0, hnc1, hncq, hncb⟩ := htri
    exact .inr (.inr ⟨p0, a, b, c, p1, q,
      ha0.symm, h0b, h0c, h01', h0q',
      hab, hac, ha1, haq,
      hbc, h1b.symm, hqb.symm, h1c.symm, hqc.symm, h1q',
      hsym _ _ (ha p0 ha0.symm), hp01, h0q1,
      fun h => hnb0 (hsym _ _ h), fun h => hnc0 (hsym _ _ h),
      hnb0, hnbc, hnb1, hnbq, hnc0, hncb, hnc1, hncq⟩)
  -- Now NO vertex has degree 5 in H!
  push_neg at hdeg5
  -- Check if there is a vertex of degree 1 in H
  by_cases hdeg1 : ∃ b a : Fin 6, H b a ∧ ∀ x, H b x → x = a
  · obtain ⟨b, a, hba, hb_only⟩ := hdeg1
    have hne_ba : b ≠ a := fun h => hirr b (h ▸ hba)
    obtain ⟨z0, z1, z2, z3, hbz0, hbz1, hbz2, hbz3, haz0, haz1, haz2, haz3,
      hz01, hz02, hz03, hz12, hz13, hz23⟩ := rest4 b a hne_ba
    -- In {z0, z1, z2, z3}, there is NO perfect matching (else pair with b-a -> PM!)
    have hnoPM4 : ∀ p0 p1 p2 p3 : Fin 6,
        b ≠ p0 → b ≠ p1 → b ≠ p2 → b ≠ p3 → a ≠ p0 → a ≠ p1 → a ≠ p2 → a ≠ p3 →
        p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        ¬ (H p0 p1 ∧ H p2 p3) := by
      intro p0 p1 p2 p3 hb0 hb1 hb2 hb3 ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23 ⟨h1, h2⟩
      exact hnoPM b a p0 p1 p2 p3 hne_ba hb0 hb1 hb2 hb3 ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23 ⟨hba, h1, h2⟩
    -- Either some z_i has NO neighbor in {z0,z1,z2,z3}, or every z_i has a neighbor in {z0,z1,z2,z3}
    -- If every z_i has a neighbor in {z0,z1,z2,z3} and no PM, then {z0,z1,z2,z3} is a star K_{1,3},
    -- whose 3 leaves + b form an I_4!
    have hiso : ∃ c d0 d1 d2 : Fin 6,
        b ≠ c ∧ b ≠ d0 ∧ b ≠ d1 ∧ b ≠ d2 ∧ a ≠ c ∧ a ≠ d0 ∧ a ≠ d1 ∧ a ≠ d2 ∧
        c ≠ d0 ∧ c ≠ d1 ∧ c ≠ d2 ∧ d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
        ¬ H c d0 ∧ ¬ H c d1 ∧ ¬ H c d2 := by
      by_contra hnoiso
      -- Every element of {z0,z1,z2,z3} has a neighbor among the other 3
      have h0 : H z0 z1 ∨ H z0 z2 ∨ H z0 z3 := by
        by_contra h; push_neg at h
        exact hnoiso ⟨z0, z1, z2, z3, hbz0, hbz1, hbz2, hbz3, haz0, haz1, haz2, haz3, hz01, hz02, hz03, hz12, hz13, hz23, h.1, h.2.1, h.2.2⟩
      have h1 : H z1 z0 ∨ H z1 z2 ∨ H z1 z3 := by
        by_contra h; push_neg at h
        exact hnoiso ⟨z1, z0, z2, z3, hbz1, hbz0, hbz2, hbz3, haz1, haz0, haz2, haz3, hz01.symm, hz12, hz13, hz02, hz03, hz23, h.1, h.2.1, h.2.2⟩
      have h2 : H z2 z0 ∨ H z2 z1 ∨ H z2 z3 := by
        by_contra h; push_neg at h
        exact hnoiso ⟨z2, z0, z1, z3, hbz2, hbz0, hbz1, hbz3, haz2, haz0, haz1, haz3, hz02.symm, hz12.symm, hz23, hz01, hz03, hz13, h.1, h.2.1, h.2.2⟩
      have h3 : H z3 z0 ∨ H z3 z1 ∨ H z3 z2 := by
        by_contra h; push_neg at h
        exact hnoiso ⟨z3, z0, z1, z2, hbz3, hbz0, hbz1, hbz2, haz3, haz0, haz1, haz2, hz03.symm, hz13.symm, hz23.symm, hz01, hz02, hz12, h.1, h.2.1, h.2.2⟩
      have hp01 := hnoPM4 z0 z1 z2 z3 hbz0 hbz1 hbz2 hbz3 haz0 haz1 haz2 haz3 hz01 hz02 hz03 hz12 hz13 hz23
      have hp02 := hnoPM4 z0 z2 z1 z3 hbz0 hbz2 hbz1 hbz3 haz0 haz2 haz1 haz3 hz02 hz01 hz03 hz12.symm hz23 hz13
      have hp03 := hnoPM4 z0 z3 z1 z2 hbz0 hbz3 hbz1 hbz2 haz0 haz3 haz1 haz2 hz03 hz01 hz02 hz13.symm hz23.symm hz12
      -- Now derive an I_4 of b + 3 leaves!
      have hb0' : ¬ H b z0 := fun h => haz0.symm (hb_only z0 h)
      have hb1' : ¬ H b z1 := fun h => haz1.symm (hb_only z1 h)
      have hb2' : ¬ H b z2 := fun h => haz2.symm (hb_only z2 h)
      have hb3' : ¬ H b z3 := fun h => haz3.symm (hb_only z3 h)
      have hi0 := hnoI4 b z1 z2 z3 hbz1 hbz2 hbz3 hz12 hz13 hz23
      have hi1 := hnoI4 b z0 z2 z3 hbz0 hbz2 hbz3 hz02 hz03 hz23
      have hi2 := hnoI4 b z0 z1 z3 hbz0 hbz1 hbz3 hz01 hz03 hz13
      have hi3 := hnoI4 b z0 z1 z2 hbz0 hbz1 hbz2 hz01 hz02 hz12
      -- Any two edges in {z0,z1,z2,z3} must share a vertex -> star -> contradiction with hi0..hi3!
      have hs01 : H z0 z1 ↔ H z1 z0 := ⟨hsym _ _, hsym _ _⟩
      have hs02 : H z0 z2 ↔ H z2 z0 := ⟨hsym _ _, hsym _ _⟩
      have hs03 : H z0 z3 ↔ H z3 z0 := ⟨hsym _ _, hsym _ _⟩
      have hs12 : H z1 z2 ↔ H z2 z1 := ⟨hsym _ _, hsym _ _⟩
      have hs13 : H z1 z3 ↔ H z3 z1 := ⟨hsym _ _, hsym _ _⟩
      have hs23 : H z2 z3 ↔ H z3 z2 := ⟨hsym _ _, hsym _ _⟩
      grind
    obtain ⟨c, d0, d1, d2, hbc, hbd0, hbd1, hbd2, hac, had0, had1, had2,
      hcd0, hcd1, hcd2, hd01, hd02, hd12, hncd0, hncd1, hncd2⟩ := hiso
    -- c has no neighbor in {d0, d1, d2}, and c ≠ b, and b's only neighbor is a, so ¬ H c b!
    have hncb : ¬ H c b := fun h => hac.symm (hb_only c (hsym _ _ h))
    -- By hmin c, c MUST be adjacent to a!
    have hca : H c a := by
      obtain ⟨w, hcw⟩ := hmin c
      have hw : w = a ∨ w = b ∨ w = c ∨ w = d0 ∨ w = d1 ∨ w = d2 := by
        have hcard : ({a, b, c, d0, d1, d2} : Finset (Fin 6)).card = 6 := by
          simp [hne_ba.symm, hac, had0, had1, had2, hbc, hbd0, hbd1, hbd2, hcd0, hcd1, hcd2, hd01, hd02, hd12]
        have heq : ({a, b, c, d0, d1, d2} : Finset (Fin 6)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard]; decide)
        have : w ∈ ({a, b, c, d0, d1, d2} : Finset (Fin 6)) := by rw [heq]; exact mem_univ w
        simpa [mem_insert, mem_singleton] using this
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcw
      · exact (hncb hcw).elim
      · exact (hirr _ hcw).elim
      · exact (hncd0 hcw).elim
      · exact (hncd1 hcw).elim
      · exact (hncd2 hcw).elim
    -- {d0, d1, d2} must be a triangle (else b, c, di, dj is an I_4!)
    have hnbc : ¬ H b c := fun h => hncb (hsym _ _ h)
    have hnbd0 : ¬ H b d0 := fun h => had0.symm (hb_only d0 h)
    have hnbd1 : ¬ H b d1 := fun h => had1.symm (hb_only d1 h)
    have hnbd2 : ¬ H b d2 := fun h => had2.symm (hb_only d2 h)
    have hd01e : H d0 d1 := by
      rcases hnoI4 b c d0 d1 hbc hbd0 hbd1 hcd0 hcd1 hd01 with h | h | h | h | h | h
      · exact (hnbc h).elim
      · exact (hnbd0 h).elim
      · exact (hnbd1 h).elim
      · exact (hncd0 h).elim
      · exact (hncd1 h).elim
      · exact h
    have hd02e : H d0 d2 := by
      rcases hnoI4 b c d0 d2 hbc hbd0 hbd2 hcd0 hcd2 hd02 with h | h | h | h | h | h
      · exact (hnbc h).elim
      · exact (hnbd0 h).elim
      · exact (hnbd2 h).elim
      · exact (hncd0 h).elim
      · exact (hncd2 h).elim
      · exact h
    have hd12e : H d1 d2 := by
      rcases hnoI4 b c d1 d2 hbc hbd1 hbd2 hcd1 hcd2 hd12 with h | h | h | h | h | h
      · exact (hnbc h).elim
      · exact (hnbd1 h).elim
      · exact (hnbd2 h).elim
      · exact (hncd1 h).elim
      · exact (hncd2 h).elim
      · exact h
    -- Since a does NOT have degree 5, a misses some x ≠ a!
    -- Since H a b and H a c, x must be in {d0, d1, d2}!
    obtain ⟨u, hua_ne, hnau⟩ := hdeg5 a
    have hu_in : u = d0 ∨ u = d1 ∨ u = d2 := by
      have hcard : ({a, b, c, d0, d1, d2} : Finset (Fin 6)).card = 6 := by
        simp [hne_ba.symm, hac, had0, had1, had2, hbc, hbd0, hbd1, hbd2, hcd0, hcd1, hcd2, hd01, hd02, hd12]
      have heq : ({a, b, c, d0, d1, d2} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard]; decide)
      have : u ∈ ({a, b, c, d0, d1, d2} : Finset (Fin 6)) := by rw [heq]; exact mem_univ u
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hua_ne rfl).elim
      · exact (hnau (hsym _ _ hba)).elim
      · exact (hnau (hsym _ _ hca)).elim
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hnab : H a b := hsym _ _ hba
    have hnac : H a c := hsym _ _ hca
    rcases hu_in with rfl | rfl | rfl
    · exact .inr (.inl ⟨u, a, b, c, d1, d2,
        had0.symm, hbd0.symm, hcd0.symm, hd01, hd02,
        hne_ba.symm, hac, had1, had2,
        hbc, hbd1, hbd2, hcd1, hcd2, hd12,
        fun h => hnau (hsym _ _ h), fun h => hnbd0 (hsym _ _ h), fun h => hncd0 (hsym _ _ h),
        hd01e, hd02e, hnab, hnac, hnbd0, hnbc, hnbd1, hnbd2⟩)
    · exact .inr (.inl ⟨u, a, b, c, d0, d2,
        had1.symm, hbd1.symm, hcd1.symm, hd01.symm, hd12,
        hne_ba.symm, hac, had0, had2,
        hbc, hbd0, hbd2, hcd0, hcd2, hd02,
        fun h => hnau (hsym _ _ h), fun h => hnbd1 (hsym _ _ h), fun h => hncd1 (hsym _ _ h),
        hsym _ _ hd01e, hd12e, hnab, hnac, hnbd1, hnbc, hnbd0, hnbd2⟩)
    · exact .inr (.inl ⟨u, a, b, c, d0, d1,
        had2.symm, hbd2.symm, hcd2.symm, hd02.symm, hd12.symm,
        hne_ba.symm, hac, had0, had1,
        hbc, hbd0, hbd1, hcd0, hcd1, hd01,
        fun h => hnau (hsym _ _ h), fun h => hnbd2 (hsym _ _ h), fun h => hncd2 (hsym _ _ h),
        hsym _ _ hd02e, hsym _ _ hd12e, hnab, hnac, hnbd2, hnbc, hnbd0, hnbd1⟩)
  -- Now EVERY vertex of H has degree >= 2!
  have hdeg2 : ∀ x : Fin 6, ∃ y z : Fin 6, y ≠ z ∧ H x y ∧ H x z := by
    intro x
    obtain ⟨y, hxy⟩ := hmin x
    by_contra h
    push_neg at h
    exact hdeg1 ⟨x, y, hxy, fun z hxz => by_contra fun hzy => h y z (Ne.symm hzy) hxy hxz⟩
  -- Pick any edge p0-p1, then by hnoI4 on the remaining 4 vertices there is a disjoint edge p2-p3!
  obtain ⟨p1, hp01⟩ := hmin 0
  have hne01 : (0 : Fin 6) ≠ p1 := fun h => hirr 0 (h ▸ hp01)
  obtain ⟨z0, z1, z2, z3, h0z0, h0z1, h0z2, h0z3, h1z0, h1z1, h1z2, h1z3,
    hz01, hz02, hz03, hz12, hz13, hz23⟩ := rest4 0 p1 hne01
  have h2m : ∃ a0 a1 a2 a3 a4 a5 : Fin 6,
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧
      a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧ a3 ≠ a4 ∧ a3 ≠ a5 ∧ a4 ≠ a5 ∧
      H a0 a1 ∧ H a2 a3 := by
    rcases hnoI4 z0 z1 z2 z3 hz01 hz02 hz03 hz12 hz13 hz23 with h | h | h | h | h | h
    · exact ⟨0, p1, z0, z1, z2, z3, hne01, h0z0, h0z1, h0z2, h0z3, h1z0, h1z1, h1z2, h1z3, hz01, hz02, hz03, hz12, hz13, hz23, hp01, h⟩
    · exact ⟨0, p1, z0, z2, z1, z3, hne01, h0z0, h0z2, h0z1, h0z3, h1z0, h1z2, h1z1, h1z3, hz02, hz01, hz03, hz12.symm, hz23, hz13, hp01, h⟩
    · exact ⟨0, p1, z0, z3, z1, z2, hne01, h0z0, h0z3, h0z1, h0z2, h1z0, h1z3, h1z1, h1z2, hz03, hz01, hz02, hz13.symm, hz23.symm, hz12, hp01, h⟩
    · exact ⟨0, p1, z1, z2, z0, z3, hne01, h0z1, h0z2, h0z0, h0z3, h1z1, h1z2, h1z0, h1z3, hz12, hz01.symm, hz13, hz02.symm, hz23, hz03, hp01, h⟩
    · exact ⟨0, p1, z1, z3, z0, z2, hne01, h0z1, h0z3, h0z0, h0z2, h1z1, h1z3, h1z0, h1z2, hz13, hz01.symm, hz12, hz03.symm, hz23.symm, hz02, hp01, h⟩
    · exact ⟨0, p1, z2, z3, z0, z1, hne01, h0z2, h0z3, h0z0, h0z1, h1z2, h1z3, h1z0, h1z1, hz23, hz02.symm, hz12.symm, hz03.symm, hz13.symm, hz01, hp01, h⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, h01, h02, h03, h04, h05, h12, h13, h14, h15,
    h23, h24, h25, h34, h35, h45, ha01, ha23⟩ := h2m
  have hn45 : ¬ H a4 a5 := fun h => hnoPM a0 a1 a2 a3 a4 a5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 ⟨ha01, ha23, h⟩
  have hn54 : ¬ H a5 a4 := fun h => hn45 (hsym _ _ h)
  -- Helper: every vertex is one of a0..a5
  have hall6 : ∀ w : Fin 6, w = a0 ∨ w = a1 ∨ w = a2 ∨ w = a3 ∨ w = a4 ∨ w = a5 := by
    intro w
    have hcard : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)).card = 6 := by
      simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    have heq : ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; decide)
    have : w ∈ ({a0, a1, a2, a3, a4, a5} : Finset (Fin 6)) := by rw [heq]; exact mem_univ w
    simpa [mem_insert, mem_singleton] using this
  -- Every neighbor of a4 (resp. a5) is in {a0, a1, a2, a3}
  have h4_nbs : (H a4 a0 ∧ H a4 a1) ∨ (H a4 a2 ∧ H a4 a3) ∨
      ((H a4 a0 ∨ H a4 a1) ∧ (H a4 a2 ∨ H a4 a3)) := by
    obtain ⟨x, y, hxy, hx, hy⟩ := hdeg2 a4
    rcases hall6 x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact (hirr _ hx).elim | exact (hirr _ hy).elim |
      exact (hn45 hx).elim | exact (hn45 hy).elim | grind
  have h5_nbs : (H a5 a0 ∧ H a5 a1) ∨ (H a5 a2 ∧ H a5 a3) ∨
      ((H a5 a0 ∨ H a5 a1) ∧ (H a5 a2 ∨ H a5 a3)) := by
    obtain ⟨x, y, hxy, hx, hy⟩ := hdeg2 a5
    rcases hall6 x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact (hirr _ hx).elim | exact (hirr _ hy).elim |
      exact (hn54 hx).elim | exact (hn54 hy).elim | grind
  -- Helper: if {b0, b1, b2} and {c0, c1, c2} are disjoint triangles, there are NO edges between them!
  have mk_k33 : ∀ b0 b1 b2 c0 c1 c2 : Fin 6,
      b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      b0 ≠ c0 → b0 ≠ c1 → b0 ≠ c2 → b1 ≠ c0 → b1 ≠ c1 → b1 ≠ c2 → b2 ≠ c0 → b2 ≠ c1 → b2 ≠ c2 →
      H b0 b1 → H b0 b2 → H b1 b2 → H c0 c1 → H c0 c2 → H c1 c2 →
      ∃ b0 b1 b2 c0 c1 c2 : Fin 6,
        b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧
        b0 ≠ c0 ∧ b0 ≠ c1 ∧ b0 ≠ c2 ∧ b1 ≠ c0 ∧ b1 ≠ c1 ∧ b1 ≠ c2 ∧ b2 ≠ c0 ∧ b2 ≠ c1 ∧ b2 ≠ c2 ∧
        H b0 b1 ∧ H b0 b2 ∧ H b1 b2 ∧ H c0 c1 ∧ H c0 c2 ∧ H c1 c2 ∧
        ¬ H b0 c0 ∧ ¬ H b0 c1 ∧ ¬ H b0 c2 ∧ ¬ H b1 c0 ∧ ¬ H b1 c1 ∧ ¬ H b1 c2 ∧ ¬ H b2 c0 ∧ ¬ H b2 c1 ∧ ¬ H b2 c2 := by
    intro b0 b1 b2 c0 c1 c2 hb01 hb02 hb12 hc01 hc02 hc12 h00 h01' h02' h10 h11 h12' h20 h21 h22'
      e01 e02 e12 f01 f02 f12
    refine ⟨b0, b1, b2, c0, c1, c2, hb01, hb02, hb12, hc01, hc02, hc12,
      h00, h01', h02', h10, h11, h12', h20, h21, h22', e01, e02, e12, f01, f02, f12,
      fun h => hnoPM b0 c0 b1 b2 c1 c2 h00 hb01 hb02 h01' h02' h10.symm h20.symm hc01 hc02 hb12 h11 h12' h21 h22' hc12 ⟨h, e12, f12⟩,
      fun h => hnoPM b0 c1 b1 b2 c0 c2 h01' hb01 hb02 h00 h02' h11.symm h21.symm hc01.symm hc12 hb12 h10 h12' h20 h22' hc02 ⟨h, e12, f02⟩,
      fun h => hnoPM b0 c2 b1 b2 c0 c1 h02' hb01 hb02 h00 h01' h12'.symm h22'.symm hc02.symm hc12.symm hb12 h10 h11 h20 h21 hc01 ⟨h, e12, f01⟩,
      fun h => hnoPM b1 c0 b0 b2 c1 c2 h10 hb01.symm hb12 h11 h12' h00.symm h20.symm hc01 hc02 hb02 h01' h02' h21 h22' hc12 ⟨h, e02, f12⟩,
      fun h => hnoPM b1 c1 b0 b2 c0 c2 h11 hb01.symm hb12 h10 h12' h01'.symm h21.symm hc01.symm hc12 hb02 h00 h02' h20 h22' hc02 ⟨h, e02, f02⟩,
      fun h => hnoPM b1 c2 b0 b2 c0 c1 h12' hb01.symm hb12 h10 h11 h02'.symm h22'.symm hc02.symm hc12.symm hb02 h00 h01' h20 h21 hc01 ⟨h, e02, f01⟩,
      fun h => hnoPM b2 c0 b0 b1 c1 c2 h20 hb02.symm hb12.symm h21 h22' h00.symm h10.symm hc01 hc02 hb01 h01' h02' h11 h12' hc12 ⟨h, e01, f12⟩,
      fun h => hnoPM b2 c1 b0 b1 c0 c2 h21 hb02.symm hb12.symm h20 h22' h01'.symm h11.symm hc01.symm hc12 hb01 h00 h02' h10 h12' hc02 ⟨h, e01, f02⟩,
      fun h => hnoPM b2 c2 b0 b1 c0 c1 h22' hb02.symm hb12.symm h20 h21 h02'.symm h12'.symm hc02.symm hc12.symm hb01 h00 h01' h10 h11 hc01 ⟨h, e01, f01⟩⟩
  -- Case split on h4_nbs and h5_nbs!
  -- First, any cross-matching gives a PM:
  have hpm_40_51 : ¬ (H a4 a0 ∧ H a5 a1) := fun ⟨h1, h2⟩ => hnoPM a4 a0 a5 a1 a2 a3 h04.symm h45 h14.symm h24.symm h34.symm h05 h01 h02 h03 h15.symm h25.symm h35.symm h12 h13 h23 ⟨h1, h2, ha23⟩
  have hpm_41_50 : ¬ (H a4 a1 ∧ H a5 a0) := fun ⟨h1, h2⟩ => hnoPM a4 a1 a5 a0 a2 a3 h14.symm h45 h04.symm h24.symm h34.symm h15 h01.symm h12 h13 h05.symm h25.symm h35.symm h02 h03 h23 ⟨h1, h2, ha23⟩
  have hpm_42_53 : ¬ (H a4 a2 ∧ H a5 a3) := fun ⟨h1, h2⟩ => hnoPM a0 a1 a4 a2 a5 a3 h01 h04 h02 h05 h03 h14 h12 h15 h13 h24.symm h45 h34.symm h25 h23 h35.symm ⟨ha01, h1, h2⟩
  have hpm_43_52 : ¬ (H a4 a3 ∧ H a5 a2) := fun ⟨h1, h2⟩ => hnoPM a0 a1 a4 a3 a5 a2 h01 h04 h03 h05 h02 h14 h13 h15 h12 h34.symm h45 h24.symm h35 h23.symm h25.symm ⟨ha01, h1, h2⟩
  rcases h4_nbs with ⟨h40, h41⟩ | ⟨h42, h43⟩ | ⟨h4_01, h4_23⟩
  · -- a4 adj a0, a1 -> a5 cannot adj a0 or a1 -> a5 adj a2, a3!
    have hn50 : ¬ H a5 a0 := fun h => hpm_41_50 ⟨h41, h⟩
    have hn51 : ¬ H a5 a1 := fun h => hpm_40_51 ⟨h40, h⟩
    have ⟨h52, h53⟩ : H a5 a2 ∧ H a5 a3 := by grind
    exact .inl (mk_k33 a0 a1 a4 a2 a3 a5 h01 h04 h14 h23 h25 h35 h02 h03 h05 h12 h13 h15 h24.symm h34.symm h45
      ha01 (hsym _ _ h40) (hsym _ _ h41) ha23 (hsym _ _ h52) (hsym _ _ h53))
  · -- a4 adj a2, a3 -> a5 cannot adj a2 or a3 -> a5 adj a0, a1!
    have hn52 : ¬ H a5 a2 := fun h => hpm_43_52 ⟨h43, h⟩
    have hn53 : ¬ H a5 a3 := fun h => hpm_42_53 ⟨h42, h⟩
    have ⟨h50, h51⟩ : H a5 a0 ∧ H a5 a1 := by grind
    exact .inl (mk_k33 a0 a1 a5 a2 a3 a4 h01 h05 h15 h23 h24 h34 h02 h03 h04 h12 h13 h14 h25.symm h35.symm h45.symm
      ha01 (hsym _ _ h50) (hsym _ _ h51) ha23 (hsym _ _ h42) (hsym _ _ h43))
  · rcases h5_nbs with ⟨h50, h51⟩ | ⟨h52, h53⟩ | ⟨h5_01, h5_23⟩
    · exfalso; rcases h4_01 with h40 | h41
      · exact hpm_40_51 ⟨h40, h51⟩
      · exact hpm_41_50 ⟨h41, h50⟩
    · exfalso; rcases h4_23 with h42 | h43
      · exact hpm_42_53 ⟨h42, h53⟩
      · exact hpm_43_52 ⟨h43, h52⟩
    · -- Both a4 and a5 have a neighbor in {a0,a1} and a neighbor in {a2,a3}.
      -- By hpm_40_51 etc., they must share the SAME neighbor in {a0,a1} AND the SAME neighbor in {a2,a3},
      -- and miss the other two {u, w}. Then {u, w, a4, a5} has an edge u-w (by hnoI4), giving a PM!
      exfalso
      rcases h4_01 with h40 | h41 <;> rcases h4_23 with h42 | h43 <;>
      rcases h5_01 with h50 | h51 <;> rcases h5_23 with h52 | h53
      · -- both adj a0, a2 -> miss a1, a3 -> a1 adj a3 -> PM {a4-a0, a5-a2, a1-a3}!
        have h13e : H a1 a3 := by
          rcases hnoI4 a1 a3 a4 a5 h13 h14 h15 h34 h35 h45 with h | h | h | h | h | h
          · exact h
          · exact (hpm_41_50 ⟨hsym _ _ h, h50⟩).elim
          · exact (hpm_40_51 ⟨h40, hsym _ _ h⟩).elim
          · exact (hpm_43_52 ⟨hsym _ _ h, h52⟩).elim
          · exact (hpm_42_53 ⟨h42, hsym _ _ h⟩).elim
          · exact (hn45 h).elim
        exact hnoPM a4 a0 a5 a2 a1 a3 h04.symm h45 h24.symm h14.symm h34.symm h05 h02 h01 h03 h25.symm h15.symm h35.symm h12.symm h23 h13 ⟨h40, h52, h13e⟩
      · exact hpm_42_53 ⟨h42, h53⟩
      · exact hpm_40_51 ⟨h40, h51⟩
      · exact hpm_40_51 ⟨h40, h51⟩
      · exact hpm_43_52 ⟨h43, h52⟩
      · -- both adj a0, a3 -> miss a1, a2 -> a1 adj a2 -> PM {a4-a0, a5-a3, a1-a2}!
        have h12e : H a1 a2 := by
          rcases hnoI4 a1 a2 a4 a5 h12 h14 h15 h24 h25 h45 with h | h | h | h | h | h
          · exact h
          · exact (hpm_41_50 ⟨hsym _ _ h, h50⟩).elim
          · exact (hpm_40_51 ⟨h40, hsym _ _ h⟩).elim
          · exact (hpm_42_53 ⟨hsym _ _ h, h53⟩).elim
          · exact (hpm_43_52 ⟨h43, hsym _ _ h⟩).elim
          · exact (hn45 h).elim
        exact hnoPM a4 a0 a5 a3 a1 a2 h04.symm h45 h34.symm h14.symm h24.symm h05 h03 h01 h02 h35.symm h15.symm h25.symm h13.symm h23.symm h12 ⟨h40, h53, h12e⟩
      · exact hpm_40_51 ⟨h40, h51⟩
      · exact hpm_40_51 ⟨h40, h51⟩
      · exact hpm_41_50 ⟨h41, h50⟩
      · exact hpm_41_50 ⟨h41, h50⟩
      · -- both adj a1, a2 -> miss a0, a3 -> a0 adj a3 -> PM {a4-a1, a5-a2, a0-a3}!
        have h03e : H a0 a3 := by
          rcases hnoI4 a0 a3 a4 a5 h03 h04 h05 h34 h35 h45 with h | h | h | h | h | h
          · exact h
          · exact (hpm_40_51 ⟨hsym _ _ h, h51⟩).elim
          · exact (hpm_41_50 ⟨h41, hsym _ _ h⟩).elim
          · exact (hpm_43_52 ⟨hsym _ _ h, h52⟩).elim
          · exact (hpm_42_53 ⟨h42, hsym _ _ h⟩).elim
          · exact (hn45 h).elim
        exact hnoPM a4 a1 a5 a2 a0 a3 h14.symm h45 h24.symm h04.symm h34.symm h15 h12 h01.symm h13 h25.symm h05.symm h35.symm h02.symm h23 h03 ⟨h41, h52, h03e⟩
      · exact hpm_42_53 ⟨h42, h53⟩
      · exact hpm_41_50 ⟨h41, h50⟩
      · exact hpm_41_50 ⟨h41, h50⟩
      · exact hpm_43_52 ⟨h43, h52⟩
      · -- both adj a1, a3 -> miss a0, a2 -> a0 adj a2 -> PM {a4-a1, a5-a3, a0-a2}!
        have h02e : H a0 a2 := by
          rcases hnoI4 a0 a2 a4 a5 h02 h04 h05 h24 h25 h45 with h | h | h | h | h | h
          · exact h
          · exact (hpm_40_51 ⟨hsym _ _ h, h51⟩).elim
          · exact (hpm_41_50 ⟨h41, hsym _ _ h⟩).elim
          · exact (hpm_42_53 ⟨hsym _ _ h, h53⟩).elim
          · exact (hpm_43_52 ⟨h43, hsym _ _ h⟩).elim
          · exact (hn45 h).elim
        exact hnoPM a4 a1 a5 a3 a0 a2 h14.symm h45 h34.symm h04.symm h24.symm h15 h13 h01.symm h12 h35.symm h05.symm h25.symm h03.symm h23.symm h02 ⟨h41, h53, h02e⟩

/-! #### Main Theorem H2 -/

private lemma card_sdiff_eq_two_exists {n : ℕ} {A B : Finset (Fin n)} (hsub : B ⊆ A)
    (hA : A.card = 6) (hB : B.card = 4) :
    ∃ x y : Fin n, x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ x ∉ B ∧ y ∉ B := by
  have hc : (A \ B).card = 2 := by rw [card_sdiff_of_subset hsub, hA, hB]
  obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp hc
  have hx : x ∈ A \ B := by rw [heq]; simp
  have hy : y ∈ A \ B := by rw [heq]; simp
  exact ⟨x, y, hxy, (mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1, (mem_sdiff.mp hx).2, (mem_sdiff.mp hy).2⟩

private lemma card_sdiff_eq_three_exists {n : ℕ} {A B : Finset (Fin n)} (hsub : B ⊆ A)
    (hA : A.card = 6) (hB : B.card = 3) :
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B := by
  have hc : (A \ B).card = 3 := by rw [card_sdiff_of_subset hsub, hA, hB]
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ := card_eq_three.mp hc
  have hx : x ∈ A \ B := by rw [heq]; simp
  have hy : y ∈ A \ B := by rw [heq]; simp
  have hz : z ∈ A \ B := by rw [heq]; simp
  exact ⟨x, y, z, hxy, hxz, hyz,
    (mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1, (mem_sdiff.mp hz).1,
    (mem_sdiff.mp hx).2, (mem_sdiff.mp hy).2, (mem_sdiff.mp hz).2⟩

private lemma deg6_at_most_one_outside {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 6) {b : Fin n} {S : Finset (Fin n)}
    (hS_sub : S ⊆ G.neighborFinset b) (hS_card : S.card = 5)
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S)
    (hbx : G.Adj b x) (hby : G.Adj b y) : False := by
  have hsub : insert x (insert y S) ⊆ G.neighborFinset b := by
    intro w hw
    simp only [mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact (mem_neighborFinset G b _).mpr hbx
    · exact (mem_neighborFinset G b _).mpr hby
    · exact hS_sub hw
  have hcard : (insert x (insert y S)).card = 7 := by
    rw [card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem hy, hS_card]
  have hle := card_le_card hsub
  rw [hcard, card_neighborFinset_eq_degree, hreg b] at hle
  omega

private lemma main_H2 : OMA.R_e_topp46_3d_orth_2bend_R1_H2_R1.H2 := by
  intro n G _ hreg hblock ⟨v, hv⟩ hswitch
  push_neg at hv
  obtain ⟨htwin, hk5⟩ := hv
  -- Enumerate N(v) as enum : Fin 6 → Fin n
  have hcard_v : (G.neighborFinset v).card = 6 := by
    rw [card_neighborFinset_eq_degree, hreg v]
  let eEquiv : Fin 6 ≃ G.neighborFinset v :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_v])).symm
  let enum : Fin 6 → Fin n := fun i => (eEquiv i).val
  have henum_inj : Function.Injective enum := fun i j h => eEquiv.injective (Subtype.ext h)
  have henum_adj : ∀ i, G.Adj v (enum i) := fun i => (mem_neighborFinset G v _).mp (eEquiv i).property
  have henum_ne_v : ∀ i, enum i ≠ v := fun i => (henum_adj i).ne.symm
  -- Complement graph H on Fin 6
  let H : Fin 6 → Fin 6 → Prop := fun i j => i ≠ j ∧ ¬ G.Adj (enum i) (enum j)
  have hH_sym : ∀ i j, H i j → H j i := fun i j ⟨hne, hna⟩ => ⟨hne.symm, fun h => hna h.symm⟩
  have hH_irr : ∀ i, ¬ H i i := fun i ⟨h, _⟩ => h rfl
  have hH_min : ∀ i, ∃ j, H i j := by
    intro i
    obtain ⟨w, hvw, hwi, hna⟩ := htwin (enum i) (henum_adj i)
    let j := eEquiv.symm ⟨w, (mem_neighborFinset G v w).mpr hvw⟩
    have hj : enum j = w := by simp [enum, j]
    refine ⟨j, fun hij => hwi (by rw [← hj, ← hij]), fun h => hna (hj ▸ h)⟩
  have hH_noI4 : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H a b ∨ H a c ∨ H a d ∨ H b c ∨ H b d ∨ H c d := by
    intro a b c d hab hac had hbc hbd hcd
    by_contra h
    simp only [H, not_or, not_and, not_not] at h
    exact hk5 (enum a) (enum b) (enum c) (enum d)
      (henum_adj a) (henum_adj b) (henum_adj c) (henum_adj d)
      (h.1 hab) (h.2.1 hac) (h.2.2.1 had) (h.2.2.2.1 hbc) (h.2.2.2.2.1 hbd) (h.2.2.2.2.2 hcd)
  have hH_noPM : ∀ a0 a1 a2 a3 a4 a5 : Fin 6,
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 → a0 ≠ a5 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a1 ≠ a5 →
      a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 →
      a3 ≠ a4 → a3 ≠ a5 → a4 ≠ a5 →
      ¬ (H a0 a1 ∧ H a2 a3 ∧ H a4 a5) := by
    intro a0 a1 a2 a3 a4 a5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 ⟨e1, e2, e3⟩
    have hdis := no_zero_pairing hreg hblock
      (henum_adj a0) (henum_adj a1) (henum_adj a2) (henum_adj a3) (henum_adj a4) (henum_adj a5)
      (henum_inj.ne h01) (henum_inj.ne h02) (henum_inj.ne h03) (henum_inj.ne h04) (henum_inj.ne h05)
      (henum_inj.ne h12) (henum_inj.ne h13) (henum_inj.ne h14) (henum_inj.ne h15)
      (henum_inj.ne h23) (henum_inj.ne h24) (henum_inj.ne h25)
      (henum_inj.ne h34) (henum_inj.ne h35) (henum_inj.ne h45)
    rcases hdis with h | h | h
    · exact e1.2 h
    · exact e2.2 h
    · exact e3.2 h
  rcases fin6_no_pm_class H hH_sym hH_irr hH_min hH_noI4 hH_noPM with hK33 | hDeg3 | hDeg2
  · -- Case 1: G[N(v)] = K_{3,3} -> forces closed K_{3,3,3} component!
    obtain ⟨b0i, b1i, b2i, c0i, c1i, c2i,
      hb01, hb02, hb12, hc01, hc02, hc12,
      h00, h01, h02, h10, h11, h12, h20, h21, h22,
      hnb01, hnb02, hnb12, hnc01, hnc02, hnc12,
      ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22⟩ := hK33
    let b0 := enum b0i; let b1 := enum b1i; let b2 := enum b2i
    let c0 := enum c0i; let c1 := enum c1i; let c2 := enum c2i
    have adj_bc : ∀ i j : Fin 3,
        G.Adj (![b0, b1, b2] i) (![c0, c1, c2] j) := by
      intro i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact by_contra fun h => ha00 ⟨h00, h⟩
      · exact by_contra fun h => ha01 ⟨h01, h⟩
      · exact by_contra fun h => ha02 ⟨h02, h⟩
      · exact by_contra fun h => ha10 ⟨h10, h⟩
      · exact by_contra fun h => ha11 ⟨h11, h⟩
      · exact by_contra fun h => ha12 ⟨h12, h⟩
      · exact by_contra fun h => ha20 ⟨h20, h⟩
      · exact by_contra fun h => ha21 ⟨h21, h⟩
      · exact by_contra fun h => ha22 ⟨h22, h⟩
    have hb0v : G.Adj b0 v := (henum_adj b0i).symm
    have hb1v : G.Adj b1 v := (henum_adj b1i).symm
    have hb2v : G.Adj b2 v := (henum_adj b2i).symm
    have hc0v : G.Adj c0 v := (henum_adj c0i).symm
    have hc1v : G.Adj c1 v := (henum_adj c1i).symm
    have hc2v : G.Adj c2 v := (henum_adj c2i).symm
    -- Helper: for any b in {b0, b1, b2}, b has 2 external neighbors x, y not in N[v],
    -- and BOTH x, y are adjacent to c0, c1, c2!
    have ext_b : ∀ (b : Fin n), G.Adj b v → G.Adj b c0 → G.Adj b c1 → G.Adj b c2 →
        ¬ G.Adj b b0 → ¬ G.Adj b b1 → ¬ G.Adj b b2 →
        ∃ x y : Fin n, x ≠ y ∧ G.Adj b x ∧ G.Adj b y ∧
          ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v ∧
          G.Adj x c0 ∧ G.Adj x c1 ∧ G.Adj x c2 ∧
          G.Adj y c0 ∧ G.Adj y c1 ∧ G.Adj y c2 := by
      intro b hbv hbc0 hbc1 hbc2 hnb0 hnb1 hnb2
      let B4 : Finset (Fin n) := {v, c0, c1, c2}
      have hB4_sub : B4 ⊆ G.neighborFinset b := by
        intro w hw; simp only [B4, mem_insert, mem_singleton] at hw
        rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl | rfl <;> assumption
      have hB4_card : B4.card = 4 := by
        simp [B4, c0, c1, c2, (henum_ne_v c0i).symm, (henum_ne_v c1i).symm, (henum_ne_v c2i).symm,
          henum_inj.ne hc01, henum_inj.ne hc02, henum_inj.ne hc12]
      obtain ⟨x, y, hxy, hxN, hyN, hxB, hyB⟩ :=
        card_sdiff_eq_two_exists hB4_sub (by rw [card_neighborFinset_eq_degree, hreg b]) hB4_card
      have hbx : G.Adj b x := (mem_neighborFinset G b x).mp hxN
      have hby : G.Adj b y := (mem_neighborFinset G b y).mp hyN
      simp only [B4, mem_insert, mem_singleton, not_or] at hxB hyB
      have hnvx : ¬ G.Adj v x := by
        intro hvx
        let j := eEquiv.symm ⟨x, (mem_neighborFinset G v x).mpr hvx⟩
        have hj : enum j = x := by simp [enum, j]
        have hcard6 : ({b0i, b1i, b2i, c0i, c1i, c2i} : Finset (Fin 6)).card = 6 := by
          simp [hb01, hb02, hb12, hc01, hc02, hc12, h00, h01, h02, h10, h11, h12, h20, h21, h22]
        have heq6 : ({b0i, b1i, b2i, c0i, c1i, c2i} : Finset (Fin 6)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard6]; decide)
        have : j ∈ ({b0i, b1i, b2i, c0i, c1i, c2i} : Finset (Fin 6)) := by rw [heq6]; exact mem_univ j
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnb0 (by dsimp only [b0]; rwa [hj])
        · exact hnb1 (by dsimp only [b1]; rwa [hj])
        · exact hnb2 (by dsimp only [b2]; rwa [hj])
        · exact hxB.2.1 hj.symm
        · exact hxB.2.2.1 hj.symm
        · exact hxB.2.2.2 hj.symm
      have hnvy : ¬ G.Adj v y := by
        intro hvy
        let j := eEquiv.symm ⟨y, (mem_neighborFinset G v y).mpr hvy⟩
        have hj : enum j = y := by simp [enum, j]
        have hcard6 : ({b0i, b1i, b2i, c0i, c1i, c2i} : Finset (Fin 6)).card = 6 := by
          simp [hb01, hb02, hb12, hc01, hc02, hc12, h00, h01, h02, h10, h11, h12, h20, h21, h22]
        have heq6 : ({b0i, b1i, b2i, c0i, c1i, c2i} : Finset (Fin 6)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard6]; decide)
        have : j ∈ ({b0i, b1i, b2i, c0i, c1i, c2i} : Finset (Fin 6)) := by rw [heq6]; exact mem_univ j
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnb0 (by dsimp only [b0]; rwa [hj])
        · exact hnb1 (by dsimp only [b1]; rwa [hj])
        · exact hnb2 (by dsimp only [b2]; rwa [hj])
        · exact hyB.2.1 hj.symm
        · exact hyB.2.2.1 hj.symm
        · exact hyB.2.2.2 hj.symm
      have hxc0 : G.Adj x c0 := by
        rcases no_zero_pairing hreg hblock hbv hby hbx hbc0 hbc1 hbc2
          (Ne.symm hyB.1) (Ne.symm hxB.1) (henum_ne_v c0i).symm (henum_ne_v c1i).symm (henum_ne_v c2i).symm
          hxy.symm hyB.2.1 hyB.2.2.1 hyB.2.2.2 hxB.2.1 hxB.2.2.1 hxB.2.2.2
          (henum_inj.ne hc01) (henum_inj.ne hc02) (henum_inj.ne hc12) with h | h | h
        · exact (hnvy h).elim
        · exact h
        · exact (hnc12.2 h).elim
      have hxc1 : G.Adj x c1 := by
        rcases no_zero_pairing hreg hblock hbv hby hbx hbc1 hbc0 hbc2
          (Ne.symm hyB.1) (Ne.symm hxB.1) (henum_ne_v c1i).symm (henum_ne_v c0i).symm (henum_ne_v c2i).symm
          hxy.symm hyB.2.2.1 hyB.2.1 hyB.2.2.2 hxB.2.2.1 hxB.2.1 hxB.2.2.2
          (henum_inj.ne hc01.symm) (henum_inj.ne hc12) (henum_inj.ne hc02) with h | h | h
        · exact (hnvy h).elim
        · exact h
        · exact (hnc02.2 h).elim
      have hxc2 : G.Adj x c2 := by
        rcases no_zero_pairing hreg hblock hbv hby hbx hbc2 hbc0 hbc1
          (Ne.symm hyB.1) (Ne.symm hxB.1) (henum_ne_v c2i).symm (henum_ne_v c0i).symm (henum_ne_v c1i).symm
          hxy.symm hyB.2.2.2 hyB.2.1 hyB.2.2.1 hxB.2.2.2 hxB.2.1 hxB.2.2.1
          (henum_inj.ne hc02.symm) (henum_inj.ne hc12.symm) (henum_inj.ne hc01) with h | h | h
        · exact (hnvy h).elim
        · exact h
        · exact (hnc01.2 h).elim
      have hyc0 : G.Adj y c0 := by
        rcases no_zero_pairing hreg hblock hbv hbx hby hbc0 hbc1 hbc2
          (Ne.symm hxB.1) (Ne.symm hyB.1) (henum_ne_v c0i).symm (henum_ne_v c1i).symm (henum_ne_v c2i).symm
          hxy hxB.2.1 hxB.2.2.1 hxB.2.2.2 hyB.2.1 hyB.2.2.1 hyB.2.2.2
          (henum_inj.ne hc01) (henum_inj.ne hc02) (henum_inj.ne hc12) with h | h | h
        · exact (hnvx h).elim
        · exact h
        · exact (hnc12.2 h).elim
      have hyc1 : G.Adj y c1 := by
        rcases no_zero_pairing hreg hblock hbv hbx hby hbc1 hbc0 hbc2
          (Ne.symm hxB.1) (Ne.symm hyB.1) (henum_ne_v c1i).symm (henum_ne_v c0i).symm (henum_ne_v c2i).symm
          hxy hxB.2.2.1 hxB.2.1 hxB.2.2.2 hyB.2.2.1 hyB.2.1 hyB.2.2.2
          (henum_inj.ne hc01.symm) (henum_inj.ne hc12) (henum_inj.ne hc02) with h | h | h
        · exact (hnvx h).elim
        · exact h
        · exact (hnc02.2 h).elim
      have hyc2 : G.Adj y c2 := by
        rcases no_zero_pairing hreg hblock hbv hbx hby hbc2 hbc0 hbc1
          (Ne.symm hxB.1) (Ne.symm hyB.1) (henum_ne_v c2i).symm (henum_ne_v c0i).symm (henum_ne_v c1i).symm
          hxy hxB.2.2.2 hxB.2.1 hxB.2.2.1 hyB.2.2.2 hyB.2.1 hyB.2.2.1
          (henum_inj.ne hc02.symm) (henum_inj.ne hc12.symm) (henum_inj.ne hc01) with h | h | h
        · exact (hnvx h).elim
        · exact h
        · exact (hnc01.2 h).elim
      exact ⟨x, y, hxy, hbx, hby, hnvx, hnvy, hxB.1, hyB.1, hxc0, hxc1, hxc2, hyc0, hyc1, hyc2⟩
    -- Apply ext_b to b0, b1, b2!
    obtain ⟨x, y, hxy, hb0x, hb0y, hnvx, hnvy, hxv, hyv, hxc0, hxc1, hxc2, hyc0, hyc1, hyc2⟩ :=
      ext_b b0 hb0v (adj_bc 0 0) (adj_bc 0 1) (adj_bc 0 2) (G.loopless.irrefl _) hnb01.2 hnb02.2
    obtain ⟨x1, y1, hxy1, hb1x1, hb1y1, hnvx1, hnvy1, hx1v, hy1v, hx1c0, _, _, hy1c0, _, _⟩ :=
      ext_b b1 hb1v (adj_bc 1 0) (adj_bc 1 1) (adj_bc 1 2) (fun h => hnb01.2 h.symm) (G.loopless.irrefl _) hnb12.2
    obtain ⟨x2, y2, hxy2, hb2x2, hb2y2, hnvx2, hnvy2, hx2v, hy2v, hx2c0, _, _, hy2c0, _, _⟩ :=
      ext_b b2 hb2v (adj_bc 2 0) (adj_bc 2 1) (adj_bc 2 2) (fun h => hnb02.2 h.symm) (fun h => hnb12.2 h.symm) (G.loopless.irrefl _)
    -- Note x, y are distinct from v, b0, b1, b2, c0, c1, c2 (since ¬ G.Adj v x, ¬ G.Adj v y, x ≠ v, y ≠ v)
    have hx_ne : ∀ i : Fin 6, x ≠ enum i := fun i h => hnvx (h ▸ henum_adj i)
    have hy_ne : ∀ i : Fin 6, y ≠ enum i := fun i h => hnvy (h ▸ henum_adj i)
    -- Therefore N(c0) = {v, x, y, b0, b1, b2} (6 distinct vertices!)
    have hc0_eq : G.neighborFinset c0 = {v, x, y, b0, b1, b2} := by
      have hsub : ({v, x, y, b0, b1, b2} : Finset (Fin n)) ⊆ G.neighborFinset c0 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hc0v
        · exact hxc0.symm
        · exact hyc0.symm
        · exact (adj_bc 0 0).symm
        · exact (adj_bc 1 0).symm
        · exact (adj_bc 2 0).symm
      have hcard : ({v, x, y, b0, b1, b2} : Finset (Fin n)).card = 6 := by
        simp [b0, b1, b2, hxv.symm, hyv.symm, (henum_ne_v b0i).symm, (henum_ne_v b1i).symm, (henum_ne_v b2i).symm,
          hxy, hx_ne b0i, hx_ne b1i, hx_ne b2i, hy_ne b0i, hy_ne b1i, hy_ne b2i,
          henum_inj.ne hb01, henum_inj.ne hb02, henum_inj.ne hb12]
      exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg c0, hcard])).symm
    -- Hence {x1, y1} = {x, y} and {x2, y2} = {x, y}!
    have hin_xy : ∀ z : Fin n, G.Adj z c0 → ¬ G.Adj v z → z ≠ v → z = x ∨ z = y := by
      intro z hzc0 hnvz hzv
      have hz : z ∈ G.neighborFinset c0 := (mem_neighborFinset G c0 z).mpr hzc0.symm
      rw [hc0_eq] at hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hzv rfl).elim
      · exact .inl rfl
      · exact .inr rfl
      · exact (hnvz (henum_adj b0i)).elim
      · exact (hnvz (henum_adj b1i)).elim
      · exact (hnvz (henum_adj b2i)).elim
    have hb1x : G.Adj b1 x ∧ G.Adj b1 y := by
      rcases hin_xy x1 hx1c0 hnvx1 hx1v with rfl | rfl <;>
      rcases hin_xy y1 hy1c0 hnvy1 hy1v with rfl | rfl
      · exact (hxy1 rfl).elim
      · exact ⟨hb1x1, hb1y1⟩
      · exact ⟨hb1y1, hb1x1⟩
      · exact (hxy1 rfl).elim
    have hb2x : G.Adj b2 x ∧ G.Adj b2 y := by
      rcases hin_xy x2 hx2c0 hnvx2 hx2v with rfl | rfl <;>
      rcases hin_xy y2 hy2c0 hnvy2 hy2v with rfl | rfl
      · exact (hxy2 rfl).elim
      · exact ⟨hb2x2, hb2y2⟩
      · exact ⟨hb2y2, hb2x2⟩
      · exact (hxy2 rfl).elim
    -- Now assemble the 9-vertex K_{3,3,3} map e : Fin 9 → Fin n!
    let e : Fin 9 → Fin n := ![v, x, y, b0, b1, b2, c0, c1, c2]
    have he_inj : Function.Injective e := by
      intro i j hij
      rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin9_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e] at hij ⊢
      all_goals first
        | exact (hxv.symm hij).elim | exact (hyv.symm hij).elim
        | exact (hxv hij).elim | exact (hyv hij).elim
        | exact (hxy hij).elim | exact (hxy.symm hij).elim
        | exact (henum_ne_v _ hij).elim | exact (henum_ne_v _ hij.symm).elim
        | exact (hx_ne _ hij).elim | exact (hx_ne _ hij.symm).elim
        | exact (hy_ne _ hij).elim | exact (hy_ne _ hij.symm).elim
        | exact (henum_inj.ne hb01 hij).elim | exact (henum_inj.ne hb01.symm hij).elim
        | exact (henum_inj.ne hb02 hij).elim | exact (henum_inj.ne hb02.symm hij).elim
        | exact (henum_inj.ne hb12 hij).elim | exact (henum_inj.ne hb12.symm hij).elim
        | exact (henum_inj.ne hc01 hij).elim | exact (henum_inj.ne hc01.symm hij).elim
        | exact (henum_inj.ne hc02 hij).elim | exact (henum_inj.ne hc02.symm hij).elim
        | exact (henum_inj.ne hc12 hij).elim | exact (henum_inj.ne hc12.symm hij).elim
        | exact (henum_inj.ne h00 hij).elim | exact (henum_inj.ne h00.symm hij).elim
        | exact (henum_inj.ne h01 hij).elim | exact (henum_inj.ne h01.symm hij).elim
        | exact (henum_inj.ne h02 hij).elim | exact (henum_inj.ne h02.symm hij).elim
        | exact (henum_inj.ne h10 hij).elim | exact (henum_inj.ne h10.symm hij).elim
        | exact (henum_inj.ne h11 hij).elim | exact (henum_inj.ne h11.symm hij).elim
        | exact (henum_inj.ne h12 hij).elim | exact (henum_inj.ne h12.symm hij).elim
        | exact (henum_inj.ne h20 hij).elim | exact (henum_inj.ne h20.symm hij).elim
        | exact (henum_inj.ne h21 hij).elim | exact (henum_inj.ne h21.symm hij).elim
        | exact (henum_inj.ne h22 hij).elim | exact (henum_inj.ne h22.symm hij).elim
    have he_adj_of : ∀ i j : Fin 9, k333Adj i j = true → G.Adj (e i) (e j) := by
      intro i j hij
      rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin9_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [k333Adj] at hij <;> simp [e]
      all_goals first
        | exact henum_adj _ | exact (henum_adj _).symm
        | exact hb0x | exact hb0x.symm | exact hb0y | exact hb0y.symm
        | exact hb1x.1 | exact hb1x.1.symm | exact hb1x.2 | exact hb1x.2.symm
        | exact hb2x.1 | exact hb2x.1.symm | exact hb2x.2 | exact hb2x.2.symm
        | exact hxc0 | exact hxc0.symm | exact hxc1 | exact hxc1.symm | exact hxc2 | exact hxc2.symm
        | exact hyc0 | exact hyc0.symm | exact hyc1 | exact hyc1.symm | exact hyc2 | exact hyc2.symm
        | exact adj_bc 0 0 | exact (adj_bc 0 0).symm
        | exact adj_bc 0 1 | exact (adj_bc 0 1).symm
        | exact adj_bc 0 2 | exact (adj_bc 0 2).symm
        | exact adj_bc 1 0 | exact (adj_bc 1 0).symm
        | exact adj_bc 1 1 | exact (adj_bc 1 1).symm
        | exact adj_bc 1 2 | exact (adj_bc 1 2).symm
        | exact adj_bc 2 0 | exact (adj_bc 2 0).symm
        | exact adj_bc 2 1 | exact (adj_bc 2 1).symm
        | exact adj_bc 2 2 | exact (adj_bc 2 2).symm
    -- For every i : Fin 9, the 6 vertices {e j | k333Adj i j = true} ALREADY exhaust G.neighborFinset (e i)!
    have hK_nb : ∀ i : Fin 9,
        G.neighborFinset (e i) = (Finset.univ.filter (fun j : Fin 9 => k333Adj i j = true)).image e := by
      intro i
      have hsub : (Finset.univ.filter (fun j : Fin 9 => k333Adj i j = true)).image e ⊆ G.neighborFinset (e i) := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
        exact (mem_neighborFinset G (e i) (e j)).mpr (he_adj_of i j (mem_filter.mp hj).2)
      have hcard6 : (Finset.univ.filter (fun j : Fin 9 => k333Adj i j = true)).card = 6 := by
        rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hcard : ((Finset.univ.filter (fun j : Fin 9 => k333Adj i j = true)).image e).card = 6 := by
        rw [card_image_of_injective _ he_inj, hcard6]
      exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg (e i), hcard])).symm
    have hK_closed : ∀ i w, G.Adj (e i) w → ∃ j, e j = w := by
      intro i w hw
      have hmem : w ∈ G.neighborFinset (e i) := (mem_neighborFinset G (e i) w).mpr hw
      rw [hK_nb i] at hmem
      obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
      exact ⟨j, rfl⟩
    have hK_adj : ∀ i j, G.Adj (e i) (e j) ↔ k333Adj i j = true := by
      intro i j
      constructor
      · intro h
        have hmem : e j ∈ G.neighborFinset (e i) := (mem_neighborFinset G (e i) (e j)).mpr h
        rw [hK_nb i] at hmem
        obtain ⟨k, hk, hkeq⟩ := mem_image.mp hmem
        rw [← he_inj hkeq]
        exact (mem_filter.mp hk).2
      · exact he_adj_of i j
    -- Now invoke hswitch at v with pairing (b0-c0, b1-b2, c1-c2) and switch edge (b1-c1)!
    let f := swap6 b0 c0 b1 b2 c1 c2
    have hinv := swap6_involutive
      (henum_inj.ne h00) (henum_inj.ne hb01) (henum_inj.ne hb02) (henum_inj.ne h01) (henum_inj.ne h02)
      (henum_inj.ne h10.symm) (henum_inj.ne h20.symm) (henum_inj.ne hc01) (henum_inj.ne hc02)
      (henum_inj.ne hb12) (henum_inj.ne h11) (henum_inj.ne h12)
      (henum_inj.ne h21) (henum_inj.ne h22) (henum_inj.ne hc12)
    have hmv : ∀ z, f z ≠ z ↔ G.Adj v z := by
      intro z
      have hS_sub : ({b0, c0, b1, b2, c1, c2} : Finset (Fin n)) ⊆ G.neighborFinset v := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact henum_adj _
      have hS_card : ({b0, c0, b1, b2, c1, c2} : Finset (Fin n)).card = 6 := by
        simp [b0, b1, b2, c0, c1, c2, henum_inj.ne h00, henum_inj.ne hb01, henum_inj.ne hb02, henum_inj.ne h01, henum_inj.ne h02,
          henum_inj.ne h10.symm, henum_inj.ne h20.symm, henum_inj.ne hc01, henum_inj.ne hc02,
          henum_inj.ne hb12, henum_inj.ne h11, henum_inj.ne h12,
          henum_inj.ne h21, henum_inj.ne h22, henum_inj.ne hc12]
      have hS_eq : ({b0, c0, b1, b2, c1, c2} : Finset (Fin n)) = G.neighborFinset v :=
        eq_of_subset_of_card_le hS_sub (by rw [card_neighborFinset_eq_degree, hreg v, hS_card])
      rw [← mem_neighborFinset, ← hS_eq]
      simp only [f, swap6, mem_insert, mem_singleton]
      have := henum_inj.ne h00; have := henum_inj.ne hb01; have := henum_inj.ne hb02
      have := henum_inj.ne h01; have := henum_inj.ne h02; have := henum_inj.ne h10
      have := henum_inj.ne h20; have := henum_inj.ne hc01; have := henum_inj.ne hc02
      have := henum_inj.ne hb12; have := henum_inj.ne h11; have := henum_inj.ne h12
      have := henum_inj.ne h21; have := henum_inj.ne h22; have := henum_inj.ne hc12
      grind
    have hcost2 : (Finset.univ.filter fun z => G.Adj z (f z)).card = 2 := by
      have heq : (Finset.univ.filter fun z => G.Adj z (f z)) = {b0, c0} := by
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        have hfb0 : f b0 = c0 := by simp [f, swap6]
        have hfc0 : f c0 = b0 := by simp [f, swap6, (henum_inj.ne h00).symm]
        constructor
        · intro hz
          have hne : f z ≠ z := hz.ne.symm
          have hnb21 : ¬ G.Adj b2 b1 := fun h => hnb12.2 h.symm
          have hnc21 : ¬ G.Adj c2 c1 := fun h => hnc12.2 h.symm
          simp only [f, swap6] at hz hne
          have := hnb12.2; have := hnc12.2
          grind
        · rintro (rfl | rfl)
          · rw [hfb0]; exact adj_bc 0 0
          · rw [hfc0]; exact (adj_bc 0 0).symm
      rw [heq, card_pair (henum_inj.ne h00)]
    have hfb0 : f b0 = c0 := by simp [f, swap6]
    obtain ⟨F, hF_keep, pF, rF, hF_draw⟩ := hswitch v f hinv hmv hcost2 b0 c0 b1 c1
      hfb0 (adj_bc 0 0) (adj_bc 1 1) (henum_inj.ne hb01) (henum_inj.ne hc01) hnb01.2 hnc01.2
    have hF_sub : ∀ z w, (∀ i, e i ≠ z) → G.Adj z w → F.Adj z w := by
      intro z w hout hzw
      exact hF_keep z w (hout 3).symm (hout 6).symm (hout 4).symm (hout 7).symm hzw
    exact combine_with_k333 e he_inj hK_adj hK_closed hF_sub hF_draw
  · -- Case 2 (#1-#3): u has deg 3 in A ({a, b, c}), a non-adj b, c; b has deg 4 in A -> contradiction!
    obtain ⟨ui, ai, bi, ci, d1i, d2i,
      hua, hub, huc, hud1, hud2, hab, hac, had1, had2, hbc, hbd1, hbd2, hcd1, hcd2, hd12,
      hnHua, hnHub, hnHuc, hHud1, hHud2, hHab, hHac, hnHbu, hnHbc, hnHbd1, hnHbd2⟩ := hDeg3
    let u := enum ui; let a := enum ai; let b := enum bi; let c := enum ci
    let d1 := enum d1i; let d2 := enum d2i
    have hau : G.Adj u a := by_contra fun h => hnHua ⟨hua, h⟩
    have hbu : G.Adj u b := by_contra fun h => hnHub ⟨hub, h⟩
    have hcu : G.Adj u c := by_contra fun h => hnHuc ⟨huc, h⟩
    have huv : G.Adj u v := (henum_adj ui).symm
    let B4 : Finset (Fin n) := {v, a, b, c}
    have hB4_sub : B4 ⊆ G.neighborFinset u := by
      intro w hw; simp only [B4, mem_insert, mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hB4_card : B4.card = 4 := by
      simp [B4, a, b, c, (henum_ne_v ai).symm, (henum_ne_v bi).symm, (henum_ne_v ci).symm,
        henum_inj.ne hab, henum_inj.ne hac, henum_inj.ne hbc]
    obtain ⟨x, y, hxy, hxN, hyN, hxB, hyB⟩ :=
      card_sdiff_eq_two_exists hB4_sub (by rw [card_neighborFinset_eq_degree, hreg u]) hB4_card
    have hux : G.Adj u x := (mem_neighborFinset G u x).mp hxN
    have huy : G.Adj u y := (mem_neighborFinset G u y).mp hyN
    simp only [B4, mem_insert, mem_singleton, not_or] at hxB hyB
    have hnvx : ¬ G.Adj v x := by
      intro hvx
      let j := eEquiv.symm ⟨x, (mem_neighborFinset G v x).mpr hvx⟩
      have hj : enum j = x := by simp [enum, j]
      have hcard6 : ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)).card = 6 := by
        simp [hua, hub, huc, hud1, hud2, hab, hac, had1, had2, hbc, hbd1, hbd2, hcd1, hcd2, hd12]
      have heq6 : ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard6]; decide)
      have : j ∈ ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)) := by rw [heq6]; exact mem_univ j
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl u (by change G.Adj u (enum j); rwa [hj])
      · exact hxB.2.1 hj.symm
      · exact hxB.2.2.1 hj.symm
      · exact hxB.2.2.2 hj.symm
      · exact hHud1.2 (by rwa [hj])
      · exact hHud2.2 (by rwa [hj])
    have hnvy : ¬ G.Adj v y := by
      intro hvy
      let j := eEquiv.symm ⟨y, (mem_neighborFinset G v y).mpr hvy⟩
      have hj : enum j = y := by simp [enum, j]
      have hcard6 : ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)).card = 6 := by
        simp [hua, hub, huc, hud1, hud2, hab, hac, had1, had2, hbc, hbd1, hbd2, hcd1, hcd2, hd12]
      have heq6 : ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard6]; decide)
      have : j ∈ ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)) := by rw [heq6]; exact mem_univ j
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl u (by change G.Adj u (enum j); rwa [hj])
      · exact hyB.2.1 hj.symm
      · exact hyB.2.2.1 hj.symm
      · exact hyB.2.2.2 hj.symm
      · exact hHud1.2 (by rwa [hj])
      · exact hHud2.2 (by rwa [hj])
    have hbx : G.Adj b x := by
      rcases no_zero_pairing hreg hblock huv huy hau hcu hbu hux
        (Ne.symm hyB.1) (henum_ne_v ai).symm (henum_ne_v ci).symm (henum_ne_v bi).symm (Ne.symm hxB.1)
        hyB.2.1 hyB.2.2.2 hyB.2.2.1 hxy.symm
        (henum_inj.ne hac) (henum_inj.ne hab) (Ne.symm hxB.2.1)
        (henum_inj.ne hbc.symm) (Ne.symm hxB.2.2.2) (Ne.symm hxB.2.2.1) with h | h | h
      · exact (hnvy h).elim
      · exact (hHac.2 h).elim
      · exact h
    have hby : G.Adj b y := by
      rcases no_zero_pairing hreg hblock huv hux hau hcu hbu huy
        (Ne.symm hxB.1) (henum_ne_v ai).symm (henum_ne_v ci).symm (henum_ne_v bi).symm (Ne.symm hyB.1)
        hxB.2.1 hxB.2.2.2 hxB.2.2.1 hxy
        (henum_inj.ne hac) (henum_inj.ne hab) (Ne.symm hyB.2.1)
        (henum_inj.ne hbc.symm) (Ne.symm hyB.2.2.2) (Ne.symm hyB.2.2.1) with h | h | h
      · exact (hnvx h).elim
      · exact (hHac.2 h).elim
      · exact h
    let S5 : Finset (Fin n) := {v, u, c, d1, d2}
    have hS5_sub : S5 ⊆ G.neighborFinset b := by
      intro w hw; simp only [S5, mem_insert, mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact (henum_adj bi).symm
      · exact by_contra fun h => hnHbu ⟨hub.symm, h⟩
      · exact by_contra fun h => hnHbc ⟨hbc, h⟩
      · exact by_contra fun h => hnHbd1 ⟨hbd1, h⟩
      · exact by_contra fun h => hnHbd2 ⟨hbd2, h⟩
    have hS5_card : S5.card = 5 := by
      simp [S5, u, c, d1, d2, (henum_ne_v ui).symm, (henum_ne_v ci).symm, (henum_ne_v d1i).symm, (henum_ne_v d2i).symm,
        henum_inj.ne huc, henum_inj.ne hud1, henum_inj.ne hud2,
        henum_inj.ne hcd1, henum_inj.ne hcd2, henum_inj.ne hd12]
    have hxS5 : x ∉ S5 := by
      simp only [S5, mem_insert, mem_singleton, not_or]
      exact ⟨hxB.1, fun h => hnvx (h ▸ henum_adj ui), fun h => hnvx (h ▸ henum_adj ci),
        fun h => hnvx (h ▸ henum_adj d1i), fun h => hnvx (h ▸ henum_adj d2i)⟩
    have hyS5 : y ∉ S5 := by
      simp only [S5, mem_insert, mem_singleton, not_or]
      exact ⟨hyB.1, fun h => hnvy (h ▸ henum_adj ui), fun h => hnvy (h ▸ henum_adj ci),
        fun h => hnvy (h ▸ henum_adj d1i), fun h => hnvy (h ▸ henum_adj d2i)⟩
    exact (deg6_at_most_one_outside hreg hS5_sub hS5_card hxy hxS5 hyS5 hbx hby).elim
  · -- Case 3 (#4): u has deg 2 in A ({b, c}), b and c each have deg 4 in A -> contradiction!
    obtain ⟨ui, ai, bi, ci, d1i, d2i,
      hua, hub, huc, hud1, hud2, hab, hac, had1, had2, hbc, hbd1, hbd2, hcd1, hcd2, hd12,
      hHua, hHud1, hHud2, hnHub, hnHuc,
      hnHbu, hnHbc, hnHbd1, hnHbd2, hnHcu, hnHcb, hnHcd1, hnHcd2⟩ := hDeg2
    let u := enum ui; let a := enum ai; let b := enum bi; let c := enum ci
    let d1 := enum d1i; let d2 := enum d2i
    have hbu : G.Adj u b := by_contra fun h => hnHub ⟨hub, h⟩
    have hcu : G.Adj u c := by_contra fun h => hnHuc ⟨huc, h⟩
    have huv : G.Adj u v := (henum_adj ui).symm
    let B3 : Finset (Fin n) := {v, b, c}
    have hB3_sub : B3 ⊆ G.neighborFinset u := by
      intro w hw; simp only [B3, mem_insert, mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
    have hB3_card : B3.card = 3 := by
      simp [B3, b, c, (henum_ne_v bi).symm, (henum_ne_v ci).symm, henum_inj.ne hbc]
    obtain ⟨x, y, z, hxy, hxz, hyz, hxN, hyN, hzN, hxB, hyB, hzB⟩ :=
      card_sdiff_eq_three_exists hB3_sub (by rw [card_neighborFinset_eq_degree, hreg u]) hB3_card
    have hux : G.Adj u x := (mem_neighborFinset G u x).mp hxN
    have huy : G.Adj u y := (mem_neighborFinset G u y).mp hyN
    have huz : G.Adj u z := (mem_neighborFinset G u z).mp hzN
    simp only [B3, mem_insert, mem_singleton, not_or] at hxB hyB hzB
    have hnv_out : ∀ w : Fin n, G.Adj u w → w ≠ v → w ≠ b → w ≠ c → ¬ G.Adj v w := by
      intro w huw _ hwb hwc hvw
      let j := eEquiv.symm ⟨w, (mem_neighborFinset G v w).mpr hvw⟩
      have hj : enum j = w := by simp [enum, j]
      have hcard6 : ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)).card = 6 := by
        simp [hua, hub, huc, hud1, hud2, hab, hac, had1, had2, hbc, hbd1, hbd2, hcd1, hcd2, hd12]
      have heq6 : ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard6]; decide)
      have : j ∈ ({ui, ai, bi, ci, d1i, d2i} : Finset (Fin 6)) := by rw [heq6]; exact mem_univ j
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl u (by change G.Adj u (enum j); rwa [hj])
      · exact hHua.2 (by rwa [hj])
      · exact hwb hj.symm
      · exact hwc hj.symm
      · exact hHud1.2 (by rwa [hj])
      · exact hHud2.2 (by rwa [hj])
    have hnvx := hnv_out x hux hxB.1 hxB.2.1 hxB.2.2
    have hnvy := hnv_out y huy hyB.1 hyB.2.1 hyB.2.2
    have hnvz := hnv_out z huz hzB.1 hzB.2.1 hzB.2.2
    -- b has 5 neighbors in N[v]: {v, u, c, d1, d2}
    let Sb : Finset (Fin n) := {v, u, c, d1, d2}
    have hSb_sub : Sb ⊆ G.neighborFinset b := by
      intro w hw; simp only [Sb, mem_insert, mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact (henum_adj bi).symm
      · exact by_contra fun h => hnHbu ⟨hub.symm, h⟩
      · exact by_contra fun h => hnHbc ⟨hbc, h⟩
      · exact by_contra fun h => hnHbd1 ⟨hbd1, h⟩
      · exact by_contra fun h => hnHbd2 ⟨hbd2, h⟩
    have hSb_card : Sb.card = 5 := by
      simp [Sb, u, c, d1, d2, (henum_ne_v ui).symm, (henum_ne_v ci).symm, (henum_ne_v d1i).symm, (henum_ne_v d2i).symm,
        henum_inj.ne huc, henum_inj.ne hud1, henum_inj.ne hud2,
        henum_inj.ne hcd1, henum_inj.ne hcd2, henum_inj.ne hd12]
    have hnotSb : ∀ w, ¬ G.Adj v w → w ≠ v → w ∉ Sb := by
      intro w hnvw hwv
      simp only [Sb, mem_insert, mem_singleton, not_or]
      exact ⟨hwv, fun h => hnvw (h ▸ henum_adj ui), fun h => hnvw (h ▸ henum_adj ci),
        fun h => hnvw (h ▸ henum_adj d1i), fun h => hnvw (h ▸ henum_adj d2i)⟩
    -- c has 5 neighbors in N[v]: {v, u, b, d1, d2}
    let Sc : Finset (Fin n) := {v, u, b, d1, d2}
    have hSc_sub : Sc ⊆ G.neighborFinset c := by
      intro w hw; simp only [Sc, mem_insert, mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact (henum_adj ci).symm
      · exact by_contra fun h => hnHcu ⟨huc.symm, h⟩
      · exact by_contra fun h => hnHcb ⟨hbc.symm, h⟩
      · exact by_contra fun h => hnHcd1 ⟨hcd1, h⟩
      · exact by_contra fun h => hnHcd2 ⟨hcd2, h⟩
    have hSc_card : Sc.card = 5 := by
      simp [Sc, u, b, d1, d2, (henum_ne_v ui).symm, (henum_ne_v bi).symm, (henum_ne_v d1i).symm, (henum_ne_v d2i).symm,
        henum_inj.ne hub, henum_inj.ne hud1, henum_inj.ne hud2,
        henum_inj.ne hbd1, henum_inj.ne hbd2, henum_inj.ne hd12]
    have hnotSc : ∀ w, ¬ G.Adj v w → w ≠ v → w ∉ Sc := by
      intro w hnvw hwv
      simp only [Sc, mem_insert, mem_singleton, not_or]
      exact ⟨hwv, fun h => hnvw (h ▸ henum_adj ui), fun h => hnvw (h ▸ henum_adj bi),
        fun h => hnvw (h ▸ henum_adj d1i), fun h => hnvw (h ▸ henum_adj d2i)⟩
    -- b can be adj to at most one of {x, y, z}, and c can be adj to at most one of {x, y, z}!
    have hb_xy : ¬ (G.Adj b x ∧ G.Adj b y) := fun ⟨h1, h2⟩ =>
      deg6_at_most_one_outside hreg hSb_sub hSb_card hxy (hnotSb x hnvx hxB.1) (hnotSb y hnvy hyB.1) h1 h2
    have hb_xz : ¬ (G.Adj b x ∧ G.Adj b z) := fun ⟨h1, h2⟩ =>
      deg6_at_most_one_outside hreg hSb_sub hSb_card hxz (hnotSb x hnvx hxB.1) (hnotSb z hnvz hzB.1) h1 h2
    have hb_yz : ¬ (G.Adj b y ∧ G.Adj b z) := fun ⟨h1, h2⟩ =>
      deg6_at_most_one_outside hreg hSb_sub hSb_card hyz (hnotSb y hnvy hyB.1) (hnotSb z hnvz hzB.1) h1 h2
    have hc_xy : ¬ (G.Adj c x ∧ G.Adj c y) := fun ⟨h1, h2⟩ =>
      deg6_at_most_one_outside hreg hSc_sub hSc_card hxy (hnotSc x hnvx hxB.1) (hnotSc y hnvy hyB.1) h1 h2
    have hc_xz : ¬ (G.Adj c x ∧ G.Adj c z) := fun ⟨h1, h2⟩ =>
      deg6_at_most_one_outside hreg hSc_sub hSc_card hxz (hnotSc x hnvx hxB.1) (hnotSc z hnvz hzB.1) h1 h2
    have hc_yz : ¬ (G.Adj c y ∧ G.Adj c z) := fun ⟨h1, h2⟩ =>
      deg6_at_most_one_outside hreg hSc_sub hSc_card hyz (hnotSc y hnvy hyB.1) (hnotSc z hnvz hzB.1) h1 h2
    -- Every permutation of (x, y, z) gives a pairing of N(u) = {v, b, c, x, y, z}, so one of the 3 pairs must be an edge!
    have hp1 : G.Adj b x ∨ G.Adj c y := by
      rcases no_zero_pairing hreg hblock huv huz hbu hux hcu huy
        (Ne.symm hzB.1) (henum_ne_v bi).symm (Ne.symm hxB.1) (henum_ne_v ci).symm (Ne.symm hyB.1)
        hzB.2.1 hxz.symm hzB.2.2 hyz.symm (Ne.symm hxB.2.1) (henum_inj.ne hbc) (Ne.symm hyB.2.1)
        hxB.2.2 hxy (Ne.symm hyB.2.2) with h | h | h
      · exact (hnvz h).elim
      · exact .inl h
      · exact .inr h
    have hp2 : G.Adj b x ∨ G.Adj c z := by
      rcases no_zero_pairing hreg hblock huv huy hbu hux hcu huz
        (Ne.symm hyB.1) (henum_ne_v bi).symm (Ne.symm hxB.1) (henum_ne_v ci).symm (Ne.symm hzB.1)
        hyB.2.1 hxy.symm hyB.2.2 hyz (Ne.symm hxB.2.1) (henum_inj.ne hbc) (Ne.symm hzB.2.1)
        hxB.2.2 hxz (Ne.symm hzB.2.2) with h | h | h
      · exact (hnvy h).elim
      · exact .inl h
      · exact .inr h
    have hp3 : G.Adj b y ∨ G.Adj c x := by
      rcases no_zero_pairing hreg hblock huv huz hbu huy hcu hux
        (Ne.symm hzB.1) (henum_ne_v bi).symm (Ne.symm hyB.1) (henum_ne_v ci).symm (Ne.symm hxB.1)
        hzB.2.1 hyz.symm hzB.2.2 hxz.symm (Ne.symm hyB.2.1) (henum_inj.ne hbc) (Ne.symm hxB.2.1)
        hyB.2.2 hxy.symm (Ne.symm hxB.2.2) with h | h | h
      · exact (hnvz h).elim
      · exact .inl h
      · exact .inr h
    have hp4 : G.Adj b y ∨ G.Adj c z := by
      rcases no_zero_pairing hreg hblock huv hux hbu huy hcu huz
        (Ne.symm hxB.1) (henum_ne_v bi).symm (Ne.symm hyB.1) (henum_ne_v ci).symm (Ne.symm hzB.1)
        hxB.2.1 hxy hxB.2.2 hxz (Ne.symm hyB.2.1) (henum_inj.ne hbc) (Ne.symm hzB.2.1)
        hyB.2.2 hyz (Ne.symm hzB.2.2) with h | h | h
      · exact (hnvx h).elim
      · exact .inl h
      · exact .inr h
    have hp5 : G.Adj b z ∨ G.Adj c x := by
      rcases no_zero_pairing hreg hblock huv huy hbu huz hcu hux
        (Ne.symm hyB.1) (henum_ne_v bi).symm (Ne.symm hzB.1) (henum_ne_v ci).symm (Ne.symm hxB.1)
        hyB.2.1 hyz hyB.2.2 hxy.symm (Ne.symm hzB.2.1) (henum_inj.ne hbc) (Ne.symm hxB.2.1)
        hzB.2.2 hxz.symm (Ne.symm hxB.2.2) with h | h | h
      · exact (hnvy h).elim
      · exact .inl h
      · exact .inr h
    have hp6 : G.Adj b z ∨ G.Adj c y := by
      rcases no_zero_pairing hreg hblock huv hux hbu huz hcu huy
        (Ne.symm hxB.1) (henum_ne_v bi).symm (Ne.symm hzB.1) (henum_ne_v ci).symm (Ne.symm hyB.1)
        hxB.2.1 hxz hxB.2.2 hxy (Ne.symm hzB.2.1) (henum_inj.ne hbc) (Ne.symm hyB.2.1)
        hzB.2.2 hyz.symm (Ne.symm hyB.2.2) with h | h | h
      · exact (hnvx h).elim
      · exact .inl h
      · exact .inr h
    exfalso
    rcases hp1 with hbx | hcy
    · rcases hp4 with hby | hcz
      · exact hb_xy ⟨hbx, hby⟩
      · rcases hp5 with hbz | hcx
        · exact hb_xz ⟨hbx, hbz⟩
        · exact hc_xz ⟨hcx, hcz⟩
    · rcases hp2 with hbx | hcz
      · rcases hp3 with hby | hcx
        · exact hb_xy ⟨hbx, hby⟩
        · exact hc_xy ⟨hcx, hcy⟩
      · exact hc_yz ⟨hcy, hcz⟩

end OMA_H2_Proof

theorem OMA.solution : OMA.R_e_topp46_3d_orth_2bend_R1_H2_R1.H2 :=
  OMA_H2_Proof.main_H2
