import OMAStatements.S_mo_218180_c2

open OMA.S_mo_218180_c2

namespace CubeBound
noncomputable section
variable {n : ℕ}

def corner (x : Fin n → ℝ) : Vertex n := fun i => decide (0 < x i)

def plane (w : Vertex n) (x : Fin n → ℝ) : ℝ :=
  1 - ∑ i, (1 - vertex w i * x i)

lemma off (w : Vertex n) (x : Fin n → ℝ) (hx : x ∈ cube n)
    (h : w ≠ corner x) : plane w x ≤ 0 := by
  have hn : ∀ j ∈ Finset.univ, 0 ≤ 1 - vertex w j * x j := by
    intro j _
    have hl : -1 ≤ x j := hx.1 j
    have hu : x j ≤ 1 := hx.2 j
    unfold vertex
    split <;> linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ht : vertex w i * x i ≤ 0 := by
    cases e : w i <;> simp [vertex, corner, e] at hi ⊢ <;> linarith
  unfold plane
  linarith [Finset.single_le_sum hn (Finset.mem_univ i)]

def face (v w : Vertex n) (x : Fin n → ℝ) : ℝ :=
  if w = v then 0 else max 0 (plane w x)

def roof (v : Vertex n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => face v w x)

def obj (c : ℝ) (v : Vertex n) (x : Fin n → ℝ) : ℝ :=
  roof v x + (c - 1)

lemma below (v w : Vertex n) (x : Fin n → ℝ) : face v w x ≤ roof v x :=
  Finset.le_sup' (fun u => face v u x) (Finset.mem_univ w)

lemma affine (w : Vertex n) (x y : Fin n → ℝ) (a b : ℝ) (hab : a + b = 1) :
    plane w (a • x + b • y) = a * plane w x + b * plane w y := by
  have he : ∀ i, 1 - vertex w i * (a • x + b • y) i =
      a * (1 - vertex w i * x i) + b * (1 - vertex w i * y i) := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  unfold plane
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

lemma convex_obj (c : ℝ) (v : Vertex n) : ConvexOn ℝ (cube n) (obj c v) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  have hr : roof v (a • x + b • y) ≤ a * roof v x + b * roof v y := by
    apply Finset.sup'_le
    intro w _
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (below v w x) ha)
      (mul_le_mul_of_nonneg_left (below v w y) hb))
    by_cases h : w = v
    · simp [face, h]
    simp only [face, if_neg h, affine w x y a b hab]
    exact max_le (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  simp only [obj, smul_eq_mul]
  linarith [congrArg (fun z : ℝ => z * (c - 1)) hab]

lemma common (x : ↥(cube n)) (v : Vertex n) (h : v ≠ corner x.val) :
    roof v x.val = Finset.univ.sup' Finset.univ_nonempty
      (fun w => max 0 (plane w x.val)) := by
  unfold roof
  congr 1
  funext w
  by_cases e : w = v
  · subst w
    simp [face, max_eq_left (off v x.val x.property h)]
  · simp [face, e]

lemma low (c : ℝ) (v : Vertex n) : obj c v (vertex v) < c := by
  have hx : vertex v ∈ cube n := by
    constructor <;> intro i <;>
      simp [vertex] <;> split <;> norm_num
  have he : corner (vertex v) = v := by
    funext i
    cases e : v i <;> simp [corner, vertex, e]
  have hr : roof v (vertex v) ≤ 0 := by
    apply Finset.sup'_le
    intro w _
    by_cases h : w = v
    · simp [face, h]
    · simp [face, h, off w _ hx (by rwa [he])]
  unfold obj
  linarith

lemma high (c : ℝ) (v w : Vertex n) (h : w ≠ v) : c ≤ obj c v (vertex w) := by
  have hp : plane w (vertex w) = 1 := by
    have hz : ∀ i, 1 - vertex w i * vertex w i = 0 := by
      intro i
      cases e : w i <;> norm_num [vertex, e]
    simp [plane, hz]
  have hb := below v w (vertex w)
  simp [face, h, hp] at hb
  unfold obj
  linarith

/-- At most k+1 hidden corners can be identified within k calls.
At a query, all but the corner determined by its signs take one branch. -/
lemma cover (c : ℝ) (t : Tree n) (k : ℕ) :
    ∃ s : Finset (Vertex n), s.card ≤ k + 1 ∧
      ∀ v, (t.run (obj c v)).1 = v → (t.run (obj c v)).2 ≤ k → v ∈ s := by
  induction t generalizing k with
  | answer w =>
    refine ⟨{w}, by simp, ?_⟩
    intro v hv _
    exact Finset.mem_singleton.mpr (by simpa [Tree.run] using hv.symm)
  | query x next ih =>
    cases k with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      intro v _ hk
      simp [Tree.run] at hk
    | succ k =>
      let r := Finset.univ.sup' Finset.univ_nonempty
        (fun w => max 0 (plane w x.val)) + (c - 1)
      obtain ⟨s, hs, hc⟩ := ih r k
      refine ⟨insert (corner x.val) s, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs)
      intro v hv hk
      by_cases h : v = corner x.val
      · exact Finset.mem_insert.mpr (.inl h)
      have e : obj c v x.val = r := by unfold obj; rw [common x v h]
      simp only [Tree.run, e, Nat.succ_le_succ_iff] at hv hk
      exact Finset.mem_insert.mpr (.inr (hc v hv hk))

end
end CubeBound

open CubeBound in
theorem OMA.solution : type_of% @OMA.S_mo_218180_c2.main := by
  intro n c t ht
  have valid (v : Vertex n) : InstanceOK c (obj c v) :=
    ⟨convex_obj c v, v, low c v⟩
  have correct (v : Vertex n) : (t.run (obj c v)).1 = v := by
    by_contra h
    have hh := high c v _ h
    rcases ht _ (valid v) with hm | hl
    · exact (low c v).not_ge (hh.trans (hm v))
    · exact hl.not_ge hh
  by_cases h : 2 ^ n - 1 = (0 : ℕ)
  · let v : Vertex n := fun _ => false
    exact ⟨obj c v, valid v, by rw [h]; exact Nat.zero_le _⟩
  by_contra hn
  obtain ⟨s, hs, hc⟩ := cover c t (2 ^ n - 2)
  have hall : Finset.univ ⊆ s := by
    intro v _
    apply hc v (correct v)
    have hlt : ¬ 2 ^ n - 1 ≤ (t.run (obj c v)).2 :=
      fun le => hn ⟨_, valid v, le⟩
    omega
  have hcard : 2 ^ n ≤ s.card := by
    simpa [Vertex, Fintype.card_fun] using Finset.card_le_card hall
  omega
