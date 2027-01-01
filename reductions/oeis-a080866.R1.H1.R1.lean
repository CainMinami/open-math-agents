import OMAReductions.R_oeis_a080866_R1

/-!
# Finite contact tests for the sparse Tammes case

-- Credit: @djinyus
-- Source: https://oeis.org/A080866 (Hugo Pfoertner)

A constant test field projects the stress hull to the edge midpoints.
For each contact there is another contact in the opposite closed
hemisphere of midpoints. The two edges cannot share a vertex.
A second test, local to an oriented edge, forces a neighbor separated
from the other endpoint by more than the contact distance.

Both remaining hypotheses use just pairwise inner products on the
input, with finitely many vertex tests. They split on isolated points.
-/

namespace OMA.R_oeis_a080866_R1_H1_R1
open OMA.S_oeis_a080866

variable {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 3)} {t : ℝ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a080866.R1.lean
-- Credit: @para1lel
private lemma single_inner (u : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))) (i : Fin n) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (PiLp.single 2 i w : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))) = inner ℝ (u i) w := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hji
    simp [hji]
  · simp
  simp

private theorem projection {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} (h : 0 ∈ convexHull ℝ K) (u : V) :
    ∃ z ∈ K, inner ℝ u z ≤ 0 := by
  by_contra! pos
  have lin : IsLinearMap ℝ (fun z : V => inner ℝ u z) :=
    ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩
  have sub : K ⊆ {z : V | 0 < inner ℝ u z} := fun z hz => pos z hz
  have bad : 0 < inner ℝ u (0 : V) := convexHull_min sub (convex_halfSpace_gt lin 0) h
  simp at bad

theorem midpoint_test (ht : t < 1)
    (bal : 0 ∈ convexHull ℝ
      ((fun p : Fin n × Fin n =>
        (PiLp.single (β := fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) 2 p.1 (x p.2 - t • x p.1) +
        PiLp.single (β := fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) 2 p.2 (x p.1 - t • x p.2)))
        '' ((Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t) : Set (Fin n × Fin n))))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ c d : Fin n, c < d ∧ inner ℝ (x c) (x d) = t ∧
      inner ℝ v (x c) + inner ℝ v (x d) ≤ 0 := by
  let u : PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ => v)
  obtain ⟨_,⟨⟨c,d⟩,hp,rfl⟩,h⟩ := projection bal u
  obtain ⟨hc,he⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨c,d,hc,he,?_⟩
  simp only [inner_add_right,single_inner,inner_sub_right,real_inner_smul_right] at h
  change inner ℝ v (x d) - t * inner ℝ v (x c) +
    (inner ℝ v (x c) - t * inner ℝ v (x d)) ≤ 0 at h
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr ht) bad]

private theorem lower (hx : ∀ a, inner ℝ (x a) (x a) = 1) (a b : Fin n) :
    -1 ≤ inner ℝ (x a) (x b) := by
  have h := real_inner_self_nonneg (x := x a + x b)
  rw [inner_add_left,inner_add_right,inner_add_right,hx,hx,real_inner_comm (x a) (x b)] at h
  linarith

theorem opposite_disjoint (hx : ∀ a, inner ℝ (x a) (x a) = 1) (ht : 0 < t)
    {a b c d : Fin n} (e : inner ℝ (x a) (x b) = t)
    (f : inner ℝ (x c) (x d) = t)
    (h : inner ℝ (x a + x b) (x c) + inner ℝ (x a + x b) (x d) ≤ 0) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp only [inner_add_left] at h
  have e' : inner ℝ (x b) (x a) = t := (real_inner_comm _ _).trans e
  have f' : inner ℝ (x d) (x c) = t := (real_inner_comm _ _).trans f
  refine ⟨?_,?_,?_,?_⟩
  · intro eq; subst c
    linarith [hx a,lower hx b d]
  · intro eq; subst d
    linarith [hx a,lower hx b c]
  · intro eq; subst c
    linarith [hx b,lower hx a d]
  · intro eq; subst d
    linarith [hx b,lower hx a c]

theorem neighbor_test (hx : ∀ a, inner ℝ (x a) (x a) = 1) (ht : 0 < t) (ht1 : t < 1)
    (pin : ∀ a b, a ≠ b → inner ℝ (x a) (x b) = t →
      ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 → inner ℝ (x a) w = 0 →
      ∃ c, a ≠ c ∧ inner ℝ (x a) (x c) = t ∧ 0 < inner ℝ w (x c))
    (a b : Fin n) (hab : a ≠ b) (e : inner ℝ (x a) (x b) = t) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ inner ℝ (x a) (x c) = t ∧ inner ℝ (x b) (x c) < t^2 := by
  let w := t • x a - x b
  have neg : inner ℝ w (x b) < 0 := by
    unfold w
    rw [inner_sub_left,real_inner_smul_left,e,hx]
    nlinarith
  have nz : w ≠ 0 := by intro eq; simp [eq] at neg
  have tan : inner ℝ (x a) w = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,hx,e]
    ring
  obtain ⟨c,hc,ec,pos⟩ := pin a b hab e w nz tan
  have ne : b ≠ c := by intro eq; subst c; exact (lt_asymm neg pos)
  unfold w at pos
  rw [inner_sub_left,real_inner_smul_left,ec] at pos
  exact ⟨c,hc,ne,ec,by nlinarith⟩

/-- Sparse contact graphs with an isolated vertex. -/
def H1 : Prop :=
  ∀ k : Fin predictedContacts.length, let n := 15 + k.val
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
    (∀ a, inner ℝ (x a) (x a) = 1) → (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    (∃ a b, a < b ∧ inner ℝ (x a) (x b) = t) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) = t →
      ∃ c, a ≠ c ∧ b ≠ c ∧ inner ℝ (x a) (x c) = t ∧ inner ℝ (x b) (x c) < t^2) →
    (∀ a b, a < b → inner ℝ (x a) (x b) = t →
      ∃ c d, c < d ∧ inner ℝ (x c) (x d) = t ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        inner ℝ (x a) (x c) + inner ℝ (x b) (x c) +
        (inner ℝ (x a) (x d) + inner ℝ (x b) (x d)) ≤ 0) →
    (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t).card < predictedContacts.get k →
    (∃ a, ∀ b, a ≠ b → inner ℝ (x a) (x b) < t) →
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (y a) (y a) = 1) ∧
      ∀ a b, a ≠ b → inner ℝ (y a) (y b) < t

/-- Sparse contact graphs with every vertex incident to an edge. -/
def H2 : Prop :=
  ∀ k : Fin predictedContacts.length, let n := 15 + k.val
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
    (∀ a, inner ℝ (x a) (x a) = 1) → (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    (∃ a b, a < b ∧ inner ℝ (x a) (x b) = t) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) = t →
      ∃ c, a ≠ c ∧ b ≠ c ∧ inner ℝ (x a) (x c) = t ∧ inner ℝ (x b) (x c) < t^2) →
    (∀ a b, a < b → inner ℝ (x a) (x b) = t →
      ∃ c d, c < d ∧ inner ℝ (x c) (x d) = t ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        inner ℝ (x a) (x c) + inner ℝ (x b) (x c) +
        (inner ℝ (x a) (x d) + inner ℝ (x b) (x d)) ≤ 0) →
    (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t).card < predictedContacts.get k →
    (∀ a, ∃ b, a ≠ b ∧ inner ℝ (x a) (x b) = t) →
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (y a) (y a) = 1) ∧
      ∀ a b, a ≠ b → inner ℝ (y a) (y b) < t

theorem main : H1 → H2 → OMA.R_oeis_a080866_R1.H1 := by
  intro iso active k n t ht ht1 x E G hx cap pin bal few
  have proj := midpoint_test (x := x) ht1 bal
  obtain ⟨i,j,hij,eij,_⟩ := proj 0
  have edge : ∃ a b, a < b ∧ inner ℝ (x a) (x b) = t := ⟨i,j,hij,eij⟩
  have localTest := neighbor_test hx ht ht1 pin
  have opposite (a b : Fin n) (_ : a < b) (e : inner ℝ (x a) (x b) = t) :
      ∃ c d, c < d ∧ inner ℝ (x c) (x d) = t ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        inner ℝ (x a) (x c) + inner ℝ (x b) (x c) +
        (inner ℝ (x a) (x d) + inner ℝ (x b) (x d)) ≤ 0 := by
    obtain ⟨c,d,hcd,f,h⟩ := proj (x a + x b)
    obtain ⟨ac,ad,bc,bd⟩ := opposite_disjoint hx ht e f h
    exact ⟨c,d,hcd,f,ac,ad,bc,bd,by simpa only [inner_add_left] using h⟩
  by_cases ha : ∀ a, ∃ b, a ≠ b ∧ inner ℝ (x a) (x b) = t
  · exact active k t ht ht1 x hx cap edge localTest opposite few ha
  apply iso k t ht ht1 x hx cap edge localTest opposite few
  push Not at ha
  obtain ⟨a,h⟩ := ha
  exact ⟨a,fun b hb => lt_of_le_of_ne (cap a b hb) (h b hb)⟩

end OMA.R_oeis_a080866_R1_H1_R1
