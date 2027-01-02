import OMAStatements.S_mo_489709_c2

open Finset
namespace Coding489709

variable {k m p : ℕ}

/- Greedily pack disjoint large balls in order of increasing radius.
Every rejected ball meets one selected no later than itself. -/
private theorem pack (B : Fin k × Fin k → Finset (Fin k))
    (r : Fin k × Fin k → ℝ) (hm : 0 < m) (s : Finset (Fin k)) :
    ∃ C : Finset (Fin k × Fin k), C.card * m ≤ s.card ∧
      ∀ a, m ≤ (B a).card → B a ⊆ s →
        ∃ b ∈ C, r b ≤ r a ∧ ∃ z ∈ B a, z ∈ B b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let T := univ.filter fun a => m ≤ (B a).card ∧ B a ⊆ s
    by_cases ht : T.Nonempty
    · obtain ⟨b, hb, hmin⟩ := T.exists_min_image r ht
      obtain ⟨hsize, hsub⟩ := (mem_filter.mp hb).2
      have hc := card_sdiff_add_card_eq_card hsub
      have hs : s \ B b ⊂ s := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        have := card_le_card h
        omega
      obtain ⟨C, hC, hcov⟩ := ih _ hs
      refine ⟨insert b C, ?_, ?_⟩
      · calc
          _ ≤ (C.card + 1) * m := Nat.mul_le_mul_right _ (card_insert_le _ _)
          _ ≤ s.card := by rw [Nat.add_mul, one_mul]; omega
      · intro a ha hsa
        by_cases hi : ∃ z ∈ B a, z ∈ B b
        · exact ⟨b, mem_insert_self .., hmin a (mem_filter.mpr
            ⟨mem_univ _, ha, hsa⟩), hi⟩
        · obtain ⟨c, hc', hr, hz⟩ := hcov a ha fun z hz =>
            mem_sdiff.mpr ⟨hsa hz, fun hz' => hi ⟨z, hz, hz'⟩⟩
          exact ⟨c, mem_insert_of_mem hc', hr, hz⟩
    · exact ⟨∅, by simp, fun a ha hs =>
        (ht ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hs⟩⟩).elim⟩

/- Distinct affine functions agree at at most one slope. -/
private theorem code (hp : p.Prime) (hk : k ≤ p * p) (hmp : m ≤ p) :
    ∃ f : Fin m → Fin k → ZMod p, ∀ x (s : Finset (Fin k)),
      x ∉ s → s.card < m → ∃ i, ∀ z ∈ s, f i x ≠ f i z := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := ZMod p × ZMod p) (by simpa [ZMod.card] using hk)
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m) (β := ZMod p) (by simpa [ZMod.card] using hmp)
  let f := fun (i : Fin m) (x : Fin k) => (e x).1 + t i * (e x).2
  refine ⟨f, ?_⟩
  intro x s hx hs
  by_contra! h
  choose g hg he using h
  have hgInj : Function.Injective g := by
    intro i j hij
    have hi := he i
    have hj := he j
    rw [hij] at hi
    dsimp [f] at hi hj
    have hz : (t i - t j) * ((e x).2 - (e (g j)).2) = 0 := by
      linear_combination hi - hj
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact t.injective (sub_eq_zero.mp h1)
    · have h2' := sub_eq_zero.mp h2
      rw [h2'] at hj
      have heq := e.injective (Prod.ext (add_right_cancel hj) h2')
      exact (hx (heq.symm ▸ hg j)).elim
  have hcard := card_le_card_of_injOn (s := univ) (t := s) g
    (fun i _ => hg i) hgInj.injOn
  simp only [card_univ, Fintype.card_fin] at hcard
  omega

variable {X : Type} [MetricSpace X] {D : ℝ} {N : ℕ}

private theorem coord (u : Fin k → X) (s : Finset (Fin k)) :
    ∃ f : Fin k → ℝ, (∀ x y, |f x - f y| ≤ dist (u x) (u y)) ∧
      (∀ x ∈ s, f x = 0) ∧
      (∀ x r, s.Nonempty → (∀ z ∈ s, r ≤ dist (u x) (u z)) → r ≤ f x) := by
  classical
  by_cases h : s.Nonempty
  · choose a ha hmin using fun x : Fin k =>
      s.exists_min_image (fun z => dist (u x) (u z)) h
    refine ⟨fun x => dist (u x) (u (a x)), ?_, ?_, ?_⟩
    · intro x y
      apply abs_le.mpr
      constructor
      · linarith [hmin y _ (ha x), dist_triangle (u y) (u x) (u (a x)),
          dist_comm (u y) (u x)]
      · linarith [hmin x _ (ha y), dist_triangle (u x) (u y) (u (a y))]
    · intro x hx
      exact le_antisymm ((hmin x x hx).trans_eq (dist_self _)) dist_nonneg
    · exact fun x r _ hr => hr _ (ha x)
  · exact ⟨fun _ => 0, by simp [dist_nonneg], by simp, fun _ _ h' => (h h').elim⟩

private def Fits (u : Fin k → X) (D : ℝ) (N : ℕ) : Prop :=
  ∃ φ : Fin k → (Fin N → ℝ), Function.Injective φ ∧
    ∀ x y, dist (u x) (u y) ≤ dist (φ x) (φ y) ∧
      dist (φ x) (φ y) ≤ D * dist (u x) (u y)

private theorem realize {I : Type} [Fintype I] {u : Fin k → X}
    (hu : Function.Injective u) (hD : 0 ≤ D) (hc : Fintype.card I ≤ N)
    (f : I → Fin k → ℝ)
    (hl : ∀ i x y, |f i x - f i y| ≤ dist (u x) (u y))
    (hs : ∀ x y, x ≠ y → ∃ i, dist (u x) (u y) ≤ D * |f i x - f i y|) :
    Fits u D N := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := I) (β := Fin N) (by simpa using hc)
  let g : Fin N → Fin k → ℝ := Function.extend e f (fun _ _ => 0)
  have ge (i : I) : g (e i) = f i := e.injective.extend_apply f _ i
  let φ := fun (x : Fin k) (j : Fin N) => D * g j x
  have hd (x y : Fin k) (j : Fin N) :
      dist (φ x j) (φ y j) = D * |g j x - g j y| := by
    simp only [φ, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hD]
  have lower (x y : Fin k) : dist (u x) (u y) ≤ dist (φ x) (φ y) := by
    by_cases heq : x = y
    · simp [heq]
    obtain ⟨i, hi⟩ := hs x y heq
    refine le_trans ?_ (dist_le_pi_dist (φ x) (φ y) (e i))
    rw [hd, ge]
    exact hi
  refine ⟨φ, ?_, fun x y => ⟨lower x y, ?_⟩⟩
  · intro x y h
    apply hu
    exact dist_le_zero.mp (by simpa [h] using lower x y)
  · apply (dist_pi_le_iff (mul_nonneg hD dist_nonneg)).mpr
    intro j
    rw [hd]
    apply mul_le_mul_of_nonneg_left _ hD
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ge]
      exact hl i x y
    · simp [g, hj, dist_nonneg]

private theorem compress {u : Fin k → X} (hu : Function.Injective u)
    (hD : 5 ≤ D) (hp : p.Prime) (hk : k ≤ p * p) (hm : 0 < m) (hmp : m ≤ p) :
    Fits u D (k / m + m * p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let r := fun a : Fin k × Fin k => dist (u a.1) (u a.2) / 5
  let B := fun a : Fin k × Fin k =>
    univ.filter fun z => dist (u a.2) (u z) < r a
  obtain ⟨C, hc, hcov⟩ := pack B r hm univ
  obtain ⟨f, hf⟩ := code hp hk hmp
  let S := fun a : Fin m × ZMod p => univ.filter fun z => f a.1 z = a.2
  choose g hg hg0 hgl using fun a => coord u (S a)
  let F : (↥C ⊕ (Fin m × ZMod p)) → Fin k → ℝ :=
    Sum.elim (fun b x => dist (u x) (u b.val.2)) g
  have hcard : C.card ≤ k / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hc)
  apply realize hu (by linarith) _ F
  · rintro (b | a) x y
    · exact abs_dist_sub_le _ _ _
    · exact hg a x y
  · intro x y hxy
    have hpos : 0 < dist (u x) (u y) := dist_pos.mpr (hu.ne hxy)
    suffices ∃ i, r (x,y) ≤ |F i x - F i y| by
      obtain ⟨i, hi⟩ := this
      refine ⟨i, le_trans ?_ (mul_le_mul_of_nonneg_right hD (abs_nonneg _))⟩
      dsimp [r] at hi
      linarith
    by_cases hb : m ≤ (B (x,y)).card
    · obtain ⟨b, hbc, hr, z, hz, hz'⟩ := hcov (x,y) hb (subset_univ _)
      have h1 := (mem_filter.mp hz).2
      have h2 := (mem_filter.mp hz').2
      refine ⟨Sum.inl ⟨b, hbc⟩, le_trans ?_ (le_abs_self _)⟩
      change r (x,y) ≤ dist (u x) (u b.2) - dist (u y) (u b.2)
      dsimp [r] at h1 h2 hr ⊢
      linarith [dist_triangle (u y) (u z) (u b.2), dist_comm (u z) (u b.2),
        dist_triangle (u x) (u b.2) (u y), dist_comm (u b.2) (u y)]
    · have hx : x ∉ B (x,y) := by
        simp only [B, mem_filter, mem_univ, true_and, r, dist_comm (u y) (u x)]
        linarith
      obtain ⟨i, hi⟩ := hf x _ hx (lt_of_not_ge hb)
      let a := (i, f i x)
      have ha : x ∈ S a := mem_filter.mpr ⟨mem_univ _, rfl⟩
      refine ⟨Sum.inr a, ?_⟩
      change r (x,y) ≤ |g a x - g a y|
      rw [hg0 a x ha, zero_sub, abs_neg]
      refine le_trans (hgl a y _ ⟨x, ha⟩ ?_) (le_abs_self _)
      intro z hz
      exact le_of_not_gt fun h => hi z (mem_filter.mpr ⟨mem_univ _, h⟩)
        (mem_filter.mp hz).2.symm
  · simpa [ZMod.card] using Nat.add_le_add_right hcard (m * p)

end Coding489709

open Coding489709

theorem OMA.solution : type_of% @OMA.S_mo_489709_c2.main := by
  classical
  intro k hk D hD
  let P := fun N : ℕ => 0 < N ∧ ∀ n : ℕ, 0 < n →
    ∀ u : Fin k → EuclideanSpace ℝ (Fin n), Function.Injective u → Fits u D N
  have base : P k := by
    refine ⟨hk, ?_⟩
    intro n _ u hu
    refine realize hu (by linarith) (I := Fin k) (by simp)
      (fun i x => dist (u x) (u i)) (fun i x y => abs_dist_sub_le _ _ _) ?_
    intro x y _
    refine ⟨y, ?_⟩
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg]
    exact le_mul_of_one_le_left dist_nonneg hD.le
  have ex : ∃ N, P N := ⟨k, base⟩
  have spec := Nat.find_spec ex
  refine ⟨Nat.find ex, spec.1, Nat.find_min' ex base, ?_, spec.2⟩
  intro h5 p m hp hkp hm hmp
  apply Nat.find_min' ex
  exact ⟨Nat.add_pos_right _ (Nat.mul_pos hm hp.pos), fun _ _ _ hu =>
    compress hu h5 hp hkp hm hmp⟩
