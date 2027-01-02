import OMAStatements.S_mo_392848_c2

open OMA.S_mo_392848_c2

namespace FiberProof

variable {X Z : Type} [MetricSpace X] {f : X → Z}

lemma lower (f : X → Z) (a b : Z) : BddBelow (values f a b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x,y,_,_,rfl⟩
  exact dist_nonneg

lemma bound (f : X → Z) (x y : X) : gap f (f x) (f y) ≤ dist x y :=
  csInf_le (lower f _ _) ⟨x,y,rfl,rfl,rfl⟩

lemma inhabitedValues (hf : Function.Surjective f) (a b : Z) :
    (values f a b).Nonempty := by
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  exact ⟨_,x,y,rfl,rfl,rfl⟩

lemma below (hf : Function.Surjective f) {a b : Z} {r : ℝ}
    (h : ∀ x y, f x = a → f y = b → r ≤ dist x y) : r ≤ gap f a b := by
  apply le_csInf (inhabitedValues hf a b)
  rintro _ ⟨x,y,hx,hy,rfl⟩
  exact h x y hx hy

lemma approxGap (hf : Function.Surjective f) (a b : Z) {ε : ℝ} (he : 0 < ε) :
    ∃ x y, f x = a ∧ f y = b ∧ dist x y < gap f a b + ε := by
  obtain ⟨_,⟨x,y,hx,hy,rfl⟩,h⟩ :=
    exists_lt_of_csInf_lt (inhabitedValues hf a b) (lt_add_of_pos_right (gap f a b) he)
  exact ⟨x,y,hx,hy,h⟩

lemma build (hf : Function.Surjective f)
    (sep : ∀ a b, a ≠ b → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y, f x = a → f y = b → δ ≤ dist x y)
    (tri : ∀ a b c, gap f a c ≤ gap f a b + gap f b c) :
    ∃ m : MetricSpace Z, m.dist = gap f := by
  have rev : ∀ a b, gap f a b ≤ gap f b a := by
    intro a b
    apply below hf
    rintro x y rfl rfl
    rw [dist_comm]
    exact bound f y x
  refine ⟨{ dist := gap f
            dist_self := ?_
            dist_comm := fun a b => le_antisymm (rev a b) (rev b a)
            dist_triangle := tri
            eq_of_dist_eq_zero := ?_ }, rfl⟩
  · intro a
    obtain ⟨x,rfl⟩ := hf a
    exact le_antisymm (by simpa using bound f x x)
      (below hf fun _ _ _ _ => dist_nonneg)
  · intro a b h
    by_contra hn
    obtain ⟨δ,hd,hb⟩ := sep a b hn
    exact (hd.trans_le (below hf hb)).ne h.symm

end FiberProof
open FiberProof

theorem OMA.solution : type_of% @OMA.S_mo_392848_c2.main := by
  constructor
  · intro X Z inst f hf
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      constructor
      · rintro ⟨x,h,k⟩
        exact h.symm.trans k
      · rintro rfl
        obtain ⟨x,h⟩ := hf a
        exact ⟨x,h,h⟩
    · constructor
      · rintro ⟨m,hm⟩
        let _ : MetricSpace Z := m
        have hb : ∀ x y, dist (f x) (f y) ≤ dist x y := by
          intro x y
          change m.dist _ _ ≤ _
          rw [hm]
          exact bound f x y
        constructor
        · intro a b hn
          refine ⟨dist a b, dist_pos.mpr hn, ?_⟩
          rintro x y rfl rfl
          exact hb x y
        · intro a b r ch ε he
          have h : dist a b ≤ r := by
            induction ch with
            | segment x y => exact hb x y
            | join _ _ ih ik => exact (dist_triangle _ _ _).trans (add_le_add ih ik)
          change m.dist a b ≤ r at h
          rw [hm] at h
          obtain ⟨x,y,hx,hy,k⟩ := approxGap hf a b he
          exact ⟨x,y,hx,hy,k.trans_le (add_le_add_left h _)⟩
      · rintro ⟨sep,short⟩
        apply build hf sep
        intro a b c
        by_contra! h
        let ε := (gap f a c - (gap f a b + gap f b c)) / 4
        have he : 0 < ε := by unfold ε; linarith
        obtain ⟨x,y,hx,hy,p⟩ := approxGap hf a b he
        obtain ⟨u,v,hu,hv,q⟩ := approxGap hf b c he
        have s := Chain.segment (f := f) x y
        have t := Chain.segment (f := f) u v
        rw [hx,hy] at s
        rw [hu,hv] at t
        obtain ⟨i,j,hi,hj,k⟩ := short _ _ _ (s.join t) ε he
        have w := bound f i j
        rw [hi,hj] at w
        unfold ε at *
        linarith
    · intro symm
      constructor
      · rintro ⟨m,hm⟩ a
        let _ : MetricSpace Z := m
        have hc : Continuous f := by
          apply LipschitzWith.continuous (K := 1)
          apply LipschitzWith.of_dist_le_mul
          intro x y
          change m.dist _ _ ≤ _
          rw [hm]
          simpa using bound f x y
        exact isClosed_eq hc continuous_const
      · intro closed
        apply build hf
        · intro a b hn
          obtain ⟨x,rfl⟩ := hf a
          obtain ⟨δ,hd,hball⟩ := Metric.isOpen_iff.mp (closed b).isOpen_compl x hn
          refine ⟨δ,hd,?_⟩
          intro u v hu hv
          obtain ⟨T,ht,keep⟩ := symm u x hu
          by_contra! h
          have k : T v ∈ Metric.ball x δ := by
            rw [Metric.mem_ball, ← ht, T.dist_eq, dist_comm]
            exact h
          exact hball k ((keep v).trans hv)
        · intro a b c
          by_contra! h
          let ε := (gap f a c - (gap f a b + gap f b c)) / 3
          have he : 0 < ε := by unfold ε; linarith
          obtain ⟨x,y,hx,hy,p⟩ := approxGap hf a b he
          obtain ⟨u,v,hu,hv,q⟩ := approxGap hf b c he
          obtain ⟨T,ht,keep⟩ := symm u y (hu.trans hy.symm)
          have w := (bound f x (T v)).trans (dist_triangle x y (T v))
          rw [hx,keep,hv,← ht,T.dist_eq,ht] at w
          unfold ε at *
          linarith
  · let f : ℝ → Bool := fun x => decide (x ≠ 0)
    have hf : Function.Surjective f := by
      intro b
      cases b
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
    have zero : ∀ a b, gap f a b = 0 := by
      intro a b
      refine le_antisymm ?_ (below hf fun _ _ _ _ => dist_nonneg)
      by_contra! h
      let t := gap f a b / 2
      have ht : 0 < t := half_pos h
      let g : Bool → ℝ := fun i => if i then t else 0
      have hg : ∀ i, f (g i) = i := by
        intro i
        cases i <;> simp [f,g,ht.ne']
      have k := bound f (g a) (g b)
      rw [hg,hg] at k
      have d : dist (g a) (g b) ≤ t := by
        cases a <;> cases b <;> simp [g, Real.dist_eq, abs_of_pos ht, ht.le]
      exact (half_lt_self h).not_ge (k.trans d)
    refine ⟨f,hf,by intros; simp [zero],?_⟩
    rintro ⟨m,hm⟩
    have h : m.dist false true = 0 := by rw [hm,zero]
    exact Bool.false_ne_true (m.eq_of_dist_eq_zero h)
