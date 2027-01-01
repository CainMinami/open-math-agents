import OMAStatements.S_mo_496219_c2

namespace OMA.S_mo_496219_c2
variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}
  {π : T K n →ₐ[K] A} {r : W n → ℕ}

private def pairWord {d : ℕ} (p : SortedPairs r d) : Ordered n :=
  ⟨[p.val.val.1, p.val.val.2], by simp [p.property]⟩

private theorem smallPair (hr : Admissible r) (hi : LinearIndependent K (mon π))
    (ht : RankTest π r) (i j : Fin n) (h : j < i) :
    ∃ t ∈ earlier K r [i,j], π (word K [i,j]) = π t := by
  classical
  let d := r [i,j]
  let f := fun p : Pairs r d => π (word K [p.val.1, p.val.2])
  let g : SortedPairs r d → Ordered n := pairWord
  have hg : Function.Injective g := by
    intro p q hp
    have e := congrArg Subtype.val hp
    simp [g, pairWord] at e
    exact Subtype.ext (Subtype.ext (Prod.ext e.1 e.2))
  have := Module.Finite.span_of_finite K (Set.finite_range f)
  have eq : Submodule.span K (Set.range (mon π ∘ g)) =
      Submodule.span K (Set.range f) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨p, rfl⟩
      exact ⟨p.val, rfl⟩
    · rw [finrank_span_eq_card (hi.comp g hg), ← Nat.card_eq_fintype_card]
      exact ht d
  have sub : Submodule.span K (Set.range f) ≤ (earlier K r [i,j]).map π.toLinearMap := by
    rw [← eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    have lt : r (g p).val < r [i,j] := by
      apply lt_of_le_of_ne p.val.property
      intro e
      have he := hr.1 (g p).val [i,j] rfl e
      have hp := (g p).property
      rw [he] at hp
      simp [not_le.mpr h] at hp
    exact ⟨word K (g p).val, Submodule.subset_span ⟨g p, rfl, lt, rfl⟩, rfl⟩
  have hm : π (word K [i,j]) ∈ Submodule.span K (Set.range f) :=
    Submodule.subset_span ⟨⟨(i,j), le_rfl⟩, rfl⟩
  obtain ⟨t, ht', e⟩ := sub hm
  exact ⟨t, ht', e.symm⟩

private theorem inversion (w : W n) (h : ¬ w.Pairwise (· ≤ ·)) :
    ∃ (a b : W n) (i j : Fin n), j < i ∧ w = a ++ [i,j] ++ b := by
  induction w with
  | nil => simp at h
  | cons i l ih =>
    by_cases hl : l.Pairwise (· ≤ ·)
    · cases l with
      | nil => simp at h
      | cons j b =>
        refine ⟨[], b, i, j, lt_of_not_ge ?_, rfl⟩
        intro hij
        apply h
        refine List.pairwise_cons.mpr ⟨?_, hl⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hij
        · exact hij.trans ((List.pairwise_cons.mp hl).1 k hk)
    · obtain ⟨a,b,k,j,hj,e⟩ := ih hl
      exact ⟨i :: a,b,k,j,hj,by rw [e]; rfl⟩

private def modulo (J : TwoSidedIdeal (T K n)) (S : Submodule K (T K n)) :
    Submodule K (T K n) where
  carrier := {z | ∃ t ∈ S, z - t ∈ J}
  zero_mem' := ⟨0, S.zero_mem, by rw [sub_zero]; exact J.zero_mem⟩
  add_mem' := by
    rintro x y ⟨s,hs,hx⟩ ⟨t,ht,hy⟩
    exact ⟨s+t, S.add_mem hs ht, by rw [add_sub_add_comm]; exact J.add_mem hx hy⟩
  smul_mem' := by
    rintro c x ⟨t,ht,hx⟩
    exact ⟨c • t, S.smul_mem c ht, by
      rw [← smul_sub, Algebra.smul_def]
      exact J.mul_mem_left _ _ hx⟩

private theorem concat (a b : W n) :
    word K (a ++ b) = word K a * word K b := by simp [word]

private theorem straighten (hr : Admissible r) (hi : LinearIndependent K (mon π))
    (ht : RankTest π r) (w : W n) (h : ¬ w.Pairwise (· ≤ ·)) :
    ∃ t ∈ earlier K r w, word K w - t ∈ TwoSidedIdeal.span (rules π r) := by
  induction w using (measure r).wf.induction with
  | h w ih =>
    obtain ⟨a,b,i,j,hij,e⟩ := inversion w h
    obtain ⟨t,ht',et⟩ := smallPair hr hi ht i j hij
    let J := TwoSidedIdeal.span (rules π r)
    let S := earlier K r w
    have red : ∀ v : W n, v.length = w.length → r v < r w →
        word K v ∈ modulo J S := by
      intro v len lt
      by_cases hv : v.Pairwise (· ≤ ·)
      · exact ⟨word K v, Submodule.subset_span ⟨⟨v,hv⟩, len, lt, rfl⟩,
          by rw [sub_self]; exact J.zero_mem⟩
      · obtain ⟨s,hs,hs'⟩ := ih v lt hv
        have le : earlier K r v ≤ S := by
          apply Submodule.span_le.mpr
          rintro _ ⟨u,hu,lu,rfl⟩
          exact Submodule.subset_span ⟨u,hu.trans len,lu.trans lt,rfl⟩
        exact ⟨s,le hs,hs'⟩
    have ctx : word K a * t * word K b ∈ modulo J S := by
      clear et
      induction ht' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v,len,lt,rfl⟩ := hz
        rw [← concat, ← concat]
        apply red
        · rw [e]; simp only [List.length_append, len]
        · rw [e]; exact hr.2 _ _ len lt a b
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add, add_mul]
        exact (modulo J S).add_mem hx hy
      | smul c x _ hx =>
        rw [mul_smul_comm, smul_mul_assoc]
        exact (modulo J S).smul_mem c hx
    obtain ⟨u,hu,hu'⟩ := ctx
    refine ⟨u,hu,?_⟩
    have hJ : word K [i,j] - t ∈ J :=
      TwoSidedIdeal.subset_span ⟨i,j,hij,t,ht',et,rfl⟩
    have hc := J.mul_mem_right _ (word K b) (J.mul_mem_left (word K a) _ hJ)
    rw [mul_sub, sub_mul, ← concat, ← concat, ← e] at hc
    simpa only [sub_add_sub_cancel] using J.add_mem hc hu'

private theorem spanWords (S : Submodule K (T K n)) (hs : ∀ w, word K w ∈ S)
    (z : T K n) : z ∈ S := by
  let U := Submodule.span K (Set.range (word (n := n) K))
  have gen : ∀ w, word K w ∈ U := fun w => Submodule.subset_span ⟨w,rfl⟩
  have le : U ≤ S := Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact hs w)
  have stable : ∀ a : T K n, ∀ x ∈ U, x * a ∈ U := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      intro x hx
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact U.smul_mem c hx
    | grade1 i =>
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w,rfl⟩ := hy
        have e : FreeAlgebra.ι K i = word K [i] := by simp [word]
        rw [e, ← concat]
        exact gen _
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact U.add_mem hx hy
      | smul c x _ hx => rw [smul_mul_assoc]; exact U.smul_mem c hx
    | mul a b ha hb =>
      intro x hx
      rw [← mul_assoc]
      exact hb _ (ha _ hx)
    | add a b ha hb =>
      intro x hx
      rw [mul_add]
      exact U.add_mem (ha _ hx) (hb _ hx)
  apply le
  simpa [word] using stable z _ (gen [])

end OMA.S_mo_496219_c2

open OMA.S_mo_496219_c2

theorem OMA.solution : type_of% @OMA.S_mo_496219_c2.main := by
  intro K A _ _ _ n π r sur hr hi ht
  let J := TwoSidedIdeal.span (rules π r)
  let v := fun w : Ordered n => word K w.val
  let S := Submodule.span K (Set.range v)
  have red := straighten hr hi ht
  have incl : J ≤ TwoSidedIdeal.ker π := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨i,j,_,t,_,e,rfl⟩
    exact (TwoSidedIdeal.mem_ker π).mpr (by rw [map_sub,e,sub_self])
  have norm : ∀ z : T K n, ∃ t ∈ S, z - t ∈ J := by
    apply spanWords (modulo J S)
    intro w
    by_cases hw : w.Pairwise (· ≤ ·)
    · exact ⟨word K w, Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩,
        by rw [sub_self]; exact J.zero_mem⟩
    obtain ⟨t,ht',e⟩ := red w hw
    have le : earlier K r w ≤ S := by
      apply Submodule.span_mono
      rintro _ ⟨u,_,_,rfl⟩
      exact ⟨u,rfl⟩
    exact ⟨t,le ht',e⟩
  have expand : ∀ z : T K n, ∃ c : Ordered n →₀ K,
      z - Finsupp.linearCombination K v c ∈ J ∧
      π z = Finsupp.linearCombination K (mon π) c := by
    intro z
    obtain ⟨t,ht',hz⟩ := norm z
    change t ∈ Submodule.span K (Set.range v) at ht'
    rw [← Finsupp.range_linearCombination] at ht'
    obtain ⟨c,rfl⟩ := ht'
    refine ⟨c,hz,?_⟩
    have he := (TwoSidedIdeal.mem_ker π).mp (incl hz)
    rw [map_sub, sub_eq_zero] at he
    change π z = Finsupp.linearCombination K (π.toLinearMap ∘ v) c
    rw [Finsupp.linearCombination_linear_comp]
    exact he
  refine ⟨le_antisymm ?_ incl, red, ?_⟩
  · intro z hz
    obtain ⟨c,hc,e⟩ := expand z
    have h0 := (TwoSidedIdeal.mem_ker π).mp hz
    have hc0 := (linearIndependent_iff.mp hi) c (e.symm.trans h0)
    simpa only [hc0, map_zero, sub_zero] using hc
  · have sp : ⊤ ≤ Submodule.span K (Set.range (mon π)) := by
      intro a _
      obtain ⟨z,rfl⟩ := sur a
      obtain ⟨c,_,e⟩ := expand z
      rw [← Finsupp.range_linearCombination]
      exact ⟨c,e.symm⟩
    exact ⟨Module.Basis.mk hi sp, Module.Basis.mk_apply hi sp⟩
