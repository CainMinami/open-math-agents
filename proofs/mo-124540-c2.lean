import OMAStatements.S_mo_124540_c2

namespace OMA.S_mo_124540_c2
open scoped Matrix

variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I]

private structure Good (rs : List ((I → K) → K)) (B : Frame K I) : Prop where
  delta : ∀ i ∈ B.free, ∀ j ∈ B.free, B.col i j = if j = i then 1 else 0
  valid : ∀ i ∈ B.free, ∀ r ∈ rs, r (B.col i) = 0
  expand : ∀ x : I → K, (∀ r ∈ rs, r x = 0) → ∑ i ∈ B.free, x i • B.col i = x

omit [DecidableEq K] in
private theorem pivot (B : Frame K I) (rs : List ((I → K) → K)) (h : Good rs B)
    (lin : ∀ r ∈ rs, ∃ f : (I → K) →ₗ[K] K, ⇑f = r)
    (f : (I → K) →ₗ[K] K) (p : I) (hp : p ∈ B.free) (hn : f (B.col p) ≠ 0) :
    Good (⇑f :: rs) ⟨B.free.erase p, fun i =>
      B.col i - (f (B.col i) / f (B.col p)) • B.col p⟩ := by
  constructor
  · intro i hi j hj
    obtain ⟨_, hi'⟩ := Finset.mem_erase.mp hi
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    simp [h.delta i hi' j hj', h.delta p hp j hj', hne]
  · intro i hi r hr
    have hi' := (Finset.mem_erase.mp hi).2
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [div_mul_cancel₀ _ hn]
    · obtain ⟨g, rfl⟩ := lin r hr
      simp [h.valid i hi' _ hr, h.valid p hp _ hr]
  · intro x hx
    have ex := h.expand x fun r hr => hx r (List.mem_cons_of_mem _ hr)
    have fx : f x = 0 := hx _ (by simp)
    have hz : ∑ i ∈ B.free, x i * f (B.col i) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, fx] using congrArg f ex
    change ∑ i ∈ B.free.erase p, x i •
      (B.col i - (f (B.col i) / f (B.col p)) • B.col p) = x
    rw [Finset.sum_erase_eq_sub hp, div_self hn, one_smul, sub_self, smul_zero, sub_zero]
    simp_rw [smul_sub, smul_smul, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ex, ← Finset.sum_smul, ← Finset.sum_div, hz]
    simp

private theorem solve_good (order : List I) (allI : ∀ i, i ∈ order)
    (rs : List ((I → K) → K))
    (lin : ∀ r ∈ rs, ∃ f : (I → K) →ₗ[K] K, ⇑f = r) :
    Good rs (solve order rs) := by
  induction rs with
  | nil =>
    rw [solve]
    constructor
    · intros; rfl
    · simp
    · intro x _
      funext j
      simp [Finset.sum_apply, allI]
  | cons r rs ih =>
    have tailLin := fun g (hg : g ∈ rs) => lin g (List.mem_cons_of_mem _ hg)
    have h := ih tailLin
    obtain ⟨f, rfl⟩ := lin r (by simp)
    rw [solve, reduceRow]
    split
    next he =>
      refine ⟨h.delta, ?_, fun x hx => h.expand x fun g hg =>
        hx g (List.mem_cons_of_mem _ hg)⟩
      intro i hi g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · have hi0 := List.find?_eq_none.mp he i (allI i)
        simpa [hi] using hi0
      · exact h.valid i hi g hg
    next p he =>
      have htest := List.find?_some he
      simp only [decide_eq_true_eq] at htest
      obtain ⟨hp, hn⟩ := htest
      exact pivot _ _ h tailLin f p hp hn

variable {n m : ℕ} (d : Fin n → ℕ)

private theorem complete (i : Ix d) : i ∈ indices d := by
  rcases i with ⟨v, j⟩
  exact List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_map.mpr
    ⟨j, List.mem_finRange _, rfl⟩⟩

variable (s t : Fin m → Fin n)
  (A : ∀ e, Matrix (Fin (d (t e))) (Fin (d (s e))) K)

private theorem correct :
    Good ((indices (d ∘ t)).map (row d s t A)) (limitFrame d s t A) := by
  apply solve_good _ (complete d)
  intro r hr
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨{ toFun := row d s t A q
            map_add' := ?_
            map_smul' := ?_ }, rfl⟩
  · intro x y
    simp [row, mul_add, Finset.sum_add_distrib]
    abel
  · intro a x
    simp [row, mul_sub, Finset.mul_sum, mul_left_comm a]

private theorem normalized (i j : (limitFrame d s t A).free) :
    projections d (limitFrame d s t A) i.val.1 i.val.2 j =
      if i = j then 1 else 0 := by
  simpa only [projections, Matrix.of_apply, Subtype.ext_iff] using
    (correct d s t A).delta j.val j.property i.val i.property

private theorem cone (e : Fin m) :
    A e * projections d (limitFrame d s t A) (s e) =
      projections d (limitFrame d s t A) (t e) := by
  ext k i
  rw [Matrix.mul_apply]
  exact sub_eq_zero.mp ((correct d s t A).valid i.val i.property _
    (List.mem_map.mpr ⟨⟨e, k⟩, complete _ _, rfl⟩))

private theorem universal (J : Type) (a : ∀ v, Matrix (Fin (d v)) J K) :
    (∀ e, A e * a (s e) = a (t e)) ↔
      ∃! u : Matrix (limitFrame d s t A).free J K,
        ∀ v, projections d (limitFrame d s t A) v * u = a v := by
  let B := limitFrame d s t A
  constructor
  · intro ha
    let x (j : J) (q : Ix d) := a q.1 q.2 j
    refine ⟨Matrix.of (fun i j => x j i.val), ?_, ?_⟩
    · intro v
      ext k j
      have hx := (correct d s t A).expand (x j) (by
        intro r hr
        obtain ⟨⟨e, l⟩, _, rfl⟩ := List.mem_map.mp hr
        apply sub_eq_zero.mpr
        simpa only [Matrix.mul_apply] using congrArg (fun M => M l j) (ha e))
      rw [Finset.sum_subtype B.free (p := fun i => i ∈ B.free) (fun _ => Iff.rfl)] at hx
      have hv := congrFun hx ⟨v, k⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
      rw [Matrix.mul_apply]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hv
    · intro u hu
      ext i j
      have he := congrArg (fun M => M i.val.2 j) (hu i.val.1)
      simpa only [Matrix.mul_apply, normalized d s t A, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.of_apply, x] using he
  · rintro ⟨u, hu, _⟩ e
    rw [← hu, ← hu (t e), ← Matrix.mul_assoc, cone]

private theorem dualUniversal (J : Type) (b : ∀ v, Matrix J (Fin (d v)) K) :
    (∀ e, b (t e) * A e = b (s e)) ↔
      ∃! u : Matrix J (colimitFrame d s t A).free K,
        ∀ v, u * inclusions d (colimitFrame d s t A) v = b v := by
  unfold colimitFrame
  have h := universal d t s (fun e => (A e)ᵀ) J (fun v => (b v)ᵀ)
  constructor
  · intro hb
    obtain ⟨u, hu, huniq⟩ := h.mp (fun e => by rw [← Matrix.transpose_mul, hb])
    refine ⟨uᵀ, fun v => ?_, fun w hw => ?_⟩
    · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, inclusions] using
        congrArg Matrix.transpose (hu v)
    · have he := huniq wᵀ (fun v => by
        simpa only [inclusions, Matrix.transpose_mul, Matrix.transpose_transpose] using
          congrArg Matrix.transpose (hw v))
      rw [← he, Matrix.transpose_transpose]
  · rintro ⟨u, hu, _⟩ e
    have he : inclusions d (limitFrame d t s (fun e => (A e)ᵀ)) (t e) * A e =
        inclusions d (limitFrame d t s (fun e => (A e)ᵀ)) (s e) := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, inclusions]
        using! congrArg Matrix.transpose (cone d t s (fun e => (A e)ᵀ) e)
    rw [← hu, ← hu (s e), Matrix.mul_assoc, he]

end OMA.S_mo_124540_c2

open OMA.S_mo_124540_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_124540_c2.main := by
  intro K _ _ n m d s t A
  exact ⟨normalized d s t A, normalized d t s (fun e => (A e).transpose),
    universal d s t A, dualUniversal d s t A⟩
