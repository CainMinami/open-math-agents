import OMAStatements.S_mo_330150_c2

open Set OMA.S_mo_330150_c2

namespace ProjectionProof

variable {b c m n : ℕ}

def evalRows (r : Fin m → Vec c) (σ : Fin n → Fin m) :
    (Vec c →ₗ[ℝ] Vec b) →ₗ[ℝ] Config b m n where
  toFun L := (L ∘ r, L ∘ r ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rows_eq (r : Fin m → Vec c) (σ : Fin n → Fin m) :
    rows b r σ = LinearMap.range (evalRows (b := b) r σ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,v⟩,rfl⟩
    exact ⟨(LinearMap.proj k : Vec c →ₗ[ℝ] ℝ).smulRight v, rfl⟩
  · rintro _ ⟨L,rfl⟩
    let e := Pi.basisFun ℝ (Fin c)
    have h (x : Vec c) : ∑ k, x k • L (e k) = L x := by
      simpa [e] using congrArg L (e.sum_repr x)
    have he : evalRows r σ L = ∑ k : Fin c,
        ((fun i => r i k • L (e k)), (fun j => r (σ j) k • L (e k))) := by
      apply Prod.ext
      · funext i
        simp [evalRows, Prod.fst_sum, Finset.sum_apply, h]
      · funext j
        simp [evalRows, Prod.snd_sum, Finset.sum_apply, h]
    rw [he]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨(k,L (e k)),rfl⟩

lemma colours (q : Fin n → Vec b) (x : Fin m → Vec b)
    (hx : ∀ i, x i ∈ hull q) :
    (x,q) ∈ convexHull ℝ (range fun τ : Fin m → Fin n => (q ∘ τ,q)) := by
  let C := convexHull ℝ (range fun τ : Fin m → Fin n => (q ∘ τ,q))
  have hc : Convex ℝ C := convex_convexHull _ _
  suffices ∀ s : Finset (Fin m), ∀ y : Fin m → Vec b,
      (∀ i, y i ∈ hull q) → (∀ i, i ∉ s → y i ∈ range q) → (y,q) ∈ C from
    this Finset.univ x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y _ hy
    choose τ ht using fun i => hy i (by simp)
    exact subset_convexHull ℝ _ ⟨τ, Prod.ext (funext ht) rfl⟩
  | @insert i s hi ih =>
    intro y hy hv
    let D : Set (Vec b) := {z | (Function.update y i z,q) ∈ C}
    have hd : Convex ℝ D := by
      intro u hu v hv' a d ha hd had
      have he : a • (Function.update y i u,q) + d • (Function.update y i v,q) =
          (Function.update y i (a • u + d • v),q) := by
        apply Prod.ext
        · funext j
          by_cases hj : j = i
          · simp [hj]
          · simp [hj, ← add_smul, had]
        · simp [← add_smul, had]
      change (Function.update y i (a • u + d • v),q) ∈ C
      rw [← he]
      exact hc hu hv' ha hd had
    have hs : range q ⊆ D := by
      intro z hz
      apply ih (Function.update y i z)
      · intro j
        by_cases hj : j = i
        · simpa [hj] using (show z ∈ hull q from subset_convexHull ℝ _ hz)
        · simpa [hj] using hy j
      · intro j hj
        by_cases hji : j = i
        · simpa [hji] using hz
        · simpa [hji] using hv j (by simp [hji,hj])
    have hz : (Function.update y i (y i),q) ∈ C := convexHull_min hs hd (hy i)
    simpa using hz

end ProjectionProof

open ProjectionProof

theorem OMA.solution : type_of% @OMA.S_mo_330150_c2.main := by
  intro a b c m n _ _ r q P π₁ π₂ _ _ hq hspan
  have gen (j) : q j ∈ hull q := subset_convexHull ℝ _ (mem_range_self j)
  constructor
  · rintro ⟨L,_,hL⟩
    have hit (j) : ∃ i, L (r i) = q j := by
      have hj := hq j
      rw [← hL, hull, L.image_convexHull] at hj
      obtain ⟨_,⟨i,rfl⟩,hi⟩ := extremePoints_convexHull_subset hj
      exact ⟨i,hi⟩
    choose σ hσ using hit
    refine ⟨σ, ?_⟩
    have hx : ∀ i, (L ∘ r) i ∈ hull q := by
      intro i
      rw [← hL]
      exact ⟨r i, subset_convexHull ℝ _ (mem_range_self i), rfl⟩
    have hz : (rows b r σ).mkQ (L ∘ r,q) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [rows_eq]
      exact ⟨L, Prod.ext rfl (funext hσ)⟩
    have hy := mem_image_of_mem (rows b r σ).mkQ (colours q _ hx)
    rw [LinearMap.image_convexHull, ← Set.range_comp, hz] at hy
    exact hy
  · rintro ⟨σ,hσ⟩
    let T := rows b r σ
    have hz : (0 : Config b m n ⧸ T) ∈ T.mkQ ''
        convexHull ℝ (range fun τ : Fin m → Fin n => (q ∘ τ,q)) := by
      rw [LinearMap.image_convexHull, ← Set.range_comp]
      exact hσ
    obtain ⟨z,hz,hzero⟩ := hz
    have hm : z ∈ rows b r σ := (Submodule.Quotient.mk_eq_zero T).mp hzero
    rw [rows_eq] at hm
    obtain ⟨L,rfl⟩ := hm
    have hmem : evalRows r σ L ∈ (univ.pi fun _ : Fin m => hull q) ×ˢ ({q} : Set (Fin n → Vec b)) := by
      refine convexHull_min ?_ ((convex_pi fun _ _ => convex_convexHull ℝ (range q)).prod
        (convex_singleton q)) hz
      rintro _ ⟨τ,rfl⟩
      exact ⟨fun i _ => gen (τ i),rfl⟩
    have he : L ∘ r ∘ σ = q := hmem.2
    have hs : range q ⊆ L '' range r := by
      rintro _ ⟨j,rfl⟩
      exact ⟨_,mem_range_self (σ j),congrFun he j⟩
    refine ⟨L, LinearMap.range_eq_top.mp ?_, ?_⟩
    · apply top_unique
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨_,congrFun he j⟩
    · unfold hull
      rw [L.image_convexHull]
      refine le_antisymm (convexHull_min ?_ (convex_convexHull _ _)) (convexHull_mono hs)
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact hmem.1 i (mem_univ i)
