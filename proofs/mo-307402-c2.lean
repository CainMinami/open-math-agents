import OMAStatements.S_mo_307402_c2
namespace OMA.S_mo_307402_c2
noncomputable section
open Matrix Submodule
variable {n : ℕ} {A B : M n} {c : ℝ}

def T : M n →ₗ[ℝ] M n →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ (M n)).compr₂ (traceLinearMap _ ℝ ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap

lemma dz {x : M n} : T x x = 0 → x = 0 := (trace_conjTranspose_mul_self_eq_zero_iff (A := x)).1

def lin (A B : M n) (c : ℝ) : M n →ₗ[ℝ] M n :=
  .mulLeftRight ℝ (A,B) + .mulLeftRight ℝ (B,A) + c • .id

lemma adj (ha : Aᵀ = A) (hb : Bᵀ = B) (x y : M n) :
    T (lin A B c x) y = T x (lin A B c y) := by
  show trace ((A*x*B + B*x*A + c • x)ᵀ * y) = trace (xᵀ * (A*y*B + B*y*A + c • y))
  simp [ha, hb, add_mul, mul_add, mul_assoc]
  rw [trace_mul_comm B, trace_mul_comm A]
  simp [mul_assoc]

lemma fast (ha : Aᵀ = A) (hb : Bᵀ = B) {x : M n} (hx : xᵀ = x) :
    A*x*B + (A*x*B)ᵀ + c • x = lin A B c x := by
  simp [lin, ha, hb, hx, mul_assoc]

lemma sym (ha : Aᵀ = A) (hb : Bᵀ = B) {x : M n} (hx : xᵀ = x) :
    (lin A B c x)ᵀ = lin A B c x := by
  simp [lin, ha, hb, hx, mul_assoc, add_comm]

variable (L : M n →ₗ[ℝ] M n)

def Good (k : ℕ) (r p : M n) : Prop :=
  L r = 0 ∨ ∃ V : Submodule ℝ (M n),
    k ≤ Module.finrank ℝ V ∧ p - L r ∈ V ∧
    V ≤ (T (L r)).ker ∧
    V ≤ (T (L p) ∘ₗ L).ker ∧
    V ≤ (V ⊔ ℝ ∙ p).comap (L ∘ₗ L)

lemma fresh {V : Submodule ℝ (M n)} {r p : M n}
    (hn : L r ≠ 0) (hp : p - L r ∈ V) (ho : V ≤ (T (L r)).ker) : V < V ⊔ ℝ ∙ p :=
  lt_of_le_not_ge le_sup_left fun e => hn <| dz <| ho <| by
    simpa using V.sub_mem (e <| mem_sup_right <| mem_span_singleton_self p) hp

lemma finish {r p : M n} (h : Good L (n^2) r p) : L r = 0 := by
  by_contra hn
  obtain ⟨V,hk,hp,ho,-⟩ := h.resolve_left hn
  exact ((hk.trans_lt (finrank_lt_finrank_of_lt (fresh L hn hp ho))).trans_le
    (finrank_le _)).ne (by simp [Module.finrank_matrix, sq])

lemma advance (sa : ∀ x y, T (L x) y = T x (L y))
    {k : ℕ} {r p : M n} (h : Good L k r p) :
    let a := T r (L p) / T (L p) (L p)
    let t := r - a • L p
    let b := T (L (L t)) (L p) / T (L p) (L p)
    Good L (k+1) t (L t - b • p) := by
  intro a t b
  by_cases hn : L r = 0
  · exact .inl (by simp [t,a,← sa r p,hn])
  obtain ⟨V,hk,hp,ho,hq,hl⟩ := h.resolve_left hn
  have lt := fresh L hn hp ho
  let W := V ⊔ ℝ ∙ p
  have iw : p ∈ W := mem_sup_right (mem_span_singleton_self p)
  have num : T r (L p) ≠ 0 := fun e => hn <| dz <| by simpa [sa r p, e] using ho hp
  have den : T (L p) (L p) ≠ 0 := fun e => num <| by simp [dz e]
  have orth : W ≤ (T (L t)).ker :=
    sup_le (fun v hv => (sa t v).trans (by
        simp [t, ← sa r v, show T (L r) v = 0 from ho hv, show T (L p) (L v) = 0 from hq hv]))
      ((span_singleton_le_iff_mem _ _).2 ((sa t p).trans (by simp [t, a, den])))
  refine .inr ⟨W, hk.trans_lt (finrank_lt_finrank_of_lt lt), by simpa using W.smul_mem b iw,
    orth, ?_, ?_⟩
  · refine sup_le (fun v hv => ?_) ((span_singleton_le_iff_mem _ _).2 (by simp [b, den]))
    simp [sa (L t) (L v), show T (L t) (L (L v)) = 0 from orth (hl hv),
      show T (L p) (L v) = 0 from hq hv]
  · let U := W ⊔ ℝ ∙ (L t - b • p)
    have wu : W ≤ U := le_sup_left
    have gt : L t ∈ U := by
      simpa using U.add_mem (mem_sup_right (mem_span_singleton_self _)) (U.smul_mem b (wu iw))
    have gr : L r ∈ U := by simpa using U.sub_mem (wu iw) (wu (mem_sup_left hp))
    refine sup_le (fun v hv => wu (hl hv)) ((span_singleton_le_iff_mem _ _).2 ?_)
    exact (U.smul_mem_iff (x := L (L p)) (div_ne_zero num den)).1
      (by simpa [t] using U.sub_mem gr gt)

def budget (n k : ℕ) := 2*n^3 + n^2 + k*(6*n^3 + 9*n^2 + 2)

lemma invariant (ha : Aᵀ = A) (hb : Bᵀ = B) {D : M n} (hd : Dᵀ = D)
    (c : ℝ) (k : ℕ) :
    ∃ x r p : M n, run A B D c k = ((x,r,p),budget n k) ∧
    xᵀ = x ∧ rᵀ = r ∧ pᵀ = p ∧ r = D - lin A B c x ∧ Good (lin A B c) k r p := by
  induction k with
  | zero =>
    refine ⟨0,D,lin A B c D,?_,transpose_zero,hd,sym ha hb hd,by simp,
      .inr ⟨⊥,Nat.zero_le _,by simp,bot_le,bot_le,bot_le⟩⟩
    simp only [run, applySym, fast ha hb hd, budget, zero_mul, add_zero]
  | succ k ih =>
    obtain ⟨x,r,p,e,hx,hr,hp,er,good⟩ := ih
    have ht (s : ℝ) : (r - s • lin A B c p)ᵀ = r - s • lin A B c p := by
      simp [hr, sym ha hb hp]
    have hg (s : ℝ) := sym (c := c) ha hb (ht s)
    simp only [run, e, step, applySym, fast ha hb hp, fast ha hb (ht _), fast ha hb (hg _)]
    refine ⟨_,_,_,Prod.ext rfl ?_,by simp [hx,hp],ht _,by rw [transpose_sub,transpose_smul,hg,hp],
      by rw [map_add,map_smul,← sub_sub,← er],advance _ (adj ha hb) good⟩
    simp [budget]; ring

end
end OMA.S_mo_307402_c2

open OMA.S_mo_307402_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_307402_c2.main := by
  intro n A B D c hA hB hd
  have ha : Aᵀ = A := hA.1
  have hb : Bᵀ = B := hB.1
  obtain ⟨x,r,p,e,hx,hr,hp,er,good⟩ := invariant ha hb hd c (n^2)
  have zero := finish _ good
  rw [e]
  refine ⟨le_rfl,hx,hr,hp,er,zero,(eq_or_ne r 0).imp
    (fun h => ⟨hx,(fast ha hb hx).trans (sub_eq_zero.1 (er.symm.trans h)).symm⟩)
    fun h => ⟨h,fun ⟨y,hy,ey⟩ => h <| dz ?_⟩⟩
  have := adj (c := c) ha hb (y-x) r
  rwa [zero,map_zero,map_sub,← fast ha hb hy,ey,← er] at this
