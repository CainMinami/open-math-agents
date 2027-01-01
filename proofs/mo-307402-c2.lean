import OMAStatements.S_mo_307402_c2
open Matrix
namespace OMA.S_mo_307402_c2
noncomputable section
variable {n : ℕ} {A B : M n} {c : ℝ}

lemma dc (x y : M n) : dot x y = dot y x := by simp [dot, mul_comm]

lemma dz {x : M n} (h : dot x x = 0) : x = 0 := by
  unfold dot at h
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (x j i)))).mp h
  ext i j
  have f := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_self_nonneg (x k j))).mp (e j (Finset.mem_univ _)) i (Finset.mem_univ _)
  simpa using f

lemma dsub (x y z : M n) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
lemma dadd (x y z : M n) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dsm (a : ℝ) (x y : M n) : dot (a • x) y = a * dot x y := by
  simp [dot, mul_assoc, Finset.mul_sum]
lemma dsm' (a : ℝ) (x y : M n) : dot x (a • y) = a * dot x y := by
  rw [dc, dsm, dc y]
lemma dtr (x y : M n) : dot x y = (xᵀ * y).trace := by
  simp [dot, Matrix.trace, Matrix.mul_apply]

def lin (A B : M n) (c : ℝ) : M n →ₗ[ℝ] M n where
  toFun := op A B c
  map_add' x y := by simp only [op, mul_add, add_mul, smul_add]; abel
  map_smul' a x := by
    simp only [op, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add, smul_comm c a]

lemma adj (ha : Aᵀ = A) (hb : Bᵀ = B) (x y : M n) :
    dot (lin A B c x) y = dot x (lin A B c y) := by
  change dot (op A B c x) y = dot x (op A B c y)
  have aux (U V : M n) (hu : Uᵀ = U) (hv : Vᵀ = V) :
      dot (U*x*V) y = dot x (U*y*V) := by
    rw [dtr,dtr,transpose_mul,transpose_mul,hu,hv]
    simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_comm V (xᵀ * U * y))
  have da (u v w : M n) : dot (u+v) w = dot u w + dot v w := by
    rw [dc,dadd,dc w u,dc w v]
  simp only [op,da,dadd,dsm,dsm',aux A B ha hb,aux B A hb ha]

lemma fast (ha : Aᵀ = A) (hb : Bᵀ = B) {x : M n} (hx : xᵀ = x) :
    (applySym A B c x).1 = lin A B c x := by
  change A*x*B + (A*x*B)ᵀ + c • x = op A B c x
  simp only [op,transpose_mul,ha,hb,hx,Matrix.mul_assoc]

lemma sym (ha : Aᵀ = A) (hb : Bᵀ = B) {x : M n} (hx : xᵀ = x) :
    (lin A B c x)ᵀ = lin A B c x := by
  rw [← fast ha hb hx]
  simp [applySym, hx, add_comm]

abbrev extend (V : Submodule ℝ (M n)) (p : M n) :=
  V ⊔ Submodule.span ℝ {p}

lemma inside (V : Submodule ℝ (M n)) (p : M n) : p ∈ extend V p :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))

variable (L : M n →ₗ[ℝ] M n)

def Good (k : ℕ) (r p : M n) : Prop :=
  L r = 0 ∨ ∃ V : Submodule ℝ (M n),
    k ≤ Module.finrank ℝ V ∧ p - L r ∈ V ∧
    (∀ v ∈ V, dot (L r) v = 0) ∧
    (∀ v ∈ V, dot (L p) (L v) = 0) ∧
    (∀ v ∈ V, L (L v) ∈ extend V p)

lemma fresh {V : Submodule ℝ (M n)} {r p : M n}
    (hn : L r ≠ 0) (hp : p - L r ∈ V) (ho : ∀ v ∈ V, dot (L r) v = 0) :
    p ∉ V := by
  intro h
  exact hn (dz (ho _ (by simpa using V.sub_mem h hp)))

lemma finish {r p : M n} (h : Good L (n^2) r p) : L r = 0 := by
  by_contra hn
  obtain ⟨V,hk,hp,ho,_⟩ := h.resolve_left hn
  have lt : V < extend V p := lt_of_le_not_ge le_sup_left
    (fun e => fresh L hn hp ho (e (inside V p)))
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := (extend V p).finrank_le
  simp [M, Module.finrank_matrix] at b
  rw [sq] at hk
  exact (not_lt_of_ge (b.trans hk)) a

lemma advance (sa : ∀ x y, dot (L x) y = dot x (L y))
    {k : ℕ} {r p : M n} (h : Good L k r p) :
    let a := dot r (L p) / dot (L p) (L p)
    let t := r - a • L p
    let b := dot (L (L t)) (L p) / dot (L p) (L p)
    Good L (k+1) t (L t - b • p) := by
  intro a t b
  by_cases hn : L r = 0
  · left
    have hz : a = 0 := by unfold a; rw [← sa r p, hn]; simp [dot]
    simp [t,hz,hn]
  obtain ⟨V,hk,hp,ho,hq,hl⟩ := h.resolve_left hn
  let W := extend V p
  have iw : p ∈ W := inside V p
  have vw : V ≤ W := le_sup_left
  have lt : V < W := lt_of_le_not_ge vw (fun e => fresh L hn hp ho (e iw))
  have num : dot r (L p) ≠ 0 := by
    intro e
    have u := ho _ hp
    rw [dc,dsub,dc p,sa r p,e] at u
    exact hn (dz (by linarith))
  have den : dot (L p) (L p) ≠ 0 := by
    intro e
    apply num
    rw [dz e]
    simp [dot]
  have an : a ≠ 0 := div_ne_zero num den
  have orth : ∀ w ∈ W, dot (L t) w = 0 := by
    have ep : dot (L t) p = 0 := by
      rw [sa]
      unfold t
      unfold a; rw [dsub,dsm,div_mul_cancel₀ _ den,sub_self]
    intro w hw
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [dadd,dsm',ep,sa t v]
    unfold t
    rw [dsub,dsm,hq v hv,← sa r v,ho v hv]
    ring
  right
  refine ⟨W, Nat.succ_le_of_lt (lt_of_le_of_lt hk
    (Submodule.finrank_lt_finrank_of_lt lt)), ?_, orth, ?_, ?_⟩
  · simpa using W.neg_mem (W.smul_mem b iw)
  · intro w hw
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add,map_smul,dadd,dsm',map_sub,map_smul,dsub,dsub,dsm,dsm,
      sa (L t) (L v),orth _ (hl v hv),hq v hv]
    unfold b
    rw [div_mul_cancel₀ _ den]
    ring
  · let U := extend W (L t - b • p)
    have wu : W ≤ U := le_sup_left
    have gt : L t ∈ U := by
      simpa using U.add_mem (show L t - b • p ∈ U from inside W _)
        (U.smul_mem b (wu iw))
    have gr : L r ∈ U := by simpa using U.sub_mem (wu iw) (wu (vw hp))
    have lp : L (L p) ∈ U := by
      have m := U.sub_mem gr gt
      unfold t at m
      rw [map_sub,map_smul,sub_sub_cancel] at m
      simpa [smul_smul,an] using U.smul_mem a⁻¹ m
    intro w hw
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add,map_add,map_smul,map_smul]
    exact U.add_mem (wu (hl v hv)) (U.smul_mem u lp)

def budget (n k : ℕ) := 2*n^3 + n^2 + k*(6*n^3 + 9*n^2 + 2)

lemma invariant (ha : Aᵀ = A) (hb : Bᵀ = B) {D : M n} (hd : Dᵀ = D)
    (c : ℝ) (k : ℕ) :
    ∃ x r p : M n, run A B D c k = ((x,r,p),budget n k) ∧
    xᵀ = x ∧ rᵀ = r ∧ pᵀ = p ∧ r = D - lin A B c x ∧ Good (lin A B c) k r p := by
  induction k with
  | zero =>
    refine ⟨0,D,lin A B c D,?_,transpose_zero,hd,sym ha hb hd,by simp,?_⟩
    · change ((0,D,(applySym A B c D).1),2*n^3+n^2) = _
      rw [fast ha hb hd]
      simp [budget]
    · right
      refine ⟨⊥,Nat.zero_le _,by simp,?_,?_,?_⟩ <;>
        intro v hv <;> simp at hv <;> subst v <;> simp [dot]
  | succ k ih =>
    obtain ⟨x,r,p,e,hx,hr,hp,er,good⟩ := ih
    let F := lin A B c
    let a := dot r (F p) / dot (F p) (F p)
    let t := r - a • F p
    let b := dot (F (F t)) (F p) / dot (F p) (F p)
    have hq : (F p)ᵀ = F p := sym ha hb hp
    have ht : tᵀ = t := by simp only [t,transpose_sub,transpose_smul,hr,hq]
    have hg : (F t)ᵀ = F t := sym ha hb ht
    refine ⟨x + a • p,t,F t - b • p,?_,?_,ht,?_,?_,advance F (adj ha hb) good⟩
    · rw [run,e]
      let Q := (applySym A B c p).1
      let u := dot r Q / dot Q Q
      let R := r - u • Q
      let G := (applySym A B c R).1
      let H := (applySym A B c G).1
      let z := 2*n^3+n^2
      change ((x + u • p,R,G - (dot H Q / dot Q Q) • p),
        budget n k + (z+z+z+6*n^2+2)) = _
      have eq : Q = F p := fast ha hb hp
      have eu : u = a := by unfold u; rw [eq]
      have et : R = t := by unfold R; rw [eu,eq]
      have eg : G = F t := by unfold G; rw [et,fast ha hb ht]
      have eh : H = F (F t) := by unfold H; rw [eg,fast ha hb hg]
      rw [eh,eg,et,eu,eq]
      apply Prod.ext
      · rfl
      · dsimp [budget,z]; ring
    · simp only [transpose_add,transpose_smul,hx,hp]
    · simp only [transpose_sub,transpose_smul,hg,hp]
    · unfold t
      rw [map_add,map_smul,er,sub_add_eq_sub_sub]

end
end OMA.S_mo_307402_c2

open OMA.S_mo_307402_c2

theorem OMA.solution : type_of% @OMA.S_mo_307402_c2.main := by
  intro n A B D c hA hB hd
  have ha : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hb : Bᵀ = B := by simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  obtain ⟨x,r,p,e,hx,hr,hp,er,good⟩ := invariant ha hb hd c (n^2)
  have zero := finish _ good
  rw [e]
  refine ⟨le_rfl,hx,hr,hp,er,zero,?_⟩
  by_cases h : r = 0
  · left
    refine ⟨hx,?_⟩
    change (applySym A B c x).1 = D
    rw [fast ha hb hx]
    exact (sub_eq_zero.mp (er.symm.trans h)).symm
  · right
    refine ⟨h,?_⟩
    rintro ⟨y,hy,ey⟩
    change (applySym A B c y).1 = D at ey
    rw [fast ha hb hy] at ey
    apply h
    apply dz
    have eq : lin A B c (y-x) = r := by rw [map_sub,ey,← er]
    calc
      dot r r = dot r (lin A B c (y-x)) := by rw [eq]
      _ = dot (lin A B c r) (y-x) := (adj ha hb r (y-x)).symm
      _ = 0 := by rw [zero]; simp [dot]
