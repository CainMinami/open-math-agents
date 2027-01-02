import OMAStatements.S_mo_379949_c2
open Matrix OMA.S_mo_379949_c2
namespace LowRank
variable {m n : ℕ}
open scoped ComplexOrder

lemma dual_spec (u : Mat m 1) (hu : u ≠ 0) :
    (dual u).1 * u = 1 ∧ (u * (dual u).1)ᴴ = u * (dual u).1 := by
  have hd : IsUnit (uᴴ * u).det := by
    rw [det_fin_one, isUnit_iff_ne_zero]
    intro h
    apply hu
    apply conjTranspose_mul_self_eq_zero.mp
    ext i j
    fin_cases i
    fin_cases j
    exact h
  change ((uᴴ * u)⁻¹ * uᴴ) * u = 1 ∧
    (u * ((uᴴ * u)⁻¹ * uᴴ))ᴴ = u * ((uᴴ * u)⁻¹ * uᴴ)
  constructor
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hd]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, Matrix.mul_assoc]

lemma column (A : Mat m n) (j : Fin n) (i : Fin m) :
    (A * basisCol j) i 0 = A i j := by
  simp [Matrix.mul_apply, basisCol]

lemma dropRank (A B : Mat m n) (e : Mat n 1) (h : Mat 1 m)
    (hb : B = A - A * e * (h * A)) (hz : h * B = 0) (ho : h * (A * e) = 1) :
    B.rank < A.rank := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · rw [show B = A * (1 - e * (h * A)) by rw [Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, ← hb], mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · intro le
    let x : Fin 1 → ℂ := fun _ => 1
    obtain ⟨y, hy⟩ := le (LinearMap.mem_range_self A.mulVecLin (e *ᵥ x))
    change B *ᵥ y = A *ᵥ (e *ᵥ x) at hy
    have he := congrArg (fun v => h *ᵥ v) hy
    simp only [mulVec_mulVec, hz, zero_mulVec, ← Matrix.mul_assoc] at he
    rw [Matrix.mul_assoc, ho, one_mulVec] at he
    exact zero_ne_one (congrFun he 0)

lemma rebuild (A B : Mat m n) (e : Mat n 1) (u : Mat m 1) (h : Mat 1 m)
    (X : Mat n m) (t : Mat 1 m) (w : Mat 1 n)
    (ue : u = A * e) (hu : h * u = 1) (uh : (u * h)ᴴ = u * h)
    (hb : B = A - u * (h * A)) (hz : h * B = 0)
    (mp : IsMoorePenrose B X) (ht : t = h - h * A * X) (hw : w = t * A) :
    IsMoorePenrose A (X + (dual wᴴ).1ᴴ * t) := by
  obtain ⟨bxb, xbx, bx, xb⟩ := mp
  have xu : X * u = 0 := by
    have bu : Bᴴ * u = 0 := by
      have ub : (u * h) * B = 0 := by rw [Matrix.mul_assoc, hz, Matrix.mul_zero]
      have bo := congrArg Matrix.conjTranspose ub
      rw [conjTranspose_mul, uh, conjTranspose_zero] at bo
      rw [← Matrix.mul_one (Bᴴ * u), ← hu, ← Matrix.mul_assoc,
        Matrix.mul_assoc Bᴴ u h, bo, Matrix.zero_mul]
    have bxu : B * X * u = 0 := by
      rw [← bx, conjTranspose_mul, Matrix.mul_assoc, bu, Matrix.mul_zero]
    rw [← xbx, Matrix.mul_assoc X B X, Matrix.mul_assoc, bxu, Matrix.mul_zero]
  have xa : X * A = X * B := by
    rw [hb, Matrix.mul_sub, ← Matrix.mul_assoc X u, xu, Matrix.zero_mul, sub_zero]
  have we : w * e = 1 := by
    rw [hw, Matrix.mul_assoc, ← ue, ht, Matrix.sub_mul, hu, Matrix.mul_assoc,
      xu, Matrix.mul_zero, sub_zero]
  have wn : wᴴ ≠ 0 := by
    intro he
    have ww := congrArg Matrix.conjTranspose he
    rw [conjTranspose_conjTranspose, conjTranspose_zero] at ww
    rw [ww, Matrix.zero_mul] at we
    exact zero_ne_one we
  let z := (dual wᴴ).1ᴴ
  have wz : w * z = 1 := by
    have a := congrArg Matrix.conjTranspose (dual_spec _ wn).1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at a
    exact a
  have zw : (z * w)ᴴ = z * w := by
    have a := (dual_spec _ wn).2
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at a
    change z * w = wᴴ * (dual wᴴ).1 at a
    rw [a]
    exact (dual_spec _ wn).2
  have wx : w * X = 0 := by
    rw [hw, ht, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (h * A) X A,
      xa, Matrix.mul_assoc (h * A), xbx, sub_self]
  have bz : B * z = 0 := by
    have aux : X * B * Bᴴ = Bᴴ := by
      rw [← xb, ← conjTranspose_mul, ← Matrix.mul_assoc, bxb]
    have wb : w * Bᴴ = 0 := by
      conv => lhs; rhs; rw [← aux]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, wx, Matrix.zero_mul, Matrix.zero_mul]
    have bw := congrArg Matrix.conjTranspose wb
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at bw
    change B * (((wᴴ)ᴴ * wᴴ)⁻¹ * (wᴴ)ᴴ)ᴴ = 0
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, bw, Matrix.zero_mul]
  have az : A * z = u := by
    have vz : h * A * z = 1 := by
      rw [hw, ht, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (h * A) X A,
        xa, Matrix.mul_assoc (h * A), Matrix.mul_assoc X B z, bz,
        Matrix.mul_zero, Matrix.mul_zero, sub_zero] at wz
      exact wz
    rw [hb, Matrix.sub_mul, Matrix.mul_assoc u, vz, Matrix.mul_one] at bz
    exact sub_eq_zero.mp bz
  have ay : A * (X + z * t) = B * X + u * h := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc A z, az, ht, Matrix.mul_sub,
      hb, Matrix.sub_mul, Matrix.mul_assoc u (h * A) X]
    abel
  have ya : (X + z * t) * A = X * B + z * w := by
    rw [Matrix.add_mul, xa, Matrix.mul_assoc z, hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ay, Matrix.add_mul, Matrix.mul_assoc B X, xa, ← Matrix.mul_assoc B X,
      bxb, Matrix.mul_assoc, hb, sub_add_cancel]
  · rw [ya, Matrix.add_mul, Matrix.mul_add, xbx, ← Matrix.mul_assoc (X * B) z,
      Matrix.mul_assoc X B z, bz, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_add, Matrix.mul_assoc z w X, wx, Matrix.mul_zero, zero_add,
      ← Matrix.mul_assoc (z * w) z, Matrix.mul_assoc z w z, wz, Matrix.mul_one]
  · rw [ay, conjTranspose_add, bx, uh]
  · rw [ya, conjTranspose_add, xb, zw]

lemma pivot_spec (A : Mat m n) :
    (pivot A = none → A = 0) ∧ ∀ j, pivot A = some j → A * basisCol j ≠ 0 := by
  classical
  simp only [pivot]
  split
  next h =>
    refine ⟨by simp, ?_⟩
    intro j hj
    cases hj
    intro hz
    apply (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    funext i
    change A i _ = 0
    exact (column A _ i).symm.trans (congrArg (fun M : Mat m 1 => M i 0) hz)
  next h =>
    refine ⟨fun _ => ?_, by simp⟩
    ext i j
    by_contra ha
    apply h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ha (congrFun he i)⟩⟩

set_option maxHeartbeats 800000 in
lemma correct (fuel : ℕ) (A : Mat m n) (hf : A.rank < fuel) :
    IsMoorePenrose A (solve fuel A).1 ∧
    (solve fuel A).2 ≤ 32 * (m+1) * (n+1) * (A.rank+1) := by
  induction fuel generalizing A with
  | zero => omega
  | succ k ih =>
    rw [solve]
    cases hp : pivot A with
    | none =>
      simp only [bindCost, add_zero]
      constructor
      · rw [(pivot_spec A).1 hp]
        simp [IsMoorePenrose]
      · ring_nf
        omega
    | some j =>
      let u := A * basisCol j
      let h := (dual u).1
      let B := A - u * (h * A)
      have hu := dual_spec u ((pivot_spec A).2 j hp)
      have hz : h * B = 0 := by
        change h * (A - u * (h * A)) = 0
        rw [Matrix.mul_sub, ← Matrix.mul_assoc h u, show h * u = 1 from hu.1,
          Matrix.one_mul, sub_self]
      have hr := dropRank A B (basisCol j) h rfl hz hu.1
      obtain ⟨mp, hc⟩ := ih B (by omega)
      let X := (solve k B).1
      let t := h - h * A * X
      simp only [bindCost]
      constructor
      · exact rebuild A B (basisCol j) u h X t (t * A) rfl hu.1 hu.2 rfl hz mp rfl rfl
      · have bound := hc.trans (Nat.mul_le_mul_left (32 * (m+1) * (n+1))
            (show B.rank + 1 ≤ A.rank from hr))
        simp only [prodCost, adjCost, subCost, addCost, dual, bindCost]
        unfold B h u at bound
        simp only [dual, bindCost, prodCost, adjCost] at bound
        ring_nf at bound ⊢
        omega

end LowRank

theorem OMA.solution : type_of% @OMA.S_mo_379949_c2.main := by
  intro m n A
  exact LowRank.correct (n+1) A (Nat.lt_succ_of_le A.rank_le_width)
