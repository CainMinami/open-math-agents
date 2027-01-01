import OMAStatements.S_mo_134131_c2
open OMA.S_mo_134131_c2 Matrix MeasureTheory
namespace CheckFrames
variable {n : ℕ}

private theorem size (S : Finset (Row n)) (m : ℕ) :
    (frames S m).card = OMA.S_mo_134131_c2.count S m := by
  induction m generalizing S with
  | zero => simp [frames, OMA.S_mo_134131_c2.count]
  | succ m ih =>
    rw [frames, OMA.S_mo_134131_c2.count, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective, ih]
      intro x y h
      funext i
      simpa using congrFun h i.succ
    · intro v _ w _ h
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, he⟩ := Finset.mem_image.mp hb
      exact h (by simpa using congrFun he.symm 0)

private theorem spec (S : Finset (Row n)) {m : ℕ} (a : Fin m → Row n) :
    a ∈ frames S m ↔ (∀ i, a i ∈ S) ∧ ∀ i j, i ≠ j → gram (a i) (a j) = 0 := by
  induction m generalizing S with
  | zero =>
    have h : a = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [frames, h]
  | succ m ih =>
    rw [frames, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hw, he⟩ := (ih _ w).mp hw
      simp only [cut, Finset.mem_filter] at hw
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hv
        | succ i => simpa using (hw i).1
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all
    · rintro ⟨ha, he⟩
      refine ⟨a 0, ha 0, Finset.mem_image.mpr ⟨Fin.tail a, (ih _ _).mpr ?_, Fin.cons_self_tail a⟩⟩
      constructor
      · intro i
        exact Finset.mem_filter.mpr ⟨ha _, he 0 i.succ (Ne.symm (Fin.succ_ne_zero i)), he _ _ (by simp)⟩
      · intro i j h
        exact he i.succ j.succ (by simpa)

private theorem onSphere (v : Row n) (d : ℕ) :
    v ∈ sphere n d ↔ gram v v = (d : GaussianInt)^2 := by
  rw [sphere, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  have hs : (∑ j, (v j).norm) = (d : ℤ)^2 := by
    apply (show Function.Injective (fun x : ℤ => (x : GaussianInt)) from
      fun a b e => by simpa using congrArg Zsqrtd.re e)
    simp only [Int.cast_sum, Zsqrtd.norm_eq_mul_conj, Int.cast_pow, Int.cast_natCast]
    exact h
  apply Fintype.mem_piFinset.mpr
  intro j
  have hl : (v j).norm ≤ (d : ℤ)^2 := by
    rw [← hs]
    exact Finset.single_le_sum (f := fun i => (v i).norm)
      (fun i _ => by simp [Zsqrtd.norm_def]; nlinarith) (Finset.mem_univ j)
  simp [Zsqrtd.norm_def] at hl
  have bd (x : ℤ) (hx : x^2 ≤ (d : ℤ)^2) :
      x ∈ (Finset.range (2*d+1)).image (fun i : ℕ => (i : ℤ) - d) := by
    have : -(d : ℤ) ≤ x ∧ x ≤ d := by constructor <;> nlinarith
    exact Finset.mem_image.mpr ⟨(x+d).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  exact Finset.mem_image.mpr ⟨((v j).re, (v j).im),
    Finset.mem_product.mpr ⟨bd _ (by nlinarith), bd _ (by nlinarith)⟩, rfl⟩

private theorem unit {d : ℕ} (hd : 0 < d) (a : Fin n → Row n) (A : Mat n)
    (ha : ∀ i j, GaussianInt.toComplex (a i j) = (d : ℂ) * A i j) :
    a ∈ frames (sphere n d) n ↔ A ∈ unitaryGroup (Fin n) ℂ := by
  have h (i j : Fin n) :
      GaussianInt.toComplex (gram (a i) (a j)) = (d : ℂ)^2 * (A * star A) i j := by
    simp [OMA.S_mo_134131_c2.gram, Matrix.mul_apply, ha, Finset.mul_sum, Matrix.star_eq_conjTranspose]
    apply Finset.sum_congr rfl
    intros
    ring
  have hz : (d : ℂ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [spec, Matrix.mem_unitaryGroup_iff, ← Matrix.ext_iff]
  simp only [onSphere]
  constructor
  · rintro ⟨hs, ho⟩ i j
    apply mul_left_cancel₀ hz
    rw [← h, Matrix.one_apply]
    split
    · subst j
      simp [hs]
    · rename_i hij
      simp [ho i j hij]
  · intro he
    constructor
    · intro i
      apply GaussianInt.toComplex_injective
      simp [h, he]
    · intro i j hij
      apply GaussianInt.toComplex_injective
      simp [h, he, hij]

private theorem scale {d : ℕ} (hd : 0 < d) (a : Fin n → Row n) (i j : Fin n) :
    GaussianInt.toComplex (a i j) = (d : ℂ) * liftRows d a i j := by
  change _ = (d : ℂ) * ((d : ℂ)⁻¹ * GaussianInt.toComplex (a i j))
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)]

private theorem inj {d : ℕ} (hd : 0 < d) :
    Function.Injective (liftRows (n := n) d) := by
  intro a b h
  funext i j
  apply GaussianInt.toComplex_injective
  rw [scale hd a, scale hd b, h]

private theorem enumeration {d : ℕ} (hd : 0 < d) :
    liftRows d '' (↑(frames (sphere n d) n) : Set (Fin n → Row n)) = X n d := by
  ext A
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(unit hd a _ (scale hd a)).mp ha, fun i j => ⟨_, scale hd a i j⟩⟩
  · rintro ⟨hu, hg⟩
    choose a ha using hg
    refine ⟨a, (unit hd a A ha).mpr hu, ?_⟩
    apply Matrix.ext
    intro i j
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)
    rw [← scale hd, ha]

private theorem haar (hn : 0 < n) (μ : Measure (U n)) [μ.IsMulLeftInvariant] :
    (∫ A : U n, A.val.det ^ 4 ∂μ) = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (show 0 < n * 4 by omega)
  have hnorm : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show n*4 ≠ 0 by omega)).mp
    rw [← norm_pow, hz]
    simp
  have hmem : z • (1 : Mat n) ∈ unitaryGroup (Fin n) ℂ := by
    have hzz : z * star z = 1 := by
      change z * (starRingEnd ℂ) z = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      simp
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hzz, one_smul, one_mul]
  let g : U n := ⟨_, hmem⟩
  have he (x : U n) : (g*x).val.det^4 = (-1 : ℂ) * x.val.det^4 := by
    change ((z • (1 : Mat n)) * x.val).det^4 = _
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      mul_pow, ← pow_mul, hz]
  have h := integral_mul_left_eq_self (μ := μ) (fun x : U n => x.val.det^4) g
  simp only [he, integral_const_mul] at h
  linear_combination -h / 2

private theorem residue (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> decide

private theorem axis (k : ℕ) (x y : ℤ) (h : x^2 + y^2 = (2^k)^2) :
    x = 0 ∨ y = 0 := by
  induction k generalizing x y with
  | zero =>
    norm_num at h
    have hx : x^2 = 0 ∨ y^2 = 0 := by
      have := sq_nonneg x
      have := sq_nonneg y
      omega
    simpa using hx
  | succ k ih =>
    rw [pow_succ (2 : ℤ) k, mul_pow] at h
    have evenSquare (a : ℤ) (ha : a^2 % 4 = 0) : a = 2 * (a / 2) := by
      have hh : a^2 % 2 = 0 := by omega
      rw [sq, Int.mul_emod] at hh
      by_cases he : a % 2 = 0
      · omega
      · rw [show a % 2 = 1 by omega] at hh
        norm_num at hh
    have hx := residue x
    have hy := residue y
    norm_num at h
    have ex := evenSquare x (by omega)
    have ey := evenSquare y (by omega)
    rw [ex, ey] at h
    have := ih (x/2) (y/2) (by linarith)
    omega

private theorem fourth (k : ℕ) (A : Mat n) (ha : A ∈ X n (2^k)) :
    A.det ^ 4 = 1 := by
  obtain ⟨hu, hg⟩ := ha
  choose a ha using hg
  let z : GaussianInt := (Matrix.of a).det
  let t : ℂ := 2^(k*n)
  have ht : t ≠ 0 := by unfold t; norm_num
  have hz : GaussianInt.toComplex z = t * A.det := by
    have he : GaussianInt.toComplex.mapMatrix (Matrix.of a) = ((↑(2^k : ℕ) : ℂ) • A) :=
      Matrix.ext fun i j => ha i j
    unfold z t
    rw [RingHom.map_det, he, Matrix.det_smul, Fintype.card_fin, pow_mul]
    push_cast
    rfl
  have hd : A.det * star A.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hu, Matrix.det_one]
  have hm : GaussianInt.toComplex z * star (GaussianInt.toComplex z) = t^2 := by
    have hs : star t = t := by simp [t]
    rw [hz, star_mul, hs]
    linear_combination t^2 * hd
  have he : z.re^2 + z.im^2 = ((2 : ℤ)^(k*n))^2 := by
    have he : (z.norm : GaussianInt) = ((2 : GaussianInt)^(k*n))^2 := by
      rw [Zsqrtd.norm_eq_mul_conj]
      apply GaussianInt.toComplex_injective
      simpa [t, map_ofNat] using hm
    have hn : z.norm = ((2 : ℤ)^(k*n))^2 := by
      apply (show Function.Injective (fun x : ℤ => (x : GaussianInt)) from
        fun a b e => by simpa using congrArg Zsqrtd.re e)
      push_cast
      exact he
    simpa [Zsqrtd.norm_def, sq] using hn
  have hs : star (GaussianInt.toComplex z) = GaussianInt.toComplex z ∨
      star (GaussianInt.toComplex z) = -GaussianInt.toComplex z := by
    rcases axis _ _ _ he with hx|hy
    · right
      simp [GaussianInt.toComplex_def, hx]
    · left
      simp [GaussianInt.toComplex_def, hy]
  apply mul_left_cancel₀ (pow_ne_zero 4 ht)
  rw [← mul_pow, ← hz, mul_one]
  have hh := congrArg (fun w : ℂ => w^2) hm
  rcases hs with h|h <;> rw [h] at hh <;> linear_combination hh

private theorem average (k : ℕ) : moment n (2^k) = 1 := by
  have hd : 0 < 2^k := Nat.pow_pos (by decide)
  have ho : (1 : Mat n) ∈ X n (2^k) := by
    refine ⟨(unitaryGroup (Fin n) ℂ).one_mem, fun i j => ?_⟩
    refine ⟨if i = j then (2 : GaussianInt)^k else 0, ?_⟩
    by_cases h : i = j <;> simp [Matrix.one_apply, h, map_ofNat]
  rw [← enumeration hd] at ho
  obtain ⟨a, ha, _⟩ := ho
  have hp : 0 < (frames (sphere n (2^k)) n).card := Finset.card_pos.mpr ⟨a, ha⟩
  unfold moment
  dsimp only
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun b hb =>
    fourth k _ (by rw [← enumeration hd]; exact ⟨b, hb, rfl⟩))]
  simp [hp.ne']

end CheckFrames

open CheckFrames in
theorem OMA.solution : type_of% @OMA.S_mo_134131_c2.main := by
  intro n hn
  refine ⟨?_, fun μ _ hi => haar hn μ, fun k => average k⟩
  intro d hd
  refine ⟨enumeration hd, inj hd, ?_⟩
  rw [← enumeration hd, Set.ncard_image_of_injective _ (inj hd), Set.ncard_coe_finset,
    CheckFrames.size]
