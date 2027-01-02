import OMAStatements.S_mo_295103

-- Reduction mo-295103.R1 of Finite translation surfaces with Veech groups that are non-elementary Fuchsian groups of the second kind?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_295103_R1

open OMA.S_mo_295103 Set Filter Topology
open Complex (I)

-- The first problem is geometric. Use the staircase for the double heptagon.
-- See J. Boulanger, E. Lanneau and D. Massart, Algebraic intersection for a
-- family of Veech surfaces, sections 2.2 and 2.3, doi:10.5802/ahl.211.
-- Rectangle i has height h i and width h (4-i). The coordinates are measured
-- from its bottom left, with lower and left edges included. Mark a subset of
-- the n-grid in the interiors, in addition to the vertex of the staircase.
-- R is a quarter turn and T twists each horizontal cylinder once. The six
-- blocks correspond to (T R)^(k+1) R^3. Only the unrotated left sector needs
-- the condition on the action on the markings.
def H1 : Prop :=
  let l := 2 * Real.cos (Real.pi / 7)
  let b := l^2 - 1
  let h : Fin 5 → ℝ := ![1,b,b,l,l]
  let j : Fin 5 → Fin 5 := ![0,2,1,4,3]
  let R : Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ := fun (i,x,y) =>
    if y = 0 then (j (4-i),0,x) else (4-i,h i-y,x)
  let T : Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ := fun (i,x,y) =>
    let z := x+l*y
    if z < h (4-i) then (i,z,y) else
    if z < l*h i then (j i,z-h (4-i),y) else (i,z-l*h i,y)
  let F := fun k : Fin 6 => (T ∘ R)^[k.val+1] ∘ R^[3]
  let M : Fin 6 → Mat := ![!![1,l;0,1], !![l,b;1,l], !![b,b;l,b],
    !![b,l;b,b], !![l,1;b,l], !![1,0;l,1]]
  let J : Mat := !![0,-1;1,0]
  ∀ (n : ℕ), 0 < n → ∀ P : Set (Fin 5 × ℝ × ℝ),
  P ⊆ {p | ∃ (i : Fin 5) (a c : ℕ), 0 < a ∧ a < n ∧ 0 < c ∧ c < n ∧
    p = (i, a*h (4-i)/n, c*h i/n)} →
  ∃ (X : Type) (_ : TopologicalSpace X),
    T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧
    ∃ (S : Set X) (e : X → ℕ) (c : X → OpenPartialHomeomorph X ℂ),
      TranslationAtlas S e c ∧ !![1,n*l;0,1] ∈ veech S c ∧ !![1,0;n*l,1] ∈ veech S c ∧
      ∀ A ∈ veech S c, ∃ (w : List (Fin 6)) (r : Fin 4) (s : Fin 2),
        A = J ^ s.val * (w.map M).prod * J ^ r.val ∧
        (s = 0 → (fun p => w.foldr F (R^[r.val] p)) '' P = P)

-- The second problem concerns just two piecewise maps on triples.
-- Find a marked grid and a finite prefix u such that no extension of u,
-- with any of the four final rotations, maps the set of marks onto itself.
def H2 : Prop :=
  let l := 2 * Real.cos (Real.pi / 7)
  let b := l^2 - 1
  let h : Fin 5 → ℝ := ![1,b,b,l,l]
  let j : Fin 5 → Fin 5 := ![0,2,1,4,3]
  let R : Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ := fun (i,x,y) =>
    if y = 0 then (j (4-i),0,x) else (4-i,h i-y,x)
  let T : Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ := fun (i,x,y) =>
    let z := x+l*y
    if z < h (4-i) then (i,z,y) else
    if z < l*h i then (j i,z-h (4-i),y) else (i,z-l*h i,y)
  let F := fun k : Fin 6 => (T ∘ R)^[k.val+1] ∘ R^[3]
  ∃ (n : ℕ), 0 < n ∧ ∃ P : Set (Fin 5 × ℝ × ℝ),
  P ⊆ {p | ∃ (i : Fin 5) (a c : ℕ), 0 < a ∧ a < n ∧ 0 < c ∧ c < n ∧
    p = (i, a*h (4-i)/n, c*h i/n)} ∧
  ∃ u : List (Fin 6), ∀ (v : List (Fin 6)) (r : Fin 4),
    (fun p => (u ++ v).foldr F (R^[r.val] p)) '' P ≠ P

lemma act_mul (A B : Mat) (z : ℂ) : actPlane (A * B) z = actPlane A (actPlane B z) := by
  apply Complex.ext <;> simp [actPlane, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma comp_mem {X : Type} [TopologicalSpace X] {S : Set X}
    {c : X → OpenPartialHomeomorph X ℂ} {A B : Mat}
    (ha : A ∈ veech S c) (hb : B ∈ veech S c) : A * B ∈ veech S c := by
  obtain ⟨ha, f, hf, hf'⟩ := ha
  obtain ⟨hb, g, hg, hg'⟩ := hb
  refine ⟨by rw [Matrix.det_mul, ha, hb, one_mul], g.trans f, ?_, ?_⟩
  · intro x
    exact (hf (g x)).trans (hg x)
  · intro x hx
    filter_upwards [hg' x hx, (g.continuous.tendsto x).eventually
      (hf' (g x) (mt (hg x).mp hx))] with z hz hfz
    change c (f (g x)) (f (g z)) = _
    rw [hfz, hz, act_mul]

lemma id_mem {X : Type} [TopologicalSpace X] (S : Set X)
    (c : X → OpenPartialHomeomorph X ℂ) : (1 : Mat) ∈ veech S c := by
  refine ⟨Matrix.det_one, Homeomorph.refl X, fun _ => Iff.rfl, ?_⟩
  intro x hx
  apply Eventually.of_forall
  intro z
  change c x z = actPlane 1 (c x z)
  apply Complex.ext <;> simp [actPlane]

lemma shear_mem {X : Type} [TopologicalSpace X] {S : Set X}
    {c : X → OpenPartialHomeomorph X ℂ} {u v : ℝ}
    (hU : !![1, u; 0, 1] ∈ veech S c) (hV : !![1, 0; v, 1] ∈ veech S c) (n : ℕ) :
    !![1, (n : ℝ) * u; 0, 1] ∈ veech S c ∧ !![1, 0; (n : ℝ) * v, 1] ∈ veech S c := by
  induction n with
  | zero =>
    have eq : (!![1,0;0,1] : Mat) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simp only [Nat.cast_zero, zero_mul, eq, id_mem, and_self]
  | succ n ih =>
    have hu := comp_mem ih.1 hU
    have hv := comp_mem ih.2 hV
    simp [add_comm] at hu hv
    simp [add_mul, add_comm, hu, hv]

lemma shear_prod_mem {X : Type} [TopologicalSpace X] {S : Set X}
    {c : X → OpenPartialHomeomorph X ℂ} {u v : ℝ}
    (hU : !![1, u; 0, 1] ∈ veech S c) (hV : !![1, 0; v, 1] ∈ veech S c) (m n : ℕ) :
    !![1 + ((m : ℝ) * u) * ((n : ℝ) * v), (m : ℝ) * u; (n : ℝ) * v, 1] ∈ veech S c := by
  have hp := comp_mem (shear_mem hU hV m).1 (shear_mem hU hV n).2
  simpa using hp

lemma plusI_ne (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

lemma cay_norm (x : ℝ) : ‖((x : ℂ) - I) / (x + I)‖ = 1 := by
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr (plusI_ne x)), one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma cay_inj : Function.Injective (fun x : ℝ => ((x : ℂ) - I) / (x + I)) := by
  intro x y h
  have e := (div_eq_div_iff (plusI_ne x) (plusI_ne y)).mp h
  have hi := congrArg Complex.im e
  simp at hi
  linarith

-- Hold the horizontal displacement fixed and let the vertical shear grow.
lemma shear_tendsto (x v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => diskImage !![1 + x * ((n : ℝ) * v), x; (n : ℝ) * v, 1])
      atTop (𝓝 (((x : ℂ) - I) / (x + I))) := by
  have hi : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero]
      using (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hn : (v : ℂ) * I + 0 ≠ 0 := by
    rw [add_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') Complex.I_ne_zero
  have hz : Tendsto (fun n : ℕ => (((1 + (x : ℂ) * (n * (v : ℂ))) * I + x) /
      (n * (v : ℂ) * I + 1))) atTop (𝓝 (x : ℂ)) := by
    have he : Tendsto (fun n : ℕ => (x : ℂ) + (n : ℂ)⁻¹ * I / (v * I + (n : ℂ)⁻¹))
        atTop (𝓝 (x : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (x : ℂ))).add
        ((hi.mul_const I).div (hi.const_add ((v : ℂ) * I)) hn)
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    have hd : (n : ℂ) * v * I + 1 ≠ 0 := by
      intro h
      simpa using congrArg Complex.re h
    rw [← mul_div_mul_left ((n : ℂ)⁻¹ * I) (v * I + (n : ℂ)⁻¹) hn0,
      ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, mul_add, mul_inv_cancel₀ hn0,
      ← mul_assoc, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    ring
  simpa [diskImage, Pi.div_def] using (hz.sub_const I).div (hz.add_const I) (plusI_ne x)

lemma infinite_shears {X : Type} [TopologicalSpace X] {S : Set X}
    {c : X → OpenPartialHomeomorph X ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hU : !![1, u; 0, 1] ∈ veech S c) (hV : !![1, 0; v, 1] ∈ veech S c) :
    (limitSet (veech S c)).Infinite := by
  let F : ℕ → ℂ := fun m => ((((m : ℝ) * u : ℝ) : ℂ) - I) / (((m : ℝ) * u : ℝ) + I)
  have hi : Function.Injective F := by
    intro m n h
    have eq : (m : ℝ) * u = (n : ℝ) * u := cay_inj h
    exact_mod_cast (mul_right_cancel₀ hu.ne' eq)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨m, rfl⟩
  refine ⟨cay_norm _, mem_closure_of_tendsto (shear_tendsto (m * u) v hv) ?_⟩
  exact Eventually.of_forall fun n => ⟨_, shear_prod_mem hU hV m n, rfl⟩

lemma plane_sep (a b c d t δ : ℝ) (hdet : a*d-b*c = 1)
    (h₁ : (δ*c)^2 ≤ (a-t*c)^2) (h₂ : (δ*d)^2 ≤ (b-t*d)^2) :
    δ ≤ ‖((a : ℂ) * I + b) / (c * I + d) - t‖ ∧
    ((a : ℂ) * I + b) / (c * I + d) + I ≠ 0 := by
  have hd : (c : ℂ) * I + d ≠ 0 := by
    intro h
    have h' := Complex.ext_iff.mp h
    simp at h'
    simp [h'.1,h'.2] at hdet
  constructor
  · rw [div_sub' hd, norm_div, le_div_iff₀ (norm_pos_iff.mpr hd)]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    linarith only [h₁, h₂]
  · intro h
    have e := Complex.ext_iff.mp ((div_eq_iff hd).mp (eq_neg_of_add_eq_zero_left h))
    simp at e
    rw [e.1,e.2] at hdet
    nlinarith [sq_nonneg c, sq_nonneg d]

lemma cay_rel (z : ℂ) (h : z + I ≠ 0) :
    (1 - (z - I) / (z + I)) * z = (1 + (z - I) / (z + I)) * I := by
  field_simp
  ring

-- A uniform separation for both columns yields a closed constraint on
-- the disk orbit. It fails at the Cayley image of the real number t.
lemma no_limit {Γ : Set Mat} (hdet : ∀ A ∈ Γ, A.det = 1) {t δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ A ∈ Γ, ∀ j : Fin 2, (δ * A 1 j)^2 ≤ (A 0 j - t * A 1 j)^2) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ∉ limitSet Γ := by
  let w : ℂ := ((t : ℂ) - I) / (t + I)
  let C := {y : ℂ | ‖1 - y‖ * δ ≤ ‖(1 + y) * I - (1 - y) * (t : ℂ)‖}
  have hC : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have hc : diskImage '' Γ ⊆ C := by
    rintro _ ⟨A,ha,rfl⟩
    have d := hdet A ha
    rw [Matrix.det_fin_two] at d
    obtain ⟨he,hz⟩ := plane_sep _ _ _ _ _ _ d (gap A ha 0) (gap A ha 1)
    let z : ℂ := ((A 0 0 : ℂ)*I + A 0 1) / (A 1 0 * I + A 1 1)
    have h : (1 - diskImage A) * z = (1 + diskImage A) * I := cay_rel z hz
    change ‖1 - diskImage A‖ * δ ≤ ‖(1 + diskImage A) * I - (1 - diskImage A) * (t : ℂ)‖
    rw [← h, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  refine ⟨w, cay_norm t, fun hw => ?_⟩
  have h := closure_minimal hc hC hw.2
  change ‖1 - w‖ * δ ≤ ‖(1 + w) * I - (1 - w) * (t : ℂ)‖ at h
  have he : (1 - w) * (t : ℂ) = (1 + w) * I := cay_rel _ (plusI_ne t)
  rw [← he, sub_self, norm_zero] at h
  have hne : 1 - w ≠ 0 := by
    intro e
    rw [(sub_eq_zero.mp e).symm] at he
    have hh := congrArg Complex.im he
    norm_num at hh
  exact (not_lt_of_ge h) (mul_pos (norm_pos_iff.mpr hne) hδ)

-- The sum of entries bounds word length, so bounded sets of these
-- matrices, even after the two rotations, are finite.
lemma block_grow {M : Fin 6 → Mat}
    (h : ∀ i, 1 ≤ M i 0 0 ∧ 1 ≤ M i 1 1 ∧ 0 ≤ M i 0 1 ∧
      0 ≤ M i 1 0 ∧ 1 ≤ M i 0 1 + M i 1 0) (w : List (Fin 6)) :
    let A := (w.map M).prod
    1 ≤ A 0 0 ∧ 1 ≤ A 1 1 ∧ 0 ≤ A 0 1 ∧ 0 ≤ A 1 0 ∧
    (w.length : ℝ) ≤ A 0 0 + A 0 1 + A 1 0 + A 1 1 := by
  induction w with
  | nil => simp
  | cons k w ih =>
    obtain ⟨ha,hd,hb,hc,hn⟩ := ih
    obtain ⟨he,hh,hf,hg,hs⟩ := h k
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma turn_sum (A : Mat) (r : Fin 4) (s : Fin 2) :
    let J : Mat := !![0,-1;1,0]
    let D := J ^ s.val * A * J ^ r.val
    |D 0 0| + |D 0 1| + |D 1 0| + |D 1 1| =
    |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1| := by
  fin_cases s <;> fin_cases r <;>
    norm_num [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

lemma discrete_words {M : Fin 6 → Mat}
    (h : ∀ i, 1 ≤ M i 0 0 ∧ 1 ≤ M i 1 1 ∧ 0 ≤ M i 0 1 ∧
      0 ≤ M i 1 0 ∧ 1 ≤ M i 0 1 + M i 1 0) {Γ : Set Mat}
    (hw : ∀ A ∈ Γ, ∃ (w : List (Fin 6)) (r : Fin 4) (s : Fin 2),
      A = (!![0,-1;1,0] : Mat) ^ s.val * (w.map M).prod * (!![0,-1;1,0] : Mat) ^ r.val) :
    IsDiscrete Γ := by
  let L : Mat → ℝ := fun A => |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|
  have hL : Continuous L := by unfold L; fun_prop
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro A hA
  obtain ⟨n, hn⟩ := exists_nat_gt (L A)
  let U := {B : Mat | L B < n}
  have hU : IsOpen U := isOpen_lt hL continuous_const
  have hfin : (U ∩ Γ).Finite := by
    let J : Mat := !![0,-1;1,0]
    let f := fun (r : Fin 4) (s : Fin 2) (w : List (Fin 6)) =>
      J ^ s.val * (w.map M).prod * J ^ r.val
    have hh : (⋃ r, ⋃ s, f r s '' {w : List (Fin 6) | w.length ≤ n}).Finite :=
      Set.finite_iUnion fun r => Set.finite_iUnion fun s =>
        (List.finite_length_le (Fin 6) n).image (f r s)
    apply hh.subset
    rintro B ⟨hb,hg⟩
    obtain ⟨w,r,s,rfl⟩ := hw B hg
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨s,w,?_,rfl⟩⟩
    change L (f r s w) < (n : ℝ) at hb
    have he : L (f r s w) = L (w.map M).prod := turn_sum _ r s
    rw [he] at hb
    obtain ⟨ha,hd,hb',hc,hw'⟩ := block_grow h w
    unfold L at hb
    rw [abs_of_nonneg (zero_le_one.trans ha), abs_of_nonneg hb', abs_of_nonneg hc,
      abs_of_nonneg (zero_le_one.trans hd)] at hb
    exact_mod_cast (hw'.trans hb.le)
  obtain ⟨V,hV,hVA⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hfin.isDiscrete A ⟨hn,hA⟩
  exact ⟨V ∩ U, hV.inter hU, by rw [Set.inter_assoc]; exact hVA⟩

lemma l_bounds : 17/10 < 2 * Real.cos (Real.pi / 7) ∧ 2 * Real.cos (Real.pi / 7) < 2 := by
  have hp := Real.pi_pos
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi/7) (y := Real.pi/6)
    (by linarith) (by linarith) (by linarith)
  have g := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi/7)
    (by linarith) (by linarith) (by linarith)
  rw [Real.cos_pi_div_six] at h
  rw [Real.cos_zero] at g
  constructor
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]
  · linarith

lemma hept_relation :
    let l := 2 * Real.cos (Real.pi / 7)
    let b := l^2 - 1
    b*b - l*b = 1 := by
  let a := Real.pi / 7
  have e : 2 * Real.cos (2*a) ^ 2 - 1 = -(4 * Real.cos a ^ 3 - 3 * Real.cos a) := by
    rw [← Real.cos_two_mul, ← Real.cos_three_mul, show 2*(2*a) = Real.pi - 3*a by
      unfold a; ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at e
  change ( (2 * Real.cos a)^2 - 1) * ((2 * Real.cos a)^2 - 1) -
    2 * Real.cos a * ((2 * Real.cos a)^2 - 1) = 1
  apply mul_left_cancel₀ (show 2 * Real.cos a + 2 ≠ 0 from by
    have h : 17/10 < 2 * Real.cos a := l_bounds.1
    linarith)
  linear_combination 4 * Real.cos a * e

set_option maxHeartbeats 1000000 in
lemma block_disjoint (l b : ℝ) (hl : 17/10 < l) (hu : l < 2) (hb : b = l^2 - 1)
    (he : b*b - l*b = 1) :
  let M : Fin 6 → Mat := ![!![1,l;0,1], !![l,b;1,l], !![b,b;l,b],
    !![b,l;b,b], !![l,1;b,l], !![1,0;l,1]]
  ∀ i k, i ≠ k →
    (M i 1 1 * M k 0 0 ≤ M i 0 1 * M k 1 0 ∧
     M i 1 1 * M k 0 1 ≤ M i 0 1 * M k 1 1) ∨
    (M i 0 0 * M k 1 0 ≤ M i 1 0 * M k 0 0 ∧
     M i 0 0 * M k 1 1 ≤ M i 1 0 * M k 0 1) := by
  have hbl : l < b := by nlinarith
  have h₁ : 0 < b*l := by nlinarith
  have h₂ : b ≤ b*l := by nlinarith
  have h₃ : l*l ≤ b*l := by nlinarith
  have h₄ : 1 ≤ l*l := by nlinarith
  intro M i k hi
  fin_cases i <;> fin_cases k <;> first | exact False.elim (hi rfl) | skip
  all_goals
    first
    | (left; constructor <;> norm_num [M] <;> linarith)
    | (right; constructor <;> norm_num [M] <;> linarith)

lemma word_pos {M : Fin 6 → Mat}
    (h : ∀ i, 1 ≤ M i 0 0 ∧ 1 ≤ M i 1 1 ∧ 0 ≤ M i 0 1 ∧
      0 ≤ M i 1 0 ∧ 1 ≤ M i 0 1 + M i 1 0) (w : List (Fin 6)) (j : Fin 2) :
    0 ≤ (w.map M).prod 0 j ∧ 0 ≤ (w.map M).prod 1 j := by
  obtain ⟨ha,hd,hb,hc,_⟩ := block_grow h w
  fin_cases j
  · exact ⟨zero_le_one.trans ha,hc⟩
  · exact ⟨hb,zero_le_one.trans hd⟩

-- Every prefix has an open interval of positive slopes forcing that prefix.
-- Pull a column back by the intended first block. Its two entries are
-- positive, which rules out every competing block by block_disjoint.
set_option maxHeartbeats 700000 in
lemma forcing_interval {M : Fin 6 → Mat}
    (h : ∀ i, 1 ≤ M i 0 0 ∧ 1 ≤ M i 1 1 ∧ 0 ≤ M i 0 1 ∧
      0 ≤ M i 1 0 ∧ 1 ≤ M i 0 1 + M i 1 0)
    (hdet : ∀ i, M i 0 0 * M i 1 1 - M i 0 1 * M i 1 0 = 1)
    (hd : ∀ i k, i ≠ k →
      (M i 1 1 * M k 0 0 ≤ M i 0 1 * M k 1 0 ∧
       M i 1 1 * M k 0 1 ≤ M i 0 1 * M k 1 1) ∨
      (M i 0 0 * M k 1 0 ≤ M i 1 0 * M k 0 0 ∧
       M i 0 0 * M k 1 1 ≤ M i 1 0 * M k 0 1)) (u : List (Fin 6)) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ ∀ (w : List (Fin 6)) (j : Fin 2),
      let A := (w.map M).prod
      p * A 1 j < A 0 j → A 0 j < q * A 1 j → ∃ v, w = u ++ v := by
  induction u with
  | nil =>
    exact ⟨1,2,by norm_num,by norm_num,fun w _ _ _ => ⟨w,rfl⟩⟩
  | cons i u ih =>
    obtain ⟨p,q,hp,hq,hf⟩ := ih
    obtain ⟨ha,hb,hc,hd',_⟩ := h i
    let f := fun x : ℝ => (M i 0 0 * x + M i 0 1) / (M i 1 0 * x + M i 1 1)
    have pos : ∀ x : ℝ, 0 < x → 0 < M i 1 0 * x + M i 1 1 :=
      fun x hx => add_pos_of_nonneg_of_pos (mul_nonneg hd' hx.le) (lt_of_lt_of_le zero_lt_one hb)
    have hfp : 0 < f p := div_pos
      (add_pos_of_pos_of_nonneg (mul_pos (lt_of_lt_of_le zero_lt_one ha) hp) hc) (pos p hp)
    have hff : f p < f q := by
      unfold f
      rw [div_lt_div_iff₀ (pos p hp) (pos q (hp.trans hq))]
      linarith only [congrArg (fun z => z * (q - p)) (hdet i), hq]
    refine ⟨f p,f q,hfp,hff,?_⟩
    rintro (_|⟨k,w⟩) j
    · fin_cases j <;> norm_num
      intros
      linarith
    let A := (w.map M).prod
    let X := (M k * A) 0 j
    let Y := (M k * A) 1 j
    let x := M i 1 1 * X - M i 0 1 * Y
    let y := M i 0 0 * Y - M i 1 0 * X
    change f p * Y < X → X < f q * Y → _
    intro hlo hhi
    unfold f at hlo hhi
    rw [div_mul_eq_mul_div, div_lt_iff₀ (pos p hp)] at hlo
    rw [div_mul_eq_mul_div, lt_div_iff₀ (pos q (hp.trans hq))] at hhi
    have hx : p * y < x := by unfold x y; linarith only [hlo]
    have hy : x < q * y := by unfold x y; linarith only [hhi]
    have hy' : 0 < y := pos_of_mul_pos_right
      (show 0 < (q - p)*y by linarith only [hx,hy]) (sub_nonneg.mpr hq.le)
    have hx' := (mul_pos hp hy').trans hx
    have eq : i = k := by
      by_contra ne
      obtain ⟨h₀,h₁⟩ := word_pos h w j
      change 0 ≤ A 0 j at h₀
      change 0 ≤ A 1 j at h₁
      rcases hd i k ne with ⟨hr,hs⟩|⟨hr,hs⟩
      · simp only [x,X,Y,Matrix.mul_apply,Fin.sum_univ_two] at hx'
        linarith only [hx', mul_le_mul_of_nonneg_right hr h₀, mul_le_mul_of_nonneg_right hs h₁]
      · simp only [y,X,Y,Matrix.mul_apply,Fin.sum_univ_two] at hy'
        linarith only [hy', mul_le_mul_of_nonneg_right hr h₀, mul_le_mul_of_nonneg_right hs h₁]
    have ex : x = A 0 j := by
      simp only [x,X,Y,← eq,Matrix.mul_apply,Fin.sum_univ_two]
      linear_combination A 0 j * hdet i
    have ey : y = A 1 j := by
      simp only [y,X,Y,← eq,Matrix.mul_apply,Fin.sum_univ_two]
      linear_combination A 1 j * hdet i
    rw [ex,ey] at hx hy
    obtain ⟨v,hv⟩ := hf w j hx hy
    exact ⟨v,by simp [eq,hv]⟩

lemma avoid_gap {p q x y : ℝ} (hq : p < q) (hy : 0 ≤ y)
    (ha : p * y < x → x < q * y → False) :
    ((q - p)/2 * y)^2 ≤ (x - (p + q)/2 * y)^2 := by
  have hn : 0 ≤ (q - p)/2 * y := by positivity
  by_cases hh : p * y < x
  · exact pow_le_pow_left₀ hn (by linarith only [le_of_not_gt (ha hh)]) 2
  · rw [← neg_sq (x - (p + q)/2 * y)]
    exact pow_le_pow_left₀ hn (by linarith only [le_of_not_gt hh]) 2

lemma no_initial {M : Fin 6 → Mat}
    (h : ∀ i, 1 ≤ M i 0 0 ∧ 1 ≤ M i 1 1 ∧ 0 ≤ M i 0 1 ∧
      0 ≤ M i 1 0 ∧ 1 ≤ M i 0 1 + M i 1 0)
    {u : List (Fin 6)} {p q : ℝ} (hp : 0 < p) (hq : p < q)
    (hf : ∀ (w : List (Fin 6)) (j : Fin 2),
      let A := (w.map M).prod
      p * A 1 j < A 0 j → A 0 j < q * A 1 j → ∃ v, w = u ++ v)
    (w : List (Fin 6)) (s : Fin 2) (hn : s = 0 → ∀ v, w ≠ u ++ v) (j : Fin 2) :
    let A := (!![0,-1;1,0] : Mat) ^ s.val * (w.map M).prod
    ((q - p)/2 * A 1 j)^2 ≤ (A 0 j - (p + q)/2 * A 1 j)^2 := by
  obtain ⟨hx,hy⟩ := word_pos h w j
  fin_cases s
  · simp only [pow_zero, one_mul]
    apply avoid_gap hq hy
    intro h₁ h₂
    obtain ⟨v,hv⟩ := hf w j h₁ h₂
    exact hn rfl v hv
  · norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    apply avoid_gap hq hx
    intro h₁ _
    exact not_lt_of_ge ((neg_nonpos.mpr hy).trans (mul_nonneg hp.le hx)) h₁

lemma turn_gap {δ t : ℝ} (A : Mat) (h : ∀ j, (δ * A 1 j)^2 ≤ (A 0 j - t * A 1 j)^2)
    (r : Fin 4) (j : Fin 2) :
    let D := A * (!![0,-1;1,0] : Mat) ^ r.val
    (δ * D 1 j)^2 ≤ (D 0 j - t * D 1 j)^2 := by
  fin_cases r <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    linarith only [h 0, h 1]

theorem main : H1 → H2 → type_of% @OMA.S_mo_295103.main := by
  intro h1 h2
  let l := 2 * Real.cos (Real.pi / 7)
  let b := l^2 - 1
  let M : Fin 6 → Mat := ![!![1,l;0,1], !![l,b;1,l], !![b,b;l,b],
    !![b,l;b,b], !![l,1;b,l], !![1,0;l,1]]
  have hl : 17/10 < l := l_bounds.1
  have hbl : 11*l ≤ 10*b := by unfold b; nlinarith
  have hpos : ∀ i, 1 ≤ M i 0 0 ∧ 1 ≤ M i 1 1 ∧ 0 ≤ M i 0 1 ∧
      0 ≤ M i 1 0 ∧ 1 ≤ M i 0 1 + M i 1 0 := by
    intro i
    fin_cases i <;> norm_num [M] <;> repeat' first | constructor | linarith
  have he : b*b - l*b = 1 := hept_relation
  have hdet : ∀ i, M i 0 0 * M i 1 1 - M i 0 1 * M i 1 0 = 1 := by
    intro i
    have hh : b = l^2 - 1 := rfl
    fin_cases i <;> norm_num [M] <;> linarith only [hh,he]
  obtain ⟨n,hn,P,hP,u,havoid⟩ := h2
  obtain ⟨p,q,hp,hq,hf⟩ := forcing_interval hpos hdet
    (block_disjoint l b hl l_bounds.2 rfl he) u
  obtain ⟨X,τ,hT,hK,hC,S,e,c,hat,hU,hV,hall⟩ := h1 n hn P hP
  have hn' : 0 < (n : ℝ) * l := mul_pos (by exact_mod_cast hn) (by linarith)
  refine ⟨X,τ,hT,hK,hC,S,e,c,hat,?_,infinite_shears hn' hn' hU hV,?_⟩
  · apply discrete_words hpos
    intro A hA
    obtain ⟨w,r,s,he,_⟩ := hall A hA
    exact ⟨w,r,s,he⟩
  · apply no_limit (t := (p+q)/2) (δ := (q-p)/2) (fun A hA => hA.1) (by positivity)
    intro A hA
    obtain ⟨w,r,s,rfl,hr⟩ := hall A hA
    have hnw : s = 0 → ∀ v, w ≠ u ++ v := by
      intro hs v he
      subst w
      exact havoid v r (hr hs)
    exact turn_gap _ (no_initial hpos hp hq hf w s hnw) r

end OMA.R_mo_295103_R1
