import OMAReductions.R_oeis_a085807_R2

/-!
# A085807. Comparing a logarithmic permanent on a mesh

For qtyan0721 with OpenAI Codex (GPT-6). This route concerns the
unit-fixed branch. On the short-motion part, separate geometry along
the path from a weighted rearrangement of distances. The supporting
function needs no differentiable choice of scaling, and the error
is charged in the mean over the mesh. The support and crossing
arguments are adapted from our Transit working notes.
-/
namespace OMA.R_oeis_a085807_R2_H1_R3
open Finset OMA.S_oeis_a085807
variable {n : ℕ}

lemma rows_total (A : Fin n → Fin n → ℝ) (r : ∀ i, ∑ j, A i j = (n:ℝ)) :
    ∑ i, ∑ j, A i j = (n:ℝ)^2 := by simp [r,pow_two]

lemma line (B : Fin n → Fin n → ℝ) (hnn : ∀ i j, 0 ≤ B i j)
    (x v : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 < v i)
    (r : ∀ i, ∑ j, x i * x j * B i j = (n:ℝ))
    (c : ∀ j, ∑ i, x i * x j * B i j = (n:ℝ)) :
    (n:ℝ)^2 - n * Real.log ((∏ i, x i)^2 / (∏ i, v i)^2) ≤
      ∑ i, ∑ j, v i * v j * B i j := by
  let S := fun i j => x i * x j * B i j
  let a := fun i => Real.log (v i) - Real.log (x i)
  have h (i j) : S i j + a i * S i j + a j * S i j ≤ v i * v j * B i j := by
    have p := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hv i) (hv j)) (mul_pos (hx i) (hx j)))
    rw [Real.log_div (mul_pos (hv i) (hv j)).ne' (mul_pos (hx i) (hx j)).ne',
      Real.log_mul (hv i).ne' (hv j).ne', Real.log_mul (hx i).ne' (hx j).ne'] at p
    have l : 1 + a i + a j ≤ v i * v j / (x i * x j) := by dsimp [a]; linarith
    have m := mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos (hx i) (hx j))).mp l)
      (hnn i j)
    dsimp only [S]
    linarith only [m]
  have m1 : ∑ i, ∑ j, a i * S i j = (∑ i, a i)*n := by
    simp_rw [← mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (r i)
  have m2 : ∑ i, ∑ j, a j * S i j = (∑ j, a j)*n := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => congrArg (a j * ·) (c j)
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [sum_add_distrib] at total
  rw [m1,m2,rows_total S r] at total
  have px : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have pv : 0 < ∏ i, v i := prod_pos fun i _ => hv i
  rw [Real.log_div (pow_pos px 2).ne' (pow_pos pv 2).ne',Real.log_pow,Real.log_pow,
    Real.log_prod (fun i _ => (hx i).ne'),Real.log_prod (fun i _ => (hv i).ne')]
  simp only [a,sum_sub_distrib] at total
  push_cast
  linarith

open Set in
theorem continuousEnvelope (G a : ℝ → ℝ)
    (g : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, G v - G u ≤ a u * (v-u)) :
    ContinuousOn G (Set.Icc 0 1) := by
  let K : ℝ := |a 0| + |a 1|
  have ka : 0 ≤ K := by dsimp [K]; positivity
  have anti : AntitoneOn a (Set.Icc 0 1) := by
    intro u hu v hv huv
    rcases huv.eq_or_lt with e|l
    · exact le_of_eq (congrArg a e.symm)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr l)
    linarith only [g u hu v hv,g v hv u hu]
  have bound (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      G v - G u ≤ K * |v-u| := by
    have b : |a u| ≤ K := by
      have lo := anti hu (right_mem_Icc.mpr zero_le_one) hu.2
      have hi := anti (left_mem_Icc.mpr zero_le_one) hu hu.1
      unfold K
      exact abs_le.mpr ⟨by linarith [neg_le_abs (a 1),abs_nonneg (a 0)],
        by linarith [le_abs_self (a 0),abs_nonneg (a 1)]⟩
    exact (g u hu v hv).trans ((le_abs_self _).trans (by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right b (abs_nonneg _)))
  apply LipschitzOnWith.continuousOn (K := ⟨K,ka⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  refine abs_le.mpr ⟨?_,bound y x hy hx⟩
  have t := bound x y hx hy
  rw [abs_sub_comm] at t
  change -(K * |x-y|) ≤ G x-G y
  linarith only [t]
open Filter Set Topology in

theorem crossing (F G : ℝ → ℝ) (c : ℝ)
    (hc : ContinuousOn G (Icc 0 1))
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∃ d a : ℝ, HasDerivAt F d x ∧
      (∀ y ∈ Icc (0:ℝ) 1, G y - G x ≤ a * (y-x)) ∧ a - c ≤ d) :
    G 1 - G 0 - c ≤ F 1 - F 0 := by
  have cf : ContinuousOn F (Icc 0 1) := by
    intro x hx
    obtain ⟨d,a,hd,_⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  by_contra! bad
  obtain ⟨b,bc,be⟩ := exists_between
    (show c < G 1-G 0-(F 1-F 0) by linarith)
  let H (t : ℝ) := F t - G t + b*t
  have ch : ContinuousOn H (Icc 0 1) := (cf.sub hc).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) ch
  have lt : x < 1 := by
    refine lt_of_le_of_ne hx.2 fun e => ?_
    have a : H 0 ≤ H x := hm (left_mem_Icc.mpr zero_le_one)
    dsimp only [H] at a
    rw [e] at a
    linarith
  obtain ⟨d,a,hd,g,da⟩ := h x hx
  have z := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have gt : ∀ᶠ y in 𝓝[>] x, a-b < slope F x y :=
    z.eventually (Ioi_mem_nhds (show a-b < d by linarith))
  obtain ⟨y,hy,p⟩ := (gt.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT lt))).exists
  have yy : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans p.1.le,p.2⟩
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr p.1)] at hy
  have aa : H y ≤ H x := hm yy
  dsimp only [H] at aa
  linarith only [aa,hy,g y yy]
lemma tile {F G : ℝ → ℝ} {a b e : ℝ} (hab : a ≤ b)
    (gc : ContinuousOn G (Set.Icc a b))
    (h : ∀ x ∈ Set.Icc a b, ∃ r p : ℝ, HasDerivAt F r x ∧
      (∀ y ∈ Set.Icc a b, G y-G x ≤ p*(y-x)) ∧ p-e ≤ r) :
    G b - G a - (b-a)*e ≤ F b-F a := by
  let g := fun x => a+(b-a)*x
  have gm : Set.MapsTo g (Set.Icc 0 1) (Set.Icc a b) := by
    intro x hx
    dsimp [g]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) hx.1)
    · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hab)]
  have cg : Continuous g := continuous_const.add (continuous_const.mul continuous_id)
  suffices (G ∘ g) 1-(G ∘ g) 0-(b-a)*e ≤ (F ∘ g) 1-(F ∘ g) 0 by simpa [g]
  refine crossing _ _ _ (gc.comp cg.continuousOn gm) ?_
  intro x hx
  obtain ⟨r,p,der,supp,ge⟩ := h _ (gm hx)
  have gd : HasDerivAt g (b-a) x := by
    simpa [g] using (((hasDerivAt_id' x).const_mul (b-a)).const_add a)
  refine ⟨_,p*(b-a),der.comp x gd,?_,?_⟩
  · intro y hy
    have a1 := supp _ (gm hy)
    change G (g y)-G (g x) ≤ _
    unfold g at a1 ⊢
    linarith only [a1]
  · linarith only [mul_le_mul_of_nonneg_right ge (sub_nonneg.mpr hab)]

lemma mesh (F G a : ℝ → ℝ) (e r : ℕ → ℝ) (m : ℕ)
    (h0 : r 0 = 0) (htop : r m = 1) (hr : Monotone r)
    (sg : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, G y - G x ≤ a x*(y-x))
    (step : ∀ i ∈ range m, ∀ x ∈ Set.Icc (r i) (r (i+1)),
       ∃ d, HasDerivAt F d x ∧ a x - e i ≤ d) :
    G 1-G 0-(∑ i ∈ range m, (r (i+1)-r i)*e i) ≤ F 1-F 0 := by
  have cg := continuousEnvelope G a sg
  have block (i : ℕ) (hi : i ∈ range m) :
      G (r (i+1)) - G (r i) - (r (i+1)-r i)*e i ≤ F (r (i+1))-F (r i) := by
    have sub : Set.Icc (r i) (r (i+1)) ⊆ Set.Icc (0:ℝ) 1 := by
      apply Set.Icc_subset_Icc
      · exact h0.symm.le.trans (hr (Nat.zero_le i))
      · exact (hr (show i+1 ≤ m from mem_range.mp hi)).trans htop.le
    refine tile (hr (Nat.le_succ i)) (cg.mono sub) ?_
    intro x hx
    obtain ⟨d,der,ge⟩ := step i hi x hx
    exact ⟨d,a x,der,fun y hy => sg x (sub hx) y (sub hy),ge⟩
  have sm := sum_le_sum block
  rw [sum_sub_distrib,sum_range_sub (fun i => G (r i)),sum_range_sub (fun i => F (r i)),
      htop,h0] at sm
  exact sm

/- A force bound along an arbitrary affine segment. -/
set_option maxHeartbeats 1000000 in
lemma tangent (D V : Fin n → Fin n → ℝ) (hn : 0 < n)
    (z : ℝ → Fin n → ℝ) (ell : ℝ) (hlo : 0 ≤ ell)
    (pos : ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ i j, 0 ≤ D i j + v * V i j)
    (hz : ∀ v ∈ Set.Icc (0:ℝ) 1, (∀ i, 0 < z v i) ∧
      (∀ i, ∑ j, z v i * z v j * (D i j + v*V i j) = n) ∧
      (∀ j, ∑ i, z v i * z v j * (D i j + v*V i j) = n))
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ell * (-Real.log ((∏ i, z v i)^2)) - ell * (-Real.log ((∏ i, z u i)^2)) ≤
      ell*((∑ i, ∑ j, z u i*z u j*V i j)/(n:ℝ))*(v-u) := by
  have h := hz u hu
  have g := hz v hv
  have l := line (fun i j => D i j + v*V i j) (pos v hv) (z v) (z u) g.1 h.1 g.2.1 g.2.2
  rw [Real.log_div (pow_pos (prod_pos (fun i _ => g.1 i)) 2).ne'
    (pow_pos (prod_pos (fun i _ => h.1 i)) 2).ne'] at l
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have r := rows_total (fun i j => z u i*z u j*(D i j+u*V i j)) h.2.1
  have e : ∑ i, ∑ j, z u i*z u j*(D i j+v*V i j) =
      (n:ℝ)^2 + (∑ i, ∑ j, z u i*z u j*V i j)*(v-u) := by
    rw [← r,sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [← mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hlo
  rw [div_mul_eq_mul_div,le_div_iff₀ nn]
  linarith only [l,e]

/-- Finite orders on the residual unit-fixed branch. -/
def H1 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → n < 1400 → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 = 1 →
  ¬ (f (n-1) = n-1 ∧ ∀ d, 1 < d → d < n-1 → f d = n-d) →
  (numDerangements n : ℤ)^(n-1) * (∏ d ∈ Ico 1 n, (f d : ℤ)^(2*(n-d))) < (a n)^(n-1) →
  a n ≤ matrixPerm (toeplitzMatrix n f)

/-- Outer endpoint comparison, in integer arithmetic. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 1400 ≤ n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  411*(n:ℤ)^2 ≤ 2000*∑ i ∈ Ico 1 n, ((f i:ℤ)-i)^2 →
  a n < matrixPerm (toeplitzMatrix n f)

/-- Short motions. A fixed coefficient times the tangent price
minus a local error bounds the logarithmic derivative. -/
def H3 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 1400 ≤ n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  2000*∑ i ∈ Ico 1 n, ((f i:ℤ)-i)^2 < 411*(n:ℤ)^2 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let V (i j : Fin n) := (f (D i j):ℝ)-D i j
  let A (v : ℝ) (i j : Fin n) := (D i j:ℝ)+v*V i j
  let P (v : ℝ) := ∑ σ : Equiv.Perm (Fin n), ∏ i, A v i (σ i)
  let S := ∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2
  0 < P 0 ∧ 0 < P 1 ∧
  ∃ (z : ℝ → Fin n → ℝ) (ell b : ℝ) (e r : ℕ → ℝ) (m : ℕ),
    (∀ v ∈ Set.Icc (0:ℝ) 1, (∀ i, 0 < z v i) ∧
      (∀ i, ∑ j, z v i*z v j*A v i j = n) ∧ (∀ j, ∑ i, z v i*z v j*A v i j = n)) ∧
    0 ≤ ell ∧ 0 ≤ b ∧ (∀ i, b ≤ z 1 i) ∧
    r 0 = 0 ∧ r m = 1 ∧ Monotone r ∧
    (∑ i ∈ range m, (r (i+1)-r i)*e i) ≤ ell*(b^2*S/n) ∧
    ∀ i ∈ range m, ∀ v ∈ Set.Icc (r i) (r (i+1)),
      ∃ d, HasDerivAt (fun x => Real.log (P x)) d v ∧
        ell*((∑ i, ∑ j, z v i*z v j*V i j)/n) - e i ≤ d

/-- Weighted distance rearrangement. Only a quadratic cost is involved. -/
def H4 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 1400 ≤ n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  ∀ (u : Fin n → ℝ) (b : ℝ), 0 ≤ b → (∀ i, b ≤ u i) →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  ∃ σ : Equiv.Perm (Fin n),
    (∑ i, ∑ j, u (σ i)*u (σ j)*D i j) + b^2*(∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2) ≤
    ∑ i, ∑ j, u i*u j*f (D i j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085807_R2.H1 := by
  intro small outer fieldBound rank n f hn hz hf h1 h2 h3
  rcases lt_or_ge n 1400 with a1|a1
  · exact small n f hn a1 hz hf h1 h2 h3
  rcases lt_or_ge (2000*∑ i ∈ Ico 1 n, ((f i:ℤ)-i)^2) (411*(n:ℤ)^2) with q|q
  case inr => exact (outer n f a1 hz hf q).le
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let V (i j : Fin n) := (f (D i j):ℝ)-D i j
  let A (v : ℝ) (i j : Fin n) := (D i j:ℝ)+v*V i j
  let P (v : ℝ) := ∑ σ : Equiv.Perm (Fin n), ∏ i, A v i (σ i)
  let S := ∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2
  obtain ⟨p0,p1,z,ell,b,e,r,m,zc,el,b0,low,zero,top,mono,price,steps⟩ :=
    fieldBound n f a1 hz hf q
  let G := fun u => ell * (-Real.log ((∏ i, z u i)^2))
  let slopeAt := fun u => ell*((∑ i, ∑ j, z u i*z u j*V i j)/(n:ℝ))
  have pos (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (i j : Fin n) : 0 ≤ A u i j := by
    dsimp only [A,V]
    linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (Nat.cast_nonneg (α:=ℝ) (D i j)),
      mul_nonneg hu.1 (Nat.cast_nonneg (α:=ℝ) (f (D i j)))]
  have env := tangent (fun i j => (D i j:ℝ)) V (by omega) z ell el pos zc
  have bound := mesh (fun x => Real.log (P x)) G slopeAt e r m zero top mono env steps
  have c0 := zc 0 (Set.left_mem_Icc.mpr zero_le_one)
  have c1 := zc 1 (Set.right_mem_Icc.mpr zero_le_one)
  obtain ⟨σ,w⟩ := rank n f a1 hz hf (z 1) b b0 low
  have base := line (A 0) (pos _ (Set.left_mem_Icc.mpr zero_le_one))
    (z 0) (fun i => z 1 (σ i)) c0.1 (fun i => c1.1 (σ i)) c0.2.1 c0.2.2
  rw [Equiv.prod_comp σ (z 1), Real.log_div
    (pow_pos (prod_pos (fun i _ => c0.1 i)) 2).ne'
    (pow_pos (prod_pos (fun i _ => c1.1 i)) 2).ne'] at base
  have aa : ∀ i j, A 0 i j = (D i j:ℝ) := by simp [A]
  have bb : ∀ i j, A 1 i j = (f (D i j):ℝ) := by intros; dsimp only [A,V]; ring
  have endsum := rows_total (fun i j => z 1 i*z 1 j*A 1 i j) c1.2.1
  simp only [aa] at base
  simp only [bb] at endsum
  change (∑ i, ∑ j, z 1 (σ i) * z 1 (σ j) * (D i j:ℝ)) + b^2*S ≤
    ∑ i, ∑ j, z 1 i*z 1 j*(f (D i j):ℝ) at w
  have val : b^2*S/n ≤ -Real.log ((∏ i, z 1 i)^2) - -Real.log ((∏ i, z 0 i)^2) := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n)).mpr
    linarith only [base,endsum,w]
  have le : Real.log (P 0) ≤ Real.log (P 1) := by
    dsimp only [G] at bound
    change (∑ i ∈ range m, (r (i+1)-r i)*e i) ≤ ell*(b^2*S/n) at price
    linarith only [bound,price,mul_le_mul_of_nonneg_left val el]
  have ord := (Real.log_le_log_iff (show 0 < P 0 from p0) (show 0 < P 1 from p1)).mp le
  have zeroP : P 0 = (a n : ℝ) := by
    simp only [P,aa,D,a,matrixPerm,toeplitzMatrix,id_eq,Int.cast_sum,Int.cast_prod,Int.cast_natCast]
  have oneP : P 1 = (matrixPerm (toeplitzMatrix n f) : ℝ) := by
    simp only [P,bb,D,matrixPerm,toeplitzMatrix,Int.cast_sum,Int.cast_prod,Int.cast_natCast]
  rw [zeroP,oneP] at ord
  exact_mod_cast ord

end OMA.R_oeis_a085807_R2_H1_R3
