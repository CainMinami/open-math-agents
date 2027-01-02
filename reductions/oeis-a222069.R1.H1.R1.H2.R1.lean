import OMAReductions.R_oeis_a222069_R1_H1_R1

-- Reduction oeis-a222069.R1.H1.R1.H2.R1 of step oeis-a222069.R1.H1.R1.H2
-- Credit: @flash631
-- Source: https://oeis.org/A222069
-- Related finite replacement criterion, consulted via the LTS Wiki:
-- Credit: @Eloitor
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec5adda08518f8b8db0fc828f162b77401321965/reductions/wp-sphere-packing.R1.H2.R2.lean
-- Background on finite replacements: https://arxiv.org/abs/math/9511225

/-!
# Reducing the grid bound to a D₅ neighbourhood test

H1 is local. It supplies nine sites and four disjoint pairs in one ball.
H2 rules out a specified finite obstruction at each integer scale.

After translating and rescaling the mesh, every coordinate is odd.
The ball boundaries then miss the reference lattice. Two sites at
squared distance at least four have at most five common neighbours.
The four pairs force at least thirteen newcomers in a deficient set.
A degree count using triangles excludes thirteen as well.

The padded reference box supplies the density constant. Its boundary
cost tends to zero as the side of the inner box grows.
-/

namespace OMA.R_oeis_a222069_R1_H1_R1_H2_R1

open Finset

/-- Every closed ball of squared radius 2q² around an integer point
contains nine scaled D₅ sites, including four disjoint pairs at
squared distance at least 4q². The witnesses are given before scaling. -/
def H1 : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ x : Fin 5 → ℤ,
    ∃ W : Finset (Fin 5 → ℤ), 9 ≤ W.card ∧
      (∀ z ∈ W, (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (x i - (q:ℤ) * z i)^2 ≤ 2*(q:ℤ)^2) ∧
      ∃ u v : Fin 4 → Fin 5 → ℤ, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ W ∧ v i ∈ W ∧ 4 ≤ ∑ j, (u i j - v i j)^2

/-- No minimal deficient set in the padded odd grid. Here N x lists
the lattice sites that must be removed to insert x. All quantifiers
after the scale k can be restricted to the two displayed boxes. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let q := 8 * (k : ℤ)
  let X := Fintype.piFinset (fun _ : Fin 5 => Icc (2*q-1) (2*q*((k:ℤ)+1)-1))
  let G := X.filter fun x => ∀ i, ¬(2:ℤ) ∣ x i
  let P (A : Finset (Fin 5 → ℤ)) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    2*q^2 ≤ ∑ i, (x i - y i)^2
  let T := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*((k:ℤ)+2)-1))
  let B := T.filter fun z => (2:ℤ) ∣ ∑ i, z i
  let N (x : Fin 5 → ℤ) := B.filter fun z => ∑ i, (x i-q*z i)^2 < 2*q^2
  ∀ A ∈ G.powerset, P A → 14 ≤ A.card →
    (∀ x ∈ A, 9 ≤ (N x).card) →
    (A.biUnion N).card + 1 = A.card →
    (∀ S ⊂ A, S.card ≤ (S.biUnion N).card) →
    (∀ x ∈ A, (A.erase x).biUnion N = A.biUnion N) →
    (∀ S ⊂ A, S.Nonempty → ∃ z ∈ S.biUnion N, z ∈ (A \ S).biUnion N) →
    (∀ z ∈ A.biUnion N, ∀ w ∈ A.biUnion N, 4 ≤ ∑ i, (z i - w i)^2 →
      (A.filter fun x => z ∈ N x ∧ w ∈ N x).card ≤ 5) →
    (∃ z ∈ A.biUnion N, 10 ≤ (A.filter fun x => z ∈ N x).card) → False

namespace FiveMesh

open Finset Filter
open scoped Topology

/-- Choose k = n + 3. The ratio between the padded and unpadded sides is 1 + 5/n. -/
lemma meshScale (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, 4 ≤ k ∧
      (16:ℝ) * ((k:ℝ)+2)^5 ≤ (Real.sqrt 2/16+δ)*(2*Real.sqrt 2*((k:ℝ)-3))^5 := by
  have p : Tendsto (fun n : ℕ => 1 + 5/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (5:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have t : Tendsto (fun n : ℕ => Real.sqrt 2/16 * (1+5/(n:ℝ))^5)
      atTop (𝓝 (Real.sqrt 2/16)) := by
    simpa using (p.pow 5).const_mul (Real.sqrt 2/16)
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (t.eventually (gt_mem_nhds (lt_add_of_pos_right (Real.sqrt 2/16) hδ)))).exists
  have h : Real.sqrt 2/16 * (1+5/(n:ℝ))^5 < Real.sqrt 2/16+δ := hn'
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have coeff : Real.sqrt 2/16 * (2*Real.sqrt 2)^5 = 16 := by
    rw [show (2*Real.sqrt 2)^5 = ((2*Real.sqrt 2)^2)^2 * (2*Real.sqrt 2) by ring,
      mul_pow (2:ℝ) (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num)]
    linear_combination 8 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨n+3, by omega, ?_⟩
  push_cast
  rw [add_sub_cancel_right]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.le
    (show 0 ≤ (2*Real.sqrt 2*(n:ℝ))^5 by positivity))
  rw [mul_pow (2*Real.sqrt 2) (n:ℝ), mul_mul_mul_comm, coeff, ← mul_pow,
    add_mul, one_mul, div_mul_cancel₀ _ np.ne']
  exact le_of_eq (by ring)

/-- The smallest possible scale after compensating for the separation loss,
rounded upwards, still fits into the available interval. -/
lemma meshSpacing (k : ℕ) (hk : 4 ≤ k) :
    ∃ m : ℕ, 6 ≤ m ∧ 2*Real.sqrt 2*k+5 ≤ (m:ℝ) ∧
      (m:ℝ)*(2*Real.sqrt 2*((k:ℝ)-3)) ≤ 8*(k:ℝ)^2 := by
  have kb : (4:ℝ) ≤ k := by exact_mod_cast hk
  have s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have lb : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 ≤ 2 := by nlinarith
  let m := ⌈2*Real.sqrt 2*(k:ℝ)⌉₊ + 5
  have low : 2*Real.sqrt 2*k+5 ≤ (m:ℝ) := by
    dsimp [m]
    push_cast
    exact add_le_add_left (Nat.le_ceil _) _
  have high : (m:ℝ) ≤ 2*Real.sqrt 2*k+6 := by
    dsimp [m]
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*Real.sqrt 2*(k:ℝ) by positivity)]
  have small : (6:ℝ) ≤ m := by nlinarith
  refine ⟨m, by exact_mod_cast small, low, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right high
    (mul_nonneg (by positivity) (by linarith only [kb])))
  have rem : 12*Real.sqrt 2*((k:ℝ)-3) ≤ 24*((k:ℝ)-3) :=
    mul_le_mul_of_nonneg_right (by linarith only [ub]) (by linarith only [kb])
  rw [add_mul, show 2*Real.sqrt 2*(k:ℝ)*(2*Real.sqrt 2*((k:ℝ)-3)) =
    8*(k:ℝ)*((k:ℝ)-3) by linear_combination 4*(k:ℝ)*((k:ℝ)-3)*s]
  linarith only [rem]

lemma mesh (δ : ℝ) (hδ : 0 < δ) :
  ∃ (k : ℕ), 4 ≤ k ∧ ∃ L : ℝ, 0 < L ∧ ∃ m : ℕ, 6 ≤ m ∧
  let q := 8 * (k : ℤ)
  let X := Fintype.piFinset (fun _ : Fin 5 => Icc (2*q-1) (2*q*((k:ℤ)+1)-1))
  let G := X.filter fun x => ∀ i, ¬(2:ℤ) ∣ x i
  let P (A : Finset (Fin 5 → ℤ)) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    2*q^2 ≤ ∑ i, (x i - y i)^2
  (16:ℝ)*((k:ℝ)+2)^5 ≤ (Real.sqrt 2 / 16 + δ)*L^5 ∧
  ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
      (∀ y ∈ F, ∀ i, y i ∈ Set.Icc 0 L ∧ ∃ z : ℤ, y i = z / (m : ℝ)) →
      (∀ y ∈ F, ∀ w ∈ F, y ≠ w → 2 - 10 / (m : ℝ) ≤ dist y w) →
      ∃ A : Finset (Fin 5 → ℤ), A ⊆ G ∧ P A ∧ A.card = F.card := by
  classical
  obtain ⟨k,hk,hsize⟩ := meshScale δ hδ
  obtain ⟨m,hm,low,high⟩ := meshSpacing k hk
  let L := 2*Real.sqrt 2*((k:ℝ)-3)
  have lp : 0 < L :=
    mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast (show 3 < k by omega)))
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨k,hk,L,lp,m,hm,?_⟩
  intro q X G P
  refine ⟨hsize,?_⟩
  intro F box sep
  let f (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) := 2*⌊(m:ℝ)*y i⌋ + 2*q - 1
  have coord (y) (hy : y ∈ F) (i) :
      (f y i:ℝ) = 2*((m:ℝ)*y i) + 2*(q:ℝ) - 1 := by
    obtain ⟨z,hz⟩ := (box y hy i).2
    have eq : (m:ℝ)*y i = z := by rw [hz,mul_div_cancel₀ _ mp.ne']
    dsimp [f]
    rw [eq, Int.floor_intCast]
    push_cast
    rfl
  have gap (y) (hy : y ∈ F) (w) (hw : w ∈ F) (ne : y ≠ w) :
      2*q^2 ≤ ∑ i, (f y i-f w i)^2 := by
    have h : 8*Real.sqrt 2*k ≤ 2*(m:ℝ)*dist y w := by
      have d := mul_le_mul_of_nonneg_left (sep y hy w hw ne) mp.le
      rw [mul_sub, mul_div_cancel₀ _ mp.ne'] at d
      linarith only [d,low]
    have dd : ∑ i, (y i-w i)^2 = dist y w ^2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      refine sum_congr rfl fun i _ => ?_
      rw [Real.dist_eq,sq_abs]
    suffices hs : 2*(q:ℝ)^2 ≤ ∑ i, ((f y i:ℝ)-(f w i:ℝ))^2 by exact_mod_cast hs
    calc
      2*(q:ℝ)^2 = (8*Real.sqrt 2*k)^2 := by
        dsimp [q]
        push_cast
        rw [mul_pow (8*Real.sqrt 2), mul_pow (8:ℝ) (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
        ring
      _ ≤ (2*(m:ℝ)*dist y w)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = _ := by
        rw [mul_pow (2*(m:ℝ)), ← dd, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [coord y hy, coord w hw]
        ring
  refine ⟨F.image f,?_,?_,card_image_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_,?_⟩
    · have lo := mul_nonneg mp.le (box y hy i).1.1
      have hi := (mul_le_mul_of_nonneg_left (box y hy i).1.2 mp.le).trans high
      constructor
      · suffices h : 2*(q:ℝ)-1 ≤ (f y i:ℝ) by exact_mod_cast h
        linarith only [coord y hy i,lo]
      · suffices h : (f y i:ℝ) ≤ 2*(q:ℝ)*((k:ℝ)+1)-1 by exact_mod_cast h
        rw [coord y hy]
        dsimp [q]
        push_cast
        linarith only [hi]
    · intro i
      dsimp [f]
      omega
  · intro x hx u hu ne
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    exact gap y hy w hw (fun e => ne (congrArg f e))
  · intro y hy w hw eq
    by_contra ne
    have d := gap y hy w hw ne
    rw [eq] at d
    have qpos : 0 < q := by dsimp [q]; omega
    have pos : 0 < 2*q^2 := by positivity
    exact pos.not_ge (by simpa using d)

end FiveMesh

namespace FiveLens

open Finset

/-- A common positive direction and nonpositive pairwise products force
linear independence. Separate the positive and negative coefficients. -/
lemma independent {ι : Type} [Fintype ι] (u : ι → Fin 5 → ℤ) (d : Fin 5 → ℤ)
    (pos : ∀ i, u i ⬝ᵥ d > 0) (pair : ∀ i j, i ≠ j → u i ⬝ᵥ u j ≤ 0) :
    LinearIndependent ℤ u := by
  have vanish (p : ι → ℤ) (hp : ∀ i, 0 ≤ p i)
      (h : ∑ i, p i • u i = 0) (i : ι) : p i = 0 := by
    have hd : (∑ j, p j * (u j ⬝ᵥ d)) = 0 := by
      simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct]
        using congrArg (fun v => v ⬝ᵥ d) h
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp j) (pos j).le)).mp hd i (mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_right (pos i).ne'
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  let p := fun i => max (c i) 0
  let n := fun i => max (-c i) 0
  have hp : ∀ i, 0 ≤ p i := fun _ => le_max_right _ _
  have hn : ∀ i, 0 ≤ n i := fun _ => le_max_right _ _
  have diff (i : ι) : p i - n i = c i := by dsimp [p,n]; omega
  have he : (∑ i, p i • u i) = ∑ i, n i • u i := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp_rw [← sub_smul, diff]
    exact hc
  have cross : (∑ i, p i • u i) ⬝ᵥ (∑ j, n j • u j) ≤ 0 := by
    rw [sum_dotProduct]
    apply sum_nonpos
    intro i _
    rw [dotProduct_sum]
    apply sum_nonpos
    intro j _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      have hz : p i = 0 ∨ n i = 0 := by dsimp [p,n]; omega
      rcases hz with h|h <;> simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos (hp i)
      (mul_nonpos_of_nonneg_of_nonpos (hn j) (pair i j hij))
  rw [← he] at cross
  have zero : (∑ i, p i • u i) = 0 := by
    have eq := le_antisymm cross (sum_nonneg fun i _ => mul_self_nonneg _)
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg ((∑ a, p a • u a) j))).mp eq i (mem_univ i)
    exact mul_self_eq_zero.mp hi
  rw [← diff k, vanish p hp zero k, vanish n hn (he.symm.trans zero) k, sub_zero]

/-- Move each doubled midpoint displacement onto the same affine plane.
The two strict ball inequalities leave enough room for an integer offset. -/
lemma lens (q : ℤ) (hq : 0 < q) (z w : Fin 5 → ℤ)
    (far : 4 ≤ ∑ i, (z i - w i)^2) (A : Finset (Fin 5 → ℤ))
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*q^2 ≤ ∑ i, (x i - y i)^2)
    (left : ∀ x ∈ A, ∑ i, (x i - q*z i)^2 < 2*q^2)
    (right : ∀ x ∈ A, ∑ i, (x i - q*w i)^2 < 2*q^2) :
    A.card ≤ 5 := by
  let d := fun i => q * (z i - w i)
  let D := d ⬝ᵥ d
  let v := fun x : A => fun i => 2*x.val i - q*(z i + w i)
  have hD : 4*q^2 ≤ D := by
    have he : D = q^2 * ∑ i, (z i - w i)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by dsimp [d]; ring
    rw [he, mul_comm 4]
    exact mul_le_mul_of_nonneg_left far (sq_nonneg q)
  have hpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have bound (x : A) : v x ⬝ᵥ v x + 2*|v x ⬝ᵥ d| < 4*q^2 := by
    have l : v x ⬝ᵥ v x - 2*(v x ⬝ᵥ d) + D = 4 * ∑ i, (x.val i - q*z i)^2 := by
      dsimp only [D, dotProduct]
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [v,d]; ring
    have r : v x ⬝ᵥ v x + 2*(v x ⬝ᵥ d) + D = 4 * ∑ i, (x.val i - q*w i)^2 := by
      dsimp only [D, dotProduct]
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [v,d]; ring
    rcases le_total 0 (v x ⬝ᵥ d) with h|h
    · rw [abs_of_nonneg h]
      linarith only [r, hD, right x.val x.property]
    rw [abs_of_nonpos h]
    linarith only [l, hD, left x.val x.property]
  let u := fun x : A => D • v x + (1 - v x ⬝ᵥ d) • d
  have pos (x : A) : u x ⬝ᵥ d > 0 := by
    have h : u x ⬝ᵥ d = D := by
      simp only [u, add_dotProduct, smul_dotProduct, smul_eq_mul, D]
      ring
    rw [h]
    exact hpos
  have pair (x y : A) (hxy : x ≠ y) : u x ⬝ᵥ u y ≤ 0 := by
    have he : v x ⬝ᵥ v x + v y ⬝ᵥ v y - 2*(v x ⬝ᵥ v y) =
        4 * ∑ i, (x.val i - y.val i)^2 := by
      dsimp only [dotProduct]
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp [v]; ring
    have sep' := sep x.val x.property y.val y.property (fun h => hxy (Subtype.ext h))
    have neg : v x ⬝ᵥ v y < -|v x ⬝ᵥ d| := by
      linarith only [he, sep', bound x, bound y, abs_nonneg (v y ⬝ᵥ d)]
    have small : |v y ⬝ᵥ d| ≤ D := by
      have nn : 0 ≤ v y ⬝ᵥ v y := sum_nonneg fun i _ => mul_self_nonneg _
      linarith only [bound y, hD, nn, hpos]
    have strict : D * (v x ⬝ᵥ v y) < (v x ⬝ᵥ d) * (v y ⬝ᵥ d) := by
      have h := neg_le_abs ((v x ⬝ᵥ d) * (v y ⬝ᵥ d))
      rw [abs_mul] at h
      linarith only [h, mul_lt_mul_of_pos_left neg hpos,
        mul_le_mul_of_nonneg_left small (abs_nonneg (v x ⬝ᵥ d))]
    have alg : u x ⬝ᵥ u y = D * (D * (v x ⬝ᵥ v y) - (v x ⬝ᵥ d) * (v y ⬝ᵥ d) + 1) := by
      simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm d (v y), D]
      ring
    rw [alg]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by omega)
  simpa only [Fintype.card_coe, Module.finrank_fin_fun] using
    (independent u d pos pair).fintype_card_le_finrank

end FiveLens

namespace FourCount

open Finset

/-- Four disjoint pairs with at most five common neighbours each force at least
thirteen points on the deficient side. -/
lemma thirteen {α β : Type} [DecidableEq β] (A : Finset α) (N : α → Finset β)
    (eq : (A.biUnion N).card + 1 = A.card)
    (deg : ∀ x ∈ A, 9 ≤ (N x).card)
    (u v : Fin 4 → β) (hu : Function.Injective u) (hv : Function.Injective v)
    (mix : ∀ i j, u i ≠ v j)
    (sub : ∀ i, u i ∈ A.biUnion N ∧ v i ∈ A.biUnion N)
    (common : ∀ i, (A.filter fun x => u i ∈ N x ∧ v i ∈ N x).card ≤ 5) :
    13 ≤ A.card := by
  classical
  let E := univ.image u ∪ univ.image v
  have dj : Disjoint (univ.image u) (univ.image v) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, hj⟩ := mem_image.mp hz'
    exact mix i j hj.symm
  have size : E.card = 8 := by
    unfold E
    rw [card_union_of_disjoint dj, card_image_of_injective _ hu,
      card_image_of_injective _ hv]
    simp
  have inside : E ⊆ A.biUnion N := by
    apply union_subset
    · exact image_subset_iff.mpr fun i _ => (sub i).1
    · exact image_subset_iff.mpr fun i _ => (sub i).2
  let F := fun z : β => A.filter fun x => z ∈ N x
  have pair : ∀ i, (F (u i)).card + (F (v i)).card ≤ A.card + 5 := by
    intro i
    rw [← card_union_add_card_inter]
    refine Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) ?_
    have same : F (u i) ∩ F (v i) = A.filter fun x => u i ∈ N x ∧ v i ∈ N x := by
      ext x
      simp [F, and_assoc, and_left_comm]
    rw [same]
    exact common i
  have upper : ∑ z ∈ E, (F z).card ≤ 4 * (A.card + 5) := by
    unfold E
    rw [sum_union dj, sum_image hu.injOn, sum_image hv.injOn, ← sum_add_distrib]
    exact (sum_le_sum (s := univ) (g := fun _ => A.card + 5)
      (fun i _ => pair i)).trans (by simp)
  have count : ∑ x ∈ A, (E ∩ N x).card = ∑ z ∈ E, (F z).card := by
    calc
      _ = ∑ x ∈ A, ∑ z ∈ E, if z ∈ N x then (1:ℕ) else 0 := by simp
      _ = _ := by rw [sum_comm]; simp [F]
  have lower (k : ℕ) (hk : A.card + k ≤ 18) : A.card * k ≤ 4 * (A.card + 5) := by
    rw [← count] at upper
    have each : ∀ x ∈ A, k ≤ (E ∩ N x).card := by
      intro x hx
      have nx : N x ⊆ A.biUnion N := fun z hz => mem_biUnion.mpr ⟨x, hx, hz⟩
      have := card_le_card (union_subset inside nx)
      have := card_union_add_card_inter E (N x)
      have := deg x hx
      omega
    have low := sum_le_sum (s := A) (f := fun _ => k) (g := fun x => (E ∩ N x).card) each
    rw [sum_const, smul_eq_mul] at low
    exact low.trans upper
  by_contra! small
  have six := lower 6 (by omega)
  have eight := lower 8 (by omega)
  have := card_le_card inside
  omega

end FourCount

namespace D5Clique

open Finset

/-- D₅ has even squared norms. -/
lemma evenDistance (z w : Fin 5 → ℤ)
    (ez : (2:ℤ) ∣ ∑ i, z i) (ew : (2:ℤ) ∣ ∑ i, w i)
    (ne : z ≠ w) (lt : ∑ i, (z i-w i)^2 < 4) : ∑ i, (z i-w i)^2 = 2 := by
  have twice : (2:ℤ) ∣ ∑ i, ((z i-w i)^2 - (z i-w i)) := by
    refine dvd_sum fun i _ => ?_
    rw [show ∀ t : ℤ, t^2 - t = t*(t-1) by intro t; ring]
    by_cases h : (2:ℤ) ∣ z i-w i
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  rw [sum_sub_distrib,sum_sub_distrib] at twice
  have pos : 0 < ∑ i, (z i-w i)^2 := by
    by_contra! t
    have eq := le_antisymm t (sum_nonneg fun i _ => sq_nonneg _)
    apply ne
    funext i
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i-w i))).mp eq i (mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  omega

/-- Translate one vertex to the origin. The remaining vectors have Gram
matrix I + J, so there are at most five of them. -/
lemma clique (A : Finset (Fin 5 → ℤ))
    (ev : ∀ z ∈ A, (2:ℤ) ∣ ∑ i, z i)
    (close : ∀ z ∈ A, ∀ w ∈ A, ∑ i, (z i-w i)^2 < 4) : A.card ≤ 6 := by
  rcases A.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · simp [he]
  let B := A.erase a
  let v : B → Fin 5 → ℤ := fun x i => x.val i - a i
  have bm (x : B) : x.val ∈ A := (mem_erase.mp x.property).2
  have norm (x : B) : v x ⬝ᵥ v x = 2 := by
    simpa only [dotProduct,v,sq] using evenDistance x.val a (ev _ (bm x)) (ev _ ha)
      (mem_erase.mp x.property).1 (close _ (bm x) _ ha)
  have gram (x y : B) : v x ⬝ᵥ v y = 1 + if x = y then 1 else 0 := by
    by_cases e : x = y
    · subst y
      rw [norm,if_pos rfl]
      norm_num
    rw [if_neg e]
    have h : v x ⬝ᵥ v x + v y ⬝ᵥ v y - 2*(v x ⬝ᵥ v y) =
        ∑ i, (x.val i-y.val i)^2 := by
      dsimp only [dotProduct]
      rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp [v]; ring
    rw [norm,norm,evenDistance _ _ (ev _ (bm x)) (ev _ (bm y))
      (fun h => e (Subtype.ext h)) (close _ (bm x) _ (bm y))] at h
    omega
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    have zero (j : B) : (∑ i, c i) + c j = 0 := by
      have h := congrArg (fun y => y ⬝ᵥ v j) hc
      simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, gram, zero_dotProduct,
        mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib] at h
      simpa using h
    have same (j : B) : c j = c k := by
      have := zero j
      have := zero k
      omega
    have h := zero k
    rw [sum_congr rfl (fun i _ => same i),sum_const,nsmul_eq_mul] at h
    have p : (((univ : Finset B).card:ℤ) + 1) * c k = 0 := by
      rw [add_mul,one_mul]
      exact h
    exact (mul_eq_zero.mp p).resolve_left (by positivity)
  have sz : B.card ≤ 5 := by
    simpa only [Fintype.card_coe,Module.finrank_fin_fun] using li.fintype_card_le_finrank
  unfold B at sz
  rw [card_erase_of_mem ha] at sz
  omega

end D5Clique

namespace D5Triangle

open Finset

private lemma short {x y : Fin 5 → ℤ} (h : ∑ i, (x i - y i)^2 < 4) (i : Fin 5) :
    -1 ≤ x i - y i ∧ x i - y i ≤ 1 := by
  have hi : (x i - y i)^2 < 4 :=
    lt_of_le_of_lt (single_le_sum (f := fun j => (x j - y j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) h
  constructor <;> by_contra! hn
  · nlinarith [show x i - y i ≤ -2 by omega]
  · nlinarith [show 2 ≤ x i - y i by omega]

/-- A nonzero step of squared length below four in D₅ changes exactly two axes. -/
private lemma axes {x y : Fin 5 → ℤ} (hx : (2:ℤ) ∣ ∑ i, x i)
    (hy : (2:ℤ) ∣ ∑ i, y i) (h : ∑ i, (x i - y i)^2 < 4) (ne : x ≠ y) :
    (univ.filter fun i => y i ≠ x i).card = 2 := by
  let S := univ.filter fun i => y i ≠ x i
  have dist : ∑ i, (x i - y i)^2 = (S.card : ℤ) := by
    calc
      _ = ∑ i, if y i ≠ x i then (1:ℤ) else 0 := by
        apply sum_congr rfl
        intro i _
        have hi := short h i
        split
        · rcases show x i - y i = 1 ∨ x i - y i = -1 by omega with e|e <;> norm_num [e]
        · rw [show x i - y i = 0 by omega]
          norm_num
      _ = _ := sum_boole (fun i => y i ≠ x i) univ
  have parity : (2:ℤ) ∣ ∑ i, ((x i - y i)^2 - (x i - y i)) := by
    apply dvd_sum
    intro i _
    have hi := short h i
    rcases show x i - y i = 1 ∨ x i - y i = 0 ∨ x i - y i = -1 by omega with e|e|e <;>
      norm_num [e]
  rw [sum_sub_distrib, dist, sum_sub_distrib] at parity
  have pos : 0 < S.card := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,Ne.symm hi⟩⟩
  change S.card = 2
  omega

private lemma second {S : Finset (Fin 5)} {i : Fin 5} (size : S.card = 2) (hi : i ∈ S) :
    ∃ j, i ≠ j ∧ S = {i,j} := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (S.erase i).card = 1 by
    rw [card_erase_of_mem hi, size])
  have hn := notMem_erase i S
  rw [hj,mem_singleton] at hn
  exact ⟨j,hn,by rw [← hj, insert_erase hi]⟩

set_option maxHeartbeats 1000000 in
/-- Relative to a triangle vertex, the other two vertices use axes {i,j} and
{i,k}. An additional site either uses {j,k} with fixed signs, or uses i and
one of the two unused axes, with a choice of sign on the latter. -/
lemma triangle (A B : Finset (Fin 5 → ℤ)) (hA : 3 ≤ A.card) (sub : A ⊆ B)
    (ev : ∀ z ∈ B, (2:ℤ) ∣ ∑ i, z i)
    (close : ∀ z ∈ A, ∀ w ∈ B, ∑ i, (z i-w i)^2 < 4) : B.card ≤ 8 := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp hA
  let S := fun z : Fin 5 → ℤ => univ.filter fun i => z i ≠ a i
  have mem (z) (i) : i ∈ S z ↔ z i ≠ a i := by simp [S]
  have size (z) (hz : z ∈ B) (az : a ≠ z) : (S z).card = 2 :=
    axes (ev a (sub ha)) (ev z hz) (close a ha z hz) az
  have agree (x) (hx : x ∈ A) (z) (hz : z ∈ B) (i) (hi : i ∈ S x) (hi' : i ∈ S z) :
      z i = x i := by
    have := short (close a ha x (sub hx)) i
    have := short (close a ha z hz) i
    have := short (close x hx z hz) i
    rw [mem] at hi hi'
    omega
  have unique (x) (hx : x ∈ A) (z) (hz : z ∈ B) (eq : S z = S x) : z = x := by
    funext i
    by_cases hi : i ∈ S x
    · exact agree x hx z hz i hi (by rwa [eq])
    have hi' : i ∉ S z := by rwa [eq]
    rw [mem] at hi hi'
    omega
  have shared (x) (hx : x ∈ A) (ax : a ≠ x) (z) (hz : z ∈ B) (az : a ≠ z)
      (xz : x ≠ z) : ∃ i, i ∈ S x ∧ i ∈ S z := by
    by_contra! hn
    have dis : Disjoint (S x) (S z) := disjoint_left.mpr hn
    have inc : S x ∪ S z ⊆ univ.filter fun i => z i ≠ x i := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ i,?_⟩
      intro h
      rcases mem_union.mp hi with hi|hi
      · exact hn i hi ((mem z i).mpr (by rw [h]; exact (mem x i).mp hi))
      · exact hn i ((mem x i).mpr (by rw [← h]; exact (mem z i).mp hi)) hi
    have n := card_le_card inc
    rw [card_union_of_disjoint dis,size x (sub hx) ax,size z hz az,
      axes (ev x (sub hx)) (ev z hz) (close x hx z hz) xz] at n
    omega
  obtain ⟨i,ib,ic⟩ := shared b hb ab c (sub hc) ac bc
  obtain ⟨j,ij,sb⟩ := second (size b (sub hb) ab) ib
  obtain ⟨k,ik,sc⟩ := second (size c (sub hc) ac) ic
  have jk : j ≠ k := by
    intro e
    exact bc (unique c hc b (sub hb) (by rw [sb,sc,e]))
  let d := fun t => if t = j then b t else if t = k then c t else a t
  let E := ({a,b,c,d} : Finset (Fin 5 → ℤ))
  let R := ((univ : Finset (Fin 5)) \ {i,j,k}) ×ˢ ({-1,1} : Finset ℤ)
  let f := fun (p : Fin 5 × ℤ) (t : Fin 5) =>
    if t = i then b t else if t = p.1 then a t + p.2 else a t
  have cover : B ⊆ E ∪ R.image f := by
    intro z hz
    by_cases az : a = z
    · exact mem_union_left _ (by simp [E,az])
    by_cases bz : b = z
    · exact mem_union_left _ (by simp [E,bz])
    by_cases cz : c = z
    · exact mem_union_left _ (by simp [E,cz])
    by_cases iz : i ∈ S z
    · obtain ⟨l,il,sz⟩ := second (size z hz az) iz
      have lj : l ≠ j := fun e => bz (unique b hb z hz (by rw [sz,sb,e])).symm
      have lk : l ≠ k := fun e => cz (unique c hc z hz (by rw [sz,sc,e])).symm
      apply mem_union_right
      refine mem_image.mpr ⟨(l,z l - a l),mem_product.mpr ⟨?_,?_⟩,?_⟩
      · simp [il.symm,lj,lk]
      · have step := short (close a ha z hz) l
        have diff := (mem z l).mp (by simp [sz])
        simp only [mem_insert,mem_singleton]
        omega
      · funext t
        by_cases ti : t = i
        · subst t
          simpa [f] using (agree b hb z hz i ib iz).symm
        by_cases tl : t = l
        · simp [f,tl,il.symm]
        have nt : t ∉ S z := by simp [sz,ti,tl]
        have e := not_ne_iff.mp (mt (mem z t).mpr nt)
        simp [f,ti,tl,e]
    · obtain ⟨r,rb,rz⟩ := shared b hb ab z hz az bz
      obtain ⟨s,sc',sz'⟩ := shared c hc ac z hz az cz
      rw [sb,mem_insert,mem_singleton] at rb
      rw [sc,mem_insert,mem_singleton] at sc'
      have rj := rb.resolve_left (fun e => iz (e ▸ rz))
      have sk := sc'.resolve_left (fun e => iz (e ▸ sz'))
      subst r s
      have sz : S z = {j,k} := by
        symm
        apply eq_of_subset_of_card_le
        · simp [insert_subset_iff,rz,sz']
        · rw [size z hz az,card_pair jk]
      have zd : z = d := by
        funext t
        by_cases tj : t = j
        · subst t
          simpa [d] using agree b hb z hz j (by simp [sb]) rz
        by_cases tk : t = k
        · subst t
          simpa [d,tj] using agree c hc z hz k (by simp [sc]) sz'
        have nt : t ∉ S z := by simp [sz,tj,tk]
        have e := not_ne_iff.mp (mt (mem z t).mpr nt)
        simp [d,tj,tk,e]
      exact mem_union_left _ (by simp [E,zd])
  have small : R.card = 4 := by
    unfold R
    rw [card_product,card_sdiff_of_subset (subset_univ _)]
    simp [ij,ik,jk]
  have leE : E.card ≤ 4 := card_le_four
  have leR : (R.image f).card ≤ R.card := card_image_le
  exact (card_le_card cover).trans ((card_union_le _ _).trans (by omega))

end D5Triangle

namespace D5Excess

open Finset

/-- When 13 newcomers hit only 12 sites, at most two units of net excess
survive at each threshold above degree nine. -/
lemma bound (S : Finset (Fin 5 → ℤ)) (d : (Fin 5 → ℤ) → ℕ)
    (sz : S.card = 12) (ev : ∀ z ∈ S, (2:ℤ) ∣ ∑ i, z i)
    (pair : ∀ z ∈ S, ∀ w ∈ S, 4 ≤ ∑ i, (z i-w i)^2 → d z + d w ≤ 18)
    (j : ℕ) :
    (S.filter fun z => 10+j ≤ d z).card ≤ (S.filter fun z => d z+j ≤ 8).card + 2 := by
  let A := S.filter fun z => 10+j ≤ d z
  let B := S.filter fun z => ¬ d z+j ≤ 8
  change A.card ≤ _
  by_cases h : 3 ≤ A.card
  · have sub : A ⊆ B := by
      intro z hz
      obtain ⟨hz,h'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,by omega⟩
    have even : ∀ z ∈ B, (2:ℤ) ∣ ∑ i, z i := fun z hz => ev z (mem_filter.mp hz).1
    have close : ∀ z ∈ A, ∀ w ∈ B, ∑ i, (z i-w i)^2 < 4 := by
      intro z hz w hw
      obtain ⟨hz,a⟩ := mem_filter.mp hz
      obtain ⟨hw,b⟩ := mem_filter.mp hw
      by_contra! far
      have := pair z hz w hw far
      omega
    have hb := D5Triangle.triangle A B h sub even close
    have ha := D5Clique.clique A (fun z hz => even z (sub hz))
      (fun z hz w hw => close z hz w (sub hw))
    have total : (S.filter fun z => d z+j ≤ 8).card + B.card = S.card :=
      card_filter_add_card_filter_not _
    omega
  omega

lemma max_sum (S : Finset (Fin 5 → ℤ)) (d : (Fin 5 → ℤ) → ℕ)
    (sz : S.card = 12) (ev : ∀ z ∈ S, (2:ℤ) ∣ ∑ i, z i)
    (pair : ∀ z ∈ S, ∀ w ∈ S, 4 ≤ ∑ i, (z i-w i)^2 → d z + d w ≤ 18)
    (hi : ∀ z ∈ S, d z ≤ 13) : ∑ z ∈ S, d z ≤ 116 := by
  have tally (n : ℕ) (hn : n ≤ 13) :
      n + (if n+0 ≤ 8 then 1 else 0) + (if n+1 ≤ 8 then 1 else 0) +
        (if n+2 ≤ 8 then 1 else 0) + (if n+3 ≤ 8 then 1 else 0) ≤
      9 + (if 10+0 ≤ n then 1 else 0) + (if 10+1 ≤ n then 1 else 0) +
        (if 10+2 ≤ n then 1 else 0) + (if 10+3 ≤ n then 1 else 0) := by
    interval_cases n <;> decide
  have h := sum_le_sum (s := S) (fun z hz => tally (d z) (hi z hz))
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul] at h
  have b := bound S d sz ev pair
  have t0 := b 0
  have t1 := b 1
  have t2 := b 2
  have t3 := b 3
  omega

lemma fourteen (A : Finset (Fin 5 → ℤ)) (N : (Fin 5 → ℤ) → Finset (Fin 5 → ℤ))
    (eq : (A.biUnion N).card + 1 = A.card)
    (deg : ∀ x ∈ A, 9 ≤ (N x).card) (size : 13 ≤ A.card)
    (even : ∀ z ∈ A.biUnion N, (2:ℤ) ∣ ∑ i, z i)
    (common : ∀ z w : Fin 5 → ℤ, 4 ≤ ∑ i, (z i-w i)^2 →
      (A.filter fun x => z ∈ N x ∧ w ∈ N x).card ≤ 5) :
    14 ≤ A.card := by
  by_contra! small
  let S := A.biUnion N
  have sz : S.card = 12 := by unfold S; omega
  let F := fun z => A.filter fun x => z ∈ N x
  let d := fun z => (F z).card
  have hi (z) (_ : z ∈ S) : d z ≤ 13 :=
    (card_le_card (filter_subset _ A)).trans (by omega)
  have pair : ∀ z ∈ S, ∀ w ∈ S, 4 ≤ ∑ i, (z i-w i)^2 → d z + d w ≤ 18 := by
    intro z _ w _ far
    unfold d
    rw [← card_union_add_card_inter]
    have same : F z ∩ F w = A.filter fun x => z ∈ N x ∧ w ∈ N x := by
      ext x
      simp [F,and_assoc,and_left_comm]
    have u : (F z ∪ F w).card ≤ A.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [same]
    have := common z w far
    omega
  have count : ∑ x ∈ A, (N x).card = ∑ z ∈ S, d z := by
    calc
      _ = ∑ x ∈ A, ∑ z ∈ S, if z ∈ N x then (1:ℕ) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        have sub : N x ⊆ S := fun z hz => mem_biUnion.mpr ⟨x,hx,hz⟩
        simp [inter_eq_right.mpr sub]
      _ = _ := by rw [sum_comm]; simp [d,F]
  have high := max_sum S d sz even pair hi
  have low := sum_le_sum (s := A) (f := fun _ => 9) (g := fun x => (N x).card) deg
  rw [sum_const,smul_eq_mul,count] at low
  omega

end D5Excess

-- Generalised to two arbitrary finite ground sets.
-- Credit: @amp2600
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec5adda08518f8b8db0fc828f162b77401321965/proofs/Erdos711.erdos_711.parts.i.R2.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
lemma minimal_deficient {α β : Type} [DecidableEq α] [DecidableEq β] (U : Finset α) (T : α → Finset β) (hU : (U.biUnion T).card < U.card) :
    ∃ V ⊆ U, V.Nonempty ∧ (V.biUnion T).card + 1 = V.card ∧
      (∀ W ⊂ V, W.card ≤ (W.biUnion T).card) ∧
      (∀ d ∈ V, (V.erase d).biUnion T = V.biUnion T) := by
  classical
  set S := U.powerset.filter (fun V => (V.biUnion T).card < V.card) with hS
  have hUS : U ∈ S := by simp [hS, hU]
  obtain ⟨V, hVS, hmin⟩ := S.exists_min_image Finset.card ⟨U, hUS⟩
  simp only [hS, mem_filter, mem_powerset] at hVS hmin
  obtain ⟨hVU, hVlt⟩ := hVS
  have hW : ∀ W ⊂ V, W.card ≤ (W.biUnion T).card := by
    intro W hWV
    by_contra h
    push Not at h
    have := hmin W ⟨(hWV.subset.trans hVU), h⟩
    have := card_lt_card hWV
    omega
  have hne : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with h | h
    · subst h; simp at hVlt
    · exact h
  have hsub : ∀ d ∈ V, (V.erase d).biUnion T ⊆ V.biUnion T :=
    fun d _ => biUnion_subset_biUnion_of_subset_left _ (erase_subset d V)
  have hlow : ∀ d ∈ V, V.card - 1 ≤ ((V.erase d).biUnion T).card := by
    intro d hd
    have := hW (V.erase d) (erase_ssubset hd)
    rwa [card_erase_of_mem hd] at this
  obtain ⟨d0, hd0⟩ := hne
  have hcard : (V.biUnion T).card + 1 = V.card := by
    have h1 := hlow d0 hd0
    have h2 := card_le_card (hsub d0 hd0)
    omega
  refine ⟨V, hVU, ⟨d0, hd0⟩, hcard, hW, ?_⟩
  intro d hd
  apply eq_of_subset_of_card_le (hsub d hd)
  have := hlow d hd
  omega

/-- At least one reference point must conflict with ten or more newcomers. -/
lemma overload {α β : Type} [DecidableEq β] (A : Finset α) (N : α → Finset β)
    (h : (A.biUnion N).card + 1 = A.card) (h9 : ∀ x ∈ A, 9 ≤ (N x).card) :
    ∃ z ∈ A.biUnion N, 10 ≤ (A.filter fun x => z ∈ N x).card := by
  let B := A.biUnion N
  have eq : ∑ x ∈ A, (N x).card = ∑ z ∈ B, (A.filter fun x => z ∈ N x).card := by
    calc
      _ = ∑ x ∈ A, ∑ z ∈ B, if z ∈ N x then (1:ℕ) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        have sub : N x ⊆ B := fun z hz => mem_biUnion.mpr ⟨x,hx,hz⟩
        simp [inter_eq_right.mpr sub]
      _ = _ := by rw [sum_comm]; simp
  by_contra! hn
  have low := sum_le_sum (s := A) (f := fun _ => 9) (g := fun x => (N x).card) h9
  have high := sum_le_sum (s := B) (f := fun z => (A.filter fun x => z ∈ N x).card)
    (g := fun _ => 9) (fun z hz => Nat.le_of_lt_succ (hn z hz))
  rw [sum_const,smul_eq_mul,eq] at low
  rw [sum_const,smul_eq_mul] at high
  change B.card + 1 = A.card at h
  omega

/-- Every nontrivial partition has a shared neighbour. -/
lemma crosses {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset α) (N : α → Finset β)
    (h : (A.biUnion N).card + 1 = A.card)
    (proper : ∀ T ⊂ A, T.card ≤ (T.biUnion N).card)
    (T : Finset α) (sub : T ⊂ A) (ne : T.Nonempty) :
    ∃ z ∈ T.biUnion N, z ∈ (A \ T).biUnion N := by
  by_contra! hn
  have sj : Disjoint (T.biUnion N) ((A \ T).biUnion N) := disjoint_left.mpr hn
  have sb : (A \ T) ⊂ A := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' (sub.subset hx))).2 hx⟩
  have u : T.biUnion N ∪ (A \ T).biUnion N ⊆ A.biUnion N := union_subset
    (biUnion_subset_biUnion_of_subset_left _ sub.subset)
    (biUnion_subset_biUnion_of_subset_left _ sdiff_subset)
  have sz := card_le_card u
  rw [card_union_of_disjoint sj] at sz
  have s := card_sdiff_add_card_eq_card sub.subset
  have t := proper T sub
  have d := proper _ sb
  omega

-- Reusing our parity count for A222066.
-- Credit: @flash631
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54d66b3855d6c2b6d5976a4b304cc84f2c634533/reductions/oeis-a222066.R1.lean
/-- Reflection in all five coordinates interchanges the two parities. -/
lemma evenCount (q : ℕ) :
    let T := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)-1))
    (T.filter (fun x => (2:ℤ) ∣ ∑ i, x i)).card = 16*q^5 := by
  intro T
  let f (x : Fin 5 → ℤ) (i) := 2*(q:ℤ)-1-x i
  have twice (x) : f (f x) = x := by funext i; dsimp [f]; ring
  have inside (x) (hx : x ∈ T) : f x ∈ T := by
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have t := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    dsimp [f]
    omega
  have flip (x) : (2:ℤ) ∣ ∑ i, f x i ↔ ¬(2:ℤ) ∣ ∑ i, x i := by
    dsimp [f]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    omega
  let P (x : Fin 5 → ℤ) := (2:ℤ) ∣ ∑ i, x i
  have same : (T.filter P).card = (T.filter (fun x => ¬P x)).card := by
    refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_ (fun x _ => twice x)
      (fun x _ => twice x)
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inside _ m,fun t => (flip x).mp t e⟩
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inside _ m,(flip x).mpr e⟩
  have total : T.card = (2*q)^5 := by
    dsimp [T]
    rw [Fintype.card_piFinset]
    simp [Int.card_Icc]
    omega
  have comb : (T.filter P).card + (T.filter (fun x => ¬ P x)).card = T.card :=
    card_filter_add_card_filter_not P
  rw [← same,total] at comb
  change (T.filter P).card = _
  rw [mul_pow] at comb
  norm_num at comb
  omega

/-- The padding keeps all strict conflicts in the finite reference box. -/
lemma inside {k : ℕ} (hk : 4 ≤ k) :
  let q := 8 * (k : ℤ)
  let X := Fintype.piFinset (fun _ : Fin 5 => Icc (2*q-1) (2*q*((k:ℤ)+1)-1))
  let G := X.filter fun x => ∀ i, ¬(2:ℤ) ∣ x i
  let T := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*((k:ℤ)+2)-1))
  ∀ x ∈ G, ∀ z : Fin 5 → ℤ, ∑ i, (x i-q*z i)^2 < 2*q^2 → z ∈ T := by
  intro q X G T x hx z near
  have qp : 0 < q := by unfold q; omega
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  have coord := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  have one : (x i - q*z i)^2 < 2*q^2 :=
    (single_le_sum (f := fun j => (x j-q*z j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans_lt near
  have close : -2*q < x i-q*z i ∧ x i-q*z i < 2*q := by
    constructor
    · by_contra! h
      nlinarith only [one,pow_le_pow_left₀ (show 0 ≤ 2*q by omega)
        (show 2*q ≤ -(x i-q*z i) by omega) 2,sq_nonneg q]
    · by_contra! h
      nlinarith only [one,pow_le_pow_left₀ (show 0 ≤ 2*q by omega) h 2,sq_nonneg q]
  constructor
  · by_contra! lt
    have := mul_neg_of_pos_of_neg qp lt
    omega
  · have t : z i < 2*((k:ℤ)+2) := by
      apply lt_of_mul_lt_mul_left _ qp.le
      linarith only [coord.2,close.1]
    omega

/-- For the odd mesh and even scale, membership in the closed ball
already implies strict conflict. -/
lemma odd_gap {q : ℤ} (hq : 2 ∣ q) (x z : Fin 5 → ℤ)
    (odd : ∀ i, ¬(2:ℤ) ∣ x i) (le : ∑ i, (x i-q*z i)^2 ≤ 2*q^2) :
    ∑ i, (x i-q*z i)^2 < 2*q^2 := by
  have p (i : Fin 5) : ¬(2:ℤ) ∣ (x i-q*z i)^2 := by
    have h := dvd_mul_of_dvd_left hq (z i)
    have a := odd i
    intro d
    have t := dvd_mul_of_dvd_right (show (2:ℤ) ∣ x i-q*z i-1 by omega) (x i-q*z i)
    rw [mul_sub, mul_one, ← sq] at t
    omega
  have expand (f : Fin 5 → ℤ) :
      ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
    rw [show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
    simp
  rw [expand] at le ⊢
  have a := p 0
  have b := p 1
  have c := p 2
  have d := p 3
  have e := p 4
  have t : (2:ℤ) ∣ 2*q^2 := dvd_mul_right _ _
  omega

/-- This implication is uniform in the box. N must contain exactly
the conflicting lattice sites for each point of A. -/
lemma scarcity (nine : H1) (q : ℤ) (hp : 0 < q) (he : 2 ∣ q)
    (A : Finset (Fin 5 → ℤ)) (N : (Fin 5 → ℤ) → Finset (Fin 5 → ℤ))
    (odd : ∀ x ∈ A, ∀ i, ¬(2:ℤ) ∣ x i)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*q^2 ≤ ∑ i, (x i-y i)^2)
    (sites : ∀ x ∈ A, ∀ z : Fin 5 → ℤ, z ∈ N x ↔
      (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (x i-q*z i)^2 < 2*q^2)
    (eq : (A.biUnion N).card + 1 = A.card) :
    14 ≤ A.card ∧ (∀ x ∈ A, 9 ≤ (N x).card) ∧
    ∀ z w : Fin 5 → ℤ, 4 ≤ ∑ i, (z i-w i)^2 →
      (A.filter fun x => z ∈ N x ∧ w ∈ N x).card ≤ 5 := by
  have each (x) (hx : x ∈ A) :
      9 ≤ (N x).card ∧
      ∃ u v : Fin 4 → Fin 5 → ℤ, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ N x ∧ v i ∈ N x ∧ 4 ≤ ∑ j, (u i j - v i j)^2 := by
    obtain ⟨W,c,good,u,v,hu,hv,mix,pairs⟩ := nine q.toNat (by omega) x
    rw [Int.toNat_of_nonneg hp.le] at good
    have sub : W ⊆ N x := by
      intro z hz
      obtain ⟨p,d⟩ := good z hz
      exact (sites x hx z).mpr ⟨p,odd_gap he x z (odd x hx) d⟩
    exact ⟨c.trans (card_le_card sub),u,v,hu,hv,mix,fun i =>
      ⟨sub (pairs i).1,sub (pairs i).2.1,(pairs i).2.2⟩⟩
  have deg : ∀ x ∈ A, 9 ≤ (N x).card := fun x hx => (each x hx).1
  have common (z w : Fin 5 → ℤ) (far : 4 ≤ ∑ i, (z i-w i)^2) :
      (A.filter fun x => z ∈ N x ∧ w ∈ N x).card ≤ 5 := by
    apply FiveLens.lens q hp z w far
    · intro x hx y hy
      exact sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    · intro x hx
      obtain ⟨h,hz,_⟩ := mem_filter.mp hx
      exact ((sites x h z).mp hz).2
    · intro x hx
      obtain ⟨h,_,hw⟩ := mem_filter.mp hx
      exact ((sites x h w).mp hw).2
  have even (z) (hz : z ∈ A.biUnion N) : (2:ℤ) ∣ ∑ i, z i := by
    obtain ⟨x,hx,hn⟩ := mem_biUnion.mp hz
    exact ((sites x hx z).mp hn).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨u,v,hu,hv,mix,pairs⟩ := (each x hx).2
  have size := FourCount.thirteen A N eq deg u v hu hv mix
    (fun i => ⟨mem_biUnion.mpr ⟨x,hx,(pairs i).1⟩,mem_biUnion.mpr ⟨x,hx,(pairs i).2.1⟩⟩)
    (fun i => common _ _ (pairs i).2.2)
  exact ⟨D5Excess.fourteen A N eq deg size even common,deg,common⟩

lemma discrete (nine : H1) (test : H2) (k : ℕ) (hk : 4 ≤ k) :
  let q := 8 * (k : ℤ)
  let X := Fintype.piFinset (fun _ : Fin 5 => Icc (2*q-1) (2*q*((k:ℤ)+1)-1))
  let G := X.filter fun x => ∀ i, ¬(2:ℤ) ∣ x i
  let P (A : Finset (Fin 5 → ℤ)) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    2*q^2 ≤ ∑ i, (x i - y i)^2
  ∀ A : Finset (Fin 5 → ℤ), A ⊆ G → P A → A.card ≤ 16*(k+2)^5 := by
  intro q X G P A sub sep
  let T := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*((k:ℤ)+2)-1))
  let B := T.filter fun z => (2:ℤ) ∣ ∑ i, z i
  let N (x : Fin 5 → ℤ) := B.filter fun z => ∑ i, (x i-q*z i)^2 < 2*q^2
  have nb : A.biUnion N ⊆ B := by
    intro z hz
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).1
  have cnt : B.card = 16*(k+2)^5 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using evenCount (k+2)
  by_contra! big
  have deficit := ((card_le_card nb).trans_eq cnt).trans_lt big
  obtain ⟨U,su,_,eq,prop,del⟩ := minimal_deficient A N deficit
  have small := su.trans sub
  have ok : P U := fun x hx y hy h => sep x (su hx) y (su hy) h
  have sites : ∀ x ∈ U, ∀ z : Fin 5 → ℤ, z ∈ N x ↔
      (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (x i-q*z i)^2 < 2*q^2 := by
    intro x hx z
    constructor
    · intro h
      obtain ⟨hz,hn⟩ := mem_filter.mp h
      exact ⟨(mem_filter.mp hz).2,hn⟩
    rintro ⟨hz,hn⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨inside hk x (small hx) z hn,hz⟩,hn⟩
  obtain ⟨size,deg,common⟩ := scarcity nine q (by unfold q; omega) (by unfold q; omega)
    U N (fun _ hx => (mem_filter.mp (small hx)).2) ok sites eq
  exact test k hk U (mem_powerset.mpr small) ok size deg eq prop del
    (crosses U N eq prop) (fun z _ w _ => common z w) (overload U N eq deg)

theorem main : H1 → H2 → OMA.R_oeis_a222069_R1_H1_R1.H2 := by
  intro nine test δ hp _
  obtain ⟨k,hk,L,hL,m,hm,cap,transfer⟩ := FiveMesh.mesh δ hp
  refine ⟨L,hL,m,hm,?_⟩
  intro F box sep
  obtain ⟨A,sub,hg,sz⟩ := transfer F box sep
  rw [← sz]
  exact le_trans (by exact_mod_cast discrete nine test k hk A sub hg) cap

end OMA.R_oeis_a222069_R1_H1_R1_H2_R1
