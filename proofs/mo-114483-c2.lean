import OMAStatements.S_mo_114483_c2

open OMA.S_mo_114483_c2 Polynomial Module
noncomputable section
namespace TwoCovers

/-!
在仿射图 y² = x^k + 1 上采用以下齐次坐标，并用 none 代表唯一的无穷远点。

* k = 1 时取 [1,x,x²,y,xy]，无穷远点是 [0,0,1,0,0]。
* k = 5 时取 [1,x,x²,x³,y]，无穷远点是 [0,0,0,1,0]。

对 n ≥ 1，限制后的 n 次齐次式恰为 P(x) + Q(x)y。第一例中 P、Q 的次数上界
为 2n、2n−1，第二例中为 3n、3n−3。无穷远点处取 P 在相应上界处的系数。
由范数证明表达唯一，从而得到 Hilbert 函数 4n+1 和 6n−1。
-/

abbrev Points (k : ℕ) := Option {z : ℂ × ℂ // z.2 ^ 2 = z.1 ^ k + 1}

def U (k A i : ℕ) : Points k → ℂ
  | none => if A = i then 1 else 0
  | some p => p.val.1 ^ i

def W (k i : ℕ) : Points k → ℂ
  | none => 0
  | some p => p.val.1 ^ i * p.val.2

def block (k A B : ℕ) : Submodule ℂ (Points k → ℂ) :=
  Submodule.span ℂ {f | (∃ i ≤ A, f = U k A i) ∨ (∃ i ≤ B, f = W k i)}

variable {k A B a b : ℕ}

lemma memU {i : ℕ} (h : i ≤ A) : U k A i ∈ block k A B :=
  Submodule.subset_span (show (∃ j ≤ A, U k A i = U k A j) ∨ _ from Or.inl ⟨i, h, rfl⟩)

lemma memW {i : ℕ} (h : i ≤ B) : W k i ∈ block k A B := by
  apply Submodule.subset_span
  exact Or.inr ⟨i, h, rfl⟩

def evenPart (k A : ℕ) : ℂ[X] →ₗ[ℂ] (Points k → ℂ) where
  toFun P t := match t with
    | none => P.coeff A
    | some p => P.eval p.val.1
  map_add' P Q := by funext t; cases t <;> simp
  map_smul' c P := by funext t; cases t <;> simp [coeff_smul, eval_smul]

def oddPart (k : ℕ) : ℂ[X] →ₗ[ℂ] (Points k → ℂ) where
  toFun P t := match t with
    | none => 0
    | some p => P.eval p.val.1 * p.val.2
  map_add' P Q := by funext t; cases t <;> simp [add_mul]
  map_smul' c P := by funext t; cases t <;> simp [eval_smul, mul_assoc]

def expand (k A B : ℕ) :
    (degreeLT ℂ (A+1) × degreeLT ℂ (B+1)) →ₗ[ℂ] (Points k → ℂ) :=
  ((evenPart k A).comp (degreeLT ℂ (A+1)).subtype).coprod
    ((oddPart k).comp (degreeLT ℂ (B+1)).subtype)

lemma evenX (k A i : ℕ) : evenPart k A (X ^ i) = U k A i := by
  funext t
  cases t <;> simp [evenPart, U, coeff_X_pow]

lemma oddX (k i : ℕ) : oddPart k (X ^ i) = W k i := by
  funext t
  cases t <;> simp [oddPart, W]

lemma lift_poly {D : ℕ} (L : ℂ[X] →ₗ[ℂ] (Points k → ℂ))
    (h : ∀ i ≤ D, L (X^i) ∈ block k A B) (P : degreeLT ℂ (D+1)) :
    L P.val ∈ block k A B := by
  have hd : P.val.natDegree ≤ D := by
    apply natDegree_le_iff_degree_le.mpr
    simpa only [degreeLT_succ_eq_degreeLE, mem_degreeLE] using P.property
  rw [P.val.as_sum_range_C_mul_X_pow, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [← Polynomial.smul_eq_C_mul, map_smul]
  exact Submodule.smul_mem _ _ (h i (by have := Finset.mem_range.mp hi; omega))

lemma powerBound {D i : ℕ} (hi : i ≤ D) : (X : ℂ[X]) ^ i ∈ degreeLT ℂ (D+1) := by
  simpa [degreeLT_succ_eq_degreeLE, mem_degreeLE]

lemma blocks_eq (k A B : ℕ) : block k A B = LinearMap.range (expand k A B) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨(⟨X^i, powerBound hi⟩, 0), ?_⟩
      change evenPart k A (X^i) + oddPart k 0 = _
      rw [map_zero, add_zero, evenX]
    · refine ⟨(0, ⟨X^i, powerBound hi⟩), ?_⟩
      change evenPart k A 0 + oddPart k (X^i) = _
      rw [map_zero, zero_add, oddX]
  · rintro _ ⟨⟨P,Q⟩, rfl⟩
    exact Submodule.add_mem _ (lift_poly (evenPart k A)
      (fun i hi => by rw [evenX]; exact memU hi) P)
      (lift_poly (oddPart k) (fun i hi => by rw [oddX]; exact memW hi) Q)

/- 二次扩张的范数。当 k 为奇数时，非零的两项次数奇偶性不同。 -/
def nm (k : ℕ) (P Q : ℂ[X]) := P ^ 2 - (X ^ k + 1) * Q ^ 2

lemma norm_zero (hk : Odd k) {P Q : ℂ[X]} (h : nm k P Q = 0) : P = 0 ∧ Q = 0 := by
  have e := sub_eq_zero.mp h
  have hd : ((X : ℂ[X]) ^ k + 1).natDegree = k := by
    simpa using (natDegree_X_pow_add_C (R := ℂ) (n := k) (r := 1))
  have hn : (X : ℂ[X]) ^ k + 1 ≠ 0 := by
    intro z
    rw [z, natDegree_zero] at hd
    obtain ⟨l, hl⟩ := hk
    omega
  by_cases hq : Q = 0
  · rw [hq, zero_pow (by decide : 2 ≠ 0), mul_zero] at e
    exact ⟨Classical.byContradiction fun hp => pow_ne_zero 2 hp e, hq⟩
  have he := congrArg natDegree e
  rw [natDegree_mul hn (pow_ne_zero _ hq), hd, natDegree_pow, natDegree_pow] at he
  obtain ⟨l, hl⟩ := hk
  omega

lemma norm_eval (k : ℕ) (P Q : ℂ[X]) {x y : ℂ} (hy : y^2 = x^k + 1) :
    (nm k P Q).eval x = (P.eval x + Q.eval x * y) * (P.eval x - Q.eval x * y) := by
  simp only [nm, eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one]
  rw [← hy]
  ring

lemma norm_product {D : ℕ} {P Q R S : ℂ[X]}
    (h : (evenPart k A P + oddPart k Q) * (evenPart k D R + oddPart k S) = 0) :
    nm k P Q * nm k R S = 0 := by
  apply Polynomial.funext
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^k+1) (by decide : 0 < 2)
  have he := congrFun h (some ⟨(x,y), hy⟩)
  change (P.eval x + Q.eval x * y) * (R.eval x + S.eval x * y) = 0 at he
  rw [eval_mul, eval_zero, norm_eval _ _ _ hy, norm_eval _ _ _ hy]
  rcases mul_eq_zero.mp he with e | e <;> simp [e]

lemma expand_inj (hk : Odd k) (A B : ℕ) : Function.Injective (expand k A B) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨P,Q⟩ h
  change evenPart k A P.val + oddPart k Q.val = 0 at h
  have z := norm_product (show (evenPart k A P.val + oddPart k Q.val) *
    (evenPart k A P.val + oddPart k Q.val) = 0 by rw [h, zero_mul])
  have hh := norm_zero hk (or_self_iff.mp (mul_eq_zero.mp z))
  exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)

lemma dim_block (hk : Odd k) (A B : ℕ) :
    finrank ℂ (block k A B) = A + 1 + (B + 1) := by
  rw [blocks_eq, LinearMap.finrank_range_of_inj (expand_inj hk A B),
    ((degreeLTEquiv ℂ (A+1)).prodCongr (degreeLTEquiv ℂ (B+1))).finrank_eq,
    Module.finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin]

lemma mulUU {i j : ℕ} (hi : i ≤ a) (hj : j ≤ A) :
    U k a i * U k A j = U k (a+A) (i+j) := by
  funext t
  cases t with
  | none =>
    simp only [Pi.mul_apply, U]
    split_ifs <;> norm_num
    all_goals omega
  | some p => simp [U, pow_add]

lemma mulUW (k a i j : ℕ) : U k a i * W k j = W k (i+j) := by
  funext t
  cases t <;> simp [U, W, pow_add, mul_assoc]

lemma mulWW {i j : ℕ} (h : i+j+k < A) :
    W k i * W k j = U k A (i+j+k) + U k A (i+j) := by
  funext t
  cases t with
  | none => simp [W, U, show A ≠ i+j+k by omega, show A ≠ i+j by omega]
  | some p =>
    simp only [Pi.mul_apply, Pi.add_apply, U, W, pow_add]
    linear_combination (p.val.1 ^ i * p.val.1 ^ j) * p.property

lemma mul_closed (e : a+B = b+A) (d : b+B+k < a+A)
    {f : Points k → ℂ} (hf : (∃ i ≤ a, f = U k a i) ∨ (∃ i ≤ b, f = W k i))
    {g : Points k → ℂ} (hg : g ∈ block k A B) : f*g ∈ block k (a+A) (a+B) := by
  induction hg using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    rcases hf with (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) <;>
      rcases hx with (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · rw [mulUU hi hj]; exact memU (by omega)
    · rw [mulUW]; exact memW (by omega)
    · rw [mul_comm, mulUW]; exact memW (by omega)
    · rw [mulWW (show i+j+k < a+A by omega)]
      exact Submodule.add_mem _ (memU (by omega)) (memU (by omega))

lemma step_mem {T : Type} {v : T → V} {n : ℕ} (i : Fin 5) {f : T → ℂ}
    (h : f ∈ sections v n) : coord v i * f ∈ sections v (n+1) := by
  rw [sections]
  exact Submodule.mem_iSup_of_mem i ⟨f, h, rfl⟩

lemma coord_mem {T : Type} (v : T → V) (i : Fin 5) : coord v i ∈ sections v 1 := by
  have h : (1 : T → ℂ) ∈ sections v 0 := by
    rw [sections]
    exact Submodule.subset_span (Set.mem_singleton _)
  simpa using step_mem i h

structure Model (v : Points k → V) (a b : ℕ) : Prop where
  balance : b + b + k < a + a
  coords : ∀ i, (∃ j ≤ a, coord v i = U k a j) ∨ (∃ j ≤ b, coord v i = W k j)
  purePow : ∀ j ≤ a, ∃ i, coord v i = U k a j
  mixedPow : ∀ j ≤ b, ∃ i, coord v i = W k j

variable {v : Points k → V}

lemma first (M : Model v a b) : sections v 1 = block k a b := by
  apply le_antisymm
  · rw [sections, sections]
    apply iSup_le
    intro i
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [map_smul, LinearMap.mul_apply', mul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (M.coords i))
  · apply Submodule.span_le.mpr
    rintro f (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · obtain ⟨j,hj⟩ := M.purePow i hi
      rw [← hj]; exact coord_mem _ _
    · obtain ⟨j,hj⟩ := M.mixedPow i hi
      rw [← hj]; exact coord_mem _ _

lemma next (M : Model v a b) {n : ℕ} (h : sections v n = block k A B)
    (e : a+B = b+A) (d : b+B+k < a+A) :
    sections v (n+1) = block k (a+A) (a+B) := by
  apply le_antisymm
  · rw [sections, h]
    apply iSup_le
    intro i
    rintro _ ⟨g,hg,rfl⟩
    exact mul_closed e d (M.coords i) hg
  · apply Submodule.span_le.mpr
    rintro f (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · obtain ⟨j,hj⟩ := M.purePow (min i a) (by omega)
      have ht : U k A (i-a) ∈ sections v n := h.symm ▸ memU (B := B) (by omega)
      have hs := step_mem j ht
      rw [hj, mulUU (by omega) (by omega), show min i a + (i-a) = i by omega] at hs
      exact hs
    · obtain ⟨j,hj⟩ := M.purePow (min i a) (by omega)
      have ht : W k (i-a) ∈ sections v n := by rw [h]; exact memW (by omega)
      have hs := step_mem j ht
      rw [hj, mulUW, show min i a + (i-a) = i by omega] at hs
      exact hs

lemma all_blocks (M : Model v a b) (n : ℕ) :
    sections v (n+1) = block k (a+a*n) (b+a*n) := by
  induction n with
  | zero => simpa using first M
  | succ n ih =>
    rw [Nat.mul_succ, add_comm (a*n) a, add_left_comm b a]
    have hd := M.balance
    exact next M ih (by omega) (by omega)

lemma in_block (M : Model v a b) (n : ℕ) {f} (h : f ∈ sections v n) :
    ∃ A B, f ∈ block k A B := by
  cases n with
  | succ n => exact ⟨_, _, (all_blocks M n) ▸ h⟩
  | zero =>
    refine ⟨0,0,?_⟩
    rw [sections] at h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    have he : (1 : Points k → ℂ) = U k 0 0 := by
      funext t; cases t <;> simp [U]
    rw [he]
    exact Submodule.smul_mem _ _ (memU le_rfl)

lemma integral (M : Model v a b) (hk : Odd k) : IntegralCurve v := by
  intro n m f hf g hg hfg
  obtain ⟨A,B,h₁⟩ := in_block M n hf
  obtain ⟨D,E,h₂⟩ := in_block M m hg
  rw [blocks_eq] at h₁ h₂
  obtain ⟨⟨P,Q⟩, rfl⟩ := h₁
  obtain ⟨⟨R,S⟩, rfl⟩ := h₂
  change (evenPart k A P.val + oddPart k Q.val) * (evenPart k D R.val + oddPart k S.val) = 0 at hfg
  rcases mul_eq_zero.mp (norm_product hfg) with he | he
  · left
    obtain ⟨hp,hq⟩ := norm_zero hk he
    change evenPart k A P.val + oddPart k Q.val = 0
    rw [hp,hq,map_zero,map_zero,zero_add]
  · right
    obtain ⟨hr,hs⟩ := norm_zero hk he
    change evenPart k D R.val + oddPart k S.val = 0
    rw [hr,hs,map_zero,map_zero,zero_add]

lemma genus (M : Model v a b) (hk : Odd k) (g : ℕ) (hg : b+1+g = a) : Genus v g := by
  refine ⟨a+a, by omega, Filter.eventually_atTop.2 ⟨1, ?_⟩⟩
  rintro (_|n) hn
  · omega
  rw [all_blocks M, dim_block hk, Nat.mul_succ, add_mul]
  omega

/- 两条曲线的齐次坐标。 -/
def v₀ : Points 1 → V
  | none => ![0,0,1,0,0]
  | some p => ![1, p.val.1, p.val.1 ^ 2, p.val.2, p.val.1 * p.val.2]

def v₂ : Points 5 → V
  | none => ![0,0,0,1,0]
  | some p => ![1, p.val.1, p.val.1 ^ 2, p.val.1 ^ 3, p.val.2]

lemma model₀ : Model v₀ 2 1 := by
  have h0 : coord v₀ 0 = U 1 2 0 := by funext t; cases t <;> simp [coord, v₀, U]
  have h1 : coord v₀ 1 = U 1 2 1 := by funext t; cases t <;> simp [coord, v₀, U]
  have h2 : coord v₀ 2 = U 1 2 2 := by funext t; cases t <;> simp [coord, v₀, U]
  have h3 : coord v₀ 3 = W 1 0 := by funext t; cases t <;> simp [coord, v₀, W]
  have h4 : coord v₀ 4 = W 1 1 := by funext t; cases t <;> simp [coord, v₀, W]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inl ⟨0, by decide, h0⟩
    · exact Or.inl ⟨1, by decide, h1⟩
    · exact Or.inl ⟨2, by decide, h2⟩
    · exact Or.inr ⟨0, by decide, h3⟩
    · exact Or.inr ⟨1, by decide, h4⟩
  · intro j hj
    interval_cases j
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
    · exact ⟨2,h2⟩
  · intro j hj
    interval_cases j
    · exact ⟨3,h3⟩
    · exact ⟨4,h4⟩

lemma model₂ : Model v₂ 3 0 := by
  have h0 : coord v₂ 0 = U 5 3 0 := by funext t; cases t <;> simp [coord, v₂, U]
  have h1 : coord v₂ 1 = U 5 3 1 := by funext t; cases t <;> simp [coord, v₂, U]
  have h2 : coord v₂ 2 = U 5 3 2 := by funext t; cases t <;> simp [coord, v₂, U]
  have h3 : coord v₂ 3 = U 5 3 3 := by funext t; cases t <;> simp [coord, v₂, U]
  have h4 : coord v₂ 4 = W 5 0 := by funext t; cases t <;> simp [coord, v₂, W]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inl ⟨0, by decide, h0⟩
    · exact Or.inl ⟨1, by decide, h1⟩
    · exact Or.inl ⟨2, by decide, h2⟩
    · exact Or.inl ⟨3, by decide, h3⟩
    · exact Or.inr ⟨0, by decide, h4⟩
  · intro j hj
    interval_cases j
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
    · exact ⟨2,h2⟩
    · exact ⟨3,h3⟩
  · intro j hj
    interval_cases j
    exact ⟨4,h4⟩

def z (i j : Fin 5) : V → ℂ := fun p => p i * p j

def Q₀ : System :=
  ![z 0 2 - z 1 1, z 3 3 - z 0 1 - z 0 0, z 0 4 - z 1 3,
    z 2 3 - z 1 4, z 3 4 - z 1 1 - z 0 1, z 4 4 - z 1 2 - z 1 1]

/- 扭三次曲线的锥面上再截一个二次型。最后两个是前三个的线性组合。 -/
def Q₂ : System :=
  ![z 0 2 - z 1 1, z 0 3 - z 1 2, z 1 3 - z 2 2, z 4 4 - z 2 3 - z 0 0,
    (z 0 2 - z 1 1) - (z 0 3 - z 1 2), (z 0 3 - z 1 2) - (z 1 3 - z 2 2)]

lemma zm (i j : Fin 5) : z i j ∈ sections (id : V → V) 2 :=
  step_mem i (coord_mem id j)

lemma forms₀ (r : Fin 6) : Q₀ r ∈ sections (id : V → V) 2 ∧ Q₀ r ≠ 0 := by
  constructor
  · fin_cases r <;> simp [Q₀] <;> repeat' first | apply Submodule.sub_mem | apply zm
  · intro h
    have hh := congrFun h ![2,3,5,7,11]
    fin_cases r <;> simp [Q₀,z] at hh <;> norm_num at hh

lemma forms₂ (r : Fin 6) : Q₂ r ∈ sections (id : V → V) 2 ∧ Q₂ r ≠ 0 := by
  constructor
  · fin_cases r <;> simp [Q₂] <;> repeat' first | apply Submodule.sub_mem | apply zm
  · intro h
    have hh := congrFun h ![2,3,5,7,11]
    fin_cases r <;> simp [Q₂,z] at hh <;> norm_num at hh

/- 一次部分没有关系，因而若消失理想由三个方程生成，二次部分至多三维。 -/
lemma linear_span {T : Type} (u : T → V) :
    sections u 1 ≤ Submodule.span ℂ (Set.range (coord u)) := by
  rw [sections, sections]
  apply iSup_le
  intro i
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  rw [map_smul, LinearMap.mul_apply', mul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma no_linear {T : Type} {u : T → V} (hd : finrank ℂ (sections u 1) = 5)
    {G : V → ℂ} (hG : G ∈ sections (id : V → V) 1) (hz : ∀ t, G (u t) = 0) :
    G = 0 := by
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range (coord u))) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have hi : LinearIndependent ℂ (coord u) := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    rw [Fintype.card_fin]
    exact hd.ge.trans (Submodule.finrank_mono (linear_span u))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (linear_span id hG)
  have he : ∑ i, c i • coord u i = 0 := by
    funext t
    have hh := congrFun hc (u t)
    rw [hz t] at hh
    simpa only [Finset.sum_apply, Pi.smul_apply, coord, id_eq, Pi.zero_apply] using hh
  have hzero := Fintype.linearIndependent_iff.mp hi c he
  rw [← hc]
  simp [hzero]

lemma nonCI {T : Type} {u : T → V} {Q : System}
    (h : Presentation Q u) (hd : finrank ℂ (sections u 1) = 5)
    (hi : LinearIndependent ℂ (fun i : Fin 4 => Q i.castSucc.castSucc)) :
    ¬ CompleteIntersection u := by
  classical
  rintro ⟨d,q,hq',gen⟩
  have hdeg (i : Fin 3) : 2 ≤ d i := by
    obtain ⟨hpos,hne,hm,hz⟩ := hq' i
    by_contra! hlt
    rw [show d i = 1 by omega] at hm
    exact hne (no_linear hd hm hz)
  have hq (G : V → ℂ) (hG : G ∈ sections (id : V → V) 2)
      (hz : ∀ t, G (u t) = 0) : G ∈ Submodule.span ℂ (Set.range q) := by
    obtain ⟨H,hH,hgen⟩ := gen 2 G hG hz
    rw [← hgen]
    apply Submodule.sum_mem
    intro i _
    have hm := (hH i).1
    rw [Nat.sub_eq_zero_of_le (hdeg i), sections] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    rw [← hc, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hs : Submodule.span ℂ (Set.range (fun i : Fin 4 => Q i.castSucc.castSucc)) ≤
      Submodule.span ℂ (Set.range q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hq _ (h.1 _).1 (fun t => (h.2.1 t).2.1 _)
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range q)) :=
    Module.Finite.span_of_finite _ (Set.finite_range q)
  have hl := (linearIndependent_iff_card_le_finrank_span.mp hi).trans
    (Submodule.finrank_mono hs)
  have hu := finrank_span_le_card (R := ℂ) (Set.range q)
  rw [Set.toFinset_card] at hu
  have hc := hl.trans (hu.trans (Fintype.card_range_le q))
  simp at hc

lemma indep₀ : LinearIndependent ℂ (fun i : Fin 4 => Q₀ i.castSucc.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg ![0,1,0,0,0]
  have e1 := congrFun hg ![0,0,0,1,0]
  have e2 := congrFun hg ![0,1,0,1,0]
  have e3 := congrFun hg ![0,0,1,1,0]
  norm_num [Fin.sum_univ_succ, Q₀, z, Fin.castSucc, Fin.succ] at e0 e1 e2 e3
  intro i
  fin_cases i <;> simp_all

lemma indep₂ : LinearIndependent ℂ (fun i : Fin 4 => Q₂ i.castSucc.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg ![0,1,0,0,0]
  have e1 := congrFun hg ![1,0,0,1,0]
  have e2 := congrFun hg ![0,0,1,0,0]
  have e3 := congrFun hg ![0,0,0,0,1]
  norm_num [Fin.sum_univ_succ, Q₂, z, Fin.castSucc, Fin.succ] at e0 e1 e2 e3
  intro i
  fin_cases i <;> simp_all

lemma zeros₀ (t : Points 1) (i : Fin 6) : Q₀ i (v₀ t) = 0 := by
  cases t with
  | none => fin_cases i <;> simp [Q₀, v₀, z]
  | some p =>
    rcases p with ⟨⟨x,y⟩,hy⟩
    change y^2 = x^1 + 1 at hy
    rw [pow_one] at hy
    fin_cases i <;> simp [Q₀, z, v₀]
    all_goals first | ring1 | linear_combination hy | linear_combination x * hy |
      linear_combination x^2 * hy

lemma zeros₂ (t : Points 5) (i : Fin 6) : Q₂ i (v₂ t) = 0 := by
  cases t with
  | none => fin_cases i <;> simp [Q₂, v₂, z]
  | some p =>
    rcases p with ⟨⟨x,y⟩,hy⟩
    change y^2 = x^5 + 1 at hy
    fin_cases i <;> simp [Q₂, z, v₂]
    all_goals first | ring1 | linear_combination hy

lemma smooth₀ (t : Points 1) : SmoothAt Q₀ (v₀ t) := by
  cases t with
  | none =>
    refine ⟨2,4,?_⟩
    intro w hw h2 h4
    have e0 := hw 0
    have e3 := hw 3
    have e5 := hw 5
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val, Q₀, z, v₀, h2, h4] at e0 e3 e5
    have h0 : w 0 = 0 := by linear_combination e0
    have h3 : w 3 = 0 := by linear_combination e3
    have h1 : w 1 = 0 := by linear_combination -e5
    funext i
    fin_cases i <;> assumption
  | some p =>
    rcases p with ⟨⟨x,y⟩,hy⟩
    refine ⟨0,3,?_⟩
    intro w hw h0 h3
    have e0 := hw 0
    have e1 := hw 1
    have e2 := hw 2
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val, Q₀, z, v₀, h0, h3] at e0 e1 e2
    have h1 : w 1 = 0 := by linear_combination -e1
    have h2 : w 2 = 0 := by linear_combination e0 + 2*x*h1
    have h4 : w 4 = 0 := by linear_combination e2 + y*h1
    funext i
    fin_cases i <;> assumption

lemma smooth₂_aff (x y : ℂ) (hy : y^2 = x^5+1) :
    SmoothAt Q₂ ![1,x,x^2,x^3,y] := by
  refine ⟨0, if y = 0 then 4 else 1, ?_⟩
  intro w hw h0 hj
  have e0 := hw 0
  have e1 := hw 1
  have e3 := hw 3
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val, Q₂,z,h0] at e0 e1 e3
  have l2 : w 2 = 2*x*w 1 := by linear_combination e0
  have l3 : w 3 = 3*x^2*w 1 := by linear_combination e1 + x*l2
  have l4 : 2*y*w 4 = 5*x^4*w 1 := by linear_combination e3 + x^3*l2 + x^2*l3
  have both : w 1 = 0 ∧ w 4 = 0 := by
    by_cases h : y = 0
    · rw [if_pos h] at hj
      have hx : x ≠ 0 := by intro he; simp [h,he] at hy
      rw [h, mul_zero, zero_mul] at l4
      exact ⟨(mul_eq_zero.mp l4.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)), hj⟩
    · rw [if_neg h] at hj
      rw [hj,mul_zero] at l4
      exact ⟨hj,(mul_eq_zero.mp l4).resolve_left (mul_ne_zero (by norm_num) h)⟩
  rw [both.1, mul_zero] at l2 l3
  funext i
  fin_cases i <;> simp [h0, both.1, both.2, l2, l3]

lemma smooth₂ (t : Points 5) : SmoothAt Q₂ (v₂ t) := by
  cases t with
  | some p => exact smooth₂_aff p.val.1 p.val.2 p.property
  | none =>
    refine ⟨3,4,?_⟩
    intro w hw h3 h4
    have e1 := hw 1
    have e2 := hw 2
    have e3 := hw 3
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val, Q₂, z, v₂, h3, h4] at e1 e2 e3
    have h0 : w 0 = 0 := by linear_combination e1
    have h1 : w 1 = 0 := by linear_combination e2
    have h2 : w 2 = 0 := by linear_combination -e3
    funext i
    fin_cases i <;> assumption

/- 仿射图的归一化。在超平面 p₀ = 0 上单独解方程。 -/
lemma scale {n : ℕ} {f : V → ℂ} (h : f ∈ sections (id : V → V) n)
    (c : ℂ) (p : V) : f (c • p) = c^n * f p := by
  induction n generalizing f with
  | zero =>
    rw [sections] at h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    simp
  | succ n ih =>
    rw [sections] at h
    refine Submodule.iSup_induction _ (motive := fun x => x (c • p) = c^(n+1) * x p)
      h ?_ ?_ ?_
    · rintro i _ ⟨g,hg,rfl⟩
      simp only [LinearMap.mul_apply', Pi.mul_apply, coord, id_eq, Pi.smul_apply,
        smul_eq_mul, ih hg, pow_succ]
      ring
    · simp
    · intro x y hx hy
      simp only [Pi.add_apply, hx, hy, mul_add]

lemma normalize {T : Type} {u : T → V} {Q : System}
    (hq : ∀ i, Q i ∈ sections (id : V → V) 2 ∧ Q i ≠ 0)
    (aff : ∀ q : V, q 0 = 1 → (∀ i, Q i q = 0) → ∃ t, q = u t)
    (p : V) (h0 : p 0 ≠ 0) (h : ∀ i, Q i p = 0) : ∃ t, ∃ c : ℂ, p = c • u t := by
  obtain ⟨t, ht⟩ := aff ((p 0)⁻¹ • p) (by simp [h0])
    (fun i => by rw [scale (hq i).1, h i, mul_zero])
  exact ⟨t, p 0, by rw [← ht, smul_inv_smul₀ h0]⟩

lemma aff₀ (p : V) (h0 : p 0 = 1) (h : ∀ i, Q₀ i p = 0) : ∃ t, p = v₀ t := by
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  simp only [Q₀, Matrix.cons_val, Pi.sub_apply, z, h0] at e0 e1 e2
  have hy : p 3 ^ 2 = p 1 ^ 1 + 1 := by linear_combination e1
  refine ⟨some ⟨(p 1,p 3),hy⟩, ?_⟩
  have h2 : p 2 = p 1 ^ 2 := by linear_combination e0
  have h4 : p 4 = p 1 * p 3 := by linear_combination e2
  funext i
  fin_cases i <;> simp [v₀, h0, h2, h4]

lemma aff₂ (p : V) (h0 : p 0 = 1) (h : ∀ i, Q₂ i p = 0) : ∃ t, p = v₂ t := by
  have e0 := h 0
  have e1 := h 1
  have e3 := h 3
  simp only [Q₂, Matrix.cons_val, Pi.sub_apply, z, h0] at e0 e1 e3
  have h2 : p 2 = p 1 ^ 2 := by linear_combination e0
  have h3 : p 3 = p 1 ^ 3 := by linear_combination e1 + p 1*h2
  rw [h2,h3] at e3
  have hy : p 4 ^ 2 = p 1 ^ 5 + 1 := by linear_combination e3
  refine ⟨some ⟨(p 1,p 4),hy⟩, ?_⟩
  funext i
  fin_cases i <;> simp [v₂, h0, h2, h3]

lemma present₀ : Presentation Q₀ v₀ := by
  refine ⟨forms₀, fun t => ⟨?_, zeros₀ t, smooth₀ t⟩, ?_⟩
  · intro he
    cases t with
    | none => simpa [v₀] using congrFun he 2
    | some p => simpa [v₀] using congrFun he 0
  · intro p _ h
    by_cases h0 : p 0 = 0
    · have e0 := h 0
      have e1 := h 1
      have e5 := h 5
      simp [Q₀,z,h0] at e0 e1
      have h1 : p 1 = 0 := by simpa using e0
      have h3 : p 3 = 0 := by simpa using e1
      have h4 : p 4 = 0 := by simpa [Q₀,z,h1] using e5
      refine ⟨none,p 2,?_⟩
      funext i
      fin_cases i <;> simp [v₀,h0,h1,h3,h4]
    · exact normalize forms₀ aff₀ p h0 h

lemma present₂ : Presentation Q₂ v₂ := by
  refine ⟨forms₂, fun t => ⟨?_, zeros₂ t, smooth₂ t⟩, ?_⟩
  · intro he
    cases t with
    | none => simpa [v₂] using congrFun he 3
    | some p => simpa [v₂] using congrFun he 0
  · intro p _ h
    by_cases h0 : p 0 = 0
    · have h1 : p 1 = 0 := by simpa [Q₂,z,h0] using h 0
      have h2 : p 2 = 0 := by simpa [Q₂,z,h1] using h 2
      have h4 : p 4 = 0 := by simpa [Q₂,z,h0,h2] using h 3
      refine ⟨none,p 3,?_⟩
      funext i
      fin_cases i <;> simp [v₂,h0,h1,h2,h4]
    · exact normalize forms₂ aff₂ p h0 h

lemma rational : Realized 0 := by
  have hk : Odd 1 := ⟨0, rfl⟩
  refine ⟨Q₀, Points 1, v₀, present₀, integral model₀ hk,
    nonCI present₀ ?_ indep₀, genus model₀ hk 0 rfl⟩
  rw [first model₀, dim_block hk]

lemma hyperelliptic : Realized 2 := by
  have hk : Odd 5 := ⟨2, rfl⟩
  refine ⟨Q₂, Points 5, v₂, present₂, integral model₂ hk,
    nonCI present₂ ?_ indep₂, genus model₂ hk 2 rfl⟩
  rw [first model₂, dim_block hk]

end TwoCovers
end

theorem OMA.solution : type_of% @OMA.S_mo_114483_c2.main :=
  ⟨0, 2, TwoCovers.rational, TwoCovers.hyperelliptic, by decide⟩
