import OMAStatements.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2

/-!
根据 Zhiqiang Xu 的三正则反例 (arXiv:2609.15591)。
这里用二次型的试探向量代替逆矩阵，用根的度为二的有限图封住树的末端。
所有估计都在略大于 2√2 的有理数 R 处进行。
-/
noncomputable section
open scoped Classical
open Matrix OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2
namespace Cubic

def R : ℝ := 28285 / 10000

structure Net where
  V : Type
  [ft : Fintype V]
  r : V
  edge : V → V → Prop
  sym : ∀ i j, edge i j → edge j i
  ir : ∀ i, ¬edge i i

instance (C : Net) : Fintype C.V := C.ft

structure Sign (V : Type) where
  w : V → V → ℝ
  pm : ∀ i j, w i j = 1 ∨ w i j = -1
  sym : ∀ i j, w i j = w j i

def Sign.res {V W : Type} (s : Sign V) (f : W → V) : Sign W :=
  ⟨fun i j => s.w (f i) (f j), fun _ _ => s.pm _ _, fun _ _ => s.sym _ _⟩

variable (A B : Net)

def deg (i : A.V) : ℕ := ∑ j, if A.edge i j then 1 else 0

/-- 根的度为二，其余顶点的度均为三。 -/
def Branch : Prop := ∀ i, deg A i + (if i = A.r then 1 else 0) = 3

def Q (s : Sign A.V) (t : ℝ) (x : A.V → ℝ) : ℝ :=
  R * (∑ i, x i * x i) -
  t * ∑ i, x i * ∑ j, (if A.edge i j then s.w i j else 0) * x j

/-- 增加从 a 到第二棵分支根的边，保留第一棵的根。 -/
abbrev link (a : A.V) : Net where
  V := A.V ⊕ B.V
  r := .inl A.r
  edge
    | .inl i, .inl j => A.edge i j
    | .inr i, .inr j => B.edge i j
    | .inl i, .inr j => i = a ∧ j = B.r
    | .inr j, .inl i => j = B.r ∧ i = a
  sym := by
    rintro (i|i) (j|j) h
    · exact A.sym _ _ h
    · exact And.symm h
    · exact And.symm h
    · exact B.sym _ _ h
  ir := by
    rintro (i|i)
    · exact A.ir i
    · exact B.ir i

open Sum
variable (a : A.V)

lemma degL (i : A.V) :
    deg (link A B a) (inl i) = deg A i + if i = a then 1 else 0 := by
  simp only [deg, link, Fintype.sum_sum_type]
  by_cases h : i = a <;> simp [h]

lemma degR (i : B.V) :
    deg (link A B a) (inr i) = deg B i + if i = B.r then 1 else 0 := by
  simp only [deg, link, Fintype.sum_sum_type]
  by_cases h : i = B.r <;> simp [h, Nat.add_comm]

lemma qLink (s : Sign (link A B a).V) (t : ℝ) (x : A.V → ℝ) (y : B.V → ℝ) :
    Q (link A B a) s t (Sum.elim x y) =
    Q A (s.res inl) t x + Q B (s.res inr) t y -
    2 * t * s.w (inl a) (inr B.r) * x a * y B.r := by
  have l (i : A.V) :
      (∑ j : B.V, (@ite ℝ (i = a ∧ j = B.r) (Classical.propDecidable _) (s.w (inl i) (inr j)) 0) * y j) =
      if i = a then s.w (inl i) (inr B.r) * y B.r else 0 := by
    by_cases h : i = a <;> simp [h, ite_mul]
  have r (i : B.V) :
      (∑ j : A.V, (@ite ℝ (i = B.r ∧ j = a) (Classical.propDecidable _) (s.w (inr i) (inl j)) 0) * x j) =
      if i = B.r then s.w (inr i) (inl a) * x a else 0 := by
    by_cases h : i = B.r <;> simp [h, ite_mul]
  simp only [Q, link, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sign.res,
    l, r, mul_add, Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [s.sym (inr B.r) (inl a)]
  ring

abbrev dot : Net where
  V := Unit
  r := ()
  edge _ _ := False
  sym := by simp
  ir := by simp

abbrev tri : Net where
  V := Fin 3
  r := 0
  edge i j := i ≠ j
  sym := fun _ _ h => Ne.symm h
  ir := fun _ => not_not.mpr rfl

/-- 从 K₅ 删去 01、02、34 三条边，留下一个可供拼接的根。 -/
abbrev cap : Net where
  V := Fin 5
  r := 0
  edge i j := i ≠ j ∧ ¬ ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨
    (j = 0 ∧ (i = 1 ∨ i = 2)) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
  sym := by intro i j; grind
  ir := by simp

lemma capB : Branch cap := by
  intro i
  change Fin 5 at i
  fin_cases i <;> simp only [deg, cap, Fin.sum_univ_succ] <;> simp +decide

abbrev fork := link (link dot A ()) B (inl ())
abbrev bud := link (link tri A 1) B (inl 2)

lemma forkB (ha : Branch A) (hb : Branch B) : Branch (fork A B) := by
  unfold fork
  rintro ((i|i)|i)
  · change Unit at i
    cases i
    rw [degL, degL]
    simp [link, deg, dot]
  · rw [degL, degR]
    simpa [link] using ha i
  · rw [degR]
    simpa [link] using hb i

lemma budB (ha : Branch A) (hb : Branch B) : Branch (bud A B) := by
  unfold bud
  rintro ((i|i)|i)
  · rw [degL, degL]
    change Fin 3 at i
    fin_cases i <;> simp only [link, deg, tri, Fin.sum_univ_succ] <;> simp +decide
  · rw [degL, degR]
    simpa [link] using ha i
  · rw [degR]
    simpa [link] using hb i

/-- 在根上施加任意外力 z 后，能量至多为 -g z²。 -/
def Gain (s : Sign A.V) (t g : ℝ) : Prop :=
  ∀ z : ℝ, ∃ x, Q A s t x - 2 * z * x A.r ≤ -g * z^2

def PM (t : ℝ) := t = 1 ∨ t = -1

lemma testLink (s : Sign (link A B a).V) {t g : ℝ}
    (ht : PM t) (h : Gain B (s.res inr) t g) (x : A.V → ℝ) :
    ∃ y, Q (link A B a) s t (Sum.elim x y) ≤ Q A (s.res inl) t x - g * (x a)^2 := by
  obtain ⟨y, hy⟩ := h (t * s.w (inl a) (inr B.r) * x a)
  refine ⟨y, ?_⟩
  rw [qLink]
  have e : (t * s.w (inl a) (inr B.r) * x a)^2 = (x a)^2 := by
    rcases ht with rfl|rfl <;> rcases s.pm (inl a) (inr B.r) with h1|h1 <;> rw [h1] <;> ring
  rw [e] at hy
  linarith only [hy]

lemma testTwo (C : Net) (b c : C.V)
    (s : Sign (link (link C A b) B (inl c)).V) {t g f : ℝ} (ht : PM t)
    (ha : Gain A ((s.res inl).res inr) t g)
    (hb : Gain B (s.res inr) t f) (x : C.V → ℝ) :
    ∃ u : (link (link C A b) B (inl c)).V → ℝ, u (inl (inl C.r)) = x C.r ∧
      Q (link (link C A b) B (inl c)) s t u ≤
      Q C ((s.res inl).res inl) t x - g * (x b)^2 - f * (x c)^2 := by
  obtain ⟨y, hy⟩ := testLink C A b (s.res inl) ht ha x
  obtain ⟨z, hz⟩ := testLink _ B (inl c) s ht hb (Sum.elim x y)
  exact ⟨Sum.elim (Sum.elim x y) z, rfl, hz.trans (sub_le_sub hy le_rfl)⟩

lemma forkTest (s : Sign (fork A B).V) {t g f : ℝ} (ht : PM t)
    (ha : Gain A ((s.res inl).res inr) t g)
    (hb : Gain B (s.res inr) t f) (w : ℝ) :
    ∃ u, u (fork A B).r = w ∧ Q (fork A B) s t u ≤ (R - g - f) * w^2 := by
  obtain ⟨u, hu, h⟩ := testTwo A B dot () () s ht ha hb (fun _ => w)
  refine ⟨u, hu, h.trans ?_⟩
  simp [Q, dot]
  exact le_of_eq (by ring)

lemma forkGain (s : Sign (fork A B).V) {t g f : ℝ} (ht : PM t)
    (ha : Gain A ((s.res inl).res inr) t g)
    (hb : Gain B (s.res inr) t f) (k m : ℝ)
    (hc : m ≤ 2*k - (R - g - f)*k^2) :
    Gain (fork A B) s t m := by
  intro z
  obtain ⟨u, hu, h⟩ := forkTest A B s ht ha hb (k*z)
  refine ⟨u, ?_⟩
  rw [hu]
  linarith only [h, mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

def Uniform (g : ℝ) := ∀ s t, PM t → Gain A s t g

/-- 取 k = 7/10。增益达到 7/10 以前，每层至少增加 1/100000。 -/
lemma treeAux (n : ℕ) (hn : n ≤ 70000) :
    ∃ C, Branch C ∧ Uniform C (n / 100000) := by
  induction n with
  | zero =>
    refine ⟨cap, capB, ?_⟩
    intro s t _ z
    exact ⟨fun _ => 0, by simp [Q]⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih (by omega)
    refine ⟨fork C C, forkB C C hC hC, ?_⟩
    intro s t ht
    apply forkGain C C s ht (h _ t ht) (h _ t ht) (7/10)
    have hle : (n : ℝ) ≤ 70000 := by exact_mod_cast (show n ≤ 70000 by omega)
    rw [Nat.cast_succ]
    unfold R
    linarith

lemma tree : ∃ C, Branch C ∧ Uniform C (7 / 10) := by
  convert treeAux 70000 le_rfl using 1
  norm_num

/-- 三角形唯一的符号不变量是三条边的符号之积。 -/
def parity (s : Sign tri.V) := s.w 0 1 * s.w 0 2 * s.w 1 2

def trial (s : Sign tri.V) (t x y : ℝ) : Fin 3 → ℝ :=
  ![x, t * s.w 0 1 * y, t * s.w 0 2 * y]

lemma triCalc (s : Sign tri.V) {t : ℝ} (ht : PM t) (x y : ℝ) :
    let v := trial s t x y
    Q tri s t v - 7/10 * (v 1)^2 - 7/10 * (v 2)^2 =
      R*x^2 + 2*(R - 7/10 - t*parity s)*y^2 - 4*x*y := by
  dsimp only
  simp only [Q, tri, Fin.sum_univ_three]
  simp +decide [trial, parity]
  rw [s.sym 1 0, s.sym 2 0, s.sym 2 1]
  rcases ht with rfl|rfl <;>
    rcases s.pm 0 1 with e|e <;> rcases s.pm 0 2 with f|f <;>
    rw [e, f] <;> ring

lemma budGain (ha : Uniform A (7/10)) (s : Sign (bud A A).V)
    {t : ℝ} (ht : PM t) (x y m : ℝ)
    (hc : m ≤ 2*x - (R*x^2 + 2*(R - 7/10 - t*parity ((s.res inl).res inl))*y^2 - 4*x*y)) :
    Gain (bud A A) s t m := by
  intro z
  let S := (s.res inl).res inl
  obtain ⟨u, hu, h⟩ := testTwo A A tri 1 2 s ht (ha _ t ht) (ha _ t ht)
    (trial S t (x*z) (y*z))
  rw [triCalc S ht] at h
  refine ⟨u, ?_⟩
  change u (bud A A).r = x*z at hu
  rw [hu]
  change Q (bud A A) s t u ≤ R*(x*z)^2 + 2*(R - 7/10 - t*parity S)*(y*z)^2 - 4*(x*z)*(y*z) at h
  dsimp only [S] at h
  linarith only [h, mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

/-- 同一签名下两个方向的增益之和至少为 c。 -/
def Both (c : ℝ) := ∀ s, ∃ a b, Gain A s 1 a ∧ Gain A s (-1) b ∧ c ≤ a+b

/-- 三角形的符号决定哪一侧取得 0.845，另一侧保证 0.595。 -/
lemma seed (h : Uniform A (7/10)) : Both (fork (bud A A) A) (144/100) := by
  intro s
  let u : Sign (bud A A).V := (s.res inl).res inr
  let v : Sign tri.V := (u.res inl).res inl
  have high (t : ℝ) (ht : PM t) (e : t * parity v = 1) :
      Gain (fork (bud A A) A) s t (845/1000) := by
    have g : Gain (bud A A) u t (946/1000) := by
      apply budGain A h u ht (95/100) (84/100)
      dsimp only [v] at e
      rw [e]
      norm_num [R]
    exact forkGain _ _ s ht g (h _ t ht) (84/100) _ (by norm_num [R])
  have low (t : ℝ) (ht : PM t) (e : t * parity v = -1) :
      Gain (fork (bud A A) A) s t (595/1000) := by
    have g : Gain (bud A A) u t (456/1000) := by
      apply budGain A h u ht (45/100) (15/100)
      dsimp only [v] at e
      rw [e]
      norm_num [R]
    exact forkGain _ _ s ht g (h _ t ht) (60/100) _ (by norm_num [R])
  have pm : PM (parity v) := by
    unfold parity PM
    rcases v.pm 0 1 with p|p <;> rcases v.pm 0 2 with q|q <;>
      rcases v.pm 1 2 with r|r <;> norm_num [p,q,r]
  rcases pm with e|e
  · exact ⟨_, _, high 1 (.inl rfl) (by simp [e]), low (-1) (.inr rfl) (by simp [e]), by norm_num⟩
  · exact ⟨_, _, low 1 (.inl rfl) (by simp [e]), high (-1) (.inr rfl) (by simp [e]), by norm_num⟩

/-- 取 k = 0.72。两份分支可有完全不同的签名，估计只用各自的增益和。 -/
lemma grow {c : ℝ} (hc : 144/100 ≤ c) (h : Both A c) :
    Both (fork A A) (c + 1/10000) := by
  intro s
  obtain ⟨a,b,ha,hb,hab⟩ := h ((s.res inl).res inr)
  obtain ⟨d,e,hd,he,hde⟩ := h (s.res inr)
  refine ⟨_, _, forkGain A A s (Or.inl rfl) ha hd (72/100) _ le_rfl,
    forkGain A A s (Or.inr rfl) hb he (72/100) _ le_rfl, ?_⟩
  unfold R
  linarith

lemma large (n : ℕ) : ∃ C, Branch C ∧ Both C (144/100 + n/10000) := by
  induction n with
  | zero =>
    obtain ⟨C, hc, h⟩ := tree
    refine ⟨_, forkB _ _ (budB C C hc hc) hc, ?_⟩
    simpa using seed C h
  | succ n ih =>
    obtain ⟨C, hc, h⟩ := ih
    refine ⟨_, forkB C C hc hc, ?_⟩
    rw [Nat.cast_succ, add_div, ← add_assoc]
    exact grow C (by simp; positivity) h

lemma closeReg (ha : Branch A) (hb : Branch B) :
    ∀ i, deg (link A B A.r) i = 3 := by
  rintro (i|i)
  · rw [degL]; exact ha i
  · rw [degR]; exact hb i

lemma upper (s : Sign (link A B A.r).V) {t g : ℝ} (ht : PM t)
    (h : Gain B (s.res inr) t g)
    (hQ : ∀ x, 0 ≤ Q (link A B A.r) s t x) : g ≤ R := by
  let x : A.V → ℝ := fun i => if i = A.r then 1 else 0
  have hx : x A.r = 1 := by simp [x]
  have he : Q A (s.res inl) t x = R := by
    simp [Q, x, ite_mul, mul_ite]
    right
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : j = A.r
    · subst j
      simp [A.ir]
    · simp [e]
  obtain ⟨y, hy⟩ := testLink A B A.r s ht h x
  rw [he, hx] at hy
  linarith only [hy, hQ (Sum.elim x y)]

/-- 封口后若两个二次型均半正定，各侧增益都不超过 R，与增益和超过 2R 矛盾。 -/
lemma obstruction :
    ∃ C, (∀ i, deg C i = 3) ∧ ¬ ∃ s, ∀ t, PM t → ∀ x, 0 ≤ Q C s t x := by
  obtain ⟨C, hc, h⟩ := large 50000
  refine ⟨_, closeReg cap C capB hc, ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨a,b,ha,hb,hab⟩ := h (s.res inr)
  have h₁ := upper cap C s (Or.inl rfl) ha (hs _ (Or.inl rfl))
  have h₂ := upper cap C s (Or.inr rfl) hb (hs _ (Or.inr rfl))
  norm_num [R] at h₁ h₂ hab
  linarith

lemma spectral {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (h : M.IsHermitian) (hb : ∀ i, |h.eigenvalues i| ≤ 2 * Real.sqrt 2)
    {t : ℝ} (ht : PM t) (x : V → ℝ) :
    0 ≤ R * (x ⬝ᵥ x) - t * (x ⬝ᵥ M *ᵥ x) := by
  have hr : 2 * Real.sqrt 2 ≤ R := by
    have hs : Real.sqrt 2 ≤ R/2 := Real.sqrt_le_iff.mpr (by norm_num [R])
    linarith
  let D : Matrix V V ℝ := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hd : (R • (1 : Matrix V V ℝ) - t • D).PosSemidef := by
    unfold D
    rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    have hl := abs_le.mp ((hb i).trans hr)
    change 0 ≤ R * 1 - t * h.eigenvalues i
    rcases ht with rfl|rfl <;> linarith
  have hm : (R • (1 : Matrix V V ℝ) - t • M).PosSemidef := by
    let U := h.eigenvectorUnitary
    have he : (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U) D = M := h.spectral_theorem.symm
    have hpos : ((Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U) (R • 1 - t • D)).PosSemidef := by
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      exact hd.mul_mul_conjTranspose_same _
    rwa [map_sub, map_smul, map_smul, map_one, he] at hpos
  have hx := hm.dotProduct_mulVec_nonneg x
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] using hx

def graph : SimpleGraph A.V where
  Adj := A.edge
  symm := ⟨fun {i j} => A.sym i j⟩
  loopless := ⟨A.ir⟩

lemma regular (ha : ∀ i, deg A i = 3) : (graph A).IsRegularOfDegree 3 := by
  intro i
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have e : (graph A).neighborFinset i = Finset.univ.filter (fun j => A.edge i j) := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp [graph]
  rw [e, Finset.card_filter]
  exact ha i

end Cubic

open Cubic

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2.main) := by
  intro conjecture
  obtain ⟨C, hc, hbad⟩ := obstruction
  obtain ⟨w, hw, hs, h, he⟩ := conjecture C.V (graph C) 3 (by decide) (regular C hc)
  apply hbad
  refine ⟨⟨w, hw, hs⟩, ?_⟩
  intro t ht x
  norm_num at he
  exact spectral h he ht x
