import OMAStatements.S_mo_134092_c2

open OMA.S_mo_134092_c2 Matrix
open scoped Matrix

namespace BinaryCG

variable {m n k : ℕ}

lemma save_eq {α : Type} (f : Fin n → α) : save f = f := by
  funext i
  simp [save]

lemma batch_out {α : Type} (f : Fin n → Work α) : (batch f).out = fun i => (f i).out := by
  simp only [batch, save_eq]

lemma batch_ops {α : Type} (f : Fin n → Work α) : (batch f).ops = ∑ i, (f i).ops := by
  simp only [batch, save_eq]

lemma bit_word (f : Fin k → Bool) (j : Fin k) :
    (BitVec.ofFin (word f)).getLsbD j.val = f j := by
  rw [word, BitVec.ofFin_toFin, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, j.isLt]

lemma rectangular (f : ℕ → ℚ) (B k : ℕ) :
    (∑ b : Fin B, ∑ j : Fin k, f (b.val * k + j.val)) = ∑ i ∈ Finset.range (B * k), f i := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc, Nat.succ_mul, Finset.sum_range_add]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [Fin.sum_univ_eq_sum_range (fun j => f (B * k + j))]

lemma cut (hk : 0 < k) (v : Vec n) :
    (∑ b : Fin (blocks n k), ∑ j : Fin k, pad 0 v (b.val * k + j.val)) = ∑ i, v i := by
  rw [rectangular, Finset.sum_fin_eq_sum_range v]
  have h : n ≤ blocks n k * k := by
    rw [blocks, mul_comm]
    exact (Nat.lt_mul_div_succ n hk).le
  symm
  apply Finset.sum_subset (Finset.range_mono h) (f := pad 0 v)
  intro i _ hi
  simp only [Finset.mem_range] at hi
  simp [pad, hi]

def mat (A : Bits m n) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => if A i j then 1 else 0

lemma mv_eq (hk : 0 < k) (A : Bits m n) (v : Vec n) :
    (mv (pack k A).out v).out = mat A *ᵥ v := by
  funext i
  simp only [mv, pack, tables, batch_out, bit_word]
  refine Eq.trans ?_ (cut hk (fun j => mat A i j * v j))
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : b.val * k + j.val < n
  · simp [pad, h, mat, ite_mul]
  · simp [pad, h]

lemma dot_eq (x y : Vec m) : (dot x y).out = x ⬝ᵥ y := rfl

lemma update_eq (x : Vec m) (a : ℚ) (y : Vec m) : (update x a y).out = x - a • y := by
  rw [update, batch_out]
  rfl

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ

def nextCG (A : Mat m n) (r : Vec m) (p : Vec n) : Vec m × Vec n :=
  let q := A *ᵥ p
  let r' := r - ((q ⬝ᵥ r) / (q ⬝ᵥ q)) • q
  let t := Aᵀ *ᵥ r'
  (r', t - ((q ⬝ᵥ (A *ᵥ t)) / (q ⬝ᵥ q)) • p)

def tr (A : Bits m n) : Bits n m := fun j i => A i j

lemma mat_tr (A : Bits m n) : mat (tr A) = (mat A)ᵀ := rfl

lemma step_eq (hk : 0 < k) (A : Bits m n) (s : Vec m × Vec n) :
    (step (pack k A).out (pack k (tr A)).out s).out = nextCG (mat A) s.1 s.2 := by
  simp only [step, mv_eq hk, dot_eq, update_eq, mat_tr, nextCG]

/- U 是已经消去的搜索方向张成的子空间。下一轮将它扩张一维。 -/
abbrev Space (n : ℕ) := Submodule ℚ (Vec n)

def extend (U : Space n) (p : Vec n) : Space n := U ⊔ Submodule.span ℚ {p}

lemma incl (U : Space n) (p : Vec n) : U ≤ extend U p := le_sup_left

lemma new_mem (U : Space n) (p : Vec n) : p ∈ extend U p :=
  (show Submodule.span ℚ {p} ≤ extend U p from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton p))

lemma decomp {U : Space n} {p x : Vec n} (hx : x ∈ extend U p) :
    ∃ u ∈ U, ∃ a : ℚ, x = u + a • p := by
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨u, hu, a, e.symm⟩

lemma adj (A : Mat m n) (x : Vec n) (y : Vec m) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_transpose_mulVec, dotProduct_comm]

structure Front (A : Mat m n) (r : Vec m) (p : Vec n) (U : Space n) : Prop where
  orth : ∀ x ∈ U, (A *ᵥ x) ⬝ᵥ r = 0
  conj : ∀ x ∈ U, (A *ᵥ x) ⬝ᵥ (A *ᵥ p) = 0
  dir : p - Aᵀ *ᵥ r ∈ U
  closed : ∀ x ∈ U, Aᵀ *ᵥ (A *ᵥ x) ∈ extend U p

variable {A : Mat m n} {r : Vec m} {p : Vec n} {U : Space n}

lemma Front.progress (h : Front A r p U) (hs : Aᵀ *ᵥ r ≠ 0) :
    (A *ᵥ p) ⬝ᵥ r ≠ 0 := by
  have e := h.orth _ h.dir
  rw [mulVec_sub, sub_dotProduct, adj A (Aᵀ *ᵥ r), sub_eq_zero] at e
  rw [e]
  exact mt dotProduct_self_eq_zero.mp hs

lemma Front.growth (h : Front A r p U) (hs : Aᵀ *ᵥ r ≠ 0) :
    Module.finrank ℚ U < Module.finrank ℚ (extend U p) := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (incl U p) (fun he => h.progress hs (h.orth _ (he (new_mem U p))))

lemma Front.advance (h : Front A r p U) (hs : Aᵀ *ᵥ r ≠ 0) :
    Front A (nextCG A r p).1 (nextCG A r p).2 (extend U p) := by
  let q := A *ᵥ p
  let a := (q ⬝ᵥ r) / (q ⬝ᵥ q)
  let r' := r - a • q
  let t := Aᵀ *ᵥ r'
  let b := (q ⬝ᵥ (A *ᵥ t)) / (q ⬝ᵥ q)
  let p' := t - b • p
  let V := extend U p
  let W := extend V p'
  change Front A r' p' V
  have hqr : q ⬝ᵥ r ≠ 0 := h.progress hs
  have hd : q ⬝ᵥ q ≠ 0 := by
    intro hz
    apply hqr
    rw [dotProduct_self_eq_zero.mp hz, zero_dotProduct]
  have ha : a ≠ 0 := div_ne_zero hqr hd
  have hp : p ∈ V := new_mem U p
  have hq : q ⬝ᵥ r' = 0 := by
    rw [show r' = r - a • q from rfl, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm
  have ho : ∀ x ∈ V, (A *ᵥ x) ⬝ᵥ r' = 0 := by
    intro x hx
    obtain ⟨u, hu, c, rfl⟩ := decomp hx
    have eu : (A *ᵥ u) ⬝ᵥ r' = 0 := by
      change (A *ᵥ u) ⬝ᵥ (r - a • (A *ᵥ p)) = 0
      rw [dotProduct_sub, dotProduct_smul, h.orth u hu, h.conj u hu, smul_zero, sub_zero]
    rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, eu, hq, smul_zero, add_zero]
  have hqp : q ⬝ᵥ (A *ᵥ p') = 0 := by
    change q ⬝ᵥ (A *ᵥ (t - b • p)) = 0
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm
  have hd' : p' - t ∈ V := by
    rw [show p' = t - b • p from rfl, sub_right_comm, sub_self, zero_sub]
    exact V.neg_mem (V.smul_mem b hp)
  refine ⟨ho, ?_, hd', ?_⟩
  · intro x hx
    obtain ⟨u, hu, c, rfl⟩ := decomp hx
    have eu : (A *ᵥ u) ⬝ᵥ (A *ᵥ t) = 0 := by
      rw [dotProduct_comm, adj, dotProduct_comm]
      exact (adj A _ r').symm.trans (ho _ (h.closed u hu))
    have eu' : (A *ᵥ u) ⬝ᵥ (A *ᵥ p') = 0 := by
      change (A *ᵥ u) ⬝ᵥ (A *ᵥ (t - b • p)) = 0
      rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, eu, h.conj u hu,
        smul_zero, sub_zero]
    rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, eu', hqp, smul_zero, add_zero]
  · intro x hx
    obtain ⟨u, hu, c, rfl⟩ := decomp hx
    have ht : t ∈ W := by
      have e := W.sub_mem (new_mem V p') (incl V p' hd')
      rwa [sub_sub_cancel] at e
    have hs' : Aᵀ *ᵥ r ∈ V := by
      have e := V.sub_mem hp (incl U p h.dir)
      rwa [sub_sub_cancel] at e
    have hh : Aᵀ *ᵥ q ∈ W := by
      apply (W.smul_mem_iff ha).mp
      have e := W.sub_mem (incl V p' hs') ht
      change Aᵀ *ᵥ r - Aᵀ *ᵥ (r - a • q) ∈ W at e
      rwa [mulVec_sub, mulVec_smul, sub_sub_cancel] at e
    rw [mulVec_add, mulVec_smul, mulVec_add, mulVec_smul]
    exact W.add_mem (incl V p' (h.closed u hu)) (W.smul_mem c hh)

def Good (A : Mat m n) (y : Vec m) (i : ℕ) (s : Vec m × Vec n) : Prop :=
  (∃ x, s.1 = y - A *ᵥ x) ∧
  (Aᵀ *ᵥ s.1 = 0 ∨ ∃ U : Space n, i ≤ Module.finrank ℚ U ∧ Front A s.1 s.2 U)

lemma good_start (A : Mat m n) (y : Vec m) :
    Good A y 0 (y, Aᵀ *ᵥ y) := by
  refine ⟨⟨0, by simp⟩, Or.inr ⟨⊥, Nat.zero_le _, ?_⟩⟩
  constructor
  · simp
  · simp
  · simp
  · simp

lemma good_next {y : Vec m} {i : ℕ} (h : Good A y i (r,p)) :
    Good A y (i + 1) (nextCG A r p) := by
  obtain ⟨⟨x, hx⟩, hc⟩ := h
  change r = y - A *ᵥ x at hx
  constructor
  · let q := A *ᵥ p
    let a := (q ⬝ᵥ r) / (q ⬝ᵥ q)
    refine ⟨x + a • p, ?_⟩
    change r - a • (A *ᵥ p) = y - A *ᵥ (x + a • p)
    rw [mulVec_add, mulVec_smul, ← sub_sub, hx]
  · by_cases hs : Aᵀ *ᵥ r = 0
    · left
      have he : (A *ᵥ p) ⬝ᵥ r = 0 := by rw [adj, hs, dotProduct_zero]
      simp [nextCG, he, hs]
    · obtain ⟨U, hr, hf⟩ := hc.resolve_left hs
      exact Or.inr ⟨extend U p, Nat.succ_le_of_lt (hr.trans_lt (hf.growth hs)), hf.advance hs⟩

lemma good_end {y : Vec m} {s : Vec m × Vec n} (h : Good A y n s) :
    (∃ x, s.1 = y - A *ᵥ x) ∧ Aᵀ *ᵥ s.1 = 0 := by
  refine ⟨h.1, ?_⟩
  by_contra hs
  obtain ⟨U, hr, hf⟩ := h.2.resolve_left hs
  have he := (hr.trans_lt (hf.growth hs)).trans_le (extend U s.2).finrank_le
  simp [Vec] at he

lemma run_good (hk : 0 < k) (B : Bits m n) (y : Vec m) (i : ℕ) :
    Good (mat B) y i (iterateCG (pack k B).out (pack k (tr B)).out y i).out := by
  induction i with
  | zero =>
    simp only [iterateCG, mv_eq hk, mat_tr]
    exact good_start _ _
  | succ i ih =>
    simp only [iterateCG, step_eq hk]
    exact good_next ih

/- 将有理数残差证书嵌入实数域。任意实数解都会迫使该残差与自身正交。 -/
def realMat (A : Mat m n) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => A i j

lemma cast_mv (A : Mat m n) (x : Vec n) :
    realVec (A *ᵥ x) = realMat A *ᵥ realVec x := by
  ext i
  simp [realVec, realMat, mulVec, dotProduct]

lemma certificate {y : Vec m} (h : (∃ x, r = y - A *ᵥ x) ∧ Aᵀ *ᵥ r = 0) :
    r = 0 ↔ ∃ c : Fin n → ℝ, realMat A *ᵥ c = realVec y := by
  obtain ⟨⟨x, hx⟩, ho⟩ := h
  constructor
  · intro e
    have ey : y = A *ᵥ x := sub_eq_zero.mp (hx.symm.trans e)
    exact ⟨realVec x, by rw [ey, cast_mv]⟩
  · rintro ⟨c, hc⟩
    have er : realVec r = realMat A *ᵥ (c - realVec x) := by
      rw [mulVec_sub, hc, ← cast_mv, hx]
      ext i
      simp [realVec]
    have eo : (realMat A)ᵀ *ᵥ realVec r = 0 := by
      change realMat Aᵀ *ᵥ realVec r = 0
      rw [← cast_mv, ho]
      ext i
      simp [realVec]
    have ez : realVec r = 0 := by
      apply dotProduct_self_eq_zero.mp
      calc
        realVec r ⬝ᵥ realVec r = realVec r ⬝ᵥ (realMat A *ᵥ (c - realVec x)) :=
          congrArg (fun z => realVec r ⬝ᵥ z) er
        _ = 0 := by rw [← dotProduct_transpose_mulVec, eo, dotProduct_zero]
    ext i
    exact Rat.cast_eq_zero (α := ℝ) |>.mp (congrFun ez i)

variable {D : ℕ}

def columns (X : Bits n D) : Bits (D + 1) n := fun i j => liftBits (X j) i

lemma castBit (b : Bool) :
    (Rat.cast (if b then (1 : ℚ) else 0) : ℝ) = if b then 1 else 0 := by
  cases b <;> simp

lemma homogenize (X : Bits n D) (y : Fin D → Bool) :
    (∃ c : Fin n → ℝ, realMat (mat (columns X)) *ᵥ c = realVec (target y)) ↔ member X y := by
  unfold member
  apply exists_congr
  intro c
  constructor
  · intro h
    constructor
    · simpa [realMat, mat, columns, liftBits, mulVec, dotProduct, realVec, target] using
        congrFun h 0
    · intro i
      simpa [realMat, mat, columns, liftBits, mulVec, dotProduct, realVec, target, realPoint,
        castBit, mul_comm] using congrFun h i.succ
  · rintro ⟨h, he⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [realMat, mat, columns, liftBits, mulVec, dotProduct, realVec, target] using h
    · simpa [realMat, mat, columns, liftBits, mulVec, dotProduct, realVec, target, realPoint,
        castBit, mul_comm] using he i

lemma width_pos (n : ℕ) : 0 < width n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma correct (X : Bits n D) (y : Fin D → Bool) :
    (decideSpan X y).out = true ↔ member X y := by
  have h := good_end (run_good (width_pos n) (columns X) (target y) n)
  simp only [decideSpan, save_eq, dot_eq, decide_eq_true_eq, dotProduct_self_eq_zero]
  exact (certificate h).trans (homogenize X y)

/- 从各次制表、点积、更新和查表的计数，逐层求出总工作量。 -/
def mulOps (m n k : ℕ) := blocks n k * (2 ^ k * (2 * k) + 2 * m)

def stepOps (m n k : ℕ) := 2 * mulOps m n k + mulOps n m k + 8 * m + 2 * n + 2

def allOps (m n k : ℕ) :=
  m * (blocks n k * k) + n * (blocks m k * k) + m +
    (mulOps n m k + n * stepOps m n k) + 2 * m + 1

lemma pack_cost (k : ℕ) (B : Bits m n) : (pack k B).ops = m * (blocks n k * k) := by
  simp [pack, batch_ops]

lemma mv_cost (P : Packed m n k) (v : Vec n) : (mv P v).ops = mulOps m n k := by
  simp [mv, tables, batch_ops, mulOps]
  ring

lemma update_cost (x y : Vec m) (a : ℚ) : (update x a y).ops = m * 2 := by
  simp [update, batch_ops]

lemma step_cost (P : Packed m n k) (T : Packed n m k) (s : Vec m × Vec n) :
    (step P T s).ops = stepOps m n k := by
  simp only [step, mv_cost, dot, update_cost, stepOps]
  ring

lemma iter_cost (P : Packed m n k) (T : Packed n m k) (v : Vec m) (i : ℕ) :
    (iterateCG P T v i).ops = mulOps n m k + i * stepOps m n k := by
  induction i with
  | zero => simp [iterateCG, mv_cost]
  | succ i ih =>
    simp only [iterateCG, step_cost, ih]
    ring

lemma total_cost (X : Bits n D) (y : Fin D → Bool) :
    (decideSpan X y).ops = allOps (D + 1) n (width n) := by
  simp only [decideSpan, allOps, pack_cost, iter_cost, dot]

lemma width_limits (hm : 1 ≤ m) (hn : n ≤ m) :
    width n ≤ m ∧ width n * 2 ^ width n ≤ 2 * m := by
  by_cases h : Nat.log 2 n / 2 ≤ 1
  · rw [width, max_eq_left h]
    simpa using hm
  · let k := Nat.log 2 n / 2
    have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have he : k + k ≤ Nat.log 2 n := by dsimp [k]; omega
    have h0 : n ≠ 0 := by
      intro e
      simp [e] at h
    have ht : k * 2 ^ k ≤ m := calc
      k * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hk
      _ = 2 ^ (k + k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) he
      _ ≤ n := Nat.pow_log_le_self 2 h0
      _ ≤ m := hn
    rw [width, max_eq_right (le_of_not_ge h)]
    change k ≤ m ∧ k * 2 ^ k ≤ 2 * m
    exact ⟨(Nat.le_mul_of_pos_right k (by positivity : 0 < 2 ^ k)).trans ht,
      ht.trans (by omega)⟩

lemma block_limit {l : ℕ} (hn : n ≤ l) (hk : k ≤ l) :
    blocks n k * k ≤ 2 * l := by
  rw [blocks, Nat.succ_mul]
  have := Nat.div_mul_le_self n k
  omega

lemma mul_limit {u v : ℕ} (hm : m ≤ u) (hn : n ≤ v)
    (hk : k ≤ v) (ht : k * 2 ^ k ≤ 2 * u) :
    k * mulOps m n k ≤ 12 * u * v := by
  calc
    k * mulOps m n k = blocks n k * k * (2 * (k * 2 ^ k) + 2 * m) := by
      unfold mulOps
      ring
    _ ≤ (2 * v) * (6 * u) := Nat.mul_le_mul (block_limit hn hk) (by omega)
    _ = 12 * u * v := by ring

lemma card_bound {X : Bits n D} (h : AffineIndependent ℝ (fun j => realPoint (X j))) :
    n ≤ D + 1 := by
  have hc := h.card_le_finrank_succ
  have hr := (vectorSpan ℝ (Set.range (fun j => realPoint (X j)))).finrank_le
  simpa using hc.trans (Nat.add_le_add_right hr 1)

lemma all_limit (hm : 1 ≤ m) (hn : n ≤ m) :
    width n * allOps m n (width n) ≤ 100 * m * (n + 1)^2 := by
  let k := width n
  change k * allOps m n k ≤ _
  obtain ⟨hkm, htm⟩ := width_limits hm hn
  obtain ⟨hkn, htn⟩ := width_limits (Nat.succ_pos n) (Nat.le_succ n)
  have ha : k * mulOps m n k ≤ 12 * m * (n + 1) :=
    mul_limit le_rfl (Nat.le_succ n) hkn htm
  have hb : k * mulOps n m k ≤ 12 * (n + 1) * m :=
    mul_limit (Nat.le_succ n) le_rfl hkm htn
  have hs : k * stepOps m n k ≤ 48 * m * (n + 1) := by
    have hc : k * (8 * m + 2 * n + 2) ≤ (n + 1) * (12 * m) :=
      Nat.mul_le_mul hkn (by omega)
    unfold stepOps
    linarith only [ha, hb, hc]
  have hp : m * (blocks n k * k) + n * (blocks m k * k) + m + 2 * m + 1 ≤
      8 * m * (n + 1) := by
    have h₁ := Nat.mul_le_mul_left m (block_limit (Nat.le_succ n) hkn)
    have h₂ := Nat.mul_le_mul_left n (block_limit (le_refl m) hkm)
    change k ≤ n + 1 at hkn
    dsimp [k] at *
    linarith only [h₁, h₂, hm, Nat.zero_le (m * n)]
  have hc := Nat.mul_le_mul (show k ≤ n + 1 from hkn) hp
  unfold allOps
  linarith only [hc, hb, Nat.mul_le_mul_left n hs, Nat.zero_le m, Nat.zero_le (m * n),
    Nat.zero_le (m * n^2)]

lemma bound (X : Bits n D) (y : Fin D → Bool)
    (h : AffineIndependent ℝ (fun j => realPoint (X j))) :
    width n * (decideSpan X y).ops ≤ 100 * (D + 1) * (n + 1)^2 := by
  rw [total_cost]
  exact all_limit (Nat.succ_pos D) (card_bound h)

/- 基准程序的实际运算计数至少包含每对列的一次点积与更新。 -/
lemma project_cost (q : Vec m) (d : ℚ) (x : Vec m) :
    (project q d x).ops = 4 * m + 1 := by
  simp only [project, update_cost, dot]
  ring

lemma dense_cost (n : ℕ) (A : Fin n → Vec m) :
    2 * m * n * n ≤ (denseTest n A).ops := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B := (batch fun i : Fin n => project (A 0) (dot (A 0) (A 0)).out (A i.succ)).out
    change 2 * m * (n+1) * (n+1) ≤ 2 * m + 1 +
      (batch fun i : Fin n => project (A 0) (dot (A 0) (A 0)).out (A i.succ)).ops +
      (denseTest n B).ops
    simp only [batch_ops, project_cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    linarith only [ih B, Nat.zero_le n]

lemma real_dot (u v : Vec m) : realVec u ⬝ᵥ realVec v = ((u ⬝ᵥ v : ℚ) : ℝ) := by
  simp [realVec, dotProduct]

lemma proj_cast (q x : Vec m) (d : ℚ) :
    realVec (project q d x).out = realVec x + (-(↑((q ⬝ᵥ x) / d) : ℝ)) • realVec q := by
  simp only [project, dot_eq, update_eq]
  ext i
  simp [realVec, sub_eq_add_neg]

lemma proj_orth (q x : Vec m) (h : q ⬝ᵥ q ≠ 0) :
    realVec q ⬝ᵥ realVec (project q (q ⬝ᵥ q) x).out = 0 := by
  rw [real_dot]
  simp only [project, dot_eq, update_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ h, sub_self, Rat.cast_zero]

lemma dense_step (A : Fin (n + 1) → Vec m) :
    LinearIndependent ℝ (fun i => realVec (A i)) ↔
      (A 0) ⬝ᵥ (A 0) ≠ 0 ∧
        LinearIndependent ℝ (fun i : Fin n =>
          realVec (project (A 0) ((A 0) ⬝ᵥ (A 0)) (A i.succ)).out) := by
  let q := A 0
  let d := q ⬝ᵥ q
  let v := fun i => realVec (A i)
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i : Fin n => -(↑((q ⬝ᵥ A i.succ) / d) : ℝ)
  let B := fun i : Fin n => realVec (project q d (A i.succ)).out
  have hc : c 0 = 0 := Fin.cons_zero _ _
  have e : (v + fun i => c i • v 0) = (Fin.cons (realVec q) B : Fin (n + 1) → Fin m → ℝ) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hc, v, q]
    · simp only [Pi.add_apply, Fin.cons_succ, B, proj_cast, c, v, q]
  change LinearIndependent ℝ v ↔ d ≠ 0 ∧ LinearIndependent ℝ B
  rw [← linearIndependent_add_smul_iff (v := v) hc, e, linearIndependent_finCons]
  constructor
  · rintro ⟨hb, hq⟩
    refine ⟨fun hd => hq ?_, hb⟩
    have hz : realVec q = 0 := dotProduct_self_eq_zero.mp (by rw [real_dot, Rat.cast_eq_zero]; exact hd)
    rw [hz]
    exact Submodule.zero_mem _
  · rintro ⟨hd, hb⟩
    refine ⟨hb, ?_⟩
    intro hq
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hq
    have hz : realVec q ⬝ᵥ (∑ i, a i • B i) = 0 := by
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [dotProduct_smul, show realVec q ⬝ᵥ B i = 0 from proj_orth q _ hd, smul_zero]
    rw [ha, real_dot, Rat.cast_eq_zero] at hz
    exact hd hz

lemma dense_correct (m n : ℕ) (A : Fin n → Vec m) :
    (denseTest n A).out = true ↔ LinearIndependent ℝ (fun j => realVec (A j)) := by
  induction n with
  | zero => simp [denseTest]
  | succ n ih =>
    rw [dense_step]
    simp only [denseTest, Bool.and_eq_true, batch_out, dot_eq, ih]
    exact and_congr ⟨of_decide_eq_true, fun h => decide_eq_true h⟩ Iff.rfl

lemma independent_lift {X : Bits n D} (h : AffineIndependent ℝ (fun j => realPoint (X j))) :
    LinearIndependent ℝ (fun j => realVec (target (X j))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : ∑ j, c j = 0 := by
    simpa [Finset.sum_apply, realVec, target, liftBits] using congrFun hc 0
  apply (affineIndependent_iff_of_fintype ℝ _).mp h c h0
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ h0 (0 : Fin D → ℝ),
    Finset.weightedVSubOfPoint_apply]
  funext i
  simpa [Finset.sum_apply, realVec, target, liftBits, realPoint, castBit] using congrFun hc i.succ

lemma span_lift (X : Bits n D) (y : Fin D → Bool) :
    realVec (target y) ∈ Submodule.span ℝ (Set.range (fun j => realVec (target (X j)))) ↔
      member X y := by
  rw [Submodule.mem_span_range_iff_exists_fun, ← homogenize]
  apply exists_congr
  intro c
  have he : ∑ i, c i • realVec (target (X i)) = realMat (mat (columns X)) *ᵥ c := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm (c j) (realVec (target (X j)) i)
  rw [he]

lemma agree (X : Bits n D) (y : Fin D → Bool)
    (h : AffineIndependent ℝ (fun j => realPoint (X j))) :
    (decideSpan X y).out = (!(denseTest (n + 1) (augmented X y)).out) := by
  have e : (fun i => realVec (augmented X y i)) =
      (Fin.snoc (fun j => realVec (target (X j))) (realVec (target y)) :
        Fin (n + 1) → Fin (D + 1) → ℝ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [augmented]
  rw [Bool.eq_iff_iff, correct, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, dense_correct, e,
    linearIndependent_finSnoc, and_iff_right (independent_lift h), not_not, span_lift]

lemma speed (f : ℕ) :
    ∃ n₀ : ℕ, ∀ (D n : ℕ) (X : Bits n D) (y : Fin D → Bool),
      n₀ ≤ n → AffineIndependent ℝ (fun j => realPoint (X j)) →
      f * (decideSpan X y).ops < (denseTest (n + 1) (augmented X y)).ops := by
  refine ⟨2 ^ (2 * (50 * f + 1)), ?_⟩
  intro D n X y hn h
  have hk : 50 * f < width n := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    unfold width
    omega
  refine lt_of_lt_of_le ?_ (dense_cost (n + 1) (augmented X y))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (width n))
  calc
    width n * (f * (decideSpan X y).ops) = f * (width n * (decideSpan X y).ops) := by ring
    _ ≤ f * (100 * (D + 1) * (n + 1)^2) := Nat.mul_le_mul_left f (bound X y h)
    _ = 50 * f * (2 * (D + 1) * (n + 1) * (n + 1)) := by ring
    _ < width n * (2 * (D + 1) * (n + 1) * (n + 1)) :=
      Nat.mul_lt_mul_of_pos_right hk (by positivity)

end BinaryCG

theorem OMA.solution : type_of% @OMA.S_mo_134092_c2.main := by
  exact ⟨BinaryCG.dense_correct,
    fun _ _ X y h => ⟨BinaryCG.correct X y, BinaryCG.agree X y h, BinaryCG.bound X y h⟩,
    BinaryCG.speed⟩
