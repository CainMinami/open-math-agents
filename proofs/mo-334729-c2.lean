import OMAStatements.S_mo_334729_c2

-- Upstream: lefttosolve statements/mo-334729-c2.lean (declaration OMA.S_mo_334729_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (formula from Libli's MathOverflow answer): for fixed `A` the `B` with `A B = 0` are the
-- `m`-tuples of columns in `ker A`, so there are `q^(m(m - rank A))` (rank-nullity). Group by rank.
-- The number `c(n,k)` of `n`-tuples in `F^m` spanning a `k`-dimensional space satisfies
-- `c(n+1,k+1) = q^(k+1) c(n,k+1) + (q^m - q^k) c(n,k)` (a new vector lies in the span or not), whence
-- `c(n,k) · ∏_{i<k}(q^k - q^i) = ∏_{i<k}(q^m - q^i) · ∏_{i<k}(q^n - q^i)` by induction on `n`.
-- The q-Pascal recursion shows the division in `qbinom` is exact; with `n = m` and the columns of
-- `A` as the tuple, `c(m,k) = qbinom(m,k)^2 · |GL_k|`.

open OMA.S_mo_334729_c2

namespace OMA.P_mo_334729_c2

open Classical

variable {F : Type} [Field F] [Fintype F]

noncomputable def r {m n : ℕ} (v : Fin n → Fin m → F) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range v))

noncomputable def cnt (F : Type) [Field F] [Fintype F] (m n k : ℕ) : ℕ :=
  ∑ v : Fin n → Fin m → F, if r v = k then 1 else 0

lemma r_le {m n : ℕ} (v : Fin n → Fin m → F) : r v ≤ m := by
  unfold r
  calc _ ≤ Module.finrank F (Fin m → F) := Submodule.finrank_le _
    _ = m := by simp

lemma r_cons {m n : ℕ} (w : Fin m → F) (v : Fin n → Fin m → F) :
    r (Fin.cons w v : Fin (n+1) → Fin m → F) =
      if w ∈ Submodule.span F (Set.range v) then r v else r v + 1 := by
  unfold r
  rw [Fin.range_cons]
  split_ifs with h
  · rw [Submodule.span_insert_eq_span h]
  · rw [Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton h]

lemma card_mem {m : ℕ} (W : Submodule F (Fin m → F)) :
    (Finset.univ.filter (fun w => w ∈ W)).card = Fintype.card F ^ Module.finrank F W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F)]

lemma card_not_mem {m : ℕ} (W : Submodule F (Fin m → F)) :
    ((Finset.univ.filter (fun w => ¬ w ∈ W)).card : ℤ) =
      (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ Module.finrank F W := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun w => w ∈ W)
  rw [card_mem, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  have : ((Finset.univ.filter (fun w => ¬ w ∈ W)).card : ℤ) =
      ((Fintype.card F ^ m : ℕ) : ℤ) - ((Fintype.card F ^ Module.finrank F W : ℕ) : ℤ) := by
    rw [← h]; push_cast; ring
  rw [this]; push_cast; rfl

lemma inner {m n : ℕ} (v : Fin n → Fin m → F) (k : ℕ) :
    ((∑ w : Fin m → F, if r (Fin.cons w v : Fin (n+1) → Fin m → F) = k then 1 else 0 : ℕ) : ℤ) =
      (if r v = k then (Fintype.card F : ℤ) ^ k else 0) +
      (if r v + 1 = k then (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ r v else 0) := by
  simp_rw [r_cons]
  have e : ∀ w : Fin m → F,
      (if (if w ∈ Submodule.span F (Set.range v) then r v else r v + 1) = k then 1 else 0 : ℕ) =
      if w ∈ Submodule.span F (Set.range v) then (if r v = k then 1 else 0)
        else (if r v + 1 = k then 1 else 0) := by
    intro w; split_ifs <;> simp_all
  simp_rw [e]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  push_cast
  rw [card_not_mem]
  have hm : ((Finset.univ.filter (fun w => w ∈ Submodule.span F (Set.range v))).card : ℤ) =
      (Fintype.card F : ℤ) ^ r v := by
    rw [card_mem]; push_cast; rfl
  rw [hm]
  unfold r
  split_ifs with h1 h2 h2 <;> simp_all

lemma cnt_succ (m n k : ℕ) :
    (cnt F m (n+1) k : ℤ) = ∑ v : Fin n → Fin m → F,
      ((if r v = k then (Fintype.card F : ℤ) ^ k else 0) +
      (if r v + 1 = k then (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ r v else 0)) := by
  unfold cnt
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin m → F)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← inner]
  push_cast
  rfl

lemma cnt_succ_zero (m n : ℕ) : (cnt F m (n+1) 0 : ℤ) = cnt F m n 0 := by
  rw [cnt_succ]
  unfold cnt
  push_cast
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs <;> simp_all

lemma cnt_succ_succ (m n k : ℕ) :
    (cnt F m (n+1) (k+1) : ℤ) = (Fintype.card F : ℤ) ^ (k+1) * cnt F m n (k+1) +
      ((Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ k) * cnt F m n k := by
  rw [cnt_succ, Finset.sum_add_distrib]
  unfold cnt
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> simp
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h1
    · rw [show r v = k by omega]; simp
    · omega

lemma cnt_zero (m k : ℕ) : cnt F m 0 k = if k = 0 then 1 else 0 := by
  unfold cnt
  rw [Fintype.sum_unique]
  have : r (default : Fin 0 → Fin m → F) = 0 := by
    unfold r
    rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot]
  rw [this]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rfl
  · rw [if_neg (by omega), if_neg (by omega)]


/-- `P q a b = ∏_{i<b} (q^a - q^i)`. -/
def P (q : ℤ) (a b : ℕ) : ℤ := ∏ i ∈ Finset.range b, (q ^ a - q ^ i)

lemma P_zero (q : ℤ) (a : ℕ) : P q a 0 = 1 := by simp [P]

lemma P_succ (q : ℤ) (a b : ℕ) : P q a (b+1) = P q a b * (q ^ a - q ^ b) := by
  simp [P, Finset.prod_range_succ]

lemma P_succ_succ (q : ℤ) (a b : ℕ) : P q (a+1) (b+1) = (q ^ (a+1) - 1) * q ^ b * P q a b := by
  unfold P
  rw [Finset.prod_range_succ']
  have : ∀ i ∈ Finset.range b, q ^ (a+1) - q ^ (i+1) = q * (q ^ a - q ^ i) := by
    intro i _; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

lemma P_zero_succ (q : ℤ) (b : ℕ) : P q 0 (b+1) = 0 := by
  unfold P
  rw [Finset.prod_range_succ']
  simp

lemma closed (m : ℕ) : ∀ n k : ℕ,
    (cnt F m n k : ℤ) * P (Fintype.card F) k k =
      P (Fintype.card F) m k * P (Fintype.card F) n k := by
  intro n
  induction n with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [cnt_zero, P_zero]
    · rw [cnt_zero, P_zero_succ]; simp
  | succ n ih =>
    intro k
    rcases k with _ | k
    · rw [cnt_succ_zero, ih 0]; simp [P_zero]
    · have h1 := ih (k+1)
      have h2 := ih k
      rw [cnt_succ_succ, P_succ_succ, P_succ_succ]
      rw [P_succ_succ, P_succ, P_succ] at h1
      rw [P_succ]
      linear_combination (↑(Fintype.card F) : ℤ) ^ (k+1) * h1 +
        ((↑(Fintype.card F) : ℤ) ^ m - (↑(Fintype.card F) : ℤ) ^ k) *
          ((↑(Fintype.card F) : ℤ) ^ (k+1) - 1) * (↑(Fintype.card F) : ℤ) ^ k * h2

/-- integer numerator and denominator of the q-binomial. -/
def Nz (q : ℤ) (m k : ℕ) : ℤ := ∏ i ∈ Finset.range k, (q ^ (m - i) - 1)
def Dz (q : ℤ) (k : ℕ) : ℤ := ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)

lemma Nz_eq_zero (q : ℤ) {m k : ℕ} (h : m < k) : Nz q m k = 0 :=
  Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr h) (by simp)

lemma Dz_dvd (q : ℤ) : ∀ m k : ℕ, Dz q k ∣ Nz q m k := by
  intro m
  induction m with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [Dz, Nz]
    · rw [Nz_eq_zero q (by omega)]; exact dvd_zero _
  | succ m ih =>
    intro k
    rcases k with _ | k
    · simp [Dz, Nz]
    · have e1 : Nz q (m+1) (k+1) = Nz q m k * (q ^ (m+1) - 1) := by
        unfold Nz
        rw [Finset.prod_range_succ']
        congr 1
        exact Finset.prod_congr rfl (fun i _ => by rw [Nat.add_sub_add_right])
      have e2 : Nz q m (k+1) = Nz q m k * (q ^ (m - k) - 1) := by
        unfold Nz; rw [Finset.prod_range_succ]
      have e3 : Dz q (k+1) = Dz q k * (q ^ (k+1) - 1) := by
        unfold Dz; rw [Finset.prod_range_succ]
      rcases Nat.lt_or_ge m k with hk | hk
      · rw [e1, Nz_eq_zero q hk, zero_mul]; exact dvd_zero _
      · have key : Nz q (m+1) (k+1) = Nz q m k * (q ^ (k+1) - 1) + q ^ (k+1) * Nz q m (k+1) := by
          rw [e1, e2, show m + 1 = (k+1) + (m - k) by omega, pow_add]
          ring
        rw [key]
        refine dvd_add ?_ (dvd_mul_of_dvd_right (ih (k+1)) _)
        rw [e3]
        exact mul_dvd_mul (ih k) dvd_rfl

lemma qbinom_mul (q m k : ℕ) (hq : 1 ≤ q) :
    (qbinom q m k : ℤ) * Dz q k = Nz q m k := by
  have hN : ((∏ i ∈ Finset.range k, (q ^ (m - i) - 1) : ℕ) : ℤ) = Nz q m k := by
    unfold Nz; push_cast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]; push_cast; rfl
  have hD : ((∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) : ℕ) : ℤ) = Dz q k := by
    unfold Dz; push_cast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]; push_cast; rfl
  have hdvd : (∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) ∣ ∏ i ∈ Finset.range k, (q ^ (m - i) - 1) := by
    have := Dz_dvd (q : ℤ) m k
    rw [← hN, ← hD] at this
    exact Int.natCast_dvd_natCast.mp this
  rw [← hN, ← hD, qbinom, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]

/-- `∏_{i<k} q^i`. -/
def E (q : ℤ) (k : ℕ) : ℤ := ∏ i ∈ Finset.range k, q ^ i

lemma P_eq (q : ℤ) {m k : ℕ} (h : k ≤ m) : P q m k = E q k * Nz q m k := by
  unfold P E Nz
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi := Finset.mem_range.mp hi
  rw [show q ^ m = q ^ i * q ^ (m - i) by rw [← pow_add]; congr 1; omega]
  ring

lemma Nz_self (q : ℤ) (k : ℕ) : Nz q k k = Dz q k := by
  unfold Nz Dz
  rw [← Finset.prod_range_reflect (fun i => q ^ (i + 1) - 1) k]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi := Finset.mem_range.mp hi
  congr 2; omega

lemma glOrder_cast (q k : ℕ) (hpos : 1 ≤ q) : (glOrder q k : ℤ) = P q k k := by
  unfold glOrder P
  push_cast
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hj := Finset.mem_range.mp hj
  rw [Nat.cast_sub (Nat.pow_le_pow_right hpos hj.le)]; push_cast; rfl

lemma P_self_ne_zero (q : ℤ) (hq : 2 ≤ q) (k : ℕ) : P q k k ≠ 0 := by
  unfold P
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi := Finset.mem_range.mp hi
  have : q ^ i < q ^ k := pow_lt_pow_right₀ (by linarith) hi
  linarith

lemma cnt_eq (m k : ℕ) (hk : k ≤ m) :
    cnt F m m k = qbinom (Fintype.card F) m k ^ 2 * glOrder (Fintype.card F) k := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2' : (2 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq2
  have hc := closed (F := F) m m k
  have hQ := qbinom_mul (Fintype.card F) m k (by omega)
  have hG := P_self_ne_zero _ hq2' k
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [glOrder_cast _ _ (by omega)]
  apply mul_right_cancel₀ hG
  rw [hc, P_eq _ hk]
  rw [show P (Fintype.card F : ℤ) k k = E (Fintype.card F) k * Dz (Fintype.card F) k by
    rw [P_eq _ le_rfl, Nz_self]]
  rw [← hQ]
  ring


lemma card_ker {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    Nat.card {B : Matrix (Fin m) (Fin m) F // A * B = 0} =
      Fintype.card F ^ (m * (m - A.rank)) := by
  let e : {B : Matrix (Fin m) (Fin m) F // A * B = 0} ≃ (Fin m → LinearMap.ker A.mulVecLin) :=
    { toFun := fun B j => ⟨fun i => B.1 i j, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        have := congrFun (congrFun B.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun g => ⟨Matrix.of fun i j => (g j : Fin m → F) i, by
        funext i j
        have := congrFun (LinearMap.mem_ker.mp (g j).2) i
        rw [Matrix.mulVecLin_apply] at this
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using this⟩
      left_inv := fun B => by ext i j; rfl
      right_inv := fun g => by funext j; ext i; rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  rw [← pow_mul, show Module.finrank F (LinearMap.ker A.mulVecLin) = m - A.rank by omega, mul_comm]

lemma cnt_matrix (m k : ℕ) :
    (∑ A : Matrix (Fin m) (Fin m) F, if A.rank = k then 1 else 0) = cnt F m m k := by
  unfold cnt
  refine Fintype.sum_equiv (Matrix.transposeAddEquiv (Fin m) (Fin m) F).toEquiv _ _ (fun A => ?_)
  rw [Matrix.rank_eq_finrank_span_cols]
  rfl

end OMA.P_mo_334729_c2

open OMA.P_mo_334729_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_334729_c2.main := by
  intro F _ _ m
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun A B : Matrix (Fin m) (Fin m) F => A * B = 0)), Nat.card_sigma]
  simp_rw [card_ker]
  rw [Nat.card_eq_fintype_card (α := F)]
  calc ∑ A : Matrix (Fin m) (Fin m) F, Fintype.card F ^ (m * (m - A.rank))
      = ∑ A : Matrix (Fin m) (Fin m) F, ∑ k ∈ Finset.range (m + 1),
          if A.rank = k then Fintype.card F ^ (m * (m - k)) else 0 := by
        refine Finset.sum_congr rfl (fun A _ => ?_)
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le A.rank_le_width))]
    _ = ∑ k ∈ Finset.range (m + 1), ∑ A : Matrix (Fin m) (Fin m) F,
          if A.rank = k then Fintype.card F ^ (m * (m - k)) else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk := Finset.mem_range.mp hk
        have : ∀ A : Matrix (Fin m) (Fin m) F,
            (if A.rank = k then Fintype.card F ^ (m * (m - k)) else 0) =
              Fintype.card F ^ (m * (m - k)) * (if A.rank = k then 1 else 0) := by
          intro A; split_ifs <;> simp
        simp_rw [this]
        rw [← Finset.mul_sum, cnt_matrix, cnt_eq m k (by omega), mul_assoc]

