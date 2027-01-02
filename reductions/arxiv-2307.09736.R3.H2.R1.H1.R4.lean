import OMAReductions.R_arxiv_2307_09736_R3_H2_R1

/-!
Symmetric orders 260 and 324. See Verma, arXiv:2609.25573 §2, and
Đoković et al., arXiv:2612.12658, Theorems 6 and 8. The twin prime
certificate uses the difference set for the fields of orders 17 and 19.
-/
namespace OMA.R_arxiv_2307_09736_R3_H2_R1_H1_R4
open Finset Matrix OMA.R_arxiv_2307_09736_R3_H2_R1

lemma signs {v : ℕ} (m : ℕ) (i : Fin v) : (if m.testBit i.val then (-1 : ℤ) else 1) = 1 ∨ (if m.testBit i.val then (-1 : ℤ) else 1) = -1 := by
  split <;> simp

lemma oneBorder {v : ℕ} [NeZero v] (f : Fin v → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hs : ∑ i, f i = -1) (hc : ∀ t : Fin v, t ≠ 0 → ∑ i, f i * f (t+i) = -1) :
    (∃ M : Matrix (Fin (v+1)) (Fin (v+1)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  let H : Matrix (Option (Fin v)) (Option (Fin v)) ℤ := fun i j =>
    match i, j with
    | some x, some y => f (x+y)
    | _, _ => 1
  have row (x : Fin v) : ∑ y, f (x+y) = -1 :=
    (Equiv.sum_comp (Equiv.addLeft x) f).trans hs
  apply reindex_exact (ι := Option (Fin v)) (by simp)
  refine ⟨H, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> simp [H, add_comm]
  · intro i j; cases i <;> cases j <;> simp [H, hf]
  · intro i j hij
    rw [Fintype.sum_option]
    cases i <;> cases j <;> simp [H, row] at hij ⊢
    rename_i x y
    have h := hc (y-x) (sub_ne_zero.mpr (Ne.symm hij))
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun i => f i * f (y-x+i))] at h
    simp only [Equiv.coe_addLeft, show ∀ z, y-x+(x+z) = y+z from fun z => by abel] at h
    omega

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
theorem order324 : (∃ M : Matrix (Fin 324) (Fin 324) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  let f : Fin 323 → ℤ := fun i => if Nat.testBit 11803601839596234866749642412057956409909297002263802893429964751087107657800090967981473876322788 i.val then -1 else 1
  exact oneBorder f (signs _) (by decide +kernel) (by decide +kernel)

lemma fourBorder {G : Type} [Fintype G]
    (M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) (sym : M.IsSymm)
    (pm : ∀ i j, M i j = 1 ∨ M i j = -1)
    (gr : ∀ i j, i ≠ j → (∑ z, M i z * M j z) = if i.1 = j.1 then -4 else 0)
    (rows : ∀ i j x, ∑ y, M (i,x) (j,y) = (!![-2,0,0,0; 0,0,2,0; 0,2,0,0; 0,0,0,2] : Matrix (Fin 4) (Fin 4) ℤ) i j) :
    (∃ M : Matrix (Fin (4 + 4 * Fintype.card G)) (Fin (4 + 4 * Fintype.card G)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  let K : Matrix (Fin 4) (Fin 4) ℤ := !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]
  let L : Matrix (Fin 4) (Fin 4) ℤ := !![-1,1,1,1; 1,1,-1,1; 1,-1,1,1; 1,1,1,-1]
  let S : Matrix (Fin 4) (Fin 4) ℤ := !![-2,0,0,0; 0,0,2,0; 0,2,0,0; 0,0,0,2]
  let H : Matrix (Fin 4 ⊕ Fin 4 × G) (Fin 4 ⊕ Fin 4 × G) ℤ := fun i j =>
    match i,j with
    | .inl a, .inl b => L a b
    | .inl a, .inr b => K a b.1
    | .inr a, .inl b => K b a.1
    | .inr a, .inr b => M a b
  have ls : ∀ i j : Fin 4, L j i = L i j := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have lp : ∀ i j : Fin 4, L i j = 1 ∨ L i j = -1 := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have kp : ∀ i j : Fin 4, K i j = 1 ∨ K i j = -1 := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have lk : ∀ i j, (∑ z, L i z * K z j) + ∑ z, K i z * S j z = 0 := by decide
  have ll : ∀ i j, i ≠ j → ∑ z, L i z * L j z = 0 := by decide
  have kk : ∀ i j, i ≠ j → ∑ z, K i z * K j z = 0 := by decide
  have kc : ∀ i j, (∑ z, K z i * K z j) = if i = j then 4 else 0 := by decide
  have mix (a b : Fin 4) (x : G) :
      ∑ z, H (.inl a) z * H (.inr (b,x)) z = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [H, ← mul_sum, rows]
    exact lk a b
  apply reindex_exact (ι := Fin 4 ⊕ Fin 4 × G) (by simp)
  refine ⟨H, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> simp [H, ls, sym.apply]
  · intro i j; cases i <;> cases j <;> simp [H, lp, kp, pm]
  · rintro (a|⟨a,x⟩) (b|⟨b,y⟩) h
    · have ne : a ≠ b := fun e => h (congrArg Sum.inl e)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [H, ll a b ne, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, kk a b ne]
      ring
    · exact mix a b y
    · rw [show (∑ z, H (.inr (a,x)) z * H (.inl b) z) = ∑ z, H (.inl b) z * H (.inr (a,x)) z from sum_congr rfl (fun _ _ => mul_comm _ _)]
      exact mix b a x
    · have ne : (a,x) ≠ (b,y) := fun e => h (congrArg Sum.inr e)
      rw [Fintype.sum_sum_type]
      simp only [H, kc, gr _ _ ne]
      split <;> norm_num

-- Adapted from @Eloitor, arxiv-2307.09736.R3.H2.R1, lemma propus.
set_option maxHeartbeats 2400000 in
lemma borderedPropus {G : Type} [AddCommGroup G] [Fintype G] (a b d : G → ℤ)
    (pa : ∀ t, a t = 1 ∨ a t = -1) (pb : ∀ t, b t = 1 ∨ b t = -1)
    (pd : ∀ t, d t = 1 ∨ d t = -1) (ha : ∀ t, a (-t) = a t)
    (hc : ∀ t : G, t ≠ 0 → (∑ z, a z * a (t+z)) + 2 * (∑ z, b z * b (t+z)) +
      (∑ z, d z * d (t+z)) = -4)
    (ra : ∑ z, a z = 2) (rb : ∑ z, b z = 0) (rd : ∑ z, d z = 0) :
    (∃ M : Matrix (Fin (4 + 4 * Fintype.card G)) (Fin (4 + 4 * Fintype.card G)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  let A (x y : G) := a (x-y)
  let P (x y : G) := b (x+y)
  let Q (x y : G) := d (x+y)
  let R (x y : G) := d (-(x+y))
  let S (x y : G) := b (-(x+y))
  let T : Matrix (Fin 4) (Fin 4) (G → G → ℤ) :=
    !![-A, P, P, Q; P, R, A, -S; P, A, -R, S; Q, -S, S, A]
  let M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun i j => T i.1 j.1 i.2 j.2
  have asy (y x : G) : A y x = A x y := by
    change a (y-x) = a (x-y)
    rw [← neg_sub x y, ha]
  refine fourBorder M (Matrix.IsSymm.ext ?_) ?_ ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩
    fin_cases i <;> fin_cases j <;> simp [M, T, asy y x, P, Q, R, S, add_comm y x, add_comm (-x) (-y)]
  · rintro ⟨i,x⟩ ⟨j,y⟩
    have na (t : G) : -a t = 1 ∨ a t = 1 := by have := pa t; omega
    have ns (t : G) : -b t = 1 ∨ b t = 1 := by have := pb t; omega
    have nr (t : G) : -d t = 1 ∨ d t = 1 := by have := pd t; omega
    fin_cases i <;> fin_cases j <;> simp [M, T, A, P, Q, R, S, pa, pb, pd, na, ns, nr]
  · rintro ⟨i,x⟩ ⟨j,y⟩ hij
    have diag (h : x ≠ y) : (∑ z, A x z * A y z) + 2 * (∑ z, P x z * P y z) +
        (∑ z, Q x z * Q y z) = -4 := by
      have self (f : G → ℤ) : (∑ z, f (x+z) * f (y+z)) =
          ∑ z, f z * f (y-x+z) := by
        rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => f z * f (y-x+z))]
        simp only [Equiv.coe_addLeft, show ∀ z, y-x+(x+z) = y+z from fun z => by abel]
      have aa : (∑ z, A x z * A y z) = ∑ z, a (x+z) * a (y+z) := by
        simpa [A, sub_eq_add_neg] using
          Equiv.sum_comp (Equiv.neg G) (fun z => a (x+z) * a (y+z))
      rw [aa]
      dsimp only [P, Q]
      rw [self a, self b, self d]
      exact hc _ (sub_ne_zero.mpr h.symm)
    have ap : (∑ z, A x z * P y z) = ∑ z, P x z * A y z := commute_sum a b x y
    have aq : (∑ z, A x z * Q y z) = ∑ z, Q x z * A y z := commute_sum a d x y
    have ar : (∑ z, A x z * R y z) = ∑ z, R x z * A y z :=
      commute_sum a (fun z => d (-z)) x y
    have as' : (∑ z, A x z * S y z) = ∑ z, S x z * A y z :=
      commute_sum a (fun z => b (-z)) x y
    have pp : (∑ z, P x z * P y z) = ∑ z, S x z * S y z := reflect_sum b b x y
    have qq : (∑ z, Q x z * Q y z) = ∑ z, R x z * R y z := reflect_sum d d x y
    have pq : (∑ z, P x z * Q y z) = ∑ z, R x z * S y z := reflect_sum b d x y
    have qp : (∑ z, Q x z * P y z) = ∑ z, S x z * R y z := reflect_sum d b x y
    have pr : (∑ z, P x z * R y z) = ∑ z, Q x z * S y z := by
      simpa only [P,R,Q,S,neg_neg] using reflect_sum b (fun z => d (-z)) x y
    have rp : (∑ z, R x z * P y z) = ∑ z, S x z * Q y z := by
      simpa only [P,R,Q,S,neg_neg] using reflect_sum (fun z => d (-z)) b x y
    rw [Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, M, T, sum_neg_distrib] at hij ⊢ <;>
      (try simp only [ap, aq, ar, as', ← pp, ← qq, pq, qp, pr, rp]) <;>
      first | ring1 | linarith only [diag hij]


  · intro i j x
    have ax : ∑ y, A x y = 2 := (Equiv.sum_comp (Equiv.subLeft x) a).trans ra
    have px : ∑ y, P x y = 0 := (Equiv.sum_comp (Equiv.addLeft x) b).trans rb
    have qx : ∑ y, Q x y = 0 := (Equiv.sum_comp (Equiv.addLeft x) d).trans rd
    have rx : ∑ y, R x y = 0 :=
      (Equiv.sum_comp ((Equiv.addLeft x).trans (Equiv.neg G)) d).trans rd
    have sx : ∑ y, S x y = 0 :=
      (Equiv.sum_comp ((Equiv.addLeft x).trans (Equiv.neg G)) b).trans rb
    fin_cases i <;> fin_cases j <;>
      simp [M, T, sum_neg_distrib, ax, px, qx, rx, sx]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem order260 : (∃ M : Matrix (Fin 260) (Fin 260) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  let a : Fin 64 → ℤ := fun i => if Nat.testBit 18169292008561363070 i.val then -1 else 1
  let b : Fin 64 → ℤ := fun i => if Nat.testBit 15621881606191905402 i.val then -1 else 1
  let d : Fin 64 → ℤ := fun i => if Nat.testBit 11476024369164158450 i.val then -1 else 1
  have h := borderedPropus a b d (signs _) (signs _) (signs _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [Fintype.card_fin] at h
  exact h

-- Round 1 agent_a masks, Balonin et al., arXiv:1803.08787 Table 1
-- with A,D interchanged, and arXiv:1710.03037 §2.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem order268 : (∃ M : Matrix (Fin 268) (Fin 268) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) :=
  from_masks 67 88426526091409444147 81120608077635338453 74369945049576961050
    (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem order292 : (∃ M : Matrix (Fin 292) (Fin 292) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) :=
  from_masks 73 8914864988643882535710 6616087064893076492916 7140302217638841223119
    (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma finiteCases : ∀ i : Fin 89, 64 < i.val → i.val % 2 = 1 →
    IsPrimePow (4*i.val-1) ∨ IsPrimePow (2*i.val-1) ∨
    i.val = 65 ∨ i.val = 67 ∨ i.val = 73 ∨ i.val = 81 := by
  decide +kernel

theorem through88 (m : ℕ) (hm : 0 < m) (hu : m ≤ 88) : (∃ M : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  by_cases hlo : m ≤ 64
  · exact small_exact _ hm hlo
  by_cases ho : m % 2 = 1
  · have h := finiteCases ⟨m, by omega⟩ (by simpa using Nat.lt_of_not_ge hlo) ho
    simp only at h
    rcases h with hp | hp | rfl | rfl | rfl | rfl
    · have h := paley_seed (4*m-1) hp (Nat.odd_iff.mpr (by omega))
      rw [show (if (4*m-1) % 4 = 3 then 4*m-1+1 else 2*(4*m-1+1)) = 4*m by
        split <;> omega] at h
      exact h
    · have h := paley_seed (2*m-1) hp (Nat.odd_iff.mpr (by omega))
      rw [show (if (2*m-1) % 4 = 3 then 2*m-1+1 else 2*(2*m-1+1)) = 4*m by
        split <;> omega] at h
      exact h
    · exact order260
    · exact order268
    · exact order292
    · exact order324
  · have h := product_orders order_two (small_exact (m/2) (by omega) (by omega))
    rw [show 2*(4*(m/2)) = 4*m by omega] at h
    exact h

lemma cut {m n : ℕ} (h : (∃ M : Matrix (Fin m) (Fin m) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0)) (lo : n ≤ m) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (m:ℤ) - n := by
  obtain ⟨A, hs, hp, hg⟩ := h
  obtain ⟨H, ht, ps, g⟩ := restrict_bound n (by simpa using lo) 0 A hs hp
    (fun i j ne => by simp [hg i j ne])
  exact ⟨H, ht, ps, fun i j ne => by have := g i j ne; rw [Fintype.card_fin] at this; omega⟩

theorem order322 :
    ∃ H : Matrix (Fin 322) (Fin 322) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 2 :=
  cut order324 (by decide)

theorem through352 (α n : ℕ) (ha : 3 ≤ α) (hn : 0 < n) (hu : n ≤ 352) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (α:ℤ) := by
  let m := (n+3)/4
  obtain ⟨H, hs, hp, hg⟩ := cut (through88 m (by omega) (by omega)) (n := n) (by omega)
  exact ⟨H, hs, hp, fun i j ne => (hg i j ne).trans (by omega)⟩

lemma products (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 88 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) :
    (∃ M : Matrix (Fin l.prod) (Fin l.prod) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0) := by
  induction l with
  | nil => exact exact_product [] (by simp)
  | cons r l ih =>
    rw [List.prod_cons]
    refine product_orders ?_ (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)))
    rcases hl r List.mem_cons_self with rfl | ⟨j,hj,hj',rfl⟩ | ⟨q,hq,ho,rfl⟩
    · exact order_two
    · exact through88 j hj hj'
    · exact paley_seed q hq ho


section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each diagonal half is orthogonal. The cross Gram block is twice X. -/
theorem mixed (X B : Matrix I I ℤ)
    (sym : X.IsSymm)
    (sx : ∀ i j, X i j = 1 ∨ X i j = -1)
    (sb : ∀ i j, B i j = 1 ∨ B i j = -1)
    (sk : B + Bᵀ = 2 • (1 : Matrix I I ℤ))
    (com : X * B = Bᵀ * X)
    (norm : ∀ i j, i ≠ j → (X * X + B * Bᵀ) i j = 0) :
    ∃ H : Matrix (I ⊕ I) (I ⊕ I) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      (∀ i j, H (.inl i) (.inl j) = X i j) ∧
      (∀ i j, ∑ z, H (.inl i) z * H (.inr j) z = 2 * X i j) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 2 := by
  let H := Matrix.fromBlocks X B Bᵀ X
  have hs : H.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> simp [H, sym.apply]
  have bt : Bᵀ = 2 • (1 : Matrix I I ℤ) - B := by
    rw [← sk, add_comm, add_sub_cancel_right]
  have normal : Bᵀ * B = B * Bᵀ := by
    rw [bt, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have off : X * B + B * X = 2 • X := by
    rw [com, ← add_mul, add_comm Bᵀ, sk, smul_mul_assoc, one_mul]
  have cross (i j : I) : ∑ z, H (.inl i) z * H (.inr j) z = 2 * X i j := by
    rw [Fintype.sum_sum_type]
    simpa [H, Matrix.mul_apply, two_smul, two_mul, sym.apply j] using
      congrArg (fun A : Matrix I I ℤ => A i j) off
  have diag (i j : I) (ne : i ≠ j) :
      ∑ z, H (.inl i) z * H (.inl j) z = 0 := by
    rw [Fintype.sum_sum_type]
    simpa [H, Matrix.mul_apply, sym.apply j] using norm i j ne
  have diag' (i j : I) (ne : i ≠ j) :
      ∑ z, H (.inr i) z * H (.inr j) z = 0 := by
    rw [Fintype.sum_sum_type, add_comm]
    have h := norm i j ne
    rw [← normal] at h
    simpa [H, Matrix.mul_apply, sym.apply j] using h
  refine ⟨H, hs, ?_, fun _ _ => rfl, cross, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [H, sx, sb]
  · rintro (i|i) (j|j) ne
    · rw [diag i j (fun eq => ne (congrArg Sum.inl eq))]
      norm_num
    · rw [cross]
      rcases sx i j with e|e <;> norm_num [e]
    · rw [sum_congr (s₂ := univ) rfl (fun z _ => mul_comm (H (.inr i) z) (H (.inl j) z)), cross]
      rcases sx j i with e|e <;> norm_num [e]
    · rw [diag' i j (fun eq => ne (congrArg Sum.inr eq))]
      norm_num

end

theorem mixedOrder (m : ℕ)
    (X B : Matrix (Fin (2*m)) (Fin (2*m)) ℤ)
    (sym : X.IsSymm)
    (sx : ∀ i j, X i j = 1 ∨ X i j = -1)
    (sb : ∀ i j, B i j = 1 ∨ B i j = -1)
    (sk : B + Bᵀ = 2 • (1 : Matrix (Fin (2*m)) (Fin (2*m)) ℤ))
    (com : X * B = Bᵀ * X)
    (norm : ∀ i j, i ≠ j → (X * X + B * Bᵀ) i j = 0) :
    ∃ H : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 2 := by
  obtain ⟨H, hs, hp, _, _, g⟩ := mixed X B sym sx sb sk com norm
  obtain ⟨M, ms, mp, mg⟩ := restrict_bound (4*m) (by simp; omega) 2 H hs hp g
  exact ⟨M, ms, mp, fun i j hij => by have h := mg i j hij; simp at h; omega⟩

def H1 : Prop :=
  ∀ m : ℕ, 88 < m → m % 2 = 0 →
    (¬ ∃ X B : Matrix (Fin (2*m)) (Fin (2*m)) ℤ, X.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      B + Bᵀ = 2 • (1 : Matrix (Fin (2*m)) (Fin (2*m)) ℤ) ∧ X * B = Bᵀ * X ∧
      ∀ i j, i ≠ j → (X * X + B * Bᵀ) i j = 0) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 88 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

def H2 : Prop :=
  ∀ m : ℕ, 88 < m → m % 2 = 1 →
    (¬ ∃ X B : Matrix (Fin (2*m)) (Fin (2*m)) ℤ, X.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      B + Bᵀ = 2 • (1 : Matrix (Fin (2*m)) (Fin (2*m)) ℤ) ∧ X * B = Bᵀ * X ∧
      ∀ i j, i ≠ j → (X * X + B * Bᵀ) i j = 0) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 88 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R3_H2_R1.H1 := by
  intro h1 h2 m hm _
  by_cases le : m ≤ 88
  · exact through352 3 (4*m) (by decide) (by omega) (by omega)
  by_cases covered : ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 88 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))
  · obtain ⟨l, he, hl⟩ := covered
    obtain ⟨H, hs, hp, hg⟩ := cut (products l hl) (n := 4*m) (by omega)
    exact ⟨H, hs, hp, fun i j ne => (hg i j ne).trans (by omega)⟩
  by_cases mix : ∃ X B : Matrix (Fin (2*m)) (Fin (2*m)) ℤ, X.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      B + Bᵀ = 2 • (1 : Matrix (Fin (2*m)) (Fin (2*m)) ℤ) ∧ X * B = Bᵀ * X ∧
      ∀ i j, i ≠ j → (X * X + B * Bᵀ) i j = 0
  · obtain ⟨X, B, sym, sx, sb, sk, com, norm⟩ := mix
    obtain ⟨H, hs, hp, hg⟩ := mixedOrder m X B sym sx sb sk com norm
    exact ⟨H, hs, hp, fun i j ne => (hg i j ne).trans (by decide)⟩
  by_cases ev : m % 2 = 0
  · exact h1 m (by omega) ev mix covered
  · exact h2 m (by omega) (by omega) mix covered

end OMA.R_arxiv_2307_09736_R3_H2_R1_H1_R4
