import OMAStatements.S_oeis_a394682
import Mathlib

namespace OCX
open Finset Matrix Filter Topology Asymptotics

/-! ### counting triangular arrays -/
def cnt : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 1
  | m + 1, ν => ∑ μ ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)), cnt m μ

theorem cnt_det (m : ℕ) : ∀ ν : Fin m → ℕ, Monotone ν →
    (cnt m ν : ℝ) = (Matrix.of fun i j : Fin m => ((ν i + i).choose j : ℝ)).det := by
  induction m with
  | zero => intro ν _; simp [cnt]
  | succ m ih =>
    intro ν hν
    have hmono : ∀ μ ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)), Monotone μ := by
      intro μ hμ
      simp only [Fintype.mem_piFinset, mem_Icc] at hμ
      exact monotone_iff_forall_lt.2 fun i j h => (hμ i).2.trans ((hν (Fin.succ_le_castSucc_iff.2 h)).trans (hμ j).1)
    have hsum := (Matrix.detRowAlternating (R := ℝ) (n := Fin m)).toMultilinearMap.map_sum_finset
      (fun (i : Fin m) (k : ℕ) (j : Fin m) => ((k + i).choose j : ℝ)) (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ))
    let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := .of fun i j => (ν i + i).choose j
    let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := .of fun i j => Fin.cases (A 0 j) (fun i' => A i'.succ j - A i'.castSucc j) i
    have hAB : A.det = B.det := det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (by simp [B]) (by simp [B])
    rw [cnt, Nat.cast_sum, sum_congr rfl fun μ hμ => ih μ (hmono μ hμ)]
    change _ = A.det
    rw [hAB, det_succ_column_zero, Fin.sum_univ_succ]
    simp [A, B]
    refine hsum.symm.trans (congrArg det ?_)
    ext i j
    rw [Finset.sum_apply, ← Ico_add_one_right_eq_Icc]
    have := sum_Ico_sub (fun k => ((k + i).choose (j+1) : ℝ)) (Nat.le_succ_of_le (hν i.castSucc_lt_succ.le))
    simp only [add_right_comm _ 1] at this
    refine (sum_congr rfl fun k _ => ?_).trans this
    simp [Nat.choose_succ_succ']

/-! ### an abstract bound -/
lemma abs_bound {X : Type*} (r : X → (k : ℕ) → Fin k → ℕ) : ∀ (m : ℕ) (A : Finset X) (ν : Fin m → ℕ),
    (∀ x ∈ A, r x m = ν) →
    (∀ x ∈ A, ∀ k < m, ∀ i : Fin k, r x (k+1) i.castSucc ≤ r x k i ∧ r x k i ≤ r x (k+1) i.succ) →
    (∀ x ∈ A, ∀ y ∈ A, (∀ k < m, r x k = r y k) → x = y) → A.card ≤ cnt m ν := by
  intro m
  induction m with
  | zero => exact fun A ν _ _ h => card_le_one.2 fun x hx y hy => h x hx y hy (by simp)
  | succ m ih =>
    intro A ν hν hint hinj
    classical
    have hmap : ∀ x ∈ A, r x m ∈ Fintype.piFinset (fun i : Fin m => Icc (ν i.castSucc) (ν i.succ)) := fun x hx =>
      Fintype.mem_piFinset.2 fun i => mem_Icc.2 (hν x hx ▸ hint x hx m (by omega) i)
    rw [cnt, card_eq_sum_card_fiberwise hmap]
    refine sum_le_sum fun μ _ => ih _ μ (fun x hx => (mem_filter.1 hx).2) (fun x hx k hk => hint x (mem_filter.1 hx).1 k (by omega)) fun x hx y hy h => ?_
    rw [mem_filter] at hx hy
    exact hinj x hx.1 y hy.1 fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h k) fun e => e ▸ hx.2.trans hy.2.symm

/-! ### lower sets of the cube -/
section cube
variable (n : ℕ)
abbrev Cube := Fin n × Fin n × Fin n

noncomputable def pp (I : Set (Cube n)) (a b : ℕ) : ℕ :=
  {k : Fin n | ∃ x ∈ I, a ≤ (x.1 : ℕ) ∧ b ≤ (x.2.1 : ℕ) ∧ k ≤ x.2.2}.ncard

lemma pp_inj (I J : Set (Cube n)) (hI : IsLowerSet I) (hJ : IsLowerSet J) (h : ∀ a b : Fin n, pp n I a b = pp n J a b) : I = J := by
  ext ⟨a, b, k⟩
  have key : ∀ I : Set (Cube n), IsLowerSet I → IsLowerSet {k | (a, b, k) ∈ I} ∧ pp n I a b = {k | (a, b, k) ∈ I}.ncard :=
    fun I hI => ⟨fun _ _ h => hI ⟨le_rfl, le_rfl, h⟩,
      congrArg Set.ncard (Set.ext fun _ => ⟨fun ⟨_, hx, h⟩ => hI h hx, fun h => ⟨_, h, le_rfl, le_rfl, le_rfl⟩⟩)⟩
  obtain ⟨l1, e1⟩ := key I hI
  obtain ⟨l2, e2⟩ := key J hJ
  have e := h a b
  rw [e1, e2] at e
  have : {k | (a, b, k) ∈ I} = {k | (a, b, k) ∈ J} :=
    (le_total (α := LowerSet (Fin n)) ⟨_, l1⟩ ⟨_, l2⟩).elim (fun h => Set.eq_of_subset_of_ncard_le h e.ge) fun h => (Set.eq_of_subset_of_ncard_le h e.le).symm
  exact Set.ext_iff.1 this k

noncomputable def row (I : Set (Cube n)) (k : ℕ) (i : Fin k) : ℕ :=
  if n ≤ (i : ℕ) then n else pp n I (n - 1 - i) (k - 1 - i)

def top (i : ℕ) : ℕ := if n ≤ i then n else 0

lemma row_top (I : Set (Cube n)) : row n I (2 * n) = fun i : Fin (2 * n) => top n i := by
  funext i
  unfold row top
  split_ifs
  · rfl
  · have (x : Cube n) : ¬ 2 * n - 1 - (i:ℕ) ≤ x.2.1 := by have := x.2.1.2; omega
    simp [pp, this]

lemma row_inter (I : Set (Cube n)) (k : ℕ) (i : Fin k) :
    row n I (k+1) i.castSucc ≤ row n I k i ∧ row n I k i ≤ row n I (k+1) i.succ := by
  have anti : ∀ a a' b b', a ≤ a' → b ≤ b' → pp n I a' b' ≤ pp n I a b := fun _ _ _ _ ha hb =>
    Set.ncard_le_ncard fun _ ⟨x, hx, h1, h2, h⟩ => ⟨x, hx, ha.trans h1, hb.trans h2, h⟩
  have le : ∀ a b, pp n I a b ≤ n := fun _ _ => (Set.ncard_le_card _).trans_eq (Nat.card_fin n)
  unfold row
  simp only [Fin.val_castSucc, Fin.val_succ]
  constructor <;> split_ifs <;> first | rfl | omega | exact le _ _ | exact anti _ _ _ _ (by omega) (by omega)

lemma lower_count : Nat.card {I : Set (Cube n) // IsLowerSet I} ≤ cnt (2 * n) (fun i => top n i) := by
  classical
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine abs_bound (fun x : {I : Set (Cube n) // IsLowerSet I} => row n x.1) _ _ _ (fun x _ => row_top n x.1) (fun x _ k _ => row_inter n x.1 k)
    fun x _ y _ h => Subtype.ext (pp_inj n _ _ x.2 y.2 fun a b => ?_)
  have := a.2
  have := b.2
  have e := congrFun (h (b + n - a) (by omega)) ⟨n - 1 - a, by omega⟩
  simp only [row, show ¬ n ≤ n - 1 - (a:ℕ) by omega, if_false] at e
  convert e using 2 <;> omega

lemma convex_count : Nat.card {S : Set (Cube n) // S.OrdConnected} ≤ cnt (2 * n) (fun i => top n i) ^ 2 := by
  let f : {S : Set (Cube n) // S.OrdConnected} → {I : Set (Cube n) // IsLowerSet I} × {I : Set (Cube n) // IsLowerSet I} := fun S =>
    (⟨lowerClosure S.1, (lowerClosure S.1).lower⟩,
     ⟨lowerClosure S.1 \ S.1, fun _ _ h ⟨hx, hn⟩ => ⟨(lowerClosure S.1).lower h hx, fun hy => let ⟨_, hs, hxs⟩ := hx; hn (S.2.out hy hs ⟨h, hxs⟩)⟩⟩)
  rw [sq]
  refine (Nat.card_le_card_of_injective f fun S T h => Subtype.ext ?_).trans
    ((Nat.card_prod _ _).trans_le (Nat.mul_le_mul (lower_count n) (lower_count n)))
  simp only [f, Prod.ext_iff, Subtype.ext_iff] at h
  rw [← Set.sdiff_sdiff_cancel_left (subset_lowerClosure (s := S.1)), h.2, h.1, Set.sdiff_sdiff_cancel_left subset_lowerClosure]
end cube

/-! ### the product formula -/
noncomputable def Sf (M : ℕ) : ℝ := ∑ m ∈ range M, Real.log (m.factorial : ℝ)

lemma desc (N t : ℕ) : ∏ i ∈ range t, ((N:ℝ) - i) = N.descFactorial t := by
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

lemma log_cnt (n : ℕ) : Real.log (cnt (2 * n) (fun i => top n i)) = Sf (3 * n) - 3 * Sf (2 * n) + 3 * Sf n := by
  let v : ℕ → ℝ := fun i => (top n i + i : ℕ)
  have h1 : (∏ j ∈ range (2*n), (j.factorial:ℝ)) * cnt (2*n) (fun i => top n i) = ∏ j ∈ range (2*n), ∏ i ∈ range j, (v j - v i) := by
    have mono : Monotone fun i : Fin (2*n) => top n i := fun i j (h : (i:ℕ) ≤ j) => by
      simp only [top]; split_ifs <;> omega
    have pf : ∏ i : Fin (2*n), ∏ j ∈ Ioi i, (v j - v i) = ∏ j ∈ range (2*n), ∏ i ∈ range j, (v j - v i) := by
      rw [prod_comm' (t' := univ) (s' := fun j : Fin (2*n) => Iio j) (by simp), ← Fin.prod_univ_eq_prod_range fun j => ∏ i ∈ range j, (v j - v i)]
      exact prod_congr rfl fun j _ => by rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]; rfl
    rw [← pf, ← det_vandermonde fun i : Fin (2*n) => v i, det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j => descPochhammer ℝ j)
      (descPochhammer_natDegree ℝ ·) (monic_descPochhammer ℝ ·), cnt_det _ _ mono, ← Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℝ)), ← det_mul_row]
    congr 1; ext i j
    simp only [v, of_apply, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have h2 : ∏ j ∈ range (2*n), ∏ i ∈ range j, (v j - v i) = (∏ j ∈ range n, (j.factorial:ℝ)) ^ 2 * ∏ t ∈ range n, ((2*n+t).descFactorial n : ℝ) := by
    rw [two_mul, prod_range_add, sq, mul_assoc]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      rw [← j.descFactorial_self, ← desc]
      refine prod_congr rfl fun i hi => ?_
      rw [mem_range] at hi hj
      simp [v, top, show ¬ n ≤ i by omega, show ¬ n ≤ j by omega]
    · rw [← prod_mul_distrib]
      refine prod_congr rfl fun t _ => ?_
      rw [prod_range_add, ← t.descFactorial_self, ← desc, ← desc, mul_comm]
      congr 1
      · refine prod_congr rfl fun s _ => ?_
        simp [v, top]
      · refine prod_congr rfl fun i hi => ?_
        simp [v, top, (mem_range.1 hi).not_ge]
        ring
  have d (t : ℕ) : Real.log ((2*n+t).descFactorial n) = Real.log (2*n+t).factorial - Real.log (n+t).factorial := by
    have := (Nat.descFactorial_pos.2 (show n ≤ 2*n+t by omega)).ne'
    rw [eq_sub_iff_add_eq', ← Real.log_mul (by positivity) (Nat.cast_ne_zero.2 this), ← Nat.cast_mul, show n+t = 2*n+t-n by omega, Nat.factorial_mul_descFactorial (by omega)]
  have G (s : Finset ℕ) : ∏ j ∈ s, (j.factorial:ℝ) ≠ 0 := prod_ne_zero_iff.2 fun _ _ => by positivity
  have P : ∏ t ∈ range n, ((2*n+t).descFactorial n : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun t _ => Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (by omega)).ne'
  have h3 := h1.trans h2
  have h4 := congrArg Real.log h3
  rw [Real.log_mul (G _) (right_ne_zero_of_mul (h3.trans_ne (mul_ne_zero (pow_ne_zero 2 (G _)) P))), Real.log_mul (pow_ne_zero 2 (G _)) P, Real.log_pow, Nat.cast_ofNat,
    Real.log_prod fun _ _ => by positivity, Real.log_prod fun _ _ => by positivity, Real.log_prod (prod_ne_zero_iff.1 P), sum_congr rfl fun t _ => d t, sum_sub_distrib] at h4
  have e (m : ℕ) : Sf (m + n) = Sf m + ∑ t ∈ range n, Real.log (m+t).factorial := sum_range_add ..
  have a := e n
  have b := e (2*n)
  rw [← two_mul] at a
  rw [show 2*n+n = 3*n by ring] at b
  unfold Sf at *
  linarith

/-! ### asymptotics -/
lemma stolz {w g : ℕ → ℝ} (hg : 0 ≤ g) (hG : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop) (h : (fun n => w (n+1) - w n) =o[atTop] g) :
    w =o[atTop] fun n => ∑ i ∈ range n, g i := by
  have := (h.sum_range hg hG).add ((isLittleO_const_left (c := w 0)).2 (.inr (tendsto_norm_atTop_atTop.comp hG)))
  simpa only [sum_range_sub, sub_add_cancel] using this

lemma cnt_lim : Tendsto (fun n : ℕ => Real.log (cnt (2 * n) (fun i => top n i)) / (n:ℝ)^2) atTop (𝓝 (Real.log (3^9/2^12) / 2)) := by
  let w : ℕ → ℝ := fun n => Real.log (cnt (2 * n) (fun i => top n i)) - Real.log (3^9/2^12) / 2 * (n:ℝ)^2
  have hΔ : Tendsto (fun n => w (n+2) - w (n+1) - (w (n+1) - w n)) atTop (𝓝 0) := by
    have t (a b c : ℝ) : Tendsto (fun n : ℕ => (a + c*n)/(b + 2*n)) atTop (𝓝 (c/2)) := tendsto_add_mul_div_add_mul_atTop_nhds a b c two_ne_zero
    have := (((((((t 1 1 3).mul ((t 2 1 3).pow 2)).mul ((t 3 2 3).pow 3)).mul ((t 4 3 3).pow 2)).mul (t 5 3 3)).mul ((t 1 2 1).pow 3)).log
      (by norm_num)).sub_const (Real.log (3^9/2^12))
    convert this.congr fun n => ?_ using 2
    · norm_num
    simp only [w, log_cnt]
    simp (disch := positivity) only [Sf, mul_add, Nat.reduceMul, sum_range_succ, Nat.factorial_succ, Nat.cast_mul, Real.log_mul, Real.log_div, Real.log_pow]
    push_cast
    ring_nf
  have a := stolz (w := fun n => w (n+1) - w n) (g := fun _ => 1) (fun _ => zero_le_one) (by simpa using tendsto_natCast_atTop_atTop) ((isLittleO_one_iff ℝ).2 hΔ)
  have e (n : ℕ) : ∑ i ∈ range n, (2*(i:ℝ)+1) = (n:ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have b := stolz (w := w) (g := fun i => 2*(i:ℝ)+1) (fun i => show (0:ℝ) ≤ 2*i+1 by positivity)
    (by simp only [e]; exact (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    (a.trans_le fun i => by simp; rw [abs_of_nonneg] <;> linarith [i.cast_nonneg (α := ℝ)])
  simp only [e] at b
  have := b.tendsto_div_nhds_zero.add_const (Real.log (3^9/2^12) / 2)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [w]
  field_simp
  ring
end OCX

open OCX Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394682.main) := by
  rintro ⟨_, h⟩
  have hle : ∀ n : ℕ, Real.log (OMA.S_oeis_a394682.a n) / (n:ℝ)^2 ≤ 2 * (Real.log (cnt (2 * n) (fun i => top n i)) / (n:ℝ)^2) := by
    intro n
    have hpos : 0 < OMA.S_oeis_a394682.a n := by
      unfold OMA.S_oeis_a394682.a
      have : Nonempty {S : Set (Fin n × Fin n × Fin n) // S.OrdConnected} := ⟨⟨∅, Set.ordConnected_empty⟩⟩
      exact Nat.card_pos
    have h3 := Real.log_le_log (Nat.cast_pos.2 hpos) (by exact_mod_cast convex_count n : (OMA.S_oeis_a394682.a n : ℝ) ≤ (cnt (2 * n) (fun i => top n i) : ℝ)^2)
    rw [Real.log_pow, Nat.cast_ofNat] at h3
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  have := le_of_tendsto_of_tendsto' h (cnt_lim.const_mul 2) hle
  have h7 := Real.log_lt_log (by positivity) (by norm_num : ((3:ℝ)^9/2^12)^7 < 2^16)
  rw [Real.log_pow, Real.log_pow] at h7
  push_cast at h7
  linarith
