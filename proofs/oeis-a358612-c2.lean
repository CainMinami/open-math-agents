import OMAStatements.S_oeis_a358612_c2

/-! Every `n > 0` is `2^g (2h+1)`, and `T n k = (k-1)^g T h (k-1) + k^(g+1) T h k`; this gives the
first and third formulas. For the second, inclusion-exclusion over the excedance conditions counts
the permutations by a functional `R n` that is computed along the binary digits of `n`, and the
signed row sums of `T` obey the same recursion. -/

namespace OMA.P_oeis_a358612_c2

open OMA.S_oeis_a358612_c2 Finset

/-! ### The table `T` -/

lemma T_zero (n : ℕ) : T n 0 = 0 := by rw [T]
lemma T_one (n : ℕ) : T n 1 = 1 := by rw [T]; cases n <;> simp

lemma T_form (h g : ℕ) : ∀ k, T (2 ^ g * (2 * h + 1)) (k + 1) =
    (k : ℚ) ^ g * T h k + (k + 1 : ℚ) ^ (g + 1) * T h (k + 1) := by
  induction g with
  | zero =>
    rintro (_ | k)
    · simp [T_one, T_zero]
    · rw [pow_zero, one_mul, T, dif_neg (by omega), show (2 * h + 1) / 2 = h by omega,
        if_neg (by omega)]
      push_cast; ring
  | succ g ih =>
    intro k
    rw [pow_succ', mul_assoc]
    induction k with
    | zero => simp [T_one, T_zero]
    | succ k ihk =>
      have hp : 0 < 2 ^ g * (2 * h + 1) := by positivity
      rw [T, dif_neg (by omega), Nat.mul_div_cancel_left _ two_pos, if_pos (by omega), ihk, ih, ih]
      push_cast
      field_simp
      ring

lemma decomp (n : ℕ) (h : 0 < n) : ∃ g k, n = 2 ^ g * (2 * k + 1) := by
  obtain ⟨g, _, ⟨k, rfl⟩, e⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'; exact ⟨g, k, e⟩

lemma lt_form (g k : ℕ) : k < 2 ^ g * (2 * k + 1) :=
  (show k < 2 * k + 1 by omega).trans_le (Nat.le_mul_of_pos_left _ (by positivity))

lemma wt_form (g h : ℕ) : wt (2 ^ g * (2 * h + 1)) = wt h + 1 := by
  rw [wt, Nat.digits_base_pow_mul one_lt_two (by omega), add_comm (2 * h),
    Nat.digits_add 2 one_lt_two 1 h one_lt_two (by omega)]
  simp [wt, List.count_replicate]

lemma T_big (n : ℕ) : ∀ k, wt n + 2 < k → T n k = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [T]; simp
    · obtain ⟨g, h, rfl⟩ := decomp n hn
      rw [wt_form] at hk
      rw [T_form, ih h (lt_form g h) _ (by omega), ih h (lt_form g h) _ (by omega)]; simp

lemma A284_form (g h : ℕ) :
    A284005 (2 ^ g * (2 * h + 1)) = (wt h + 2) ^ (g + 1) * A284005 h := by
  have hr : ∀ n, 0 < n → A284005 n = (1 + wt n) * A284005 (n / 2) := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [A284005]
  induction g with
  | zero =>
    rw [hr _ (by positivity), wt_form, show 2 ^ 0 * (2 * h + 1) / 2 = h by omega]; ring
  | succ g ih =>
    rw [hr _ (by positivity), wt_form, pow_succ' 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos, ih]
    ring

lemma part1 (n : ℕ) : T n (wt n + 2) = A341392 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [A341392, A284005, wt, T]
    · obtain ⟨g, h, rfl⟩ := decomp n hn
      rw [wt_form, T_form, T_big h (wt h + 2 + 1) (by omega), ih h (lt_form g h), A341392,
        A341392, wt_form, A284_form, show 1 + (wt h + 1) = (1 + wt h) + 1 by ring,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring

lemma A025_form (g h : ℕ) : A025480 (2 ^ g * (2 * h + 1) - 1) = h := by
  induction g with
  | zero =>
    rw [pow_zero, one_mul, Nat.add_sub_cancel]
    rcases h with _ | h
    · simp [A025480]
    · rw [Nat.mul_succ, A025480, if_pos (by omega)]; omega
  | succ g ih =>
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ g * (2 * h + 1) = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by positivity)
    rw [hm, Nat.add_sub_cancel] at ih
    rw [pow_succ', mul_assoc, hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, A025480,
      if_neg (by omega), show (2 * m + 1) / 2 = m by omega, ih]

lemma part3 (n k : ℕ) (hn : 0 < n) (hk : 1 < k) :
    T n k = ((k : ℚ) - 1) ^ padicValNat 2 n * T (A025480 (n - 1)) (k - 1) +
        (k : ℚ) ^ (padicValNat 2 n + 1) * T (A025480 (n - 1)) k := by
  obtain ⟨g, h, rfl⟩ := decomp n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.le
  have hv : padicValNat 2 (2 ^ g * (2 * h + 1)) = g := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  rw [hv, A025_form, T_form]
  simp

/-! ### Counting permutations with upper bounds -/

section count
variable (n : ℕ)

def Sat (C : Finset ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ p : Fin n, p.val ∈ C → σ p ≤ p

lemma card_step (C : Finset ℕ) (p : ℕ) (hC : C ⊆ range p) (hp : p < n) :
    (n - C.card) * (Sat n (insert p C)).card = (p + 1 - C.card) * (Sat n C).card := by
  set P : Fin n := ⟨p, hp⟩
  have hlt : ∀ c ∈ C, c < p := fun c hc => mem_range.mp (hC hc)
  set D : Finset (Fin n) := C.attachFin fun c hc => (hlt c hc).trans hp with hD
  have hDc : D.card = C.card := card_attachFin _ _
  have h3 := card_mul_eq_card_mul (s := Sat n C) (t := Dᶜ) (m := p + 1 - C.card)
    (n := (Sat n (insert p C)).card) (fun (σ : Equiv.Perm (Fin n)) q => σ q ≤ P)
    (fun σ hσ => by
      rw [show Dᶜ.bipartiteAbove _ σ = (Iic P).map σ.symm.toEmbedding \ D by
          ext; simp [bipartiteAbove, and_comm],
        card_sdiff_of_subset, card_map, Fin.card_Iic, hDc]
      intro q hq
      have hq' : q.val ∈ C := by simpa [hD] using hq
      simpa using ((mem_filter.mp hσ).2 q hq').trans (Fin.le_def.mpr (hlt _ hq').le : q ≤ P))
    (fun q hq => by
      have hq' : q.val ∉ C := by simpa [hD] using hq
      refine card_equiv (Equiv.mulRight (Equiv.swap q P)) fun σ => ?_
      have hs : ∀ r : Fin n, r.val ∈ C → Equiv.swap q P r = r := fun r hr =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hq' (h ▸ hr)) (fun h => (hlt _ hr).ne (h ▸ rfl))
      simp only [Sat, bipartiteBelow, mem_filter, mem_univ, true_and, Equiv.coe_mulRight,
        Equiv.Perm.coe_mul, Function.comp_apply, mem_insert, or_imp, forall_and,
        show ∀ r : Fin n, r.val = p ↔ r = P from fun r => (Fin.ext_iff (b := P)).symm, forall_eq,
        Equiv.swap_apply_right]
      rw [and_comm]
      exact and_congr_right' (forall₂_congr fun r hr => by rw [hs r hr]))
  rw [card_compl, Fintype.card_fin, hDc] at h3
  rw [← h3, mul_comm]

def Pi (C : Finset ℕ) : ℕ := ∏ c ∈ C, (c + 1 - (C.filter (· < c)).card)

lemma Pi_insert (C : Finset ℕ) (p : ℕ) (hC : C ⊆ range p) :
    Pi (insert p C) = (p + 1 - C.card) * Pi C := by
  have hlt : ∀ c ∈ C, c < p := fun c hc => mem_range.mp (hC hc)
  rw [Pi, prod_insert fun h => (hlt p h).false, filter_insert, if_neg (lt_irrefl p),
    filter_true_of_mem hlt]
  congr 1
  exact prod_congr rfl fun c hc => by rw [filter_insert, if_neg (hlt c hc).le.not_gt]

lemma card_bound (C : Finset ℕ) (p : ℕ) (hC : C ⊆ range p) : C.card ≤ p := by
  simpa using card_le_card hC

lemma card_Sat (C : Finset ℕ) :
    (∀ c ∈ C, c < n) → (Sat n C).card = Pi C * (n - C.card).factorial := by
  induction C using induction_on_max with
  | empty => simp [Sat, Pi, Fintype.card_perm]
  | insert p C hlt ih =>
    intro h
    have hC : C ⊆ range p := fun c hc => mem_range.mpr (hlt c hc)
    have hp := h p (mem_insert_self _ _)
    have h1 := card_step n C p hC hp
    have := card_bound C p hC
    obtain ⟨d, hd⟩ : ∃ d, n - C.card = d + 1 := ⟨n - C.card - 1, by omega⟩
    rw [ih fun c hc => h c (mem_insert_of_mem hc), hd, Nat.factorial_succ] at h1
    rw [Pi_insert C p hC, card_insert_of_notMem fun h => (hlt p h).false,
      show n - (C.card + 1) = d by omega]
    exact Nat.eq_of_mul_eq_mul_left d.add_one_pos (h1.trans (by ring))
end count

/-! ### The functional -/

def al (e : ℕ → Bool) (q : ℕ) : ℚ := if e q then 1 else 0
def be (e : ℕ → Bool) (q : ℕ) : ℚ := if e q then -1 else 1

def Psi (e : ℕ → Bool) (p : ℕ) (φ : ℕ → ℚ) : ℚ :=
  ∑ C ∈ (range p).powerset,
    (∏ q ∈ C, be e q) * (∏ q ∈ range p \ C, al e q) * (Pi C * φ (p - C.card))

lemma Psi_succ (e : ℕ → Bool) (p : ℕ) (φ : ℕ → ℚ) : Psi e (p + 1) φ =
    Psi e p (fun j => al e p * φ (j + 1) + be e p * ((j + 1) * φ j)) := by
  unfold Psi
  rw [range_add_one, sum_powerset_insert (by simp), ← sum_add_distrib]
  refine sum_congr rfl fun C hC => ?_
  have hC := mem_powerset.mp hC
  have hc := card_bound _ _ hC
  have hp : p ∉ C := fun h => by simpa using hC h
  rw [insert_sdiff_of_notMem _ hp, prod_insert (by simp), prod_insert hp, insert_sdiff_insert,
    card_insert_of_notMem hp, Pi_insert C p hC, sdiff_insert_of_notMem (by simp),
    show p + 1 - (C.card + 1) = p - C.card by omega,
    show p + 1 - C.card = (p - C.card) + 1 by omega]
  push_cast
  ring

lemma Psi_congr (e f : ℕ → Bool) (p : ℕ) (h : ∀ q < p, e q = f q) (φ : ℕ → ℚ) :
    Psi e p φ = Psi f p φ := by
  induction p generalizing φ with
  | zero => simp [Psi]
  | succ p ih =>
    rw [Psi_succ, Psi_succ, al, al, be, be, h p (by omega), ih (fun q hq => h q (by omega))]

/-- The functional along the binary digits of `n`, from the top. -/
def R (n : ℕ) (φ : ℕ → ℚ) : ℚ := Psi (fun q => n.testBit (n.size - 1 - q)) n.size φ

lemma R_bit (b : Bool) (h : ℕ) (h0 : Nat.bit b h ≠ 0) (φ : ℕ → ℚ) : R (Nat.bit b h) φ =
    R h (fun j => (if b then 1 else 0) * φ (j + 1) + (if b then -1 else 1) * ((j + 1) * φ j)) := by
  rw [R, Nat.size_bit h0, Psi_succ]
  simp only [al, be, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_bit_zero]
  refine Psi_congr _ _ _ (fun q hq => ?_) _
  rw [show h.size - q = h.size - 1 - q + 1 by omega, Nat.testBit_bit_succ]

lemma R_form (g h : ℕ) (φ : ℕ → ℚ) : R (2 ^ g * (2 * h + 1)) φ =
    R h (fun j => (j + 2) ^ g * φ (j + 1) - (j + 1) * ((j + 1) ^ g * φ j)) := by
  induction g generalizing φ with
  | zero =>
    rw [pow_zero, one_mul]
    refine (R_bit true h (by simp) φ).trans ?_
    simp [sub_eq_add_neg]
  | succ g ih =>
    rw [pow_succ', mul_assoc]
    refine (R_bit false _ (by simp) φ).trans ?_
    rw [ih]
    congr 1
    funext j
    simp
    ring

/-- The permutations with the excedance set coded by `n`. -/
lemma count_R (n : ℕ) : (A329369 n : ℚ) = R n (fun j => (j + 1) * (j.factorial : ℚ)) := by
  set m := n.size + 1 with hm
  set e : ℕ → Bool := fun q => decide (q < n.size) && n.testBit (n.size - 1 - q) with he
  have h1 : R n (fun j => (j + 1) * (j.factorial : ℚ)) = Psi e m (fun j => (j.factorial : ℚ)) := by
    rw [hm, Psi_succ]
    simp only [al, be, he, lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, if_false,
      zero_mul, one_mul, zero_add]
    exact Psi_congr _ _ _ (fun q hq => by simp [hq]) _
  have h2 : ((Ico 1 m).filter fun i => n.testBit (i - 1)).image (fun i => m - i) =
      (univ.filter fun p : Fin m => e p).image (fun p => p.val + 1) := by
    ext x
    simp only [mem_image, mem_filter, mem_Ico, mem_univ, true_and, he, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨hi, b⟩, rfl⟩
      refine ⟨⟨m - i - 1, by omega⟩, ⟨show m - i - 1 < n.size by omega, ?_⟩,
        show m - i - 1 + 1 = m - i by omega⟩
      rwa [show n.size - 1 - (m - i - 1) = i - 1 by omega]
    · rintro ⟨p, ⟨a, b⟩, rfl⟩
      refine ⟨n.size - p, ⟨by omega, ?_⟩, by omega⟩
      rwa [show n.size - p - 1 = n.size - 1 - p by omega]
  let ind : Equiv.Perm (Fin m) → ℕ → ℚ := fun σ q =>
    if (∀ p : Fin m, p.val = q → σ p ≤ p) then 1 else 0
  have h3 : ∀ σ : Equiv.Perm (Fin m), (if ∀ p : Fin m, (p < σ p ↔ e p = true) then (1 : ℚ) else 0)
      = ∏ q ∈ range m, (be e q * ind σ q + al e q) := by
    intro σ
    rw [← Fin.prod_univ_eq_prod_range]
    have : ∀ p : Fin m, be e p * ind σ p + al e p = if (p < σ p ↔ e p = true) then 1 else 0 := by
      intro p
      simp only [ind, be, al, Fin.val_inj, forall_eq, ← not_le]
      split_ifs <;> simp_all
    simp [this, prod_boole]
  have h4 : (A329369 n : ℚ) = ∑ σ : Equiv.Perm (Fin m),
      (if ∀ p : Fin m, (p < σ p ↔ e p = true) then (1 : ℚ) else 0) := by
    rw [sum_boole]
    unfold A329369
    have hf : Function.Injective fun p : Fin m => p.val + 1 :=
      (add_left_injective 1).comp Fin.val_injective
    exact congrArg (fun s : Finset _ => (s.card : ℚ)) (filter_congr fun σ _ => by
      rw [h2, (image_injective hf).eq_iff, Finset.ext_iff]; simp; rfl)
  have h5 : ∀ C ⊆ range m, ∑ σ : Equiv.Perm (Fin m), ∏ q ∈ C, ind σ q =
      (Pi C * (m - C.card).factorial : ℚ) := by
    intro C hC
    simp only [ind, prod_boole]
    rw [sum_boole, ← Nat.cast_mul, ← card_Sat m C fun c hc => mem_range.mp (hC hc)]
    congr 2
    exact filter_congr fun σ _ => ⟨fun h p hp => h p.val hp p rfl, fun h q hq p e => h p (e ▸ hq)⟩
  rw [h4, h1, sum_congr rfl fun σ _ => h3 σ]
  simp only [prod_add, prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun C hC => ?_
  rw [← sum_mul, ← mul_sum, h5 C (mem_powerset.mp hC)]
  ring

/-! ### The signed sums of `T` -/

lemma signed (k : ℕ) : ∀ f : ℕ → ℚ,
    ∑ i ∈ range (wt k + 3), f i * T k i * (-1) ^ (wt k + 2 - i) =
      R k (fun j => f (j + 2) - (j + 1) * f (j + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [wt, sum_range_succ, T, R, Psi, Pi]
      ring
    · obtain ⟨g, h, rfl⟩ := decomp k hk
      have h1 := ih h (lt_form g h) fun i => (i : ℚ) ^ g * (f (i + 1) - i * f i)
      have h2 := sum_range_sub
        (fun i => (i : ℚ) ^ (g + 1) * f i * T h i * (-1) ^ (wt h + 3 - i)) (wt h + 3)
      rw [T_big h (wt h + 3) (by omega), T_zero] at h2
      simp only [mul_zero, zero_mul, sub_self] at h2
      rw [R_form, wt_form, sum_range_succ', T_zero, mul_zero, zero_mul, add_zero]
      refine Eq.trans ?_ (h1.trans (by congr 1; funext j; push_cast; ring))
      rw [← sub_eq_zero, ← sum_sub_distrib, ← h2]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [T_form, show wt h + 1 + 2 - (i + 1) = wt h + 2 - i by omega,
        show wt h + 3 - i = wt h + 2 - i + 1 by omega]
      push_cast
      ring

lemma part2 (m k : ℕ) : ∑ i ∈ Icc 1 (wt k + 2),
    ((i.factorial : ℚ) * (i : ℚ) ^ m * T k i * (-1) ^ (wt k + 2 - i)) =
      (A329369 (2 ^ m * (2 * k + 1)) : ℚ) := by
  rw [count_R, R_form]
  refine (sum_subset (s₂ := range (wt k + 3)) (fun i hi => ?_) fun i hi hi' => ?_).trans
    ((signed k fun i => (i.factorial : ℚ) * (i : ℚ) ^ m).trans
      (by congr 1; funext j; simp [Nat.factorial_succ]; ring))
  · simp at hi ⊢; omega
  · obtain rfl : i = 0 := by simp at hi hi'; omega
    simp [T_zero]

end OMA.P_oeis_a358612_c2

open OMA.S_oeis_a358612_c2 OMA.P_oeis_a358612_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358612_c2.main :=
  ⟨part1, part2, part3⟩
