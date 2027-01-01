import OMAStatements.S_oeis_a358612_c2

/-! Every `n > 0` is `2^g (2h+1)`, and `T n k = (k-1)^g T h (k-1) + k^(g+1) T h k`; this gives the
first and third formulas. For the second, inclusion-exclusion over the excedance conditions counts
the permutations by a functional `R n` that is computed along the binary digits of `n`, and the
signed row sums of `T` obey the same recursion. -/

namespace OMA.P_oeis_a358612_c2

open OMA.S_oeis_a358612_c2

/-! ### The table `T` -/

lemma T_zero (n : ℕ) : T n 0 = 0 := by rw [T]
lemma T01 : T 0 1 = 1 := by rw [T]; simp
lemma T02 : T 0 2 = 1 := by rw [T]; simp
lemma T0 (k : ℕ) (h : 3 ≤ k) : T 0 k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [T]; simp
lemma T_one (n : ℕ) : T n 1 = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact T01
  · rw [T]; simp [h, h.ne']

lemma T_odd (h k : ℕ) (hk : 1 ≤ k) :
    T (2 * h + 1) (k + 1) = (k + 1) * T h (k + 1) + T h k := by
  rw [T, dif_neg (by omega), show (2 * h + 1) / 2 = h by omega, if_neg (by omega)]; ring

lemma T_even (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    T (2 * n) (k + 1) = (k + 1) * T n (k + 1) + T n k - (T (2 * n) k + T n k) / k := by
  rw [T, dif_neg (by omega), show (2 * n) / 2 = n by omega, if_pos (by omega)]

lemma T_form (h g : ℕ) : ∀ k, T (2 ^ g * (2 * h + 1)) (k + 1) =
    (k : ℚ) ^ g * T h k + (k + 1 : ℚ) ^ (g + 1) * T h (k + 1) := by
  induction g with
  | zero =>
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [T_one, T_zero]
    · rw [pow_zero, one_mul, T_odd h k hk]; ring
  | succ g ih =>
    intro k
    rw [show 2 ^ (g + 1) * (2 * h + 1) = 2 * (2 ^ g * (2 * h + 1)) by ring]
    induction k with
    | zero => simp [T_one, T_zero]
    | succ k ihk =>
      have hp : 1 ≤ 2 ^ g * (2 * h + 1) := Nat.mul_pos (by positivity) (by omega)
      have h0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [T_even _ _ hp (by omega), ihk, ih, ih]
      push_cast at h0 ⊢
      field_simp
      ring

lemma decomp (n : ℕ) (h : 0 < n) : ∃ g k, n = 2 ^ g * (2 * k + 1) := by
  obtain ⟨g, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  obtain ⟨k, rfl⟩ := hm
  exact ⟨g, k, e⟩

lemma lt_form (g k : ℕ) : k < 2 ^ g * (2 * k + 1) := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  nlinarith

lemma wt_odd (h : ℕ) : wt (2 * h + 1) = wt h + 1 := by
  unfold wt
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * h + 1) % 2 = 1 by omega,
    show (2 * h + 1) / 2 = h by omega, List.count_cons]; simp
lemma wt_even (h : ℕ) : wt (2 * h) = wt h := by
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · rfl
  unfold wt
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * h) % 2 = 0 by omega,
    show (2 * h) / 2 = h by omega, List.count_cons]; simp
lemma wt_form (g h : ℕ) : wt (2 ^ g * (2 * h + 1)) = wt h + 1 := by
  induction g with
  | zero => rw [pow_zero, one_mul, wt_odd]
  | succ g ih => rw [show 2 ^ (g + 1) * (2 * h + 1) = 2 * (2 ^ g * (2 * h + 1)) by ring, wt_even, ih]

lemma T_big (n : ℕ) : ∀ k, wt n + 2 < k → T n k = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact T0 k (by omega)
    · obtain ⟨g, h, rfl⟩ := decomp n hn
      rw [wt_form] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      rw [T_form, ih h (lt_form g h) j (by omega), ih h (lt_form g h) (j + 1) (by omega)]; simp

lemma A284_rec (n : ℕ) (h : 0 < n) : A284005 n = (1 + wt n) * A284005 (n / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [A284005]

lemma A284_form (g h : ℕ) :
    A284005 (2 ^ g * (2 * h + 1)) = (wt h + 2) ^ (g + 1) * A284005 h := by
  have hw := wt_form g h
  induction g with
  | zero =>
    rw [A284_rec _ (by positivity), hw, pow_zero, one_mul, show (2 * h + 1) / 2 = h by omega]; ring
  | succ g ih =>
    rw [A284_rec _ (by positivity), hw,
      show 2 ^ (g + 1) * (2 * h + 1) = 2 * (2 ^ g * (2 * h + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num), ih (wt_form g h)]; ring

lemma part1 (n : ℕ) : T n (wt n + 2) = A341392 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : wt 0 = 0 := by simp [wt]
      rw [A341392, this, T02]; simp [A284005]
    · obtain ⟨g, h, rfl⟩ := decomp n hn
      rw [A341392, wt_form, A284_form, show wt h + 1 + 2 = (wt h + 2) + 1 by ring, T_form,
        ih h (lt_form g h), T_big h (wt h + 2 + 1) (by omega), A341392,
        show 1 + (wt h + 1) = (1 + wt h) + 1 by ring, Nat.factorial_succ]
      have : ((1 + wt h).factorial : ℚ) ≠ 0 := by positivity
      push_cast
      have h2 : (1 + (wt h : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring

lemma A025_form (g h : ℕ) : A025480 (2 ^ g * (2 * h + 1) - 1) = h := by
  induction g with
  | zero =>
    rw [pow_zero, one_mul, Nat.add_sub_cancel]
    rcases h with _ | h
    · rw [Nat.mul_zero, A025480]
    · rw [show 2 * (h + 1) = (2 * h + 1) + 1 by ring, A025480, if_pos (by omega)]; omega
  | succ g ih =>
    have hp : 1 ≤ 2 ^ g * (2 * h + 1) := Nat.mul_pos (by positivity) (by omega)
    rw [show 2 ^ (g + 1) * (2 * h + 1) - 1 = (2 * (2 ^ g * (2 * h + 1)) - 2) + 1 by
      rw [pow_succ]; have : 2 ^ g * 2 * (2 * h + 1) = 2 * (2 ^ g * (2 * h + 1)) := by ring
      omega, A025480, if_neg (by omega)]
    rw [show (2 * (2 ^ g * (2 * h + 1)) - 2 + 1) / 2 = 2 ^ g * (2 * h + 1) - 1 by omega, ih]

lemma part3 (n k : ℕ) (hn : 0 < n) (hk : 1 < k) :
    T n k = ((k : ℚ) - 1) ^ padicValNat 2 n * T (A025480 (n - 1)) (k - 1) +
        (k : ℚ) ^ (padicValNat 2 n + 1) * T (A025480 (n - 1)) k := by
  obtain ⟨g, h, rfl⟩ := decomp n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.le
  have hv : padicValNat 2 (2 ^ g * (2 * h + 1)) = g := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  rw [hv, A025_form, T_form, Nat.add_sub_cancel]
  push_cast
  ring

/-! ### Counting permutations with upper bounds -/

section count
variable (n : ℕ)

def Sat (C : Finset ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ p : Fin n, p.val ∈ C → σ p ≤ p

lemma card_step (C : Finset ℕ) (p : ℕ) (hC : C ⊆ Finset.range p) (hp : p < n) :
    (n - C.card) * (Sat n (insert p C)).card = (p + 1 - C.card) * (Sat n C).card := by
  classical
  set P : Fin n := ⟨p, hp⟩
  set D : Finset (Fin n) := Finset.univ.filter fun q => q.val ∈ C with hD
  have hlt : ∀ c ∈ C, c < p := fun c hc => Finset.mem_range.mp (hC hc)
  have hDc : D.card = C.card := by
    refine Finset.card_bij (fun q _ => q.val) (by simp [hD]) (fun a _ b _ h => Fin.ext h) ?_
    intro c hc
    exact ⟨⟨c, (hlt c hc).trans hp⟩, by simp [hD, hc], rfl⟩
  have h1 : ∀ σ ∈ Sat n C, ((Finset.univ \ D).filter fun q => σ q ≤ P).card = p + 1 - C.card := by
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    have e : (Finset.univ \ D).filter (fun q => σ q ≤ P) =
        (Finset.univ.filter fun q => σ q ≤ P) \ D := by
      ext q; simp [and_comm]
    rw [e, Finset.card_sdiff_of_subset, hDc]
    · congr 1
      have : (Finset.univ.filter fun q => σ q ≤ P) = (Finset.Iic P).map σ.symm.toEmbedding := by
        ext q; simp
      rw [this, Finset.card_map, Fin.card_Iic]
    · intro q hq
      have hq' : q.val ∈ C := by simpa [hD] using hq
      have := hσ' q hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact this.trans (Fin.le_def.mpr (hlt _ hq').le)
  have h2 : ∀ q ∈ Finset.univ \ D, ((Sat n C).filter fun σ => σ q ≤ P).card =
      (Sat n (insert p C)).card := by
    intro q hq
    have hq' : q.val ∉ C := by simpa [hD] using hq
    have hP : P.val ∉ C := fun h => (hlt _ h).false
    refine Finset.card_equiv (Equiv.mulRight (Equiv.swap q P)) fun σ => ?_
    simp only [Sat, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
      Equiv.Perm.coe_mul, Function.comp_apply, Finset.mem_insert]
    have hs : ∀ r : Fin n, r.val ∈ C → Equiv.swap q P r = r := fun r hr =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hq' (h ▸ hr)) (fun h => hP (h ▸ hr))
    constructor
    · rintro ⟨a, b⟩ r (hr | hr)
      · have : r = P := Fin.ext hr
        rw [this, Equiv.swap_apply_right]; exact b
      · rw [hs r hr]; exact a r hr
    · intro a
      refine ⟨fun r hr => by have := a r (Or.inr hr); rwa [hs r hr] at this, ?_⟩
      have := a P (Or.inl rfl)
      rwa [Equiv.swap_apply_right] at this
  have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Sat n C) (t := Finset.univ \ D) (fun (σ : Equiv.Perm (Fin n)) q => σ q ≤ P)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at h3
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), hDc, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at h3
  rw [← h3, mul_comm]

def Pi (C : Finset ℕ) : ℕ := ∏ c ∈ C, (c + 1 - (C.filter (· < c)).card)

lemma Pi_insert (C : Finset ℕ) (p : ℕ) (hC : C ⊆ Finset.range p) :
    Pi (insert p C) = (p + 1 - C.card) * Pi C := by
  have hlt : ∀ c ∈ C, c < p := fun c hc => Finset.mem_range.mp (hC hc)
  have hp : p ∉ C := fun h => (hlt p h).false
  unfold Pi
  rw [Finset.prod_insert hp]
  congr 1
  · congr 2
    rw [Finset.filter_insert, if_neg (lt_irrefl p), Finset.filter_true_of_mem hlt]
  · refine Finset.prod_congr rfl fun c hc => ?_
    rw [Finset.filter_insert, if_neg (not_lt.mpr (hlt c hc).le)]

lemma card_le (C : Finset ℕ) (p : ℕ) (hC : C ⊆ Finset.range p) : C.card ≤ p := by
  simpa using Finset.card_le_card hC

lemma card_Sat (p : ℕ) (hp : p ≤ n) : ∀ C ⊆ Finset.range p,
    (Sat n C).card = Pi C * (n - C.card).factorial := by
  classical
  induction p with
  | zero =>
    intro C hC
    have : C = ∅ := by simpa using hC
    subst this
    simp [Sat, Pi, Fintype.card_perm]
  | succ p ih =>
    intro C hC
    by_cases h : p ∈ C
    · have hC' : C.erase p ⊆ Finset.range p := by
        intro c hc
        have h1 := Finset.mem_range.mp (hC (Finset.mem_of_mem_erase hc))
        have h2 := Finset.ne_of_mem_erase hc
        exact Finset.mem_range.mpr (by omega)
      have h1 := card_step n _ p hC' (by omega)
      have h2 := card_le _ _ hC'
      rw [ih (by omega) _ hC', Finset.insert_erase h] at h1
      have h3 := Pi_insert _ p hC'
      rw [Finset.insert_erase h] at h3
      have h4 : C.card = (C.erase p).card + 1 := (Finset.card_erase_add_one h).symm
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n - (C.erase p).card by omega)
      rw [h3, h4, show n - ((C.erase p).card + 1) = d by omega]
      rw [hd, Nat.factorial_succ] at h1
      refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) ?_
      rw [Nat.succ_eq_add_one, h1]; ring
    · refine ih (by omega) C fun c hc => ?_
      have h1 := Finset.mem_range.mp (hC hc)
      exact Finset.mem_range.mpr (by have : c ≠ p := fun e => h (e ▸ hc)
                                     omega)
end count

/-! ### The functional -/

def al (e : ℕ → Bool) (q : ℕ) : ℚ := if e q then 1 else 0
def be (e : ℕ → Bool) (q : ℕ) : ℚ := if e q then -1 else 1

def Psi (e : ℕ → Bool) (p : ℕ) (φ : ℕ → ℚ) : ℚ :=
  ∑ C ∈ (Finset.range p).powerset,
    (∏ q ∈ C, be e q) * (∏ q ∈ Finset.range p \ C, al e q) * (Pi C * φ (p - C.card))

lemma Psi_succ (e : ℕ → Bool) (p : ℕ) (φ : ℕ → ℚ) : Psi e (p + 1) φ =
    al e p * Psi e p (fun j => φ (j + 1)) + be e p * Psi e p (fun j => (j + 1) * φ j) := by
  unfold Psi
  rw [Finset.range_add_one, Finset.sum_powerset_insert (by simp), Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun C hC => ?_ <;>
    have hC := Finset.mem_powerset.mp hC <;> have hc := card_le _ _ hC <;>
    have hp : p ∉ C := fun h => by simpa using hC h
  · rw [Finset.insert_sdiff_of_notMem _ hp, Finset.prod_insert (by simp),
      show p + 1 - C.card = p - C.card + 1 by omega]
    ring
  · rw [Finset.prod_insert hp, Finset.insert_sdiff_insert, Finset.card_insert_of_notMem hp,
      Pi_insert C p hC, show p + 1 - (C.card + 1) = p - C.card by omega,
      Finset.sdiff_insert_of_notMem (by simp) ]
    rw [show p + 1 - C.card = (p - C.card) + 1 by omega]
    push_cast
    ring

lemma Psi_congr (e f : ℕ → Bool) (p : ℕ) (h : ∀ q < p, e q = f q) (φ : ℕ → ℚ) :
    Psi e p φ = Psi f p φ := by
  induction p generalizing φ with
  | zero => simp [Psi]
  | succ p ih =>
    rw [Psi_succ, Psi_succ, ih (fun q hq => h q (by omega)), ih (fun q hq => h q (by omega)),
      al, al, be, be, h p (by omega)]

/-- The functional along the binary digits of `n`, from the top. -/
def R (n : ℕ) (φ : ℕ → ℚ) : ℚ := Psi (fun q => n.testBit (n.size - 1 - q)) n.size φ

lemma R_zero (φ : ℕ → ℚ) : R 0 φ = φ 0 := by simp [R, Psi, Pi]

lemma R_odd (h : ℕ) (φ : ℕ → ℚ) : R (2 * h + 1) φ = R h (fun j => φ (j + 1) - (j + 1) * φ j) := by
  have hs : (2 * h + 1).size = h.size + 1 := by
    have := Nat.size_bit (b := true) (n := h) (by simp [Nat.bit])
    simpa [Nat.bit] using this
  have hc : ∀ φ : ℕ → ℚ, Psi (fun q => (2 * h + 1).testBit (h.size + 1 - 1 - q)) h.size φ = R h φ := by
    intro φ
    refine Psi_congr _ _ _ (fun q hq => ?_) φ
    rw [show h.size + 1 - 1 - q = (h.size - 1 - q) + 1 by omega, Nat.testBit_succ]
    congr 1; omega
  rw [R, hs, Psi_succ, hc, hc]
  simp only [al, be, show h.size + 1 - 1 - h.size = 0 by omega]
  simp only [Nat.testBit_zero, show (2 * h + 1) % 2 = 1 by omega, decide_true, if_true]
  unfold R Psi
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  ring

lemma R_even (h : ℕ) (h0 : 0 < h) (φ : ℕ → ℚ) : R (2 * h) φ = R h (fun j => (j + 1) * φ j) := by
  have hs : (2 * h).size = h.size + 1 := by
    have := Nat.size_bit (b := false) (n := h) (by simp [Nat.bit]; omega)
    simpa [Nat.bit] using this
  have hc : ∀ φ : ℕ → ℚ, Psi (fun q => (2 * h).testBit (h.size + 1 - 1 - q)) h.size φ = R h φ := by
    intro φ
    refine Psi_congr _ _ _ (fun q hq => ?_) φ
    rw [show h.size + 1 - 1 - q = (h.size - 1 - q) + 1 by omega, Nat.testBit_succ]
    congr 1; omega
  rw [R, hs, Psi_succ, hc, hc]
  simp only [al, be, show h.size + 1 - 1 - h.size = 0 by omega]
  simp [Nat.testBit_zero]

lemma R_form (g h : ℕ) (φ : ℕ → ℚ) : R (2 ^ g * (2 * h + 1)) φ =
    R h (fun j => (j + 2) ^ g * φ (j + 1) - (j + 1) * ((j + 1) ^ g * φ j)) := by
  induction g generalizing φ with
  | zero => rw [pow_zero, one_mul, R_odd]; simp
  | succ g ih =>
    rw [show 2 ^ (g + 1) * (2 * h + 1) = 2 * (2 ^ g * (2 * h + 1)) by ring,
      R_even _ (Nat.mul_pos (by positivity) (by omega)), ih]
    congr 1
    funext j
    push_cast
    ring

lemma ind_aux (Z : Prop) (b : Bool) [Decidable Z] [Decidable (¬ Z ↔ b = true)] :
    (if b = true then (-1 : ℚ) else 1) * (if Z then 1 else 0) + (if b = true then 1 else 0) =
      if (¬ Z ↔ b = true) then 1 else 0 := by
  by_cases h1 : Z <;> cases b <;> simp [h1]

/-- The permutations with the excedance set coded by `n`. -/
lemma count_R (n : ℕ) : (A329369 n : ℚ) = R n (fun j => (j + 1) * (j.factorial : ℚ)) := by
  classical
  set m := n.size + 1 with hm
  set e : ℕ → Bool := fun q => decide (q + 1 < m) && n.testBit (n.size - 1 - q) with he
  have h1 : R n (fun j => (j + 1) * (j.factorial : ℚ)) = Psi e m (fun j => (j.factorial : ℚ)) := by
    rw [hm, Psi_succ]
    have e0 : e n.size = false := by simp [he, hm]
    rw [al, be, e0]
    simp only [Bool.false_eq_true, if_false, zero_mul, one_mul, zero_add]
    refine Psi_congr _ _ _ (fun q hq => ?_) _
    simp [he, hm, hq]
  have h2 : ∀ σ : Equiv.Perm (Fin m),
      ((Finset.univ.filter fun p : Fin m => p < σ p).image (fun p => p.val + 1) =
        ((Finset.Ico 1 m).filter fun i => n.testBit (i - 1)).image (fun i => m - i)) ↔
      ∀ p : Fin m, (p < σ p ↔ e p.val = true) := by
    intro σ
    have key : ∀ p : Fin m, (p.val + 1 ∈ ((Finset.Ico 1 m).filter fun i =>
        n.testBit (i - 1)).image (fun i => m - i)) ↔ e p.val = true := by
      intro p
      have hp := p.isLt
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, he, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨⟨a, b⟩, c⟩, d⟩
        refine ⟨by omega, ?_⟩
        rwa [show n.size - 1 - p.val = i - 1 by omega]
      · rintro ⟨a, b⟩
        refine ⟨m - 1 - p.val, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rwa [show m - 1 - p.val - 1 = n.size - 1 - p.val by omega]
    have key2 : ∀ p : Fin m, (p.val + 1 ∈ (Finset.univ.filter fun p : Fin m => p < σ p).image
        (fun p => p.val + 1)) ↔ p < σ p := by
      intro p
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, h, e⟩
        have : q = p := Fin.ext (by omega)
        exact this ▸ h
      · exact fun h => ⟨p, h, rfl⟩
    constructor
    · intro h p; rw [← key, ← key2, h]
    · intro h
      ext x
      have hx : x ∈ (Finset.univ.filter fun p : Fin m => p < σ p).image (fun p => p.val + 1) ∨
          x ∈ ((Finset.Ico 1 m).filter fun i => n.testBit (i - 1)).image (fun i => m - i) →
          ∃ p : Fin m, x = p.val + 1 := by
        rintro (hx | hx)
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨p, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
          exact ⟨⟨m - i - 1, by omega⟩, by simp only; omega⟩
      constructor
      · intro a
        obtain ⟨p, rfl⟩ := hx (Or.inl a)
        rw [key2] at a; rw [key]; exact (h p).mp a
      · intro a
        obtain ⟨p, rfl⟩ := hx (Or.inr a)
        rw [key] at a; rw [key2]; exact (h p).mpr a
  let ind : Equiv.Perm (Fin m) → ℕ → ℚ := fun σ q =>
    if (∀ h : q < m, σ ⟨q, h⟩ ≤ ⟨q, h⟩) then 1 else 0
  have h3 : ∀ σ : Equiv.Perm (Fin m), (if ∀ p : Fin m, (p < σ p ↔ e p.val = true) then (1 : ℚ) else 0)
      = ∏ q ∈ Finset.range m, (be e q * ind σ q + al e q) := by
    intro σ
    have : ∀ q ∈ Finset.range m, be e q * ind σ q + al e q =
        if (∀ h : q < m, ((⟨q, h⟩ : Fin m) < σ ⟨q, h⟩ ↔ e q = true)) then 1 else 0 := by
      intro q hq
      have hq := Finset.mem_range.mp hq
      have a : (∀ h : q < m, σ ⟨q, h⟩ ≤ ⟨q, h⟩) ↔ σ ⟨q, hq⟩ ≤ ⟨q, hq⟩ := ⟨fun f => f hq, fun f _ => f⟩
      have b : (∀ h : q < m, ((⟨q, h⟩ : Fin m) < σ ⟨q, h⟩ ↔ e q = true)) ↔
          (¬ σ ⟨q, hq⟩ ≤ ⟨q, hq⟩ ↔ e q = true) :=
        ⟨fun f => not_le.trans (f hq), fun f _ => not_le.symm.trans f⟩
      simp only [ind, be, al]
      rw [if_congr a rfl rfl, if_congr b rfl rfl]
      exact ind_aux _ _
    rw [Finset.prod_congr rfl this, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h q _ hq; exact h ⟨q, hq⟩
    · intro h p; exact h p.val (Finset.mem_range.mpr p.isLt) p.isLt
  have h4 : (A329369 n : ℚ) = ∑ σ : Equiv.Perm (Fin m),
      (if ∀ p : Fin m, (p < σ p ↔ e p.val = true) then (1 : ℚ) else 0) := by
    rw [Finset.sum_boole]
    unfold A329369
    exact congrArg (fun s => ((Finset.card s : ℕ) : ℚ)) (Finset.filter_congr fun σ _ => h2 σ)
  rw [h4, h1, Finset.sum_congr rfl fun σ _ => h3 σ]
  simp only [Finset.prod_add]
  rw [Finset.sum_comm]
  unfold Psi
  refine Finset.sum_congr rfl fun C hC => ?_
  have hC := Finset.mem_powerset.mp hC
  rw [← Finset.sum_mul]
  simp only [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have h5 : ∑ σ : Equiv.Perm (Fin m), ∏ q ∈ C, ind σ q = (Pi C * (m - C.card).factorial : ℚ) := by
    have h6 := card_Sat m m le_rfl C hC
    simp only [ind, Finset.prod_boole]
    rw [Finset.sum_boole, ← Nat.cast_mul, ← h6]
    congr 2
    refine Finset.filter_congr fun σ _ => ⟨fun h p hp => h p.val hp p.isLt, fun h q hq hm => h ⟨q, hm⟩ hq⟩
  rw [h5]; ring

/-! ### The signed sums of `T` -/

lemma signed (k : ℕ) : ∀ f : ℕ → ℚ,
    ∑ i ∈ Finset.range (wt k + 2), (-1) ^ (wt k + 1 - i) * T k (i + 1) * f (i + 1) =
      R k (fun j => f (j + 2) - (j + 1) * f (j + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : wt 0 = 0 := by simp [wt]
      rw [R_zero, this]
      simp [Finset.sum_range_succ, T01, T02]; ring
    · obtain ⟨g, h, rfl⟩ := decomp k hk
      have h1 := ih h (lt_form g h) (fun i => (i : ℚ) ^ g * (f (i + 1) - i * f i))
      have h2 : R (2 ^ g * (2 * h + 1)) (fun j => f (j + 2) - (j + 1) * f (j + 1)) =
          R h (fun j => (fun i : ℕ => (i : ℚ) ^ g * (f (i + 1) - i * f i)) (j + 2) -
            (j + 1) * (fun i : ℕ => (i : ℚ) ^ g * (f (i + 1) - i * f i)) (j + 1)) := by
        rw [R_form]
        congr 1
        funext j
        push_cast
        ring_nf
      rw [h2, ← h1, wt_form]
      have hs : ∀ i ∈ Finset.range (wt h + 1 + 2),
          (-1 : ℚ) ^ (wt h + 1 + 1 - i) * T (2 ^ g * (2 * h + 1)) (i + 1) * f (i + 1) =
          (-1) ^ (wt h + 2 - i) * (i : ℚ) ^ g * T h i * f (i + 1) +
          (-1) ^ (wt h + 2 - i) * (i + 1 : ℚ) ^ (g + 1) * T h (i + 1) * f (i + 1) := by
        intro i _
        rw [T_form]; ring
      rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_range_succ', T_zero]
      rw [Finset.sum_range_succ (fun i => (-1 : ℚ) ^ (wt h + 2 - i) * (i + 1 : ℚ) ^ (g + 1) *
        T h (i + 1) * f (i + 1)), T_big h (wt h + 2 + 1) (by omega)]
      simp only [mul_zero, zero_mul, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [show wt h + 2 - (i + 1) = wt h + 1 - i by omega,
        show wt h + 2 - i = (wt h + 1 - i) + 1 by omega]
      push_cast
      ring

lemma part2 (m k : ℕ) : ∑ i ∈ Finset.Icc 1 (wt k + 2),
    ((i.factorial : ℚ) * (i : ℚ) ^ m * T k i * (-1) ^ (wt k + 2 - i)) =
      (A329369 (2 ^ m * (2 * k + 1)) : ℚ) := by
  have h1 := signed k (fun i => (i.factorial : ℚ) * (i : ℚ) ^ m)
  rw [count_R, R_form]
  have h2 : ∑ i ∈ Finset.Icc 1 (wt k + 2),
      ((i.factorial : ℚ) * (i : ℚ) ^ m * T k i * (-1) ^ (wt k + 2 - i)) =
      ∑ i ∈ Finset.range (wt k + 2), (-1) ^ (wt k + 1 - i) * T k (i + 1) *
        (((i + 1).factorial : ℚ) * ((i + 1 : ℕ) : ℚ) ^ m) := by
    have h3 := Finset.sum_Ico_add' (fun i => (-1 : ℚ) ^ (wt k + 2 - i) * T k i *
      ((i.factorial : ℚ) * (i : ℚ) ^ m)) 0 (wt k + 2) 1
    rw [Finset.range_eq_Ico]
    refine Eq.trans (Finset.sum_congr (by ext; simp; try omega) fun i _ => by ring) (h3.symm.trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show wt k + 2 - (i + 1) = wt k + 1 - i by omega]
  rw [h2, h1]
  congr 1
  funext j
  rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  ring

end OMA.P_oeis_a358612_c2

open OMA.S_oeis_a358612_c2 OMA.P_oeis_a358612_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358612_c2.main :=
  ⟨part1, part2, part3⟩
