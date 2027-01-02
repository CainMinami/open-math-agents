import OMAStatements.S_oeis_a032312_c2

-- Upstream: lefttosolve statements/oeis-a032312-c2.lean (declaration OMA.S_oeis_a032312_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof. Expanding the product, a(N) = sum over sets W of labels (size s in 1..N, one of two
-- colours) with total size N of the multinomial N! / prod (s!), a natural number A(N).
-- (1) (1+X)^p - (1+X^p) is divisible by p in Z[X]; raising to the power p^j*m' gives
--     C(pm, pb) = C(m, b) mod p^(j+1) whenever p^j | m.
-- (2) By induction on the set (multinomial_insert) and p-adic valuations: if p^j divides the
--     total of the weights g, then multinomial(p*g) = multinomial(g) mod p^(j+1).
-- (3) For N = p*M with p^k | N: a set W with some size not divisible by p contributes a multiple
--     of p^k (its multinomial is C(N, s) * ..., and s * C(N, s) = N * C(N-1, s-1)); the sets with
--     all sizes divisible by p are the images of the sets for M under s -> p*s, and by (2) with
--     j = k - 1 their multinomials agree with those for M modulo p^k.

namespace OMA.P_oeis_a032312_c2
open Polynomial

theorem frob (p : ℕ) (hp : p.Prime) :
    (p : ℤ[X]) ∣ (1 + X) ^ p - expand ℤ p (1 + X) := by
  rw [← map_natCast C, C_dvd_iff_dvd_coeff]
  intro i
  simp only [map_add, expand_X, map_one, coeff_sub, coeff_add, coeff_one, coeff_X_pow,
    coeff_one_add_X_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : (0 : ℕ) ≠ p := hp.ne_zero.symm
    simp [this]
  · rcases lt_trichotomy i p with h | rfl | h
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [add_zero, sub_zero]
      exact_mod_cast hp.dvd_choose_self (by omega) h
    · simp [hp.ne_zero]
    · rw [if_neg (by omega), if_neg (by omega), Nat.choose_eq_zero_of_lt h]
      simp

theorem choose_cong (p : ℕ) (hp : p.Prime) (j m b : ℕ) (hm : p ^ j ∣ m) :
    (p : ℤ) ^ (j + 1) ∣ ((p * m).choose (p * b) : ℤ) - (m.choose b : ℤ) := by
  obtain ⟨m', rfl⟩ := hm
  have h2 := (dvd_sub_pow_of_dvd_sub (frob p hp) j).trans
    (sub_dvd_pow_sub_pow (((1 + X) ^ p) ^ p ^ j) ((expand ℤ p (1 + X)) ^ p ^ j) m')
  rw [← pow_mul, ← pow_mul, ← map_pow, ← map_pow, ← pow_mul] at h2
  have h3 : ((p : ℤ[X]) ^ (j + 1)) = C ((p : ℤ) ^ (j + 1)) := by simp
  rw [h3, C_dvd_iff_dvd_coeff] at h2
  have := h2 (p * b)
  rw [coeff_sub, coeff_one_add_X_pow, mul_comm p b, coeff_expand_mul hp.pos,
    coeff_one_add_X_pow] at this
  rwa [mul_comm b p] at this

theorem mult_cong (p : ℕ) (hp : p.Prime) {α : Type*} [DecidableEq α] (g : α → ℕ) :
    ∀ (W : Finset α) (j : ℕ), p ^ j ∣ ∑ i ∈ W, g i →
      (p : ℤ) ^ (j + 1) ∣ (Nat.multinomial W (fun i => p * g i) : ℤ) - Nat.multinomial W g := by
  intro W
  induction W using Finset.induction_on with
  | empty => intro j _; simp
  | insert a W0 ha ih =>
    intro j hj
    rw [Nat.multinomial_insert ha, Nat.multinomial_insert ha, ← Finset.mul_sum, ← mul_add]
    rw [Finset.sum_insert ha] at hj
    set T0 := ∑ i ∈ W0, g i with hT0
    set T := g a + T0 with hT
    have hX := choose_cong p hp j T (g a) hj
    push_cast
    set X : ℤ := (((p * T).choose (p * g a) : ℕ) : ℤ)
    set X' : ℤ := ((T.choose (g a) : ℕ) : ℤ)
    set Y : ℤ := ((Nat.multinomial W0 (fun i => p * g i) : ℕ) : ℤ)
    set Y' : ℤ := ((Nat.multinomial W0 g : ℕ) : ℤ)
    have key : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by ring
    rw [key]
    refine dvd_add (dvd_mul_of_dvd_left hX _) ?_
    by_cases h0 : p ^ j ∣ T0
    · exact dvd_mul_of_dvd_right (ih j h0) _
    · have hT0ne : T0 ≠ 0 := by rintro h; rw [h] at h0; exact h0 (dvd_zero _)
      haveI := Fact.mk hp
      set i := padicValNat p T0
      have hi1 : p ^ i ∣ T0 := pow_padicValNat_dvd
      have hi2 : ¬ p ^ (i + 1) ∣ T0 := pow_succ_padicValNat_not_dvd hT0ne
      have hij : i < j := by
        by_contra h
        exact h0 ((pow_dvd_pow p (by omega)).trans hi1)
      have hY := ih i hi1
      have hTi : ∀ e, e ≤ j → p ^ e ∣ T := fun e he => (pow_dvd_pow p he).trans hj
      have hga : p ^ i ∣ g a := (Nat.dvd_add_left hi1).mp (hTi i hij.le)
      have hga2 : ¬ p ^ (i + 1) ∣ g a := fun h =>
        hi2 ((Nat.dvd_add_right h).mp (hTi (i + 1) hij))
      obtain ⟨q, hq⟩ := hga
      have hq2 : ¬ p ∣ q := by
        rintro ⟨r, rfl⟩
        exact hga2 ⟨r, by rw [hq, pow_succ]; ring⟩
      have hgpos : 0 < g a := by
        rcases Nat.eq_zero_or_pos (g a) with h | h
        · exact absurd (h ▸ dvd_zero _) hga2
        · exact h
      have hTpos : 0 < T := by omega
      have hid := Nat.add_one_mul_choose_eq (T - 1) (g a - 1)
      rw [Nat.sub_add_cancel hTpos, Nat.sub_add_cancel hgpos] at hid
      have h1 : p ^ j ∣ T.choose (g a) * g a := hid ▸ dvd_mul_of_dvd_left hj _
      have e : T.choose (g a) * g a = T.choose (g a) * q * p ^ i := by
        rw [mul_assoc, mul_comm q, ← hq]
      rw [e, show p ^ j = p ^ (j - i) * p ^ i by rw [← pow_add]; congr 1; omega] at h1
      have h2 : p ^ (j - i) ∣ T.choose (g a) * q :=
        Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos i) h1
      have hcop : Nat.Coprime (p ^ (j - i)) q :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hq2)
      have h3 : p ^ (j - i) ∣ T.choose (g a) := hcop.dvd_of_dvd_mul_right h2
      have h4 : (p : ℤ) ^ (j - i) ∣ X' := by
        rw [← Nat.cast_pow]; exact Int.natCast_dvd_natCast.mpr h3
      rw [show j + 1 = (j - i) + (i + 1) by omega, pow_add]
      exact mul_dvd_mul h4 hY

end OMA.P_oeis_a032312_c2
namespace OMA.P_oeis_a032312_c2
open Polynomial OMA.S_oeis_a032312_c2

/-- A block label: a size `s` in one of the two colours. -/
def sz : ℕ ⊕ ℕ → ℕ := Sum.elim (fun s => s) (fun s => s)

/-- Labels of size `1, ..., N` in two colours. -/
def L (N : ℕ) : Finset (ℕ ⊕ ℕ) := (Finset.Ico 1 (N + 1)).disjSum (Finset.Ico 1 (N + 1))

/-- Sets of labels of total size `N`: blocks with distinct sizes within each colour. -/
def J (N : ℕ) : Finset (Finset (ℕ ⊕ ℕ)) := (L N).powerset.filter fun W => ∑ i ∈ W, sz i = N

/-- The combinatorial count. -/
def A (N : ℕ) : ℕ := ∑ W ∈ J N, Nat.multinomial W sz

theorem a_eq (N : ℕ) : a N = (A N : ℚ) := by
  unfold a
  have hR : ∏ k ∈ Finset.range N, (1 + C (1 / ((k + 1).factorial : ℚ)) * X ^ (k + 1)) =
      ∏ s ∈ Finset.Ico 1 (N + 1), (1 + C (1 / (s.factorial : ℚ)) * X ^ s) := by
    rw [Finset.range_eq_Ico]
    exact Finset.prod_Ico_add' (fun s => (1 + C (1 / (s.factorial : ℚ)) * X ^ s)) 0 N 1
  have hprod : ∏ k ∈ Finset.range N, (1 + C (1 / ((k + 1).factorial : ℚ)) * X ^ (k + 1)) ^ 2 =
      ∏ i ∈ L N, (1 + C (1 / ((sz i).factorial : ℚ)) * X ^ (sz i)) := by
    rw [Finset.prod_pow, sq, L, Finset.prod_disjSum, hR]
    rfl
  rw [hprod, Finset.prod_one_add, finset_sum_coeff]
  have hterm : ∀ W ∈ (L N).powerset, (∏ i ∈ W, C (1 / ((sz i).factorial : ℚ)) * X ^ (sz i)).coeff N
      = if ∑ i ∈ W, sz i = N then ∏ i ∈ W, (1 / ((sz i).factorial : ℚ)) else 0 := by
    intro W _
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
    by_cases h : ∑ i ∈ W, sz i = N
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum, A, Nat.cast_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hs : ∑ i ∈ W, sz i = N := (Finset.mem_filter.mp hW).2
  have hspec := Nat.multinomial_spec W sz
  rw [hs] at hspec
  have hpos : (∏ i ∈ W, ((sz i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have hq : ((∏ i ∈ W, (sz i).factorial : ℕ) : ℚ) * (Nat.multinomial W sz : ℚ) =
      (N.factorial : ℚ) := by exact_mod_cast hspec
  push_cast at hq
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← hq]
  field_simp

theorem mem_L {N : ℕ} {i : ℕ ⊕ ℕ} : i ∈ L N ↔ 1 ≤ sz i ∧ sz i ≤ N := by
  rcases i with s | s <;> simp [L, sz, Finset.mem_Ico] <;> omega

theorem bad_dvd (p : ℕ) (hp : p.Prime) (N k : ℕ) (hk : p ^ k ∣ N) (W : Finset (ℕ ⊕ ℕ))
    (hW : W ∈ J N) (i : ℕ ⊕ ℕ) (hi : i ∈ W) (hpi : ¬ p ∣ sz i) :
    p ^ k ∣ Nat.multinomial W sz := by
  obtain ⟨hWL, hs⟩ := Finset.mem_filter.mp hW
  have hiL : i ∈ L N := Finset.mem_powerset.mp hWL hi
  obtain ⟨h1, h2⟩ := mem_L.mp hiL
  have e := Nat.multinomial_insert (s := W.erase i) (a := i) (Finset.notMem_erase i W) sz
  rw [Finset.insert_erase hi, Finset.add_sum_erase W sz hi, hs] at e
  rw [e]
  refine Dvd.dvd.mul_right ?_ _
  have hid := Nat.add_one_mul_choose_eq (N - 1) (sz i - 1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel h1] at hid
  have h3 : p ^ k ∣ N.choose (sz i) * sz i := hid ▸ dvd_mul_of_dvd_left hk _
  have hcop : Nat.Coprime (p ^ k) (sz i) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpi)
  exact hcop.dvd_of_dvd_mul_right h3

/-- Multiplying all sizes by `p`. -/
def phi (p : ℕ) (hp : p.Prime) : (ℕ ⊕ ℕ) ↪ (ℕ ⊕ ℕ) :=
  ⟨Sum.map (p * ·) (p * ·), Sum.map_injective.mpr
    ⟨mul_right_injective₀ hp.ne_zero, mul_right_injective₀ hp.ne_zero⟩⟩

/-- Dividing all sizes by `p`. -/
def psi (p : ℕ) : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) := Sum.map (· / p) (· / p)

theorem sz_phi (p : ℕ) (hp : p.Prime) (i : ℕ ⊕ ℕ) : sz (phi p hp i) = p * sz i := by
  rcases i with s | s <;> rfl

theorem sz_psi (p : ℕ) (i : ℕ ⊕ ℕ) : sz (psi p i) = sz i / p := by
  rcases i with s | s <;> rfl

theorem psi_phi (p : ℕ) (hp : p.Prime) (i : ℕ ⊕ ℕ) : psi p (phi p hp i) = i := by
  rcases i with s | s <;> simp [psi, phi, Nat.mul_div_cancel_left s hp.pos]

theorem phi_psi (p : ℕ) (hp : p.Prime) (i : ℕ ⊕ ℕ) (h : p ∣ sz i) : phi p hp (psi p i) = i := by
  rcases i with s | s <;> simp [psi, phi, sz] at h ⊢ <;> exact Nat.mul_div_cancel' h

theorem good_sum (p : ℕ) (hp : p.Prime) (M : ℕ) :
    ∑ V ∈ J M, Nat.multinomial V (fun i => p * sz i) =
      ∑ W ∈ (J (p * M)).filter (fun W => ∀ i ∈ W, p ∣ sz i), Nat.multinomial W sz := by
  refine Finset.sum_nbij' (fun V => V.map (phi p hp)) (fun W => W.image (psi p)) ?_ ?_ ?_ ?_ ?_
  · intro V hV
    obtain ⟨hVL, hs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hV)
    rw [Finset.mem_filter, J, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨h1, h2⟩ := mem_L.mp (Finset.mem_powerset.mp hVL hy)
      rw [mem_L, sz_phi]
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega))
      · exact Nat.mul_le_mul_left p h2
    · rw [Finset.sum_map]
      simp only [sz_phi]
      rw [← Finset.mul_sum, hs]
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      rw [sz_phi]
      exact dvd_mul_right _ _
  · intro W hW
    obtain ⟨hW1, hdiv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
    obtain ⟨hWL, hs⟩ := Finset.mem_filter.mp hW1
    have hinj : Set.InjOn (psi p) W := by
      intro x hx y hy hxy
      rw [← phi_psi p hp x (hdiv x hx), ← phi_psi p hp y (hdiv y hy), hxy]
    rw [J, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_L.mp (Finset.mem_powerset.mp hWL hy)
      obtain ⟨c, hc⟩ := hdiv y hy
      rw [mem_L, sz_psi, hc, Nat.mul_div_cancel_left c hp.pos]
      rw [hc] at h1 h2
      constructor
      · rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at h1; simp at h1
        · exact h
      · exact Nat.le_of_mul_le_mul_left h2 hp.pos
    · rw [Finset.sum_image hinj]
      simp only [sz_psi]
      have hsum : ∑ y ∈ W, sz y = p * ∑ y ∈ W, sz y / p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y hy => (Nat.mul_div_cancel' (hdiv y hy)).symm
      rw [hs] at hsum
      exact (Nat.eq_of_mul_eq_mul_left hp.pos hsum).symm
  · intro V _
    rw [Finset.map_eq_image, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := V)]
    exact Finset.image_congr fun x _ => psi_phi p hp x
  · intro W hW
    obtain ⟨_, hdiv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
    rw [Finset.map_eq_image, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := W)]
    exact Finset.image_congr fun x hx => phi_psi p hp x (hdiv x hx)
  · intro V _
    simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map, sz_phi]

theorem gauss (p n k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    (p : ℤ) ^ k ∣ (A (n * p ^ k) : ℤ) - A (n * p ^ (k - 1)) := by
  set M := n * p ^ (k - 1) with hM
  have hN : n * p ^ k = p * M := by
    rw [hM, show k = (k - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hN, A, A, ← Finset.sum_filter_add_sum_filter_not (J (p * M)) (fun W => ∀ i ∈ W, p ∣ sz i),
    ← good_sum p hp M]
  push_cast
  rw [show ∀ x y z : ℤ, x + y - z = (x - z) + y by intros; ring, ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun V hV => ?_) (Finset.dvd_sum fun W hW => ?_)
  · have hs : ∑ i ∈ V, sz i = M := (Finset.mem_filter.mp hV).2
    have h := mult_cong p hp sz V (k - 1) (by rw [hs, hM]; exact dvd_mul_left _ _)
    rwa [Nat.sub_add_cancel hk] at h
  · obtain ⟨hW1, hnot⟩ := Finset.mem_filter.mp hW
    push_neg at hnot
    obtain ⟨i, hi, hpi⟩ := hnot
    have hkN : p ^ k ∣ p * M := by rw [← hN]; exact dvd_mul_left _ _
    have := bad_dvd p hp (p * M) k hkN W hW1 i hi hpi
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr this

end OMA.P_oeis_a032312_c2

open OMA.P_oeis_a032312_c2 OMA.S_oeis_a032312_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a032312_c2.main := by
  intro p n k hp _ hk
  obtain ⟨z, hz⟩ := gauss p n k hp hk
  refine ⟨z, ?_⟩
  rw [a_eq, a_eq]
  exact_mod_cast hz
