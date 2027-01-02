-- Credit: @CainMinami
import OMAReductions.R_oeis_a342321_R1

namespace OMA.P_oeis_a342321_R1_H2

open Polynomial
open OMA.S_oeis_a342321

/-! ### Part 1: Rabin irreducibility criterion over `ZMod l` -/

private lemma dvd_of_pow_sub_one_dvd {l m d : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hdvd : l ^ m - 1 ∣ l ^ d - 1) : m ∣ d := by
  have h1 : 1 ≤ l ^ (d % m) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ l ^ (m * (d / m)) := Nat.one_le_pow _ _ (by omega)
  have hdiv_q : l ^ m - 1 ∣ l ^ (m * (d / m)) - 1 := by
    rw [pow_mul]
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (l ^ m) 1 (d / m)
  have hsplit : l ^ d - 1 = l ^ (d % m) * (l ^ (m * (d / m)) - 1) + (l ^ (d % m) - 1) := by
    have hd_eq : d = d % m + m * (d / m) := by
      have := Nat.div_add_mod d m; omega
    have hpow : l ^ d = l ^ (d % m) * l ^ (m * (d / m)) := by
      conv_lhs => rw [hd_eq]
      rw [pow_add]
    have hmul : l ^ (d % m) * (l ^ (m * (d / m)) - 1) + l ^ (d % m) =
        l ^ (d % m) * l ^ (m * (d / m)) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hrem_dvd : l ^ m - 1 ∣ l ^ (d % m) - 1 := by
    rw [hsplit] at hdvd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdiv_q _)).mp hdvd
  have hrem_lt : l ^ (d % m) - 1 < l ^ m - 1 := by
    have hpow_lt : l ^ (d % m) < l ^ m := Nat.pow_lt_pow_right (by omega) (Nat.mod_lt d (by omega))
    omega
  have hzero : l ^ (d % m) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hrem_dvd hrem_lt
  have hle1 : l ^ (d % m) ≤ 1 := by omega
  have hmod0 : d % m = 0 := by
    by_contra hne
    have hge : l ^ 1 ≤ l ^ (d % m) := Nat.pow_le_pow_right (by omega) (by omega)
    simp at hge
    omega
  exact Nat.dvd_of_mod_eq_zero hmod0

private lemma aeval_pow_prime_pow {l : ℕ} [Fact l.Prime] {K : Type*} [CommRing K]
    [Algebra (ZMod l) K] [CharP K l] (α : K) (k : ℕ) (f : (ZMod l)[X]) :
    (aeval α f) ^ (l ^ k) = aeval (α ^ (l ^ k)) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_pow_char_pow, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, mul_pow, ← pow_mul, mul_comm n, pow_mul]
    congr 1
    rw [← map_pow]
    congr 1
    clear n α
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma rabin_irreducible {l : ℕ} [Fact l.Prime] {Q : (ZMod l)[X]} {d : ℕ}
    (hd : 1 ≤ d) (hdeg : Q.natDegree = d)
    (hdiv : Q ∣ X ^ (l ^ d) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ d → IsCoprime (X ^ (l ^ (d / q)) - X) Q) :
    Irreducible Q := by
  have hl_prime : l.Prime := Fact.out
  have hQ0 : Q ≠ 0 := by
    intro h0; simp [h0] at hdeg; omega
  have hQnu : ¬ IsUnit Q := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨P, hP, hPQ⟩ := WfDvdMonoid.exists_irreducible_factor hQnu hQ0
  have hP0 : P ≠ 0 := hP.ne_zero
  set m := P.natDegree
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : P.natDegree = 0 := by omega
    have hPeq := Polynomial.eq_C_of_natDegree_eq_zero hm0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hPeq; exact hP0 hPeq
    have hu : IsUnit P := by
      rw [hPeq]; exact isUnit_C.mpr (Ne.isUnit hc0)
    exact hP.not_isUnit hu
  have hmd : m ≤ d := by
    rw [← hdeg]
    exact Polynomial.natDegree_le_of_dvd hPQ hQ0
  by_cases hmeq : m = d
  · obtain ⟨R, hQPR⟩ := hPQ
    have hR0 : R ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQPR; exact hQ0 hQPR
    have hdegR : R.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hP0 hR0
      rw [← hQPR, hdeg] at hmul
      omega
    have hReq := Polynomial.eq_C_of_natDegree_eq_zero hdegR
    have hc0 : R.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hReq; exact hR0 hReq
    have hRu : IsUnit R := by
      rw [hReq]; exact isUnit_C.mpr (Ne.isUnit hc0)
    obtain ⟨u, hu⟩ := hRu
    rw [hQPR, ← hu]
    exact Associated.irreducible ⟨u, rfl⟩ hP
  · exfalso
    have hmlt : m < d := by omega
    let _ : Fact (Irreducible P) := ⟨hP⟩
    let K := AdjoinRoot P
    let pb := AdjoinRoot.powerBasis hP0
    let _ : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod l) pb.basis.equivFun.symm.toEquiv
    have hcardK : Fintype.card K = l ^ m := by
      rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, AdjoinRoot.powerBasis_dim]
    have _ : CharP K l := charP_of_injective_algebraMap (algebraMap (ZMod l) K).injective l
    have hP_dvd_d : P ∣ X ^ (l ^ d) - X := dvd_trans hPQ hdiv
    have hroot_d : (AdjoinRoot.root P) ^ (l ^ d) = AdjoinRoot.root P := by
      have hz : aeval (AdjoinRoot.root P) (X ^ (l ^ d) - X : (ZMod l)[X]) = 0 := by
        obtain ⟨W, hW⟩ := hP_dvd_d
        rw [hW, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      simpa [sub_eq_zero] using hz
    have hall_d : ∀ x : K, x ^ (l ^ d) = x := by
      intro x
      refine AdjoinRoot.induction_on P x fun f => ?_
      rw [← AdjoinRoot.aeval_eq, aeval_pow_prime_pow, hroot_d]
    have hdiv_ord : l ^ m - 1 ∣ l ^ d - 1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hord : orderOf g = l ^ m - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcardK]
      rw [← hord]
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      push_cast
      have hgd := hall_d (g : K)
      have hld1 : 1 ≤ l ^ d := Nat.one_le_pow _ _ hl_prime.pos
      have hmul : (g : K) ^ (l ^ d - 1) * (g : K) = 1 * (g : K) := by
        rw [← pow_succ, Nat.sub_add_cancel hld1, one_mul, hgd]
      exact mul_right_cancel₀ g.ne_zero hmul
    have hmdvd : m ∣ d := dvd_of_pow_sub_one_dvd hl_prime.two_le hm1 hdiv_ord
    have hdm_ge2 : 2 ≤ d / m := by
      have h1 : 0 < d / m := Nat.div_pos hmd (by omega)
      have hne1 : d / m ≠ 1 := by
        intro h
        have hmul := Nat.mul_div_cancel' hmdvd
        rw [h, mul_one] at hmul
        omega
      omega
    set q := (d / m).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_dm : q ∣ d / m := Nat.minFac_dvd (d / m)
    have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_dm (Nat.div_dvd_of_dvd hmdvd)
    have hm_dvd_dq : m ∣ d / q := by
      obtain ⟨k, hk⟩ := hmdvd
      have hk_eq : d / m = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
      rw [hk_eq] at hq_dvd_dm
      obtain ⟨t, ht⟩ := hq_dvd_dm
      refine ⟨t, ?_⟩
      have hdt : d = q * (m * t) := by rw [hk, ht]; ring
      rw [hdt, Nat.mul_div_cancel_left _ hq_prime.pos]
    have hroot_m : (AdjoinRoot.root P) ^ (l ^ m) = AdjoinRoot.root P := by
      rw [← hcardK]
      exact FiniteField.pow_card (AdjoinRoot.root P)
    have hroot_mul : ∀ t : ℕ, (AdjoinRoot.root P) ^ (l ^ (m * t)) = AdjoinRoot.root P := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [mul_add, mul_one, pow_add, pow_mul, ih, hroot_m]
    obtain ⟨t, ht⟩ := hm_dvd_dq
    have hroot_dq : (AdjoinRoot.root P) ^ (l ^ (d / q)) = AdjoinRoot.root P := by
      rw [ht]; exact hroot_mul t
    have hP_dvd_dq : P ∣ X ^ (l ^ (d / q)) - X := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      simp [hroot_dq]
    have hcop_q := hcop q hq_prime hq_dvd_d
    exact hP.not_isUnit (hcop_q.isUnit_of_dvd' hP_dvd_dq hPQ)

/-! ### Part 2: Computable polynomial arithmetic mod `l` -/

private noncomputable def ofList (l : ℕ) : List ℕ → (ZMod l)[X]
  | [] => 0
  | c :: cs => C (c : ZMod l) + X * ofList l cs

private def addMod (l : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (· % l)
  | a, [] => a.map (· % l)
  | x :: xs, y :: ys => ((x + y) % l) :: addMod l xs ys

private def scaleMod (l c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (c * x) % l)

private def negMod (l : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (l - x % l) % l)

private def subMod (l : ℕ) (a b : List ℕ) : List ℕ :=
  addMod l a (negMod l b)

private def mulMod (l : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: cs, b =>
    if c == 0 then 0 :: mulMod l cs b
    else addMod l (scaleMod l c b) (0 :: mulMod l cs b)

private def allZeroMod (l : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x % l == 0) && allZeroMod l xs

private def eqMod (l : ℕ) : List ℕ → List ℕ → Bool
  | [], b => allZeroMod l b
  | x :: xs, [] => (x % l == 0) && allZeroMod l xs
  | x :: xs, y :: ys => (x % l == y % l) && eqMod l xs ys

private def qFull (l : ℕ) (r : List ℕ) : List ℕ :=
  negMod l r ++ [1]

private def mulXMod (l : ℕ) (r p : List ℕ) : List ℕ :=
  let d := r.length
  if d = 0 then []
  else
    let shifted := 0 :: p.take (d - 1)
    let top := p.getD (d - 1) 0
    if top == 0 then shifted
    else addMod l shifted (scaleMod l top r)

private def mulModQ (l : ℕ) (r : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: cs, b =>
    let rest := mulXMod l r (mulModQ l r cs b)
    if c == 0 then rest
    else addMod l (scaleMod l c b) rest

private def powXMod (l : ℕ) (r : List ℕ) : ℕ → List ℕ
  | 0 => [1 % l]
  | k + 1 => mulXMod l r (powXMod l r k)

private def frobBasisAux (l : ℕ) (r b1 : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | k + 1, cur => cur :: frobBasisAux l r b1 k (mulModQ l r cur b1)

private def frobBasis (l : ℕ) (r : List ℕ) : List (List ℕ) :=
  frobBasisAux l r (powXMod l r l) r.length [1 % l]

private def frobStep (l : ℕ) : List (List ℕ) → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | b :: bs, c :: cs =>
    if c == 0 then frobStep l bs cs
    else addMod l (scaleMod l c b) (frobStep l bs cs)

private def frobIter (l : ℕ) (B : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, p => p
  | k + 1, p => frobStep l B (frobIter l B k p)

private def nextEulerianRowMod (l n : ℕ) (row : List ℕ) : List ℕ :=
  (List.range (n + 2)).map fun k =>
    match k with
    | 0 => 1 % l
    | k + 1 => ((k + 2) * row.getD (k + 1) 0 + (n - k) * row.getD k 0) % l

private def eulerianRowMod (l : ℕ) : ℕ → List ℕ
  | 0 => [1 % l]
  | n + 1 => nextEulerianRowMod l n (eulerianRowMod l n)

private def factMod (l : ℕ) : ℕ → ℕ
  | 0 => 1 % l
  | n + 1 => ((n + 1) * factMod l n) % l

private def lhsList (l n : ℕ) : List ℕ :=
  let row := eulerianRowMod l n
  (List.range n).map fun i =>
    let k := n - 1 - i
    let sgn := if k % 2 = 0 then 1 else l - 1
    (sgn * row.getD k 0 * factMod l k * factMod l (i + 1)) % l

private def rhsList (l n c : ℕ) (r : List ℕ) : List ℕ :=
  let qs := scaleMod l c (qFull l r)
  if n % 2 = 1 then mulMod l [l - 1, 1] qs else qs

private def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun k => decide (k < 2) || (p % k != 0))

private def checkCert (l n c : ℕ) (r : List ℕ) (certs : List (ℕ × List ℕ × List ℕ)) : Bool :=
  let d := r.length
  let B := frobBasis l r
  let qF := qFull l r
  decide (2 ≤ d) &&
  (c % l != 0) &&
  eqMod l (lhsList l n) (rhsList l n c r) &&
  eqMod l (frobIter l B d [0, 1]) [0, 1] &&
  (List.range (d + 1)).all (fun p =>
    !(isPrimeBool p && (d % p == 0)) ||
    certs.any (fun e =>
      e.1 == p &&
      eqMod l (addMod l (mulMod l e.2.1 (subMod l (frobIter l B (d / p) [0, 1]) [0, 1]))
                        (mulMod l e.2.2 qF)) [1]))

/-! ### Part 3: Soundness of computable operations -/

private lemma natCast_mod_zmod (l a : ℕ) : ((a % l : ℕ) : ZMod l) = (a : ZMod l) := by
  exact (ZMod.natCast_mod a l)

private lemma natCast_sub_one_zmod {l : ℕ} (hl : 1 ≤ l) :
    ((l - 1 : ℕ) : ZMod l) = -1 := by
  have h1 : ((l - 1 : ℕ) : ZMod l) + ((1 : ℕ) : ZMod l) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hl, ZMod.natCast_self]
  rw [Nat.cast_one] at h1
  exact eq_neg_of_add_eq_zero_left h1

private lemma natCast_neg_zmod {l : ℕ} (hl : 1 ≤ l) (a : ℕ) :
    (((l - a % l) % l : ℕ) : ZMod l) = -(a : ZMod l) := by
  rw [natCast_mod_zmod]
  have hle : a % l ≤ l := le_of_lt (Nat.mod_lt a (by omega))
  have h : ((l - a % l : ℕ) : ZMod l) + ((a % l : ℕ) : ZMod l) = (l : ZMod l) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  rw [ZMod.natCast_self, natCast_mod_zmod] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ofList_map_mod (l : ℕ) (a : List ℕ) :
    ofList l (a.map (· % l)) = ofList l a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ofList, ih]

private lemma ofList_addMod (l : ℕ) (a b : List ℕ) :
    ofList l (addMod l a b) = ofList l a + ofList l b := by
  induction a generalizing b with
  | nil => simp [addMod, ofList, ofList_map_mod]
  | cons x xs ih =>
    cases b with
    | nil => simp [addMod, ofList, ofList_map_mod]
    | cons y ys =>
      simp only [addMod, ofList, natCast_mod_zmod, Nat.cast_add, map_add, ih]
      ring

private lemma addMod_length (l : ℕ) (a b : List ℕ) :
    (addMod l a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addMod]
  | cons x xs ih =>
    cases b with
    | nil => simp [addMod]
    | cons y ys => simp [addMod, ih, Nat.succ_max_succ]

private lemma ofList_scaleMod (l c : ℕ) (a : List ℕ) :
    ofList l (scaleMod l c a) = C (c : ZMod l) * ofList l a := by
  induction a with
  | nil => simp [scaleMod, ofList]
  | cons x xs ih =>
    simp only [scaleMod, List.map_cons, ofList, natCast_mod_zmod, Nat.cast_mul, map_mul]
    rw [show List.map (fun x => c * x % l) xs = scaleMod l c xs from rfl, ih]
    ring

private lemma scaleMod_length (l c : ℕ) (a : List ℕ) :
    (scaleMod l c a).length = a.length := by
  simp [scaleMod]

private lemma ofList_negMod {l : ℕ} (hl : 1 ≤ l) (a : List ℕ) :
    ofList l (negMod l a) = -ofList l a := by
  induction a with
  | nil => simp [negMod, ofList]
  | cons x xs ih =>
    simp only [negMod, List.map_cons, ofList, natCast_neg_zmod hl, map_neg]
    rw [show List.map (fun x => (l - x % l) % l) xs = negMod l xs from rfl, ih]
    ring

private lemma ofList_subMod {l : ℕ} (hl : 1 ≤ l) (a b : List ℕ) :
    ofList l (subMod l a b) = ofList l a - ofList l b := by
  rw [subMod, ofList_addMod, ofList_negMod hl, sub_eq_add_neg]

private lemma ofList_mulMod (l : ℕ) (a b : List ℕ) :
    ofList l (mulMod l a b) = ofList l a * ofList l b := by
  induction a with
  | nil => simp [mulMod, ofList]
  | cons c cs ih =>
    simp only [mulMod]
    split_ifs with hc
    · have hc0 : c = 0 := by simpa using hc
      subst hc0
      simp only [ofList, Nat.cast_zero, map_zero, zero_add, ih]
      ring
    · simp only [ofList_addMod, ofList_scaleMod, ofList, Nat.cast_zero, map_zero, zero_add, ih]
      ring

private lemma ofList_append (l : ℕ) (a b : List ℕ) :
    ofList l (a ++ b) = ofList l a + X ^ a.length * ofList l b := by
  induction a with
  | nil => simp [ofList]
  | cons x xs ih =>
    simp only [List.cons_append, ofList, ih, List.length_cons, pow_succ]
    ring

private lemma ofList_qFull {l : ℕ} (hl : 1 ≤ l) (r : List ℕ) :
    ofList l (qFull l r) = X ^ r.length - ofList l r := by
  rw [qFull, ofList_append, ofList_negMod hl]
  simp [negMod, ofList, sub_eq_add_neg, add_comm]

private lemma ofList_coeff_eq_zero_of_ge (l : ℕ) (a : List ℕ) {k : ℕ} (hk : a.length ≤ k) :
    (ofList l a).coeff k = 0 := by
  induction a generalizing k with
  | nil => simp [ofList]
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [ofList, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      exact ih (by simp at hk; omega)

private lemma natDegree_qMonic {l : ℕ} [Fact l.Prime] (r : List ℕ) :
    (X ^ r.length - ofList l r).natDegree = r.length := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), ofList_coeff_eq_zero_of_ge l r (by omega), sub_zero]
  · rw [coeff_sub, coeff_X_pow_self, ofList_coeff_eq_zero_of_ge l r le_rfl, sub_zero]
    exact one_ne_zero

private lemma allZeroMod_sound (l : ℕ) (a : List ℕ) (h : allZeroMod l a = true) :
    ofList l a = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [allZeroMod, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : ZMod l) = 0 := by rw [← natCast_mod_zmod, h.1, Nat.cast_zero]
    simp [ofList, hx, ih h.2]

private lemma eqMod_sound (l : ℕ) (a b : List ℕ) (h : eqMod l a b = true) :
    ofList l a = ofList l b := by
  induction a generalizing b with
  | nil =>
    simp only [eqMod] at h
    rw [ofList, allZeroMod_sound l b h]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [eqMod, Bool.and_eq_true, beq_iff_eq] at h
      have hx : (x : ZMod l) = 0 := by rw [← natCast_mod_zmod, h.1, Nat.cast_zero]
      simp [ofList, hx, allZeroMod_sound l xs h.2]
    | cons y ys =>
      simp only [eqMod, Bool.and_eq_true, beq_iff_eq] at h
      simp only [ofList]
      have hxy : (x : ZMod l) = (y : ZMod l) := by
        rw [← natCast_mod_zmod l x, ← natCast_mod_zmod l y, h.1]
      rw [hxy, ih ys h.2]

private lemma ofList_split_last (l : ℕ) (p : List ℕ) {d : ℕ} (hd : 1 ≤ d) (hp : p.length ≤ d) :
    ofList l p = ofList l (p.take (d - 1)) + C (p.getD (d - 1) 0 : ZMod l) * X ^ (d - 1) := by
  by_cases hle : p.length ≤ d - 1
  · rw [List.take_of_length_le hle, List.getD_eq_default _ _ hle]
    simp
  · have hlen : p.length = d := by omega
    have hlt : d - 1 < p.length := by omega
    have htake : p = p.take (d - 1) ++ [p[d - 1]'hlt] := by
      have h1 := List.take_append_drop (d - 1) p
      have hdrop : p.drop (d - 1) = [p[d - 1]'hlt] := by
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          simp
      rw [hdrop] at h1
      exact h1.symm
    have hget : p.getD (d - 1) 0 = p[d - 1]'hlt := by
      simp [List.getD_eq_getElem?_getD, hlt]
    conv_lhs => rw [htake]
    rw [ofList_append, List.length_take, Nat.min_eq_left (by omega), hget]
    simp [ofList, mul_comm]

private lemma mulXMod_length (l : ℕ) (r p : List ℕ) (hr : 1 ≤ r.length) :
    (mulXMod l r p).length ≤ r.length := by
  have hr0 : r.length ≠ 0 := by omega
  simp only [mulXMod, hr0, ↓reduceIte]
  split_ifs
  · simp; omega
  · rw [addMod_length, scaleMod_length]
    simp; omega

private lemma mulXMod_dvd (l : ℕ) (r p : List ℕ) (hr : 1 ≤ r.length) (hp : p.length ≤ r.length) :
    (X ^ r.length - ofList l r) ∣ X * ofList l p - ofList l (mulXMod l r p) := by
  have hsplit := ofList_split_last l p hr hp
  have hr0 : r.length ≠ 0 := by omega
  simp only [mulXMod, hr0, ↓reduceIte]
  split_ifs with htop
  · have ht0 : p.getD (r.length - 1) 0 = 0 := by simpa using htop
    rw [hsplit, ht0]
    simp [ofList]
  · refine ⟨C (p.getD (r.length - 1) 0 : ZMod l), ?_⟩
    rw [hsplit, ofList_addMod, ofList_scaleMod]
    simp only [ofList, Nat.cast_zero, map_zero, zero_add]
    have hd1 : r.length - 1 + 1 = r.length := Nat.sub_add_cancel hr
    calc
      X * (ofList l (p.take (r.length - 1)) + C (p.getD (r.length - 1) 0 : ZMod l) * X ^ (r.length - 1)) -
          (X * ofList l (p.take (r.length - 1)) + C (p.getD (r.length - 1) 0 : ZMod l) * ofList l r)
        = C (p.getD (r.length - 1) 0 : ZMod l) * (X ^ (r.length - 1 + 1) - ofList l r) := by
            rw [pow_succ]; ring
      _ = (X ^ r.length - ofList l r) * C (p.getD (r.length - 1) 0 : ZMod l) := by
            rw [hd1]; ring

private lemma mulModQ_length (l : ℕ) (r a b : List ℕ) (hr : 1 ≤ r.length)
    (hb : b.length ≤ r.length) : (mulModQ l r a b).length ≤ r.length := by
  induction a with
  | nil => simp [mulModQ]
  | cons c cs _ =>
    simp only [mulModQ]
    have hrest := mulXMod_length l r (mulModQ l r cs b) hr
    split_ifs
    · exact hrest
    · rw [addMod_length, scaleMod_length]; omega

private lemma mulModQ_dvd (l : ℕ) (r a b : List ℕ) (hr : 1 ≤ r.length)
    (hb : b.length ≤ r.length) :
    (X ^ r.length - ofList l r) ∣ ofList l a * ofList l b - ofList l (mulModQ l r a b) := by
  induction a with
  | nil => simp [mulModQ, ofList]
  | cons c cs ih =>
    have hlen := mulModQ_length l r cs b hr hb
    have hmx := mulXMod_dvd l r (mulModQ l r cs b) hr hlen
    have hcomb : (X ^ r.length - ofList l r) ∣
        X * (ofList l cs * ofList l b) - ofList l (mulXMod l r (mulModQ l r cs b)) := by
      have heq : X * (ofList l cs * ofList l b) - ofList l (mulXMod l r (mulModQ l r cs b)) =
          X * (ofList l cs * ofList l b - ofList l (mulModQ l r cs b)) +
          (X * ofList l (mulModQ l r cs b) - ofList l (mulXMod l r (mulModQ l r cs b))) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih X) hmx
    simp only [mulModQ]
    split_ifs with hc
    · have hc0 : c = 0 := by simpa using hc
      subst hc0
      simpa [ofList, mul_assoc] using hcomb
    · rw [ofList_addMod, ofList_scaleMod]
      have heq : ofList l (c :: cs) * ofList l b -
          (C (c : ZMod l) * ofList l b + ofList l (mulXMod l r (mulModQ l r cs b))) =
          X * (ofList l cs * ofList l b) - ofList l (mulXMod l r (mulModQ l r cs b)) := by
        simp only [ofList]; ring
      rw [heq]
      exact hcomb

private lemma powXMod_spec (l : ℕ) (r : List ℕ) (hr : 1 ≤ r.length) (k : ℕ) :
    (powXMod l r k).length ≤ r.length ∧
    (X ^ r.length - ofList l r) ∣ X ^ k - ofList l (powXMod l r k) := by
  induction k with
  | zero =>
    simp only [powXMod, List.length_singleton, pow_zero, ofList, natCast_mod_zmod, Nat.cast_one,
      map_one, mul_zero, add_zero, sub_self, dvd_zero, and_true]
    exact hr
  | succ k ih =>
    obtain ⟨h_len, h_dvd⟩ := ih
    refine ⟨mulXMod_length l r (powXMod l r k) hr, ?_⟩
    have heq : X ^ (k + 1) - ofList l (powXMod l r (k + 1)) =
        X * (X ^ k - ofList l (powXMod l r k)) +
        (X * ofList l (powXMod l r k) - ofList l (mulXMod l r (powXMod l r k))) := by
      simp only [powXMod, pow_succ]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right h_dvd X) (mulXMod_dvd l r (powXMod l r k) hr h_len)

private lemma frobBasisAux_spec (l : ℕ) (r b1 : List ℕ) (hr : 1 ≤ r.length)
    (hb1_len : b1.length ≤ r.length)
    (hb1_dvd : (X ^ r.length - ofList l r) ∣ X ^ l - ofList l b1) :
    ∀ (m j : ℕ) (cur : List ℕ), cur.length ≤ r.length →
      (X ^ r.length - ofList l r) ∣ X ^ (j * l) - ofList l cur →
      (frobBasisAux l r b1 m cur).length = m ∧
      (∀ b ∈ frobBasisAux l r b1 m cur, b.length ≤ r.length) ∧
      (∀ i, i < m → (X ^ r.length - ofList l r) ∣
        X ^ ((j + i) * l) - ofList l ((frobBasisAux l r b1 m cur).getD i [])) := by
  intro m
  induction m with
  | zero =>
    intro j cur _ _
    simp [frobBasisAux]
  | succ m ih =>
    intro j cur hcur_len hcur_dvd
    set nxt := mulModQ l r cur b1
    have hnxt_len : nxt.length ≤ r.length := mulModQ_length l r cur b1 hr hb1_len
    have hnxt_dvd : (X ^ r.length - ofList l r) ∣ X ^ ((j + 1) * l) - ofList l nxt := by
      have heq : X ^ ((j + 1) * l) - ofList l nxt =
          (X ^ (j * l) - ofList l cur) * X ^ l +
          ofList l cur * (X ^ l - ofList l b1) +
          (ofList l cur * ofList l b1 - ofList l nxt) := by
        rw [add_mul, one_mul, pow_add]; ring
      rw [heq]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hcur_dvd _)
        (dvd_mul_of_dvd_right hb1_dvd _)) (mulModQ_dvd l r cur b1 hr hb1_len)
    obtain ⟨ih_len, ih_mem, ih_dvd⟩ := ih (j + 1) nxt hnxt_len hnxt_dvd
    refine ⟨?_, ?_, ?_⟩
    · simp only [frobBasisAux, List.length_cons]
      exact congrArg Nat.succ ih_len
    · intro b hb
      simp only [frobBasisAux, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hcur_len
      · exact ih_mem b hb
    · intro i hi
      cases i with
      | zero =>
        simpa [frobBasisAux] using hcur_dvd
      | succ i =>
        have hi' : i < m := by omega
        have := ih_dvd i hi'
        simpa [frobBasisAux, Nat.add_assoc, Nat.add_comm 1 i] using this

private lemma frobStep_length (l : ℕ) (d : ℕ) (B : List (List ℕ)) (p : List ℕ)
    (hB : ∀ b ∈ B, b.length ≤ d) : (frobStep l B p).length ≤ d := by
  induction B generalizing p with
  | nil => simp [frobStep]
  | cons b bs ih =>
    cases p with
    | nil => simp [frobStep]
    | cons c cs =>
      have hb : b.length ≤ d := hB b (by simp)
      have hbs : ∀ x ∈ bs, x.length ≤ d := fun x hx => hB x (by simp [hx])
      simp only [frobStep]
      split_ifs
      · exact ih cs hbs
      · rw [addMod_length, scaleMod_length]
        have := ih cs hbs
        omega

private lemma frobStep_dvd {l : ℕ} [Fact l.Prime] (r : List ℕ) (B : List (List ℕ))
    (j : ℕ) (p : List ℕ) (hp : p.length ≤ B.length)
    (hB : ∀ i, i < B.length → (X ^ r.length - ofList l r) ∣
      X ^ ((j + i) * l) - ofList l (B.getD i [])) :
    (X ^ r.length - ofList l r) ∣ X ^ (j * l) * (ofList l p) ^ l - ofList l (frobStep l B p) := by
  induction B generalizing j p with
  | nil =>
    cases p with
    | nil =>
      have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
      simp [frobStep, ofList, zero_pow hl0]
    | cons _ _ => simp at hp
  | cons b bs ih =>
    cases p with
    | nil =>
      have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
      simp [frobStep, ofList, zero_pow hl0]
    | cons c cs =>
      have h0 : (X ^ r.length - ofList l r) ∣ X ^ (j * l) - ofList l b := by
        simpa using hB 0 (by simp)
      have htail : ∀ i, i < bs.length → (X ^ r.length - ofList l r) ∣
          X ^ (((j + 1) + i) * l) - ofList l (bs.getD i []) := by
        intro i hi
        have := hB (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      have ih_res := ih (j + 1) cs (by simp at hp; omega) htail
      have hpow : (ofList l (c :: cs)) ^ l =
          C (c : ZMod l) + X ^ l * (ofList l cs) ^ l := by
        simp only [ofList]
        rw [add_pow_char, mul_pow, ← map_pow, ZMod.pow_card]
      have hmul : X ^ (j * l) * (ofList l (c :: cs)) ^ l =
          C (c : ZMod l) * X ^ (j * l) + X ^ ((j + 1) * l) * (ofList l cs) ^ l := by
        rw [hpow, add_mul, one_mul, pow_add]
        ring
      simp only [frobStep]
      split_ifs with hc
      · have hc0 : c = 0 := by simpa using hc
        subst hc0
        rw [hmul]
        simpa using ih_res
      · rw [hmul, ofList_addMod, ofList_scaleMod]
        have heq : C (c : ZMod l) * X ^ (j * l) + X ^ ((j + 1) * l) * (ofList l cs) ^ l -
            (C (c : ZMod l) * ofList l b + ofList l (frobStep l bs cs)) =
            C (c : ZMod l) * (X ^ (j * l) - ofList l b) +
            (X ^ ((j + 1) * l) * (ofList l cs) ^ l - ofList l (frobStep l bs cs)) := by ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right h0 _) ih_res

private lemma frobIter_spec {l : ℕ} [Fact l.Prime] (r : List ℕ) (hr : 2 ≤ r.length) (k : ℕ) :
    (frobIter l (frobBasis l r) k [0, 1]).length ≤ r.length ∧
    (X ^ r.length - ofList l r) ∣
      X ^ (l ^ k) - ofList l (frobIter l (frobBasis l r) k [0, 1]) := by
  have hr1 : 1 ≤ r.length := by omega
  obtain ⟨hb1_len, hb1_dvd⟩ := powXMod_spec l r hr1 l
  have hcur0_len : ([1 % l] : List ℕ).length ≤ r.length := by simpa using hr1
  have hcur0_dvd : (X ^ r.length - ofList l r) ∣ X ^ (0 * l) - ofList l [1 % l] := by
    simp [ofList]
  obtain ⟨hB_len, hB_mem, hB_dvd⟩ :=
    frobBasisAux_spec l r (powXMod l r l) hr1 hb1_len hb1_dvd r.length 0 [1 % l] hcur0_len hcur0_dvd
  set B := frobBasis l r
  change B.length = r.length at hB_len
  change ∀ b ∈ B, b.length ≤ r.length at hB_mem
  change ∀ i < r.length, (X ^ r.length - ofList l r) ∣ X ^ ((0 + i) * l) - ofList l (B.getD i []) at hB_dvd
  induction k with
  | zero =>
    refine ⟨by simpa [frobIter] using hr, ?_⟩
    simp [frobIter, ofList]
  | succ k ih =>
    obtain ⟨hp_len, hp_dvd⟩ := ih
    refine ⟨frobStep_length l r.length B _ hB_mem, ?_⟩
    have hstep := frobStep_dvd (l := l) r B 0 (frobIter l B k [0, 1]) (by rw [hB_len]; exact hp_len)
      (by intro i hi; rw [hB_len] at hi; exact hB_dvd i hi)
    simp only [zero_mul, pow_zero, one_mul] at hstep
    have hpow_dvd : (X ^ r.length - ofList l r) ∣
        (X ^ (l ^ k)) ^ l - (ofList l (frobIter l B k [0, 1])) ^ l :=
      dvd_trans hp_dvd (sub_dvd_pow_sub_pow _ _ l)
    have heq : X ^ (l ^ (k + 1)) - ofList l (frobIter l B (k + 1) [0, 1]) =
        ((X ^ (l ^ k)) ^ l - (ofList l (frobIter l B k [0, 1])) ^ l) +
        ((ofList l (frobIter l B k [0, 1])) ^ l - ofList l (frobStep l B (frobIter l B k [0, 1]))) := by
      simp only [frobIter, pow_succ, pow_mul]; ring
    rw [heq]
    exact dvd_add hpow_dvd hstep

/-! ### Part 4: Connecting `lhsList` and `rhsList` to `H2` -/

private lemma eulerian_zmod_eq (l n k : ℕ) :
    (eulerian n k : ZMod l) = ((eulerianRowMod l n).getD k 0 : ZMod l) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [eulerian, eulerianRowMod]
    | succ k => simp [eulerian, eulerianRowMod]
  | succ n ih =>
    simp only [eulerianRowMod, nextEulerianRowMod]
    by_cases hk : k < n + 2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      simp only [Option.map_some, Option.getD_some]
      cases k with
      | zero =>
        rw [OMA.R_oeis_a342321_R1.eulerian_start, natCast_mod_zmod]
      | succ k =>
        simp only [eulerian, natCast_mod_zmod, Nat.cast_add, Nat.cast_mul, ← ih]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      have hv := OMA.R_oeis_a342321_R1.eulerian_vanish (n + 1) k (by omega) (by omega)
      simp [hv]

private lemma factMod_zmod_eq (l n : ℕ) :
    (n.factorial : ZMod l) = (factMod l n : ZMod l) := by
  induction n with
  | zero => simp [factMod]
  | succ n ih =>
    simp only [Nat.factorial_succ, factMod, natCast_mod_zmod, Nat.cast_mul, ih]

private lemma ofList_eq_sum (l : ℕ) (a : List ℕ) :
    ofList l a = ∑ i ∈ Finset.range a.length, C ((a.getD i 0 : ℕ) : ZMod l) * X ^ i := by
  induction a with
  | nil => simp [ofList]
  | cons x xs ih =>
    rw [ofList, ih, List.length_cons, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    ring

private lemma neg_one_pow_zmod {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    (-1 : ZMod l) ^ k = ((if k % 2 = 0 then 1 else l - 1 : ℕ) : ZMod l) := by
  split_ifs with h
  · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
    rw [hm, pow_mul]
    norm_num
  · have hodd : k % 2 = 1 := by omega
    have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk, pow_succ, pow_mul]
    norm_num
    exact (natCast_sub_one_zmod hl).symm

private lemma lhs_eq_ofList {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
      k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
    ofList l (lhsList l n) := by
  rw [ofList_eq_sum]
  have hlen : (lhsList l n).length = n := by simp [lhsList]
  rw [hlen, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  have hsub1 : n - 1 - (n - 1 - i) = i := by omega
  have hsub2 : n - (n - 1 - i) = i + 1 := by omega
  rw [hsub1, hsub2]
  congr 1
  congr 1
  simp only [lhsList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
    Option.map_some, Option.getD_some, natCast_mod_zmod, Nat.cast_mul]
  rw [neg_one_pow_zmod hl, eulerian_zmod_eq, factMod_zmod_eq, factMod_zmod_eq,
    List.getD_eq_getElem?_getD]

private lemma rhs_eq_ofList {l : ℕ} (hl : 1 ≤ l) (n c : ℕ) (r : List ℕ) :
    (X - 1) ^ (n % 2) * (C (c : ZMod l) * (X ^ r.length - ofList l r)) =
    ofList l (rhsList l n c r) := by
  have hq : C (c : ZMod l) * (X ^ r.length - ofList l r) = ofList l (scaleMod l c (qFull l r)) := by
    rw [ofList_scaleMod, ofList_qFull hl]
  rw [hq]
  simp only [rhsList]
  split_ifs with hodd
  · rw [hodd, pow_one, ofList_mulMod]
    congr 1
    simp [ofList, natCast_sub_one_zmod hl, sub_eq_add_neg, add_comm]
  · have heven : n % 2 = 0 := by omega
    rw [heven, pow_zero, one_mul]

private lemma isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  refine ⟨hp.two_le, ?_⟩
  intro k hk
  by_cases hlt : k < 2
  · left; exact hlt
  · right
    intro hmod
    have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | h2 <;> omega

private lemma cert_case {n l c : ℕ} {r : List ℕ} {certs : List (ℕ × List ℕ × List ℕ)}
    (hl : l.Prime) (hnl : n < l) (hcheck : checkCert l n c r certs = true) :
    ∃ l' : ℕ, l'.Prime ∧ n < l' ∧ ∃ Q : (ZMod l')[X], Irreducible Q ∧
      (∑ k ∈ Finset.range n, C ((-1 : ZMod l') ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
        (X - 1) ^ (n % 2) * Q := by
  have _ : Fact l.Prime := ⟨hl⟩
  have hl1 : 1 ≤ l := hl.one_le
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq, List.any_eq_true] at hcheck
  obtain ⟨⟨⟨⟨hd2, hc0⟩, hpoly⟩, hfrob_d⟩, hcop_all⟩ := hcheck
  set Qm : (ZMod l)[X] := X ^ r.length - ofList l r
  have hirr_Qm : Irreducible Qm := by
    apply rabin_irreducible (l := l) (d := r.length) (by omega) (natDegree_qMonic r)
    · have hspec := (frobIter_spec (l := l) r hd2 r.length).2
      have heq := eqMod_sound l _ _ hfrob_d
      simpa [ofList, heq] using hspec
    · intro p hp hpd
      have hple : p < r.length + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hpd)
      have hcase := hcop_all p hple
      rcases hcase with hnot | ⟨⟨p', u, v⟩, _, hp', hbez⟩
      · exfalso
        rcases hnot with hnp | hnd
        · rw [isPrimeBool_of_prime hp] at hnp; exact Bool.noConfusion hnp
        · rw [Nat.mod_eq_zero_of_dvd hpd] at hnd; exact Bool.noConfusion hnd
      · subst hp'
        have hbez_eq := eqMod_sound l _ _ hbez
        rw [ofList_addMod, ofList_mulMod, ofList_mulMod, ofList_subMod hl1, ofList_qFull hl1] at hbez_eq
        have h1 : ofList l [1] = (1 : (ZMod l)[X]) := by simp [ofList]
        have hx : ofList l [0, 1] = (X : (ZMod l)[X]) := by simp [ofList]
        rw [h1, hx] at hbez_eq
        obtain ⟨W, hW⟩ := (frobIter_spec (l := l) r hd2 (r.length / p')).2
        refine ⟨ofList l u, ofList l v - ofList l u * W, ?_⟩
        have hdiff : X ^ (l ^ (r.length / p')) - X =
            (ofList l (frobIter l (frobBasis l r) (r.length / p') [0, 1]) - X) + Qm * W := by
          linear_combination hW
        rw [hdiff]
        linear_combination hbez_eq
  have hc_ne : (c : ZMod l) ≠ 0 := by
    intro h
    rw [← natCast_mod_zmod] at h
    have hlt : c % l < l := Nat.mod_lt c hl.pos
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    exact hc0 hval
  obtain ⟨u, hu⟩ := isUnit_C.mpr (Ne.isUnit hc_ne)
  refine ⟨l, hl, hnl, C (c : ZMod l) * Qm, ?_, ?_⟩
  · exact Associated.irreducible ⟨u, by rw [hu, mul_comm]⟩ hirr_Qm
  · rw [lhs_eq_ofList hl1, rhs_eq_ofList hl1]
    exact eqMod_sound l _ _ hpoly

private lemma case_n3 :
    ∃ l : ℕ, l.Prime ∧ 3 < l ∧ ∃ Q : (ZMod l)[X], Irreducible Q ∧
      (∑ k ∈ Finset.range 3, C ((-1 : ZMod l) ^ k * eulerian 3 k *
        k.factorial * (3 - k).factorial) * X ^ (3 - 1 - k)) =
        (X - 1) ^ (3 % 2) * Q := by
  have hl : Nat.Prime 5 := by norm_num
  have _ : Fact (Nat.Prime 5) := ⟨hl⟩
  refine ⟨5, hl, by omega, C ((1 : ℕ) : ZMod 5) * (X ^ ([2] : List ℕ).length - ofList 5 [2]), ?_, ?_⟩
  · have hQ : C ((1 : ℕ) : ZMod 5) * (X ^ ([2] : List ℕ).length - ofList 5 [2]) = X - C (2 : ZMod 5) := by
      simp [ofList]
    rw [hQ]
    exact Polynomial.irreducible_X_sub_C (2 : ZMod 5)
  · rw [lhs_eq_ofList (by omega), rhs_eq_ofList (l := 5) (by omega) 3 1 [2]]
    exact eqMod_sound 5 _ _ rfl

end OMA.P_oeis_a342321_R1_H2

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a342321_R1.H2 := by
  intro n h3 hne4 h17
  have hcases : n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  open OMA.P_oeis_a342321_R1_H2 in
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_n3
  · exact cert_case (l := 11) (c := 10) (r := [9, 2, 2])
      (certs := [(3, [0, 3, 1], [6, 3])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 13) (c := 5) (r := [11, 4, 6, 5, 3])
      (certs := [(5, [7, 11, 8, 5, 11], [0, 8, 8, 12])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 13) (c := 9) (r := [2, 0, 11, 4, 5])
      (certs := [(5, [2, 6, 0, 2, 10], [11, 11, 6, 4])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 19) (c := 2) (r := [12, 0, 1, 16, 18, 17, 0])
      (certs := [(7, [0, 3, 4, 0, 9, 11, 5], [11, 15, 14, 10, 13, 1])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 13) (c := 11) (r := [3, 10, 5, 9, 7, 0, 10])
      (certs := [(7, [3, 9, 10, 4, 1, 12, 7], [11, 1, 5, 9, 6, 1])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 59) (c := 5) (r := [6, 26, 25, 57, 42, 44, 33, 12, 1])
      (certs := [(3, [20, 33, 18, 11, 31, 25, 57, 36, 6], [16, 21, 7, 40, 1, 14, 31, 40])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 67) (c := 9) (r := [61, 52, 61, 46, 27, 20, 47, 17, 44])
      (certs := [(3, [4, 55, 21, 25, 52, 56, 37, 3, 22], [46, 2, 3, 24, 13, 37, 53, 8])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 19) (c := 10) (r := [8, 15, 2, 1, 0, 6, 12, 0, 12, 6, 3])
      (certs := [(11, [13, 15, 12, 0, 11, 9, 4, 1, 16, 16], [17, 0, 18, 13, 18, 10, 9, 1, 9])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 17) (c := 3) (r := [4, 9, 5, 1, 5, 6, 1, 8, 5, 12, 3])
      (certs := [(11, [9, 7, 16, 5, 3, 6, 0, 12, 4, 11, 6], [15, 8, 9, 2, 7, 1, 10, 16, 5, 1])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 73) (c := 9) (r := [47, 68, 1, 59, 35, 24, 57, 60, 37, 3, 2, 69, 69])
      (certs := [(13, [55, 70, 22, 55, 70, 17, 69, 8, 44, 50, 67, 14, 66], [69, 17, 40, 29, 60, 44, 51, 3, 64, 67, 47, 51])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 19) (c := 16) (r := [14, 3, 6, 11, 11, 18, 18, 11, 11, 10, 10, 6, 0])
      (certs := [(13, [10, 7, 1, 2, 4, 16, 4, 11, 1, 13, 6, 9, 12], [9, 5, 2, 1, 17, 6, 10, 3, 0, 0, 6, 16])])
      (by norm_num) (by omega) rfl
  · exact cert_case (l := 31) (c := 16) (r := [2, 4, 3, 9, 3, 2, 12, 22, 14, 5, 17, 30, 25, 17, 1])
      (certs := [(3, [13, 12, 9, 20, 29, 17, 11, 7, 2, 22, 25, 12, 13, 30, 13], [26, 30, 22, 26, 25, 28, 25, 18, 1, 8, 8, 7, 29, 3]), (5, [11, 3, 10, 27, 5, 3, 26, 21, 4, 1, 4, 5, 27, 0, 21], [25, 12, 9, 5, 30, 19, 7, 0, 25, 22, 10, 21, 21, 2])])
      (by norm_num) (by omega) rfl
