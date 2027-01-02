import OMAStatements.S_oeis_a333482
-- Credit: @LordMike. Shortened from the proof by @colorcatalyst.

/-! The Schröder equation and Pascal's rule give the diagonal formula by
a double induction. We factor the generating function using the exponential
of the odd reciprocals away from p. For the quadratic term a unit permuting
the summation range supplies exactly the extra p-power needed.
The elementary divisibility lemmas follow the existing A333481 proof. -/

namespace Schroder333482
open PowerSeries
open scoped BigOperators

/-! ### Part 1: Elementary `p`-adic divisibility on `ℚ` -/

/-- `pDiv p k q` means `q = p^k * a / b` for some `a : ℤ`, `b : ℕ` with `b ≠ 0` and `¬ (p ∣ b)`. -/
private def pDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ (p ∣ b) ∧ q = (p : ℚ) ^ k * (a : ℚ) / (b : ℚ)

private lemma pDiv_zero (p k : ℕ) (hp : p.Prime) : pDiv p k 0 := by
  refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma pDiv_of_int (p : ℕ) (hp : p.Prime) (z : ℤ) : pDiv p 0 (z : ℚ) := by
  refine ⟨z, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma pDiv_of_int_dvd (p k : ℕ) (hp : p.Prime) (z : ℤ) (h : (p : ℤ) ^ k ∣ z) :
    pDiv p k (z : ℚ) := by
  rcases h with ⟨a, rfl⟩
  refine ⟨a, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
  push_cast
  simp

private lemma pDiv_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {q : ℚ} (hq : pDiv p k₂ q) :
    pDiv p k₁ q := by
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb0, hpb, ?_⟩
  push_cast
  have hpow : (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  ring

private lemma pDiv_add {p k : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : pDiv p k q₁) (h₂ : pDiv p k q₂) : pDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂, ?_⟩
  have h1 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have h2 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  push_cast
  field_simp

private lemma pDiv_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, pDiv p k (g i)) : pDiv p k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using pDiv_zero p k hp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact pDiv_add hp (hg x (Finset.mem_insert_self x s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma pDiv_mul {p k₁ k₂ : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : pDiv p k₁ q₁) (h₂ : pDiv p k₂ q₂) : pDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma pDiv_pow {p k : ℕ} (hp : p.Prime) {q : ℚ} (hq : pDiv p k q) :
    ∀ j : ℕ, pDiv p (j * k) (q ^ j) := by
  intro j
  induction j with
  | zero =>
    simpa using pDiv_of_int p hp 1
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact pDiv_mul hp ih hq

private lemma pDiv_int_dvd {p k : ℕ} (hp : p.Prime) (z : ℤ) (hz : pDiv p k (z : ℚ)) :
    (p : ℤ) ^ k ∣ z := by
  rcases hz with ⟨a, b, hb0, hpb, heq⟩
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hq : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ) := by
    rw [heq]; field_simp
  have hz_eq : z * (b : ℤ) = (p : ℤ) ^ k * a := by exact_mod_cast hq
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have hc : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    have hc' : Nat.Coprime (p ^ k) b := hc.pow_left k
    exact_mod_cast hc'.isCoprime
  have hdvd : (p : ℤ) ^ k ∣ z * (b : ℤ) := ⟨a, hz_eq⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma pDiv_div_nat {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {q : ℚ}
    (hq : pDiv p k q) (hv : padicValNat p n ≤ k) :
    pDiv p (k - padicValNat p n) (q / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p n
  have hs_dvd : p ^ s ∣ n := pow_padicValNat_dvd
  rcases hs_dvd with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact hn hu
  have hpu : ¬ (p ∣ u) := by
    intro hdiv
    rcases hdiv with ⟨w, rfl⟩
    have hdvd1 : p ^ (s + 1) ∣ n := ⟨w, by rw [hu, pow_succ]; ring⟩
    have hle : s + 1 ≤ padicValNat p n :=
      (padicValNat_dvd_iff_le hn).mp hdvd1
    omega
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a, b * u, mul_ne_zero hb0 hu0,
    fun h => (hp.dvd_mul.mp h).elim hpb hpu, ?_⟩
  have hpow : (p : ℚ) ^ k = (p : ℚ) ^ (k - s) * (p : ℚ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have hnq : (n : ℚ) = (p : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hu
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hu0q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  rw [hpow, hnq]
  push_cast
  field_simp

private lemma pDiv_pow_div_factorial {p r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hj : 3 ≤ j) (m : ℕ) :
    pDiv p (3 * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j / (j.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : 4 * padicValNat p j.factorial < j :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 ≤ p-1 by omega))
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega))
  have hval : padicValNat p j.factorial ≤ j * r - 3 * r := by
    rw [← Nat.sub_mul]
    exact le_trans (show padicValNat p j.factorial ≤ j-3 by omega)
      (Nat.le_mul_of_pos_right _ hr)
  have hnum : pDiv p (j * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j) := by
    have hbase : pDiv p r ((m : ℚ) * (p : ℚ) ^ r) := by
      refine ⟨m, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
      simp [mul_comm]
    exact pDiv_pow hp hbase j
  have h3j : 3 * r ≤ j * r := Nat.mul_le_mul_right r hj
  have hdiv := pDiv_div_nat hp (Nat.factorial_ne_zero j) hnum (by omega)
  exact pDiv_mono (by omega) hdiv


open Finset hiding mk

private noncomputable def psi (p : ℕ) := mk fun i =>
  if p ∣ i ∨ 2 ∣ i then (0:ℚ) else 6/i

/-- A unit modulo M which acts on the p-part like 2. -/
private lemma multiplier {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : M ≠ 0) :
    ∃ c, M.Coprime c ∧ ¬ p ∣ c^2-1 := by
  have := Fact.mk hp
  obtain ⟨u,hu⟩ : p^padicValNat p M ∣ M := pow_padicValNat_dvd
  have co : p.Coprime u := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨z,hz⟩
    have := (padicValNat_dvd_iff_le hm).mp (show p^(padicValNat p M + 1) ∣ M from
      ⟨z,by rw [pow_succ, mul_assoc, ← hz, ← hu]⟩)
    omega
  obtain ⟨c,hc,hd⟩ := Nat.chineseRemainder co 2 1
  have h : c.Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one, hc.gcd_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm
  have h' : c.Coprime u := by rw [Nat.coprime_iff_gcd_eq_one, hd.gcd_eq, Nat.gcd_one_left]
  refine ⟨c,by rw [hu, Nat.coprime_comm, Nat.coprime_mul_iff_right]; exact ⟨h.pow_right _,h'⟩, ?_⟩
  have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have v := (hc.pow 2).sub (one_le_pow₀ cp) (by decide : 1 ≤ 2^2) (Nat.ModEq.refl 1)
  exact fun x => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2^2-1) (by omega)
    ((v.dvd_iff (dvd_refl p)).mp x)

/-- Multiply the summation index by c modulo M. This permutes the
odd units and scales the reciprocal products by c⁻² modulo p^v_p(M). -/
private lemma psi_sq {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ M) (hm : M ≠ 0) :
    pDiv p (padicValNat p M) (coeff M (psi p ^ 2)) := by
  have := Fact.mk hp
  let e := padicValNat p M
  let F (i : ℕ) := coeff i (psi p)*coeff (M-i) (psi p)
  let s := range M
  have hsum : coeff M (psi p ^ 2) = ∑ i ∈ s, F i := by
    rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
    simp [s, F, psi]
  rw [hsum]
  by_cases ev : 2 ∣ M
  case neg =>
    have zero : ∑ i ∈ s, F i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have l := mem_range.mp hi
      have o : 2 ∣ i ∨ 2 ∣ M-i := by omega
      rcases o with a|a <;> simp [F,psi,a]
    rw [zero]; exact pDiv_zero _ _ hp
  obtain ⟨c,co,hc⟩ := multiplier hp hp5 hm
  let f i := c*i%M
  have lt i : f i < M := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj eq
    exact (Nat.ModEq.cancel_left_of_coprime co (show c*i ≡ c*j [MOD M] from eq)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have perm : s.image f = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => mem_range.mpr (lt i)) (card_image_of_injOn inj).ge
  have aux i (hi : i ∈ s) : pDiv p e ((c:ℚ)^2 * F (f i) - F i) := by
    have li := mem_range.mp hi
    have l := lt i
    have dvd (d : ℕ) (h : d ∣ M) : d ∣ f i ↔ d ∣ i := by
      rw [((Nat.mod_modEq (c*i) M).dvd_iff h)]
      exact ⟨(co.of_dvd_left h).dvd_of_dvd_mul_left, fun x => dvd_mul_of_dvd_right x _⟩
    by_cases b : p ∣ i ∨ 2 ∣ i
    · have v : p ∣ f i ∨ 2 ∣ f i := by rwa [dvd p hd, dvd 2 ev]
      simpa [F,psi,b,v] using pDiv_zero p e hp
    have term (j : ℕ) (lj : j < M) (bj : ¬(p ∣ j ∨ 2 ∣ j)) :
        F j = 36/((j*(M-j):ℕ):ℚ) ∧ ¬p ∣ j*(M-j) := by
      have a : ¬p ∣ M-j := fun h => bj (.inl ((Nat.dvd_sub_iff_right lj.le hd).mp h))
      have z : ¬2 ∣ M-j := by omega
      refine ⟨?_,fun h => (hp.dvd_mul.mp h).elim (fun x => bj (.inl x)) a⟩
      simp [F, psi, bj, a, z, div_mul_div_comm]
      norm_num
    obtain ⟨j,bj⟩ := term (f i) l (by rwa [dvd p hd, dvd 2 ev])
    obtain ⟨k,bk⟩ := term i li b
    rw [j,k]
    have eq : f i*(M-f i) ≡ c^2*(i*(M-i)) [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sub l.le, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_sub li.le]
      simp [f]
      ring
    obtain ⟨v,hv⟩ := (eq.of_dvd (show p^e ∣ M from pow_padicValNat_dvd)).dvd
    have nz : ∀ a : ℕ, ¬p ∣ a → a ≠ 0 := fun _ h z => h (z ▸ dvd_zero _)
    refine ⟨36*v, (f i*(M-f i))*(i*(M-i)), mul_ne_zero (nz _ bj) (nz _ bk),
      fun h => (hp.dvd_mul.mp h).elim bj bk, ?_⟩
    have u := congrArg (Int.cast : ℤ → ℚ) hv
    have r : ((f i*(M-f i):ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (nz _ bj)
    have w : ((i*(M-i):ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (nz _ bk)
    rw [Nat.cast_mul (f i*(M-f i))]
    field_simp
    push_cast at u ⊢
    linear_combination 36*u
  have h := pDiv_sum hp s _ aux
  rw [sum_sub_distrib, ← Finset.mul_sum, ← sum_image inj, perm, ← sub_one_mul] at h
  have one : 1 ≤ c^2 := Nat.pos_of_ne_zero (by intro z; apply hc; simp [z])
  have x := pDiv_div_nat hp (n:=c^2-1) (fun z => hc (z ▸ dvd_zero _)) h
    (by rw [padicValNat.eq_zero_of_not_dvd hc]; omega)
  rw [padicValNat.eq_zero_of_not_dvd hc, Nat.sub_zero, Nat.cast_sub one, Nat.cast_pow, Nat.cast_one] at x
  have v : (c:ℚ)^2-1 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ℚ), ← Nat.cast_sub one]
    exact Nat.cast_ne_zero.mpr (fun z => hc (z ▸ dvd_zero _))
  rwa [mul_div_cancel_left₀ _ v] at x

open PowerSeries

private noncomputable def P : ℚ⟦X⟧ := (1+X)*mk 1
private noncomputable def S : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) largeSchroderSeries

private lemma pe : (1-X)*P = 1+X := by
  rw [P, mul_comm, mul_assoc, mk_one_mul_one_sub_eq_one, mul_one]

private lemma pd (r : ℕ) : (1+X)*d⁄dX ℚ (P^r) = r • (P^r+P^(r+1)) := by
  have h := congrArg (d⁄dX ℚ) pe
  simp [Derivation.leibniz] at h
  have g : (1+X)*d⁄dX ℚ P = P+P^2 := by
    linear_combination P*h - d⁄dX ℚ P*pe
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Derivation.leibniz]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, pow_succ] at ih ⊢
    linear_combination P*ih + P^r*g

private lemma lag (k m : ℕ) :
    ((k+m:ℕ):ℚ) * coeff k (S^m) = m * coeff k (P^(k+m)) := by
  have eq : S = 1+X*S+X*S^2 := by
    simpa [S] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  induction k generalizing m with
  | zero =>
    have sc : constantCoeff S = 1 := by simpa using congrArg constantCoeff eq
    simp [sc, P]
  | succ k ih =>
    induction m with
    | zero => simp
    | succ m im =>
      let r := k+m+1
      have a := congrArg (coeff (k+1)) (show
          S^(m+1) = S^m + X*S^(m+1)+X*S^(m+2) by
        rw [pow_add, pow_add]
        linear_combination S^m*eq)
      have b := congrArg (coeff (k+1)) (show
          P^(r+1) = P^r + X*P^r + X*P^(r+1) by
        rw [pow_succ]; linear_combination P^r*pe)
      have h : coeff k (X*d⁄dX ℚ (P^r)) = coeff k (P^r)*k := by
        generalize P^r = F
        cases k <;> simp [coeff_derivative]
      have d := congrArg (coeff k) (pd r)
      rw [add_mul, one_mul, map_add, h, coeff_derivative, map_nsmul, map_add, nsmul_eq_mul] at d
      simp only [map_add, coeff_succ_X_mul] at a b
      have i := ih (m+1)
      have j := ih (m+2)
      rw [show k+1+m = r by unfold r; omega] at im
      rw [show k+1+(m+1) = r+1 by unfold r; omega]
      apply mul_left_cancel₀ (show (r:ℚ) ≠ 0 by unfold r; positivity)
      linear_combination (norm := (simp [r, Nat.add_assoc]; ring))
        r*(r+1)*a + (r+1)*(im+i) + r*j - r*(m+1)*b - d

private lemma eqS :
    S = mk fun k => ∑ j ∈ Finset.range (k+1), ((k.choose j * (k+j).choose j : ℕ):ℚ)/(j+1) := by
  ext k
  have h := lag k 1
  rw [pow_one, Nat.cast_one, one_mul, P, mul_pow, mk_one_pow_eq_mk_choose_add, mul_comm ((1+X:ℚ⟦X⟧)^(k+1)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  apply mul_left_cancel₀ (show ((k+1:ℕ):ℚ) ≠ 0 by positivity)
  rw [h, coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have a : coeff (k-j) ((1+X : ℚ⟦X⟧)^(k+1)) = (k+1).choose (k-j) := by
    rw [← binomialSeries_nat (R:=ℤ), binomialSeries_coeff, Ring.choose_natCast]
    simp
  have hj := Finset.mem_range.mp hj
  rw [coeff_mk, a, show k-j = k+1-(j+1) by omega,
    Nat.choose_symm (show j+1 ≤ k+1 by omega), Nat.choose_symm_add]
  have t := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq k j)
  push_cast at t ⊢
  field_simp
  linear_combination -((k+j).choose j : ℚ)*t

private noncomputable def th {R : Type} [CommRing R] (f : R⟦X⟧) := X*d⁄dX R f

private lemma ct {R : Type} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff n (th f) = n * coeff n f := by
  cases n <;> simp [th, coeff_derivative, mul_comm]

private lemma th_exp {R : Type} [CommRing R] (p : ℕ) (h : p ≠ 0) (f : R⟦X⟧) :
    th (expand p h f) = p • expand p h (th f) := by
  ext n
  rw [ct, map_nsmul, coeff_expand, coeff_expand]
  split_ifs with e
  · obtain ⟨m,rfl⟩ := e
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h), ct, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  · simp

private lemma unique_eq (F G V : ℚ⟦X⟧)
    (hF : th F = F * V) (hG : th G = G * V)
    (h0 : constantCoeff F = constantCoeff G) (hV : coeff 0 V = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n; simpa using h0
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr h)
    rw [← ct, ← ct, hF, hG, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases l : x.1 < n
    · rw [ih _ l]
    · rw [show x.2 = 0 by omega, hV, mul_zero, mul_zero]

private noncomputable def L := mk fun k => if 2 ∣ k then (0:ℚ) else 6

private lemma th_P (n : ℕ) : th ((P^3)^n) = (P^3)^n * (n • L) := by
  have a : (1-X^2) * L = 6*X := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul',
      ← map_ofNat (C (R:=ℚ)) 6, coeff_C_mul, coeff_X]
    simp only [L, coeff_mk]
    split_ifs <;> norm_num
    all_goals omega
  have b : th (P^3) = P^3 * L := by
    have z : (1-X^2:ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
    apply mul_left_cancel₀ z
    rw [th, derivative_pow]
    have h := congrArg (d⁄dX ℚ) pe
    simp [Derivation.leibniz] at h
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    linear_combination -P^3*a + 3*X*P^2*((1+X)*h-pe)
  induction n with
  | zero => simp [th]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    simp only [th,Derivation.leibniz,smul_eq_mul] at ih b ⊢
    linear_combination P^3*ih + (P^3)^n*b

private lemma th_psi {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    th (psi p) = L - expand p hp.ne_zero L := by
  ext k
  rw [ct, map_sub, coeff_expand, psi, L, coeff_mk, coeff_mk, coeff_mk]
  by_cases h : p ∣ k
  · obtain ⟨i,rfl⟩ := h
    have z : ¬2 ∣ p := fun f => (hp.eq_one_or_self_of_dvd 2 f).elim (by omega) (by omega)
    simp [Nat.mul_div_cancel_left _ hp.pos, Nat.prime_two.dvd_mul, z]
  · have n : k ≠ 0 := by rintro rfl; simp at h
    by_cases v : 2 ∣ k
    · simp [v, h]
    simp [h, v]
    field_simp

private lemma valid (p n : ℕ) : HasSubst (n • psi p) :=
  HasSubst.of_constantCoeff_zero (by
    change constantCoeff (n • psi p) = 0
    simp [psi, -nsmul_eq_mul])

/-- Integrating the odd terms not indexed by multiples of p gives exactly
the correction between two consecutive powers. -/
private lemma split_pow {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    (P^3)^(p*n) = expand p hp.ne_zero ((P^3)^n) * (exp ℚ).subst ((p*n) • psi p) := by
  let E := (exp ℚ).subst ((p*n) • psi p)
  let H := expand p hp.ne_zero ((P^3)^n)
  let J := expand p hp.ne_zero L
  have d : th E = E * ((p*n) • (L - J)) := by
    rw [show L - J = th (psi p) from (th_psi hp h5).symm]
    unfold E th
    rw [derivative_subst (valid p _), derivative_exp, map_nsmul]
    simp only [nsmul_eq_mul]; ring
  have b : th H = H * ((p*n) • J) := by
    unfold H J
    rw [th_exp, th_P, map_mul, map_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  refine unique_eq _ (H*E) _ (th_P _) ?_ ?_ (by simp [L, -nsmul_eq_mul])
  · simp only [th, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul] at d b ⊢
    linear_combination H*d+E*b
  · have h : constantCoeff E = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, show E = _ from rfl, coeff_subst' (valid p _)]
      rw [finsum_eq_single _ 0 (by
        intro i hi
        rw [coeff_zero_eq_constantCoeff_apply, map_pow]
        simp [psi, hi, -nsmul_eq_mul])]
      simp
    simp [h,H,P,hp.ne_zero]

private lemma psi_int {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    pDiv p 0 (coeff m (psi p ^ k)) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · simpa using pDiv_of_int p hp 1
    · exact pDiv_zero _ _ hp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    apply pDiv_sum hp
    intro i _
    refine pDiv_mul (k₂:=0) hp (ih _) ?_
    rw [psi, coeff_mk]
    split_ifs with h
    · exact pDiv_zero _ _ hp
    · exact ⟨6,i.2,by rintro he; simp [he] at h,fun d => h (.inl d), by simp⟩

private lemma exp_term {p m r M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (hM : p ∣ M) (z : ℤ) (hz : (p:ℤ)^r ∣ M*z) :
    pDiv p (3*r) ((z:ℚ)*(coeff M ((exp ℚ).subst ((m*p^r) • psi p)) - coeff M 1)) := by
  classical
  have hs := valid p (m*p^r)
  let g (d : ℕ) := coeff d (exp ℚ) • coeff M (((m*p^r) • psi p)^d)
  have hf : (Function.support g).Finite := coeff_subst_finite' hs (exp ℚ) M
  let s := insert 0 hf.toFinset
  have h : Function.support g ⊆ ↑s := fun i hi =>
    mem_insert_of_mem (Set.Finite.mem_toFinset hf |>.mpr hi)
  have a : g 0 = coeff M 1 := by simp [g]
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset g h,
    ← add_sum_erase s g (mem_insert_self _ _), a, add_sub_cancel_left, Finset.mul_sum]
  refine pDiv_sum hp _ _ fun j hj => ?_
  have cj : g j = ((m:ℚ)*p^r)^j/j.factorial * coeff M (psi p ^ j) := by
    simp only [g, coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul, nsmul_eq_mul,
      ← map_natCast (C (R:=ℚ)), mul_pow (C _), ← map_pow, coeff_C_mul]
    push_cast
    ring
  rw [cj]
  have ne := (mem_erase.mp hj).1
  rcases show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega with rfl|rfl|e
  · simpa [psi,hM] using pDiv_zero p (3*r) hp
  · by_cases b : M = 0
    · subst M; simpa [psi] using pDiv_zero p (3*r) hp
    have hq := pDiv_div_nat hp b (psi_sq hp h5 hM b) le_rfl
    rw [Nat.sub_self] at hq
    have f : pDiv p (2*r) (((m:ℚ)*p^r)^2/2) := by
      refine ⟨(m:ℤ)^2,2,by decide,Nat.not_dvd_of_pos_of_lt (by decide) (by omega),?_⟩
      push_cast
      ring
    have u := pDiv_mul hp f (pDiv_mul hp (pDiv_of_int_dvd _ _ hp _ hz) hq)
    rw [Nat.add_zero, show 2*r+r = 3*r by omega] at u
    convert u using 1
    push_cast
    norm_num
    field_simp
  · have u := pDiv_mul hp (pDiv_of_int p hp z)
      (pDiv_mul hp (pDiv_pow_div_factorial hp h5 hr e m) (psi_int hp j M))
    simpa only [Nat.add_zero,Nat.zero_add] using u

private noncomputable def F : ℤ⟦X⟧ := ((1+X)*mk 1)^3

private lemma map_F : PowerSeries.map (Int.castRingHom ℚ) F = P^3 := by
  have h : PowerSeries.map (Int.castRingHom ℚ) (mk (1 : ℕ → ℤ)) = mk 1 := by ext n; simp
  simp [F, P, h]

/-- In the quadratic term, the missing p-power comes from the product
M [X^i] H. Indeed both M+i and the Euler derivative of H vanish modulo p^r. -/
private lemma master (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m s D : ℕ) :
    (p:ℤ)^(3*(s+1)) ∣
    coeff (D*(m*p^(s+1))) (F^(m*p^(s+1))) - coeff (D*(m*p^s)) (F^(m*p^s)) := by
  let n := m*p^s
  let K := m*p^(s+1)
  let H := expand p hp.ne_zero (F^n)
  let E : ℚ⟦X⟧ := (exp ℚ).subst (K • psi p)
  have kn : K = p*n := by unfold K n; ring
  have deriv (j : ℕ) : (p:ℤ)^(s+1) ∣ j * coeff j H := by
    rw [← ct, show H = _ from rfl, th_exp, map_nsmul]
    have v : th (F^n) = n • (X*F^(n-1)*d⁄dX ℤ F) := by
      rw [th, derivative_pow, nsmul_eq_mul]; ring
    rw [v, map_nsmul, map_nsmul, smul_smul, nsmul_eq_mul, ← kn]
    exact dvd_mul_of_dvd_left (by simp [K]) _
  let B := PowerSeries.map (Int.castRingHom ℚ) H
  have b : B = expand p hp.ne_zero ((P^3)^n) := by
    ext i
    simp only [B, H, coeff_map, coeff_expand, apply_ite, map_zero, ← map_F, ← map_pow]
    split_ifs <;> rfl
  have d : PowerSeries.map (Int.castRingHom ℚ) (F^K) = B*E := by
    rw [map_pow, map_F,b]
    unfold E
    rw [kn,split_pow hp h5]
  have small : coeff (D*K) H = coeff (D*(m*p^s)) (F^(m*p^s)) := by
    rw [show D*K = p*(D*n) by rw [kn]; ring]
    rw [show H = _ from rfl, coeff_expand, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
  change (p:ℤ)^(3*(s+1)) ∣ coeff (D*K) (F^K) - _
  rw [← small]
  apply pDiv_int_dvd hp
  rw [Int.cast_sub]
  change pDiv p _ (Int.castRingHom ℚ (coeff (D*K) (F^K)) - Int.castRingHom ℚ (coeff (D*K) H))
  rw [← coeff_map, ← coeff_map, d]
  change pDiv p _ (coeff (D*K) (B*E) - coeff (D*K) B)
  rw [← map_sub, ← mul_sub_one, coeff_mul]
  apply pDiv_sum hp
  intro ij hij
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [map_sub]
  by_cases hi : p ∣ ij.1
  · have hm : p ∣ ij.2 := (Nat.dvd_add_right hi).mp (by rw [hij,kn]; exact dvd_mul_of_dvd_right (dvd_mul_right p _) _)
    have v : (p:ℤ)^(s+1) ∣ ij.2 * coeff ij.1 H := by
      have e : (p:ℤ)^(s+1) ∣ ((ij.1:ℤ)+ij.2)*coeff ij.1 H := by
        rw [← Nat.cast_add,hij, Nat.cast_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp [K]) _) _
      rw [add_mul] at e
      exact (dvd_add_right (deriv ij.1)).mp e
    rw [show B = _ from rfl,coeff_map,eq_intCast]
    exact exp_term (m:=m) hp h5 (by omega) hm _ v
  · rw [b, coeff_expand, if_neg hi, zero_mul]
    exact pDiv_zero _ _ hp

private noncomputable def U := PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries
private noncomputable def A (k : ℕ) := coeff (2*k) (U^k)
private lemma toQ : PowerSeries.map (Int.castRingHom ℚ) U = S := by
  ext i; simp [U, S, coeff_map]

private lemma idA (k : ℕ) : OMA.S_oeis_a333482.a k = (A k:ℚ) := by
  rw [OMA.S_oeis_a333482.a, show OMA.S_oeis_a333482.S = S from eqS.symm, ← toQ, ← map_pow, coeff_map]
  rfl

private lemma diagonal (k : ℕ) (hk : 0 < k) :
    3*A k = 1 * coeff (2*k) (F^k) := by
  have e := lag (2*k) k
  rw [show (2*k)+k = 3*k by omega, pow_mul P, ← map_F, ← toQ,
    ← map_pow, ← map_pow, coeff_map, coeff_map] at e
  simp only [eq_intCast, Nat.cast_mul, Nat.cast_ofNat] at e
  have z : 3*(A k:ℚ) = 1 * ((coeff (2*k) (F^k):ℤ):ℚ) := by
    apply mul_left_cancel₀ (show (k:ℚ) ≠ 0 by positivity)
    unfold A
    linear_combination e
  exact_mod_cast z

end Schroder333482

open Schroder333482

theorem OMA.solution : type_of% @OMA.S_oeis_a333482.main := by
  rintro p hp h5 n (_|s) hn hr
  · omega
  rw [Nat.add_sub_cancel, idA, idA]
  have h := master p hp h5 n s 2
  have co : IsCoprime ((p:ℤ)^(3*(s+1))) 3 := by
    have c := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).pow_left (3*(s+1))
    exact_mod_cast c.isCoprime
  have d : (p:ℤ)^(3*(s+1)) ∣ A (n*p^(s+1)) - A (n*p^s) := by
    apply co.dvd_of_dvd_mul_left
    rw [mul_sub, diagonal _ (by positivity), diagonal _ (by positivity), ← mul_sub]
    exact dvd_mul_of_dvd_right (by simpa only [one_mul] using h) _
  obtain ⟨z,hz⟩ := d
  refine ⟨z,?_⟩
  exact_mod_cast hz
