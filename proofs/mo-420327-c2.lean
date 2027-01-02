import OMAStatements.S_mo_420327_c2

open OMA.S_mo_420327_c2

namespace GoormaghtighProof

private lemma split_R (x : ℕ) {n : ℕ} (hn : 0 < n) :
    R x n = x * R x (n - 1) + 1 := by
  cases n with
  | zero => omega
  | succ n => exact geom_sum_succ

private lemma R_ne_zero (x : ℕ) {n : ℕ} (hn : 0 < n) : R x n ≠ 0 := by
  rw [split_R x hn]
  omega

variable {p x n : ℕ}

private lemma prime_not_both (hp : p.Prime) (hn : 0 < n)
    (hx : p ∣ x) : ¬ p ∣ R x n := by
  rw [split_R x hn]
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hx (R x (n - 1)))).mpr h)

-- 对同一个幂 x^(n*(p-1)) 分别从 x^n 和 x^(p-1) 使用 LTE。
private lemma repunit_val (hp : p.Prime) (hp2 : 2 < p)
    (hx : 1 < x) (hn : 0 < n) (hr : p ∣ R x n) :
    padicValNat p (R x n) + padicValNat p (x - 1) =
      padicValNat p (x ^ (p - 1) - 1) + padicValNat p n := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hpx : ¬ p ∣ x := fun h => prime_not_both hp hn h hr
  have hpred : p - 1 ≠ 0 := by omega
  have hprod : R x n * (x - 1) = x ^ n - 1 := geom_sum_mul_of_one_le hx.le n
  have hpow : p ∣ x ^ n - 1 := hprod ▸ dvd_mul_of_dvd_left hr (x - 1)
  have hf : p ∣ x ^ (p - 1) - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp
      (hp.coprime_iff_not_dvd.mpr hpx).symm)
  have h₁ := padicValNat.pow_sub_pow ho (one_lt_pow₀ hx hn.ne') hpow
    (fun h => hpx (hp.dvd_of_dvd_pow h)) hpred
  have h₂ := padicValNat.pow_sub_pow ho (one_lt_pow₀ hx hpred) hf
    (fun h => hpx (hp.dvd_of_dvd_pow h)) hn.ne'
  have hnop : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [one_pow, ← pow_mul, padicValNat.eq_zero_of_not_dvd hnop, add_zero,
    ← hprod, padicValNat.mul (R_ne_zero x hn) (by omega)] at h₁
  rw [one_pow, ← pow_mul, Nat.mul_comm (p - 1) n] at h₂
  exact h₁.symm.trans h₂

-- 从公共值减去常数项，素因子 p 在左端的全部重数都来自 a。
private lemma base_val {a b c d : ℕ} (ha : 1 < a) (hc : 1 < c)
    (hb : 2 < b) (hd : 2 < d) (he : R a b = R c d)
    (hp : p.Prime) (hp2 : 2 < p) (hpa : p ∣ a) (hpc : ¬ p ∣ c) :
    padicValNat p a + padicValNat p (c - 1) =
      padicValNat p (c ^ (p - 1) - 1) + padicValNat p (d - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [split_R a (by omega : 0 < b), split_R c (by omega : 0 < d)] at he
  have he' := Nat.add_right_cancel he
  have hr : p ∣ R c (d - 1) := by
    apply (hp.dvd_mul.mp (show p ∣ c * R c (d - 1) from ?_)).resolve_left hpc
    rw [← he']
    exact dvd_mul_of_dvd_left hpa _
  have hv := congrArg (padicValNat p) he'
  rw [padicValNat.mul (by omega : a ≠ 0) (R_ne_zero a (by omega : 0 < b - 1)),
    padicValNat.mul (by omega : c ≠ 0) (R_ne_zero c (by omega : 0 < d - 1)),
    padicValNat.eq_zero_of_not_dvd (prime_not_both hp (by omega : 0 < b - 1) hpa),
    padicValNat.eq_zero_of_not_dvd hpc, zero_add, add_zero] at hv
  rw [hv]
  exact repunit_val hp hp2 hc (by omega) hr

private lemma criterion {m k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : m ≠ 0)
    (hv : padicValNat p m + padicValNat p (2 - 1) =
      padicValNat p (2 ^ (p - 1) - 1) + padicValNat p k) :
    Wieferich p ↔ p ^ (padicValNat p k + 2) ∣ m := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (2 : ℕ) ^ (p - 1) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) (by omega))
  rw [Wieferich, and_iff_right hp, padicValNat_dvd_iff_le hne, padicValNat_dvd_iff_le hm]
  rw [padicValNat.eq_zero_of_not_dvd (show ¬ p ∣ 2 - 1 from hp.not_dvd_one)] at hv
  omega

end GoormaghtighProof

open GoormaghtighProof

theorem OMA.solution : type_of% @OMA.S_mo_420327_c2.main := by
  rintro a b c d ⟨hac, hc, hb, hd, he⟩ p hp hp2
  have ha : 1 < a := by omega
  have hbase := base_val ha hc hb hd he hp hp2
  refine ⟨hbase, ?_, ?_⟩
  · intro hr
    have h₁ := repunit_val hp hp2 ha (by omega : 0 < b) hr
    have h₂ := repunit_val hp hp2 hc (by omega : 0 < d) (he ▸ hr : p ∣ R c d)
    rw [he] at h₁
    omega
  · intro h
    subst c
    constructor
    · intro hpa
      exact criterion hp hp2 (by omega) (hbase hpa (Nat.not_dvd_of_pos_of_lt (by decide) hp2))
    · intro hr
      rw [he] at hr ⊢
      exact criterion hp hp2 (R_ne_zero 2 (by omega)) (repunit_val hp hp2 hc (by omega) hr)
