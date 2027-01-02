import OMAStatements.S_oeis_a217448_c2

namespace OMA.S_oeis_a217448_c2

private theorem expand_shift (n k : ℕ) :
    1 + (n + k) ^ 2 = (1 + n ^ 2) + k * (k + 2 * n) := by ring

private theorem least_exists (n : ℕ) (hn : 0 < n) :
    ∃ k, IsLeast (shifts n) k := by
  classical
  let p := Nat.minFac (1 + n ^ 2)
  let k := p.factorial
  let q := Nat.minFac (1 + (n + k) ^ 2)
  have hperiod (d : ℕ) (hd : 0 < d) (hle : d ≤ p) :
      d ∣ 1 + (n + k) ^ 2 ↔ d ∣ 1 + n ^ 2 := by
    rw [expand_shift]
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hd hle) _)).symm
  have hp : Nat.Prime p := Nat.minFac_prime (by
    have : 0 < n ^ 2 := by positivity
    omega)
  have hq : Nat.Prime q := Nat.minFac_prime (by
    have : 0 < (n + k) ^ 2 := by positivity
    omega)
  have hqp : q ≤ p :=
    Nat.minFac_le_of_dvd hp.two_le ((hperiod p hp.pos le_rfl).mpr (Nat.minFac_dvd _))
  have hpq : p ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le ((hperiod q hq.pos hqp).mp (Nat.minFac_dvd _))
  have hex : ∃ j, j ∈ shifts n := ⟨k, Nat.factorial_pos _, le_antisymm hpq hqp⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩

/-- 若原数本身是素数 p，任何可行位移都落在模 p 的两类剩余中。 -/
private theorem candidates {n k p : ℕ} (hp : Nat.Prime p) (he : 1 + n ^ 2 = p)
    (hk : k ∈ shifts n) :
    (p ∣ k ∨ p ∣ k + 2 * n) ∧ Nat.minFac (1 + (n + k) ^ 2) = p := by
  have h := hk.2.symm
  rw [he, hp.minFac_eq] at h
  have hd := Nat.minFac_dvd (1 + (n + k) ^ 2)
  rw [h, expand_shift, he] at hd
  exact ⟨hp.dvd_mul.mp ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd), h⟩

private theorem product_min {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hle : p ≤ r) : Nat.minFac (p * r) = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)) ?_
  have hne : p * r ≠ 1 := by
    have := hp.one_lt
    have := hr.one_lt
    nlinarith
  apply (Nat.le_minFac.mpr ?_).resolve_left hne
  intro d hd hdvd
  rcases hd.dvd_mul.mp hdvd with h | h
  · exact le_of_eq ((hp.eq_one_or_self_of_dvd d h).resolve_left hd.ne_one).symm
  · exact hle.trans_eq ((hr.eq_one_or_self_of_dvd d h).resolve_left hd.ne_one).symm

private theorem at_ten : IsLeast (shifts 10) 404 := by
  have hp : Nat.Prime 101 := by norm_num
  constructor
  · refine ⟨by decide, ?_⟩
    change Nat.minFac 101 = Nat.minFac (101 * 1697)
    exact hp.minFac_eq.trans (product_min hp (by norm_num) (by decide)).symm
  intro k hk
  have hkpos : 0 < k := hk.1
  by_contra! hlt
  obtain ⟨hdiv, he⟩ := candidates hp (by rfl) hk
  rcases hdiv with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hj₁ : 1 ≤ j := by omega
    have hj₂ : j ≤ 3 := by omega
    rw [hj] at he
    interval_cases j <;> norm_num at he
  · have hj₁ : 1 ≤ j := by omega
    have hj₂ : j ≤ 4 := by omega
    rw [show k = 101 * j - 20 by omega] at he
    interval_cases j <;> norm_num at he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem at_one_seventy : IsLeast (shifts 170) 404274 := by
  have hp : Nat.Prime 28901 := by norm_num
  constructor
  · refine ⟨by decide, ?_⟩
    change Nat.minFac 28901 = Nat.minFac (28901 * 5659837)
    exact hp.minFac_eq.trans (product_min hp (by norm_num) (by decide)).symm
  intro k hk
  have hkpos : 0 < k := hk.1
  by_contra! hlt
  obtain ⟨hdiv, he⟩ := candidates hp (by rfl) hk
  rcases hdiv with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hj₁ : 1 ≤ j := by omega
    have hj₂ : j ≤ 13 := by omega
    rw [hj] at he
    interval_cases j <;> norm_num at he
  · have hj₁ : 1 ≤ j := by omega
    have hj₂ : j ≤ 13 := by omega
    rw [show k = 28901 * j - 340 by omega] at he
    interval_cases j <;> norm_num at he

end OMA.S_oeis_a217448_c2

open OMA.S_oeis_a217448_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a217448_c2.main := by
  choose a ha using fun n : ℕ+ => least_exists n n.property
  exact ⟨a, ha, (ha 10).unique at_ten, (ha 170).unique at_one_seventy⟩
