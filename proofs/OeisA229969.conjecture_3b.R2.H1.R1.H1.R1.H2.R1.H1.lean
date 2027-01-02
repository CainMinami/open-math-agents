import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H2_R1

-- Multiples of 3 from 306 through 606, each with a stored prime pair (2y+1, 2z+1).

namespace OMA.A229969hi

/-- Trial division. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && ((List.range n).all fun d => Nat.blt d 2 || n % d != 0)

lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h1, fun m hm hms hd => ?_⟩
  have hmsq : m * m ≤ n := Nat.le_sqrt.mp hms
  have hmn : m < n := by
    have : m * 1 < m * m := Nat.mul_lt_mul_of_pos_left (by omega : 1 < m) (by omega : 0 < m)
    omega
  have hdiv := List.all_eq_true.mp h2 m (List.mem_range.2 hmn)
  simp only [Bool.or_eq_true, Nat.blt_eq, bne_iff_ne] at hdiv
  rcases hdiv with hlt | hnd
  · omega
  · exact hnd (Nat.mod_eq_zero_of_dvd hd)

/-- Row `n / 3 - 102` packs `(x, y, z, B)` in base 512, with `2xyz + 1 < B ^ 3`. -/
def W : List ℕ := [
  1555825665, 2360348673, 1557398529, 2228227073, 1558971393, 2095843841, 1828718081, 2231372801,
  1830290945, 1562903553, 2099776001, 2502430721, 1833436673, 1834223105, 1701053441, 3040877569,
  2506362881, 1703412737, 2240285185, 3444845057, 1705772033, 2242644481, 2511081473, 1976305153,
  1708917761, 1709704193, 1978664449, 1711277057, 2248149505, 2382892033, 2785546753, 2250508801,
  1983383041, 2386037761, 1716782081, 2253654529, 1986528769, 1719141377, 2390231553, 2926319105,
  2525760513, 3195542529, 1723073537, 3598198785, 4798834177, 1859650561, 1994393089, 1995179521,
  2799964161, 3068401153, 3336838145, 1998325249, 2535197697, 2402028033, 4407969793, 1867514881,
  2404387329, 2137261569, 2138048001, 2540702721, 1871447041, 2140407297, 2141193729, 2678066177,
  2678852609, 1875379201, 2814119937, 1876952065, 2145912321, 1878524929, 2549615105, 2952269825,
  4022873601, 3489143809, 3890752001, 3891538433, 4026019329, 4427627521, 4294457857, 4696066049,
  4696852481, 4831071745, 5364281345, 4965554177, 5232944641, 5233992705, 5367950337, 5368213505,
  5501386241, 6298845185, 5636653569, 5770872833, 6433067521, 5904047105, 6038266369, 6171962369,
  6304611841, 6173535233, 6307492865, 7359520769, 6441713665
]

def d (n j : ℕ) : ℕ := W.getD (n / 3 - 102) 0 / 512 ^ j % 512

/-- No `k` with `2 ≤ k < B` divides `m`. -/
def nd (m B : ℕ) : Bool :=
  (List.range B).all fun k => Nat.blt k 2 || m % k != 0

lemma mf {m B : ℕ} (hm : 1 < m) (h : nd m B = true) : B ≤ m.minFac := by
  by_contra hlt
  have h2 := List.all_eq_true.mp h m.minFac (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, bne_iff_ne] at h2
  rcases h2 with h2 | h2
  · have := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
    omega
  · exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

/-- The Boolean form of the witness condition. -/
def cp (n x y z B : ℕ) : Bool :=
  (x == 1 || x == 2 || x == 3) && Nat.blt 0 y && Nat.ble y z && x + y + z == n &&
    pb (2 * y + 1) && pb (2 * z + 1) && Nat.blt 1 (2 * x * y * z + 1) &&
    Nat.blt (2 * x * y * z + 1) (B ^ 3) && nd (2 * x * y * z + 1) B

lemma cpP {n x y z B : ℕ} (h : cp n x y z B = true) :
    x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ (2 * y + 1).Prime ∧
      (2 * z + 1).Prime ∧ 2 * x * y * z + 1 < (2 * x * y * z + 1).minFac ^ 3 := by
  simp only [cp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hyz⟩, hs⟩, p1⟩, p2⟩, h1⟩, hlt⟩, hnd⟩ := h
  refine ⟨?_, hy, hyz, hs, L p1, L p2, lt_of_lt_of_le hlt (Nat.pow_le_pow_left (mf h1 hnd) 3)⟩
  rcases hx with (rfl | rfl) | rfl <;> decide

/-- `n` is not a multiple of 3, or the stored witness is valid. -/
def r (n : ℕ) : Bool :=
  n % 3 != 0 || cp n (d n 0) (d n 1) (d n 2) (d n 3)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma T0 : ((List.range 76).all fun k => r (304 + k)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma T1 : ((List.range 76).all fun k => r (380 + k)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma T2 : ((List.range 76).all fun k => r (456 + k)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma T3 : ((List.range 76).all fun k => r (532 + k)) = true := by
  decide +kernel

lemma T (n : ℕ) (h1 : 304 ≤ n) (h2 : n < 608) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.mp h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 380 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 456 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 532 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  exact key _ _ T3 (by omega) (by omega)

end OMA.A229969hi

open OMA.A229969hi in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hd
  have hr := T n (by omega) (by omega)
  unfold r at hr
  simp only [Bool.or_eq_true, bne_iff_ne] at hr
  rcases hr with h | h
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h
  · exact ⟨_, _, _, cpP h⟩
