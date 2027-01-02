import OMAReductions.R_Erdos672_erdos_672_variants_oblath_R1

-- Step Erdos672.erdos_672.variants.oblath.R1.H2: hypothesis H2 of reduction Erdos672.erdos_672.variants.oblath.R1
-- Credit: @aqron7

/-! Lemma L (Euler): if `gcd(s, 3t) = 1`, `s + t` is odd and `s ^ 2 + 3 t ^ 2` is a cube, then
`s + t √-3 = (u + v √-3) ^ 3` for integers `u, v`. Proved in the Eisenstein integers. -/

namespace OMA672

open NumberField IsCyclotomicExtension.Rat.Three

/-- The third cyclotomic field. -/
abbrev K3 := CyclotomicField 3 ℚ

instance : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

instance : IsPrincipalIdealRing (𝓞 K3) := IsCyclotomicExtension.Rat.three_pid K3

lemma hζ3 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K3) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K3

/-- The Eisenstein unit `ω`. -/
noncomputable abbrev ω : 𝓞 K3 := hζ3.toInteger

lemma ω_sq : ω ^ 2 = -ω - 1 := eta_sq hζ3

lemma ω_cube : ω ^ 3 = 1 := hζ3.toInteger_cube_eq_one

/-- Integer coordinates in the basis `1, ω` are unique. -/
lemma coord_zero {a b : ℤ} (h : (a : 𝓞 K3) + b * ω = 0) : a = 0 ∧ b = 0 := by
  have hz := Int.cast_eq_zero.1 (show ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = 0 by
    push_cast
    linear_combination ((a : 𝓞 K3) + b * ω ^ 2) * h + (-(b : 𝓞 K3) ^ 2 * ω - a * b + b ^ 2) * ω_sq)
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

lemma coord_eq (a b c d : ℤ) (h : (a : 𝓞 K3) + b * ω = c + d * ω) : a = c ∧ b = d := by
  have := coord_zero (a := a - c) (b := b - d) (by push_cast; linear_combination h)
  omega

/-- Every element of `𝓞 K3` has integer coordinates. -/
lemma exists_coord (x : 𝓞 K3) : ∃ a b : ℤ, x = a + b * ω := by
  obtain ⟨f, hf, rfl⟩ := hζ3.integralPowerBasis.exists_eq_aeval x
  rw [hζ3.integralPowerBasis_dim, show Nat.totient 3 = 2 by decide, Nat.lt_succ_iff] at hf
  obtain ⟨b, a, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hf
  exact ⟨a, b, by simp [add_comm]⟩

/-- `√-3 = 1 + 2 ω`. -/
noncomputable abbrev r3 : 𝓞 K3 := 1 + 2 * ω

lemma r3_sq : r3 ^ 2 = -3 := by
  linear_combination 4 * ω_sq

/-- The cube of any element is the cube of one with even `ω`-coordinate. -/
lemma cube_coord (g : 𝓞 K3) : ∃ u v : ℤ, g ^ 3 = (u + v * r3) ^ 3 := by
  obtain ⟨c, d, hcd⟩ := exists_coord g
  have key (k : ℕ) (u v : ℤ) (h : ω ^ k * g = u + v * r3) : ∃ u v : ℤ, g ^ 3 = (u + v * r3) ^ 3 :=
    ⟨u, v, by rw [← h, mul_pow, pow_right_comm, ω_cube, one_pow, one_mul]⟩
  obtain ⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩ : Even d ∨ Even (c - d) ∨ Even c := by
    simp [Int.even_sub]; tauto
  · exact key 0 (c - v) v (by rw [hcd, h]; push_cast; ring)
  · obtain rfl : c = v + v + d := by omega
    exact key 1 (-d - v) v (by rw [hcd]; push_cast; linear_combination (d : 𝓞 K3) * ω_sq)
  · exact key 2 (d - v) (-v) (by
      rw [hcd, h]; push_cast
      linear_combination 2 * (v : 𝓞 K3) * ω_sq + (d : 𝓞 K3) * ω_cube)

lemma rot {s t P Q : ℤ} {k : ℕ} (hk : k < 3) (hpar : Odd (s + t))
    (h : ω ^ k * (P + Q * r3) = s + t * r3) : s = P ∧ t = Q := by
  rw [Int.odd_iff] at hpar
  interval_cases k
  · have := coord_eq (s + t) (2 * t) (P + Q) (2 * Q) (by push_cast; linear_combination -h)
    omega
  · have := coord_eq (s + t) (2 * t) (-2 * Q) (P - Q) (by
      push_cast; linear_combination -h + 2 * (Q : 𝓞 K3) * ω_sq)
    omega
  · have := coord_eq (s + t) (2 * t) (Q - P) (-(P + Q)) (by
      push_cast; linear_combination -h + ((P : 𝓞 K3) + Q) * ω_sq + 2 * (Q : 𝓞 K3) * ω_cube)
    omega

lemma cz {x y w : ℤ} (h : IsCoprime x y) (z : ℤ) (e : w = y + x * z) : IsCoprime x w :=
  e ▸ h.add_mul_left_right z

lemma cop {s t : ℤ} (h : IsCoprime s (3 * t)) : IsCoprime s (s ^ 2 + 3 * t ^ 2) :=
  cz (h.of_mul_right_left.mul_right (h.of_mul_right_right.pow_right (n := 2))) s (by ring)

theorem lemma_L {s t b : ℤ} (hc : IsCoprime s (3 * t)) (hpar : Odd (s + t))
    (hb : s ^ 2 + 3 * t ^ 2 = b ^ 3) :
    ∃ u v : ℤ, IsCoprime u v ∧ Odd (u + v) ∧ s = u ^ 3 - 9 * u * v ^ 2 ∧
      t = 3 * u ^ 2 * v - 3 * v ^ 3 := by
  have h := ((cop hc).symm.mul_right (Int.isCoprime_two_right.2
    (show Odd (s ^ 2 + 3 * t ^ 2) by
      simpa [parity_simps, show ¬Even (3 : ℤ) by decide] using hpar))).map (Int.castRingHom (𝓞 K3))
  have e : ((s ^ 2 + 3 * t ^ 2 : ℤ) : 𝓞 K3) = (s + t * r3) * (s - t * r3) := by
    push_cast; linear_combination (t : 𝓞 K3) ^ 2 * r3_sq
  have e' : ((s * 2 : ℤ) : 𝓞 K3) = (s - t * r3) + (s + t * r3) * 1 := by push_cast; ring
  rw [eq_intCast, eq_intCast, e, e'] at h
  obtain ⟨γ, u0, hu0⟩ := exists_associated_pow_of_mul_eq_pow'
    h.of_mul_left_left.of_add_mul_left_right (show _ = (b : 𝓞 K3) ^ 3 by rw [← e, hb, Int.cast_pow])
  have hu : ∃ k : Fin 3, (u0 : 𝓞 K3) = ω ^ (k : ℕ) ∨ (u0 : 𝓞 K3) = -ω ^ (k : ℕ) := by
    have h := Units.mem hζ3 u0
    fin_cases h <;> simp [Fin.exists_fin_succ]
  obtain ⟨k, g, hg⟩ : ∃ k : Fin 3, ∃ g : 𝓞 K3, ω ^ (k : ℕ) * g ^ 3 = s + t * r3 := by
    obtain ⟨k, h | h⟩ := hu
    · exact ⟨k, γ, by rw [← hu0, h, mul_comm]⟩
    · exact ⟨k, -γ, by rw [← hu0, h]; ring⟩
  obtain ⟨u, v, huv⟩ := cube_coord g
  rw [huv, show ((u : 𝓞 K3) + v * r3) ^ 3 = (u ^ 3 - 9 * u * v ^ 2 : ℤ) +
      (3 * u ^ 2 * v - 3 * v ^ 3 : ℤ) * r3 by
    push_cast
    linear_combination (3 * (u : 𝓞 K3) * v ^ 2 + (v : 𝓞 K3) ^ 3 * r3) * r3_sq] at hg
  obtain ⟨rfl, rfl⟩ := rot k.isLt hpar hg
  refine ⟨u, v, ?_, ?_, rfl, rfl⟩
  · have : IsCoprime (u * (u ^ 2 - 9 * v ^ 2)) (v * (9 * u ^ 2 - 9 * v ^ 2)) := by
      convert hc using 1 <;> ring
    exact this.of_mul_left_left.of_mul_right_left
  · simp [parity_simps] at hpar ⊢; tauto

/-- Euler: `x ^ 3 + y ^ 3 = 2 z ^ 3` forces `x = y` or `z = 0`. -/
theorem euler_cubes (x y z : ℤ) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) (hxy : x ≠ y) (hz : z ≠ 0) :
    False := by
  -- Step A: x and y coprime
  have hcop : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
    have hpp := Nat.prime_iff_prime_int.mp hp
    obtain ⟨z1, rfl⟩ : (p : ℤ) ∣ z := by
      rcases hpp.dvd_or_dvd (⟨p ^ 2 * (x1 ^ 3 + y1 ^ 3), by rw [← h]; ring⟩ :
        (p : ℤ) ∣ 2 * z ^ 3) with h2 | h2
      · obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (mod_cast h2)
        exact hpp.dvd_of_dvd_pow (show ((2 : ℕ) : ℤ) ∣ z ^ 3 by
          push_cast at h ⊢; ring_nf at h; omega)
      · exact hpp.dvd_of_dvd_pow h2
    have hz1 := right_ne_zero_of_mul hz
    have : z1.natAbs < (p * z1 : ℤ).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_left (Int.natAbs_pos.2 hz1) hp.one_lt
    exact euler_cubes x1 y1 z1 (mul_left_cancel₀ (pow_ne_zero 3 hpp.ne_zero)
      (by linear_combination h)) (fun e => hxy (by rw [e])) hz1
  -- Step B: x, y odd; write x = s + t, y = s - t
  have h2 : Even (x ^ 3 + y ^ 3) := ⟨z ^ 3, by omega⟩
  obtain ⟨s, hs⟩ : Even (x + y) := by simpa [Int.even_add, Int.even_pow] using h2
  obtain ⟨t, rfl⟩ : ∃ t, x = s + t := ⟨x - s, by ring⟩
  obtain rfl : y = s - t := by omega
  have hpar : Odd (s + t) := Int.not_even_iff_odd.1 fun hx =>
    Int.prime_two.not_isUnit (hcop.isUnit_of_dvd' hx.two_dvd (by have := hx.two_dvd; omega))
  have ht0 : t ≠ 0 := by omega
  have heq : s * (s ^ 2 + 3 * t ^ 2) = z ^ 3 := by grind
  have hs0 : s ≠ 0 := fun e => hz ((pow_eq_zero_iff three_ne_zero).1 (by rw [← heq, e, zero_mul]))
  have hst : IsCoprime s t := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a + b, a - b, by rw [← hab]; ring⟩
  obtain ⟨c, a, w, hc, ha, hw, hac, hc0, hcs⟩ : ∃ c a w : ℤ, IsCoprime c a ∧ Odd a ∧
      c * (a * (2 * c - a)) = w ^ 3 ∧ a ≠ c ∧ c ≠ 0 ∧ c ∣ s := by
    by_cases h3s : (3 : ℤ) ∣ s
    · -- Case 2: 3 ∣ s
      obtain ⟨s', rfl⟩ := h3s
      have h3t : IsCoprime 3 t := hst.of_mul_left_left
      have hs't : IsCoprime s' t := hst.of_mul_left_right
      obtain ⟨w, rfl⟩ : (3 : ℤ) ∣ z := Int.prime_three.dvd_of_dvd_pow (n := 3)
        ⟨s' * ((3 * s') ^ 2 + 3 * t ^ 2), by rw [← heq]; ring⟩
      obtain ⟨s'', rfl⟩ : (3 : ℤ) ∣ s' :=
        ((h3t.pow_right (n := 2)).add_mul_left_right (s' ^ 2)).dvd_of_dvd_mul_right ⟨w ^ 3, by grind⟩
      have hM : IsCoprime s'' (t ^ 2 + 3 * (3 * s'') ^ 2) :=
        cz (hs't.of_mul_left_right.pow_right (n := 2)) (27 * s'') (by ring)
      obtain ⟨⟨c, hc⟩, b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd hM (by decide : Odd 3)
        (show _ = w ^ 3 by grind)
      obtain ⟨u, v, huv, hodd, rfl, hv⟩ := lemma_L (h3t.symm.mul_right hs't.symm)
        (by rw [Int.odd_iff] at hpar ⊢; omega) hb
      refine ⟨v, u + v, -c, cz huv.symm 1 (by ring), hodd, by grind,
        fun _ => ht0 (by simp [show u = 0 by omega]), ?_, 9 * (u ^ 2 - v ^ 2),
        by linear_combination 3 * hv⟩
      rintro rfl; simp at hv; omega
    · -- Case 1: 3 ∤ s
      have h3 : IsCoprime s 3 := ((Prime.coprime_iff_not_dvd Int.prime_three).2 h3s).symm
      have hL := h3.mul_right hst
      obtain ⟨⟨a, ha⟩, b, hb⟩ :=
        Int.eq_pow_of_mul_eq_pow_odd (cop hL) (by decide : Odd 3) heq
      obtain ⟨u, v, huv, hodd, rfl, rfl⟩ := lemma_L hL hpar hb
      have hu3 : IsCoprime u 3 :=
        (show IsCoprime (u * (u ^ 2 - 9 * v ^ 2)) 3 by convert h3 using 1; ring).of_mul_left_left
      refine ⟨u, u - 3 * v, a, ?_, by rw [Int.odd_iff] at hodd ⊢; omega, by rw [← ha]; ring,
        fun _ => ht0 (by simp [show v = 0 by omega]), fun e => hs0 (by simp [e]),
        u ^ 2 - 9 * v ^ 2, by ring⟩
      exact cz (hu3.mul_right huv).neg_right 1 (by ring)
  have h1 : IsCoprime c (2 * c - a) := cz hc.neg_right 2 (by ring)
  have h2 : IsCoprime a (2 * c - a) :=
    cz ((Int.isCoprime_two_right.2 ha).mul_right hc.symm) (-1) (by ring)
  obtain ⟨⟨α, hα⟩, q, hq⟩ :=
    Int.eq_pow_of_mul_eq_pow_odd (hc.mul_right h1) (by decide : Odd 3) hw
  obtain ⟨⟨β, hβ⟩, γ, hγ⟩ := Int.eq_pow_of_mul_eq_pow_odd h2 (by decide : Odd 3) hq
  have : α.natAbs < z.natAbs := by
    rw [← Nat.pow_lt_pow_iff_left three_ne_zero, ← Int.natAbs_pow, ← hα]
    refine (Int.natAbs_le_of_dvd_ne_zero hcs hs0).trans_lt ?_
    rw [← Int.natAbs_pow, ← heq, Int.natAbs_mul]
    have : 0 < t ^ 2 := by positivity
    have : 1 < s ^ 2 + 3 * t ^ 2 := by nlinarith [sq_nonneg s]
    exact lt_mul_right (Int.natAbs_pos.2 hs0) (by omega)
  exact euler_cubes β γ α (by rw [← hα, ← hβ, ← hγ]; ring) (by rintro rfl; omega)
    (by rintro rfl; exact hc0 (by simpa using hα))
termination_by z.natAbs

theorem ap3_ne_cube {n d q : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hnd : n.gcd d = 1) : n * ((n + d) * (n + 2 * d)) ≠ q ^ 3 := by
  intro hq
  replace hq : ((n : ℤ) + d) * (n * (n + 2 * d)) = q ^ 3 := by
    rw [mul_left_comm]; exact_mod_cast hq
  have h3 : Odd 3 := by decide
  have hc : IsCoprime (n : ℤ) d := Nat.isCoprime_iff_coprime.2 hnd
  have c1 : IsCoprime ((n : ℤ) + d) n := (cz hc 1 (by ring)).symm
  have c2 : IsCoprime ((n : ℤ) + d) (n + 2 * d) := cz (cz hc.symm 1 (by ring)).symm 1 (by ring)
  obtain ⟨⟨b, hb⟩, m, hm⟩ := Int.eq_pow_of_mul_eq_pow_odd (c1.mul_right c2) h3 hq
  have hb0 : 0 < b := h3.pow_pos_iff.1 (by omega)
  rcases Int.even_or_odd (n : ℤ) with ⟨A, hA⟩ | hodd
  · obtain ⟨k, rfl⟩ : 2 ∣ m := Int.prime_two.dvd_of_dvd_pow (n := 3)
      ⟨2 * (A * (A + d)), by rw [← hm, hA]; ring⟩
    have hk : A * (A + d) = 2 * k ^ 3 := by rw [hA] at hm; grind
    have hA' : IsCoprime A (A + d) :=
      cz (hc.of_isCoprime_of_dvd_left (x := A) ⟨2, by omega⟩) 1 (by ring)
    have key (E O : ℤ) (h1 : IsCoprime (2 * E) O) (h2 : E * O = k ^ 3) (h4 : 2 * E + O = b ^ 3)
        (hE : 0 < E) (hO : 0 < O) : False := by
      obtain ⟨⟨u, hu⟩, w, hw⟩ := Int.eq_pow_of_mul_eq_pow_odd h1.of_mul_left_right h3 h2
      have : 0 < w := h3.pow_pos_iff.1 (hw ▸ hO)
      exact euler_cubes b (-w) u (by rw [h3.neg_pow, ← h4, hu, hw]; ring) (by omega)
        (by rintro rfl; simp [hu] at hE)
    obtain ⟨E, hE⟩ | ⟨E, hE⟩ := Int.even_mul.1 (⟨k ^ 3, by omega⟩ : Even (A * (A + d)))
    · exact key E (A + d) (by convert hA' using 1; omega) (by grind) (by omega) (by omega)
        (by omega)
    · exact key E A (by convert hA'.symm using 1; omega) (by grind) (by omega) (by omega)
        (by omega)
  · have c3 : IsCoprime (n : ℤ) (n + 2 * d) :=
      cz ((Int.isCoprime_two_right.2 hodd).mul_right hc) 1 (by ring)
    obtain ⟨⟨a, ha⟩, c, hc'⟩ := Int.eq_pow_of_mul_eq_pow_odd c3 h3 hm
    exact euler_cubes a c b (by rw [← ha, ← hc', ← hb]; ring) (by rintro rfl; omega) hb0.ne'

end OMA672

theorem OMA.solution : OMA.R_Erdos672_erdos_672_variants_oblath_R1.H2 := by
  intro s hs n hn d hd hnd hap q hq
  have : s = (Finset.range 3).image (n + · * d) := Finset.coe_injective (by
    rw [hap.2]; ext; simp)
  rw [this, Finset.prod_image fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)] at hq
  exact OMA672.ap3_ne_cube hn hd hnd (by simpa [Finset.prod_range_succ, mul_assoc] using hq)
