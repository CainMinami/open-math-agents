import OMAStatements.S_mo_223156_c2

open OMA.S_mo_223156_c2

namespace MixedPowers

private theorem power_residue {k : ℕ} (hk : 3 < k) (he : Even k) (x : ℤ) :
    x ^ k ≡ 0 [ZMOD 8] ∨ x ^ k ≡ 1 [ZMOD 8] := by
  obtain ⟨m, hm⟩ := he
  have hsq : x ^ 2 ≡ 0 [ZMOD 8] ∨ x ^ 2 ≡ 1 [ZMOD 8] ∨ x ^ 2 ≡ 4 [ZMOD 8] := by
    have hx : x ≡ x % 8 [ZMOD 8] := by simp [Int.ModEq]
    have hh := hx.pow 2
    have hl : 0 ≤ x % 8 := by omega
    have hu : x % 8 < 8 := by omega
    interval_cases x % 8 <;> norm_num [Int.ModEq] at hh ⊢ <;> omega
  rw [show k = 2 * (2 + (m - 2)) by omega, pow_mul, pow_add]
  rcases hsq with h | h | h
  · left
    simpa using (h.pow 2).mul (Int.ModEq.refl ((x ^ 2) ^ (m - 2)))
  · right
    simpa using (h.pow 2).mul (h.pow (m - 2))
  · left
    have hz : (x ^ 2) ^ 2 ≡ 0 [ZMOD 8] := (h.pow 2).trans (by decide)
    simpa using hz.mul (Int.ModEq.refl ((x ^ 2) ^ (m - 2)))

private theorem signed_residue {k : ℕ} (hk : 3 < k) (he : Even k)
    (x a : ℤ) (ha : a = 1 ∨ a = -1) :
    ∃ r : ℤ, -1 ≤ r ∧ r ≤ 1 ∧ a * x ^ k ≡ r [ZMOD 8] ∧
      (r = 1 → a = 1 ∧ x ^ k ≡ 1 [ZMOD 8]) := by
  rcases power_residue hk he x with h | h
  · exact ⟨0, by decide, by decide, by simpa using (Int.ModEq.refl a).mul h, by simp⟩
  · exact ⟨a, by omega, by omega, by simpa using (Int.ModEq.refl a).mul h,
      fun e => ⟨e, h⟩⟩

/- 模 8 余 3 迫使三个带符号的剩余数全为 1，所以没有抵消。 -/
private theorem unsigned {k n : ℕ} (hk : 3 < k) (he : Even k)
    (hn : (n : ℤ) ≡ 3 [ZMOD 8]) (hs : (n : ℤ) ∈ S k) :
    ∃ x y z : ℕ, n = x ^ k + y ^ k + z ^ k ∧
      (x : ℤ) ^ k ≡ 1 [ZMOD 8] ∧ (y : ℤ) ^ k ≡ 1 [ZMOD 8] ∧
      (z : ℤ) ^ k ≡ 1 [ZMOD 8] := by
  obtain ⟨x, y, z, a, b, c, ha, hb, hc, eq⟩ := hs
  obtain ⟨r, hr, hr', hx, hxa⟩ := signed_residue hk he x a ha
  obtain ⟨s, hs, hs', hy, hyb⟩ := signed_residue hk he y b hb
  obtain ⟨t, ht, ht', hz, hzc⟩ := signed_residue hk he z c hc
  rw [eq] at hn
  have hsum := hn.symm.trans ((hx.add hy).add hz)
  change 3 % (8 : ℤ) = (r + s + t) % 8 at hsum
  obtain ⟨rfl, hx'⟩ := hxa (by omega)
  obtain ⟨rfl, hy'⟩ := hyb (by omega)
  obtain ⟨rfl, hz'⟩ := hzc (by omega)
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_, ?_⟩
  · apply (Nat.cast_injective (R := ℤ))
    simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, he.pow_abs, one_mul] using eq
  · simpa only [Int.natCast_natAbs, he.pow_abs] using And.intro hx' (And.intro hy' hz')

private theorem small_power {x k : ℕ} (hk : 3 < k)
    (h : x ^ k ≤ 27) (hr : (x : ℤ) ^ k ≡ 1 [ZMOD 8]) : x ^ k = 1 := by
  have hlt : x < 3 := by
    by_contra! hge
    have h' := (Nat.pow_le_pow_left hge k).trans h
    have h'' := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ k by omega)).trans h'
    norm_num at h''
  have hd : (x : ℤ) ^ k ≡ 1 [ZMOD 2] := hr.of_dvd (by decide)
  have hne : ¬(x : ℤ) ≡ 0 [ZMOD 2] := by
    intro h0
    have hf := (h0.pow k).symm.trans hd
    rw [zero_pow (by omega : k ≠ 0)] at hf
    exact (by decide : ¬(0 : ℤ) ≡ 1 [ZMOD 2]) hf
  change ¬ (x : ℤ) % 2 = 0 % 2 at hne
  rw [show x = 1 by omega, one_pow]

private theorem example27 (k : ℕ) (hk : 3 < k) (he : Even k) : (27 : ℤ) ∉ S k := by
  intro h
  obtain ⟨x, y, z, eq, hx, hy, hz⟩ := unsigned (n := 27) hk he (by decide) h
  rw [small_power hk (by omega) hx, small_power hk (by omega) hy,
    small_power hk (by omega) hz] at eq
  omega

/- 对于 3 < n < N^8，三个底数均小于 N^2。至少一个底数大于等于 2，
因此 2^k < N^8，进而 k < 8N。把指数也计入，至多有 8N^7 种选择。 -/
private abbrev Code (N : ℕ) :=
  Fin (8 * N) × Fin (N ^ 2) × Fin (N ^ 2) × Fin (N ^ 2)

private def value {N : ℕ} (u : Code N) : ℕ :=
  u.2.1.val ^ u.1.val + u.2.2.1.val ^ u.1.val + u.2.2.2.val ^ u.1.val

private theorem encode {N n k : ℕ} (hN : 0 < N) (hl : 3 < n) (hu : n < N ^ 8)
    (hr : (n : ℤ) ≡ 3 [ZMOD 8]) (hk : 3 < k) (he : Even k) (h : (n : ℤ) ∈ S k) :
    ∃ u : Code N, value u = n := by
  obtain ⟨x, y, z, eq, _⟩ := unsigned hk he hr h
  have bound (a : ℕ) (ha : a ^ k ≤ n) : a < N ^ 2 := by
    by_contra! hge
    have hb : N ^ 8 ≤ n := calc
      N ^ 8 = (N ^ 2) ^ 4 := by ring
      _ ≤ (N ^ 2) ^ k := Nat.pow_le_pow_right (by positivity) hk
      _ ≤ a ^ k := Nat.pow_le_pow_left hge k
      _ ≤ n := ha
    omega
  have htwo : 2 ^ k ≤ n := by
    by_contra! hsmall
    have tiny (a : ℕ) (ha : a ^ k ≤ n) : a ^ k ≤ 1 := by
      have h1 : a ≤ 1 := by
        by_contra! hge
        exact hsmall.not_ge ((Nat.pow_le_pow_left hge k).trans ha)
      simpa using Nat.pow_le_pow_left h1 k
    have := tiny x (by omega)
    have := tiny y (by omega)
    have := tiny z (by omega)
    omega
  have hk' : k < 8 * N := by
    by_contra! hge
    have hb : N ^ 8 < 2 ^ k := calc
      N ^ 8 < (2 ^ N) ^ 8 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
      _ = 2 ^ (8 * N) := by rw [← pow_mul, Nat.mul_comm N]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    omega
  exact ⟨(⟨k, hk'⟩, ⟨x, bound x (by omega)⟩, ⟨y, bound y (by omega)⟩,
    ⟨z, bound z (by omega)⟩), eq.symm⟩

private theorem hole {N : ℕ} (hN : 0 < N) (f : Fin (8 * N ^ 7 + 1) → ℕ)
    (hi : Function.Injective f) (hl : ∀ i, 3 < f i) (hu : ∀ i, f i < N ^ 8)
    (hr : ∀ i, (f i : ℤ) ≡ 3 [ZMOD 8]) :
    ∃ i, ∀ k : ℕ, 3 < k → Even k → (f i : ℤ) ∉ S k := by
  by_contra! hall
  have codes (i) : ∃ u : Code N, value u = f i := by
    obtain ⟨k, hk, he, hs⟩ := hall i
    exact encode hN (hl i) (hu i) (hr i) hk he hs
  choose g hg using codes
  have inj : Function.Injective g := by
    intro i j hij
    apply hi
    rw [← hg i, ← hg j, hij]
  have hc := Fintype.card_le_of_injective g inj
  simp only [Code, Fintype.card_prod, Fintype.card_fin] at hc
  ring_nf at hc
  omega

private theorem passes {n : ℤ} (h : n ≡ 3 [ZMOD 6552]) : Passes4 n ∧ Passes6 n := by
  have h7 := h.of_dvd (by decide : (7 : ℤ) ∣ 6552)
  have h8 := h.of_dvd (by decide : (8 : ℤ) ∣ 6552)
  have h9 := h.of_dvd (by decide : (9 : ℤ) ∣ 6552)
  have h13 := h.of_dvd (by decide : (13 : ℤ) ∣ 6552)
  unfold Int.ModEq at h7 h8 h9 h13
  unfold Passes4 Passes6
  rw [h7, h8, h9, h13]
  decide

private theorem three (k : ℕ) : (3 : ℤ) ∈ S k := by
  refine ⟨1, 1, 1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
  norm_num

end MixedPowers

open MixedPowers

theorem OMA.solution : type_of% @OMA.S_mo_223156_c2.main := by
  constructor
  · exact ⟨by unfold Passes4; decide, by unfold Passes6; decide, example27⟩
  intro M hM B
  let D := 6552 * M
  let A := 3 + D * (B + 1)
  let N := A + D * 8 + 1
  have hD : 0 < D := by unfold D; positivity
  have hA : 3 < A ∧ B < A := by
    have := Nat.le_mul_of_pos_left (B + 1) hD
    unfold A
    omega
  have hN : 0 < N := by unfold N; omega
  let f : Fin (8 * N ^ 7 + 1) → ℕ := fun i => A + D * i.val
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel e))
  have hl (i) : 3 < f i := hA.1.trans_le (Nat.le_add_right _ _)
  have hu (i) : f i < N ^ 8 := by
    have hn : 0 < N ^ 7 := by positivity
    have hi' : i.val ≤ 8 * N ^ 7 := Nat.le_of_lt_succ i.isLt
    calc
      f i ≤ A * N ^ 7 + D * (8 * N ^ 7) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right A hn) (Nat.mul_le_mul_left D hi')
      _ = (A + D * 8) * N ^ 7 := by ring
      _ < N * N ^ 7 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn
      _ = N ^ 8 := by ring
  have hm (i) : (f i : ℤ) ≡ 3 [ZMOD (D : ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine ⟨(B : ℤ) + 1 + i.val, ?_⟩
    simp only [f, A, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  have h6552 (i) : (f i : ℤ) ≡ 3 [ZMOD 6552] := by
    apply (hm i).of_dvd
    exact ⟨(M : ℤ), by simp [D]⟩
  obtain ⟨i, hmiss⟩ := hole hN f hi hl hu
    (fun i => (h6552 i).of_dvd (by decide : (8 : ℤ) ∣ 6552))
  obtain ⟨h4, h6⟩ := passes (h6552 i)
  refine ⟨f i, ?_, ?_, h4, h6, fun k hk he => ⟨three k, hmiss k hk he⟩⟩
  · exact_mod_cast (show B < f i from hA.2.trans_le (Nat.le_add_right _ _))
  · apply (hm i).of_dvd
    exact ⟨6552, by simp [D, mul_comm]⟩
