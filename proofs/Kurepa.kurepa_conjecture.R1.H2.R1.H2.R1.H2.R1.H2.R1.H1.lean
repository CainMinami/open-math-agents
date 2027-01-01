import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-! Direct proof of the `Kurepa.kurepa_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` step: a packed modulus and one kernel gcd certificate verify the band `102003 ≤ p ≤ 204000` for primes `p ≡ 3 (mod 4)`. -/

namespace OMA.KurepaBand204

open Kurepa Finset

/- Every candidate divides one fixed modulus.  Repeated prime factors are harmless
   since the final certificate is a single gcd. -/

private def Covers (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x j : ℕ, j < n → x + 4 * j ∣ f x

private def prod4 (x : ℕ) : ℕ :=
  let u := Nat.mul x (Nat.add x 12)
  Nat.mul u (Nat.add u 32)

private theorem prod4_ok : Covers 4 prod4 := by
  intro x j hj
  change x + 4 * j ∣ x * (x + 12) * (x * (x + 12) + 32)
  interval_cases j
  · exact ⟨(x + 4) * (x + 8) * (x + 12), by ring⟩
  · exact ⟨x * (x + 8) * (x + 12), by ring⟩
  · exact ⟨x * (x + 4) * (x + 12), by ring⟩
  · exact ⟨x * (x + 4) * (x + 8), by ring⟩

private def appendProd (m : ℕ) (f g : ℕ → ℕ) (x : ℕ) : ℕ :=
  Nat.mul (f x) (g (Nat.add x (Nat.mul 4 m)))

private theorem appendProd_ok {m n : ℕ} {f g : ℕ → ℕ}
    (hf : Covers m f) (hg : Covers n g) : Covers (m + n) (appendProd m f g) := by
  intro x j hj
  change x + 4 * j ∣ f x * g (x + 4 * m)
  by_cases h : j < m
  · exact dvd_mul_of_dvd_left (hf x j h) _
  · have he : x + 4 * j = x + 4 * m + 4 * (j - m) := by omega
    rw [he]
    exact dvd_mul_of_dvd_right (hg (x + 4 * m) (j - m) (by omega)) _

private def prod8 := appendProd 4 prod4 prod4
private theorem prod8_ok : Covers 8 prod8 :=
  appendProd_ok prod4_ok prod4_ok

private def prod16 := appendProd 8 prod8 prod8
private theorem prod16_ok : Covers 16 prod16 :=
  appendProd_ok prod8_ok prod8_ok

private def prod32 := appendProd 16 prod16 prod16
private theorem prod32_ok : Covers 32 prod32 :=
  appendProd_ok prod16_ok prod16_ok

private def prod64 := appendProd 32 prod32 prod32
private theorem prod64_ok : Covers 64 prod64 :=
  appendProd_ok prod32_ok prod32_ok

private def prod128 := appendProd 64 prod64 prod64
private theorem prod128_ok : Covers 128 prod128 :=
  appendProd_ok prod64_ok prod64_ok

private def prod256 := appendProd 128 prod128 prod128
private theorem prod256_ok : Covers 256 prod256 :=
  appendProd_ok prod128_ok prod128_ok

private def prod512 := appendProd 256 prod256 prod256
private theorem prod512_ok : Covers 512 prod512 :=
  appendProd_ok prod256_ok prod256_ok

private def prod1024 := appendProd 512 prod512 prod512
private theorem prod1024_ok : Covers 1024 prod1024 :=
  appendProd_ok prod512_ok prod512_ok

private def prod2048 := appendProd 1024 prod1024 prod1024
private theorem prod2048_ok : Covers 2048 prod2048 :=
  appendProd_ok prod1024_ok prod1024_ok

private def prod4096 := appendProd 2048 prod2048 prod2048
private theorem prod4096_ok : Covers 4096 prod4096 :=
  appendProd_ok prod2048_ok prod2048_ok

private def prod8192 := appendProd 4096 prod4096 prod4096
private theorem prod8192_ok : Covers 8192 prod8192 :=
  appendProd_ok prod4096_ok prod4096_ok

private def prod16384 := appendProd 8192 prod8192 prod8192
private theorem prod16384_ok : Covers 16384 prod16384 :=
  appendProd_ok prod8192_ok prod8192_ok

private def prod12 := appendProd 8 prod8 prod4
private theorem prod12_ok : Covers 12 prod12 :=
  appendProd_ok prod8_ok prod4_ok

private def prod28 := appendProd 16 prod16 prod12
private theorem prod28_ok : Covers 28 prod28 :=
  appendProd_ok prod16_ok prod12_ok

private def prod156 := appendProd 128 prod128 prod28
private theorem prod156_ok : Covers 156 prod156 :=
  appendProd_ok prod128_ok prod28_ok

private def prod412 := appendProd 256 prod256 prod156
private theorem prod412_ok : Covers 412 prod412 :=
  appendProd_ok prod256_ok prod156_ok

private def prod924 := appendProd 512 prod512 prod412
private theorem prod924_ok : Covers 924 prod924 :=
  appendProd_ok prod512_ok prod412_ok

private def prod9116 := appendProd 8192 prod8192 prod924
private theorem prod9116_ok : Covers 9116 prod9116 :=
  appendProd_ok prod8192_ok prod924_ok

private def prod25500 := appendProd 16384 prod16384 prod9116
private theorem prod25500_ok : Covers 25500 prod25500 :=
  appendProd_ok prod16384_ok prod9116_ok

private def modulus : ℕ := prod25500 102003

private theorem divides_modulus {p : ℕ} (lo : 102000 < p) (hi : p ≤ 204000)
    (res : p % 4 = 3) : p ∣ modulus := by
  have he : 102003 + 4 * ((p - 102003) / 4) = p := by omega
  have hd := prod25500_ok 102003 ((p - 102003) / 4) (by omega)
  rw [he] at hd
  exact hd

/- A segment beginning at x = i + 1 represents the affine map t ↦ b + a*t.
   The multiplier a advances i! and the offset b contributes the next n terms
   in units of i!.  The fixed splits keep branching out of kernel evaluation. -/

private theorem sumStep (i : ℕ) :
    left_factorial (i + 1) = left_factorial i + i.factorial := by
  unfold left_factorial
  rw [Finset.sum_range_succ]

private structure Segment (n : ℕ) (f : ℕ → ℕ × ℕ) : Prop where
  fac_eq : ∀ i : ℕ, (i + n).factorial = i.factorial * (f (i + 1)).1
  sum_eq : ∀ i : ℕ,
    left_factorial (i + n) = left_factorial i + i.factorial * (f (i + 1)).2

private def seg4 (x : ℕ) : ℕ × ℕ :=
  let u := Nat.mul x (Nat.add x 3)
  (Nat.mul u (Nat.add u 2), Nat.mul (Nat.add x 1) (Nat.add u 1))

private theorem seg4_ok : Segment 4 seg4 := by
  have fac (j : ℕ) : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  constructor
  · intro i
    change (i + 1 + 1 + 1 + 1).factorial =
        i.factorial * ((i + 1) * (i + 1 + 3) * ((i + 1) * (i + 1 + 3) + 2))
    simp only [fac]
    ring
  · intro i
    change left_factorial (i + 1 + 1 + 1 + 1) =
        left_factorial i + i.factorial * ((i + 1 + 1) * ((i + 1) * (i + 1 + 3) + 1))
    simp only [sumStep, fac]
    ring

private def appendSeg (m : ℕ) (f g : ℕ → ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  let a := f x
  let b := g (Nat.add x m)
  (Nat.mul a.1 b.1, Nat.add a.2 (Nat.mul a.1 b.2))

private theorem appendSeg_ok {m n : ℕ} {f g : ℕ → ℕ × ℕ}
    (hf : Segment m f) (hg : Segment n g) : Segment (m + n) (appendSeg m f g) := by
  constructor
  · intro i
    change (i + (m + n)).factorial =
        i.factorial * ((f (i + 1)).1 * (g (i + 1 + m)).1)
    rw [← Nat.add_assoc i m n, show i + 1 + m = i + m + 1 by omega,
      hg.fac_eq (i + m), hf.fac_eq i]
    ring
  · intro i
    change left_factorial (i + (m + n)) =
        left_factorial i + i.factorial * ((f (i + 1)).2 + (f (i + 1)).1 * (g (i + 1 + m)).2)
    rw [← Nat.add_assoc i m n, show i + 1 + m = i + m + 1 by omega,
      hg.sum_eq (i + m), hf.fac_eq i, hf.sum_eq i]
    ring

private def seg8 := appendSeg 4 seg4 seg4
private theorem seg8_ok : Segment 8 seg8 :=
  appendSeg_ok seg4_ok seg4_ok

private def seg16 := appendSeg 8 seg8 seg8
private theorem seg16_ok : Segment 16 seg16 :=
  appendSeg_ok seg8_ok seg8_ok

private def seg32 := appendSeg 16 seg16 seg16
private theorem seg32_ok : Segment 32 seg32 :=
  appendSeg_ok seg16_ok seg16_ok

private def seg64 := appendSeg 32 seg32 seg32
private theorem seg64_ok : Segment 64 seg64 :=
  appendSeg_ok seg32_ok seg32_ok

private def seg128 := appendSeg 64 seg64 seg64
private theorem seg128_ok : Segment 128 seg128 :=
  appendSeg_ok seg64_ok seg64_ok

private def seg256 := appendSeg 128 seg128 seg128
private theorem seg256_ok : Segment 256 seg256 :=
  appendSeg_ok seg128_ok seg128_ok

private def seg512 := appendSeg 256 seg256 seg256
private theorem seg512_ok : Segment 512 seg512 :=
  appendSeg_ok seg256_ok seg256_ok

private def seg1024 := appendSeg 512 seg512 seg512
private theorem seg1024_ok : Segment 1024 seg1024 :=
  appendSeg_ok seg512_ok seg512_ok

private def seg2048 := appendSeg 1024 seg1024 seg1024
private theorem seg2048_ok : Segment 2048 seg2048 :=
  appendSeg_ok seg1024_ok seg1024_ok

private def seg4096 := appendSeg 2048 seg2048 seg2048
private theorem seg4096_ok : Segment 4096 seg4096 :=
  appendSeg_ok seg2048_ok seg2048_ok

private def seg8192 := appendSeg 4096 seg4096 seg4096
private theorem seg8192_ok : Segment 8192 seg8192 :=
  appendSeg_ok seg4096_ok seg4096_ok

private def seg96 := appendSeg 64 seg64 seg32
private theorem seg96_ok : Segment 96 seg96 :=
  appendSeg_ok seg64_ok seg32_ok

private def seg224 := appendSeg 128 seg128 seg96
private theorem seg224_ok : Segment 224 seg224 :=
  appendSeg_ok seg128_ok seg96_ok

private def seg736 := appendSeg 512 seg512 seg224
private theorem seg736_ok : Segment 736 seg736 :=
  appendSeg_ok seg512_ok seg224_ok

private def seg1760 := appendSeg 1024 seg1024 seg736
private theorem seg1760_ok : Segment 1760 seg1760 :=
  appendSeg_ok seg1024_ok seg736_ok

private def seg3808 := appendSeg 2048 seg2048 seg1760
private theorem seg3808_ok : Segment 3808 seg3808 :=
  appendSeg_ok seg2048_ok seg1760_ok

private def seg12000 := appendSeg 8192 seg8192 seg3808
private theorem seg12000_ok : Segment 12000 seg12000 :=
  appendSeg_ok seg8192_ok seg3808_ok

/- Evaluate the affine maps from right to left.  Only the residue of the
   remaining sum is needed at each of the seventeen block boundaries. -/

private def chunks (m : ℕ) (f : ℕ → ℕ × ℕ) (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x =>
    let a := f x
    (a.2 + a.1 * chunks m f M n (x + m)) % M

private theorem cut {p M : ℕ} (hd : p ∣ M) (a b t : ℕ) :
    (a + b * (t % M)) % p = (a + b * t) % p := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.mul_mod, ← Nat.add_mod]

private theorem chunks_ok {m M p : ℕ} {f : ℕ → ℕ × ℕ}
    (hf : Segment m f) (hd : p ∣ M) (n i : ℕ) :
    left_factorial (i + m * n) % p =
      (left_factorial i + i.factorial * chunks m f M n (i + 1)) % p := by
  induction n generalizing i with
  | zero => simp [chunks]
  | succ n ih =>
    have step (x : ℕ) : chunks m f M (n + 1) x =
        ((f x).2 + (f x).1 * chunks m f M n (x + m)) % M := by
      rw [chunks]
    rw [Nat.mul_succ m n, Nat.add_comm (m * n) m, ← Nat.add_assoc i m (m * n),
      ih (i + m), hf.sum_eq i, hf.fac_eq i, step, cut hd,
      show i + 1 + m = i + m + 1 by omega]
    apply congrArg (fun z : ℕ => z % p)
    ring

private def residue (M : ℕ) : ℕ := chunks 12000 seg12000 M 17 1

private theorem atTop {M p : ℕ} (hd : p ∣ M) :
    left_factorial 204000 % p = residue M % p := by
  have e := chunks_ok seg12000_ok hd 17 0
  have hz : left_factorial 0 = 0 := by simp [left_factorial]
  simp only [hz, Nat.factorial_zero, one_mul, zero_add] at e
  exact e

private theorem stable {p n : ℕ} (hp : 0 < p) (h : p ≤ n) :
    left_factorial n % p = left_factorial p % p := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hd : p ∣ n.factorial := Nat.dvd_factorial hp hn
    rw [sumStep, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, ih]

private theorem certificate : Nat.gcd (residue modulus) modulus = 1 := by
  decide +kernel

private theorem nonzero {p : ℕ} (lo : 102000 < p) (hi : p ≤ 204000)
    (res : p % 4 = 3) : left_factorial p % p ≠ 0 := by
  have hne : p ≠ 1 := by omega
  have hd := divides_modulus lo hi res
  rw [← stable (by omega : 0 < p) hi, atTop hd]
  intro h
  exact hne (Nat.gcd_eq_one_iff.mp certificate p (Nat.dvd_of_mod_eq_zero h) hd)

-- Wilson reflection and endpoint cancellation from the reduction by @galkatz373.
private theorem factorial_reflect_mul {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) = (-1 : ZMod p) ^ (k + 1) := by
  induction k with
  | zero =>
    simp [ZMod.wilsons_lemma]
  | succ m ih =>
    have hm : m < p := by omega
    have hih := ih hm
    have hstep : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hfac1 : ((p - 1 - m).factorial : ZMod p) =
        ((p - 1 - m : ℕ) : ZMod p) * ((p - 1 - (m + 1)).factorial : ZMod p) := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep, Nat.cast_mul]
    have hneg : ((p - 1 - m : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      have hsum : ((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p - 1 - m + (m + 1) = p by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum
    have hmul : -(((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p)) =
        (-1 : ZMod p) ^ (m + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac1, hneg] at hih
      linear_combination hih
    calc ((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p)
        = -(-(((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p))) := by ring
      _ = -((-1 : ZMod p) ^ (m + 1)) := by rw [hmul]
      _ = (-1 : ZMod p) ^ (m + 1 + 1) := by rw [pow_succ]; ring

private theorem factorial_ne_zero_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hle : p ≤ k := hp.dvd_factorial.mp hdvd
  omega

private theorem left_factorial_eq_neg_interior_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (left_factorial p : ZMod p) =
      -(∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have href : (left_factorial p : ZMod p) =
      ∑ k ∈ Finset.range p, ((p - 1 - k).factorial : ZMod p) := by
    unfold left_factorial
    rw [Nat.cast_sum]
    exact (Finset.sum_range_reflect (fun k => (k.factorial : ZMod p)) p).symm
  have hterm : ∀ k ∈ Finset.range p,
      ((p - 1 - k).factorial : ZMod p) =
        -((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
    intro k hk
    have hlt : k < p := Finset.mem_range.mp hk
    have hne : (k.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod hp hlt
    have hm := factorial_reflect_mul hlt
    have h1 : ((p - 1 - k).factorial : ZMod p) =
        (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p)⁻¹ := by
      calc ((p - 1 - k).factorial : ZMod p)
          = ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) * (k.factorial : ZMod p)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p)⁻¹ := by rw [hm]
    rw [h1, pow_succ]
    ring
  rw [href, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  congr 1
  have hsplit1 : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hsplit2 : Finset.range (p - 1) = insert 0 (Finset.Icc 1 (p - 2)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
  have hlast_sign : (-1 : ZMod p) ^ (p - 1) = 1 := by
    have hev : Even (p - 1) := Nat.even_iff.mpr (by omega)
    exact hev.neg_one_pow
  have hlast_fac : (((p - 1).factorial : ZMod p))⁻¹ = -1 := by
    rw [ZMod.wilsons_lemma p]
    norm_num
  have hzero_term : (-1 : ZMod p) ^ 0 * ((0 : ℕ).factorial : ZMod p)⁻¹ = 1 := by simp
  rw [hlast_sign, hlast_fac, hzero_term]
  ring

theorem interior {p : ℕ} (lo : 102000 < p) (hi : p ≤ 204000)
    (hp : p.Prime) (res : p % 4 = 3) :
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0 := by
  intro h
  have hz : (left_factorial p : ZMod p) = 0 := by
    rw [left_factorial_eq_neg_interior_sum hp (by omega), h, neg_zero]
  exact nonzero lo hi res (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hz))

end OMA.KurepaBand204

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp res
  exact OMA.KurepaBand204.interior lo hi hp res
