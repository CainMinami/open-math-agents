import OMAStatements.S_arxiv_2001_03242_c2
import Mathlib

/-!
Proof of arxiv-2001.03242-c2. Source of the argument: K. Martin and J. Wiebe, Zeroes of quaternionic modular forms
and central L-values, Theorem 4.4, https://arxiv.org/abs/2001.03242

Outline. (1) Finiteness: a lattice has finitely many vectors of bounded norm, so the unit groups of left orders
are finite; an approximation argument gives finiteness of the class number; the sums in `T_n` are finite.
(2) An eigenform of the span of the conjugates of the normalized eigenform `φ` lies in the span of the conjugates with
the same Hecke eigenvalues, and these are all equal, so it is a multiple of one conjugate and has the zeroes of `φ`.
(3) So a zero of one eigenform is a zero of every form of `S^ε(O)`. If some sign is `-1` and the orbit of `x` is
admissible, the signed indicator of the orbit is a form of `S^ε(O)` that is nonzero at `x`. If all signs are `+1`, a
combination of the constant form and of `|ψ|^2` is a cusp form that is nonzero at `x`.
-/

open OMA.S_arxiv_2001_03242_c2
open scoped Quaternion

namespace QMF

variable {a b : ℚ}

/-- The reduced norm. -/
def nr (x : ℍ[ℚ, a, b]) : ℚ := x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

lemma nr_mul (x y : ℍ[ℚ, a, b]) : nr (x * y) = nr x * nr y := by
  simp only [nr, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

lemma nr_one : nr (1 : ℍ[ℚ, a, b]) = 1 := by simp [nr]

lemma nr_zero : nr (0 : ℍ[ℚ, a, b]) = 0 := by simp [nr]

lemma nr_bounds (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) :
    0 ≤ x.re ^ 2 ∧ 0 ≤ -a * x.imI ^ 2 ∧ 0 ≤ -b * x.imJ ^ 2 ∧ 0 ≤ a * b * x.imK ^ 2 :=
  ⟨sq_nonneg _, mul_nonneg (by linarith) (sq_nonneg _), mul_nonneg (by linarith) (sq_nonneg _),
    mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg _)⟩

lemma nr_nonneg (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : 0 ≤ nr x := by
  obtain ⟨h1, h2, h3, h4⟩ := nr_bounds ha hb x
  unfold nr; linarith

lemma eq_zero_of_nr (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) (h : nr x = 0) : x = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := nr_bounds ha hb x
  unfold nr at h
  have e1 : x.re ^ 2 = 0 := by linarith
  have e2 : -a * x.imI ^ 2 = 0 := by linarith
  have e3 : -b * x.imJ ^ 2 = 0 := by linarith
  have e4 : a * b * x.imK ^ 2 = 0 := by linarith
  have ha' : -a ≠ 0 := by linarith
  have hb' : -b ≠ 0 := by linarith
  have hab : a * b ≠ 0 := (mul_pos_of_neg_of_neg ha hb).ne'
  ext
  · simpa using e1
  · simpa [ha.ne] using e2
  · simpa [hb.ne] using e3
  · simpa [ha.ne, hb.ne] using e4

lemma nr_pos (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) (h : x ≠ 0) : 0 < nr x :=
  lt_of_le_of_ne (nr_nonneg ha hb x) (fun h' => h (eq_zero_of_nr ha hb x h'.symm))

lemma exists_unit (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) (h : x ≠ 0) :
    ∃ u : (ℍ[ℚ, a, b])ˣ, (u : ℍ[ℚ, a, b]) = x := by
  have hn := (nr_pos ha hb x h).ne'
  have h1 : x * star x = (nr x) • (1 : ℍ[ℚ, a, b]) := by
    ext <;> simp [nr] <;> ring
  have h2 : star x * x = (nr x) • (1 : ℍ[ℚ, a, b]) := by
    ext <;> simp [nr] <;> ring
  refine ⟨⟨x, (nr x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rw [smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hn, one_smul]

lemma natCast_ne (n : ℕ) (hn : n ≠ 0) : (n : ℍ[ℚ, a, b]) ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  simp at this
  exact hn this

/-- Coordinates of the elements of a finitely generated subgroup have a common denominator. -/
lemma common_denom (L : Submodule ℤ ℍ[ℚ, a, b]) (hL : L.FG) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x ∈ L, ∃ k0 k1 k2 k3 : ℤ, (D : ℚ) * x.re = k0 ∧ (D : ℚ) * x.imI = k1 ∧
      (D : ℚ) * x.imJ = k2 ∧ (D : ℚ) * x.imK = k3 := by
  induction L, hL using Submodule.fg_induction with
  | singleton x =>
    refine ⟨x.re.den * x.imI.den * x.imJ.den * x.imK.den, by positivity, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h0 := Rat.mul_den_eq_num x.re
    have h1 := Rat.mul_den_eq_num x.imI
    have h2 := Rat.mul_den_eq_num x.imJ
    have h3 := Rat.mul_den_eq_num x.imK
    refine ⟨z * (x.re.num * x.imI.den * x.imJ.den * x.imK.den),
      z * (x.re.den * x.imI.num * x.imJ.den * x.imK.den),
      z * (x.re.den * x.imI.den * x.imJ.num * x.imK.den),
      z * (x.re.den * x.imI.den * x.imJ.den * x.imK.num), ?_, ?_, ?_, ?_⟩
    · push_cast; simp only [QuaternionAlgebra.re_smul]; simp only [zsmul_eq_mul]; linear_combination ((z : ℚ) * (x.imI.den : ℚ) * (x.imJ.den : ℚ) * (x.imK.den : ℚ)) * h0
    · push_cast; simp only [QuaternionAlgebra.imI_smul]; simp only [zsmul_eq_mul]; linear_combination ((z : ℚ) * (x.re.den : ℚ) * (x.imJ.den : ℚ) * (x.imK.den : ℚ)) * h1
    · push_cast; simp only [QuaternionAlgebra.imJ_smul]; simp only [zsmul_eq_mul]; linear_combination ((z : ℚ) * (x.re.den : ℚ) * (x.imI.den : ℚ) * (x.imK.den : ℚ)) * h2
    · push_cast; simp only [QuaternionAlgebra.imK_smul]; simp only [zsmul_eq_mul]; linear_combination ((z : ℚ) * (x.re.den : ℚ) * (x.imI.den : ℚ) * (x.imJ.den : ℚ)) * h3
  | sup L1 L2 _ _ h1 h2 =>
    obtain ⟨D1, hD1, h1⟩ := h1
    obtain ⟨D2, hD2, h2⟩ := h2
    refine ⟨D1 * D2, mul_ne_zero hD1 hD2, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨k0, k1, k2, k3, e0, e1, e2, e3⟩ := h1 y hy
    obtain ⟨l0, l1, l2, l3, f0, f1, f2, f3⟩ := h2 z hz
    refine ⟨D2 * k0 + D1 * l0, D2 * k1 + D1 * l1, D2 * k2 + D1 * l2, D2 * k3 + D1 * l3, ?_, ?_, ?_, ?_⟩
    · push_cast; rw [← e0, ← f0]; simp; ring
    · push_cast; rw [← e1, ← f1]; simp; ring
    · push_cast; rw [← e2, ← f2]; simp; ring
    · push_cast; rw [← e3, ← f3]; simp; ring

lemma int_bound (k : ℤ) (K : ℕ) (q : ℚ) (h : ((k : ℚ)) ^ 2 ≤ q) (hq : q ≤ K) :
    k ∈ Set.Icc (-(K : ℤ)) K := by
  have h1 : k ^ 2 ≤ (K : ℤ) := by exact_mod_cast h.trans hq
  have h2 := Int.le_self_sq k
  have h3 := Int.le_self_sq (-k)
  constructor <;> nlinarith

/-- A lattice has finitely many vectors of bounded norm. -/
lemma finite_nr_le (ha : a < 0) (hb : b < 0) (L : Submodule ℤ ℍ[ℚ, a, b]) (hL : L.FG) (C : ℚ) :
    {x : ℍ[ℚ, a, b] | x ∈ L ∧ nr x ≤ C}.Finite := by
  obtain ⟨D, hD, h⟩ := common_denom L hL
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  obtain ⟨K, hK⟩ := exists_nat_ge (|(D : ℚ) ^ 2 * C| + |(D : ℚ) ^ 2 * C / (-a)| +
    |(D : ℚ) ^ 2 * C / (-b)| + |(D : ℚ) ^ 2 * C / (a * b)|)
  have p1 := abs_nonneg ((D : ℚ) ^ 2 * C)
  have p2 := abs_nonneg ((D : ℚ) ^ 2 * C / (-a))
  have p3 := abs_nonneg ((D : ℚ) ^ 2 * C / (-b))
  have p4 := abs_nonneg ((D : ℚ) ^ 2 * C / (a * b))
  have q1 := le_abs_self ((D : ℚ) ^ 2 * C)
  have q2 := le_abs_self ((D : ℚ) ^ 2 * C / (-a))
  have q3 := le_abs_self ((D : ℚ) ^ 2 * C / (-b))
  have q4 := le_abs_self ((D : ℚ) ^ 2 * C / (a * b))
  let I := Set.Icc (-(K : ℤ)) K
  have hI : (I ×ˢ I ×ˢ I ×ˢ I).Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))
  refine (hI.image (fun k : ℤ × ℤ × ℤ × ℤ =>
    (⟨k.1 / D, k.2.1 / D, k.2.2.1 / D, k.2.2.2 / D⟩ : ℍ[ℚ, a, b]))).subset ?_
  rintro x ⟨hx, hxC⟩
  obtain ⟨k0, k1, k2, k3, e0, e1, e2, e3⟩ := h x hx
  obtain ⟨h1, h2, h3, h4⟩ := nr_bounds ha hb x
  unfold nr at hxC
  have hDD : 0 < (D : ℚ) ^ 2 := by positivity
  refine ⟨(k0, k1, k2, k3), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine int_bound k0 K ((D : ℚ) ^ 2 * C) ?_ (by linarith)
    rw [← e0, mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) hDD.le
  · refine int_bound k1 K ((D : ℚ) ^ 2 * C / (-a)) ?_ (by linarith)
    rw [← e1, mul_pow, le_div_iff₀ (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hDD.le
  · refine int_bound k2 K ((D : ℚ) ^ 2 * C / (-b)) ?_ (by linarith)
    rw [← e2, mul_pow, le_div_iff₀ (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hDD.le
  · refine int_bound k3 K ((D : ℚ) ^ 2 * C / (a * b)) ?_ (by linarith)
    rw [← e3, mul_pow, le_div_iff₀ hab, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hDD.le
  · ext
    · simp only; rw [← e0]; field_simp
    · simp only; rw [← e1]; field_simp
    · simp only; rw [← e2]; field_simp
    · simp only; rw [← e3]; field_simp

/-- There are finitely many subgroups between `n L` and `L`. -/
lemma finite_between {M : Type*} [AddCommGroup M] (L : Submodule ℤ M) (hL : L.FG) (n : ℕ)
    (hn : n ≠ 0) : {J : Submodule ℤ M | J ≤ L ∧ ∀ x ∈ L, (n : ℤ) • x ∈ J}.Finite := by
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hL
  have key : ∀ y ∈ L, ∃ c : Fin m → Fin n, ∀ J : Submodule ℤ M, (∀ x ∈ L, (n : ℤ) • x ∈ J) →
      (y ∈ J ↔ ∑ i, ((c i : ℕ) : ℤ) • g i ∈ J) := by
    intro y hy
    rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨z, rfl⟩ := hy
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    have hlt : ∀ i, (z i % n).toNat < n := fun i => by
      have h1 := Int.emod_nonneg (z i) hn'
      have h2 := Int.emod_lt_of_pos (z i) (by omega : (0 : ℤ) < n)
      omega
    refine ⟨fun i => ⟨(z i % n).toNat, hlt i⟩, fun J hJ => ?_⟩
    have e : ∑ i, z i • g i = ∑ i, (((z i % n).toNat : ℕ) : ℤ) • g i +
        (n : ℤ) • ∑ i, (z i / n) • g i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← add_smul, Int.toNat_of_nonneg (Int.emod_nonneg (z i) hn'),
        Int.emod_add_mul_ediv]
    have hL' : ∑ i, (z i / n) • g i ∈ L := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [e]
    exact Submodule.add_mem_iff_left _ (hJ _ hL')
  refine Set.Finite.of_injOn (f := fun J : Submodule ℤ M =>
    {c : Fin m → Fin n | ∑ i, ((c i : ℕ) : ℤ) • g i ∈ J}) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro J1 ⟨h1, h1'⟩ J2 ⟨h2, h2'⟩ h
  simp only at h
  ext y
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := key y (h1 hy)
    have : c ∈ {c : Fin m → Fin n | ∑ i, ((c i : ℕ) : ℤ) • g i ∈ J1} := (hc J1 h1').1 hy
    rw [h] at this
    exact (hc J2 h2').2 this
  · intro hy
    obtain ⟨c, hc⟩ := key y (h2 hy)
    have : c ∈ {c : Fin m → Fin n | ∑ i, ((c i : ℕ) : ℤ) • g i ∈ J2} := (hc J2 h2').1 hy
    rw [← h] at this
    exact (hc J1 h1').2 this

/-- A nonzero vector of minimal norm in a full lattice. -/
lemma exists_min (ha : a < 0) (hb : b < 0) (L : Submodule ℤ ℍ[ℚ, a, b]) (hL : IsFullLattice L) :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → nr x ≤ nr y := by
  obtain ⟨n, hn, hn1⟩ := hL.2 1
  rw [mul_one] at hn1
  have hfin := (finite_nr_le ha hb L hL.1 (nr (n : ℍ[ℚ, a, b]))).subset
    (show {x | (x ∈ L ∧ nr x ≤ nr (n : ℍ[ℚ, a, b])) ∧ x ≠ 0} ⊆ _ from fun x hx => hx.1)
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image _ nr hfin ⟨_, ⟨hn1, le_rfl⟩, natCast_ne n hn⟩
  refine ⟨x, hx.1.1, hx.2, fun y hy hy0 => ?_⟩
  by_cases h : nr y ≤ nr (n : ℍ[ℚ, a, b])
  · exact hmin y ⟨⟨hy, h⟩, hy0⟩
  · exact hx.1.2.trans (not_le.1 h).le

/-- The weights `e(I)` are positive real numbers: unit groups are finite. -/
lemma unitIndex_pos (ha : a < 0) (hb : b < 0) {O : Subring ℍ[ℚ, a, b]} (I : RightIdeal O) :
    ∃ r : ℝ, 0 < r ∧ unitIndex I = (r : ℂ) := by
  obtain ⟨α, hα, hα0, hmin⟩ := exists_min ha hb I.carrier I.lattice
  obtain ⟨v, hv⟩ := exists_unit ha hb α hα0
  have hαp := nr_pos ha hb α hα0
  let U := {u : (ℍ[ℚ, a, b])ˣ // (∀ y ∈ I.carrier, (u : ℍ[ℚ, a, b]) * y ∈ I.carrier) ∧
    ∀ y ∈ I.carrier, ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * y ∈ I.carrier}
  have hge : ∀ u : (ℍ[ℚ, a, b])ˣ, (∀ y ∈ I.carrier, (u : ℍ[ℚ, a, b]) * y ∈ I.carrier) →
      1 ≤ nr (u : ℍ[ℚ, a, b]) := by
    intro u hu
    have h1 := hmin _ (hu α hα) (by rw [← hv, ← Units.val_mul]; exact fun h0 => hα0 (by
      have := congrArg (fun t => ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * t) h0
      simpa [hv] using this))
    rw [nr_mul] at h1
    by_contra! hlt
    nlinarith
  have hfin := finite_nr_le ha hb I.carrier I.lattice.1 (nr α)
  have : Finite {x : ℍ[ℚ, a, b] | x ∈ I.carrier ∧ nr x ≤ nr α} := hfin.to_subtype
  have hU : Finite U := by
    refine Finite.of_injective (β := {x : ℍ[ℚ, a, b] | x ∈ I.carrier ∧ nr x ≤ nr α})
      (fun u => ⟨(u.1 : ℍ[ℚ, a, b]) * α, u.2.1 α hα, ?_⟩) ?_
    · have h1 := hge u.1 u.2.1
      have h2 := hge u.1⁻¹ (by simpa using u.2.2)
      have h3 : nr (u.1 : ℍ[ℚ, a, b]) * nr ((u.1⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = 1 := by
        rw [← nr_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, nr_one]
      have h4 : nr (u.1 : ℍ[ℚ, a, b]) ≤ 1 := by nlinarith
      rw [nr_mul]
      nlinarith
    · intro u u' h
      have h' : (u.1 : ℍ[ℚ, a, b]) * α = (u'.1 : ℍ[ℚ, a, b]) * α := congrArg Subtype.val h
      rw [← hv] at h'
      exact Subtype.ext (Units.ext (v.mul_left_inj.1 h'))
  have hne : Nonempty U := ⟨⟨1, by simp, by simp⟩⟩
  have hc : 0 < Nat.card U := Nat.card_pos
  refine ⟨(Nat.card U : ℝ) / 2, by positivity, ?_⟩
  unfold unitIndex
  push_cast
  rfl

end QMF

namespace QMF

variable {a b : ℚ}

lemma coord (D T : ℕ) (hD : D ≠ 0) (hT : T ≠ 0) (q : ℚ) (m1 m2 : ℕ)
    (h : ⌊(T : ℚ) * Int.fract (m1 * q / D)⌋₊ = ⌊(T : ℚ) * Int.fract (m2 * q / D)⌋₊) :
    ∃ k : ℤ, ((m2 : ℚ) * q - m1 * q - D * k) ^ 2 ≤ ((D : ℚ) / T) ^ 2 := by
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hDp : (0 : ℚ) < D := by positivity
  have hTp : (0 : ℚ) < T := by positivity
  refine ⟨⌊(m2 : ℚ) * q / D⌋ - ⌊(m1 : ℚ) * q / D⌋, ?_⟩
  have f1 := Int.floor_add_fract ((m1 : ℚ) * q / D)
  have f2 := Int.floor_add_fract ((m2 : ℚ) * q / D)
  set F1 := Int.fract ((m1 : ℚ) * q / D) with hF1
  set F2 := Int.fract ((m2 : ℚ) * q / D) with hF2
  have g1 : (m1 : ℚ) * q = D * (⌊(m1 : ℚ) * q / D⌋ + F1) := by rw [f1]; field_simp
  have g2 : (m2 : ℚ) * q = D * (⌊(m2 : ℚ) * q / D⌋ + F2) := by rw [f2]; field_simp
  have n1 : 0 ≤ (T : ℚ) * F1 := mul_nonneg hTp.le (Int.fract_nonneg _)
  have n2 : 0 ≤ (T : ℚ) * F2 := mul_nonneg hTp.le (Int.fract_nonneg _)
  have a1 := Nat.floor_le n1
  have a2 := Nat.floor_le n2
  have b1 := Nat.lt_floor_add_one ((T : ℚ) * F1)
  have b2 := Nat.lt_floor_add_one ((T : ℚ) * F2)
  rw [h] at a1 b1
  have e : (m2 : ℚ) * q - m1 * q - D * ((⌊(m2 : ℚ) * q / D⌋ - ⌊(m1 : ℚ) * q / D⌋ : ℤ) : ℚ)
      = (D / T) * (T * F2 - T * F1) := by
    have e1 : ((D : ℚ) / T) * (T * F2 - T * F1) = D * (F2 - F1) := by field_simp
    rw [e1]
    push_cast
    linear_combination g2 - g1
  rw [e, mul_pow]
  have : (T * F2 - T * F1) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
  nlinarith [sq_nonneg ((D : ℚ) / T)]

/-- Uniform approximation of elements of `B` with bounded denominators by elements of an order. -/
lemma approx (ha : a < 0) (hb : b < 0) (O : Subring ℍ[ℚ, a, b]) (hO : IsOrder O) :
    ∃ M : ℕ, ∀ x : ℍ[ℚ, a, b], ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ ∃ y ∈ O,
      nr ((m : ℍ[ℚ, a, b]) * x - y) < 1 := by
  have hD : ∃ D : ℕ, D ≠ 0 ∧ ∀ k0 k1 k2 k3 : ℤ,
      (⟨D * k0, D * k1, D * k2, D * k3⟩ : ℍ[ℚ, a, b]) ∈ O := by
    obtain ⟨n0, h0, h0'⟩ := hO.2 ⟨1, 0, 0, 0⟩
    obtain ⟨n1, h1, h1'⟩ := hO.2 ⟨0, 1, 0, 0⟩
    obtain ⟨n2, h2, h2'⟩ := hO.2 ⟨0, 0, 1, 0⟩
    obtain ⟨n3, h3, h3'⟩ := hO.2 ⟨0, 0, 0, 1⟩
    refine ⟨n0 * n1 * n2 * n3, by positivity, fun k0 k1 k2 k3 => ?_⟩
    have t0 := O.zsmul_mem (show _ ∈ O from h0') (k0 * (n1 * n2 * n3))
    have t1 := O.zsmul_mem (show _ ∈ O from h1') (k1 * (n0 * n2 * n3))
    have t2 := O.zsmul_mem (show _ ∈ O from h2') (k2 * (n0 * n1 * n3))
    have t3 := O.zsmul_mem (show _ ∈ O from h3') (k3 * (n0 * n1 * n2))
    convert O.add_mem (O.add_mem (O.add_mem t0 t1) t2) t3 using 1
    ext <;> simp [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_smul, -zsmul_eq_mul] <;> simp only [zsmul_eq_mul] <;> push_cast <;> ring
  obtain ⟨D, hD, hDO⟩ := hD
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  obtain ⟨T, hT⟩ := exists_nat_gt ((1 - a - b + a * b) * (D : ℚ) ^ 2)
  have hDp : (0 : ℚ) < D := by positivity
  have hTp : (0 : ℚ) < T := lt_of_le_of_lt (by nlinarith [sq_nonneg (D : ℚ)]) hT
  have hT0 : T ≠ 0 := by rintro rfl; simp at hTp
  have hT1 : (1 : ℚ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hT0
  have hcell : ∀ q : ℚ, ⌊(T : ℚ) * Int.fract q⌋₊ < T := fun q => by
    rw [Nat.floor_lt (mul_nonneg hTp.le (Int.fract_nonneg _))]
    have := Int.fract_lt_one q
    nlinarith
  refine ⟨T ^ 4, fun x => ?_⟩
  let g : Fin (T ^ 4 + 1) → Fin T × Fin T × Fin T × Fin T := fun m =>
    (⟨_, hcell ((m : ℕ) * x.re / D)⟩, ⟨_, hcell ((m : ℕ) * x.imI / D)⟩,
      ⟨_, hcell ((m : ℕ) * x.imJ / D)⟩, ⟨_, hcell ((m : ℕ) * x.imK / D)⟩)
  have hpig : ∃ m1 m2 : Fin (T ^ 4 + 1), m1 < m2 ∧ g m1 = g m2 := by
    obtain ⟨m1, m2, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have : T * (T * (T * T)) = T ^ 4 := by ring
      omega)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨m1, m2, h', h⟩
    · exact ⟨m2, m1, h', h.symm⟩
  obtain ⟨m1, m2, hlt, hg⟩ := hpig
  simp only [g, Prod.mk.injEq, Fin.mk.injEq] at hg
  obtain ⟨g0, g1, g2, g3⟩ := hg
  obtain ⟨k0, r0⟩ := coord D T hD hT0 _ _ _ g0
  obtain ⟨k1, r1⟩ := coord D T hD hT0 _ _ _ g1
  obtain ⟨k2, r2⟩ := coord D T hD hT0 _ _ _ g2
  obtain ⟨k3, r3⟩ := coord D T hD hT0 _ _ _ g3
  have hlt' : (m1 : ℕ) < (m2 : ℕ) := hlt
  refine ⟨(m2 : ℕ) - (m1 : ℕ), by omega, by have := m2.2; omega, _, hDO k0 k1 k2 k3, ?_⟩
  have hc : (((m2 : ℕ) - (m1 : ℕ) : ℕ) : ℚ) = (m2 : ℕ) - (m1 : ℕ) := by
    rw [Nat.cast_sub hlt'.le]
  have e : nr ((((m2 : ℕ) - (m1 : ℕ) : ℕ) : ℍ[ℚ, a, b]) * x - ⟨D * k0, D * k1, D * k2, D * k3⟩) =
      (((m2 : ℕ) : ℚ) * x.re - (m1 : ℕ) * x.re - D * k0) ^ 2
      - a * (((m2 : ℕ) : ℚ) * x.imI - (m1 : ℕ) * x.imI - D * k1) ^ 2
      - b * (((m2 : ℕ) : ℚ) * x.imJ - (m1 : ℕ) * x.imJ - D * k2) ^ 2
      + a * b * (((m2 : ℕ) : ℚ) * x.imK - (m1 : ℕ) * x.imK - D * k3) ^ 2 := by
    simp only [nr, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
      QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast,
      QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast, hc]
    ring
  rw [e]
  have hδ : (1 - a - b + a * b) * ((D : ℚ) / T) ^ 2 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith
  have s1 := mul_le_mul_of_nonneg_left r1 (by linarith : (0 : ℚ) ≤ -a)
  have s2 := mul_le_mul_of_nonneg_left r2 (by linarith : (0 : ℚ) ≤ -b)
  have s3 := mul_le_mul_of_nonneg_left r3 hab.le
  nlinarith

lemma rightIdeal_ext {O : Subring ℍ[ℚ, a, b]} {I J : RightIdeal O} (h : I.carrier = J.carrier) :
    I = J := by
  cases I; cases J; simp only at h; subst h; rfl

lemma cls_rep {O : Subring ℍ[ℚ, a, b]} (x : Cl O) : x.rep.cls = x := Quotient.out_eq x

/-- Finiteness of the class number. -/
lemma finite_cl (ha : a < 0) (hb : b < 0) (O : Subring ℍ[ℚ, a, b]) (hO : IsOrder O) :
    Finite (Cl O) := by
  obtain ⟨M, hM⟩ := approx ha hb O hO
  have hQ : M.factorial ≠ 0 := M.factorial_ne_zero
  have hS := finite_between _ hO.1 M.factorial hQ
  have := hS.to_subtype
  have key : ∀ c : Cl O, ∃ J : {J : Submodule ℤ ℍ[ℚ, a, b] | J ≤ O.toAddSubgroup.toIntSubmodule ∧
      ∀ x ∈ O.toAddSubgroup.toIntSubmodule, ((M.factorial : ℕ) : ℤ) • x ∈ J},
      ∃ R : RightIdeal O, R.carrier = J.1 ∧ R.cls = c := by
    intro c
    obtain ⟨α, hα, hα0, hmin⟩ := exists_min ha hb c.rep.carrier c.rep.lattice
    obtain ⟨v, hv⟩ := exists_unit ha hb α hα0
    obtain ⟨q, hq⟩ := exists_unit ha hb _ (natCast_ne (a := a) (b := b) _ hQ)
    have hαp := nr_pos ha hb α hα0
    let w : (ℍ[ℚ, a, b])ˣ := v * q⁻¹
    let J : Submodule ℤ ℍ[ℚ, a, b] := c.rep.carrier.comap (LinearMap.mulLeft ℤ (w : ℍ[ℚ, a, b]))
    have hJ : ∀ y, y ∈ J ↔ (w : ℍ[ℚ, a, b]) * y ∈ c.rep.carrier := fun y => Iff.rfl
    have hle : J ≤ O.toAddSubgroup.toIntSubmodule := by
      intro y hy
      rw [hJ] at hy
      change y ∈ O
      obtain ⟨m, hm1, hm2, y', hy', hlt⟩ := hM ((q⁻¹ : (ℍ[ℚ, a, b])ˣ) * y)
      have hz : (v : ℍ[ℚ, a, b]) * ((m : ℍ[ℚ, a, b]) * ((q⁻¹ : (ℍ[ℚ, a, b])ˣ) * y) - y') ∈
          c.rep.carrier := by
        have e : (v : ℍ[ℚ, a, b]) * ((m : ℍ[ℚ, a, b]) * ((q⁻¹ : (ℍ[ℚ, a, b])ˣ) * y) - y') =
            (m : ℤ) • ((w : ℍ[ℚ, a, b]) * y) - α * y' := by
          rw [mul_sub, hv, ← mul_assoc, ← (Nat.cast_commute m α).eq, zsmul_eq_mul, Int.cast_natCast]
          simp only [w, Units.val_mul, hv, mul_assoc]
        rw [e]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) (c.rep.mul_mem α hα y' hy')
      have hz0 : (v : ℍ[ℚ, a, b]) * ((m : ℍ[ℚ, a, b]) * ((q⁻¹ : (ℍ[ℚ, a, b])ˣ) * y) - y') = 0 := by
        by_contra hne
        have h1 := hmin _ hz hne
        rw [nr_mul, hv] at h1
        nlinarith
      rw [Units.mul_right_eq_zero, sub_eq_zero] at hz0
      obtain ⟨m', hm'⟩ := Nat.dvd_factorial hm1 hm2
      have e : y = (m' : ℍ[ℚ, a, b]) * y' := by
        rw [← hz0, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, mul_comm m' m, ← hm', ← hq,
          Units.mul_inv, one_mul]
      rw [e]
      exact O.mul_mem (natCast_mem O m') hy'
    have hge : ∀ x ∈ O.toAddSubgroup.toIntSubmodule, ((M.factorial : ℕ) : ℤ) • x ∈ J := by
      intro x hx
      rw [hJ, zsmul_eq_mul, Int.cast_natCast, ← hq]
      simp only [w, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, hv]
      exact c.rep.mul_mem α hα x hx
    refine ⟨⟨J, hle, hge⟩, ⟨J, ⟨hO.1.of_le hle, fun x => ?_⟩, fun x hx o ho => ?_⟩, rfl, ?_⟩
    · obtain ⟨n, hn, hnx⟩ := hO.2 x
      refine ⟨M.factorial * n, mul_ne_zero hQ hn, ?_⟩
      have := hge _ hnx
      rwa [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul] at this
    · rw [hJ, ← mul_assoc]
      exact c.rep.mul_mem _ hx o ho
    · refine Eq.trans ?_ (cls_rep c)
      exact Quotient.sound ⟨w, fun y => Iff.rfl⟩
  choose f R hR1 hR2 using key
  refine Finite.of_injective f fun c c' h => ?_
  rw [← hR2 c, ← hR2 c', rightIdeal_ext (I := R c) (J := R c') (by rw [hR1, hR1, h])]

/-- The sums that define Hecke operators are finite. -/
lemma hecke_eq {O : Subring ℍ[ℚ, a, b]} (n : ℕ) (hn : 1 ≤ n) :
    ∃ s : Cl O → Finset (RightIdeal O), ∀ (φ : Cl O → ℂ) (x : Cl O),
      hecke n φ x = ∑ J ∈ s x, φ J.cls := by
  have hfin : ∀ x : Cl O, {J : RightIdeal O | J.carrier ≤ x.rep.carrier ∧
      J.carrier.toAddSubgroup.relIndex x.rep.carrier.toAddSubgroup = n ^ 2}.Finite := by
    intro x
    refine Set.Finite.of_injOn (f := fun J : RightIdeal O => J.carrier) ?_ ?_
      (finite_between x.rep.carrier x.rep.lattice.1 (n ^ 2) (by positivity))
    · rintro J ⟨h1, h2⟩
      refine ⟨h1, fun y hy => ?_⟩
      have := J.carrier.toAddSubgroup.nsmul_relIndex_mem (K := x.rep.carrier.toAddSubgroup) hy
      rw [h2] at this
      rw [natCast_zsmul]
      exact this
    · intro I _ J _ h
      exact rightIdeal_ext h
  exact ⟨fun x => (hfin x).toFinset, fun φ x => finsum_mem_eq_finite_toFinset_sum _ (hfin x)⟩

/-- A joint eigenvector in the span of joint eigenvectors is in the span of those with its eigenvalues. -/
lemma joint {V ι : Type*} [AddCommGroup V] [Module ℂ V] (T : ι → V →ₗ[ℂ] V) (A : Set V)
    (hA : ∀ g ∈ A, ∀ i, ∃ c : ℂ, T i g = c • g) (l : ι → ℂ) (w : V) (hw : w ∈ Submodule.span ℂ A)
    (hl : ∀ i, T i w = l i • w) :
    w ∈ Submodule.span ℂ {g | g ∈ A ∧ ∀ i, T i g = l i • g} := by
  classical
  obtain ⟨S, hSA, hS⟩ := Submodule.mem_span_finite_of_mem_span hw
  clear hw
  induction S using Finset.induction_on generalizing w with
  | empty => simp at hS; rw [hS]; exact Submodule.zero_mem _
  | insert g S hg ih =>
    have hgA : g ∈ A := hSA (by simp)
    have hSA' : (S : Set V) ⊆ A := fun t ht => hSA (by simp [Finset.mem_coe.1 ht])
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hS
    obtain ⟨c, z, hz, rfl⟩ := hS
    by_cases h : ∀ i, T i g = l i • g
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hgA, h⟩)) ?_
      refine ih z (fun i => ?_) hSA' hz
      have := hl i
      rw [map_add, map_smul, h i, smul_add, smul_comm c (l i)] at this
      exact add_left_cancel this
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨d, hd⟩ := hA g hgA i
      have hdl : l i - d ≠ 0 := by
        intro h0
        rw [sub_eq_zero] at h0
        exact hi (by rw [hd, h0])
      have hstab : ∀ t ∈ Submodule.span ℂ (S : Set V), T i t ∈ Submodule.span ℂ (S : Set V) := by
        intro t ht
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨e, he⟩ := hA t (hSA' ht) i
          rw [he]; exact Submodule.smul_mem _ _ (Submodule.subset_span ht)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add t t' _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
        | smul e t _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
      refine ih _ hl hSA' ?_
      have e : c • g + z = (l i - d)⁻¹ • (T i z - d • z) := by
        have h1 := hl i
        rw [map_add, map_smul, hd] at h1
        have h2 : T i z - d • z = (l i - d) • (c • g + z) := by
          rw [sub_smul, ← h1]; module
        rw [h2, smul_smul, inv_mul_cancel₀ hdl, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hstab z hz) (Submodule.smul_mem _ _ hz))

/-- On an admissible orbit there is a form with the given signs that does not vanish. -/
lemma path {X : Type*} (S : ℕ → Prop) (σ : ℕ → X → X) (hσ : ∀ p, S p → ∀ x, σ p (σ p x) = x)
    (ε : ℕ → ℤˣ) (x : X)
    (h : ¬ ∃ L : List ℕ, (∀ p ∈ L, S p) ∧ L.foldl (fun y p => σ p y) x = x ∧ (L.map ε).prod = -1) :
    ∃ f : X → ℂ, f x = 1 ∧ ∀ p, S p → ∀ y, f (σ p y) = ((ε p : ℤ) : ℂ) * f y := by
  classical
  have hrev : ∀ L : List ℕ, (∀ p ∈ L, S p) → ∀ z,
      L.reverse.foldl (fun y p => σ p y) (L.foldl (fun y p => σ p y) z) = z := by
    intro L
    induction L with
    | nil => intro _ z; rfl
    | cons p L ih =>
      intro hL z
      have h1 := ih (fun q hq => hL q (by simp [hq])) (σ p z)
      rw [List.reverse_cons, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [h1]
      exact hσ p (hL p (by simp)) z
  have huniq : ∀ L1 L2 : List ℕ, (∀ p ∈ L1, S p) → (∀ p ∈ L2, S p) →
      L1.foldl (fun y p => σ p y) x = L2.foldl (fun y p => σ p y) x →
      (L1.map ε).prod = (L2.map ε).prod := by
    intro L1 L2 h1 h2 h12
    have hne : ((L1 ++ L2.reverse).map ε).prod ≠ -1 := by
      intro h'
      refine h ⟨L1 ++ L2.reverse, ?_, ?_, h'⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact h1 p hp
        · exact h2 p (List.mem_reverse.1 hp)
      · rw [List.foldl_append, h12, hrev L2 h2]
    have h1' := (Int.units_eq_one_or _).resolve_right hne
    rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse] at h1'
    rw [mul_eq_one_iff_eq_inv] at h1'
    rw [h1', Int.units_inv_eq_self]
  let f : X → ℂ := fun y =>
    if h : ∃ L : List ℕ, (∀ p ∈ L, S p) ∧ L.foldl (fun y p => σ p y) x = y then
      (((h.choose.map ε).prod : ℤˣ) : ℤ) else 0
  have hval : ∀ L : List ℕ, (∀ p ∈ L, S p) →
      f (L.foldl (fun y p => σ p y) x) = (((L.map ε).prod : ℤˣ) : ℤ) := by
    intro L hL
    have hex : ∃ L' : List ℕ, (∀ p ∈ L', S p) ∧ L'.foldl (fun y p => σ p y) x =
      L.foldl (fun y p => σ p y) x := ⟨L, hL, rfl⟩
    simp only [f]
    rw [dif_pos hex, huniq _ L hex.choose_spec.1 hL hex.choose_spec.2]
  refine ⟨f, by simpa using hval [] (by simp), fun p hp y => ?_⟩
  by_cases hy : ∃ L : List ℕ, (∀ p ∈ L, S p) ∧ L.foldl (fun y p => σ p y) x = y
  · obtain ⟨L, hL, rfl⟩ := hy
    have h1 := hval (L ++ [p]) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hL q hq
      · rw [List.mem_singleton.1 hq]; exact hp)
    rw [List.foldl_append] at h1
    rw [hval L hL]
    refine h1.trans ?_
    simp [mul_comm]
  · have hy' : ¬ ∃ L : List ℕ, (∀ p ∈ L, S p) ∧ L.foldl (fun y p => σ p y) x = σ p y := by
      rintro ⟨L, hL, hLy⟩
      refine hy ⟨L ++ [p], ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hL q hq
        · rw [List.mem_singleton.1 hq]; exact hp
      · rw [List.foldl_append, hLy]
        exact hσ p hp y
    simp only [f]
    rw [dif_neg hy, dif_neg hy', mul_zero]

end QMF

namespace QMF

variable {a b : ℚ} {O : Subring ℍ[ℚ, a, b]}

/-- The chosen representative of `σ x` is equivalent to `I P`. -/
lemma rep_sigma (P : BilateralIdeal O) (x : Cl O) :
    ∃ u : (ℍ[ℚ, a, b])ˣ, ∀ y, (u : ℍ[ℚ, a, b]) * y ∈ x.rep.carrier * P.carrier ↔
      y ∈ (sigma P x).rep.carrier :=
  Quotient.exact (Quotient.out_eq (sigma P x))

lemma mul_mem_mul_left {I J K : Submodule ℤ ℍ[ℚ, a, b]} (u : ℍ[ℚ, a, b])
    (h : ∀ y ∈ I, u * y ∈ J) : ∀ y ∈ I * K, u * y ∈ J * K := by
  intro y hy
  induction hy using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn => rw [← mul_assoc]; exact Submodule.mul_mem_mul (h m hm) hn
  | add y _ z _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2

/-- `I P P = p I`. -/
lemma mul_PP (P : BilateralIdeal O) (p : ℕ) (h : IsPrimeAbove P p) (I : RightIdeal O)
    (y : ℍ[ℚ, a, b]) (hp : p ≠ 0) :
    (p : ℍ[ℚ, a, b]) * y ∈ I.carrier * P.carrier * P.carrier ↔ y ∈ I.carrier := by
  have hp1 : (p : ℍ[ℚ, a, b]) ∈ P.carrier * P.carrier := (h _).2 ⟨1, O.one_mem, by rw [mul_one]⟩
  rw [mul_assoc]
  constructor
  · intro hy
    have : ∀ z ∈ I.carrier * (P.carrier * P.carrier), ∃ i ∈ I.carrier, z = (p : ℍ[ℚ, a, b]) * i := by
      intro z hz
      induction hz using Submodule.mul_induction_on' with
      | mem_mul_mem m hm n hn =>
        obtain ⟨o, ho, rfl⟩ := (h n).1 hn
        exact ⟨m * o, I.mul_mem m hm o ho, by
          rw [← mul_assoc, ← mul_assoc, (Nat.cast_commute p m).eq]⟩
      | add y _ z _ h1 h2 =>
        obtain ⟨i, hi, rfl⟩ := h1
        obtain ⟨j, hj, rfl⟩ := h2
        exact ⟨i + j, Submodule.add_mem _ hi hj, by rw [mul_add]⟩
    obtain ⟨i, hi, e⟩ := this _ hy
    have e2 : y = i := by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp
      ext
      · simpa [hp0] using congrArg QuaternionAlgebra.re e
      · simpa [hp0] using congrArg QuaternionAlgebra.imI e
      · simpa [hp0] using congrArg QuaternionAlgebra.imJ e
      · simpa [hp0] using congrArg QuaternionAlgebra.imK e
    rwa [e2]
  · intro hy
    rw [(Nat.cast_commute p y).eq]
    exact Submodule.mul_mem_mul hy hp1

/-- `σ_p` is an involution. -/
lemma sigma_sigma (ha : a < 0) (hb : b < 0) (P : BilateralIdeal O) (p : ℕ) (hp : p ≠ 0)
    (h : IsPrimeAbove P p) (x : Cl O) : sigma P (sigma P x) = x := by
  obtain ⟨u, hu⟩ := rep_sigma P x
  obtain ⟨q, hq⟩ := exists_unit ha hb _ (natCast_ne (a := a) (b := b) p hp)
  refine Eq.trans ?_ (cls_rep x)
  refine Quotient.sound ⟨q⁻¹ * u, fun y => ?_⟩
  change _ ↔ y ∈ (sigma P x).rep.carrier * P.carrier
  rw [← mul_PP P p h x.rep _ hp, ← hq, Units.val_mul,
    mul_assoc ((q⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) (u : ℍ[ℚ, a, b]) y, Units.mul_inv_cancel_left]
  constructor
  · intro hy
    have := mul_mem_mul_left (K := P.carrier) (J := (sigma P x).rep.carrier)
      ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])
      (fun y hy => by rw [← hu, Units.mul_inv_cancel_left]; exact hy) _ hy
    rwa [Units.inv_mul_cancel_left] at this
  · intro hy
    exact mul_mem_mul_left (K := P.carrier) (u : ℍ[ℚ, a, b]) (fun y hy => (hu y).2 hy) _ hy

/-- The left orders of `I` and `I P` have the same elements. -/
lemma stab_iff (P : BilateralIdeal O) (p : ℕ) (hp : p ≠ 0) (h : IsPrimeAbove P p) (I : RightIdeal O)
    (u : ℍ[ℚ, a, b]) : (∀ y ∈ I.carrier, u * y ∈ I.carrier) ↔
      ∀ y ∈ I.carrier * P.carrier, u * y ∈ I.carrier * P.carrier := by
  constructor
  · exact fun hu => mul_mem_mul_left u hu
  · intro hu y hy
    have := mul_mem_mul_left (K := P.carrier) u hu _ ((mul_PP P p h I y hp).2 hy)
    rwa [← mul_assoc, ← (Nat.cast_commute p u).eq, mul_assoc (p : ℍ[ℚ, a, b]) u y,
      mul_PP P p h I _ hp] at this

/-- The weights are invariant under `σ_p`. -/
lemma unitIndex_sigma (P : BilateralIdeal O) (p : ℕ) (hp : p ≠ 0) (h : IsPrimeAbove P p) (x : Cl O) :
    unitIndex (sigma P x).rep = unitIndex x.rep := by
  obtain ⟨u, hu⟩ := rep_sigma P x
  unfold unitIndex
  congr 2
  have hu' : ∀ y, (u : ℍ[ℚ, a, b]) * y ∈ (x.rep.mul P).carrier ↔ y ∈ (sigma P x).rep.carrier := hu
  have conj : ∀ v : ℍ[ℚ, a, b], (∀ y ∈ (sigma P x).rep.carrier, v * y ∈ (sigma P x).rep.carrier) ↔
      ∀ y ∈ x.rep.carrier, (u * v * (u⁻¹ : (ℍ[ℚ, a, b])ˣ)) * y ∈ x.rep.carrier := by
    intro v
    rw [stab_iff P p hp h x.rep]
    constructor
    · intro hv y hy
      have h1 : ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * y ∈ (sigma P x).rep.carrier := by
        rw [← hu, Units.mul_inv_cancel_left]; exact hy
      have h2 := (hu _).2 (hv _ h1)
      simpa only [mul_assoc] using h2
    · intro hv y hy
      have h1 := hv _ ((hu y).2 hy)
      rw [← hu]
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using h1
  refine Nat.card_congr ⟨fun v => ⟨u * v.1 * u⁻¹, ?_, ?_⟩, fun v => ⟨u⁻¹ * v.1 * u, ?_, ?_⟩, ?_, ?_⟩
  · have := (conj v.1).1 v.2.1
    simpa only [Units.val_mul] using this
  · have := (conj _).1 v.2.2
    simpa only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc] using this
  · refine (conj _).2 ?_
    have := v.2.1
    simpa only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using this
  · refine (conj _).2 ?_
    have := v.2.2
    simpa only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left,
      Units.mul_inv, mul_one] using this
  · intro v
    exact Subtype.ext (by simp [mul_assoc])
  · intro v
    exact Subtype.ext (by simp [mul_assoc])

end QMF

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_03242_c2.main := by
  intro a b ha hb N _ O hO P hP ε hG ψ hψ hψε hψc x hx
  classical
  have hfin : Finite (Cl O) := QMF.finite_cl ha hb O hO.1
  have := Fintype.ofFinite (Cl O)
  have hcusp : ∀ φ : Cl O → ℂ, IsCuspForm φ ↔ ∑ y, φ y / unitIndex y.rep = 0 := fun φ => by
    unfold IsCuspForm; rw [finsum_eq_sum_of_fintype]
  have hinv : ∀ p, p.Prime ∧ p ∣ N → ∀ y, sigma (P p) (sigma (P p) y) = y := fun p hp y =>
    QMF.sigma_sigma ha hb (P p) p hp.1.ne_zero (hP p hp.1 hp.2) y
  -- a form with a sign `-1` is a cusp form
  have hneg : ∀ φ : Cl O → ℂ, HasSigns P N ε φ → (∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ε p = -1) →
      IsCuspForm φ := by
    rintro φ hφ ⟨p, hp, hpN, hεp⟩
    rw [hcusp]
    let e : Cl O ≃ Cl O := ⟨sigma (P p), sigma (P p), hinv p ⟨hp, hpN⟩, hinv p ⟨hp, hpN⟩⟩
    have h1 := Equiv.sum_comp e (fun y => φ y / unitIndex y.rep)
    have h2 : ∀ y, φ (e y) / unitIndex (e y).rep = -(φ y / unitIndex y.rep) := fun y => by
      change φ (sigma (P p) y) / unitIndex (sigma (P p) y).rep = _
      rw [hφ p hp hpN y, QMF.unitIndex_sigma (P p) p hp.ne_zero (hP p hp hpN) y, hεp]
      push_cast
      ring
    simp only [h2, Finset.sum_neg_distrib] at h1
    have h3 : (2 : ℂ) * ∑ y, φ y / unitIndex y.rep = 0 := by linear_combination -h1
    simpa using h3
  have hψcusp : IsCuspForm ψ := hψc.elim id (hneg ψ hψε)
  obtain ⟨φ, ⟨hφ0, hφ⟩, hφc, hφε, hφK, hspan⟩ := hG
  obtain ⟨hψ0, hψe⟩ := hψ
  -- Hecke operators as linear maps
  have hT : ∀ n : {n : ℕ // 1 ≤ n}, ∃ T : (Cl O → ℂ) →ₗ[ℂ] (Cl O → ℂ), (∀ θ, T θ = hecke n.1 θ) ∧
      ∀ (τ : ℂ ≃ₐ[ℚ] ℂ) (θ : Cl O → ℂ),
        hecke n.1 (fun y => τ (θ y)) = fun y => τ (hecke n.1 θ y) := by
    intro n
    obtain ⟨s, hs⟩ := QMF.hecke_eq (O := O) n.1 n.2
    refine ⟨{ toFun := hecke n.1, map_add' := ?_, map_smul' := ?_ }, fun θ => rfl, ?_⟩
    · intro f g; funext y; simp only [Pi.add_apply, hs, Finset.sum_add_distrib]
    · intro c f; funext y; simp only [Pi.smul_apply, hs, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    · intro τ θ; funext y; simp only [hs, map_sum]
  choose T hT1 hT2 using hT
  choose μ hμ using hφ
  choose l hl using hψe
  have hconj : ∀ (τ : ℂ ≃ₐ[ℚ] ℂ) (n : {n : ℕ // 1 ≤ n}),
      T n (fun y => τ (φ y)) = τ (μ n.1 n.2) • fun y => τ (φ y) := by
    intro τ n
    rw [hT1, hT2, hμ n.1 n.2]
    funext y
    simp
  have hjoint := QMF.joint T {θ' : Cl O → ℂ | ∃ τ : ℂ ≃ₐ[ℚ] ℂ, θ' = fun x => τ (φ x)}
    (by rintro g ⟨τ, rfl⟩ n; exact ⟨_, hconj τ n⟩) (fun n => l n.1 n.2) ψ (hspan ψ hψcusp hψε)
    (fun n => by rw [hT1, hl n.1 n.2]; rfl)
  -- `ψ` is a multiple of one conjugate of `φ`
  have hφx : φ x = 0 := by
    have hex : ∃ τ₀ : ℂ ≃ₐ[ℚ] ℂ, ∀ n : {n : ℕ // 1 ≤ n}, τ₀ (μ n.1 n.2) = l n.1 n.2 := by
      by_contra hno
      have hempty : {g | g ∈ {θ' : Cl O → ℂ | ∃ τ : ℂ ≃ₐ[ℚ] ℂ, θ' = fun x => τ (φ x)} ∧
          ∀ i, T i g = l i.1 i.2 • g} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro g ⟨⟨τ, rfl⟩, hg⟩
        refine hno ⟨τ, fun n => ?_⟩
        have h1 := (hconj τ n).symm.trans (hg n)
        obtain ⟨y, hy⟩ := Function.ne_iff.1 hφ0
        have h2 := congrFun h1 y
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        exact mul_right_cancel₀ (by simpa using hy) h2
      rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hjoint
      exact hψ0 hjoint
    obtain ⟨τ₀, hτ₀⟩ := hex
    have hsub : {g | g ∈ {θ' : Cl O → ℂ | ∃ τ : ℂ ≃ₐ[ℚ] ℂ, θ' = fun x => τ (φ x)} ∧
        ∀ i, T i g = l i.1 i.2 • g} ⊆ {fun y => τ₀ (φ y)} := by
      rintro g ⟨⟨τ, rfl⟩, hg⟩
      have h3 : ∀ n : {n : ℕ // 1 ≤ n}, τ (μ n.1 n.2) = τ₀ (μ n.1 n.2) := by
        intro n
        rw [hτ₀ n]
        have h1 := (hconj τ n).symm.trans (hg n)
        obtain ⟨y, hy⟩ := Function.ne_iff.1 hφ0
        have h2 := congrFun h1 y
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        exact mul_right_cancel₀ (by simpa using hy) h2
      have h4 : heckeField φ ≤ IntermediateField.fixedField (Subgroup.zpowers (τ₀⁻¹ * τ)) := by
        unfold heckeField
        rw [IntermediateField.adjoin_le_iff]
        rintro c ⟨n, hn, hc⟩
        have hcμ : c = μ n hn := by
          obtain ⟨y, hy⟩ := Function.ne_iff.1 hφ0
          exact mul_right_cancel₀ hy (congrFun (hc.symm.trans (hμ n hn)) y)
        have hfix : (τ₀⁻¹ * τ) c = c := by
          rw [hcμ, AlgEquiv.mul_apply, h3 ⟨n, hn⟩]
          exact τ₀.symm_apply_apply _
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        intro g hg
        have hle : Subgroup.zpowers (τ₀⁻¹ * τ) ≤ MulAction.stabilizer (ℂ ≃ₐ[ℚ] ℂ) c := by
          rw [Subgroup.zpowers_le]; exact hfix
        exact hle hg
      rw [Set.mem_singleton_iff]
      funext y
      have h5 := (IntermediateField.mem_fixedField_iff _ _).1 (h4 (hφK y)) _
        (Subgroup.mem_zpowers (τ₀⁻¹ * τ))
      have h6 := congrArg τ₀ h5
      rw [AlgEquiv.mul_apply] at h6
      exact (τ₀.apply_symm_apply _).symm.trans h6
    have h7 := Submodule.span_mono hsub hjoint
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h7
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hψ0 hc.symm
    have h8 := congrFun hc x
    rw [hx] at h8
    simpa [hc0] using h8
  -- hence every form of `S^ε` vanishes at `x`
  have hall : ∀ θ : Cl O → ℂ, IsCuspForm θ → HasSigns P N ε θ → θ x = 0 := by
    intro θ h1 h2
    have h3 := hspan θ h1 h2
    clear h1 h2
    induction h3 using Submodule.span_induction with
    | mem t ht => obtain ⟨τ, rfl⟩ := ht; simp [hφx]
    | zero => rfl
    | add t t' _ _ h1 h2 => simp [h1, h2]
    | smul c t _ h1 => simp [h1]
  by_contra hnt
  by_cases hε : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ε p = -1
  · obtain ⟨f, hf1, hf2⟩ := QMF.path (fun p => p.Prime ∧ p ∣ N) (fun p => sigma (P p)) hinv ε x hnt
    have hfs : HasSigns P N ε f := fun p hp hpN y => hf2 p ⟨hp, hpN⟩ y
    have := hall f (hneg f hfs hε) hfs
    rw [hf1] at this
    exact one_ne_zero this
  · have hε1 : ∀ p : ℕ, p.Prime → p ∣ N → ε p = 1 := fun p hp hpN =>
      (Int.units_eq_one_or _).resolve_right fun h => hε ⟨p, hp, hpN, h⟩
    choose r hr0 hr using fun y : Cl O => QMF.unitIndex_pos ha hb y.rep
    let m₁ : ℂ := ∑ y : Cl O, 1 / unitIndex y.rep
    let m₂ : ℂ := ∑ y : Cl O, (Complex.normSq (ψ y) : ℂ) / unitIndex y.rep
    have hm₂ : m₂ ≠ 0 := by
      have e : m₂ = ((∑ y : Cl O, Complex.normSq (ψ y) / r y : ℝ) : ℂ) := by
        simp only [m₂, hr]; push_cast; rfl
      rw [e, Complex.ofReal_ne_zero]
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hψ0
      refine (Finset.sum_pos' (fun z _ => div_nonneg (Complex.normSq_nonneg _) (hr0 z).le)
        ⟨y, Finset.mem_univ _, div_pos (Complex.normSq_pos.2 hy) (hr0 y)⟩).ne'
    have h := hall (fun y => m₁ * (Complex.normSq (ψ y) : ℂ) - m₂) (by
      rw [hcusp]
      have e : ∀ y : Cl O, (m₁ * (Complex.normSq (ψ y) : ℂ) - m₂) / unitIndex y.rep =
          m₁ * ((Complex.normSq (ψ y) : ℂ) / unitIndex y.rep) - m₂ * (1 / unitIndex y.rep) :=
        fun y => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change m₁ * m₂ - m₂ * m₁ = 0
      ring) (by
      intro p hp hpN y
      simp only
      rw [hψε p hp hpN y, hε1 p hp hpN]
      simp)
    simp only [hx, map_zero, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero] at h
    exact hm₂ h
