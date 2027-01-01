import OMAStatements.S_arxiv_1811_06102_c2
import Mathlib


open OMA.S_arxiv_1811_06102_c2

namespace Lat

def L (a b c : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {v | ∃ x y : ℤ, v = (a * x + b * y, c * y)}
  zero_mem' := ⟨0, 0, by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by ext <;> simp <;> ring⟩
  neg_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨-x, -y, by ext <;> simp <;> ring⟩

theorem mem_L {a b c : ℤ} {v : ℤ × ℤ} : v ∈ L a b c ↔ ∃ x y : ℤ, v = (a * x + b * y, c * y) := Iff.rfl

noncomputable def f (a b c : ℤ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun v := (a * v.1 + b * v.2, c * v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' r v := by ext <;> simp <;> ring

theorem index_L (a b c : ℤ) (ha : 0 < a) (hc : 0 < c) : (L a b c).index = (a * c).natAbs := by
  have hinj : Function.Injective (f a b c) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
    have h2 : y = y' := mul_left_cancel₀ hc.ne' h.2
    subst h2
    have h1 : x = x' := mul_left_cancel₀ ha.ne' (by linarith [h.1])
    rw [h1]
  have := Submodule.natAbs_det_equiv (LinearMap.range (f a b c)) (LinearEquiv.ofInjective _ hinj)
  have h2 : (LinearMap.range (f a b c)).subtype ∘ₗ
      ((LinearEquiv.ofInjective _ hinj : (ℤ × ℤ) ≃ₗ[ℤ] LinearMap.range (f a b c)) :
        (ℤ × ℤ) →ₗ[ℤ] LinearMap.range (f a b c)) = f a b c := by
    ext <;> rfl
  have hL : L a b c = (LinearMap.range (f a b c)).toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨x, y, rfl⟩; exact ⟨(x, y), rfl⟩
    · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨x, y, rfl⟩
  rw [hL]
  refine Eq.trans this.symm ?_
  congr 1
  refine (congrArg LinearMap.det h2).trans ?_
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℤ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, f]

theorem exists_hnf (M : AddSubgroup (ℤ × ℤ)) (hM : M.index ≠ 0) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < c ∧ 0 ≤ b ∧ b < a ∧ M = L a b c := by
  have hd : ∀ v : ℤ × ℤ, (M.index : ℤ) • v ∈ M := fun v => by
    have := M.nsmul_index_mem v
    simpa using this
  have hpos : (0:ℤ) < M.index := by exact_mod_cast Nat.pos_of_ne_zero hM
  obtain ⟨c₀, hc₀⟩ := Int.subgroup_cyclic (M.map (AddMonoidHom.snd ℤ ℤ))
  obtain ⟨a₀, ha₀⟩ := Int.subgroup_cyclic (M.comap (AddMonoidHom.inl ℤ ℤ))
  have hc₁ : ∀ q : ℤ, (∃ p, (p, q) ∈ M) ↔ |c₀| ∣ q := by
    intro q
    rw [abs_dvd, ← Int.mem_zmultiples_iff, ← AddSubgroup.zmultiples_eq_closure] at *
    rw [← hc₀]; simp
  have ha₁ : ∀ p : ℤ, (p, 0) ∈ M ↔ |a₀| ∣ p := by
    intro p
    rw [abs_dvd, ← Int.mem_zmultiples_iff, ← AddSubgroup.zmultiples_eq_closure] at *
    rw [← ha₀]; simp
  have hc : 0 < |c₀| := by
    have := (hc₁ M.index).1 ⟨0, by simpa using hd (0, 1)⟩
    rcases (abs_nonneg c₀).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_dvd_iff] at this; omega
  have ha : 0 < |a₀| := by
    have := (ha₁ M.index).1 (by simpa using hd (1, 0))
    rcases (abs_nonneg a₀).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_dvd_iff] at this; omega
  generalize |a₀| = a at *
  generalize |c₀| = c at *
  obtain ⟨b₀, hb₀⟩ := (hc₁ c).2 dvd_rfl
  have hb : (b₀ % a, c) ∈ M := by
    have h1 : (a * (b₀ / a), (0:ℤ)) ∈ M := (ha₁ _).2 (dvd_mul_right _ _)
    have := M.sub_mem hb₀ h1
    have e : (b₀, c) - (a * (b₀ / a), (0:ℤ)) = (b₀ % a, c) := by
      ext
      · simp [Int.emod_def]
      · simp
    rwa [e] at this
  refine ⟨a, b₀ % a, c, ha, hc, Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha, ?_⟩
  generalize b₀ % a = b at *
  ext ⟨p, q⟩
  rw [mem_L]
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (hc₁ q).1 ⟨p, h⟩
    have h1 := M.sub_mem h (M.zsmul_mem hb y)
    have e : (p, c * y) - y • (b, c) = (p - b * y, 0) := by ext <;> simp <;> ring
    rw [e, ha₁] at h1
    obtain ⟨x, hx⟩ := h1
    exact ⟨x, y, by ext <;> simp; linarith⟩
  · rintro ⟨x, y, h⟩
    rw [h]
    have h1 : (a * x, (0:ℤ)) ∈ M := (ha₁ _).2 (dvd_mul_right _ _)
    have := M.add_mem h1 (M.zsmul_mem hb y)
    have e : (a * x, (0:ℤ)) + y • (b, c) = (a * x + b * y, c * y) := by ext <;> simp <;> ring
    rwa [e] at this

theorem L_inj {a b c a' b' c' : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : 0 ≤ b) (hba : b < a)
    (ha' : 0 < a') (hc' : 0 < c') (hb' : 0 ≤ b') (hba' : b' < a') (h : L a b c = L a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have key : ∀ {a b c a' b' c' : ℤ}, 0 < a → 0 < c → 0 < a' → 0 < c' → L a b c = L a' b' c' →
      a' ∣ a ∧ c' ∣ c := by
    intro a b c a' b' c' ha hc ha' hc' h
    have h1 : (a, (0:ℤ)) ∈ L a' b' c' := by rw [← h]; exact ⟨1, 0, by simp⟩
    have h2 : (b, c) ∈ L a' b' c' := by rw [← h]; exact ⟨0, 1, by simp⟩
    obtain ⟨x, y, e⟩ := h1
    obtain ⟨x2, y2, e2⟩ := h2
    simp only [Prod.mk.injEq] at e e2
    have : y = 0 := by
      rcases mul_eq_zero.1 e.2.symm with h | h
      · omega
      · exact h
    subst this
    exact ⟨⟨x, by linarith [e.1]⟩, ⟨y2, e2.2⟩⟩
  obtain ⟨d1, d2⟩ := key ha hc ha' hc' h
  obtain ⟨d3, d4⟩ := key ha' hc' ha hc h.symm
  have ea := Int.dvd_antisymm ha.le ha'.le d3 d1
  have ec := Int.dvd_antisymm hc.le hc'.le d4 d2
  subst ea ec
  refine ⟨rfl, ?_, rfl⟩
  have h2 : (b, c) ∈ L a b' c := by rw [← h]; exact ⟨0, 1, by simp⟩
  obtain ⟨x, y, e⟩ := h2
  simp only [Prod.mk.injEq] at e
  have : y = 1 := by
    have : c * y = c * 1 := by linarith [e.2]
    exact mul_left_cancel₀ hc.ne' this
  subst this
  have hx : x = 0 := by
    by_contra hx
    rcases lt_or_gt_of_ne hx with h | h
    · nlinarith [e.1]
    · nlinarith [e.1]
  subst hx; linarith [e.1]

theorem exists_inv (N c : ℕ) (h : Nat.Coprime c N) : ∃ y : ℤ, (N : ℤ) ∣ c * y - 1 := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show Int.gcd (c:ℤ) N = 1 by simpa using h)
  exact ⟨u, -v, by linear_combination huv⟩

noncomputable def yy (N c : ℕ) : ℤ := by
  classical exact if h : Nat.Coprime c N then (exists_inv N c h).choose else 0

theorem yy_spec {N c : ℕ} (h : Nat.Coprime c N) : (N : ℤ) ∣ c * yy N c - 1 := by
  rw [yy, dif_pos h]; exact (exists_inv N c h).choose_spec

def cls (N : ℕ) (M : AddSubgroup (ℤ × ℤ)) (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {u | ∃ m ∈ M, u = v + (N : ℤ) • m}

theorem cls_eq {N : ℕ} {M : AddSubgroup (ℤ × ℤ)} {v w : ℤ × ℤ} :
    cls N M v = cls N M w ↔ ∃ m ∈ M, v = w + (N : ℤ) • m := by
  constructor
  · intro h
    have : v ∈ cls N M v := ⟨0, M.zero_mem, by simp⟩
    rw [h] at this; exact this
  · rintro ⟨m, hm, rfl⟩
    ext u
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨m + n, M.add_mem hm hn, by rw [smul_add]; abel⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n - m, M.sub_mem hn hm, by rw [smul_sub]; abel⟩

noncomputable def par (N d : ℕ) (x : Σ _ : ℕ, ℕ) : AddSubgroup (ℤ × ℤ) × Set (ℤ × ℤ) :=
  let M := L (d / x.1 : ℕ) ((x.2 * N : ℤ) % (d / x.1 : ℕ)) x.1
  (M, cls N M (yy N x.1 * (x.2 * N), x.1 * yy N x.1))

def idx (N d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (d.divisors.filter fun c => Nat.Coprime c N).sigma fun c => Finset.range (d / c)

theorem mem_zero {a b c p : ℤ} (hc : 0 < c) : (p, (0:ℤ)) ∈ L a b c ↔ a ∣ p := by
  constructor
  · rintro ⟨x, y, e⟩
    simp only [Prod.mk.injEq] at e
    have : y = 0 := by
      rcases mul_eq_zero.1 e.2.symm with h | h
      · omega
      · exact h
    subst this
    exact ⟨x, by linarith [e.1]⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, 0, by simp⟩

theorem cop_of_dvd {N : ℕ} {c : ℕ} {y : ℤ} (h : (N : ℤ) ∣ c * y - 1) : Nat.Coprime c N := by
  obtain ⟨t, ht⟩ := h
  have : IsCoprime (c : ℤ) (N : ℤ) := ⟨y, -t, by linear_combination ht⟩
  exact Nat.isCoprime_iff_coprime.1 this

theorem par_inj (N d : ℕ) (hN : 0 < N) (hd : 0 < d) : Set.InjOn (par N d) (idx N d) := by
  rintro ⟨c, k⟩ h ⟨c', k'⟩ h' e
  simp only [idx, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Nat.mem_divisors,
    Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at h h'
  obtain ⟨⟨⟨hcd, -⟩, hcN⟩, hk⟩ := h
  obtain ⟨⟨⟨hcd', -⟩, hcN'⟩, hk'⟩ := h'
  have hc := Nat.pos_of_dvd_of_pos hcd hd
  have hc' := Nat.pos_of_dvd_of_pos hcd' hd
  have ha : (0:ℤ) < (d / c : ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd hcd) hc
  have ha' : (0:ℤ) < (d / c' : ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd hcd') hc'
  simp only [par, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  obtain ⟨-, hb, ecc⟩ := L_inj ha (by exact_mod_cast hc) (Int.emod_nonneg _ ha.ne')
    (Int.emod_lt_of_pos _ ha) ha' (by exact_mod_cast hc') (Int.emod_nonneg _ ha'.ne')
    (Int.emod_lt_of_pos _ ha') e1
  have ecc' : c = c' := by exact_mod_cast ecc
  subst ecc'
  rw [← e1, cls_eq] at e2
  obtain ⟨⟨m1, m2⟩, hm, e3⟩ := e2
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul] at e3
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm2 : m2 = 0 := by
    have : (N : ℤ) * m2 = 0 := by linarith [e3.2]
    exact (mul_eq_zero.1 this).resolve_left hNz
  subst hm2
  rw [mem_zero (by exact_mod_cast hc)] at hm
  have hm1 : m1 = yy N c * (k - k') := by
    apply mul_left_cancel₀ hNz; linear_combination -e3.1
  rw [hm1] at hm
  have h2 : ((d / c : ℕ) : ℤ) ∣ N * (k - k') := by
    have := Int.ModEq.dvd (show (k' * N : ℤ) ≡ k * N [ZMOD (d / c : ℕ)] from hb.symm)
    rwa [show (k * N : ℤ) - k' * N = N * (k - k') by ring] at this
  obtain ⟨t, ht⟩ := yy_spec hcN
  have h3 : ((d / c : ℕ) : ℤ) ∣ (k : ℤ) - k' := by
    have := dvd_sub (hm.mul_left (c:ℤ)) (h2.mul_left t)
    have e : (c:ℤ) * (yy N c * (k - k')) - t * (N * (k - k')) = k - k' := by
      linear_combination ((k:ℤ) - k') * ht
    rwa [e] at this
  have h4 : (k : ℤ) - k' = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h3
    rw [abs_lt]; constructor <;> push_cast at * <;> omega
  have : k = k' := by omega
  rw [this]

theorem par_image (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    par N d '' (idx N d) = markedIsogenies N d := by
  ext ⟨M, C⟩
  constructor
  · rintro ⟨⟨c, k⟩, h, e⟩
    simp only [idx, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Nat.mem_divisors,
      Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at h
    obtain ⟨⟨⟨hcd, -⟩, hcN⟩, hk⟩ := h
    have hc := Nat.pos_of_dvd_of_pos hcd hd
    have ha : (0:ℤ) < (d / c : ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd hcd) hc
    simp only [par, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨?_, (yy N c * (k * N), c * yy N c), ?_, ?_, ?_, rfl⟩
    · change (L _ _ _).index = d
      rw [index_L _ _ _ ha (by exact_mod_cast hc), ← Nat.cast_mul, Int.natAbs_natCast]
      exact Nat.div_mul_cancel hcd
    · refine ⟨yy N c * ((k * N : ℤ) / (d / c : ℕ)), yy N c, ?_⟩
      have := Int.emod_add_mul_ediv (k * N : ℤ) (d / c : ℕ)
      ext
      · simp only; linear_combination -(yy N c) * this
      · rfl
    · exact ⟨yy N c * k, by simp only; ring⟩
    · exact yy_spec hcN
  · rintro ⟨hM, v, hv, h1, h2, hC⟩
    simp only at hM hv hC
    obtain ⟨a, b, c, ha, hc, hb, hba, rfl⟩ := exists_hnf M (by rw [hM]; exact hd.ne')
    rw [index_L _ _ _ ha hc] at hM
    lift a to ℕ using ha.le
    lift c to ℕ using hc.le
    rw [← Nat.cast_mul, Int.natAbs_natCast] at hM
    have hcp : 0 < c := by exact_mod_cast hc
    have hda : d / c = a := by rw [← hM]; exact Nat.mul_div_cancel _ hcp
    obtain ⟨x, y', rfl⟩ := hv
    simp only at h1 h2
    have hcN : Nat.Coprime c N := cop_of_dvd h2
    obtain ⟨t, ht⟩ := yy_spec hcN
    obtain ⟨t', ht'⟩ := h2
    obtain ⟨s, hs⟩ := h1
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    -- the number k₀ with k₀ N = a c x + b
    have hk0 : ((a:ℤ) * (c * x) + b) = (c * s - b * t') * N := by linear_combination (c:ℤ) * hs - b * ht'
    set k0 : ℤ := c * s - b * t' with hk0d
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = k0 % a := ⟨(k0 % a).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ ha.ne')⟩
    have hka : k < a := by
      have := Int.emod_lt_of_pos k0 ha
      rw [← hk] at this; exact_mod_cast this
    have hk2 := Int.emod_add_mul_ediv k0 a
    rw [← hk] at hk2
    have hbk : (k * N : ℤ) % a = b := by
      have : (k * N : ℤ) = b + a * (c * x - k0 / a * N) := by linear_combination (N:ℤ) * hk2 - hk0
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb hba]
    refine ⟨⟨c, k⟩, ?_, ?_⟩
    · simp only [idx, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Nat.mem_divisors,
        Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      exact ⟨⟨⟨⟨a, by rw [← hM]; ring⟩, hd.ne'⟩, hcN⟩, by rw [hda]; exact hka⟩
    · simp only [par, hda, hbk, Prod.mk.injEq, true_and]
      rw [hC]
      refine cls_eq.2 ?_
      -- yy - y' is a multiple of N
      have hy : yy N c - y' = N * (yy N c * (-t') + t * y') := by
        linear_combination y' * ht - yy N c * ht'
      set w := yy N c * (-t') + t * y'
      refine ⟨(a * (t * x - yy N c * (k0 / a)) + b * w, c * w), ⟨_, _, rfl⟩, ?_⟩
      ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linear_combination (yy N c) * N * hk2 - yy N c * hk0 + a * x * ht + b * hy
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linear_combination (c:ℤ) * hy

open ArithmeticFunction.Moebius ArithmeticFunction.sigma in
theorem arith (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    (∑ c ∈ d.divisors.filter (fun c => Nat.Coprime c N), ((d / c : ℕ) : ℤ)) =
      ∑ m ∈ (Nat.gcd N d).divisors, μ m * (σ 1 (d / m) : ℤ) := by
  have h1 : ∀ c ∈ d.divisors, (if Nat.Coprime c N then ((d / c : ℕ) : ℤ) else 0) =
      ∑ m ∈ (Nat.gcd N d).divisors, if m ∣ c then μ m * ((d / c : ℕ) : ℤ) else 0 := by
    intro c hc
    rw [Nat.mem_divisors] at hc
    have h2 : (Nat.gcd N d).divisors.filter (fun m => m ∣ c) = (Nat.gcd c N).divisors := by
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have : Nat.gcd N d ≠ 0 := Nat.gcd_ne_zero_left hN.ne'
      have h' : Nat.gcd c N ≠ 0 := Nat.gcd_ne_zero_right hN.ne'
      constructor
      · rintro ⟨⟨⟨a, b⟩, _⟩, e⟩; exact ⟨⟨e, a⟩, h'⟩
      · rintro ⟨⟨a, b⟩, _⟩; exact ⟨⟨⟨b, a.trans hc.1⟩, this⟩, a⟩
    rw [← Finset.sum_filter, h2, ← Finset.sum_mul]
    have h3 := congrArg (fun F => F (Nat.gcd c N)) ArithmeticFunction.coe_zeta_mul_moebius
    simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h3
    rw [h3]
    unfold Nat.Coprime
    split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Nat.mem_divisors, Nat.dvd_gcd_iff] at hm
  obtain ⟨⟨hmN, e, rfl⟩, -⟩ := hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmN hN
  have he0 : 0 < e := Nat.pos_of_mul_pos_left hd
  have hs : σ 1 e = ∑ c ∈ e.divisors, e / c := by
    rw [ArithmeticFunction.sigma_one_apply]; exact (Nat.sum_div_divisors e fun x => x).symm
  rw [Nat.mul_div_cancel_left _ hm0, hs, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c _ => m * c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Nat.mem_divisors] at hc
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left m hc.1, hd.ne'⟩, dvd_mul_right _ _⟩
  · intro c _ c' _ h; exact Nat.eq_of_mul_eq_mul_left hm0 h
  · intro c hc
    simp only [Finset.mem_filter, Nat.mem_divisors] at hc
    obtain ⟨⟨h1, h2⟩, c', rfl⟩ := hc
    exact ⟨c', by rw [Nat.mem_divisors]; exact ⟨Nat.dvd_of_mul_dvd_mul_left hm0 h1, he0.ne'⟩, rfl⟩
  · intro c _
    rw [Nat.mul_div_mul_left _ _ hm0]

end Lat

open Lat in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06102_c2.main := by
  intro N d hN hd
  rw [← par_image N d hN hd]
  refine ⟨(idx N d).finite_toSet.image _, ?_⟩
  rw [(par_inj N d hN hd).ncard_image, Set.ncard_coe_finset, ← arith N d hN hd, idx,
    Finset.card_sigma]
  simp
