import OMAReductions.R_DescartesNumber_descartes_number_unique_R3
import Mathlib

/-
Proof of `DescartesNumber.descartes_number_unique.R3.H2`: no `3`-coprime Descartes factorization
`(m, w)` can have `m` supported on at most four distinct primes (`m.primeFactors.card ≤ 4`),
since `(5/4) * (7/6) * (11/10) * (13/12) = 5005 / 2880 < 9 / 5`.
-/

open scoped ArithmeticFunction.sigma

private lemma prime_ratio_step {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 1 ≤ b := by omega
  have ha1 : 1 ≤ a := by omega
  zify [ha1, hb]
  nlinarith

private lemma prod_bound_four {S : Finset ℕ} (hcard : S.card ≤ 4)
    (hge5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) :
    2880 * (∏ p ∈ S, p) ≤ 5005 * (∏ p ∈ S, (p - 1)) := by
  let k := S.card
  let e : Fin k ↪o ℕ := S.orderEmbOfFin rfl
  let q : Fin 4 → ℕ := ![5, 7, 11, 13]
  have hmem : ∀ i : Fin k, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hqe : ∀ i : Fin k, q ⟨i.1, by omega⟩ ≤ e i := by
    intro i
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    have h0 : 5 ≤ e ⟨0, hk_pos⟩ := (hge5 _ (hmem ⟨0, hk_pos⟩)).2
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simpa [q] using h0
    · have hlt : e ⟨0, by omega⟩ < e ⟨1, hiv⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hpr := (hge5 _ (hmem ⟨1, hiv⟩)).1
      have hne6 : e ⟨1, hiv⟩ ≠ 6 := by intro h; rw [h] at hpr; exact absurd hpr (by decide)
      change 7 ≤ e ⟨1, hiv⟩
      omega
    · have hlt0 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hpr1 := (hge5 _ (hmem ⟨1, by omega⟩)).1
      have hne6 : e ⟨1, by omega⟩ ≠ 6 := by intro h; rw [h] at hpr1; exact absurd hpr1 (by decide)
      have h1 : 7 ≤ e ⟨1, by omega⟩ := by omega
      have hlt1 : e ⟨1, by omega⟩ < e ⟨2, hiv⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hpr2 := (hge5 _ (hmem ⟨2, hiv⟩)).1
      have hne8 : e ⟨2, hiv⟩ ≠ 8 := by intro h; rw [h] at hpr2; exact absurd hpr2 (by decide)
      have hne9 : e ⟨2, hiv⟩ ≠ 9 := by intro h; rw [h] at hpr2; exact absurd hpr2 (by decide)
      have hne10 : e ⟨2, hiv⟩ ≠ 10 := by intro h; rw [h] at hpr2; exact absurd hpr2 (by decide)
      change 11 ≤ e ⟨2, hiv⟩
      omega
    · have hlt0 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hpr1 := (hge5 _ (hmem ⟨1, by omega⟩)).1
      have hne6 : e ⟨1, by omega⟩ ≠ 6 := by intro h; rw [h] at hpr1; exact absurd hpr1 (by decide)
      have h1 : 7 ≤ e ⟨1, by omega⟩ := by omega
      have hlt1 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hpr2 := (hge5 _ (hmem ⟨2, by omega⟩)).1
      have hne8 : e ⟨2, by omega⟩ ≠ 8 := by intro h; rw [h] at hpr2; exact absurd hpr2 (by decide)
      have hne9 : e ⟨2, by omega⟩ ≠ 9 := by intro h; rw [h] at hpr2; exact absurd hpr2 (by decide)
      have hne10 : e ⟨2, by omega⟩ ≠ 10 := by intro h; rw [h] at hpr2; exact absurd hpr2 (by decide)
      have h2 : 11 ≤ e ⟨2, by omega⟩ := by omega
      have hlt2 : e ⟨2, by omega⟩ < e ⟨3, hiv⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hpr3 := (hge5 _ (hmem ⟨3, hiv⟩)).1
      have hne12 : e ⟨3, hiv⟩ ≠ 12 := by intro h; rw [h] at hpr3; exact absurd hpr3 (by decide)
      change 13 ≤ e ⟨3, hiv⟩
      omega
  have hS_prod : ∏ p ∈ S, p = ∏ i : Fin k, e i := by
    rw [← Finset.prod_image (f := fun x => x) (g := fun i : Fin k => e i) (fun i _ j _ hij => e.injective hij)]
    congr 1
    ext x
    simp [e]
  have hS_sub : ∏ p ∈ S, (p - 1) = ∏ i : Fin k, (e i - 1) := by
    rw [← Finset.prod_image (f := fun x => x - 1) (g := fun i : Fin k => e i) (fun i _ j _ hij => e.injective hij)]
    congr 1
    ext x
    simp [e]
  rw [hS_prod, hS_sub]
  have hstep : (∏ i : Fin k, e i) * (∏ i : Fin k, (q ⟨i.1, by omega⟩ - 1)) ≤
      (∏ i : Fin k, q ⟨i.1, by omega⟩) * (∏ i : Fin k, (e i - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun i _ => ?_
    have hq2 : 2 ≤ q ⟨i.1, by omega⟩ := by
      rcases i with ⟨iv, hiv⟩
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [q]
    exact prime_ratio_step hq2 (hqe i)
  have hsplit_q : ∀ f : Fin 4 → ℕ,
      (∏ j : Fin 4, f j) =
        (∏ i : Fin k, f ⟨i.1, by omega⟩) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), f j) := by
    intro f
    have hpart : (∏ j : Fin 4, f j) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => j.1 < k), f j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => ¬ j.1 < k), f j) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 4 => j.1 < k) f).symm
    rw [hpart]
    congr 1
    · refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro i _
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
      · intro _ _; rfl
    · congr 1
      ext j
      simp [not_lt]
  have h2880 : ∏ j : Fin 4, (q j - 1) = 2880 := by decide
  have h5005 : ∏ j : Fin 4, q j = 5005 := by decide
  have htail_le : ∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), (q j - 1) ≤
      ∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), q j :=
    Finset.prod_le_prod' fun j _ => Nat.sub_le (q j) 1
  rw [← h2880, ← h5005, hsplit_q (fun j => q j - 1), hsplit_q q]
  calc ((∏ i : Fin k, (q ⟨i.1, by omega⟩ - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), (q j - 1))) * (∏ i : Fin k, e i)
      = ((∏ i : Fin k, e i) * (∏ i : Fin k, (q ⟨i.1, by omega⟩ - 1))) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), (q j - 1)) := by ring
    _ ≤ ((∏ i : Fin k, q ⟨i.1, by omega⟩) * (∏ i : Fin k, (e i - 1))) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), q j) :=
      Nat.mul_le_mul hstep htail_le
    _ = ((∏ i : Fin k, q ⟨i.1, by omega⟩) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 4 => k ≤ j.1), q j)) * (∏ i : Fin k, (e i - 1)) := by
      ring

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R3.H2 := by
  intro m w hf hab h3nd hcard
  rcases hf with ⟨hw_comp, hodd, _, heq⟩
  have hodd_m : Odd m := (Nat.odd_mul.mp hodd).1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hodd_m
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    subst hm1
    simp at heq
    have := hw_comp.1
    omega
  have hprod := OMA.R_DescartesNumber_descartes_number_unique_R3.sigma_mul_prod_sub_one_lt hm_gt1
  have hge5 : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hpd with ⟨c, hc⟩
      rcases hodd_m with ⟨u, hu⟩
      omega
    have hp3 : p ≠ 3 := by intro h3; subst h3; exact h3nd hpd
    have hp4 : p ≠ 4 := by intro h4; subst h4; exact absurd hpr (by decide)
    have := hpr.two_le
    exact ⟨hpr, by omega⟩
  have hbound := prod_bound_four hcard hge5
  have hsub_pos : 0 < ∏ p ∈ m.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (hge5 p hp).1.one_lt
  have h1 : 9 * 2880 * m * (∏ p ∈ m.primeFactors, (p - 1)) ≤
      5 * 2880 * (σ 1 m * (∏ p ∈ m.primeFactors, (p - 1))) := by nlinarith
  have h2 : 5 * 2880 * (σ 1 m * (∏ p ∈ m.primeFactors, (p - 1))) <
      5 * 2880 * (m * (∏ p ∈ m.primeFactors, p)) :=
    Nat.mul_lt_mul_of_pos_left hprod (by decide)
  have h3 : 5 * 2880 * (m * (∏ p ∈ m.primeFactors, p)) ≤
      5 * 5005 * m * (∏ p ∈ m.primeFactors, (p - 1)) := by nlinarith
  have hlt : 25920 * (m * (∏ p ∈ m.primeFactors, (p - 1))) <
      25025 * (m * (∏ p ∈ m.primeFactors, (p - 1))) := by linarith
  have hmp_pos : 0 < m * (∏ p ∈ m.primeFactors, (p - 1)) := Nat.mul_pos hm_pos hsub_pos
  nlinarith
