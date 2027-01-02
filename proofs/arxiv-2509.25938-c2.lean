import OMAStatements.S_arxiv_2509_25938_c2
import Mathlib

namespace Pf250925938
open OMA.S_arxiv_2509_25938_c2

variable {K : Type} [DivisionRing K]

/-- conjugation by `u` and by `u⁻¹` preserves `R` -/
def Nrm (R : Subring K) (u : K) : Prop := ∀ r ∈ R, u * r * u⁻¹ ∈ R ∧ u⁻¹ * r * u ∈ R

lemma Nrm.mul {R : Subring K} {u v : K} (hu : Nrm R u) (hv : Nrm R v) : Nrm R (u * v) := by
  intro r hr
  constructor
  · have := (hu _ (hv r hr).1).1
    simpa [mul_assoc, mul_inv_rev] using this
  · have := (hv _ (hu r hr).2).2
    simpa [mul_assoc, mul_inv_rev] using this

lemma Nrm.inv {R : Subring K} {u : K} (hu : Nrm R u) : Nrm R u⁻¹ := by
  intro r hr
  have := hu r hr
  exact ⟨by simpa using this.2, by simpa using this.1⟩

lemma Nrm.one (R : Subring K) : Nrm R 1 := by intro r hr; simpa using hr

lemma Nrm.pow {R : Subring K} {u : K} (hu : Nrm R u) (n : ℕ) : Nrm R (u ^ n) := by
  induction n with
  | zero => simpa using Nrm.one R
  | succ n ih => rw [pow_succ]; exact ih.mul hu

lemma Nrm.zpow {R : Subring K} {u : K} (hu : Nrm R u) (n : ℤ) : Nrm R (u ^ n) := by
  cases n with
  | ofNat n => simpa using hu.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hu.pow _).inv

lemma conj_closure {S : Set K} {R : Subring K} {u : K} (hu : u ≠ 0)
    (h : ∀ g ∈ S, u * g * u⁻¹ ∈ R) : ∀ r ∈ Subring.closure S, u * r * u⁻¹ ∈ R := by
  intro r hr
  induction hr using Subring.closure_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | one => simp [hu]
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact R.add_mem ha hb
  | neg a _ ha => rw [mul_neg, neg_mul]; exact R.neg_mem ha
  | mul a b _ _ ha hb =>
    have : u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) := by
      simp [mul_assoc, hu]
    rw [this]; exact R.mul_mem ha hb

section
variable {m : ℕ} {ω : K} {y : Fin m → K}

lemma ω_mem : ω ∈ frozenRing ω y := Subring.subset_closure (by simp)
lemma ωi_mem : ω⁻¹ ∈ frozenRing ω y := Subring.subset_closure (by simp)
lemma y_mem (i) : y i ∈ frozenRing ω y := Subring.subset_closure (by simp)
lemma yi_mem (i) : (y i)⁻¹ ∈ frozenRing ω y := Subring.subset_closure (by simp)
lemma ωz_mem (c : ℤ) : ω ^ c ∈ frozenRing ω y := by
  cases c with
  | ofNat n => simpa using pow_mem ω_mem n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem ωi_mem _

lemma nrm_of (hω : ω ≠ 0) (hc : ∀ z : K, ω * z = z * ω) (hy : ∀ i, y i ≠ 0) {u : K} (hu : u ≠ 0)
    (h : ∀ i, ∃ c : ℤ, u * y i = ω ^ c * (y i * u)) : Nrm (frozenRing ω y) u := by
  have cz : ∀ (c : ℤ) (z : K), ω ^ c * z = z * ω ^ c := fun c z =>
    (Commute.zpow_left₀ (show Commute ω z from hc z) c)
  have ci : ∀ z : K, ω⁻¹ * z = z * ω⁻¹ := fun z => by simpa using cz (-1) z
  have e1 : ∀ i, ∃ c : ℤ, u * y i * u⁻¹ = ω ^ c * y i := by
    intro i; obtain ⟨c, hc'⟩ := h i
    exact ⟨c, by rw [hc']; simp [mul_assoc, hu]⟩
  have e2 : ∀ i, ∃ c : ℤ, u⁻¹ * y i * u = ω ^ c * y i := by
    intro i; obtain ⟨c, hc'⟩ := h i
    refine ⟨-c, ?_⟩
    have h3 : y i * u = ω ^ (-c) * (u * y i) := by
      rw [hc', ← mul_assoc, ← zpow_add₀ hω]; simp
    rw [mul_assoc, h3, ← mul_assoc, ← cz, mul_assoc, ← mul_assoc u⁻¹, inv_mul_cancel₀ hu, one_mul]
  have inv_of : ∀ (v : K) (i) (c : ℤ), v ≠ 0 → v * y i * v⁻¹ = ω ^ c * y i →
      v * (y i)⁻¹ * v⁻¹ ∈ frozenRing ω y := by
    intro v i c hv hh
    have : v * (y i)⁻¹ * v⁻¹ = (v * y i * v⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
    rw [this, hh, mul_inv_rev, ← zpow_neg]
    exact mul_mem (yi_mem i) (ωz_mem _)
  have gen : ∀ v : K, v ≠ 0 → (∀ i, ∃ c : ℤ, v * y i * v⁻¹ = ω ^ c * y i) →
      ∀ r ∈ frozenRing ω y, v * r * v⁻¹ ∈ frozenRing ω y := by
    intro v hv hh
    refine conj_closure hv ?_
    rintro g ((hg | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rcases hg with rfl | hg
      · rw [← hc, mul_assoc, mul_inv_cancel₀ hv, mul_one]; exact ω_mem
      · rw [Set.mem_singleton_iff] at hg
        rw [hg, ← ci, mul_assoc, mul_inv_cancel₀ hv, mul_one]; exact ωi_mem
    · obtain ⟨c, hc'⟩ := hh i
      rw [hc']; exact mul_mem (ωz_mem c) (y_mem i)
    · obtain ⟨c, hc'⟩ := hh i
      exact inv_of v i c hv hc'
  intro r hr
  refine ⟨gen u hu e1 r hr, ?_⟩
  have := gen u⁻¹ (inv_ne_zero hu) (by simpa using e2) r hr
  simpa using this
end

/-- left `R`-span of powers of `u` with exponents in `I` -/
abbrev sp (R : Subring K) (u : K) (I : Set ℤ) : Submodule R K :=
  Submodule.span R ((fun k : ℤ => u ^ k) '' I)

lemma sp_mono {R : Subring K} {u : K} {I J : Set ℤ} (h : I ⊆ J) : sp R u I ≤ sp R u J :=
  Submodule.span_mono (Set.image_mono h)

lemma sp_mul {R : Subring K} {u : K} (hu : u ≠ 0) (hn : Nrm R u) {I : Set ℤ}
    (hI : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) {f g : K} (hf : f ∈ sp R u I) (hg : g ∈ sp R u I) :
    f * g ∈ sp R u I := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    have : (r • a) * g = r • (a * g) := by simp [Subring.smul_def, mul_assoc]
    rw [this]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha =>
      have h1 := ((hn.zpow i) r.1 r.2).1
      have : (fun k : ℤ => u ^ k) i * (r • a) = (⟨_, h1⟩ : R) • ((fun k : ℤ => u ^ k) i * a) := by
        have : u ^ i ≠ 0 := zpow_ne_zero _ hu
        simp [Subring.smul_def, mul_assoc, this]
      rw [this]; exact Submodule.smul_mem _ _ ha
    | mem b hb =>
      obtain ⟨j, hj, rfl⟩ := hb
      exact Submodule.subset_span ⟨i + j, hI i hi j hj, by simp [zpow_add₀ hu]⟩

lemma closure_le_sp {R : Subring K} {u : K} (hu : u ≠ 0) (hn : Nrm R u) {I : Set ℤ}
    (hI : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (h0 : (0 : ℤ) ∈ I) {S : Set K} (hS : ∀ g ∈ S, g ∈ sp R u I) :
    ∀ f ∈ Subring.closure ((R : Set K) ∪ S), f ∈ sp R u I := by
  have h1 : (1 : K) ∈ sp R u I := Submodule.subset_span ⟨0, h0, by simp⟩
  intro f hf
  induction hf using Subring.closure_induction with
  | mem g hg =>
    rcases hg with hg | hg
    · have := Submodule.smul_mem (sp R u I) (⟨g, hg⟩ : R) h1
      simpa [Subring.smul_def] using this
    · exact hS g hg
  | zero => simp
  | one => exact h1
  | add a b _ _ ha hb => exact add_mem ha hb
  | neg a _ ha => exact neg_mem ha
  | mul a b _ _ ha hb => exact sp_mul hu hn hI ha hb

lemma sp_le {R : Subring K} {u : K} {I : Set ℤ} {A : Subring K} (hR : R ≤ A)
    (hI : ∀ i ∈ I, u ^ i ∈ A) : ∀ f ∈ sp R u I, f ∈ A := by
  intro f hf
  induction hf using Submodule.span_induction with
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact mul_mem (hR r.2) ha
  | mem a ha => obtain ⟨i, hi, rfl⟩ := ha; exact hI i hi

/-- clearing a left denominator does not change which powers of `x` occur -/
lemma clear {R : Subring K} {u : K} (hli : LinearIndependent R (fun k : ℤ => u ^ k)) {I : Set ℤ}
    {D g : K} (hD : D ∈ R) (hD0 : D ≠ 0) (hg : g ∈ sp R u Set.univ) (hDg : D * g ∈ sp R u I) :
    g ∈ sp R u I := by
  rw [Finsupp.mem_span_image_iff_linearCombination] at hg hDg ⊢
  obtain ⟨t, -, ht⟩ := hg
  obtain ⟨r, hr, hr'⟩ := hDg
  have e : (⟨D, hD⟩ : R) • t = r := by
    apply hli
    rw [hr', map_smul, ht]; rfl
  refine ⟨t, ?_, ht⟩
  rw [Finsupp.mem_supported'] at hr ⊢
  intro i hi
  have h1 := hr i hi
  rw [← e] at h1
  have h2 : D * (t i : K) = 0 := by
    have := congrArg Subtype.val h1
    simpa using this
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h hD0
  · exact Subtype.ext h

theorem core {R : Subring K} {x P : K} (hx : x ≠ 0) (hP : P ≠ 0) (nx : Nrm R x) (nP : Nrm R P)
    (hPR : P ∈ R) (hli : LinearIndependent R (fun k : ℤ => x ^ k)) (A : Subring K) (hRA : R ≤ A)
    (hxA : x ∈ A) (hxA' : P * x⁻¹ ∈ A) (f : K) (hf : f ∈ sp R x Set.univ)
    (hAT : ∀ a ∈ A, a ∈ sp R x Set.univ)
    (hf' : f ∈ sp R (P * x⁻¹) Set.univ) : f ∈ A := by
  set z := P * x⁻¹ with hz
  have hz0 : z ≠ 0 := mul_ne_zero hP (inv_ne_zero hx)
  have nz : Nrm R z := nP.mul nx.inv
  have hDR : ∀ j : ℕ, x ^ j * z ^ j ∈ R := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ((nx.pow (j + 1)) P hPR).1
      have : x ^ (j + 1) * z ^ (j + 1) = (x ^ (j + 1) * P * (x ^ (j + 1))⁻¹) * (x ^ j * z ^ j) := by
        rw [pow_succ' z, hz, pow_succ x]
        simp [mul_assoc, mul_inv_rev, hx]
      rw [this]; exact mul_mem h1 ih
  -- decomposition
  have dec : ∃ h ∈ A, ∃ g, f = h + g ∧ ∃ D ∈ R, D ≠ 0 ∧ Nrm R D ∧ D * g ∈ sp R x {i | 1 ≤ i} := by
    clear hf
    induction hf' using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, 0, by simp, 1, one_mem _, one_ne_zero, Nrm.one R, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨h1, h1A, g1, e1, D1, D1R, D10, nD1, hg1⟩ := ha
      obtain ⟨h2, h2A, g2, e2, D2, D2R, D20, nD2, hg2⟩ := hb
      refine ⟨h1 + h2, add_mem h1A h2A, g1 + g2, by rw [e1, e2]; abel, D1 * D2, mul_mem D1R D2R,
        mul_ne_zero D10 D20, nD1.mul nD2, ?_⟩
      have k1 := Submodule.smul_mem _ (⟨_, (nD1 D2 D2R).1⟩ : R) hg1
      have k2 := Submodule.smul_mem _ (⟨D1, D1R⟩ : R) hg2
      have := add_mem k1 k2
      convert this using 1
      simp [Subring.smul_def, mul_add, mul_assoc, D10]
    | smul r a _ ha =>
      obtain ⟨h1, h1A, g1, e1, D1, D1R, D10, nD1, hg1⟩ := ha
      refine ⟨r * h1, mul_mem (hRA r.2) h1A, r * g1, by rw [e1]; simp [Subring.smul_def, mul_add], D1, D1R, D10, nD1, ?_⟩
      have k1 := Submodule.smul_mem _ (⟨_, (nD1 r r.2).1⟩ : R) hg1
      convert k1 using 1
      simp [Subring.smul_def, mul_assoc, D10]
    | mem a ha =>
      obtain ⟨i, -, rfl⟩ := ha
      rcases le_or_gt 0 i with hi | hi
      · refine ⟨z ^ i, ?_, 0, by simp, 1, one_mem _, one_ne_zero, Nrm.one R, by simp⟩
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
        simpa using pow_mem hxA' n
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
        obtain rfl : i = -(n : ℤ) := by omega
        refine ⟨0, zero_mem _, z ^ (-(n : ℤ)), by simp, x ^ n * z ^ n, hDR n,
          mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hz0), (nx.pow n).mul (nz.pow n), ?_⟩
        refine Submodule.subset_span ⟨n, by simp; omega, ?_⟩
        simp [mul_assoc, hz0]
  obtain ⟨h, hA, g, rfl, D, DR, D0, -, hDg⟩ := dec
  have hg : g ∈ sp R x Set.univ := by
    have := sub_mem hf (hAT h hA)
    simpa using this
  have := clear hli DR D0 hg hDg
  refine add_mem hA (sp_le hRA ?_ g this)
  intro i hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by have : 1 ≤ i := hi; omega)
  simpa using pow_mem hxA n

end Pf250925938

open Pf250925938 OMA.S_arxiv_2509_25938_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938_c2.main := by
  intro K _ m s
  set R := frozenRing s.ω s.y with hR
  have nx : Nrm R s.x := nrm_of s.ω_ne s.ω_central s.y_ne s.x_ne s.x_comm
  have nP : Nrm R s.P := nrm_of s.ω_ne s.ω_central s.y_ne s.P_ne s.P_comm
  have hz0 : s.x' ≠ 0 := mul_ne_zero s.P_ne (inv_ne_zero s.x_ne)
  have nz : Nrm R s.x' := nP.mul nx.inv
  have uadd : ∀ a ∈ (Set.univ : Set ℤ), ∀ b ∈ (Set.univ : Set ℤ), a + b ∈ (Set.univ : Set ℤ) := by simp
  have pw : ∀ (u : K) (I : Set ℤ) (i : ℤ), i ∈ I → u ^ i ∈ sp R u I :=
    fun u I i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  have hx'T : s.x' ∈ sp R s.x Set.univ := by
    have := Submodule.smul_mem _ (⟨s.P, s.P_mem⟩ : R) (pw s.x Set.univ (-1) trivial)
    simpa [Subring.smul_def, RankOneSeed.x'] using this
  have hRA : ∀ S : Set K, R ≤ s.adjoin S := fun S r hr => Subring.subset_closure (Or.inl hr)
  have hSA : ∀ S : Set K, ∀ g ∈ S, g ∈ s.adjoin S := fun S g hg => Subring.subset_closure (Or.inr hg)
  have mono : ∀ (S : Set K) (B : Subring K), R ≤ B → (∀ g ∈ S, g ∈ B) → s.adjoin S ≤ B := by
    intro S B h1 h2
    refine Subring.closure_le.2 ?_
    rintro g (hg | hg)
    · exact h1 hg
    · exact h2 g hg
  have x'T : s.x' ∈ s.torus :=
    mul_mem (hRA _ s.P_mem) (hSA _ _ (by simp))
  have xT' : s.x ∈ s.torus' := by
    have h1 : s.x = s.x'⁻¹ * s.P := by simp [RankOneSeed.x', mul_inv_rev, mul_assoc, s.P_ne]
    rw [h1]; exact mul_mem (hSA _ _ (by simp)) (hRA _ s.P_mem)
  have hle : s.adjoin {s.x, s.x'} ≤ s.upper := by
    refine mono _ _ (le_inf (hRA _) (hRA _)) ?_
    rintro g (rfl | hg)
    · exact ⟨hSA _ _ (by simp), xT'⟩
    · rw [Set.mem_singleton_iff] at hg
      rw [hg]; exact ⟨x'T, hSA _ _ (by simp)⟩
  refine ⟨le_antisymm ?_ hle, hle (hSA _ _ (by simp)), ?_⟩
  · rintro f ⟨h1, h2⟩
    have g1 : f ∈ sp R s.x Set.univ := by
      refine closure_le_sp s.x_ne nx uadd trivial ?_ f h1
      rintro g (rfl | hg)
      · simpa using pw s.x Set.univ 1 trivial
      · rw [Set.mem_singleton_iff] at hg
        rw [hg]; simpa using pw s.x Set.univ (-1) trivial
    have g2 : f ∈ sp R s.x' Set.univ := by
      refine closure_le_sp hz0 nz uadd trivial ?_ f h2
      rintro g (rfl | hg)
      · simpa using pw s.x' Set.univ 1 trivial
      · rw [Set.mem_singleton_iff] at hg
        rw [hg]; simpa using pw s.x' Set.univ (-1) trivial
    refine core s.x_ne s.P_ne nx nP s.P_mem s.indep _ (hRA _) (hSA _ _ (by simp)) (hSA _ _ (by simp [RankOneSeed.x'])) f g1 ?_ g2
    intro a ha
    refine closure_le_sp s.x_ne nx uadd trivial ?_ a ha
    rintro g (rfl | hg)
    · simpa using pw s.x Set.univ 1 trivial
    · rw [Set.mem_singleton_iff] at hg
      rw [hg]; exact hx'T
  · intro h
    have g1 : s.x' ∈ sp R s.x {i | 0 ≤ i} := by
      refine closure_le_sp (I := {i : ℤ | 0 ≤ i}) s.x_ne nx (by intro a ha b hb; simp only [Set.mem_setOf_eq] at *; omega) (by simp) ?_ _ h
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      rw [hg]; simpa using pw s.x {i | 0 ≤ i} 1 (by simp)
    have g2 : s.x ^ (-1 : ℤ) ∈ sp R s.x {i | 0 ≤ i} := by
      refine clear s.indep s.P_mem s.P_ne (pw _ _ _ trivial) ?_
      simpa [RankOneSeed.x'] using g1
    have := s.indep.notMem_span_image (s := {i : ℤ | 0 ≤ i}) (x := -1) (by simp)
    exact this g2
