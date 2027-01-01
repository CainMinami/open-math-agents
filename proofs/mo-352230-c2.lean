import OMAStatements.S_mo_352230_c2

open Matrix Polynomial Filter Topology OMA.S_mo_352230_c2

namespace Spectra
noncomputable section
variable {n : ℕ}

def perm [NeZero n] (r : Fin n) : Block n :=
  Matrix.of fun i j => if i + j = r then 1 else 0

lemma invol [NeZero n] (r : Fin n) : perm r * perm r = 1 := by
  ext i j
  simp only [mul_apply, perm, of_apply, ite_mul, one_mul, zero_mul,
    ← eq_sub_iff_add_eq', Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply]
  simp [eq_comm]

lemma spectrum (P : Block n) (hp : P.transpose = P) (hq : P * P = 1) (x : ℝ) :
    (chain (x • P)).charpoly = (X - C x)^n * (X - C (-x))^n := by
  let H := fromBlocks (1 : Block n) P P (-1)
  let D := fromBlocks (x • (1 : Block n)) (0 : Block n) (0 : Block n) ((-x) • (1 : Block n))
  have hh : H * H = (2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) _ ℝ) := by
    simp [H, fromBlocks_multiply, hq, two_smul, ← fromBlocks_one, fromBlocks_add]
  have hi : H * ((2 : ℝ)⁻¹ • H) = 1 := by
    rw [Matrix.mul_smul, hh, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have ha : chain (x • P) * H = H * D := by
    simp [chain, H, D, fromBlocks_multiply, transpose_smul, hp,
      hq]
  have hd (y : ℝ) : y • (1 : Block n) = diagonal (fun _ => y) := by
    ext i j
    simp [one_apply, diagonal_apply]
  calc
    _ = ((chain (x • P) * H) * ((2 : ℝ)⁻¹ • H)).charpoly := by rw [mul_assoc, hi, mul_one]
    _ = D.charpoly := by
      rw [ha, charpoly_mul_comm, ← mul_assoc, Matrix.smul_mul, hh,
        inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    _ = _ := by
      simp [D, hd, fromBlocks_diagonal, charpoly_diagonal, Fintype.prod_sum_type]

lemma empirical_perm [NeZero n] (r : Fin n) (a : ℝ) (f : ℝ → ℝ) :
    empirical ((a * Real.sqrt n) • perm r) f = (f a + f (-a)) / 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : Real.sqrt n ≠ 0 := by positivity
  have hp : (perm r).transpose = perm r := by
    ext i j
    simp [perm, add_comm]
  unfold empirical
  rw [spectrum _ hp (invol r), roots_mul (mul_ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))]
  simp only [roots_pow, roots_X_sub_C]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, neg_div, hs]
  field_simp

def model (a : Bool → ℝ) (n : ℕ) : Ensemble n :=
  fun b s r => by
    let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)⟩
    exact (((if s then a b else -a b) * Real.sqrt n) • perm r)

lemma valid (a : Bool → ℝ) (ha : (a true)^2 + (a false)^2 = 2)
    (hn : 0 < n) : moments (model a n) := by
  let : NeZero n := ⟨hn.ne'⟩
  have h : (n : ℝ) ≠ 0 := by positivity
  intro i j
  constructor
  · simp [avg, model, perm, mul_ite]
  · simp [avg, model, perm, mul_ite, ite_pow, mul_pow, Real.sq_sqrt]
    field_simp
    nlinarith

lemma individual (a : Bool → ℝ) (hn : 0 < n) (b s : Bool) (r : Fin n) (f : ℝ → ℝ) :
    empirical (model a n b s r) f = (f (a b) + f (-a b)) / 2 := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold model
  rw [empirical_perm]
  cases s <;> simp [add_comm]

lemma exactLaw (a : Bool → ℝ) (hn : 0 < n) (f : ℝ → ℝ) :
    law (model a n) f = atoms a f := by
  have h : (n : ℝ) ≠ 0 := by positivity
  simp [law, avg, individual a hn, atoms]
  field_simp
  ring

end
end Spectra

open Spectra

theorem OMA.solution : type_of% @OMA.S_mo_352230_c2.main := by
  constructor
  · intro a ha
    refine ⟨model a, fun n hn => ⟨valid a ha hn, individual a hn, exactLaw a hn⟩, ?_⟩
    intro f _ _
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (exactLaw a hn f).symm
  · let a : Bool → ℝ := fun _ => 1
    let b : Bool → ℝ := fun t => if t then Real.sqrt 2 else 0
    have ha : (a true)^2 + (a false)^2 = 2 := by norm_num [a]
    have hb : (b true)^2 + (b false)^2 = 2 := by norm_num [b, Real.sq_sqrt]
    let M := fun n : ℕ => model (if n % 2 = 0 then a else b) n
    refine ⟨M, ?_, ?_⟩
    · intro n hn
      apply valid _ _ hn
      split <;> assumption
    rintro ⟨L, hL⟩
    let f : ℝ → ℝ := fun x => max 0 (1 - x^2)
    have hf : Continuous f := by unfold f; fun_prop
    have hbound : ∀ x, |f x| ≤ 1 := by
      intro x
      rw [abs_of_nonneg (show 0 ≤ f x from le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (sq_nonneg _))
    have ht := hL f hf ⟨1, hbound⟩
    have he : Tendsto (fun n : ℕ => 2*n+2) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
    have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
    have la : L f = atoms a f := by
      apply tendsto_nhds_unique (ht.comp he)
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      simp [Function.comp, M, exactLaw _ (show 0 < 2*n+2 by omega)]
    have lb : L f = atoms b f := by
      apply tendsto_nhds_unique (ht.comp ho)
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      simp [Function.comp, M, exactLaw _ (show 0 < 2*n+1 by omega)]
    have bad := la.symm.trans lb
    norm_num [atoms, a, b, f, Real.sq_sqrt] at bad
