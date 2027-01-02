import OMAReductions.R_oeis_a003016_R1_H1_R1
import Mathlib

open Finset OMA.R_oeis_a003016_R1

private theorem orderD {r k s l : ℕ} (hl : k < l)
    (hs : 2*l ≤ s) (he : r.choose k = s.choose l) : s < r := by
  by_contra! h
  have h0 : s.choose k < s.choose (k+1) := by
    have h1 := Nat.choose_succ_right_eq s k
    have hpos := Nat.choose_pos (show k ≤ s by omega)
    by_contra! hle
    have h2 := Nat.mul_le_mul_right (k+1) hle
    have h3 := Nat.mul_lt_mul_of_pos_left (show k+1 < s-k by omega) hpos
    nlinarith
  have hmono : s.choose (k+1) ≤ s.choose l := by
    have hkl : k+1 ≤ l := hl
    clear hl he h0
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact (h0.trans_le hmono).not_ge (he ▸ Nat.choose_le_choose k h)

private noncomputable def Fd (r k : ℕ) := Real.log (r.factorial : ℝ) - Real.log (k.factorial : ℝ) -
    Real.log ((r-k).factorial : ℝ)

private theorem logStepD (n : ℕ) :
    Real.log ((n+1).factorial : ℝ) = Real.log ((n:ℝ)+1) + Real.log (n.factorial : ℝ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Real.log_mul (by positivity) (by positivity)]

private theorem logChooseD (r k : ℕ) (hk : k ≤ r) :
    Fd r k = Real.log (r.choose k : ℝ) := by
  have he := congrArg (fun a : ℕ => Real.log (a:ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
  have hp := Nat.choose_pos hk
  simp only [Nat.cast_mul] at he
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at he
  unfold Fd
  linarith

private theorem rowStepD (i l : ℕ) (hi : l ≤ i) :
    Fd (i+1) l - Fd i l = Real.log ((i:ℝ)+1) - Real.log ((i:ℝ)+1-l) := by
  unfold Fd
  rw [show i+1-l = i-l+1 by omega,logStepD,logStepD,Nat.cast_sub hi]
  rw [show (i:ℝ)-l+1 = i+1-l by ring]
  ring

private theorem colStepD (r j : ℕ) (hj : j < r) :
    Fd r j - Fd r (j+1) = Real.log ((j:ℝ)+1) - Real.log ((r:ℝ)-j) := by
  unfold Fd
  rw [show r-j = r-(j+1)+1 by omega,logStepD,logStepD,Nat.cast_sub hj,Nat.cast_succ]
  rw [show (r:ℝ)-(j+1)+1 = r-j by ring]
  ring

private theorem logRatioD {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (h : x*v < u*y) :
    Real.log x - Real.log y < Real.log u - Real.log v := by
  rw [← Real.log_div hx.ne' hy.ne',← Real.log_div hu.ne' hv.ne']
  exact Real.log_lt_log (by positivity) ((div_lt_div_iff₀ hy hv).mpr h)

private theorem sumBoundD (g : ℕ → ℝ) (x y : ℕ) (hxy : x < y) (a b : ℝ)
    (h : ∀ i : ℕ, x ≤ i → i < y → a < g (i+1) - g i ∧ g (i+1) - g i < b) :
    ((y-x:ℕ):ℝ)*a < g y - g x ∧ g y - g x < ((y-x:ℕ):ℝ)*b := by
  induction y,hxy using Nat.le_induction with
  | base => simpa using h x le_rfl (by omega)
  | succ y hy ih =>
    obtain ⟨h1,h2⟩ := h y (by omega) (by omega)
    obtain ⟨h3,h4⟩ := ih (fun i hi hj => h i hi (by omega))
    rw [show y+1-x = y-x+1 by omega,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

private theorem slopeD : ∀ r k s l : ℕ, 0 < k → k < l → 2*l ≤ s → r.choose k = s.choose l →
    s < r ∧
    ((r-s+(l-k):ℕ):ℝ)*(Real.log (r:ℝ) - Real.log ((r:ℝ)-k)) <
      ((l-k:ℕ):ℝ)*(Real.log (r:ℝ) - Real.log (k:ℝ)) ∧
    ((l-k:ℕ):ℝ)*(Real.log (s:ℝ) - Real.log (l:ℝ)) <
      ((r-s+(l-k):ℕ):ℝ)*(Real.log (s:ℝ) - Real.log ((s:ℝ)-l)) := by
  intro r k s l hk hkl hs he
  have hr := orderD hkl hs he
  have hlr : l < r := by omega
  have hls : l < s := by omega
  have hkr : k < r := by omega
  have h1 : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : (k:ℝ) < l := by exact_mod_cast hkl
  have h3 : (l:ℝ) < s := by exact_mod_cast hls
  have h4 : (s:ℝ) < r := by exact_mod_cast hr
  have ha := sumBoundD (fun i => Fd i l) s r hr
    (Real.log (r:ℝ) - Real.log ((r:ℝ)-k))
    (Real.log (s:ℝ) - Real.log ((s:ℝ)-l)) (by
      intro i hi hj
      rw [rowStepD i l (by omega)]
      have hlo : (s:ℝ) < i+1 := by exact_mod_cast (show s < i+1 by omega)
      have hhi : (i:ℝ)+1 ≤ r := by exact_mod_cast hj
      constructor
      · apply logRatioD (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hhi h1.le]
      · apply logRatioD (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith)
  have hb := sumBoundD (fun j => -Fd r j) k l hkl
    (Real.log (k:ℝ) - Real.log ((r:ℝ)-k))
    (Real.log (l:ℝ) - Real.log ((s:ℝ)-l)) (by
      intro j hj hi
      rw [neg_sub_neg,colStepD r j (by omega)]
      have hlo : (k:ℝ) ≤ j := by exact_mod_cast hj
      have hhi : (j:ℝ)+1 ≤ l := by exact_mod_cast hi
      constructor
      · apply logRatioD (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hlo h1.le]
      · apply logRatioD (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hhi (show (0:ℝ) ≤ s-l by linarith)])
  have hfd : Fd r k = Fd s l := by rw [logChooseD _ _ hkr.le,logChooseD _ _ hls.le,he]
  rw [Nat.cast_add]
  exact ⟨hr,by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩

theorem OMA.solution : OMA.R_oeis_a003016_R1_H1_R1.H1 := slopeD
