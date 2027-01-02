import OMAReductions.R_OeisA120424_conjecture1_R1_H2_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A120424
-- Related weighted-sum method: Adamczewski, https://arxiv.org/abs/2608.11941
-- Appendix A concerns the conjunction of two conjectures.

namespace OMA.R_OeisA120424_conjecture1_R1_H2_R1_H2_R1

open OeisA120424 Filter Topology
open OMA.R_OeisA120424_conjecture1_R1_H2_R1

/-
Work with b = f ∘ a. The quantity P(i) = b(i) + 2 b(i+1) is conserved
on every averaging step. Between two successive events there are only
two possible increases, each by a factor at most two. The intervening
constant segment has length equal to the individual valuation.

Both hypotheses are about growth in ordinary time. Neither uses the
event sequence, the valuation distribution, or the even-term density.
-/

/-- A positive exponential lower bound. -/
def H1 : Prop :=
  let b := fun i => f (a i)
  let L := fun i => Real.log ((b i + 2*b (i+1) : ℕ) : ℝ)
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c*n ≤ L n

/-- Sublinear loss in superadditivity, uniformly over cuts of the interval. -/
def H2 : Prop :=
  let b := fun i => f (a i)
  let L := fun i => Real.log ((b i + 2*b (i+1) : ℕ) : ℝ)
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ i r : ℕ, i + r = n → L i + L r ≤ L n + δ*n

theorem jump (i : ℕ) :
    let b := fun n => f (a n)
    let L := fun n => Real.log ((b n + 2*b (n+1) : ℕ) : ℝ)
    L (i+1) ≤ L i + Real.log 2 ∧
      (b i % 2 ≠ 0 → b (i+1) % 2 ≠ 0 → L (i+1) = L i) := by
  let b := fun n => f (a n)
  have st : b (i+2) = f (b i + b (i+1)) := by
    dsimp only [b]
    rw [a, Nat.add_comm]
  have h : b (i+1) + 2*b (i+2) ≤ (b i + 2*b (i+1))*2 := by
    rw [st,f]
    split <;> omega
  have ht : 0 < b (i+1) := transformed_pos _
  have hs : 0 < b i := transformed_pos _
  dsimp only
  constructor
  · rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  · intro hu hv
    have e : b (i+1) + 2*b (i+2) = b i + 2*b (i+1) := by
      change b i % 2 ≠ 0 at hu
      change b (i+1) % 2 ≠ 0 at hv
      rw [st,f,if_pos (by omega)]
      omega
    exact congrArg (fun x : ℕ => Real.log (x : ℝ)) e

theorem plateau (j : ℕ) :
    let b := fun n => f (a n)
    let L := fun n => Real.log ((b n + 2*b (n+1) : ℕ) : ℝ)
    let p := Nat.nth (fun n => b n % 2 = 0)
    let s := padicValNat 2 (b (p j))
    L (p j + 1 + s) = L (p j + 1) ∧
      L (p (j+1)) ≤ L (p j) + 2*Real.log 2 := by
  let b := fun n => f (a n)
  let L := fun n => Real.log ((b n + 2*b (n+1) : ℕ) : ℝ)
  let p := Nat.nth (fun n => b n % 2 = 0)
  let s := padicValNat 2 (b (p j))
  have hr : p (j+1) = p j + s + 2 := return_index j
  have odd (i : ℕ) (h : p j < i) (h' : i < p (j+1)) : b i % 2 ≠ 0 :=
    fun hi => h.not_ge (Nat.le_nth_of_lt_nth_succ (p := fun n => b n % 2 = 0) h' hi)
  have flat (r : ℕ) (h : r ≤ s) : L (p j + 1 + r) = L (p j + 1) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have he : L (p j + 1 + r + 1) = L (p j + 1 + r) :=
        (jump _).2 (odd _ (by omega) (by omega)) (odd _ (by omega) (by omega))
      exact he.trans (ih (by omega))
  refine ⟨flat s le_rfl,?_⟩
  change L (p (j+1)) ≤ L (p j) + 2*Real.log 2
  rw [show p (j+1) = p j + 1 + s + 1 by omega]
  have h₁ : L (p j + 1) ≤ L (p j) + Real.log 2 := (jump _).1
  have h₂ : L (p j + 1 + s + 1) ≤ L (p j + 1 + s) + Real.log 2 := (jump _).1
  linarith only [h₁,h₂,flat s le_rfl]

/-- Every gap consumes only a bounded amount of logarithmic growth. -/
theorem event_budget (j : ℕ) :
    let b := fun n => f (a n)
    let L := fun n => Real.log ((b n + 2*b (n+1) : ℕ) : ℝ)
    let p := Nat.nth (fun n => b n % 2 = 0)
    j ≤ p j ∧ L (p j) ≤ L (p 0) + j*(2*Real.log 2) := by
  let b := fun n => f (a n)
  let L := fun n => Real.log ((b n + 2*b (n+1) : ℕ) : ℝ)
  let p := Nat.nth (fun n => b n % 2 = 0)
  change j ≤ p j ∧ L (p j) ≤ L (p 0) + j*(2*Real.log 2)
  induction j with
  | zero => simp
  | succ j ih =>
    have hr : p (j+1) = p j + padicValNat 2 (b (p j)) + 2 := return_index j
    have hu : L (p (j+1)) ≤ L (p j) + 2*Real.log 2 := (plateau j).2
    exact ⟨by omega,hu.trans (by push_cast; linarith only [ih.2])⟩

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture1_R1_H2_R1.H2 := by
  intro lower splitBound
  let b := fun n => f (a n)
  let L := fun n => Real.log ((b n + 2*b (n+1) : ℕ) : ℝ)
  let p := Nat.nth (fun n => b n % 2 = 0)
  let v := fun j => padicValNat 2 (b (p j))
  change ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c*n ≤ L n at lower
  obtain ⟨c,hc,hL⟩ := lower
  let K := |L (p 0)| + 2*Real.log 2 + 1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < K := by unfold K; positivity
  change Tendsto (fun j : ℕ => (v j : ℝ) / (j+1)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε*c^2/K
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (splitBound δ hd)
  filter_upwards [eventually_ge_atTop M] with j hj
  let N := p j + 1 + v j
  have hjp : j ≤ p j := (event_budget j).1
  have hN : M ≤ N := by unfold N; omega
  have hflat : L N = L (p j+1) := (plateau j).1
  have hcut : L (p j+1) + L (v j) ≤ L N + δ*N :=
    hM N hN (p j + 1) (v j) rfl
  have hsmall : c*v j ≤ δ*N := by linarith only [hcut,hflat,hL (v j)]
  have he : L (p j) ≤ L (p 0) + j*(2*Real.log 2) := (event_budget j).2
  have hu : L (p j + 1) ≤ L (p j) + Real.log 2 := (jump _).1
  have hb : c*N < K*((j : ℝ)+1) := by
    unfold K
    have hpos : 0 ≤ (j : ℝ) * (|L (p 0)| + 1) := by positivity
    linarith only [hL N,hflat,hu,he,le_abs_self (L (p 0)),hpos,hlog]
  have hv : c^2*(v j : ℝ) < ε*c^2*((j : ℝ)+1) := by
    calc
      _ = c*(c*v j) := by ring
      _ ≤ c*(δ*N) := mul_le_mul_of_nonneg_left hsmall hc.le
      _ = δ*(c*N) := by ring
      _ < δ*(K*((j : ℝ)+1)) := mul_lt_mul_of_pos_left hb hd
      _ = _ := by unfold δ; field_simp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ)+1)).mpr
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  linarith only [hv]

end OMA.R_OeisA120424_conjecture1_R1_H2_R1_H2_R1
