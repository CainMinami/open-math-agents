import OMAReductions.R_oeis_a085807_R2_H2_R3_H1_R1

/-!
A085807. Local minor comparison by subtracting the common part.
For qtyan0721 with OpenAI Codex (GPT-6).
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H3_R1
open Finset

lemma compare {n : ℕ} (a b Q : ℕ → ℝ) {m F R : ℝ}
    (ha : ∑ u ∈ range n, a u = 1) (hb : ∑ u ∈ range n, b u = 1)
    (hm : 0 ≤ m) (hf : m ≤ F) (hr : 0 ≤ R)
    (hq : ∀ u ∈ range n, m ≤ Q u ∧ Q u ≤ (1+R)*m) (i : ℕ) :
    (∑ u ∈ range n, a u * Q u) - a i * m ≤
      (∑ u ∈ range n, b u * Q u) - b i * m +
        F * (max (b i-a i) 0 + R * ∑ u ∈ range n, max (a u-b u) 0) := by
  have hs : (∑ u ∈ range n, (a u-b u)*(Q u-m)) ≤
      ∑ u ∈ range n, max (a u-b u) 0 * (R*F) := by
    refine sum_le_sum fun u hu => ?_
    obtain ⟨hl,hh⟩ := hq u hu
    exact mul_le_mul (le_max_left _ _) (by linarith only [hh, mul_le_mul_of_nonneg_left hf hr])
      (sub_nonneg.mpr hl) (le_max_right _ _)
  have hi := mul_le_mul (le_max_left (b i-a i) 0) hf hm (le_max_right _ _)
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ha, hb] at hs
  linarith only [hs,hi]

def H1 : Prop := ∀ n : ℕ, 200 ≤ n →
  ∃ x : ℕ → ℝ,
    (∀ i, i < n → 0 < x i) ∧
    (∀ i, i < n → (∑ j ∈ range n,
      x i * x j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2) = 1) ∧
    (∀ i, i < n → x (n-1-i) = x i)

def H2 : Prop := ∀ n : ℕ, 200 ≤ n →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
  let z := 2 * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) / (n : ℝ)^2
  ∀ x : ℕ → ℝ,
  let w (i j : ℕ) := x i * x j
  let B (i j : ℕ) := w i j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2
  let L : ℝ := if n < 250 then 0.94915 else if n < 1400 then 0.96 else 0.99
  let U : ℝ := if n < 250 then 1.05357 else if n < 1400 then 1.04165 else 1.01
  let R : ℝ := if n < 250 then 0.07732 else if n < 1400 then 0.05991 else 0.01257
  let F : ℝ := if n < 250 then 1.06260 else if n < 1400 then 1.04878 else 1.011
  (∀ i, i < n → 0 < x i) →
  (∀ i, i < n → (∑ j ∈ range n, B i j) = 1) →
  (∀ i, i < n → x (n-1-i) = x i) →
  0 < z ∧ ∃ p : ℕ → ℕ → ℝ,
  (∀ d, 1 ≤ d → d < n →
    G d = z * ∑ i ∈ range (n-d), w i (i+d)*p i (i+d)) ∧
  (∀ i j, i < j → j < n → L ≤ p i j ∧ p i j ≤ U) ∧
  (∀ i j, i < j → j < n → p (n-1-j) (n-1-i) = p i j) ∧
  ∀ i j, i < j → j+1 < n →
    ∃ (m : ℝ) (Q : ℕ → ℝ), 0 ≤ m ∧ m ≤ F ∧
    (∀ u ∈ range n, m ≤ Q u ∧ Q u ≤ (1+R)*m) ∧
    Q i = m ∧
    p i (j+1) = (∑ u ∈ range n, B u j * Q u) - B i j * m ∧
    p i j = (∑ u ∈ range n, B u (j+1) * Q u) - B i (j+1) * m

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3_H1_R1.H3 := by
  intro hs h n hn D G z
  obtain ⟨x,hx,hb,hr⟩ := hs n hn
  obtain ⟨hz,p,hg,hi,hp,hq⟩ := h n hn x hx hb hr
  refine ⟨hz,x,p,?_⟩
  intro w B L U R F E
  have col (j : ℕ) (hj : j < n) : ∑ u ∈ range n, B u j = 1 := by
    have symm (u : ℕ) : B u j = B j u := by
      have eq : Int.natAbs ((u : ℤ) - j) = Int.natAbs ((j : ℤ) - u) := by omega
      unfold B w
      rw [eq, mul_comm (x u)]
    simp_rw [symm]
    exact hb j hj
  have loc (i j : ℕ) (hij : i < j) (hj : j+1 < n) :
      p i (j+1) ≤ p i j + E i j := by
    obtain ⟨m,Q,hm,hf,hv,_,he,hg'⟩ := hq i j hij hj
    rw [he,hg']
    have hR : 0 ≤ R := by unfold R; split_ifs <;> norm_num
    exact compare (fun u => B u j) (fun u => B u (j+1)) Q (col j (by omega))
      (col (j+1) hj) hm hf hR hv i
  refine ⟨hx,hb,hg,hi,?_⟩
  intro d hd hd' K i hi'
  have hk : K = n-(d+1) := rfl
  refine ⟨loc i (i+d) (by omega) (by omega),?_,?_⟩
  · have h1 := hp i (i+(d+1)) (by omega) (by omega)
    have h2 := hp (i+1) (i+1+d) (by omega) (by omega)
    have hh := loc (K-1-i) (K-1-i+d) (by omega) (by omega)
    rw [show K-1-i+d+1 = n-1-i by omega, show K-1-i+d = n-1-(i+1) by omega] at hh
    rw [← h1, ← h2, show n-1-(i+(d+1)) = K-1-i by omega,
      show n-1-(i+1+d) = K-1-i by omega]
    rw [show K-1-i+d = n-1-(i+1) by omega]
    exact hh
  · unfold w
    rw [show K-1-i+d = n-1-(i+1) by omega, show K-1-i = n-1-(i+1+d) by omega,
      hr _ (by omega),hr _ (by omega),mul_comm]

end OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H3_R1
