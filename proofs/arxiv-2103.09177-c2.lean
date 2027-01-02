import OMAStatements.S_arxiv_2103_09177_c2

open OMA.S_arxiv_2103_09177_c2
open Matrix Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177_c2.main := by
  intro n d X y η
  have cross (u : Fin n → ℝ) (v : Fin d → ℝ) :
      (Xᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (X *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have submul {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (a b : Fin k → ℝ) :
      A *ᵥ (a - b) = A *ᵥ a - A *ᵥ b := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have smulmul {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) :
      A *ᵥ (η • a) = η • (A *ᵥ a) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have row (t : ℕ) : ∃ u : Fin n → ℝ, gd X y η t = Xᵀ *ᵥ u := by
    induction t with
    | zero => exact ⟨0, by simp [gd]⟩
    | succ t ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u - η • (X *ᵥ gd X y η t - y), ?_⟩
      rw [gd, submul Xᵀ u, smulmul]
      exact congrArg (fun z => z - η • (Xᵀ *ᵥ (X *ᵥ gd X y η t - y))) hu
  have kernel {a b : Fin d → ℝ} (ha : X *ᵥ a = y) (hb : X *ᵥ b = y) :
      X *ᵥ (b - a) = 0 := by rw [submul, ha, hb, sub_self]
  have expansion (a b : Fin d → ℝ) (h : a ⬝ᵥ (b - a) = 0) :
      b ⬝ᵥ b = a ⬝ᵥ a + (b - a) ⬝ᵥ (b - a) := by
    have he (i : Fin d) :
        b i * b i = a i * a i + (b i - a i) * (b i - a i) +
          2 * (a i * (b i - a i)) := by ring
    simp only [dotProduct, Pi.sub_apply] at h ⊢
    conv_lhs => enter [2, i]; rw [he i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]
  have nonneg (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine ⟨row, ?_, ?_⟩
  · intro u θ hu hθ
    have h := expansion (Xᵀ *ᵥ u) θ (by rw [cross, kernel hu hθ]; simp)
    have hn := nonneg (θ - Xᵀ *ᵥ u)
    refine ⟨by linarith, ?_⟩
    intro he
    have hz : (θ - Xᵀ *ᵥ u) ⬝ᵥ (θ - Xᵀ *ᵥ u) = 0 := by linarith
    funext i
    have hi : (θ - Xᵀ *ᵥ u) i * (θ - Xᵀ *ᵥ u) i ≤
        (θ - Xᵀ *ᵥ u) ⬝ᵥ (θ - Xᵀ *ᵥ u) :=
      Finset.single_le_sum (f := fun j => (θ - Xᵀ *ᵥ u) j * (θ - Xᵀ *ᵥ u) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [hz] at hi
    simp only [Pi.sub_apply] at hi
    nlinarith
  · intro a ha hXa b hXb
    have hc : Continuous (fun z : Fin d → ℝ => z ⬝ᵥ (b - a)) := by
      unfold dotProduct
      fun_prop
    have ht := (hc.tendsto a).comp ha
    have he : (fun t => gd X y η t ⬝ᵥ (b - a)) = fun _ => (0 : ℝ) := by
      funext t
      obtain ⟨u, hu⟩ := row t
      rw [hu, cross, kernel hXa hXb]
      simp
    change Tendsto (fun t => gd X y η t ⬝ᵥ (b - a)) atTop (𝓝 (a ⬝ᵥ (b - a))) at ht
    rw [he] at ht
    have hz : a ⬝ᵥ (b - a) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    have h := expansion a b hz
    have hn := nonneg (b - a)
    linarith
