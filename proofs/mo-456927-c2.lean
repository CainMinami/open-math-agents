import OMAStatements.S_mo_456927_c2

open OMA.S_mo_456927_c2

private theorem contractGamma (m : Metric) (a i j : Idx) (x : Cover) :
    ∑ k, m.g k j x * gamma m a i k x = lowerGamma m a i j x := by
  simp only [gamma, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, m.inverse]
  simp

private theorem parallelMetric (m : Metric) (a i j : Idx) (x : Cover) :
    nabla m m.g a i j x = 0 := by
  unfold nabla
  rw [contractGamma]
  have h : (∑ k, m.g i k x * gamma m a j k x) = lowerGamma m a j i x := by
    convert contractGamma m a j i x using 1
    apply Finset.sum_congr rfl
    intro k _
    rw [m.regular.2.2 i k]
  rw [h]
  unfold lowerGamma
  rw [m.regular.2.2 j i]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_456927_c2.main := by
  intro m
  refine ⟨m.g, m.regular, ?_, ?_, ?_⟩
  · intro h
    have e := m.inverse 0 0 0
    simp [h] at e
  · intro i x
    simp [divergence, parallelMetric]
  · intro a b j x
    simp [curlForm, parallelMetric]
