import OMAStatements.S_oeis_a229159_c2

open OMA.S_oeis_a229159_c2

private theorem witness (p : ℕ) (hp : p.Prime) (h : 2 < p) :
    ∃ b c, Triangle p b c (cap p) := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
  have hk : 0 < k := by omega
  unfold cap
  rw [show (2 * k + 1) / 2 = k by omega]
  refine ⟨2 * k * (k + 1), 2 * k * (k + 1) + 1, ?_⟩
  unfold Triangle
  refine ⟨by omega, by positivity, by positivity, by nlinarith, by omega, by omega,
    by positivity, ?_⟩
  push_cast
  ring

private theorem bound {p b c A : ℕ} (t : Triangle p b c A) :
    b + c ≤ p + 4 * A := by
  obtain ⟨_, _, _, h₁, h₂, h₃, _, e⟩ := t
  set x : ℤ := -(p : ℤ) + b + c
  have hx : 0 ≤ x := by omega
  have hy : 1 ≤ (p : ℤ) - b + c := by omega
  have hz : 1 ≤ (p : ℤ) + b - c := by omega
  have hs : x * x ≤ 16 * (A : ℤ)^2 := by
    rw [e]
    calc
      _ = x * x * 1 * 1 := by ring
      _ ≤ _ := by gcongr; omega
  by_contra! hn
  have hl : 4 * (A : ℤ) < x := by omega
  nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a229159_c2.main := by
  classical
  intro p hp h
  have ex : ∃ A b c, Triangle p b c A := ⟨cap p, witness p hp h⟩
  let m := Nat.find ex
  obtain ⟨b, c, ht⟩ := Nat.find_spec ex
  have hm : m ≤ cap p := Nat.find_min' ex (witness p hp h)
  have hb : b + c ≤ p + 4 * m := bound ht
  refine ⟨m, ⟨b, c, ht⟩, ⟨?_, ?_⟩, fun i j A t => Nat.find_min' ex ⟨i, j, t⟩,
    fun i j t => bound t⟩
  · change m ∈ areas p
    refine Finset.mem_image.mpr ⟨(m, b, c), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega, by omega⟩, ht⟩
  · intro A ha
    change A ∈ areas p at ha
    simp only [areas, Finset.mem_image, Finset.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨⟨a, i, j⟩, ⟨_, t⟩, rfl⟩ := ha
    exact Nat.find_min' ex ⟨i, j, t⟩
