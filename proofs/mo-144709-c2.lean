import OMAStatements.S_mo_144709_c2

open OMA.S_mo_144709_c2
namespace Counterexample

variable {n : ℕ}

def graph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := x ≠ none ∧ y ≠ none ∧ x ≠ y
  symm := by constructor; rintro x y ⟨a,b,c⟩; exact ⟨b,a,c.symm⟩
  loopless := by constructor; exact fun x h => h.2.2 rfl

noncomputable def value (x : Option (Fin n)) : ℝ := if x = none then 2 else 1

noncomputable def weight (x : Option (Fin n)) : ℝ :=
  if x = none then 1 / 3 else 1 / (2 * (n : ℝ))

theorem family (hn : 3 ≤ n) :
    feasible (graph n) weight ∧
    (1 : ℝ) < ∑ v : Option (Fin n), value v * weight v := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have eq : (n : ℝ) * ((n : ℝ)⁻¹ * (1 / 2)) = 1 / 2 := by field_simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    unfold weight
    split <;> positivity
  · simp [Fintype.sum_option, weight]
    norm_num
    rw [eq]
    norm_num
  · intro s hs
    have hc : (s.erase none).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨a,b⟩ := Finset.mem_erase.mp hx
      obtain ⟨c,d⟩ := Finset.mem_erase.mp hy
      by_contra ne
      exact hs x b y d ⟨a,c,ne⟩
    have he : (∑ v ∈ s.erase none, weight v) ≤ 1 / 6 := by
      calc
        _ = ∑ _v ∈ s.erase none, (1 : ℝ) / (2 * n) :=
          Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_erase.mp hv).1
        _ ≤ 1 / 6 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
          have hc' : ((s.erase none).card : ℝ) ≤ 1 := by exact_mod_cast hc
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).2
          linarith
    by_cases hm : none ∈ s
    · rw [← Finset.add_sum_erase s weight hm]
      have hw : weight (none : Option (Fin n)) = 1 / 3 := if_pos rfl
      linarith
    · rw [Finset.erase_eq_of_notMem hm] at he
      linarith
  · simp [Fintype.sum_option, weight, value]
    norm_num
    rw [eq]
    norm_num

end Counterexample
open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144709_c2.main) := by
  intro claim
  obtain ⟨hw,gt⟩ := family (n := 3) le_rfl
  have single (x : Option (Fin 3)) :
      (∑ v, value v * half x v) = value x * (1 / 2) := by
    simp [half, mul_ite]
  rcases claim (Option (Fin 3)) (graph 3) value (by intro v; unfold value; split <;> norm_num)
    with ⟨x,y,adj,opt⟩ | ⟨x,opt⟩
  · have le := opt.2 weight hw
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, single] at le
    rw [show value x = 1 from if_neg adj.1, show value y = 1 from if_neg adj.2.1] at le
    linarith
  · have le := opt.2 weight hw
    rw [single] at le
    have bound : value x ≤ 2 := by unfold value; split <;> norm_num
    linarith
