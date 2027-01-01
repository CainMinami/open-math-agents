import OMAReductions.R_oeis_a090920_R2_H1_R1_H2_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Row-counting certificate: for each row `j`, let `b j` be the number
of exponents `1 ≤ e ≤ B` with `C * n ^ e ≤ f j`. The passing pairs
partition by row, giving the card identity, and since passing exponents
form an initial segment, `C * n ^ (b j) ≤ f j`. -/
theorem OMA.solution : OMA.R_oeis_a090920_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a090920_R2_H1_R1_H2_R1.H1
  intro n C B s f hn hC hf
  classical
  set T := (s ×ˢ Finset.Icc 1 B).filter (fun w => C * n ^ w.2 ≤ f w.1) with hT
  refine ⟨fun j => (T.filter (fun w => w.1 = j)).card, ?_, ?_⟩
  · intro j hj
    show C * n ^ (T.filter (fun w => w.1 = j)).card ≤ f j
    by_cases hb : (T.filter (fun w => w.1 = j)).card = 0
    · rw [hb]
      simpa using hf j hj
    · by_contra hcon
      push_neg at hcon
      have hle : (T.filter (fun w => w.1 = j)).card ≤
          (Finset.Icc 1 ((T.filter (fun w => w.1 = j)).card - 1)).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro w hw
          have hwj : w.1 = j := (Finset.mem_filter.mp hw).2
          have hwT := (Finset.mem_filter.mp hw).1
          rw [hT] at hwT
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hwT
          obtain ⟨⟨_, he1, _⟩, hpass⟩ := hwT
          refine Finset.mem_Icc.mpr ⟨he1, ?_⟩
          by_contra hge
          push_neg at hge
          have hmono : C * n ^ (T.filter (fun w => w.1 = j)).card ≤ C * n ^ w.2 :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by omega))
          rw [hwj] at hpass
          omega
        · intro w hw w' hw' hww
          exact Prod.ext ((Finset.mem_filter.mp hw).2.trans
            (Finset.mem_filter.mp hw').2.symm) hww
      rw [Nat.card_Icc] at hle
      omega
  · show T.card = ∑ j ∈ s, (T.filter (fun w => w.1 = j)).card
    exact Finset.card_eq_sum_card_fiberwise (fun w hw => by
      have hwT := hw
      rw [hT] at hwT
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hwT).1).1)
