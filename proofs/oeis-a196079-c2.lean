import OMAStatements.S_oeis_a196079_c2
import Mathlib.Data.Nat.Totient

open OMA.S_oeis_a196079_c2

private theorem count_eq (m n : Nat) :
    total (hit m) n = ((Finset.range n).filter (Nat.Coprime m)).card := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : Nat.Coprime m n
    · have hn : Nat.Coprime n m := h.symm
      simp only [hit, if_pos h, if_pos hn]
      rw [Finset.card_insert_of_notMem]
      simp
    · have hn : ¬ Nat.Coprime n m := fun hc => h hc.symm
      simp [h, hit, hn]

private theorem phi_eq (m : Nat) : phi m = Nat.totient m := by
  exact count_eq m m

theorem OMA.solution : type_of% @OMA.S_oeis_a196079_c2.main := by
  have double (m : Nat) (hm : m % 2 = 1) : phi (2 * m) = phi m := by
    have hc : Nat.Coprime 2 m := by
      rw [Nat.coprime_comm, Nat.coprime_two_right]
      exact Nat.odd_iff.mpr hm
    rw [phi_eq, phi_eq, Nat.totient_mul hc]
    simp
  refine ⟨double, ?_⟩
  intro t lo hi he
  rcases he with ⟨hlo, hlot, hhi, hhit, bounds⟩
  have even : hi % 2 = 0 := by
    by_contra hn
    have odd : hi % 2 = 1 := by omega
    have le := (bounds (2 * hi) (by omega) ((double hi odd).trans hhit)).2
    omega
  have le := (bounds lo hlo hlot).2
  refine ⟨even, by omega, ?_⟩
  intro hc
  obtain ⟨y, hy, hne, hphi⟩ := hc lo hlo
  obtain ⟨hylo, hyhi⟩ := bounds y hy (hphi.trans hlot)
  omega
