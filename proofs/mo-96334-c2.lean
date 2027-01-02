import OMAStatements.S_mo_96334_c2

namespace OMA.S_mo_96334_c2

private theorem divides_total (u : ℕ) (ds : List ℕ) (t : ℕ)
    (h : t ∈ totals u ds) : divisor u ds ∣ t := by
  induction ds generalizing t with
  | nil =>
    simp [totals] at h
    subst t
    exact dvd_zero _
  | cons d ds ih =>
    rw [totals, List.mem_flatMap] at h
    obtain ⟨b, _, hb⟩ := h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    rw [divisor]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (ih s hs))

private theorem lookup (u k t : ℕ) (f : ℕ → ℕ) (ht : t ≤ u) (hk : k ∣ t) :
    (tabulate u k f).read t = f t := by
  have hi : t / k < u / k + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right ht)
  simp [Table.read, tabulate, hk, hi, Nat.div_mul_cancel hk]

private theorem shifted (l : List ℕ) (a t : ℕ) :
    (l.map (fun s => a + s)).count t = if a ≤ t then l.count (t - a) else 0 := by
  split
  · rename_i h
    simpa only [Nat.add_sub_of_le h] using
      List.count_map_of_injective l (fun s => a + s) (fun _ _ e => Nat.add_left_cancel e) (t - a)
  · apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨s, _, he⟩ := List.mem_map.mp h
    omega

private theorem miss (a : Table) (t : ℕ) (h : ¬ a.stride ∣ t) : a.read t = 0 := by
  unfold Table.read
  exact if_neg h

private theorem correct (u : ℕ) (ds : List ℕ) (p t : ℕ) (ht : t ≤ u) (hp : p ∣ t) :
    (dp u ds p).read t = (totals u ds).count t := by
  induction ds generalizing p t with
  | nil => cases t <;> simp [dp, totals, Table.read]
  | cons d ds ih =>
    rw [dp]
    by_cases hk : Nat.lcm p (divisor u (d :: ds)) ∣ t
    · rw [lookup _ _ _ _ ht hk, totals, List.count_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      simp only [Function.comp_apply, shifted]
      split
      · exact ih _ _ (by omega) (Nat.dvd_sub
          (dvd_trans (Nat.gcd_dvd_left _ _) hp)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))
      · rfl
    · have h : t ∉ totals u (d :: ds) :=
        fun he => hk (Nat.lcm_dvd hp (divides_total _ _ _ he))
      rw [List.count_eq_zero_of_not_mem h]
      apply miss
      exact hk

end OMA.S_mo_96334_c2

open OMA.S_mo_96334_c2

theorem OMA.solution : type_of% @OMA.S_mo_96334_c2.main := by
  intro n
  exact correct n.factorial (denominators n) _ _ le_rfl (dvd_refl _)

