import OMAReductions.R_oeis_a326228_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A326228 (Dinculescu's Twin Fortune conjecture)

namespace OMA.R_oeis_a326228_R1_H2_R1

open OMA.S_oeis_a326228

/-- Sieve for either sign of the displacement. A small least factor
is possible only on the lower side and must be the shifted prime. -/
def H1 : Prop :=
  ∀ p v w : ℕ, 1 < v → ¬ v.Prime → w.Prime →
    (w = primorial p + v ∨ w + v = primorial p) →
    v.minFac ^ 2 ≤ v ∧ (p < v.minFac ∨ (w + v = primorial p ∧ v.minFac = w))

/-- Escape past a lower twin with a factor obstruction. The new
twin may be on either side, with no condition on its distance. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    let x := primorial p / 6
    ∀ n : ℕ, n < x → IsTwinRank n →
      (∃ v : ℕ, (v = 6 * (x - n) - 1 ∨ v = 6 * (x - n) + 1) ∧ v.minFac ^ 2 ≤ v ∧
        (p < v.minFac ∨ v.minFac = 6 * n - 1 ∨ v.minFac = 6 * n + 1)) →
      ∃ k : ℕ, n < k ∧ k ≠ x ∧ IsTwinRank k

/-- Between two obstructed ranks on opposite sides, find an interior
twin other than the center. Neither rank is required to be nearest. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    let x := primorial p / 6
    ∀ n m : ℕ, n < x → x < m → IsTwinRank n → IsTwinRank m →
      (∃ v : ℕ, (v = 6 * (x - n) - 1 ∨ v = 6 * (x - n) + 1) ∧ v.minFac ^ 2 ≤ v ∧
        (p < v.minFac ∨ v.minFac = 6 * n - 1 ∨ v.minFac = 6 * n + 1)) →
      (∃ v : ℕ, (v = 6 * (m - x) - 1 ∨ v = 6 * (m - x) + 1) ∧ v.minFac ^ 2 ≤ v ∧
        p < v.minFac) →
      ∃ k : ℕ, n < k ∧ k < m ∧ k ≠ x ∧ IsTwinRank k

theorem sieve : H1 := by
  intro p v w hv composite prime relation
  refine ⟨Nat.minFac_sq_le_self (by omega) composite, ?_⟩
  by_cases large : p < v.minFac
  · exact .inl large
  have q := Nat.minFac_prime (show v ≠ 1 by omega)
  have div := (q.dvd_primorial_iff (n := p)).mpr (le_of_not_gt large)
  have dv := Nat.minFac_dvd v
  rcases relation with e | e
  · have dw : v.minFac ∣ w := e.symm ▸ dvd_add div dv
    have eq := (Nat.prime_dvd_prime_iff_eq q prime).mp dw
    have := Nat.minFac_le (show 0 < v by omega)
    have := primorial_pos p
    omega
  · have dw : v.minFac ∣ w := by
      have h := Nat.dvd_sub div dv
      rwa [← e, Nat.add_sub_cancel] at h
    exact .inr ⟨e, (Nat.prime_dvd_prime_iff_eq q prime).mp dw⟩

theorem lower_exists {x : ℕ} (hx : 1 < x) : ∃ n, IsNextSmallerTwinRank x n := by
  classical
  let S := (Finset.range x).filter IsTwinRank
  have one : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by
    unfold IsTwinRank
    decide⟩
  have ne : S.Nonempty := ⟨1,one⟩
  obtain ⟨hn,ht⟩ := Finset.mem_filter.mp (Finset.max'_mem S ne)
  refine ⟨S.max' ne, Finset.mem_range.mp hn, ht, ?_⟩
  intro k lt bound twin
  exact (not_le_of_gt lt) (Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,twin⟩))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326228_R1.H2 := by
  classical
  intro factor escape interior p _ hp h5
  let x := primorial p / 6
  have dvd : 6 ∣ primorial p := by
    have h : primorial 3 = 6 := by decide
    rw [← h]
    exact primorial_dvd_primorial (by omega)
  have center : 6 * x = primorial p := Nat.mul_div_cancel' dvd
  have lb : 30 ≤ primorial p := by
    exact le_trans (show 30 ≤ primorial 5 by decide) (primorial_mono h5)
  obtain ⟨n,ln,tn,nearest⟩ := lower_exists (show 1 < x by omega)
  by_cases good : IsTwinRank (x - n)
  · exact .inr ⟨n,⟨ln,tn,nearest⟩,good⟩
  have lower : (∃ v : ℕ, (v = 6 * (x - n) - 1 ∨ v = 6 * (x - n) + 1) ∧ v.minFac ^ 2 ≤ v ∧
        (p < v.minFac ∨ v.minFac = 6 * n - 1 ∨ v.minFac = 6 * n + 1)) := by
    have npos := tn.1.two_le
    by_cases h : (6 * (x - n) - 1).Prime
    · have bad : ¬ (6 * (x - n) + 1).Prime := fun h' => good ⟨h,h'⟩
      obtain ⟨sq,alt⟩ := factor p _ _ (by omega) bad tn.1 (.inr (by omega))
      exact ⟨_, .inr rfl, sq, alt.imp_right (fun a => .inl a.2)⟩
    · obtain ⟨sq,alt⟩ := factor p _ _ (by omega) h tn.2 (.inr (by omega))
      exact ⟨_, .inl rfl, sq, alt.imp_right (fun a => .inr a.2)⟩
  have above : ∃ k, x < k ∧ IsTwinRank k := by
    obtain ⟨k,nk,ne,tk⟩ := escape p hp h5 n ln tn lower
    have : k ≠ x := ne
    exact ⟨k,by by_contra h; exact nearest k nk (by omega) tk,tk⟩
  let m := Nat.find above
  obtain ⟨lm,tm⟩ := Nat.find_spec above
  have first : IsNextLargerTwinRank x m :=
    ⟨lm, tm, fun k xk km tk => (not_le_of_gt km) (Nat.find_min' above ⟨xk,tk⟩)⟩
  refine .inl ⟨m,first,?_⟩
  by_contra bad
  have xm : x < m := first.1
  have tw : IsTwinRank m := first.2.1
  have upper : (∃ v : ℕ, (v = 6 * (m - x) - 1 ∨ v = 6 * (m - x) + 1) ∧ v.minFac ^ 2 ≤ v ∧
        p < v.minFac) := by
    by_cases h : (6 * (m - x) - 1).Prime
    · have fail : ¬ (6 * (m - x) + 1).Prime := fun h' => bad ⟨h,h'⟩
      obtain ⟨sq,alt⟩ := factor p _ _ (by omega) fail tw.2 (.inl (by omega))
      exact ⟨_, .inr rfl, sq, alt.resolve_right (by rintro ⟨e,_⟩; omega)⟩
    · obtain ⟨sq,alt⟩ := factor p _ _ (by omega) h tw.1 (.inl (by omega))
      exact ⟨_, .inl rfl, sq, alt.resolve_right (by rintro ⟨e,_⟩; omega)⟩
  obtain ⟨k,nk,km,ne,tk⟩ := interior p hp h5 n m ln xm tn tw lower upper
  have : k ≠ x := ne
  rcases lt_or_gt_of_ne this with small | big
  · exact nearest k nk small tk
  · exact first.2.2 k big km tk

end OMA.R_oeis_a326228_R1_H2_R1
