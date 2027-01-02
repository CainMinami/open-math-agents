import OMAStatements.S_mo_338246
import Mathlib

section
open OMA.S_mo_338246 Filter

def OMA.Tame (f : ℕ → ℕ) : Prop :=
  (∃ a b, ∀ᶠ n in atTop, f n = a * n + b) ∨ ∀ᶠ n in atTop, n * n ≤ f n

theorem OMA.sqle : ∀ n, 4 ≤ n → n * n ≤ 2 ^ n :=
  Nat.le_induction (by norm_num) fun k hk ih => by rw [pow_succ]; nlinarith

theorem OMA.tri {f} (hf : Tame f) : (∃ c, ∀ᶠ n in atTop, f n = c) ∨ ∀ᶠ n in atTop, n ≤ f n := by
  rcases hf with ⟨a, b, h⟩ | h
  · rcases a.eq_zero_or_pos with rfl | ha
    · exact .inl ⟨b, by simpa using h⟩
    · exact .inr (h.mono fun n h => by rw [h]; nlinarith)
  · exact .inr (h.mono fun n h => (Nat.le_mul_self n).trans h)

theorem OMA.tadd {f g} (hf : Tame f) (hg : Tame g) : Tame fun n => f n + g n := by
  rcases hf with ⟨a, b, h⟩ | h
  rcases hg with ⟨c, d, h'⟩ | h'
  · exact .inl ⟨a + c, b + d, by filter_upwards [h, h']; intros; rw [add_mul]; omega⟩
  · exact .inr (h'.mono fun _ h => le_add_left h)
  · exact .inr (h.mono fun _ h => le_add_right h)

theorem OMA.cmul {f g : ℕ → ℕ} {c} (h : ∀ᶠ n in atTop, f n = c) (hg : Tame g) : Tame fun n => f n * g n := by
  rcases hg with ⟨a, b, h'⟩ | h'
  · exact .inl ⟨c * a, c * b, by filter_upwards [h, h'] with _ u v; rw [u, v]; ring⟩
  rcases c.eq_zero_or_pos with rfl | hc
  · exact .inl ⟨0, 0, by filter_upwards [h]; simp +contextual⟩
  · exact .inr (by filter_upwards [h, h'] with _ u v; rw [u]; exact v.trans (Nat.le_mul_of_pos_left _ hc))

theorem OMA.tmul {f g} (hf : Tame f) (hg : Tame g) : Tame fun n => f n * g n := by
  rcases tri hf with ⟨c, h⟩ | hf'
  · exact cmul h hg
  rcases tri hg with ⟨c, h⟩ | hg'
  · simpa only [mul_comm] using cmul h hf
  · exact .inr (by filter_upwards [hf', hg'] with _ u v using Nat.mul_le_mul u v)

theorem OMA.tpow {f g} (hf : Tame f) (hg : Tame g) : Tame fun n => f n ^ g n := by
  rcases tri hg with ⟨c, h⟩ | hg'
  · have pw : ∀ c, Tame fun n => f n ^ c := fun c => by
      induction c with
      | zero => exact .inl ⟨0, 1, by simp⟩
      | succ c ih => simpa only [pow_succ] using tmul ih hf
    rcases pw c with ⟨a, b, i⟩ | i
    · exact .inl ⟨a, b, by filter_upwards [h, i]; simp +contextual⟩
    · exact .inr (by filter_upwards [h, i]; simp +contextual)
  have key : ∀ᶠ n in atTop, ∀ x, 2 ≤ x → n * n ≤ x ^ g n := by
    filter_upwards [hg', eventually_ge_atTop 4] with n u v x hx
    exact (sqle n v).trans ((Nat.pow_le_pow_right two_pos u).trans (Nat.pow_le_pow_left hx _))
  rcases tri hf with ⟨c, h⟩ | hf'
  · rcases c with _ | _ | c
    · exact .inl ⟨0, 0, by filter_upwards [h, hg', eventually_gt_atTop 0] with n u v w; simp [u, (w.trans_le v).ne']⟩
    · exact .inl ⟨0, 1, by filter_upwards [h]; simp +contextual⟩
    · exact .inr (by filter_upwards [h, key] with _ u v; rw [u]; exact v _ (by omega))
  · exact .inr (by filter_upwards [hf', key, eventually_ge_atTop 2] with _ u v w using v _ (by omega))

theorem OMA.cls (e : Expr) : Tame e.eval := by
  induction e with
  | zero => exact .inl ⟨0, 0, by simp [Expr.eval]⟩
  | one => exact .inl ⟨0, 1, by simp [Expr.eval]⟩
  | input => exact .inl ⟨1, 0, by simp [Expr.eval]⟩
  | add _ _ h i => exact tadd h i
  | mul _ _ h i => exact tmul h i
  | pow _ _ h i => exact tpow h i

theorem OMA.solution : type_of% @OMA.S_mo_338246.main := by
  rintro ⟨e, s, hs, hr⟩
  choose g hg using fun p : Nat.Primes => show ∃ n, e.eval n = p from hr.symm.subset (.inl p.2)
  have hi : g.Injective := fun p q h => Subtype.ext (by rw [← hg p, h, hg q])
  have t : Tendsto g cofinite atTop := Nat.cofinite_eq_atTop ▸ hi.tendsto_cofinite
  rcases OMA.cls e with ⟨a, b, h⟩ | h
  · rcases a.eq_zero_or_pos with rfl | ha
    · obtain ⟨p, u, v⟩ := ((t.eventually h).and
        (Subtype.val_injective.tendsto_cofinite.eventually (eventually_cofinite_ne b))).exists
      exact v (by simpa [hg] using u)
    · obtain ⟨M, hM⟩ := hs.bddAbove
      obtain ⟨N, hN⟩ := eventually_atTop.1 h
      obtain ⟨n, hn, u⟩ : ∃ n, N + M < n ∧ a * n + b = (2 * a + b) * (1 + a * (N + M + 1)) :=
        ⟨2 + (N + M + 1) * (2 * a + b), by nlinarith, by ring⟩
      have := hM ((hr.subset ⟨n, (hN n (by omega)).trans u⟩).resolve_left (Nat.not_prime_mul (by omega) (by simp; omega)))
      nlinarith
  · refine Nat.Primes.not_summable_one_div
      (.of_norm_bounded_eventually ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective hi) ?_)
    filter_upwards [t.eventually (h.and (eventually_gt_atTop 0))] with p ⟨u, v⟩
    rw [hg] at u
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (sq (g p)).trans_le u)

end
