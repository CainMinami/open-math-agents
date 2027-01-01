import OMAStatements.S_arxiv_1901_03785

/-! Pack record lengths at the scale of the empirical mean spacing. -/

namespace OMA.R_arxiv_1901_03785_R1
open Filter
noncomputable section

/-- A maximal gap bound relative to the observed spacing of starts. -/
def H1 : Prop :=
  let allowed (k : ℕ) (H : Finset ℕ) (q r : ℕ) : Prop :=
    H.card = k ∧ 0 ∈ H ∧
    (∀ l : ℕ, l.Prime → ∃ a : Fin l, ∀ h ∈ H, ¬ l ∣ a.val + h) ∧
    1 ≤ r ∧ r < q ∧ r.Coprime q ∧ ∀ h ∈ H, (r + h).Coprime q
  let pattern (H : Finset ℕ) (q r p : ℕ) : Prop :=
    p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
      ∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H
  let gap (S : ℕ → Prop) (a b : ℕ) : Prop :=
    a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
  let spacing (S : ℕ → Prop) (x : ℝ) : ℝ :=
    x / (({n : ℕ | (n : ℝ) ≤ x ∧ S n}.ncard : ℝ) + 1)
  ∀ k : ℕ, 1 ≤ k → ∃ A : ℝ, 0 < A ∧ ∀ H q r, allowed k H q r →
    ∀ᶠ x : ℝ in atTop, ∀ a b, gap (pattern H q r) a b → (b : ℝ) ≤ x →
      ((b - a : ℕ) : ℝ) ≤ A * Real.log x * spacing (pattern H q r) x

/-- Only logarithmically many records improve on a previous record
by less than one empirical spacing. -/
def H2 : Prop :=
  let allowed (k : ℕ) (H : Finset ℕ) (q r : ℕ) : Prop :=
    H.card = k ∧ 0 ∈ H ∧
    (∀ l : ℕ, l.Prime → ∃ a : Fin l, ∀ h ∈ H, ¬ l ∣ a.val + h) ∧
    1 ≤ r ∧ r < q ∧ r.Coprime q ∧ ∀ h ∈ H, (r + h).Coprime q
  let pattern (H : Finset ℕ) (q r p : ℕ) : Prop :=
    p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
      ∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H
  let gap (S : ℕ → Prop) (a b : ℕ) : Prop :=
    a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
  let records (S : ℕ → Prop) (x : ℝ) : Set ℕ :=
    {b | (b : ℝ) ≤ x ∧ ∃ a, gap S a b ∧
      ∀ u v, v < b → gap S u v → v - u < b - a}
  let spacing (S : ℕ → Prop) (x : ℝ) : ℝ :=
    x / (({n : ℕ | (n : ℝ) ≤ x ∧ S n}.ncard : ℝ) + 1)
  let crowded (S : ℕ → Prop) (x : ℝ) (b : ℕ) : Prop :=
    ∃ a u v, gap S a b ∧ v ∈ records S x ∧ v < b ∧ gap S u v ∧
      ((b - a : ℕ) : ℝ) < ((v - u : ℕ) : ℝ) + spacing S x
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ H q r, allowed k H q r →
    ∀ᶠ x : ℝ in atTop, let S := pattern H q r
      ({b ∈ records S x | crowded S x b}.ncard : ℝ) ≤ B * Real.log x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1901_03785.main := by
  classical
  intro h₁ h₂ k hk
  obtain ⟨A, ha, bound⟩ := h₁ k hk
  obtain ⟨B, hb, near⟩ := h₂ k hk
  refine ⟨A + B + k + 2, by linarith, ?_⟩
  intro H hcard hz had q r hr hq hcop hoff
  let allowed (k : ℕ) (H : Finset ℕ) (q r : ℕ) : Prop :=
    H.card = k ∧ 0 ∈ H ∧
    (∀ l : ℕ, l.Prime → ∃ a : Fin l, ∀ h ∈ H, ¬ l ∣ a.val + h) ∧
    1 ≤ r ∧ r < q ∧ r.Coprime q ∧ ∀ h ∈ H, (r + h).Coprime q
  let pattern (H : Finset ℕ) (q r p : ℕ) : Prop :=
    p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
      ∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H
  let gap (S : ℕ → Prop) (a b : ℕ) : Prop :=
    a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
  let records (S : ℕ → Prop) (x : ℝ) : Set ℕ :=
    {b | (b : ℝ) ≤ x ∧ ∃ a, gap S a b ∧
      ∀ u v, v < b → gap S u v → v - u < b - a}
  let spacing (S : ℕ → Prop) (x : ℝ) : ℝ :=
    x / (({n : ℕ | (n : ℝ) ≤ x ∧ S n}.ncard : ℝ) + 1)
  let crowded (S : ℕ → Prop) (x : ℝ) (b : ℕ) : Prop :=
    ∃ a u v, gap S a b ∧ v ∈ records S x ∧ v < b ∧ gap S u v ∧
      ((b - a : ℕ) : ℝ) < ((v - u : ℕ) : ℝ) + spacing S x
  have ok : allowed k H q r := ⟨hcard, hz, had, hr, hq, hcop, hoff⟩
  let S := pattern H q r
  filter_upwards [bound H q r ok, near H q r ok, eventually_ge_atTop (Real.exp 1)]
    with x hmax hnear hx
  change ((records S x).ncard : ℝ) < _
  have px := (Real.exp_pos 1).trans_le hx
  have lx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le px).mpr hx
  have ps : 0 < spacing S x := by dsimp only [spacing]; positivity
  have fin : (records S x).Finite := (Set.finite_Iic ⌊x⌋₊).subset fun b h =>
    Nat.le_floor h.1
  let R := fin.toFinset
  have mem (b : ℕ) : b ∈ R ↔ b ∈ records S x := fin.mem_toFinset
  have pred (b : ℕ) : ∃ a, b ∈ R → gap S a b := by
    by_cases h : b ∈ R
    · obtain ⟨a, hg, _⟩ := ((mem b).mp h).2
      exact ⟨a, fun _ => hg⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose a ga using pred
  let t (b : ℕ) := ((b - a b : ℕ) : ℝ) / spacing S x
  have sep (b v : ℕ) (h : b ∈ R) (g : v ∈ R) (hn : ¬ crowded S x b) (hv : v < b) :
      ⌊t v⌋₊ < ⌊t b⌋₊ := by
    have le : ((v - a v : ℕ) : ℝ) + spacing S x ≤ ((b - a b : ℕ) : ℝ) :=
      le_of_not_gt fun e => hn ⟨a b, a v, v, ga b h, (mem v).mp g, hv, ga v g, e⟩
    have step : t v + 1 ≤ t b := by
      unfold t
      rw [← div_self ps.ne', ← add_div]
      exact div_le_div_of_nonneg_right le ps.le
    apply Nat.le_floor
    rw [Nat.cast_succ]
    exact (add_le_add_left (Nat.floor_le (show 0 ≤ t v by unfold t; positivity)) 1).trans step
  have packed : (R.filter fun b => ¬ crowded S x b).card ≤ ⌊A * Real.log x⌋₊ + 1 := by
    rw [← Finset.card_range (⌊A * Real.log x⌋₊ + 1)]
    apply Finset.card_le_card_of_injOn (fun b => ⌊t b⌋₊)
    · intro b h
      have h' := (Finset.mem_filter.mp h).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor
        ((div_le_iff₀ ps).mpr (hmax _ _ (ga b h') ((mem b).mp h').1))))
    · intro b h v g he
      obtain ⟨h, hn⟩ := Finset.mem_filter.mp h
      obtain ⟨g, gn⟩ := Finset.mem_filter.mp g
      exact le_antisymm (le_of_not_gt fun l => (sep b v h g hn l).ne he.symm)
        (le_of_not_gt fun l => (sep v b g h gn l).ne he)
  have eq : {b ∈ records S x | crowded S x b} = ↑(R.filter (crowded S x)) := by
    ext b
    simp only [Finset.mem_coe, Finset.mem_filter, mem, Set.mem_ofPred_eq]
  change ({b ∈ records S x | crowded S x b}.ncard : ℝ) ≤ _ at hnear
  rw [eq, Set.ncard_coe_finset] at hnear
  rw [Set.ncard_eq_toFinset_card _ fin]
  change (R.card : ℝ) < _
  rw [← Finset.card_filter_add_card_filter_not (s := R) (crowded S x), Nat.cast_add]
  have hp : ((R.filter fun b => ¬ crowded S x b).card : ℝ) ≤ ↑⌊A * Real.log x⌋₊ + 1 :=
    by exact_mod_cast packed
  have lpos : 0 ≤ Real.log x := by linarith
  nlinarith [Nat.floor_le (mul_nonneg ha.le lpos), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) lpos]

end
end OMA.R_arxiv_1901_03785_R1
