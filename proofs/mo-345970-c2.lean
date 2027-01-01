import OMAStatements.S_mo_345970_c2

open ProbabilityTheory
namespace OMA.S_mo_345970_c2

private def Full (p : PMF ℤ) := ∀ x : ℤ, x ∈ p.support ↔ 0 ≤ x

private theorem closedUnder {p : PMF ℤ} (hp : Full p) (op : ℤ → ℤ → ℤ)
    (e : ℤ) (he : 0 ≤ e) (hid : ∀ x, op e x = x)
    (hc : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ op a b) : Full (iidLaw op p) := by
  intro x
  unfold iidLaw
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact hc a b ((hp a).mp ha) ((hp b).mp hb)
  · intro hx
    refine ⟨e, (hp e).mpr he, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, (hp x).mpr hx, hid x⟩

-- Each node has a sum child and a product child.
private noncomputable def tree : ℕ → {p : PMF ℤ // Full p}
  | 0 => by
    let g := geometricPMF (p := 1/2) (by norm_num) (by norm_num)
    refine ⟨g.map (fun k : ℕ => (k : ℤ)), ?_⟩
    intro x
    rw [PMF.mem_support_map_iff (fun k : ℕ => (k : ℤ)) g x]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact Int.natCast_nonneg _
    · intro hx
      refine ⟨x.toNat, ?_, Int.toNat_of_nonneg hx⟩
      change ENNReal.ofReal (geometricPMFReal (1/2) x.toNat) ≠ 0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (geometricPMFReal_pos (by norm_num) (by norm_num)))
  | n + 1 =>
    let q := tree (n / 2)
    if n % 2 = 0 then
      ⟨_, closedUnder q.property (· + ·) 0 le_rfl zero_add (fun _ _ => add_nonneg)⟩
    else
      ⟨_, closedUnder q.property (· * ·) 1 zero_le_one one_mul (fun _ _ => mul_nonneg)⟩
termination_by n => n
decreasing_by omega

end OMA.S_mo_345970_c2

open OMA.S_mo_345970_c2

theorem OMA.solution : type_of% @OMA.S_mo_345970_c2.main := by
  refine ⟨fun n => (tree n).val, fun n => 2*n+1, fun n => 2*n+1+1,
    fun n => ⟨(tree n).property, ?_, ?_⟩⟩
  · change _ = (tree (2*n).succ).val
    rw [tree.eq_2 (2*n), if_pos (show 2*n % 2 = 0 by omega)]
    simp only [show 2*n / 2 = n by omega]
  · change _ = (tree (2*n+1).succ).val
    rw [tree.eq_2 (2*n+1), if_neg (show (2*n+1) % 2 ≠ 0 by omega)]
    simp only [show (2*n+1) / 2 = n by omega]
