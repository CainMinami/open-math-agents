import OMAStatements.S_mo_26663_c2

open OMA.S_mo_26663_c2 Filter

namespace ConeCount

private lemma delta (b : Frame) (i j : Fin 3) :
    b.coord i (b j) = if j = i then 1 else 0 :=
  b.repr_self_apply j i

private def orient (s : Bool) (w : Point) : Point := if s then w else -w

private lemma majority (b : Frame) (w : Point) (h : ∀ i, b.coord i w ≠ 0) :
    ∃ s : Bool, ∃ j : Fin 3, ∀ i ≠ j, 0 < b.coord i (orient s w) := by
  simp only [Module.Basis.coord_apply] at h
  rcases lt_or_gt_of_ne (h 0) with a | a <;>
    rcases lt_or_gt_of_ne (h 1) with d | d <;>
    rcases lt_or_gt_of_ne (h 2) with e | e
  · exact ⟨false, 0, by intro i; fin_cases i <;> simp [orient, d, e]⟩
  · exact ⟨false, 2, by intro i; fin_cases i <;> simp [orient, a, d]⟩
  · exact ⟨false, 1, by intro i; fin_cases i <;> simp [orient, a, e]⟩
  · exact ⟨true, 0, by intro i; fin_cases i <;> simp [orient, d, e]⟩
  · exact ⟨false, 0, by intro i; fin_cases i <;> simp [orient, d, e]⟩
  · exact ⟨true, 1, by intro i; fin_cases i <;> simp [orient, a, e]⟩
  · exact ⟨true, 2, by intro i; fin_cases i <;> simp [orient, a, d]⟩
  · exact ⟨true, 0, by intro i; fin_cases i <;> simp [orient, d, e]⟩

private lemma enter {v : Point} {c : Finset Point} {b : Frame} (hb : EdgeFrame v c b)
    (u : Point) (j : Fin 3) (h : ∀ i ≠ j, 0 < b.coord i u) :
    ∀ᶠ r : ℝ in atTop, Enters v c (u + r • b j) := by
  filter_upwards [eventually_gt_atTop (-b.coord j u)] with r hr
  refine ⟨b, hb, fun i => ?_⟩
  rw [map_add, map_smul, delta, smul_eq_mul]
  by_cases hij : j = i
  · subst i
    simp only [if_true, mul_one]
    linarith
  · simpa [hij] using h i (Ne.symm hij)

/-- A generic direction or its negative has at least two positive coordinates.
Adding a large multiple of the remaining edge then enters the cone. Thus the
sign and the endpoint of that edge uniquely determine the cell. -/
lemma bound {S : Finset Point} {t : Cells} (ht : t ∈ triangulations S)
    {v : Point} (hv : v ∈ S) : degree v t ≤ 2 * (S.card - 1) := by
  classical
  obtain ⟨htS, hm⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp htS
  let T := t.filter (fun c => v ∈ c)
  have mem (c : ↥T) : c.val ∈ t ∧ v ∈ c.val := Finset.mem_filter.mp c.property
  choose b hb using fun c : ↥T => hm.2.2.2.1 c.val (mem c).1 v (mem c).2
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun k : ↥T × Fin 3 => (b k.1).coord k.2)
    (fun k => ⟨b k.1 k.2, by rw [delta, if_pos rfl]; exact one_ne_zero⟩)
  choose s j hj using fun c : ↥T => majority (b c) w (fun i => hw (c, i))
  have endpoint (c : ↥T) : v + b c (j c) ∈ S.erase v := by
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_powersetCard.mp
      (sub (mem c).1)).1 (hb c (j c))⟩
    intro he
    exact (b c).ne_zero (j c) (add_left_cancel (he.trans (add_zero v).symm))
  let label : ↥T → Bool × ↥(S.erase v) := fun c => (s c, ⟨_, endpoint c⟩)
  have inj : Function.Injective label := by
    intro c d he
    have hs : s c = s d := congrArg Prod.fst he
    have he' : v + b c (j c) = v + b d (j d) :=
      congrArg (fun z : Bool × ↥(S.erase v) => z.2.val) he
    have hc := enter (hb c) _ (j c) (hj c)
    rw [hs, add_left_cancel he'] at hc
    obtain ⟨r, hr, hr'⟩ := (hc.and (enter (hb d) _ (j d) (hj d))).exists
    exact Subtype.ext (hm.2.2.2.2 _ (mem c).1 _ (mem d).1 v (mem c).2 (mem d).2 _ hr hr')
  change T.card ≤ _
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Finset.card_erase_of_mem hv] using Fintype.card_le_of_injective label inj

end ConeCount

theorem OMA.solution : type_of% @OMA.S_mo_26663_c2.main := by
  intro S hn _ hT
  have h : (∑ t ∈ triangulations S, ∑ v ∈ S, degree v t) ≤
      (triangulations S).card * (S.card * (2 * (S.card - 1))) := by
    calc
      _ ≤ ∑ _t ∈ triangulations S, ∑ _v ∈ S, 2 * (S.card - 1) :=
        Finset.sum_le_sum fun _ ht => Finset.sum_le_sum fun _ hv => ConeCount.bound ht hv
      _ = _ := by simp
  have hp := Finset.card_pos.mpr hT
  have hs : 1 ≤ S.card := by omega
  apply (div_le_iff₀ (by positivity)).mpr
  refine le_trans (Nat.cast_le.mpr h) ?_
  push_cast [Nat.cast_sub hs]
  exact le_of_eq (by ring)
