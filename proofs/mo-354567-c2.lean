import OMAStatements.S_mo_354567_c2

open Filter Cardinal OMA.S_mo_354567_c2

namespace SmallIntervals
noncomputable section

def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma positive (n : ℕ) : 0 < rad n := by
  unfold rad
  positivity

lemma anti : Antitone rad := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

lemma available (x : ℝ) : ∃ n : ℕ, 0 < x → rad n < x := by
  by_cases h : 0 < x
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
    exact ⟨n, fun _ => hn⟩
  exact ⟨0, fun hx => (h hx).elim⟩

def idx (x : ℕ → ℝ) (n : ℕ) := (available (x n)).choose

def eps (f : ℕ → ℕ) (n : ℕ) := rad (max (f n) n)

lemma tiny (f : ℕ → ℕ) (U : Ultrafilter ℕ) (hU : Free U) :
    Infinitesimal U (eps f) := by
  refine ⟨Germ.coe_pos.mpr (.of_forall fun _ => positive _), ?_⟩
  intro r hr
  obtain ⟨k, hk⟩ := available r
  change (eps f : Star U) < ((fun _ : ℕ => r) : Star U)
  apply Germ.coe_lt.mpr
  filter_upwards [(eventually_ge_atTop k).filter_mono hU] with n hn
  exact lt_of_le_of_lt (anti (hn.trans (le_max_right _ _))) (hk hr)

lemma below {x : ℕ → ℝ} {g : ℕ → ℕ} {U : Ultrafilter ℕ}
    (hU : Free U) (hx : 0 < (x : Star U)) (hg : idx x ≤ᶠ[atTop] g) :
    (eps g : Star U) < (x : Star U) := by
  apply Germ.coe_lt.mpr
  filter_upwards [Germ.coe_pos.mp hx, hg.filter_mono hU] with n hn h
  exact lt_of_le_of_lt (anti (h.trans (le_max_left _ _))) ((available (x n)).choose_spec hn)

lemma bounded {ι : Type} (h : #ι < b) (f : ι → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[atTop] g := by
  by_contra! hn
  have hu : Unbounded (Set.range f) := by
    intro g
    obtain ⟨i, hi⟩ := hn g
    exact ⟨f i, ⟨i, rfl⟩, hi⟩
  have hb : b ≤ #(Set.range f) :=
    csInf_le (OrderBot.bddBelow _) ⟨_, hu, rfl⟩
  exact h.not_ge (hb.trans mk_range_le)

lemma witness (P : Set (ℕ → ℕ) → Prop) (hp : P Set.univ) :
    ∃ F, P F ∧ sInf {c : Cardinal | ∃ A, P A ∧ c = #A} = #F := by
  exact csInf_mem (s := {c : Cardinal | ∃ A, P A ∧ c = #A})
    ⟨_, Set.univ, hp, rfl⟩

lemma uniformSmall (A : Set (ℕ → ℝ)) (ha : #A < b)
    (ht : ∀ a ∈ A, ∀ U, Free U → Infinitesimal U a) : UniformMeet A := by
  obtain ⟨g, hg⟩ := bounded ha (fun a : A => idx a.val)
  exact ⟨eps g, fun U hU => ⟨(tiny g U hU).1, fun a h =>
    below hU (ht a h U hU).1 (hg ⟨a, h⟩)⟩⟩

lemma uniformFail (F : Set (ℕ → ℕ)) (hf : Unbounded F) :
    ¬ UniformMeet (eps '' F) := by
  rintro ⟨x, hx⟩
  obtain ⟨f, h, hn⟩ := hf (idx x)
  apply hn
  change {n | f n ≤ idx x n} ∈ (atTop : Filter ℕ)
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  obtain ⟨hp, hl⟩ := hx U hU
  have he := Germ.coe_lt.mp (hl (eps f) ⟨f, h, rfl⟩)
  change ∀ᶠ n in (U : Filter ℕ), f n ≤ idx x n
  filter_upwards [Germ.coe_pos.mp hp, he] with n hpos hlt
  by_contra! hh
  have hle : eps f n ≤ rad (idx x n) := anti (hh.le.trans (le_max_left _ _))
  exact (not_lt_of_ge hle) (((available (x n)).choose_spec hpos).trans hlt)

lemma localSmall (U : Ultrafilter ℕ) (hU : Free U) (A : Set (Star U))
    (ha : #A < b) (hp : ∀ a ∈ A, 0 < a) : MeetAt U A := by
  have rep (a : A) : ∃ x : ℕ → ℝ, (x : Star U) = a.val := by
    induction a.val using Germ.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  choose x hx using rep
  obtain ⟨g, hg⟩ := bounded ha (fun i => idx (x i))
  refine ⟨eps g, (tiny g U hU).1, fun a h => ?_⟩
  have eq : (x ⟨a,h⟩ : Star U) = a := hx _
  rw [← eq]
  exact below hU (eq.symm ▸ hp a h) (hg ⟨a,h⟩)

lemma finiteMeet (U : Ultrafilter ℕ) (B : Set (Star U)) (hf : B.Finite)
    (hp : ∀ a ∈ B, 0 < a) : MeetAt U B := by
  induction B, hf using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨x, hx, hl⟩ := ih (fun y hy => hp y (Set.mem_insert_of_mem _ hy))
    have ha := hp a (Set.mem_insert _ _)
    obtain ⟨z, hz, hmin⟩ := exists_between (lt_min hx ha)
    obtain ⟨hzx, hza⟩ := lt_min_iff.mp hmin
    refine ⟨z, hz, fun y hy => ?_⟩
    rcases Set.mem_insert_iff.mp hy with rfl | h
    · exact hza
    exact hzx.trans (hl y h)

end
end SmallIntervals

open SmallIntervals

theorem OMA.solution : type_of% @OMA.S_mo_354567_c2.main := by
  constructor
  · intro hb
    refine ⟨uniformSmall, ?_⟩
    have hu : Unbounded Set.univ := by
      intro g
      refine ⟨fun i => g i + 1, Set.mem_univ _, fun h => ?_⟩
      obtain ⟨i, hi⟩ := h.exists
      exact Nat.not_succ_le_self _ hi
    obtain ⟨F, hf, he⟩ := witness Unbounded hu
    change b = #F at he
    have ht : ∀ a ∈ eps '' F, ∀ U, Free U → Infinitesimal U a := by
      rintro _ ⟨f, _, rfl⟩
      exact tiny f
    have hn := uniformFail F hf
    have eq : #(eps '' F) = b := le_antisymm (mk_image_le.trans he.ge)
      (le_of_not_gt fun h => hn (uniformSmall _ h ht))
    exact ⟨_, eq, eq.trans_lt hb, ht, hn⟩
  intro hd U hU
  refine ⟨localSmall U hU, ?_⟩
  have hu : Dominating Set.univ := fun g => ⟨g, Set.mem_univ _, Eventually.of_forall (fun _ => le_rfl)⟩
  obtain ⟨F, hf, he⟩ := witness Dominating hu
  change d = #F at he
  let A : Set (Star U) := (fun f => (eps f : Star U)) '' F
  have hc : #A ≤ d := mk_image_le.trans he.ge
  have ht : ∀ a ∈ A, Infinitesimal U a := by
    rintro _ ⟨f, _, rfl⟩
    exact tiny f U hU
  refine ⟨A, hc, hc.trans_lt hd, ht, fun B hB hfin =>
    finiteMeet U B hfin (fun a ha => (ht a (hB ha)).1), ?_⟩
  rintro ⟨x, hx, hl⟩
  induction x using Germ.inductionOn with
  | _ x =>
    obtain ⟨f, h, hg⟩ := hf (idx x)
    exact (below hU hx hg).not_ge (hl _ ⟨f, h, rfl⟩).le
