import OMAStatements.S_mse_3566870_c2

open Finset
namespace OMA.S_mse_3566870_c2

variable {U : Type} [DecidableEq U] {F : Finset (Finset U)} {x y : U}

private lemma in_ground : x ∈ ground F ↔ ∃ S ∈ F, x ∈ S := by
  simp [ground]

private lemma top_mem (h : unionClosed F) {G : Finset (Finset U)}
    (hs : G ⊆ F) (hne : G.Nonempty) : ground G ∈ F := by
  induction G using Finset.induction_on with
  | empty => simp at hne
  | @insert A G _ ih =>
    have ha := hs (mem_insert_self A G)
    rcases G.eq_empty_or_nonempty with rfl | hg
    · simpa [ground] using ha
    · have ht := ih (fun _ hB => hs (mem_insert_of_mem hB)) hg
      simpa [ground] using h A ha (ground G) ht

private lemma characterization (h : unionClosed F) :
    minimal F ↔ independent F ∧ ∀ a ∈ ground F, ∃ S ∈ F, a ∉ S := by
  constructor
  · intro hm
    constructor
    · intro a ha T hT
      obtain ⟨S, hs, has, he⟩ := hm a ha
      rcases (S ∩ T).eq_empty_or_nonempty with hi | ⟨b, hb⟩
      · exact Or.inr ⟨S, hs, has, hi⟩
      obtain ⟨hbs, hbt⟩ := mem_inter.mp hb
      exact Or.inl ⟨S.erase a, he, notMem_erase _ _, b,
        mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hT hbt)).1, hbs⟩, hbt⟩⟩
    · intro a ha
      obtain ⟨S, _, _, he⟩ := hm a ha
      exact ⟨S.erase a, he, notMem_erase _ _⟩
  · rintro ⟨hi, hav⟩ a ha
    let G := F.filter (fun S => a ∉ S)
    let M := ground G
    obtain ⟨A, hA, hn⟩ := hav a ha
    have hM : M ∈ F := top_mem h (filter_subset _ _) ⟨A, mem_filter.mpr ⟨hA, hn⟩⟩
    have ham : a ∉ M := by
      intro hm
      obtain ⟨B, hb, hab⟩ := in_ground.mp hm
      exact (mem_filter.mp hb).2 hab
    let T := (ground F).erase a \ M
    rcases hi a ha T (sdiff_subset) with ⟨S, hs, hn', b, hb⟩ | ⟨S, hs, has, he⟩
    · obtain ⟨hbs, hbt⟩ := mem_inter.mp hb
      exact ((mem_sdiff.mp hbt).2 (in_ground.mpr ⟨S, mem_filter.mpr ⟨hs, hn'⟩, hbs⟩)).elim
    · refine ⟨S ∪ M, h S hs M hM, mem_union_left _ has, ?_⟩
      have eq : (S ∪ M).erase a = M := by
        ext b
        constructor
        · intro hb
          obtain ⟨hne, hu⟩ := mem_erase.mp hb
          rcases mem_union.mp hu with hbs | hbm
          · by_contra hbm
            have ht : b ∈ T := mem_sdiff.mpr
              ⟨mem_erase.mpr ⟨hne, in_ground.mpr ⟨S, hs, hbs⟩⟩, hbm⟩
            exact (nonempty_iff_ne_empty.mp ⟨b, mem_inter.mpr ⟨hbs, ht⟩⟩) he
          · exact hbm
        · intro hb
          exact mem_erase.mpr ⟨fun e => ham (e ▸ hb), mem_union_right _ hb⟩
      rwa [eq]

private lemma ground_delete (F : Finset (Finset U)) (x : U) :
    ground (delete F x) = (ground F).erase x := by
  ext y
  rw [in_ground, mem_erase, in_ground]
  constructor
  · rintro ⟨B, hb, hy⟩
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    exact ⟨(mem_erase.mp hy).1, A, ha, (mem_erase.mp hy).2⟩
  · rintro ⟨hne, A, ha, hy⟩
    exact ⟨A.erase x, mem_image_of_mem _ ha, mem_erase.mpr ⟨hne, hy⟩⟩

private lemma closed_delete (h : unionClosed F) (x : U) : unionClosed (delete F x) := by
  intro A ha B hb
  obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨S ∪ T, h S hs T ht, erase_union_distrib S T x⟩

private lemma minimal_delete (hm : minimal F) (x : U) : minimal (delete F x) := by
  intro a ha
  rw [ground_delete, mem_erase] at ha
  obtain ⟨S, hs, has, he⟩ := hm a ha.2
  refine ⟨S.erase x, mem_image_of_mem _ hs, mem_erase.mpr ⟨ha.1, has⟩,
    mem_image.mpr ⟨S.erase a, he, ?_⟩⟩
  ext b
  simp [and_left_comm]

/- Erasing x identifies exactly the two members of each x-pair.
   Keep the lower member as representative of every such fibre. -/
private def reps (F : Finset (Finset U)) (x : U) := F \ pairs F x

private lemma representative {S : Finset U} (hs : S ∈ delete F x) :
    ∃ A ∈ reps F x, A.erase x = S := by
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hs
  by_cases hp : A ∈ pairs F x
  · have he := (mem_filter.mp hp).2.2
    refine ⟨A.erase x, mem_sdiff.mpr ⟨he, ?_⟩, erase_eq_of_notMem (notMem_erase _ _)⟩
    exact fun h => notMem_erase _ _ (mem_filter.mp h).2.1
  · exact ⟨A, mem_sdiff.mpr ⟨ha, hp⟩, rfl⟩

private lemma rep_count (F : Finset (Finset U)) (x : U) :
    (delete F x).card = (reps F x).card := by
  have he : delete F x = (reps F x).image (fun A => A.erase x) := by
    ext S
    constructor
    · exact fun h => mem_image.mpr (representative h)
    · intro h
      obtain ⟨A, ha, rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_sdiff.mp ha).1
  rw [he]
  apply card_image_of_injOn
  intro A ha B hb heq
  change A.erase x = B.erase x at heq
  obtain ⟨haF, haP⟩ := mem_sdiff.mp ha
  obtain ⟨hbF, hbP⟩ := mem_sdiff.mp hb
  by_cases hA : x ∈ A
  · by_cases hB : x ∈ B
    · simpa [insert_erase hA, insert_erase hB] using congrArg (insert x) heq
    · rw [erase_eq_of_notMem hB] at heq
      exact (haP (mem_filter.mpr ⟨haF, hA, heq.symm ▸ hbF⟩)).elim
  · rw [erase_eq_of_notMem hA] at heq
    by_cases hB : x ∈ B
    · exact (hbP (mem_filter.mpr ⟨hbF, hB, heq ▸ haF⟩)).elim
    · rwa [erase_eq_of_notMem hB] at heq

private lemma count_delete (F : Finset (Finset U)) (x : U) :
    (delete F x).card + (pairs F x).card = F.card := by
  rw [rep_count]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

private lemma decrease (hm : minimal F) (hx : x ∈ ground F) :
    (delete F x).card < F.card := by
  obtain ⟨S, hs, hxs, he⟩ := hm x hx
  have hp : 0 < (pairs F x).card := card_pos.mpr ⟨S, mem_filter.mpr ⟨hs, hxs, he⟩⟩
  have := count_delete F x
  omega

private def freq (F : Finset (Finset U)) (y : U) := (F.filter (fun A => y ∈ A)).card

private lemma freq_bound (F : Finset (Finset U)) (x y : U) :
    freq (delete F x) y ≤ freq (reps F x) y := by
  have hs : (delete F x).filter (fun A => y ∈ A) ⊆
      ((reps F x).filter (fun A => y ∈ A)).image (fun A => A.erase x) := by
    intro S h
    obtain ⟨hs, hy⟩ := mem_filter.mp h
    obtain ⟨A, ha, rfl⟩ := representative hs
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha, (mem_erase.mp hy).2⟩)
  exact (card_le_card hs).trans card_image_le

private lemma base (hx : x ∈ ground F) (he : ¬ (ground (delete F x)).Nonempty) :
    frankl F := by
  refine ⟨x, hx, ?_⟩
  have hem : ∀ A ∈ F, x ∉ A → A = ∅ := by
    intro A ha hna
    apply eq_empty_of_forall_notMem
    intro y hy
    apply he
    rw [ground_delete]
    exact ⟨y, mem_erase.mpr ⟨fun e => hna (e ▸ hy), in_ground.mpr ⟨A, ha, hy⟩⟩⟩
  have hle : (F.filter (fun A => x ∉ A)).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (hem A (mem_filter.mp ha).1 (mem_filter.mp ha).2).trans
      (hem B (mem_filter.mp hb).1 (mem_filter.mp hb).2).symm
  obtain ⟨S, hs, hxs⟩ := in_ground.mp hx
  have hp : 0 < (F.filter (fun A => x ∈ A)).card := card_pos.mpr
    ⟨S, mem_filter.mpr ⟨hs, hxs⟩⟩
  have := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  omega

/- If no pair contains y, every member containing y must contain x:
   otherwise its unions with both members of a pair give a pair containing y. -/
private lemma gain (h : unionClosed F) (hp : (pairs F x).Nonempty) (y : U) :
    freq (reps F x) y < freq F y ∨ freq (reps F x) y < freq F x := by
  by_cases hy : ∃ S ∈ pairs F x, y ∈ S
  · obtain ⟨S, hs, hys⟩ := hy
    left
    apply card_lt_card
    apply (ssubset_iff_of_subset _).mpr
    · exact ⟨S, mem_filter.mpr ⟨(mem_filter.mp hs).1, hys⟩,
        fun hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hs⟩
    · intro A ha
      obtain ⟨ha, hya⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hya⟩
  · obtain ⟨S, hs⟩ := hp
    obtain ⟨hsF, hxs, he⟩ := mem_filter.mp hs
    right
    apply card_lt_card
    apply (ssubset_iff_of_subset _).mpr
    · exact ⟨S, mem_filter.mpr ⟨hsF, hxs⟩,
        fun hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hs⟩
    · intro A ha
      obtain ⟨ha, hya⟩ := mem_filter.mp ha
      have haF := (mem_sdiff.mp ha).1
      refine mem_filter.mpr ⟨haF, ?_⟩
      by_contra hna
      apply hy
      refine ⟨S ∪ A, mem_filter.mpr ⟨h S hsF A haF, mem_union_left _ hxs, ?_⟩,
        mem_union_right _ hya⟩
      rw [erase_union_distrib, erase_eq_of_notMem hna]
      exact h _ he _ haF

private lemma lift_small (h : unionClosed F) (hx : x ∈ ground F)
    (hp : (pairs F x).card < 3) (hd : frankl (delete F x)) : frankl F := by
  obtain ⟨a, ha, hf⟩ := hd
  change (delete F x).card ≤ 2 * freq (delete F x) a at hf
  rw [ground_delete, mem_erase] at ha
  have hb := freq_bound F x a
  have hc := count_delete F x
  rcases (pairs F x).eq_empty_or_nonempty with he | hn
  · refine ⟨a, ha.2, ?_⟩
    change F.card ≤ 2 * freq F a
    have hr : reps F x = F := by simp [reps, he]
    rw [hr] at hb
    rw [he, card_empty] at hc
    omega
  · rcases gain h hn a with hg | hg
    · refine ⟨a, ha.2, ?_⟩
      change F.card ≤ 2 * freq F a
      omega
    · refine ⟨x, hx, ?_⟩
      change F.card ≤ 2 * freq F x
      omega

private lemma three_minimal (ht : ∀ a ∈ ground F, 3 ≤ (pairs F a).card) :
    minimal F := by
  intro a ha
  obtain ⟨A, hA⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (ht a ha))
  exact ⟨A, (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩

/- Induct on the ground size so that even the preliminary deletions
   which preserve the number of sets are covered by the same induction. -/
private lemma reduction
    (step : ∀ {V : Type} [DecidableEq V] (G : Finset (Finset V)), unionClosed G →
      (∀ a ∈ ground G, 3 ≤ (pairs G a).card) → ∀ a ∈ ground G,
      (ground (delete G a)).Nonempty → frankl (delete G a) → frankl G) :
    conjecture := by
  intro V inst G
  suffices aux : ∀ n : ℕ, ∀ F : Finset (Finset V), (ground F).card ≤ n →
      unionClosed F → (ground F).Nonempty → frankl F from
    aux _ G le_rfl
  intro n
  induction n with
  | zero =>
    intro F hb _ hn
    exact ((Nat.not_lt_of_le hb) (card_pos.mpr hn)).elim
  | succ n ih =>
    intro F hb h hn
    have recStep : ∀ a ∈ ground F,
        ((ground (delete F a)).Nonempty → frankl (delete F a) → frankl F) → frankl F := by
      intro a ha lift
      by_cases hd : (ground (delete F a)).Nonempty
      · apply lift hd
        apply ih _ _ (closed_delete h a) hd
        rw [ground_delete]
        have := card_erase_lt_of_mem ha
        omega
      · exact base ha hd
    by_cases ht : ∀ a ∈ ground F, 3 ≤ (pairs F a).card
    · obtain ⟨a, ha⟩ := hn
      exact recStep a ha (step F h ht a ha)
    · push Not at ht
      obtain ⟨a, ha, hp⟩ := ht
      exact recStep a ha (fun _ => lift_small h ha hp)

end OMA.S_mse_3566870_c2

open OMA.S_mse_3566870_c2

theorem OMA.solution : type_of% @OMA.S_mse_3566870_c2.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro V inst F h
    exact characterization h
  · intro V inst F h hm x hx
    exact ⟨closed_delete h x, minimal_delete hm x, decrease hm hx⟩
  · intro hc V inst F h hn _
    exact hc F h hn
  · intro hr
    apply reduction
    intro V inst F h ht a ha _ _
    exact hr F h ⟨a, ha⟩ ht
  · intro hc V inst F h _ a ha _ _
    exact hc F h ⟨a, ha⟩
  · intro hs
    apply reduction
    intro V inst F h ht
    exact hs F h (three_minimal ht)
