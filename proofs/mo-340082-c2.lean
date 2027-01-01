import OMAStatements.S_mo_340082_c2

open Finset
namespace RectangleLists

abbrev Cell := ℕ × ℕ

def arc (r : Cell → ℕ) (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ r y < r x) ∨ (x.2 = y.2 ∧ r x < r y)

-- 各行提出最小秩的格子。同列有冲突时淘汰较小者。
private theorem kernel (r : Cell → ℕ) (s : Finset Cell) :
    ∃ K : Finset Cell, K ⊆ s ∧
      (∀ x ∈ K, ∀ y ∈ K, ¬ arc r x y) ∧
      ∀ x ∈ s, x ∉ K → ∃ y ∈ K, arc r x y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let P := s.filter fun x => ∀ y ∈ s, x.1 = y.1 → r x ≤ r y
    by_cases h : ∀ x ∈ P, ∀ y ∈ P, ¬ arc r x y
    · refine ⟨P, filter_subset _ _, h, ?_⟩
      intro x hx hn
      obtain ⟨y, hy, hmin⟩ := exists_min_image (s.filter fun z => x.1 = z.1) r
        ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      obtain ⟨hys, he⟩ := mem_filter.mp hy
      refine ⟨y, mem_filter.mpr ⟨hys, fun z hz eq =>
        hmin z (mem_filter.mpr ⟨hz, he.trans eq⟩)⟩, Or.inl ⟨he, ?_⟩⟩
      by_contra! hl
      exact hn (mem_filter.mpr ⟨hx, fun z hz eq =>
        hl.trans (hmin z (mem_filter.mpr ⟨hz, eq⟩))⟩)
    push Not at h
    obtain ⟨x, hx, y, hy, a⟩ := h
    obtain ⟨xs, _⟩ := mem_filter.mp hx
    obtain ⟨ys, ym⟩ := mem_filter.mp hy
    rcases a with ⟨e,l⟩ | ⟨e,l⟩
    · exact False.elim ((not_lt_of_ge (show r x ≤ r y from (mem_filter.mp hx).2 y ys e)) l)
    obtain ⟨K, sub, ind, dom⟩ := ih (s.erase x) (erase_ssubset xs)
    refine ⟨K, sub.trans (erase_subset _ _), ind, ?_⟩
    intro z hz hn
    by_cases ez : z = x
    · subst z
      by_cases ky : y ∈ K
      · exact ⟨y, ky, Or.inr ⟨e,l⟩⟩
      have ne : y ≠ x := by intro eq; rw [eq] at l; exact lt_irrefl _ l
      obtain ⟨w, hw, aw⟩ := dom y (mem_erase.mpr ⟨ne,ys⟩) ky
      rcases aw with ⟨ew,lw⟩ | ⟨ew,lw⟩
      · exact False.elim ((not_lt_of_ge (ym w (mem_erase.mp (sub hw)).2 ew)) lw)
      exact ⟨w, hw, Or.inr ⟨e.trans ew, lt_trans l lw⟩⟩
    exact dom z (mem_erase.mpr ⟨ez,hz⟩) hn

open scoped Classical in
private theorem color (r : Cell → ℕ) (s : Finset Cell) (L : Cell → Finset ℕ)
    (size : ∀ x ∈ s, (s.filter (arc r x)).card < (L x).card) :
    ∃ f : Cell → ℕ, (∀ x ∈ s, f x ∈ L x) ∧
      ∀ x ∈ s, ∀ y ∈ s, arc r x y → f x ≠ f y := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · subst s
      exact ⟨fun _ => 0, by simp⟩
    obtain ⟨c,hc⟩ := card_pos.mp (Nat.zero_lt_of_lt (size a ha))
    let T := s.filter fun x => c ∈ L x
    obtain ⟨K, sub, ind, dom⟩ := kernel r T
    have atT : a ∈ T := mem_filter.mpr ⟨ha,hc⟩
    have kn : K.Nonempty := by
      by_cases h : a ∈ K
      · exact ⟨a,h⟩
      obtain ⟨b,hb,_⟩ := dom a atT h
      exact ⟨b,hb⟩
    have sm := sdiff_ssubset (sub.trans (filter_subset _ _)) kn
    have bound : ∀ x ∈ s \ K, ((s \ K).filter (arc r x)).card < ((L x).erase c).card := by
      intro x hx
      obtain ⟨xs,xk⟩ := mem_sdiff.mp hx
      have le : (s \ K).filter (arc r x) ⊆ s.filter (arc r x) :=
        filter_subset_filter _ sdiff_subset
      have orig := size x xs
      by_cases h : c ∈ L x
      · obtain ⟨y,yk,ay⟩ := dom x (mem_filter.mpr ⟨xs,h⟩) xk
        have lt := card_lt_card ((ssubset_iff_of_subset le).mpr
          ⟨y, mem_filter.mpr ⟨(mem_filter.mp (sub yk)).1,ay⟩,
           fun hy => (mem_sdiff.mp (mem_filter.mp hy).1).2 yk⟩)
        have := card_erase_add_one h
        omega
      rw [erase_eq_of_notMem h]
      exact lt_of_le_of_lt (card_le_card le) orig
    obtain ⟨f,hf,proper⟩ := ih _ sm _ bound
    refine ⟨fun x => if x ∈ K then c else f x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · rename_i h
        exact (mem_filter.mp (sub h)).2
      · rename_i h
        exact (mem_erase.mp (hf x (mem_sdiff.mpr ⟨hx,h⟩))).2
    intro x hx y hy axy
    by_cases xk : x ∈ K <;> by_cases yk : y ∈ K <;> simp only [xk,yk,if_true,if_false]
    · exact False.elim (ind x xk y yk axy)
    · exact (mem_erase.mp (hf y (mem_sdiff.mpr ⟨hy,yk⟩))).1.symm
    · exact (mem_erase.mp (hf x (mem_sdiff.mpr ⟨hx,xk⟩))).1
    · exact proper x (mem_sdiff.mpr ⟨hx,xk⟩) y (mem_sdiff.mpr ⟨hy,yk⟩) axy

private theorem diagonal (k : ℕ) (L : Cell → Finset ℕ)
    (h : ∀ i < k, k ≤ (L (i,i)).card) :
    ∃ d : ℕ → ℕ, (∀ i < k, d i ∈ L (i,i)) ∧ ∀ i < k, ∀ j < k, d i = d j → i = j := by
  induction k with
  | zero => exact ⟨id, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, inj⟩ := ih fun i hi =>
      Nat.le_of_succ_le (h i (Nat.lt_succ_of_lt hi))
    have small : ((range k).image d).card < (L (k,k)).card :=
      lt_of_le_of_lt (card_image_le.trans_eq (card_range k)) (h k (by omega))
    obtain ⟨c,hc,fresh⟩ := exists_mem_notMem_of_card_lt_card small
    have neq : ∀ i < k, d i ≠ c := fun i hi eq =>
      fresh (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
    refine ⟨fun i => if i = k then c else d i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · subst i; exact hc
      · exact hd i (by omega)
    intro i hi j hj
    dsimp only
    split <;> split
    · omega
    · exact fun eq => False.elim (neq j (by omega) eq.symm)
    · exact fun eq => False.elim (neq i (by omega) eq)
    · exact inj i (by omega) j (by omega)

def rank (k : ℕ) (x : Cell) := if x.1 ≤ x.2 then x.2 - x.1 else k + x.2 - x.1

def inside (k : ℕ) (x : Cell) : Prop := x.1 < k ∧ x.2 < k ∧ x.1 ≠ x.2

private theorem bounds {k : ℕ} {x : Cell} (hx : inside k x) :
    0 < rank k x ∧ rank k x < k := by
  unfold inside at hx
  unfold rank
  split <;> omega

private theorem uniqueRank {k : ℕ} {x y : Cell} (hx : inside k x) (hy : inside k y)
    (same : x.1 = y.1 ∨ x.2 = y.2) (eq : rank k x = rank k y) : x = y := by
  unfold inside at hx hy
  unfold rank at eq
  apply Prod.ext <;> split_ifs at eq <;> omega

open scoped Classical in
private theorem degree (k : ℕ) (s : Finset Cell) (hs : ∀ x ∈ s, inside k x)
    (x : Cell) (hx : x ∈ s) :
    (s.filter (arc (rank k) x)).card + 2 ≤ k := by
  let t := (range k).erase 0
  obtain ⟨hp,hl⟩ := bounds (hs x hx)
  have h0 := card_erase_add_one (show 0 ∈ range k from mem_range.mpr (by omega))
  rw [card_range] at h0
  have hr := card_erase_add_one (show rank k x ∈ t from
    mem_erase.mpr ⟨hp.ne',mem_range.mpr hl⟩)
  have le : (s.filter (arc (rank k) x)).card ≤ (t.erase (rank k x)).card := by
    apply card_le_card_of_injOn (rank k)
    · intro y hy
      obtain ⟨ys,ay⟩ := mem_filter.mp hy
      obtain ⟨p,l⟩ := bounds (hs y ys)
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨p.ne',mem_range.mpr l⟩⟩
      rcases ay with ⟨_,a⟩ | ⟨_,a⟩
      · exact a.ne
      · exact a.ne'
    intro y hy z hz eq
    obtain ⟨ys,ay⟩ := mem_filter.mp hy
    obtain ⟨zs,az⟩ := mem_filter.mp hz
    apply uniqueRank (hs y ys) (hs z zs) _ eq
    rcases ay with ⟨e,a⟩ | ⟨e,a⟩ <;> rcases az with ⟨f,b⟩ | ⟨f,b⟩
    · exact Or.inl (e.symm.trans f)
    · omega
    · omega
    · exact Or.inr (e.symm.trans f)
  change t.card + 1 = k at h0
  omega

private theorem dropOne (A : Finset ℕ) (i : ℕ) : A.card ≤ (A.erase i).card + 1 := by
  by_cases h : i ∈ A
  · exact (card_erase_add_one h).symm.le
  rw [erase_eq_of_notMem h]
  omega

end RectangleLists

open RectangleLists

theorem OMA.solution : type_of% @OMA.S_mo_340082_c2.main := by
  classical
  intro m n hm hn hne L hL
  let k := min m n
  let S := range k ×ˢ range k
  have memS : ∀ x : Cell, x ∈ S ↔ x.1 < k ∧ x.2 < k := by
    intro x
    simp [S]
  have km : k ≤ m := min_le_left _ _
  have kn : k ≤ n := min_le_right _ _
  have sub : S ⊆ range m ×ˢ range n := by
    intro x hx
    obtain ⟨a,b⟩ := (memS x).mp hx
    exact mem_product.mpr ⟨mem_range.mpr (lt_of_lt_of_le a km),
      mem_range.mpr (lt_of_lt_of_le b kn)⟩
  have big : ∀ x ∈ S, k + 1 ≤ (L x).card := by
    intro x hx
    exact le_trans (by unfold k; omega) (hL x (sub hx))
  have diag : ∀ i < k, (i,i) ∈ S := fun i hi => (memS _).mpr ⟨hi,hi⟩
  obtain ⟨d, hd, inj⟩ := diagonal k L fun i hi =>
    Nat.le_of_succ_le (big _ (diag i hi))
  let T := S.filter fun x => x.1 ≠ x.2
  have ht : ∀ x ∈ T, inside k x := by
    intro x hx
    obtain ⟨xs,ne⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := (memS x).mp xs
    exact ⟨a,b,ne⟩
  let A := fun x : Cell => ((L x).erase (d x.1)).erase (d x.2)
  have sz : ∀ x ∈ T, (T.filter (arc (rank k) x)).card < (A x).card := by
    intro x hx
    have h₁ := degree k T ht x hx
    have h₂ := big x (mem_filter.mp hx).1
    have h₃ := dropOne (L x) (d x.1)
    have h₄ := dropOne ((L x).erase (d x.1)) (d x.2)
    unfold A
    omega
  obtain ⟨g,hg,pr⟩ := color (rank k) T A sz
  have off : ∀ x ∈ T, g x ≠ d x.2 ∧ g x ≠ d x.1 ∧ g x ∈ L x := by
    intro x hx
    obtain ⟨a,b⟩ := mem_erase.mp (hg x hx)
    exact ⟨a,mem_erase.mp b⟩
  let f := fun x : Cell => if x.1 = x.2 then d x.1 else g x
  refine ⟨S,f,sub,?_,?_,diag,?_,?_⟩
  · intro h i hi
    have ik : i < k := by unfold k; omega
    have e : ((range n).filter fun j => (i,j) ∈ S) = range k := by
      ext j
      simp only [mem_filter,mem_range,memS]
      omega
    rw [e,card_range]
  · intro h j hj
    have jk : j < k := by unfold k; omega
    have e : ((range m).filter fun i => (i,j) ∈ S) = range k := by
      ext i
      simp only [mem_filter,mem_range,memS]
      omega
    rw [e,card_range]
  · rintro ⟨i,j⟩ hx
    by_cases e : i = j
    · subst j
      simpa [f] using hd i ((memS _).mp hx).1
    simpa [f,e] using (off (i,j) (mem_filter.mpr ⟨hx,e⟩)).2.2
  intro x hx y hy ne conflict
  unfold f
  by_cases ex : x.1 = x.2 <;> by_cases ey : y.1 = y.2 <;>
    simp only [ex,ey,if_true,if_false]
  · intro eq
    have e := inj _ ((memS _).mp hx).1 _ ((memS _).mp hy).1 (show d x.1 = d y.1 by simpa [ex,ey] using eq)
    exact ne (Prod.ext e (ex.symm.trans (e.trans ey)))
  · have a := off y (mem_filter.mpr ⟨hy,ey⟩)
    rcases conflict with e | e | h
    · rw [← ex,e]; exact a.2.1.symm
    · rw [e]; exact a.1.symm
    · exact False.elim (ey h.2)
  · have a := off x (mem_filter.mpr ⟨hx,ex⟩)
    rcases conflict with e | e | h
    · rw [← ey,← e]; exact a.2.1
    · rw [← e]; exact a.1
    · exact False.elim (ex h.1)
  have xt : x ∈ T := mem_filter.mpr ⟨hx,ex⟩
  have yt : y ∈ T := mem_filter.mpr ⟨hy,ey⟩
  have same : x.1 = y.1 ∨ x.2 = y.2 := by tauto
  have diff : rank k x ≠ rank k y := fun eq => ne (uniqueRank (ht x xt) (ht y yt) same eq)
  rcases same with e | e <;> rcases lt_or_gt_of_ne diff with l | l
  · exact (pr y yt x xt (Or.inl ⟨e.symm,l⟩)).symm
  · exact pr x xt y yt (Or.inl ⟨e,l⟩)
  · exact pr x xt y yt (Or.inr ⟨e,l⟩)
  · exact (pr y yt x xt (Or.inr ⟨e.symm,l⟩)).symm
