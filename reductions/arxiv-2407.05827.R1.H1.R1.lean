import OMAReductions.R_arxiv_2407_05827_R1

-- Credit: @PythonProgrammer77

/-!
# Directed coloring via regular cores and small orders
The two-color question is reduced to oriented 2-in 2-out graphs
(directed Brooks, Aboulker and Aubian, arXiv:2109.01600, Theorem 1.2).
For three colors we prove the six-vertex two-color lemma directly,
then retain just the two possible critical orders without a large acyclic set.
For four colors only orders 15 through 18 survive. Compare Bellitto et al.,
arXiv:2210.09936. A recursive rank construction handles every larger budget.
We use criticalCore and geometricBounds from the parent reduction.
-/

namespace OMA.R_arxiv_2407_05827_R1_H1_R1

open Classical OMA.S_arxiv_2407_05827 Finset

lemma extendRank {n : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    {v : Fin n} (loopless : ¬ D v v) (hv : v ∉ U)
    (side : (∀ x ∈ U, ¬ D x v) ∨ (∀ x ∈ U, ¬ D v x))
    (r : Fin n → ℤ) (hr : ∀ x ∈ U, ∀ y ∈ U, D x y → r x < r y) :
    ∃ r : Fin n → ℤ, ∀ x ∈ insert v U, ∀ y ∈ insert v U, D x y → r x < r y := by
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image r ⟨v,Finset.mem_univ _⟩
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image r ⟨v,Finset.mem_univ _⟩
  refine ⟨Function.update r v (if ∀ x ∈ U, ¬ D x v then r a - 1 else r b + 1), ?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with h|hx
  · subst x
    rcases mem_insert.mp hy with h|hy
    · subst y
      exact False.elim (loopless e)
    have ne : y ≠ v := fun h => hv (h ▸ hy)
    rw [Function.update_self, Function.update_of_ne ne, if_pos (side.resolve_right (fun h => h y hy e))]
    exact lt_of_lt_of_le (by omega) (ha y (mem_univ _))
  · have ne : x ≠ v := fun h => hv (h ▸ hx)
    rw [Function.update_of_ne ne]
    rcases mem_insert.mp hy with h|hy
    · subst y
      rw [Function.update_self, if_neg (fun h => h x hx e)]
      exact lt_of_le_of_lt (hb x (mem_univ _)) (by omega)
    · rw [Function.update_of_ne (show y ≠ v from fun h => hv (h ▸ hy))]
      exact hr x hx y hy e

lemma findRank {n : ℕ} (D : Fin n → Fin n → Prop) (k : ℕ)
    (U : Finset (Fin n)) (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x))
    (hs : 2 ^ k ≤ U.card) :
    ∃ A ⊆ U, A.card = k + 1 ∧ ∃ r : Fin n → ℤ, ∀ i ∈ A, ∀ j ∈ A, D i j → r i < r j := by
  induction k generalizing U with
  | zero =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card from by simpa using hs)
    refine ⟨{v}, singleton_subset_iff.mpr hv, by simp, fun _ => 0, ?_⟩
    simp only [mem_singleton, forall_eq]
    exact fun e => (ho v hv v hv ⟨e,e⟩).elim
  | succ k ih =>
    rw [pow_succ] at hs
    have hp : 0 < 2 ^ k := by positivity
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
    let A := (U.erase v).filter (fun x => ¬ D x v)
    let B := (U.erase v).filter (fun x => D x v)
    have hAB : B.card + A.card = (U.erase v).card :=
      card_filter_add_card_filter_not (fun x => D x v)
    rw [card_erase_of_mem hv] at hAB
    have pick : ∃ T ⊆ U.erase v, 2 ^ k ≤ T.card ∧
        ((∀ x ∈ T, ¬ D x v) ∨ (∀ x ∈ T, ¬ D v x)) := by
      by_cases h : 2 ^ k ≤ A.card
      · exact ⟨A, filter_subset _ _, h, .inl (fun _ h => (mem_filter.mp h).2)⟩
      · refine ⟨B, filter_subset _ _, by omega, .inr ?_⟩
        intro x hx e
        obtain ⟨mem, arc⟩ := mem_filter.mp hx
        exact ho v hv x (mem_of_mem_erase mem) ⟨e,arc⟩
    obtain ⟨T,ht,sz,side⟩ := pick
    have ts : T ⊆ U := ht.trans (erase_subset _ _)
    obtain ⟨S,ss,cs,r,hr⟩ := ih T (fun x hx y hy => ho x (ts hx) y (ts hy)) sz
    have nv : v ∉ S := fun h => (notMem_erase _ _) (ht (ss h))
    refine ⟨insert v S, insert_subset hv (ss.trans ts), by rw [card_insert_of_notMem nv, cs], ?_⟩
    apply extendRank (D := D) (v := v) (fun e => ho v hv v hv ⟨e,e⟩) nv _ r hr
    exact side.imp (fun h x hx => h x (ss hx)) (fun h x hx => h x (ss hx))

lemma addClass {n b : ℕ} {D : Fin n → Fin n → Prop} {U S : Finset (Fin n)}
    (r : Fin n → ℤ) (hr : ∀ i ∈ S, ∀ j ∈ S, D i j → r i < r j)
    (rest : ∃ (c : Fin n → Fin b) (s : Fin n → ℤ),
      ∀ i ∈ U \ S, ∀ j ∈ U \ S, D i j → c i = c j → s i < s j) :
    ∃ (c : Fin n → Fin (b+1)) (t : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → t i < t j := by
  obtain ⟨c,s,hs⟩ := rest
  refine ⟨fun i => if i ∈ S then 0 else (c i).succ, fun i => if i ∈ S then r i else s i, ?_⟩
  intro i hi j hj e
  by_cases a : i ∈ S <;> by_cases d : j ∈ S <;> simp [a,d]
  · exact hr i a j d e
  · intro he; exact ((c j).succ_ne_zero he.symm).elim
  · exact hs i (mem_sdiff.mpr ⟨hi,a⟩) j (mem_sdiff.mpr ⟨hj,d⟩) e


def H1 : Prop := ∀ (n : ℕ) (D : Fin n → Fin n → Prop) (U : Finset (Fin n)),
    (∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) →
    (∀ v ∈ U, (U.filter (D v)).card = 2 ∧ (U.filter (fun x => D x v)).card = 2) →
    ∃ (c : Fin n → Fin 2) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j

lemma twoCase (h : H1) {n : ℕ} (D : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) (hg : geometricDegree D ≤ 2) :
    ∃ (c : Fin n → Fin 2) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  by_contra bad
  -- Isolate the exterior of U, where D might even have loops.
  let E (i j : Fin n) := i ∈ U ∧ j ∈ U ∧ D i j
  let _ (i j : Fin n) : Decidable (E i j) := Classical.propDecidable _
  have loopless : ∀ v, ¬ E v v := fun v e => ho v e.1 v e.1 ⟨e.2.2, e.2.2⟩
  have badE : ¬ (∃ (c : Fin n → Fin 2) (r : Fin n → ℤ),
      ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, E i j → c i = c j → r i < r j) := by
    rintro ⟨c, r, hr⟩
    exact bad ⟨c, r, fun i hi j hj e =>
      hr i (Finset.mem_univ _) j (Finset.mem_univ _) ⟨hi, hj, e⟩⟩
  obtain ⟨V, _, nr, deg⟩ := OMA.R_arxiv_2407_05827_R1.criticalCore
    (by decide : 0 < 2) loopless badE
  have sub : V ⊆ U := by
    intro v hv
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (deg v hv).1)
    exact (Finset.mem_filter.mp hw).2.1
  have regular : ∀ v ∈ V, (V.filter (D v)).card = 2 ∧ (V.filter (fun x => D x v)).card = 2 := by
    intro v hv
    obtain ⟨hout, hin⟩ := deg v hv
    have outEq : V.filter (E v) = V.filter (D v) :=
      Finset.filter_congr fun w hw => ⟨fun e => e.2.2, fun e => ⟨sub hv, sub hw, e⟩⟩
    have inEq : V.filter (fun x => E x v) = V.filter (fun x => D x v) :=
      Finset.filter_congr fun w hw => ⟨fun e => e.2.2, fun e => ⟨sub hw, sub hv, e⟩⟩
    rw [outEq] at hout
    rw [inEq] at hin
    have bound := ((OMA.R_arxiv_2407_05827_R1.geometricBounds D).2 v V).trans hg
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2
    rw [Real.sq_sqrt (by positivity)] at sq
    have prod : (V.filter (D v)).card * (V.filter (fun x => D x v)).card ≤ 2^2 := by
      exact_mod_cast sq
    constructor <;> nlinarith
  obtain ⟨c, r, hr⟩ := h n D V (fun x hx y hy => ho x (sub hx) y (sub hy)) regular
  exact nr ⟨c, r, fun i hi j hj e => hr i hi j hj e.2.2⟩



open Finset

private lemma six21sink {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (ho : ∀ x ∈ S, ∀ y ∈ S, ¬ (D x y ∧ D y x))
    (hc : S.card ≤ 2) (hp : S.Nonempty) :
    ∃ y ∈ S, ∀ x ∈ S, ¬ D y x := by
  have hl (x : Fin n) (hx : x ∈ S) : ¬ D x x := fun h => ho x hx x hx ⟨h,h⟩
  rcases eq_or_lt_of_le hc with hc | hc
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp hc
    have ha : a ∈ ({a,b} : Finset (Fin n)) := by simp
    have hb : b ∈ ({a,b} : Finset (Fin n)) := by simp
    by_cases hab : D a b
    · refine ⟨b,hb,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact fun h => ho _ ha _ hb ⟨hab,h⟩
      · rw [mem_singleton.mp hx]
        exact hl _ hb
    · refine ⟨a,ha,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hl _ ha
      · rw [mem_singleton.mp hx]
        exact hab
  · obtain ⟨y,hy⟩ := hp
    refine ⟨y,hy,?_⟩
    intro x hx
    rw [card_le_one.mp (show S.card ≤ 1 by omega) _ hx _ hy]
    exact hl _ hy

private lemma six21pair {n : ℕ} {D : Fin n → Fin n → Prop} {U S : Finset (Fin n)}
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x))
    (hs : S ⊆ U) (hc : S.card ≤ 2) :
    ∃ r : Fin n → ℤ, (∀ x, 0 ≤ r x ∧ r x ≤ 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, D i j → r i < r j := by
  rcases S.eq_empty_or_nonempty with he | hp
  · exact ⟨fun _ => 0, by simp, by simp [he]⟩
  obtain ⟨y,hy,hy'⟩ := six21sink (fun x hx z hz => ho x (hs hx) z (hs hz)) hc hp
  refine ⟨fun i => if i = y then 1 else 0, fun i => by dsimp only; split <;> simp, ?_⟩
  intro i hi j hj e
  have ine : i ≠ y := by rintro rfl; exact hy' j hj e
  have je : j = y := by
    by_contra jne
    have hle : (S.erase y).card ≤ 1 := by rw [card_erase_of_mem hy]; omega
    have eq := card_le_one.mp hle i (mem_erase.mpr ⟨ine,hi⟩) j (mem_erase.mpr ⟨jne,hj⟩)
    subst j
    exact ho i (hs hi) i (hs hi) ⟨e,e⟩
  simp [ine,je]

private lemma six21join {n : ℕ} {D : Fin n → Fin n → Prop} {U A B : Finset (Fin n)}
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x))
    (ha : A ⊆ U) (hb : B ⊆ U) (ca : A.card ≤ 2) (cb : B.card ≤ 2)
    (hba : ∀ x ∈ B, ∀ y ∈ A, ¬ D x y) :
    ∃ r : Fin n → ℤ, ∀ i ∈ A ∪ B, ∀ j ∈ A ∪ B, D i j → r i < r j := by
  obtain ⟨f,hf,fo⟩ := six21pair ho ha ca
  obtain ⟨g,hg,go⟩ := six21pair ho hb cb
  refine ⟨fun x => if x ∈ A then f x else g x + 2, ?_⟩
  intro i hi j hj e
  dsimp only
  split <;> rename_i hil
  · split <;> rename_i hjl
    · exact fo i hil j hjl e
    · have := (hf i).2
      have := (hg j).1
      omega
  · have hir := (mem_union.mp hi).resolve_left hil
    split <;> rename_i hjl
    · exact (hba i hir j hjl e).elim
    · exact add_lt_add_left (go i hir j ((mem_union.mp hj).resolve_left hjl) e) 2

private lemma six21cover {n : ℕ} {D : Fin n → Fin n → Prop} {U A B : Finset (Fin n)}
    (ha : ∃ r : Fin n → ℤ, ∀ i ∈ A, ∀ j ∈ A, D i j → r i < r j)
    (hb : ∃ r : Fin n → ℤ, ∀ i ∈ B, ∀ j ∈ B, D i j → r i < r j)
    (hc : ∀ x ∈ U, x ∈ A ∨ x ∈ B) :
    ∃ (c : Fin n → Fin 2) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  refine ⟨fun i => if i ∈ A then 0 else 1, fun i => if i ∈ A then f i else g i, ?_⟩
  intro i hi j hj e eq
  by_cases hil : i ∈ A <;> by_cases hjl : j ∈ A <;> simp [hil,hjl] at eq ⊢
  · exact hf i hil j hjl e
  · exact hg i ((hc i hi).resolve_left hil) j ((hc j hj).resolve_left hjl) e

private lemma six21out {n : ℕ} {D : Fin n → Fin n → Prop}
    {U S : Finset (Fin n)} {v : Fin n}
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x))
    (h6 : U.card ≤ 6) (hv : v ∈ U) (hs : S ⊆ U.erase v)
    (ht : ∀ x ∈ S, ¬ D x v) (hlen : U.card - 3 ≤ S.card) :
    ∃ (c : Fin n → Fin 2) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  obtain ⟨P,hps,hp⟩ := exists_subset_card_eq hlen
  have hu : P ⊆ U := (hps.trans hs).trans (erase_subset v U)
  have hvp : v ∉ P := fun h => (mem_erase.mp (hs (hps h))).1 rfl
  have hvu : ({v} : Finset (Fin n)) ⊆ U := singleton_subset_iff.mpr hv
  have hvc : ({v} : Finset (Fin n)).card ≤ 2 := by simp
  have hnv (p : Fin n) (h : p ∈ P) : ¬ D p v := ht p (hps h)
  let R := U \ insert v P
  have hr : R ⊆ U := sdiff_subset
  have hR : R.card = U.card - (P.card + 1) := by
    dsimp [R]
    rw [card_sdiff_of_subset (insert_subset hv hu), card_insert_of_notMem hvp]
  have hr2 : R.card ≤ 2 := by omega
  have H (x : Fin n) (hx : x ∈ U) : x = v ∨ x ∈ P ∨ x ∈ R := by
    by_cases h : x ∈ insert v P
    · exact (mem_insert.mp h).imp_right Or.inl
    · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hx,h⟩))
  by_cases h2 : P.card ≤ 2
  · have rankP := six21join ho hvu hu hvc h2 (by
      intro x hx z hz
      rw [mem_singleton.mp hz]
      exact hnv x hx)
    obtain ⟨g,_,hg⟩ := six21pair ho hr hr2
    refine six21cover rankP ⟨g,hg⟩ ?_
    intro x hx
    simp only [mem_union, mem_singleton]
    exact or_assoc.mpr (H x hx)
  have hp3 : P.card = 3 := by omega
  have hrp : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy,hy'⟩ := six21sink (fun x hx z hz => ho x (hr hx) z (hr hz)) hr2 hrp
  have hyu : ({y} : Finset (Fin n)) ⊆ U := singleton_subset_iff.mpr (hr hy)
  have hyc : ({y} : Finset (Fin n)).card ≤ 2 := by simp
  have hsmall (p : Fin n) : (insert p (R.erase y)).card ≤ 2 := by
    have := card_insert_le p (R.erase y)
    rw [card_erase_of_mem hy] at this
    omega
  have hsu (p : Fin n) (h : p ∈ P) : insert p (R.erase y) ⊆ U :=
    insert_subset (hu h) ((erase_subset _ _).trans hr)
  have hpe (p : Fin n) (h : p ∈ P) : (P.erase p).card ≤ 2 := by
    rw [card_erase_of_mem h]
    omega
  by_cases he : ∃ p ∈ P, D p y
  · obtain ⟨p,hp',e⟩ := he
    have rankP := six21join ho hvu ((erase_subset p P).trans hu) hvc (hpe p hp') (by
      intro x hx z hz
      rw [mem_singleton.mp hz]
      exact hnv x (mem_of_mem_erase hx))
    have rankR := six21join ho (hsu p hp') hyu (hsmall p) hyc (by
      intro z hz x hx
      rw [mem_singleton.mp hz]
      rcases mem_insert.mp hx with rfl | hx
      · exact fun h => ho _ (hu hp') _ (hr hy) ⟨e,h⟩
      · exact hy' x (mem_of_mem_erase hx))
    refine six21cover rankP rankR ?_
    intro x hx
    simp only [mem_union,mem_insert,mem_erase,mem_singleton]
    rcases H x hx with heq | hP | hR'
    · exact Or.inl (Or.inl heq)
    · by_cases h : x = p
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr ⟨h,hP⟩)
    · by_cases h : x = y
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr ⟨h,hR'⟩))
  · obtain ⟨p,hp'⟩ := card_pos.mp (show 0 < P.card by omega)
    have hvy : ({v,y} : Finset (Fin n)) ⊆ U := insert_subset hv hyu
    have hv2 : ({v,y} : Finset (Fin n)).card ≤ 2 := by
      simpa using card_insert_le v ({y} : Finset (Fin n))
    have rankP := six21join ho hvy ((erase_subset p P).trans hu) hv2 (hpe p hp') (by
      intro x hx z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hnv x (mem_of_mem_erase hx)
      · rw [mem_singleton.mp hz]
        exact fun e => he ⟨x,mem_of_mem_erase hx,e⟩)
    obtain ⟨g,_,hg⟩ := six21pair ho (hsu p hp') (hsmall p)
    refine six21cover rankP ⟨g,hg⟩ ?_
    intro x hx
    simp only [mem_union,mem_insert,mem_erase,mem_singleton]
    rcases H x hx with heq | hP | hR'
    · exact Or.inl (Or.inl (Or.inl heq))
    · by_cases h : x = p
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨h,hP⟩)
    · by_cases h : x = y
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr ⟨h,hR'⟩)

private lemma six21 {n : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) (h6 : U.card ≤ 6) :
    ∃ (c : Fin n → Fin 2) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  classical
  rcases U.eq_empty_or_nonempty with he | hp
  · exact ⟨fun _ => 0, fun _ => 0, by simp [he]⟩
  obtain ⟨v,hv⟩ := hp
  have hsum := card_filter_add_card_filter_not (s := U.erase v) (fun x => D x v)
  rw [card_erase_of_mem hv] at hsum
  by_cases h : U.card - 3 ≤ ((U.erase v).filter (fun x => ¬ D x v)).card
  · exact six21out ho h6 hv (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) h
  · have h' : U.card - 3 ≤ ((U.erase v).filter (fun x => D x v)).card := by omega
    have hr : ∀ x ∈ U, ∀ y ∈ U, ¬ (D y x ∧ D x y) :=
      fun x hx y hy => ho y hy x hx
    obtain ⟨c,r,hcr⟩ := six21out (D := fun x y => D y x) hr h6 hv (filter_subset _ _) (by
      intro x hx hbad
      obtain ⟨hxu,hxv⟩ := mem_filter.mp hx
      exact ho x (mem_of_mem_erase hxu) v hv ⟨hxv,hbad⟩) h'
    exact ⟨c, fun x => -r x, fun i hi j hj e eq => neg_lt_neg (hcr j hj i hi e eq.symm)⟩

/-- All orders through ten need just three colors, without any degree bound. -/
lemma throughTen {n : ℕ} (D : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) (hc : U.card ≤ 10) :
    ∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  by_cases h : U.card ≤ 6
  · obtain ⟨c,r,hr⟩ := six21 ho h
    exact ⟨fun i => (c i).succ, r, fun i hi j hj e h => hr i hi j hj e (Fin.succ_injective _ h)⟩
  have step (k : ℕ) (hk : 2 ^ k ≤ U.card) (cap : U.card ≤ k+7) :
      ∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
        ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
    obtain ⟨S,ss,cs,r,hr⟩ := findRank D k U ho hk
    exact addClass (b := 2) r hr (six21
      (fun x hx y hy => ho x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
      (by rw [card_sdiff_of_subset ss]; omega))
  by_cases low : U.card = 7
  · exact step 2 (by norm_num; omega) (by omega)
  · exact step 3 (by norm_num; omega) (by omega)

def H2 : Prop := ∀ (n : ℕ) (D : Fin n → Fin n → Prop) (U : Finset (Fin n)),
    (∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) → 11 ≤ U.card → U.card ≤ 12 →
    (∀ v ∈ U, 3 ≤ (U.filter (D v)).card ∧ 3 ≤ (U.filter (fun x => D x v)).card ∧
      (U.filter (D v)).card + (U.filter (fun x => D x v)).card ≤ 8) →
    (∀ S ⊆ U, U.card ≤ S.card + 6 →
      ¬ ∃ r : Fin n → ℤ, ∀ x ∈ S, ∀ y ∈ S, D x y → r x < r y) →
    ∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j

def H3 : Prop := ∀ (n : ℕ) (D : Fin n → Fin n → Prop) (U : Finset (Fin n)),
    (∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) → 15 ≤ U.card → U.card ≤ 18 →
    (∀ S ⊆ U, U.card ≤ S.card + 10 →
      ¬ ∃ r : Fin n → ℤ, ∀ x ∈ S, ∀ y ∈ S, D x y → r x < r y) →
    ∃ (c : Fin n → Fin 4) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j


lemma threeCase (h : H2) {n : ℕ} (D : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) (hg : geometricDegree D ≤ 4) (size : U.card ≤ 12) :
    ∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  by_contra bad
  -- Isolate the exterior of U, where D might even have loops.
  let E (i j : Fin n) := i ∈ U ∧ j ∈ U ∧ D i j
  let _ (i j : Fin n) : Decidable (E i j) := Classical.propDecidable _
  have loopless : ∀ v, ¬ E v v := fun v e => ho v e.1 v e.1 ⟨e.2.2, e.2.2⟩
  have badE : ¬ (∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
      ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, E i j → c i = c j → r i < r j) := by
    rintro ⟨c, r, hr⟩
    exact bad ⟨c, r, fun i hi j hj e =>
      hr i (Finset.mem_univ _) j (Finset.mem_univ _) ⟨hi, hj, e⟩⟩
  obtain ⟨V, _, nr, deg⟩ := OMA.R_arxiv_2407_05827_R1.criticalCore
    (by decide : 0 < 3) loopless badE
  have sub : V ⊆ U := by
    intro v hv
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (deg v hv).1)
    exact (Finset.mem_filter.mp hw).2.1
  have regular : ∀ v ∈ V, 3 ≤ (V.filter (D v)).card ∧ 3 ≤ (V.filter (fun x => D x v)).card ∧
      (V.filter (D v)).card + (V.filter (fun x => D x v)).card ≤ 8 := by
    intro v hv
    obtain ⟨hout, hin⟩ := deg v hv
    have outEq : V.filter (E v) = V.filter (D v) :=
      Finset.filter_congr fun w hw => ⟨fun e => e.2.2, fun e => ⟨sub hv, sub hw, e⟩⟩
    have inEq : V.filter (fun x => E x v) = V.filter (fun x => D x v) :=
      Finset.filter_congr fun w hw => ⟨fun e => e.2.2, fun e => ⟨sub hw, sub hv, e⟩⟩
    rw [outEq] at hout
    rw [inEq] at hin
    have bound := ((OMA.R_arxiv_2407_05827_R1.geometricBounds D).2 v V).trans hg
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2
    rw [Real.sq_sqrt (by positivity)] at sq
    have prod : (V.filter (D v)).card * (V.filter (fun x => D x v)).card ≤ 4^2 := by
      exact_mod_cast sq
    refine ⟨hout, hin, ?_⟩
    have q := Nat.mul_le_mul_left 3 hout
    nlinarith [Nat.mul_le_mul (show 3 ≤ (V.filter (D v)).card from hout) hin]

  have oriented := fun (x : Fin n) (hx : x ∈ V) (y : Fin n) (hy : y ∈ V) => ho x (sub hx) y (sub hy)
  have no : ¬ (∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
      ∀ i ∈ V, ∀ j ∈ V, D i j → c i = c j → r i < r j) := by
    rintro ⟨c,r,hr⟩
    exact nr ⟨c, r, fun i hi j hj e => hr i hi j hj e.2.2⟩
  by_cases low : V.card ≤ 10
  · exact no (throughTen D V oriented low)
  apply no
  apply h n D V oriented (by omega) ((card_le_card sub).trans size) regular
  rintro S ss cap ⟨r,hr⟩
  apply no
  apply addClass (b := 2) r hr
  exact six21 (fun x hx y hy => oriented x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    (by rw [card_sdiff_of_subset ss]; omega)


lemma fourCase (h : H3) {n : ℕ} (D : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) (hc : U.card ≤ 18) :
    ∃ (c : Fin n → Fin 4) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  by_cases small : U.card ≤ 10
  · obtain ⟨c,r,hr⟩ := throughTen D U ho small
    exact ⟨fun i => (c i).succ, r, fun i hi j hj e h => hr i hi j hj e (Fin.succ_injective _ h)⟩
  by_contra bad
  have avoid : ∀ S ⊆ U, U.card ≤ S.card + 10 →
      ¬ ∃ r : Fin n → ℤ, ∀ x ∈ S, ∀ y ∈ S, D x y → r x < r y := by
    rintro S ss cap ⟨r,hr⟩
    apply bad
    apply addClass (b := 3) r hr
    apply throughTen D (U \ S) (fun x hx y hy => ho x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    rw [card_sdiff_of_subset ss]
    omega
  have lb : 15 ≤ U.card := by
    obtain ⟨S,ss,sz,r,hr⟩ := findRank D 3 U ho (by norm_num; omega)
    by_contra! low
    exact avoid S ss (by omega) ⟨r,hr⟩
  exact bad (h n D U ho lb hc avoid)

/-- The same argument saves a sixth vertex per added color from seven colors on. -/
lemma manyCase (h : H3) {n : ℕ} (D : Fin n → Fin n → Prop) (b : ℕ)
    (hb : 4 ≤ b) (U : Finset (Fin n)) (ho : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x))
    (hc : U.card + 1 < 5*b ∨ U.card + 8 ≤ 6*b) :
    ∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  induction b, hb using Nat.le_induction generalizing U with
  | base => exact fourCase h D U ho (by omega)
  | succ b hb ih =>
    have step (k : ℕ) (hk : 2 ^ k ≤ U.card)
        (size : U.card ≤ 5*b + k - 1 ∨ U.card + 7 ≤ 6*b + k) :
        ∃ (c : Fin n → Fin (b+1)) (r : Fin n → ℤ),
          ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
      obtain ⟨S,ss,cs,r,hr⟩ := findRank D k U ho hk
      apply addClass (b := b) r hr
      apply ih (U \ S) (fun x hx y hy => ho x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
      rw [card_sdiff_of_subset ss]
      omega
    by_cases small : U.card + 1 < 5*b
    · obtain ⟨c,r,hr⟩ := ih U ho (Or.inl small)
      exact ⟨fun i => (c i).succ, r, fun i hi j hj e h => hr i hi j hj e (Fin.succ_injective _ h)⟩
    by_cases lt : U.card < 32
    · exact step 4 (by norm_num; omega) (by omega)
    · exact step 5 (by norm_num; omega) (by omega)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2407_05827_R1.H1 := by
  intro h₁ h₂ h₃ n b D U ho cases
  rcases cases with ⟨rfl, hg⟩ | ⟨rfl, hg, hu⟩ | ⟨hb, hu⟩
  · exact twoCase h₁ D U ho hg
  · exact threeCase h₂ D U ho hg hu
  · exact manyCase h₃ D b hb U ho (Or.inl hu)


end OMA.R_arxiv_2407_05827_R1_H1_R1
