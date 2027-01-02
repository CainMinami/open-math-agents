import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
-- Credit: @Qwert-ly
/-!
At a vertex with three paths to a partner, every pentagon uses the spare edge.
If at least three incident edges occur on pentagons, the pentagons starting
along the spare edge have a common second step. Thus the number P of directed
pentagon edges and Q of directed pentagon turns satisfy P + Q + 2 T ≤ 4 n + F,
where F counts oriented rooted pentagons.

In the overlap of the even and odd layers, count edges and turns just once.
Beyond the second layer a turn with k completions has at most 3 - k exits.
Both orientations together give overlap at most P + 7 Q - 2 F.
Combining these counts with the parent packing argument leaves orders 97 to 100.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
  let n := Fintype.card V
  let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
  let d := fun x w => (M.neighborFinset w ∩ B x).card
  let s := fun x => (univ.filter fun t : V × V × V =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
    M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
  let Q := ∑ x, s x
  let e := fun x => ((univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧ M.Adj p.1 p.2).card
  let P := ∑ x, e x
  let m := fun x => (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
  let T := ∑ x, m x
  n = 97 → M.IsRegularOfDegree 4 → ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M →
  ¬ M.IsBipartite → (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
  cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
  n * (104 - n) ≤ 6 * P → (∀ x, e x ≤ 12) →
  (∃ x a b c, a ∈ B x ∧ b ∈ B x ∧ c ∈ B x ∧ M.Adj a b ∧ M.Adj a c ∧ b ≠ c) →
  (∀ x, m x ≤ 1) → (∃ x w, ¬ M.Adj x w ∧ d x w = 3) →
  (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
  11 * P ≤ 60 * n → n * (121 - n) + 8 * T ≤ 3 * Q →
  322 * n + 18 * T ≤ 2 * (n * n) + 7 * Q + 12 * P →
  (∀ x w, ¬ M.Adj x w → d x w = d w x) → (∃ x, m x = 0) →
  ∀ t p q : ℕ, T = 2 * t → P = 10 * p → Q = 12 * q →
  25 ≤ t → t ≤ 36 → 30 ≤ p → p ≤ 48 → 73 ≤ t + p → t + p ≤ 80 →
  2 * t + p + 2 ≤ q → q ≤ 2 * t + p + 7 → 2 * t + 3 * p ≤ 194 →
  3492 ≤ 40 * t + 53 * p → 1164 ≤ 14 * t + 17 * p →
  28518 + 157 * t ≤ 231 * q + 185 * p → 18 * q + 7 * p ≤ 1746 + 18 * t →
  (∃ x, 3 ≤ ∑ y ∈ M.neighborFinset x, m y) →
  cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
  let n := Fintype.card V
  let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
  let d := fun x w => (M.neighborFinset w ∩ B x).card
  let s := fun x => (univ.filter fun t : V × V × V =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
    M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
  let Q := ∑ x, s x
  let e := fun x => ((univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧ M.Adj p.1 p.2).card
  let P := ∑ x, e x
  let m := fun x => (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
  let T := ∑ x, m x
  n = 97 → M.IsRegularOfDegree 4 → ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M →
  ¬ M.IsBipartite → (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
  cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
  n * (104 - n) ≤ 6 * P → (∀ x, e x ≤ 12) →
  (∃ x a b c, a ∈ B x ∧ b ∈ B x ∧ c ∈ B x ∧ M.Adj a b ∧ M.Adj a c ∧ b ≠ c) →
  (∀ x, m x ≤ 1) → (∃ x w, ¬ M.Adj x w ∧ d x w = 3) →
  (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
  11 * P ≤ 60 * n → n * (121 - n) + 8 * T ≤ 3 * Q →
  322 * n + 18 * T ≤ 2 * (n * n) + 7 * Q + 12 * P →
  (∀ x w, ¬ M.Adj x w → d x w = d w x) → (∃ x, m x = 0) →
  ∀ t p q : ℕ, T = 2 * t → P = 10 * p → Q = 12 * q →
  37 ≤ t → t ≤ 48 → 30 ≤ p → p ≤ 48 → 73 ≤ t + p → t + p ≤ 80 →
  2 * t + p + 2 ≤ q → q ≤ 2 * t + p + 7 → 2 * t + 3 * p ≤ 194 →
  3492 ≤ 40 * t + 53 * p → 1164 ≤ 14 * t + 17 * p →
  28518 + 157 * t ≤ 231 * q + 185 * p → 18 * q + 7 * p ≤ 1746 + 18 * t →
  (∃ x, 4 ≤ ∑ y ∈ M.neighborFinset x, m y) →
  cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

section Helpers

private theorem flip_even {α : Type} (s : Finset α)
    (f : α → α) (r : α → ℕ)
    (hf : ∀ a ∈ s, f a ∈ s)
    (hi : ∀ a, f (f a) = a)
    (hn : ∀ a ∈ s, r a ≠ r (f a)) :
    2 ∣ s.card := by
  let P := fun a => r a < r (f a)
  have he :
      (s.filter P).card = (s.filter fun a => ¬ P a).card := by
    refine card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, hp⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hf a ha, ?_⟩
      change ¬ r (f a) < r (f (f a))
      rw [hi]
      exact not_lt.mpr (le_of_lt hp)
    · intro a _ b _ hab
      have h := congrArg f hab
      simpa only [hi] using h
    · intro b hb
      obtain ⟨hb, hp⟩ := mem_filter.mp hb
      have hne := hn b hb
      have hlt : r (f b) < r b := by
        change ¬ r b < r (f b) at hp
        omega
      refine ⟨f b, mem_filter.mpr ⟨hf b hb, ?_⟩, hi b⟩
      change r (f b) < r (f (f b))
      rwa [hi]
  refine ⟨(s.filter P).card, ?_⟩
  calc
    s.card =
        (s.filter P).card + (s.filter fun a => ¬ P a).card :=
      (card_filter_add_card_filter_not P).symm
    _ = 2 * (s.filter P).card := by rw [← he, two_mul]

private noncomputable def tours {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (k : ℕ) [NeZero k] :=
  univ.filter fun f : Fin k → V =>
    Function.Injective f ∧ ∀ i, M.Adj (f i) (f (i + 1))

private theorem tours_dvd {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (k : ℕ) [NeZero k]
    (hk : (1 : Fin k) ≠ -1) :
    2 * k ∣ (tours M k).card := by
  let s := tours M k
  let r := fun x : V => (Fintype.equivFin V x).val
  have hr : Function.Injective r := by
    intro a b hab
    exact (Fintype.equivFin V).injective (Fin.ext hab)
  let R := fun (i : Fin k) (f : Fin k → V) =>
    ∀ j, r (f i) ≤ r (f j)
  have shift (a : Fin k) (f : Fin k → V) (hf : f ∈ s) :
      (fun j => f (j + a)) ∈ s := by
    obtain ⟨hi, he⟩ := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      exact add_right_cancel (hi hij)
    · intro i
      change M.Adj (f (i + a)) (f (i + 1 + a))
      rw [add_right_comm i 1 a]
      exact he _
  have col (i : Fin k) :
      (s.filter (R i)).card = (s.filter (R 0)).card := by
    refine card_bij (fun f _ j => f (j + i)) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hf, hmin⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨shift i f hf, ?_⟩
      intro j
      change r (f (0 + i)) ≤ r (f (j + i))
      rw [zero_add]
      exact hmin _
    · intro f _ g _ hfg
      funext j
      have h := congrFun hfg (j + -i)
      simpa only [add_assoc, neg_add_cancel, add_zero] using h
    · intro g hg
      obtain ⟨hg, hmin⟩ := mem_filter.mp hg
      refine ⟨fun j => g (j + -i),
        mem_filter.mpr ⟨shift (-i) g hg, ?_⟩, ?_⟩
      · intro j
        change r (g (i + -i)) ≤ r (g (j + -i))
        rw [add_neg_cancel]
        exact hmin _
      · funext j
        change g (j + i + -i) = g j
        rw [add_assoc, add_neg_cancel, add_zero]
  have row (f : Fin k → V) (hf : f ∈ s) :
      (∑ i : Fin k, if R i f then 1 else 0 : ℕ) = 1 := by
    obtain ⟨i, hi, hmin⟩ :=
      exists_min_image (univ : Finset (Fin k))
        (fun j => r (f j)) univ_nonempty
    have hri : R i f := fun j => hmin j (mem_univ _)
    have hinj := (mem_filter.mp hf).2.1
    rw [sum_eq_single_of_mem i hi]
    · exact if_pos hri
    · intro j _ hji
      apply if_neg
      intro hrj
      exact hji (hinj (hr (le_antisymm (hrj i) (hri j))))
  have hcount : s.card = k * (s.filter (R 0)).card := by
    calc
      s.card = ∑ f ∈ s, (1 : ℕ) := by simp
      _ = ∑ f ∈ s, ∑ i : Fin k, if R i f then 1 else 0 := by
        apply sum_congr rfl
        intro f hf
        exact (row f hf).symm
      _ = ∑ i : Fin k, (s.filter (R i)).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [card_filter]
      _ = k * (s.filter (R 0)).card := by
        simp_rw [col]
        simp
  have heven : 2 ∣ (s.filter (R 0)).card := by
    let rev := fun (f : Fin k → V) (j : Fin k) => f (-j)
    refine flip_even (s.filter (R 0)) rev (fun f => r (f 1))
      ?_ ?_ ?_
    · intro f hf
      obtain ⟨hf, hmin⟩ := mem_filter.mp hf
      obtain ⟨hi, he⟩ := (mem_filter.mp hf).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · intro i j hij
        exact neg_injective (hi hij)
      · intro i
        have h := (he (-(i + 1))).symm
        have heq : -(i + 1) + 1 = -i := by abel
        rw [heq] at h
        exact h
      · intro j
        change r (f (-0)) ≤ r (f (-j))
        rw [neg_zero]
        exact hmin _
    · intro f
      funext j
      change f (- -j) = f j
      rw [neg_neg]
    · intro f hf h
      have hi := (mem_filter.mp (mem_filter.mp hf).1).2.1
      exact hk (hi (hr h))
  obtain ⟨m, hm⟩ := heven
  refine ⟨m, ?_⟩
  change s.card = 2 * k * m
  rw [hcount, hm]
  ring

private theorem common_unique {V : Type} (M : SimpleGraph V)
    (h4 : ¬ cycleGraph 4 ⊑ M)
    {x y a b : V} (hxy : x ≠ y)
    (hxa : M.Adj x a) (hay : M.Adj a y)
    (hxb : M.Adj x b) (hby : M.Adj b y) :
    a = b := by
  by_contra hab
  let f : Fin 4 → V := [x, a, y, b].get
  have hnodup : [x, a, y, b].Nodup := by
    simp [hxa.ne, hxy, hxb.ne, hay.ne, hab, hby.symm.ne]
  have hi : Function.Injective f :=
    List.nodup_iff_injective_get.mp hnodup
  have he : ∀ i : Fin 4, M.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact hxa
    · exact hay
    · exact hby.symm
    · exact hxb.symm
  have hc : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      i + 1 = j ∨ j + 1 = i := by decide
  have hm : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      M.Adj (f i) (f j) := by
    intro i j hij
    rcases hc i j hij with h | h
    · rw [← h]
      exact he _
    · rw [← h]
      exact (he _).symm
  apply h4
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    exact hm i j hij
  · exact hi

private theorem five_dvd {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj]
    (h4 : ¬ cycleGraph 4 ⊑ M)
    (htri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) :
    10 ∣ ∑ x, ((univ ×ˢ univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2).card := by
  let E := fun x => (univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
    M.Adj p.1 p.2
  have hc : (tours M 5).card =
      ((univ : Finset V).sigma E).card := by
    refine card_bij
      (fun f _ => ⟨f 0, f 2, f 3⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hi, he⟩ := (mem_filter.mp hf).2
      refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩⟩
      exact ⟨⟨f 1, he 0, he 1, hi.ne (by decide)⟩,
        ⟨f 4, (he 4).symm, (he 3).symm, hi.ne (by decide)⟩,
        he 2⟩
    · intro f hf g hg h
      obtain ⟨hi, he⟩ := (mem_filter.mp hf).2
      have hd := (mem_filter.mp hg).2.2
      have h0 : f 0 = g 0 :=
        congrArg (fun z : (Σ _ : V, V × V) => z.1) h
      have h2 : f 2 = g 2 :=
        congrArg (fun z : (Σ _ : V, V × V) => z.2.1) h
      have h3 : f 3 = g 3 :=
        congrArg (fun z : (Σ _ : V, V × V) => z.2.2) h
      have h1 : f 1 = g 1 := by
        apply common_unique M h4
          (show f 0 ≠ f 2 from hi.ne (by decide))
          (he 0) (he 1)
        · rw [h0]
          exact hd 0
        · rw [h2]
          exact hd 1
      have h4' : f 4 = g 4 := by
        apply common_unique M h4
          (show f 0 ≠ f 3 from hi.ne (by decide))
          (he 4).symm (he 3).symm
        · rw [h0]
          exact (hd 4).symm
        · rw [h3]
          exact (hd 3).symm
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4'
    · rintro ⟨x, a, b⟩ hz
      obtain ⟨⟨p, hxp, hpa, hax⟩, ⟨q, hxq, hqb, hbx⟩, hab⟩ :=
        (mem_filter.mp (mem_sigma.mp hz).2).2
      have hxa : ¬ M.Adj x a := by
        intro h
        exact htri x p a hxp hpa h.symm
      have hxb : ¬ M.Adj x b := by
        intro h
        exact htri x q b hxq hqb h.symm
      have hpb : p ≠ b := by
        intro h
        apply hxb
        rwa [← h]
      have haq : a ≠ q := by
        intro h
        apply hxa
        rwa [h]
      have hpq : p ≠ q := by
        intro h
        have hpb' : M.Adj p b := by
          rw [h]
          exact hqb
        exact htri p a b hpa hab hpb'.symm
      let f : Fin 5 → V := [x, p, a, b, q].get
      have hn : [x, p, a, b, q].Nodup := by
        simp [hxp.ne, Ne.symm hax, Ne.symm hbx, hxq.ne,
          hpa.ne, hpb, hpq, hab.ne, haq, hqb.symm.ne]
      have hi : Function.Injective f :=
        List.nodup_iff_injective_get.mp hn
      refine ⟨f, mem_filter.mpr ⟨mem_univ _, hi, ?_⟩, rfl⟩
      intro i
      fin_cases i
      · exact hxp
      · exact hpa
      · exact hab
      · exact hqb.symm
      · exact hxq.symm
  rw [card_sigma] at hc
  change 10 ∣ ∑ x, (E x).card
  rw [← hc]
  exact tours_dvd M 5 (by decide)

private theorem six_dvd {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj]
    (h4 : ¬ cycleGraph 4 ⊑ M)
    (htri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) :
    12 ∣ ∑ x, (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card := by
  let F := fun x => univ.filter fun t : V × V × V =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
    M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2
  have hc : (tours M 6).card =
      ((univ : Finset V).sigma F).card := by
    refine card_bij
      (fun f _ => ⟨f 0, f 2, f 4, f 3⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hi, he⟩ := (mem_filter.mp hf).2
      have hn : ¬ M.Adj (f 0) (f 3) := by
        intro h
        have h13 : f 1 = f 3 :=
          common_unique M h4
            (show f 0 ≠ f 2 from hi.ne (by decide))
            (he 0) (he 1) h (he 2).symm
        exact (show (1 : Fin 6) ≠ 3 by decide) (hi h13)
      refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_univ _, ?_⟩⟩
      exact ⟨hi.ne (by decide), hi.ne (by decide),
        hi.ne (by decide), hn, ⟨f 1, he 0, he 1⟩,
        ⟨f 5, (he 5).symm, (he 4).symm⟩,
        he 2, (he 3).symm⟩
    · intro f hf g hg h
      obtain ⟨hi, he⟩ := (mem_filter.mp hf).2
      have hd := (mem_filter.mp hg).2.2
      have h0 : f 0 = g 0 :=
        congrArg (fun z : (Σ _ : V, V × V × V) => z.1) h
      have h2 : f 2 = g 2 :=
        congrArg (fun z : (Σ _ : V, V × V × V) => z.2.1) h
      have h4' : f 4 = g 4 :=
        congrArg (fun z : (Σ _ : V, V × V × V) => z.2.2.1) h
      have h3 : f 3 = g 3 :=
        congrArg (fun z : (Σ _ : V, V × V × V) => z.2.2.2) h
      have h1 : f 1 = g 1 := by
        apply common_unique M h4
          (show f 0 ≠ f 2 from hi.ne (by decide))
          (he 0) (he 1)
        · rw [h0]
          exact hd 0
        · rw [h2]
          exact hd 1
      have h5 : f 5 = g 5 := by
        apply common_unique M h4
          (show f 0 ≠ f 4 from hi.ne (by decide))
          (he 5).symm (he 4).symm
        · rw [h0]
          exact (hd 5).symm
        · rw [h4']
          exact (hd 4).symm
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4'
      · exact h5
    · rintro ⟨x, a, b, w⟩ hz
      obtain ⟨hab, hax, hbx, hxw, ⟨p, hxp, hpa⟩,
        ⟨q, hxq, hqb⟩, haw, hbw⟩ :=
        (mem_filter.mp (mem_sigma.mp hz).2).2
      have hxa : ¬ M.Adj x a := by
        intro h
        exact htri x p a hxp hpa h.symm
      have hxb : ¬ M.Adj x b := by
        intro h
        exact htri x q b hxq hqb h.symm
      have hxw' : x ≠ w := by
        intro h
        apply hxa
        rw [h]
        exact haw.symm
      have hpw : p ≠ w := by
        intro h
        apply hxw
        rwa [← h]
      have hwq : w ≠ q := by
        intro h
        apply hxw
        rwa [h]
      have hpb : p ≠ b := by
        intro h
        apply hxb
        rwa [← h]
      have haq : a ≠ q := by
        intro h
        apply hxa
        rwa [h]
      have hpq : p ≠ q := by
        intro h
        have hpb' : M.Adj p b := by
          rw [h]
          exact hqb
        exact hpw (common_unique M h4 hab hpa.symm hpb' haw hbw.symm)
      let f : Fin 6 → V := [x, p, a, w, b, q].get
      have hn : [x, p, a, w, b, q].Nodup := by
        simp [hxp.ne, Ne.symm hax, hxw', Ne.symm hbx, hxq.ne,
          hpa.ne, hpw, hpb, hpq, haw.ne, hab, haq, hbw.symm.ne,
          hwq, hqb.symm.ne]
      have hi : Function.Injective f :=
        List.nodup_iff_injective_get.mp hn
      refine ⟨f, mem_filter.mpr ⟨mem_univ _, hi, ?_⟩, rfl⟩
      intro i
      fin_cases i
      · exact hxp
      · exact hpa
      · exact haw
      · exact hbw.symm
      · exact hqb.symm
      · exact hxq.symm
  rw [card_sigma] at hc
  change 12 ∣ ∑ x, (F x).card
  rw [← hc]
  exact tours_dvd M 6 (by decide)

private noncomputable def layer {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x

private theorem layer_mem {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (x a : V) :
    a ∈ layer M x ↔ ∃ p, M.Adj x p ∧ a ≠ x ∧ M.Adj p a := by
  simp only [layer, mem_biUnion, mem_neighborFinset, mem_erase]

private theorem reverse_le {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj]
    (h4 : ¬ cycleGraph 4 ⊑ M)
    (x w : V) (hxw : ¬ M.Adj x w) :
    (M.neighborFinset w ∩ layer M x).card ≤
      (M.neighborFinset x ∩ layer M w).card := by
  let _ : Nonempty V := ⟨x⟩
  let A := M.neighborFinset w ∩ layer M x
  let C := M.neighborFinset x ∩ layer M w
  have hs : ∀ a ∈ A, ∃ b, b ∈ C ∧ M.Adj b a := by
    intro a ha
    obtain ⟨hwa, hla⟩ := mem_inter.mp ha
    obtain ⟨b, hxb, _, hba⟩ := (layer_mem M x a).mp hla
    have hbw : b ≠ w := by
      intro h
      apply hxw
      rwa [← h]
    refine ⟨b, mem_inter.mpr ⟨?_, ?_⟩, hba⟩
    · exact (mem_neighborFinset M x b).mpr hxb
    · exact (layer_mem M w b).mpr
        ⟨a, (mem_neighborFinset M w a).mp hwa, hbw, hba.symm⟩
  choose! f hf he using hs
  apply card_le_card_of_injOn f
  · intro a ha
    exact hf a ha
  · intro a ha b hb hab
    have hwa := (mem_neighborFinset M w a).mp (mem_inter.mp ha).1
    have hwb := (mem_neighborFinset M w b).mp (mem_inter.mp hb).1
    have hfa := he a ha
    have hfb := he b hb
    have hne : w ≠ f a := by
      obtain ⟨_, _, h, _⟩ :=
        (layer_mem M w (f a)).mp (mem_inter.mp (hf a ha)).2
      exact Ne.symm h
    apply common_unique M h4 hne hwa hfa.symm hwb
    rw [hab]
    exact hfb.symm

private theorem heavy_even {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj]
    (h4 : ¬ cycleGraph 4 ⊑ M)
    (htri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) :
    2 ∣ ∑ x, (univ.filter fun w =>
      ¬ M.Adj x w ∧
      3 ≤ (M.neighborFinset w ∩ layer M x).card).card := by
  let H := fun x => univ.filter fun w =>
    ¬ M.Adj x w ∧ 3 ≤ (M.neighborFinset w ∩ layer M x).card
  let A := (univ : Finset V).sigma H
  let r := fun x : V => (Fintype.equivFin V x).val
  have hr : Function.Injective r := by
    intro a b hab
    exact (Fintype.equivFin V).injective (Fin.ext hab)
  have hrev : ∀ x w, w ∈ H x → x ∈ H w := by
    intro x w hw
    obtain ⟨hn, hd⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, fun h => hn h.symm,
      hd.trans (reverse_le M h4 x w hn)⟩
  have hself (x : V) : x ∉ H x := by
    intro h
    have hd := (mem_filter.mp h).2.2
    have hpos : 0 < (M.neighborFinset x ∩ layer M x).card :=
      lt_of_lt_of_le (by decide : 0 < 3) hd
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨hxa, hla⟩ := mem_inter.mp ha
    obtain ⟨b, hxb, _, hba⟩ := (layer_mem M x a).mp hla
    exact htri x b a hxb hba ((mem_neighborFinset M x a).mp hxa).symm
  have hpair : 2 ∣ A.card := by
    refine flip_even A
      (fun z => ⟨z.2, z.1⟩) (fun z => r z.1) ?_ ?_ ?_
    · rintro ⟨x, w⟩ hz
      exact mem_sigma.mpr
        ⟨mem_univ _, hrev x w (mem_sigma.mp hz).2⟩
    · rintro ⟨x, w⟩
      rfl
    · rintro ⟨x, w⟩ hz he
      have h : x = w := hr he
      have hw : w ∈ H x := (mem_sigma.mp hz).2
      rw [← h] at hw
      exact hself x hw
  change 2 ∣ ∑ x, (H x).card
  rw [← card_sigma]
  exact hpair

private theorem matched_neighbors {V : Type} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj]
    (hreg : M.IsRegularOfDegree 4)
    (m : V → ℕ) :
    (∑ x, ∑ y ∈ M.neighborFinset x, m y) = 4 * ∑ y, m y := by
  have aux (x : V) (g : V → ℕ) :
      (∑ y ∈ M.neighborFinset x, g y) =
        ∑ y, if M.Adj x y then g y else 0 := by
    rw [← sum_filter]
    have hs : (univ.filter fun y => M.Adj x y) =
        M.neighborFinset x := by
      ext y
      simp
    rw [hs]
  calc
    (∑ x, ∑ y ∈ M.neighborFinset x, m y) =
        ∑ x, ∑ y, if M.Adj x y then m y else 0 := by
      apply sum_congr rfl
      intro x _
      exact aux x m
    _ = ∑ y, ∑ x, if M.Adj y x then m y else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      simp only [adj_comm]
    _ = ∑ y, 4 * m y := by
      apply sum_congr rfl
      intro y _
      rw [← aux y (fun _ => m y)]
      rw [sum_const, card_neighborFinset_eq_degree, hreg y,
        smul_eq_mul]
    _ = 4 * ∑ y, m y := by rw [mul_sum]

private theorem integer_window (t p q : ℕ)
    (ht : 49 ≤ 2 * t) (hu : 2 * t ≤ 97)
    (ha : 15 * (12 * q) + 7 * (10 * p) ≤ 180 * 97 + 90 * (2 * t))
    (hb : 9 * (10 * p) + 30 * (2 * t) ≤ 60 * 97)
    (hc : 3310 * 97 + 314 * (2 * t) ≤
      22 * (97 * 97) + 77 * (12 * q) + 74 * (10 * p))
    (hd : 2300 * 97 ≤
      20 * (97 * 97) + 200 * (2 * t) + 53 * (10 * p))
    (he : 1090 * 97 ≤
      10 * (97 * 97) + 70 * (2 * t) + 17 * (10 * p)) :
    25 ≤ t ∧ t ≤ 48 ∧ 30 ≤ p ∧ p ≤ 48 ∧
    73 ≤ t + p ∧ t + p ≤ 80 ∧
    2 * t + p + 2 ≤ q ∧ q ≤ 2 * t + p + 7 ∧
    2 * t + 3 * p ≤ 194 ∧
    3492 ≤ 40 * t + 53 * p ∧
    1164 ≤ 14 * t + 17 * p ∧
    28518 + 157 * t ≤ 231 * q + 185 * p ∧
    18 * q + 7 * p ≤ 1746 + 18 * t := by
  have ht' : 25 ≤ t := by omega
  have hu' : t ≤ 48 := by omega
  have ha' : 18 * q + 7 * p ≤ 1746 + 18 * t := by omega
  have hb' : 2 * t + 3 * p ≤ 194 := by omega
  have hc' : 28518 + 157 * t ≤ 231 * q + 185 * p := by omega
  have hd' : 3492 ≤ 40 * t + 53 * p := by omega
  have he' : 1164 ≤ 14 * t + 17 * p := by omega
  have hlo : 73 ≤ t + p := by omega
  have hhi : t + p ≤ 80 := by omega
  have hpl : 30 ≤ p := by omega
  have hpu : p ≤ 48 := by omega
  have hql : 2 * t + p + 2 ≤ q := by omega
  have hqu : q ≤ 2 * t + p + 7 := by
    by_cases h : t + p ≤ 77
    · have haux : 1603 ≤ 18 * t + 25 * p := by omega
      omega
    · have haux : 1603 ≤ 18 * t + 25 * p := by omega
      omega
  exact ⟨ht', hu', hpl, hpu, hlo, hhi, hql, hqu,
    hb', hd', he', hc', ha'⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 V inst M dec n B d s S6 e S5 T hn hreg h4 h8 hnb htri h6 h5 h7 hbase he hwedge
    hone hthree hmax ht hu h11 ha h121 h322 hb hc hd he'
  let m := fun x => (univ.filter fun w =>
    ¬ M.Adj x w ∧ 3 ≤ d x w).card
  have hT : 2 ∣ T := heavy_even M h4 htri
  have hS5 : 10 ∣ S5 := five_dvd M h4 htri
  have hS6 : 12 ∣ S6 := six_dvd M h4 htri
  obtain ⟨t, hte⟩ := hT
  obtain ⟨p, hpe⟩ := hS5
  obtain ⟨q, hqe⟩ := hS6
  have hsym : ∀ x w, ¬ M.Adj x w → d x w = d w x := by
    intro x w hxw
    exact le_antisymm (reverse_le M h4 x w hxw)
      (reverse_le M h4 w x fun h => hxw h.symm)
  have hu97 : 2 * t ≤ 97 := by
    rw [← hte, ← hn]
    exact hu
  have ht49 : 49 ≤ 2 * t := by
    rw [← hte]
    exact ht
  have ha' : 15 * (12 * q) + 7 * (10 * p) ≤
      180 * 97 + 90 * (2 * t) := by
    rw [← hqe, ← hpe, ← hte, ← hn]
    exact ha
  have hb' : 9 * (10 * p) + 30 * (2 * t) ≤ 60 * 97 := by
    rw [← hpe, ← hte, ← hn]
    exact hb
  have hc' : 3310 * 97 + 314 * (2 * t) ≤
      22 * (97 * 97) + 77 * (12 * q) + 74 * (10 * p) := by
    rw [← hqe, ← hpe, ← hte, ← hn]
    exact hc
  have hd' : 2300 * 97 ≤
      20 * (97 * 97) + 200 * (2 * t) + 53 * (10 * p) := by
    rw [← hpe, ← hte, ← hn]
    exact hd
  have he'' : 1090 * 97 ≤
      10 * (97 * 97) + 70 * (2 * t) + 17 * (10 * p) := by
    rw [← hpe, ← hte, ← hn]
    exact he'
  obtain ⟨htl, htu, hpl, hpu, hsl, hsu, hql, hqu,
    hbudget, hlow1, hlow2, hlow3, hupp⟩ :=
    integer_window t p q ht49 hu97 ha' hb' hc' hd' he''
  have hlight : ∃ x, m x = 0 := by
    by_contra h
    have hall : ∀ x, 1 ≤ m x := by
      intro x
      have hx : m x ≠ 0 := fun hx => h ⟨x, hx⟩
      omega
    have hsum : (∑ _x : V, (1 : ℕ)) ≤ ∑ x, m x :=
      sum_le_sum fun x _ => hall x
    have hcard : (∑ _x : V, (1 : ℕ)) = 97 := by
      simp only [sum_const, card_univ, smul_eq_mul, mul_one]
      exact hn
    rw [hcard] at hsum
    change 97 ≤ T at hsum
    omega
  have hdouble :
      (∑ x, ∑ y ∈ M.neighborFinset x, m y) = 4 * T :=
    matched_neighbors M hreg m
  have hdense (k : ℕ) (hk : k * 97 < 4 * T) :
      ∃ x, k + 1 ≤ ∑ y ∈ M.neighborFinset x, m y := by
    by_contra h
    have hall : ∀ x, (∑ y ∈ M.neighborFinset x, m y) ≤ k := by
      intro x
      have hx : ¬ k + 1 ≤ ∑ y ∈ M.neighborFinset x, m y :=
        fun hx => h ⟨x, hx⟩
      omega
    have hsum :
        (∑ x, ∑ y ∈ M.neighborFinset x, m y) ≤ ∑ _x : V, k :=
      sum_le_sum fun x _ => hall x
    rw [hdouble, sum_const, card_univ, smul_eq_mul] at hsum
    have hn' : Fintype.card V = 97 := hn
    rw [hn', mul_comm 97 k] at hsum
    exact (not_lt_of_ge hsum) hk
  have hdense3 : ∃ x, 3 ≤ ∑ y ∈ M.neighborFinset x, m y :=
    hdense 2 (by omega)
  have hdense4 : 37 ≤ t →
      ∃ x, 4 ≤ ∑ y ∈ M.neighborFinset x, m y := by
    intro h37
    exact hdense 3 (by omega)
  by_cases h37 : 37 ≤ t
  · exact h2 V M hn hreg h4 h8 hnb htri h6 h5 h7 hbase he hwedge
      hone hthree hmax h11 h121 h322 hsym hlight
      t p q hte hpe hqe h37 htu hpl hpu hsl hsu hql hqu
      hbudget hlow1 hlow2 hlow3 hupp (hdense4 h37)
  · have ht36 : t ≤ 36 := by omega
    exact h1 V M hn hreg h4 h8 hnb htri h6 h5 h7 hbase he hwedge
      hone hthree hmax h11 h121 h322 hsym hlight
      t p q hte hpe hqe htl ht36 hpl hpu hsl hsu hql hqu
      hbudget hlow1 hlow2 hlow3 hupp hdense3

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
