import OMAReductions.R_oeis_a320574_R2

structure RookProof.Checked (P : Prop) : Type where
  proof : P

namespace A320574Direct
open OMA.S_oeis_a320574 Finset
variable {n : ℕ}
abbrev Board (k : ℕ) := Equiv.Perm (Fin k)
def gap (p : Board n) (i j : Fin n) : ℤ :=
  ((i : ℤ) - j)^2 + ((p i : ℤ) - p j)^2
theorem transport {p q : Board n} (hp : p ∈ opt n)
    (e : Board n) (h : ∀ i j, gap q (e i) (e j) = gap p i j) :
    q ∈ opt n := by
  refine mem_filter.mpr ⟨mem_univ _, le_antisymm (le_sup (f := numD n) (mem_univ q)) ?_⟩
  rw [← (mem_filter.mp hp).2]
  unfold numD
  apply card_le_card
  intro d hd
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hd
  have lt : i < j := (mem_filter.mp hij).2
  rcases lt_or_gt_of_ne (e.injective.ne lt.ne) with he | he
  · exact mem_image.mpr ⟨(e i, e j), mem_filter.mpr ⟨mem_univ _, he⟩, h i j⟩
  · refine mem_image.mpr ⟨(e j, e i), mem_filter.mpr ⟨mem_univ _, he⟩, ?_⟩
    change gap q (e j) (e i) = gap p i j
    rw [h]
    unfold gap
    ring
theorem inv_opt {p : Board n} (hp : p ∈ opt n) : p⁻¹ ∈ opt n := by
  apply transport hp p
  intro i j
  have ih (k : Fin n) : p⁻¹ (p k) = k := p.symm_apply_apply k
  simp only [gap, ih, add_comm]
theorem left_opt {p : Board n} (hp : p ∈ opt n) : Fin.revPerm * p ∈ opt n := by
  apply transport hp 1
  intro i j
  have he : ((p i).rev : ℤ) - (p j).rev = -((p i : ℤ) - p j) := by
    simp only [Fin.val_rev]
    omega
  change ((i : ℤ) - j)^2 + (((p i).rev : ℤ) - (p j).rev)^2 = gap p i j
  rw [he, neg_sq]
  rfl
theorem r_inv : (Fin.revPerm : Board n)⁻¹ = Fin.revPerm := Fin.revPerm_symm
theorem right_opt {p : Board n} (hp : p ∈ opt n) : p * Fin.revPerm ∈ opt n := by
  simpa only [mul_inv_rev, r_inv, inv_inv] using inv_opt (left_opt (inv_opt hp))
theorem twice (p : Board n) : Fin.revPerm * (Fin.revPerm * p) = p := by
  apply Equiv.ext
  intro i
  exact Fin.rev_rev (p i)
theorem twice' (p : Board n) : p * Fin.revPerm * Fin.revPerm = p := by
  apply Equiv.ext
  intro i
  exact congrArg p (Fin.rev_rev i)
theorem mirror_ne (hn : 3 < n) : (Fin.revPerm : Board n) ≠ 1 := by
  intro he
  let i : Fin n := ⟨0, by omega⟩
  have hi : i.rev.val = i.val := congrArg (fun p : Board n => (p i).val) he
  rw [Fin.val_rev] at hi
  have : i.val = 0 := rfl
  omega
def two (p : Board n) := ({p, p * Fin.revPerm} : Finset (Board n))
def four (p : Board n) := two p ∪ two (Fin.revPerm * p)
def eight (p : Board n) := four p ∪ four p⁻¹
theorem mem_four {p q : Board n} :
    q ∈ four p ↔ (q = p ∨ q = p * Fin.revPerm) ∨
      q = Fin.revPerm * p ∨ q = Fin.revPerm * p * Fin.revPerm := by
  simp only [four, two, mem_union, mem_insert, mem_singleton]
theorem as_images :
    (fun p : Board n => (univ : Finset (Bool × Bool × Bool)).image (fun t => sym t p)) =
      eight := by
  funext p
  have codes : (univ : Finset (Bool × Bool × Bool)) =
      {(false,false,false), (false,false,true), (false,true,false), (false,true,true),
       (true,false,false), (true,false,true), (true,true,false), (true,true,true)} := by decide
  rw [codes]
  simp only [image_insert, image_singleton]
  change ({p, p * Fin.revPerm, Fin.revPerm * p, Fin.revPerm * p * Fin.revPerm,
           p⁻¹, p⁻¹ * Fin.revPerm, Fin.revPerm * p⁻¹, Fin.revPerm * p⁻¹ * Fin.revPerm} :
             Finset (Board n)) = eight p
  ext q
  simp only [eight, mem_union, mem_four, mem_insert, mem_singleton, or_assoc]
theorem two_right (p : Board n) : two (p * Fin.revPerm) = two p := by
  ext q
  simp only [two, mem_insert, mem_singleton, twice', or_comm]
theorem four_left (p : Board n) : four (Fin.revPerm * p) = four p := by
  unfold four
  rw [twice, union_comm]
theorem four_right (p : Board n) : four (p * Fin.revPerm) = four p := by
  unfold four
  rw [← mul_assoc, two_right, two_right]
theorem eight_inv (p : Board n) : eight p⁻¹ = eight p := by
  unfold eight
  rw [inv_inv, union_comm]
theorem eight_left (p : Board n) : eight (Fin.revPerm * p) = eight p := by
  unfold eight
  rw [four_left, mul_inv_rev, r_inv, four_right]
theorem eight_right (p : Board n) : eight (p * Fin.revPerm) = eight p := by
  unfold eight
  rw [four_right, mul_inv_rev, r_inv, four_left]
theorem eight_stable {p q : Board n} (hp : p ∈ opt n) (h : q ∈ eight p) :
    q ∈ opt n ∧ eight q = eight p := by
  simp only [eight, mem_union, mem_four] at h
  rcases h with (((rfl|rfl)|(rfl|rfl))|((rfl|rfl)|(rfl|rfl))) <;>
    refine ⟨?_, by simp only [eight_left, eight_right, eight_inv]⟩
  · exact hp
  · exact right_opt hp
  · exact left_opt hp
  · exact right_opt (left_opt hp)
  · exact inv_opt hp
  · exact right_opt (inv_opt hp)
  · exact left_opt (inv_opt hp)
  · exact right_opt (left_opt (inv_opt hp))
theorem disj {A : Board n → Finset (Board n)} {p q : Board n}
    (hs : ∀ {x y}, y ∈ A x → A y = A x)
    (h : q ∈ A q) (hne : q ∉ A p) : Disjoint (A p) (A q) := by
  refine disjoint_left.mpr ?_
  intro z hp hq
  have he : A q = A p := (hs hq).symm.trans (hs hp)
  exact hne (he ▸ h : q ∈ A p)
theorem two_stable {p q : Board n} (h : q ∈ two p) : two q = two p := by
  simp only [two, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · exact two_right _
theorem four_stable {p q : Board n} (h : q ∈ four p) : four q = four p := by
  rcases mem_four.mp h with ((rfl|rfl)|rfl|rfl) <;> simp only [four_left, four_right]
theorem card_two (hn : 3 < n) (p : Board n) : (two p).card = 2 := by
  apply card_pair
  intro he
  exact mirror_ne hn (mul_left_cancel (show p * Fin.revPerm = p * 1 by rw [mul_one, ← he]))
theorem card_four (hn : 3 < n) (p : Board n)
    (ht : Fin.revPerm * p * Fin.revPerm ≠ p) : (four p).card = 4 := by
  have hm : Fin.revPerm * p ∉ two p := by
    simp only [two, mem_insert, mem_singleton]
    rintro (he | he)
    · exact mirror_ne hn (mul_right_cancel (show Fin.revPerm * p = 1 * p by rw [one_mul, he]))
    · exact ht (by rw [he, twice'])
  unfold four
  rw [card_union_of_disjoint (disj two_stable (by simp [two]) hm), card_two hn, card_two hn]
theorem card_eight (hn : 3 < n)
    (hd : ∀ p ∈ opt n, p⁻¹ ≠ p)
    (ht : ∀ p ∈ opt n, Fin.revPerm * p * Fin.revPerm ≠ p)
    (p : Board n) (hp : p ∈ opt n) : (eight p).card = 8 := by
  have hm : p⁻¹ ∉ four p := by
    intro h
    rcases mem_four.mp h with ((he|he)|he|he)
    · exact hd p hp he
    · have e : p = Fin.revPerm * p⁻¹ := by
        simpa only [inv_inv, mul_inv_rev, r_inv] using congrArg Inv.inv he
      exact ht p hp (by rw [mul_assoc, ← he, ← e])
    · have e : p = p⁻¹ * Fin.revPerm := by
        simpa only [inv_inv, mul_inv_rev, r_inv] using congrArg Inv.inv he
      exact ht p hp (by rw [← he, ← e])
    · apply hd _ (left_opt hp)
      rw [mul_inv_rev, r_inv, he, twice']
  unfold eight
  rw [card_union_of_disjoint (disj four_stable (by simp [mem_four]) hm),
      card_four hn p (ht p hp), card_four hn _ (ht _ (inv_opt hp))]
theorem count_of_free (hn : 3 < n)
    (hd : ∀ p ∈ opt n, p⁻¹ ≠ p)
    (ht : ∀ p ∈ opt n, Fin.revPerm * p * Fin.revPerm ≠ p) :
    8 * orbitCount n = (opt n).card := by
  unfold orbitCount
  rw [as_images]
  let classes := (opt n).image eight
  have into (p : Equiv.Perm (Fin n)) (hp : p ∈ opt n) :
      eight p ∈ classes := mem_image.mpr ⟨p, hp, rfl⟩
  calc
    8 * classes.card = ∑ _s ∈ classes, (8 : ℕ) := by
      rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ = ∑ s ∈ classes, ((opt n).filter (fun p => eight p = s)).card := by
      refine sum_congr rfl ?_
      intro s hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      have fibre : (opt n).filter (fun q => eight q = eight p) = eight p := by
        ext q
        rw [mem_filter]
        constructor
        · intro h
          rw [← h.2]
          simp [eight, mem_four]
        · exact eight_stable hp
      rw [fibre, card_eight hn hd ht p hp]
    _ = (opt n).card := by
      rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem into]
end A320574Direct
namespace A320574Direct
open OMA.S_oeis_a320574 Finset
theorem floor4 : 4 ≤ maxD 4 := by
  let w : Board 4 := Equiv.swap 1 2 * Equiv.swap 2 3
  have hw : numD 4 w = 4 := by
    unfold w
    decide
  exact le_trans (le_of_eq hw.symm) (le_sup (f := numD 4) (mem_univ w))
theorem gap_comm (p : Board 4) (i j : Fin 4) : gap p i j = gap p j i := by
  unfold gap
  ring
theorem three (x y z : ℤ) : ({x,y,z} : Finset ℤ).card ≤ 3 := by
  have h := card_insert_le x ({y,z} : Finset ℤ)
  have t := card_insert_le y ({z} : Finset ℤ)
  rw [card_singleton] at t
  omega
theorem three_of_equal (x y z w : ℤ) (he : x = y ∨ y = z ∨ z = w) :
    ({x,y,z,w} : Finset ℤ).card ≤ 3 := by
  rcases he with rfl|rfl|rfl
  · rw [insert_idem]; exact three _ _ _
  · rw [insert_idem]; exact three _ _ _
  · rw [insert_eq_of_mem (mem_singleton_self z)]; exact three _ _ _
theorem six {X : Type} (R : X → X → Prop) (a b c d : X)
    (sym : ∀ {i j}, R i j → R j i) (cov : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ab : R a b) (ac : R a c) (ad : R a d) (bc : R b c) (bd : R b d) (cd : R c d)
    (i j : X) (ne : i ≠ j) : R i j := by
  rcases cov i with rfl|rfl|rfl|rfl <;> rcases cov j with rfl|rfl|rfl|rfl <;>
    first | contradiction | assumption | apply sym; assumption
theorem four_labels (p : Board 4) (a b c d : Fin 4)
    (hc : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hbc : gap p b c = gap p a c ∨ gap p b c = gap p a d)
    (hbd : gap p b d = gap p a c ∨ gap p b d = gap p a d) :
    numD 4 p ≤ ({gap p a b, gap p c d, gap p a c, gap p a d} : Finset ℤ).card := by
  unfold numD
  apply card_le_card
  intro q hq
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hq
  have hne : i ≠ j := (show i < j from (mem_filter.mp hij).2).ne
  let S := ({gap p a b, gap p c d, gap p a c, gap p a d} : Finset ℤ)
  have ab : gap p a b ∈ S := by simp [S]
  have cd : gap p c d ∈ S := by simp [S]
  have ac : gap p a c ∈ S := by simp [S]
  have ad : gap p a d ∈ S := by simp [S]
  have bc : gap p b c ∈ S := hbc.elim (fun h => h.symm ▸ ac) (fun h => h.symm ▸ ad)
  have bd : gap p b d ∈ S := hbd.elim (fun h => h.symm ▸ ac) (fun h => h.symm ▸ ad)
  have flip {u v : Fin 4} (h : gap p u v ∈ S) : gap p v u ∈ S := by rwa [gap_comm]
  exact six (fun u v => gap p u v ∈ S) a b c d flip hc ab ac ad bc bd cd i j hne
def apart (x y : Fin 4) (d : ℤ) : Prop :=
  (x : ℤ) - y = d ∨ (x : ℤ) - y = -d
theorem apart_sq {x y : Fin 4} {d : ℤ} (h : apart x y d) :
    ((x : ℤ) - y)^2 = d^2 := by
  rcases h with h|h
  · rw [h]
  · rw [h, neg_sq]
theorem opposite_legs (x y : Fin 4) (h : x ≠ y) (h' : x ≠ y.rev) :
    apart x x.rev 1 ∧ apart y y.rev 3 ∨
    apart y y.rev 1 ∧ (apart x y 1 ∨ apart x y 2 ∧ apart x y.rev 1) := by
  simp only [apart, ne_eq, Fin.ext_iff, Fin.val_rev] at *
  omega
theorem flip_leg (i j : Fin 4) :
    ((i.rev : ℤ) - j.rev)^2 = ((i : ℤ) - j)^2 := by
  have e : (i.rev : ℤ) - j.rev = -((i : ℤ) - j) := by
    simp only [Fin.val_rev]
    omega
  rw [e, neg_sq]
theorem half_small (p : Board 4) (h : Fin.revPerm * p * Fin.revPerm = p) :
    numD 4 p ≤ 3 := by
  have comm (i : Fin 4) : p i.rev = (p i).rev := by
    have e : (p i.rev).rev = p i := congrArg (fun q : Board 4 => q i) h
    rw [←e, Fin.rev_rev]
  have opposite (i j : Fin 4) : gap p i.rev j.rev = gap p i j := by
    unfold gap
    rw [comm, comm, flip_leg, flip_leg]
  have cov : ∀ i : Fin 4, i = 0 ∨ i = 3 ∨ i = 1 ∨ i = 2 := by decide
  refine (four_labels p 0 3 1 2 cov (Or.inr (opposite 0 2)) (Or.inl (opposite 0 1))).trans ?_
  apply three_of_equal
  have e0 : p 3 = (p 0).rev := comm 0
  have e1 : p 2 = (p 1).rev := comm 1
  have ne : p 0 ≠ (p 1).rev := by
    rw [← e1]
    exact p.injective.ne (by decide)
  unfold gap
  rw [e0,e1]
  rcases opposite_legs (p 0) (p 1) (p.injective.ne (by decide)) ne with
    ⟨h0,h1⟩|⟨h1, h2|⟨h2,h3⟩⟩
  · left
    rw [apart_sq h0, apart_sq h1]
    decide
  · right; left
    rw [apart_sq h1, apart_sq h2]
    decide
  · right; right
    rw [apart_sq h2, apart_sq h3]
    decide
theorem ordinary_pair (p : Board 4) (h : Fin.revPerm * p * Fin.revPerm ≠ p) :
    ∃ i, p i ≠ i ∧ p i ≠ i.rev := by
  by_contra! bad
  have move (i : Fin 4) : p i = i ∨ p i = i.rev := by
    by_cases hi : p i = i
    · exact Or.inl hi
    · exact Or.inr (bad i hi)
  apply h
  apply Equiv.ext
  intro i
  change (p i.rev).rev = p i
  have hi : i.rev ≠ i := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
    omega
  have neq := p.injective.ne hi
  rcases move i with e|e <;> rcases move i.rev with f|f <;>
    simp only [e,f,Fin.rev_rev,ne_eq,not_true_eq_false] at neq ⊢
theorem rev_cover (a b : Fin 4) (ne : b ≠ a) (nr : b ≠ a.rev) (i : Fin 4) :
    i = a ∨ i = b ∨ i = a.rev ∨ i = b.rev := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev] at *
  omega
theorem complement (p : Board 4) (a b : Fin 4)
    (ne : b ≠ a) (nr : b ≠ a.rev) (ha : p a = b) (hb : p b = a) :
    (p a.rev = a.rev ∧ p b.rev = b.rev) ∨ (p a.rev = b.rev ∧ p b.rev = a.rev) := by
  have ca : a.rev ≠ a := by simp only [ne_eq,Fin.ext_iff,Fin.val_rev]; omega
  have db : b.rev ≠ b := by simp only [ne_eq,Fin.ext_iff,Fin.val_rev]; omega
  have da : b.rev ≠ a := by
    intro he
    exact nr (by rw [←he,Fin.rev_rev])
  have rest (i : Fin 4) (ia : i ≠ a) (ib : i ≠ b) : p i = a.rev ∨ p i = b.rev := by
    rcases rev_cover a b ne nr (p i) with e|e|e
    · exact False.elim (ib (p.injective (e.trans hb.symm)))
    · exact False.elim (ia (p.injective (e.trans ha.symm)))
    · exact e
  have de : p b.rev ≠ p a.rev := by
    intro e
    have r := congrArg Fin.rev (p.injective e)
    exact ne (by simpa only [Fin.rev_rev] using r)
  rcases rest a.rev ca nr.symm with e|e <;> rcases rest b.rev da db with f|f
  · exact False.elim (de (f.trans e.symm))
  · exact Or.inl ⟨e,f⟩
  · exact Or.inr ⟨e,f⟩
  · exact False.elim (de (f.trans e.symm))
theorem diagonal_pair (p : Board 4) (a b : Fin 4)
    (ne : b ≠ a) (nr : b ≠ a.rev) (ha : p a = b) (hb : p b = a)
    (shift : ∀ i j, gap p (p i) (p j) = gap p i j) :
    numD 4 p ≤ 3 := by
  have leaves := complement p a b ne nr ha hb
  have edge (i : Fin 4) (hi : p i = a.rev ∨ p i = b.rev) :
      gap p b i = gap p a a.rev ∨ gap p b i = gap p a b.rev := by
    rw [← shift b i, hb]
    exact Or.imp (congrArg (gap p a)) (congrArg (gap p a)) hi
  have ca := edge a.rev (leaves.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have db := edge b.rev (leaves.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  refine (four_labels p a b a.rev b.rev (rev_cover a b ne nr) ca db).trans ?_
  apply three_of_equal
  left
  unfold gap
  rw [ha,hb,flip_leg]
  rcases leaves with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f,flip_leg]
  ring
theorem diag_small (p : Board 4) (h : p⁻¹ = p) : numD 4 p ≤ 3 := by
  by_cases he : Fin.revPerm * p * Fin.revPerm = p
  · exact half_small p he
  have inv (i : Fin 4) : p (p i) = i := by
    have hi : p⁻¹ (p i) = i := p.symm_apply_apply i
    rwa [h] at hi
  obtain ⟨a, ne, nr⟩ := ordinary_pair p he
  refine diagonal_pair p a (p a) ne nr rfl (inv a) ?_
  intro i j
  unfold gap
  rw [inv, inv, add_comm]
theorem four_diag : ∀ p ∈ opt 4, p⁻¹ ≠ p := by
  intro p hp h
  have high : 4 ≤ numD 4 p := by rw [(mem_filter.mp hp).2]; exact floor4
  exact (Nat.not_lt_of_ge high) (Nat.lt_succ_of_le (diag_small p h))
theorem four_half : ∀ p ∈ opt 4, Fin.revPerm * p * Fin.revPerm ≠ p := by
  intro p hp h
  have high : 4 ≤ numD 4 p := by rw [(mem_filter.mp hp).2]; exact floor4
  exact (Nat.not_lt_of_ge high) (Nat.lt_succ_of_le (half_small p h))
theorem four_result : 8 * orbitCount 4 = (opt 4).card :=
  count_of_free (by decide : 3 < 4) four_diag four_half
end A320574Direct
open OMA.S_oeis_a320574 Finset
namespace RookProof
variable {n : ℕ}
def len (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  ((i : ℤ) - j)^2 + ((p i : ℤ) - p j)^2
def marks (p : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).image (fun e => len p e.1 e.2)
theorem score (p : Equiv.Perm (Fin n)) : (marks p).card = numD n p := rfl
theorem len_comm (p : Equiv.Perm (Fin n)) (i j : Fin n) : len p i j = len p j i := by
  unfold len
  ring
theorem mem_marks {p : Equiv.Perm (Fin n)} {d : ℤ} :
    d ∈ marks p ↔ ∃ i j, i ≠ j ∧ len p i j = d := by
  unfold marks
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hm, rfl⟩ := mem_image.mp h
    exact ⟨i,j,ne_of_lt (mem_filter.mp hm).2,rfl⟩
  · rintro ⟨i,j,hij,rfl⟩
    rcases lt_or_gt_of_ne hij with hi | hj
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    · exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,hj⟩,len_comm _ _ _⟩
theorem optimal {p : Equiv.Perm (Fin n)} (h : p ∈ opt n) (q : Equiv.Perm (Fin n)) :
    (marks q).card ≤ (marks p).card := by
  rw [score, score, (mem_filter.mp h).2]
  exact le_sup (f := numD n) (mem_univ q)
structure Mirror (p s : Equiv.Perm (Fin n)) : Prop where
  twice : ∀ i, s (s i) = i
  same : ∀ i j, len p (s i) (s j) = len p i j
variable {p s : Equiv.Perm (Fin n)}
theorem diagonal (hp : p⁻¹ = p) : Mirror p p := by
  have inv : ∀ i, p (p i) = i := by
    intro i
    calc
      p (p i) = p⁻¹ (p i) := by rw [hp]
      _ = i := p.symm_apply_apply i
  exact ⟨inv, fun i j => by simp only [len,inv]; exact add_comm _ _⟩
theorem reverse_delta (i j : Fin n) : (i.rev : ℤ) - j.rev = (j : ℤ) - i := by
  simp only [Fin.val_rev]
  omega
theorem halfturn (hp : Fin.revPerm * p * Fin.revPerm = p) : Mirror p Fin.revPerm := by
  have rev (i : Fin n) : p i.rev = (p i).rev := by
    have he := DFunLike.congr_fun hp i
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply] at he
    rw [← he,Fin.rev_rev]
  refine ⟨Fin.rev_rev, ?_⟩
  intro i j
  rw [len_comm p i j]
  simp only [len, Fin.revPerm_apply, rev, reverse_delta]
def exchanged (p : Equiv.Perm (Fin n)) (a b : Fin n) := p * Equiv.swap a b
def atRisk (p s : Equiv.Perm (Fin n)) (a b : Fin n) : Finset ℤ :=
  {len p a (s a), len p b (s b), len p a (s b)}
structure Separate (s : Equiv.Perm (Fin n)) (a b : Fin n) : Prop where
  aa : s a ≠ a
  ab : s a ≠ b
  ba : s b ≠ a
  bb : s b ≠ b
variable {a b : Fin n}
theorem lost (h : Mirror p s) (r : Separate s a b) :
    marks p \ marks (exchanged p a b) ⊆ atRisk p s a b := by
  intro d hd
  obtain ⟨hm, absent⟩ := mem_sdiff.mp hd
  have hit {i j : Fin n} (hne : i ≠ j) (eq : len p i j = d) :
      i = a ∨ i = b ∨ j = a ∨ j = b := by
    by_contra! no
    exact absent (mem_marks.mpr ⟨i,j,hne,by
      simp only [len,exchanged,Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne no.1 no.2.1,
        Equiv.swap_apply_of_ne_of_ne no.2.2.1 no.2.2.2]
      exact eq⟩)
  have side {i j : Fin n} (hne : i ≠ j) (eq : len p i j = d)
      (ha : s i ≠ a) (hb : s i ≠ b) : j = s a ∨ j = s b := by
    have aux := hit (s.injective.ne hne) ((h.same i j).trans eq)
    rcases (aux.resolve_left ha).resolve_left hb with e|e
    · exact .inl (by rw [← e, h.twice])
    · exact .inr (by rw [← e, h.twice])
  have cross : len p b (s a) = len p a (s b) := by
    rw [← h.same, h.twice, len_comm]
  have orient {i j : Fin n} (hne : i ≠ j) (eq : len p i j = d)
      (which : i = a ∨ i = b) : d ∈ atRisk p s a b := by
    rcases which with rfl | rfl
    · rcases side hne eq r.aa r.ab with rfl | rfl <;> simp [← eq,atRisk]
    · rcases side hne eq r.ba r.bb with rfl | rfl <;> simp [← eq,atRisk,cross]
  obtain ⟨i,j,hne,eq⟩ := mem_marks.mp hm
  rcases hit hne eq with hi | hi | hj
  · exact orient hne eq (.inl hi)
  · exact orient hne eq (.inr hi)
  · exact orient hne.symm ((len_comm p j i).trans eq) hj
theorem fresh_le (h : Mirror p s) (r : Separate s a b) (hmax : p ∈ opt n) :
    (marks (exchanged p a b) \ marks p).card ≤ 3 := by
  calc
    _ ≤ (marks p \ marks (exchanged p a b)).card :=
      card_sdiff_le_card_sdiff_iff.mpr (optimal hmax _)
    _ ≤ (atRisk p s a b).card := card_le_card (lost h r)
    _ ≤ 3 := by
      unfold atRisk
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (card_insert_le _ _).trans (by simp)
theorem protected_le (h : Mirror p s) (r : Separate s a b) (hmax : p ∈ opt n)
    (K : Finset ℤ) (hk : K ⊆ marks (exchanged p a b)) :
    (marks (exchanged p a b) \ marks p).card ≤ (atRisk p s a b \ K).card := by
  apply (card_sdiff_le_card_sdiff_iff.mpr (optimal hmax _)).trans
  apply card_le_card
  intro d hd
  exact mem_sdiff.mpr ⟨lost h r hd, fun he => (mem_sdiff.mp hd).2 (hk he)⟩
def probe (p : Equiv.Perm (Fin n)) (a y i : Fin n) : ℤ :=
  ((a : ℤ) - i)^2 + ((y : ℤ) - p i)^2
theorem read_probe {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) :
    probe p a (p b) i ∈ marks (exchanged p a b) := by
  apply mem_marks.mpr
  refine ⟨a,i,hia.symm,?_⟩
  simp only [len,probe,exchanged,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hia hib]
theorem probe_bound (h : Mirror p s) (r : Separate s a b) (hmax : p ∈ opt n)
    (T : Finset (Fin n)) (ha : a ∉ T) (hb : b ∉ T) :
    (T.image (probe p a (p b)) \ marks p).card ≤ 3 := by
  refine le_trans (card_le_card ?_) (fresh_le h r hmax)
  intro d hd
  obtain ⟨hi0, ho⟩ := mem_sdiff.mp hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi0
  have hn (v : Fin n) (hv : v ∉ T) : i ≠ v := by rintro rfl; exact hv hi
  exact mem_sdiff.mpr ⟨read_probe (hn a ha) (hn b hb),ho⟩
theorem diagonal_probe (hp : p⁻¹ = p) (hmax : p ∈ opt n)
    {x y : Fin n} (hx : p x ≠ x) (hy : p y ≠ y) (hxy : x ≠ y)
    (T : Finset (Fin n)) (ha : x ∉ T) (hb : p y ∉ T) :
    (T.image (probe p x y) \ marks p).card ≤ 3 := by
  have h := diagonal hp
  have r : Separate p x (p y) :=
    ⟨hx, p.injective.ne hxy, by rw [h.twice]; exact hxy.symm,
      by rw [h.twice]; exact hy.symm⟩
  simpa only [h.twice] using probe_bound h r hmax T ha hb
theorem old_readings (hp : p⁻¹ = p) (hmax : p ∈ opt n)
    {x y : Fin n} (hx : p x ≠ x) (hy : p y ≠ y) (hxy : x ≠ y)
    (T : Finset (Fin n))
    (fixed : ∀ i ∈ T, p i = i)
    (above : ∀ i ∈ T, x < i ∧ y < i) :
    T.card ≤ ((T.image (probe p x y)) ∩ marks p).card + 3 := by
  have ha : x ∉ T := fun h => hx (fixed _ h)
  have hb : p y ∉ T := fun h => hy (p.injective (fixed _ h))
  have lim := diagonal_probe hp hmax hx hy hxy T ha hb
  have inj : Set.InjOn (probe p x y) (T : Set (Fin n)) := by
    have inc {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (lt : i < j) :
        probe p x y i < probe p x y j := by
      simp only [probe,fixed i hi,fixed j hj]
      have h1 := (above i hi).1
      have h2 := (above i hi).2
      have p1 : 0 < (j : ℤ) - i := by omega
      have p2 : 0 < (i : ℤ) + j - x - y := by omega
      nlinarith [mul_pos p1 p2]
    intro i hi j hj heq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((inc hi hj h).ne heq)
    · exact h
    · exact False.elim ((inc hj hi h).ne heq.symm)
  have hs := card_sdiff_add_card_inter (T.image (probe p x y)) (marks p)
  rw [card_image_iff.mpr inj] at hs
  omega
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n : ℕ} {p : Equiv.Perm (Fin n)}
def starts (p : Equiv.Perm (Fin n)) := univ.filter (fun i => i < p i)
def weakStarts (p : Equiv.Perm (Fin n)) := univ.filter (fun i => i ≤ p i)
def diagonalSet (n : ℕ) : Finset ℤ := (Ico 1 n).image (fun d : ℕ => 2 * (d : ℤ)^2)
def paint (p : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) : ℤ :=
  if ij.2 < ij.1 ∧ ij.2 < p ij.2 then len p ij.1 (p ij.2) else len p ij.1 ij.2
def slots (p : Equiv.Perm (Fin n)) :=
  (starts p ×ˢ weakStarts p) \ (starts p).image (fun i => (i,i))
theorem weak_card (hp : p⁻¹ = p) :
    (weakStarts p).card + (starts p).card = n := by
  have inv := (diagonal hp).twice
  have eq : (starts p).image p = univ \ weakStarts p := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have jlt : j < p j := (mem_filter.mp hj).2
      simp only [weakStarts,mem_sdiff,mem_filter,mem_univ,true_and,inv,not_le,jlt]
    · intro hi
      have ilt : p i < i := by simpa [weakStarts] using hi
      exact mem_image.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,by rw [inv]; exact ilt⟩,inv i⟩
  have sz := congrArg Finset.card eq
  rw [card_image_of_injective _ p.injective, card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at sz
  have tiny := card_le_univ (weakStarts p)
  rw [Fintype.card_fin] at tiny
  omega
theorem slots_card (hp : p⁻¹ = p) :
    (slots p).card = (starts p).card * (n - 1 - (starts p).card) := by
  have sub : (starts p).image (fun i => (i,i)) ⊆ starts p ×ˢ weakStarts p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,le_of_lt (mem_filter.mp hi).2⟩⟩
  have inj : Function.Injective (fun i : Fin n => (i,i)) := fun _ _ h => (Prod.mk.inj h).1
  unfold slots
  rw [card_sdiff_of_subset sub,card_image_of_injective _ inj,card_product]
  have h := weak_card hp
  rw [show n - 1 - (starts p).card = (weakStarts p).card - 1 by omega]
  rw [Nat.mul_sub,Nat.mul_one]
theorem length_diag {i j : Fin n} (hij : i ≠ j)
    (e : ((p i : ℤ) - p j)^2 = ((i : ℤ) - j)^2) :
    len p i j ∈ diagonalSet n := by
  apply mem_image.mpr
  unfold len
  rw [e]
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j.val - i.val,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [Nat.cast_sub (by omega : i.val ≤ j.val)]
    ring
  · refine ⟨i.val - j.val,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [Nat.cast_sub (by omega : j.val ≤ i.val)]
    ring
theorem slot_of_lt {i j : Fin n} (hi : i < p i) (hj : j ≤ p j) (hne : i ≠ j) :
    (i,j) ∈ slots p := by
  apply mem_sdiff.mpr
  refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩,
    mem_filter.mpr ⟨mem_univ _, hj⟩⟩,?_⟩
  intro bad
  obtain ⟨k,_,he⟩ := mem_image.mp bad
  exact hne ((Prod.mk.inj he).1.symm.trans (Prod.mk.inj he).2)
theorem cover (hp : p⁻¹ = p) :
    marks p ⊆ diagonalSet n ∪ (slots p).image (paint p) := by
  have inv := (diagonal hp).twice
  have same := (diagonal hp).same
  let C := diagonalSet n ∪ (slots p).image (paint p)
  have forward {i j : Fin n} (hi : i < p i) (hj : j ≤ p j) (hne : i ≠ j) :
      len p i j ∈ C := by
    apply mem_union_right
    by_cases h : j < i ∧ j < p j
    · refine mem_image.mpr ⟨(j,i),slot_of_lt h.2 hi.le hne.symm,?_⟩
      simpa [paint,not_lt_of_ge h.1.le] using len_comm p j i
    · exact mem_image.mpr ⟨(i,j),slot_of_lt hi hj hne,by simp [paint,h]⟩
  have opposite {i j : Fin n} (hi : i < p i) (hj : j < p j) :
      len p i (p j) ∈ C := by
    rcases lt_trichotomy i j with h | rfl | h
    · apply mem_union_right
      refine mem_image.mpr ⟨(j,i),slot_of_lt hj hi.le h.ne.symm,?_⟩
      have e := same j (p i)
      rw [inv,len_comm p (p j) i] at e
      simpa [paint,h,hi] using e.symm
    · exact mem_union_left _ (length_diag hi.ne (by rw [inv]; ring))
    · exact mem_union_right _ (mem_image.mpr
        ⟨(i,j),slot_of_lt hi hj.le h.ne.symm,by simp [paint,h,hj]⟩)
  have lower {i j : Fin n} (hi : i < p i) (hne : i ≠ j) : len p i j ∈ C := by
    rcases le_or_gt j (p j) with hj|hj
    · exact forward hi hj hne
    · have h := opposite hi (show p j < p (p j) by rwa [inv])
      rwa [inv] at h
  have moving {i j : Fin n} (hi : i ≠ p i) (hne : i ≠ j) : len p i j ∈ C := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact lower h hne
    · rw [← same]
      exact lower (by rwa [inv]) (p.injective.ne hne)
  intro d hd
  obtain ⟨i,j,hne,rfl⟩ := mem_marks.mp hd
  by_cases hi : i = p i
  · by_cases hj : j = p j
    · exact mem_union_left _ (length_diag hne (by rw [← hi,← hj]))
    · rw [len_comm]
      exact moving hj hne.symm
  · exact moving hi hne
theorem diagonal_bound (hp : p⁻¹ = p) :
    numD n p ≤ n - 1 + (starts p).card * (n - 1 - (starts p).card) := by
  rw [← score, ← slots_card hp]
  apply le_trans (card_le_card (cover hp))
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add _ card_image_le
  exact card_image_le.trans (by rw [Nat.card_Ico])
def moving (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter (fun i => p i ≠ i)
theorem moving_card (hp : p⁻¹ = p) : (moving p).card = 2 * (starts p).card := by
  have inv := (diagonal hp).twice
  have eq : moving p = starts p ∪ (starts p).image p := by
    ext i
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (mem_filter.mp hi).2 with h|h
      · exact mem_union_right _ (mem_image.mpr ⟨p i,mem_filter.mpr
          ⟨mem_univ _, by rw [inv]; exact h⟩, inv i⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · intro hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp h).2.ne.symm
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        rw [inv]
        exact (mem_filter.mp hj).2.ne
  have dis : Disjoint (starts p) ((starts p).image p) := by
    apply disjoint_left.mpr
    intro i hi him
    obtain ⟨j,hj,rfl⟩ := mem_image.mp him
    have t : p j < p (p j) := (mem_filter.mp hi).2
    rw [inv] at t
    exact lt_asymm t (mem_filter.mp hj).2
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ p.injective,two_mul]
end RookProof
namespace RookProof
open Finset OMA.S_oeis_a320574
variable {n k w : ℕ}
def flip (h : 2*k < n) (i : Fin n) : Fin n :=
  if i.val ≤ 2*k then ⟨2*k-i.val, by omega⟩ else i
theorem flip_twice (h : 2*k < n) : Function.Involutive (flip h) := by
  intro i
  by_cases hi : i.val ≤ 2*k
  · apply Fin.ext
    simp [flip,hi]
    omega
  · simp [flip,hi]
def firstBlock (h : 2*k < n) : Equiv.Perm (Fin n) :=
  ⟨flip h, flip h, flip_twice h, flip_twice h⟩
def entry (w : ℕ) (r : Fin (k+1) × Fin (n-(w+k))) : ℤ :=
  2 * ((r.1 : ℤ)^2 + ((r.2 : ℤ) + w)^2)
theorem entry_inj (hs : k^2 < 2*w+1) :
    Function.Injective (entry (n := n) (k := k) w) := by
  have bound (i : Fin (k+1)) : (i : ℤ)^2 < 2*(w : ℤ)+1 := by
    have hle : i.val^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hle.trans_lt hs
  have inc (i a : Fin (k+1)) (j b : Fin (n-(w+k))) (hj : j < b) :
      entry (n := n) (k := k) w (i,j) < entry (n := n) (k := k) w (a,b) := by
    have h : (j : ℤ) + w + 1 ≤ (b : ℤ) + w := by omega
    have hn : 0 ≤ (j : ℤ) + w + 1 := by omega
    have hz := pow_le_pow_left₀ hn h 2
    simp only [entry]
    nlinarith [bound i, sq_nonneg (a : ℤ)]
  rintro ⟨i,j⟩ ⟨a,b⟩ he
  rcases lt_trichotomy j b with hj|rfl|hj
  · exact False.elim ((inc i a j b hj).ne he)
  · simp only [entry] at he
    have h : (i : ℤ) = (a : ℤ) := by nlinarith
    simp only [Prod.mk.injEq, and_true]
    omega
  · exact False.elim ((inc a i b j hj).ne he.symm)
theorem entry_mem (h : 2*k < n) (hw : k < w)
    (r : Fin (k+1) × Fin (n-(w+k))) :
    entry (n := n) (k := k) w r ∈ marks (firstBlock h) := by
  let i : Fin n := ⟨r.1.val+k, by omega⟩
  let j : Fin n := ⟨r.2.val+w+k, by omega⟩
  have il : i.val ≤ 2*k := by dsimp [i]; omega
  have jl : ¬ j.val ≤ 2*k := by dsimp [j]; omega
  refine mem_marks.mpr ⟨i,j,by omega,?_⟩
  have ei : (firstBlock h i : ℤ) = (k : ℤ) - r.1 := by
    change ((flip h i).val : ℤ) = _
    rw [flip,if_pos il]
    simp only [i]
    omega
  have ej : (firstBlock h j : ℤ) = (j : ℤ) := by
    change ((flip h j).val : ℤ) = _
    rw [flip,if_neg jl]
  rw [len,ei,ej]
  simp only [i,j,entry,Nat.cast_add]
  ring
theorem lower (h : 2*k < n) (hw : k < w) (hs : k^2 < 2*w+1) :
    (k+1) * (n-(w+k)) ≤ maxD n := by
  let f := entry (n := n) (k := k) w
  have sub : univ.image f ⊆ marks (firstBlock h) := by
    intro d hd
    obtain ⟨r,_,rfl⟩ := mem_image.mp hd
    exact entry_mem h hw r
  have le := card_le_card sub
  rw [card_image_of_injective _ (entry_inj hs), card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,score] at le
  exact le.trans (le_sup (f := numD n) (mem_univ _))
theorem few_cycles {p : Equiv.Perm (Fin n)} {a : ℕ}
    (hp : p⁻¹ = p) (ha : 2*a ≤ n-1) (hm : (moving p).card ≤ 2*a) :
    numD n p + a^2 ≤ (a+1)*(n-1) := by
  have bound := diagonal_bound hp
  rw [moving_card hp] at hm
  have ht : (starts p).card ≤ a := by omega
  have h1 : (starts p).card ≤ n - 1 := by omega
  have h2 : (starts p).card + a ≤ n - 1 := by omega
  rw [Nat.mul_sub] at bound
  have hn := Nat.mul_le_mul_left (starts p).card h1
  have hmul := Nat.mul_le_mul_left (a - (starts p).card) h2
  simp only [Nat.sub_mul] at hmul
  have r1 := Nat.mul_le_mul_right ((starts p).card + a) ht
  have r2 := Nat.mul_le_mul_right (n-1) ht
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, pow_two, Nat.mul_comm a (starts p).card] at hmul r1 ⊢
  omega
theorem many_moving {p : Equiv.Perm (Fin n)} (hn : 1182 ≤ n)
    (hp : p⁻¹ = p) (ho : p ∈ opt n) : 38 ≤ (moving p).card := by
  have lb := lower (n := n) (k := 27) (w := 365) (by omega) (by decide) (by decide)
  have parity := moving_card hp
  by_contra! h
  have bad := few_cycles (a := 18) hp (by omega) (by omega)
  rw [(mem_filter.mp ho).2] at bad
  norm_num at lb bad
  omega
end RookProof
namespace RookProof
open Finset OMA.S_oeis_a320574
variable {n : ℕ} {p s : Equiv.Perm (Fin n)}
def triangle (n : ℕ) := univ.filter (fun e : Fin n × Fin n => e.1 < e.2)
theorem price_orbits (h : Mirror p s)
    (P : Fin n → Fin n → ℕ) (c : ℤ → ℕ)
    (low : ∀ i j, i < j → c (len p i j) ≤ 2 * P i j)
    (single : ∀ i j, i < j → (s i = i ∧ s j = j ∨ s i = j ∧ s j = i) →
      c (len p i j) ≤ P i j) :
    ∑ d ∈ marks p, c d ≤ ∑ e ∈ triangle n, P e.1 e.2 := by
  let f := fun e : Fin n × Fin n => len p e.1 e.2
  let pay := fun e : Fin n × Fin n => P e.1 e.2
  have map : ∀ e ∈ triangle n, f e ∈ marks p :=
    fun e he => mem_image.mpr ⟨e,he,rfl⟩
  change _ ≤ ∑ e ∈ triangle n, pay e
  rw [← sum_fiberwise_of_maps_to map pay]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hd
  have hij : i < j := (mem_filter.mp he).2
  let E := (triangle n).filter (fun e => f e = len p i j)
  have hi : (i,j) ∈ E := mem_filter.mpr ⟨he,rfl⟩
  change c (len p i j) ≤ ∑ e ∈ E, pay e
  by_cases one : s i = i ∧ s j = j ∨ s i = j ∧ s j = i
  · exact (single i j hij one).trans (single_le_sum (f := pay) (fun e _ => Nat.zero_le _) hi)
  have pair (u v : Fin n) (hu : u < v) (hv : len p u v = len p i j)
      (hne : (i,j) ≠ (u,v)) : c (len p i j) ≤ ∑ e ∈ E, pay e := by
    have hu' : (u,v) ∈ E := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,hv⟩
    have sub : {(i,j),(u,v)} ⊆ E := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hu'⟩
    have budget := sum_le_sum_of_subset (f := pay) sub
    rw [sum_insert (by simpa using hne),sum_singleton] at budget
    change P i j + P u v ≤ _ at budget
    have a := low i j hij
    have b := low u v hu
    rw [hv] at b
    omega
  rcases lt_or_gt_of_ne (s.injective.ne hij.ne) with hlt|hgt
  · exact pair _ _ hlt (h.same i j) (by
      intro heq
      obtain ⟨e,g⟩ := Prod.mk.inj heq
      exact one (.inl ⟨e.symm,g.symm⟩))
  · exact pair _ _ hgt ((len_comm _ _ _).trans (h.same i j)) (by
      intro heq
      obtain ⟨e,g⟩ := Prod.mk.inj heq
      exact one (.inr ⟨g.symm,e.symm⟩))
theorem triangle_twice (A : Fin n → Fin n → ℕ)
    (symm : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0) :
    2 * (∑ e ∈ triangle n, A e.1 e.2) = ∑ e : Fin n × Fin n, A e.1 e.2 := by
  unfold triangle
  rw [sum_filter,two_mul]
  let F := fun e : Fin n × Fin n => if e.1 < e.2 then A e.1 e.2 else 0
  let swap := Equiv.prodComm (Fin n) (Fin n)
  change (∑ e, F e) + (∑ e, F e) = _
  conv_lhs => rhs; rw [← swap.sum_comp F]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  change (if i < j then A i j else 0) + (if j < i then A j i else 0) = A i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,not_lt_of_ge h.le]
  · simp [diag]
  · simp [h,not_lt_of_ge h.le,symm j i]
theorem triangle_cost (p : Equiv.Perm (Fin n)) (W : Fin n → Fin n → ℕ)
    (symm : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0) :
    ∑ e ∈ triangle n, (W e.1 e.2 + W (p e.1) (p e.2)) =
      ∑ e : Fin n × Fin n, W e.1 e.2 := by
  rw [sum_add_distrib]
  have h1 := triangle_twice W symm diag
  have h2 := triangle_twice (fun i j => W (p i) (p j))
    (fun i j => symm _ _) (fun i => diag _)
  have h3 : (∑ e : Fin n × Fin n, W (p e.1) (p e.2)) = ∑ e : Fin n × Fin n, W e.1 e.2 :=
    (Equiv.prodCongr p p).sum_comp (fun e => W e.1 e.2)
  omega
def leg (i j : Fin n) : ℕ := (i.val - j.val) + (j.val - i.val)
theorem leg_symm (i j : Fin n) : leg i j = leg j i := Nat.add_comm _ _
theorem leg_diag (i : Fin n) : leg i i = 0 := by simp [leg]
theorem leg_mem {i j : Fin n} (h : i ≠ j) : leg i j ∈ Ico 1 n := by
  rw [mem_Ico]
  unfold leg
  omega
theorem leg_sq (i j : Fin n) : ((i : ℤ) - j)^2 = ((leg i j : ℕ) : ℤ)^2 := by
  unfold leg
  rcases le_total i.val j.val with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
theorem norm_legs (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    len p i j = ↑(leg i j ^ 2 + leg (p i) (p j) ^ 2) := by
  rw [len,leg_sq,leg_sq,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
def axisBudget (n : ℕ) (w : ℕ → ℕ) := ∑ e : Fin n × Fin n, w (leg e.1 e.2)
def oppositeBudget (n : ℕ) (w : ℕ → ℕ) :=
  ∑ e : Fin n × Fin n, if e.1.rev = e.2 then w (leg e.1 e.2) else 0
theorem diagonal_price (hp : p⁻¹ = p) (w : ℕ → ℕ) (hw : w 0 = 0) (c : ℤ → ℕ)
    (hc : ∀ g ∈ Ico 1 n, ∀ d ∈ Ico 1 n,
      c (↑(g^2 + d^2)) ≤ (if g = d then 1 else 2) * (w g + w d)) :
    ∑ q ∈ marks p, c q ≤ axisBudget n w := by
  let W := fun i j : Fin n => w (leg i j)
  have hW := triangle_cost p W (fun i j => congrArg w (leg_symm i j))
    (fun i => by simp [W,leg_diag,hw])
  change _ ≤ ∑ e : Fin n × Fin n, W e.1 e.2
  rw [← hW]
  apply price_orbits (diagonal hp) (fun i j => W i j + W (p i) (p j)) c
  · intro i j hij
    rw [norm_legs]
    apply le_trans (hc _ (leg_mem hij.ne) _ (leg_mem (p.injective.ne hij.ne)))
    apply Nat.mul_le_mul_right
    split <;> decide
  · intro i j hij one
    have e : leg (p i) (p j) = leg i j := by
      rcases one with ⟨a,b⟩|⟨a,b⟩
      · rw [a,b]
      · rw [a,b,leg_symm]
    rw [norm_legs]
    simpa only [W,e,if_true,one_mul] using
      hc _ (leg_mem hij.ne) _ (leg_mem (p.injective.ne hij.ne))
theorem turn_price (hp : Fin.revPerm * p * Fin.revPerm = p)
    (w : ℕ → ℕ) (hw : w 0 = 0) (c : ℤ → ℕ)
    (hc : ∀ g ∈ Ico 1 n, ∀ d ∈ Ico 1 n,
      c (↑(g^2 + d^2)) ≤ 2 * (w g + w d)) :
    ∑ q ∈ marks p, c q ≤ axisBudget n w + oppositeBudget n w := by
  let W := fun i j : Fin n => w (leg i j) + if i.rev = j then w (leg i j) else 0
  have hs : ∀ i j, W i j = W j i := by
    intro i j
    have e : i.rev = j ↔ j.rev = i :=
      ⟨fun hh => by rw [← hh,Fin.rev_rev],fun hh => by rw [← hh,Fin.rev_rev]⟩
    simp only [W,leg_symm i j,e]
  have hW := triangle_cost p W hs (fun i => by simp [W,leg_diag,hw])
  unfold axisBudget oppositeBudget
  rw [← sum_add_distrib, ← hW]
  apply price_orbits (halfturn hp) (fun i j => W i j + W (p i) (p j)) c
  · intro i j hij
    rw [norm_legs]
    apply le_trans (hc _ (leg_mem hij.ne) _ (leg_mem (p.injective.ne hij.ne)))
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · intro i j hij one
    simp only [Fin.revPerm_apply] at one
    have he : i.rev = j := by
      rcases one with ⟨hi,hj⟩ | h
      · have a := congrArg Fin.val hi
        have b := congrArg Fin.val hj
        simp only [Fin.val_rev] at a b
        omega
      · exact h.1
    have pe : (p i).rev = p j := by
      have e := DFunLike.congr_fun hp j
      simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply] at e
      rw [← he,Fin.rev_rev] at e
      rwa [← he]
    rw [norm_legs]
    apply le_trans (hc _ (leg_mem hij.ne) _ (leg_mem (p.injective.ne hij.ne)))
    simp only [W,he,pe,if_true]
    omega
theorem fee_balance (c : ℤ → ℕ) (C B : ℕ)
    (hc : ∑ q ∈ marks p, c q ≤ B)
    (D : Finset ℤ) (covers : marks p ⊆ D) :
    C * numD n p + ∑ q ∈ marks p, (c q - C) ≤ B + ∑ q ∈ D, (C - c q) := by
  have split : (∑ _ ∈ marks p, C) = (marks p).card * C := by simp
  have e : (∑ _ ∈ marks p, C) + ∑ q ∈ marks p, (c q - C) =
      (∑ q ∈ marks p, c q) + ∑ q ∈ marks p, (C - c q) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    omega
  rw [← score,Nat.mul_comm,← split,e]
  exact Nat.add_le_add hc (sum_le_sum_of_subset covers)
def norms (n : ℕ) : Finset ℤ :=
  (Ico 1 n ×ˢ Ico 1 n).image (fun gd => ↑(gd.1^2 + gd.2^2 : ℕ))
theorem marks_norms (p : Equiv.Perm (Fin n)) : marks p ⊆ norms n := by
  intro q hq
  obtain ⟨i,j,hij,rfl⟩ := mem_marks.mp hq
  exact mem_image.mpr ⟨(leg i j,leg (p i) (p j)),
    mem_product.mpr ⟨leg_mem hij,leg_mem (p.injective.ne hij)⟩,(norm_legs p i j).symm⟩
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
def unit (n : ℕ) := 12*n^2
def weight (n g : ℕ) := min (6*n^2) (10*g^2-n^2)
def allowance (n : ℕ) (turn : Bool) (g d : ℕ) :=
  (if turn || g != d then 2 else 1) * (weight n g + weight n d)
def bill (n : ℕ) (turn : Bool) :=
  axisBudget n (weight n) + if turn then oppositeBudget n (weight n) else 0
variable {n : ℕ} {p : Equiv.Perm (Fin n)}
theorem mark_index {q : ℤ} (hq : q ∈ marks p) :
    0 ≤ q ∧ q.toNat < 2*n^2 := by
  obtain ⟨i,j,hne,rfl⟩ := mem_marks.mp hq
  have hx := (mem_Ico.mp (leg_mem hne)).2
  have hy := (mem_Ico.mp (leg_mem (p.injective.ne hne))).2
  rw [norm_legs]
  refine ⟨by positivity,?_⟩
  rw [Int.toNat_natCast]
  nlinarith
end RookProof
namespace RookProof.Stream
open OMA.S_oeis_a320574 Finset
variable {n g d u v k j : ℕ} {turn : Bool} {s : ℕ × ℕ}
def rate (n : ℕ) (turn : Bool) (q : ℕ) :=
  ((Ico 1 n ×ˢ Ico 1 n).filter (fun e => e.1^2+e.2^2=q)).sup
    (fun e => unit n - allowance n turn e.1 e.2)
def charge (n : ℕ) (turn : Bool) (q : ℤ) := unit n - rate n turn q.toNat
theorem charge_le (hg : g ∈ Ico 1 n) (hd : d ∈ Ico 1 n) :
    charge n turn (↑(g^2+d^2 : ℕ)) ≤ allowance n turn g d := by
  have le : unit n - allowance n turn g d ≤ rate n turn (g^2+d^2) :=
    le_sup (f := fun e : ℕ × ℕ => unit n - allowance n turn e.1 e.2) (b := (g,d))
      (mem_filter.mpr ⟨mem_product.mpr ⟨hg,hd⟩, rfl⟩)
  rw [charge,Int.toNat_natCast]
  omega
theorem rate_order (n : ℕ) (t : Bool) (ord : d ≤ g) (big : g ≤ u)
    (eq : g^2+d^2=u^2+v^2) :
    unit n - allowance n t u v ≤ unit n - allowance n t g d := by
  have gu : g^2 ≤ u^2 := Nat.pow_le_pow_left big 2
  have dg : d^2 ≤ g^2 := Nat.pow_le_pow_left ord 2
  by_cases same : u=v
  · subst v
    have h : d = u := by nlinarith
    have h' : g = u := by omega
    rw [h,h']
  have w : weight n g + weight n d ≤ weight n u + weight n v ∨ 6*n^2 ≤ weight n u := by
    unfold weight
    omega
  have low : allowance n t g d ≤ 2*(weight n g + weight n d) := by
    unfold allowance
    split <;> omega
  simp only [allowance, show (u != v) = true from bne_iff_ne.mpr same, Bool.or_true,
    if_true,unit] at low ⊢
  omega
def visit (n : ℕ) (t : Bool) (g d : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let q := g*g+d*d
  if s.1.testBit q then s
  else (s.1 ||| (1 <<< q), s.2 + (unit n - allowance n t g d))
def scan (n : ℕ) (t : Bool) (g : ℕ) (s : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | j+1 => visit n t g (j+1) (scan n t g s j)
def ledger (n : ℕ) (t : Bool) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => scan n t (i+1) (ledger n t i) (i+1)
def paid (n : ℕ) (t : Bool) (s : ℕ × ℕ) : Prop :=
  (∑ q ∈ range (2*n^2) with s.1.testBit q, rate n t q) ≤ s.2
def seen (s : ℕ × ℕ) (g : ℕ) : Prop :=
  ∀ u v : ℕ, 1 ≤ u → u < g → 1 ≤ v → v < g → s.1.testBit (u^2+v^2) = true
theorem new_rate (hs : seen s g) (ord : d ≤ g)
    (fresh : s.1.testBit (g^2+d^2) ≠ true) :
    rate n turn (g^2+d^2) ≤ unit n - allowance n turn g d := by
  unfold rate
  apply Finset.sup_le
  rintro ⟨u,v⟩ he
  simp only [mem_filter,mem_product,mem_Ico] at he
  rcases he with ⟨⟨⟨pu,_⟩,⟨pv,_⟩⟩,eq⟩
  by_cases a : g ≤ u
  · exact rate_order n turn ord a eq.symm
  have b : g ≤ v := by
    by_contra! bv
    apply fresh
    rw [← eq]
    exact hs u v pu (by omega) pv bv
  have swap : allowance n turn u v = allowance n turn v u := by
    have ne : u ≠ v := by omega
    simp [allowance,ne,Ne.symm ne, Nat.add_comm]
  rw [swap]
  exact rate_order n turn ord b (by rw [← eq, Nat.add_comm])
theorem one_paid (h : paid n turn s) (hs : seen s g) (ord : d ≤ g) :
    paid n turn (visit n turn g d s) := by
  simp only [visit,← sq]
  split
  · exact h
  next fresh =>
    let q := g^2+d^2
    have bound := new_rate (n := n) (turn := turn) hs ord fresh
    let A := (range (2*n^2)).filter (fun i => s.1.testBit i)
    have sub : (range (2*n^2)).filter (fun i =>
        (s.1 ||| (1 <<< q)).testBit i) ⊆ insert q A := by
      intro i hi
      simp only [mem_filter,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq] at hi
      rcases hi.2 with old|heq
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hi.1,old⟩)
      · exact heq ▸ mem_insert_self q A
    apply le_trans (sum_le_sum_of_subset sub)
    rw [sum_insert (by exact fun hz => fresh (mem_filter.mp hz).2)]
    unfold paid at h
    exact (Nat.add_le_add bound h).trans_eq (Nat.add_comm _ _)
theorem record_bit (n : ℕ) (t : Bool) (q : ℕ) :
    (visit n t g d s).1.testBit q = true ↔
      s.1.testBit q = true ∨ g^2+d^2 = q := by
  simp only [visit,← sq]
  split
  next h =>
    exact ⟨Or.inl,fun a => a.elim id (fun e => e ▸ h)⟩
  · simp [Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow]
theorem scan_paid (h : paid n turn s) (hs : seen s g) (hj : j ≤ g) :
    let a := scan n turn g s j
    paid n turn a ∧ seen a g ∧
      ∀ e, 1 ≤ e → e ≤ j → a.1.testBit (g^2+e^2) = true := by
  induction j with
  | zero =>
    simp only [scan]
    exact ⟨h, hs, fun _ e he => by omega⟩
  | succ j ih =>
    obtain ⟨hb,hb',hc⟩ := ih (by omega)
    rw [scan]
    refine ⟨one_paid hb hb' hj, ?_, ?_⟩
    · intro u v h1 h2 h3 h4
      exact (record_bit n turn _).mpr (Or.inl (hb' u v h1 h2 h3 h4))
    · intro e h1 h2
      apply (record_bit n turn _).mpr
      rcases le_or_gt e j with le|gt
      · exact Or.inl (hc _ h1 le)
      · right
        rw [show e = j+1 by omega]
theorem ledger_paid (n : ℕ) (t : Bool) (k : ℕ) :
    paid n t (ledger n t k) ∧ seen (ledger n t k) (k+1) := by
  induction k with
  | zero =>
    refine ⟨by simp [paid,ledger], ?_⟩
    intro u v h1 h2
    omega
  | succ k ih =>
    rw [ledger]
    obtain ⟨h,h',h''⟩ := scan_paid ih.1 ih.2 (le_refl _)
    refine ⟨h, ?_⟩
    intro u v h1 h2 h3 h4
    by_cases a : u = k+1
    · rw [a]
      exact h'' v h3 (by omega)
    by_cases b : v = k+1
    · rw [b,Nat.add_comm (u^2)]
      exact h'' u h1 (by omega)
    exact h' u v h1 (by omega) h3 (by omega)
theorem total_deficit (p : Equiv.Perm (Fin n)) (t : Bool) :
    ∑ q ∈ marks p, (unit n - charge n t q) ≤ (ledger n t (n-1)).2 := by
  obtain ⟨h,seenAll⟩ := ledger_paid n t (n-1)
  have sub : (marks p).image Int.toNat ⊆
      (range (2*n^2)).filter (fun i => (ledger n t (n-1)).1.testBit i) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (mark_index hq).2,?_⟩
    obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp (marks_norms p hq)
    simp only [mem_product,mem_Ico] at he
    rw [Int.toNat_natCast]
    exact seenAll u v he.1.1 (by omega) he.2.1 (by omega)
  have inj : Set.InjOn Int.toNat (marks p : Set ℤ) := by
    intro i hi j hj eq
    have g := (mark_index (p := p) hi).1
    have f := (mark_index (p := p) hj).1
    omega
  apply le_trans _ (le_trans (sum_le_sum_of_subset sub) h)
  rw [sum_image inj]
  apply sum_le_sum
  intro q _
  unfold charge
  omega
def clears (n S : ℕ) (t : Bool) :=
  bill n t + (ledger n t (n-1)).2 < unit n * S
theorem impossible {S : ℕ} {p : Equiv.Perm (Fin n)} (hs : S ≤ maxD n)
    (ok : clears n S turn) (ho : p ∈ opt n)
    (fee : ∑ q ∈ marks p, charge n turn q ≤ bill n turn) : False := by
  have h := fee_balance (charge n turn) (unit n) (bill n turn)
    fee (marks p) (Subset.refl _)
  rw [(mem_filter.mp ho).2] at h
  have g := total_deficit p turn
  have l := Nat.mul_le_mul_left (unit n) hs
  unfold clears at ok
  omega
theorem no_turn {S : ℕ} {p : Equiv.Perm (Fin n)} (hs : S ≤ maxD n)
    (ok : clears n S true) (ho : p ∈ opt n)
    (hp : Fin.revPerm * p * Fin.revPerm = p) : False := by
  apply impossible hs ok ho
  apply turn_price hp (weight n) (by simp [weight]) (charge n true)
  intro g hg d hd
  exact charge_le hg hd
end RookProof.Stream
namespace RookProof.Stream
open Finset OMA.S_oeis_a320574
variable {n : ℕ}
def delta (i j : ℕ) := i-j+(j-i)
theorem reflect_sum (w : ℕ → ℕ) (hw : w 0 = 0) (m : ℕ) :
    ∑ i ∈ range m, w (delta m i) = ∑ j ∈ range (m+1), w j := by
  rw [← sum_range_reflect w (m+1),sum_range_succ (fun j => w (m+1-1-j)) m]
  simp only [Nat.add_sub_cancel,Nat.sub_self,hw,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [delta,Nat.sub_eq_zero_of_le (mem_range.mp hi).le,add_zero]
theorem budget_formula (n : ℕ) (w : ℕ → ℕ) (hw : w 0 = 0) :
    axisBudget n w = 2 * (∑ i ∈ range n, (n-i)*w i) := by
  unfold axisBudget
  rw [Fintype.sum_prod_type]
  change ∑ i : Fin n, ∑ j : Fin n, w (delta i.val j.val) = _
  trans ∑ i ∈ range n, ∑ j ∈ range n, w (delta i j)
  · rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, w (delta i j))]
    exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => w (delta i j)) n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ (fun j => w (delta _ j)) n]
    rw [sum_add_distrib,ih,show delta n n = 0 by simp [delta],hw,add_zero]
    have eq : ∑ i ∈ range n, w (delta i n) = ∑ i ∈ range n, w (delta n i) := by
      exact sum_congr rfl fun i _ => congrArg w (Nat.add_comm _ _)
    rw [eq,reflect_sum w hw]
    have grow : (∑ i ∈ range (n+1), (n+1-i)*w i) =
        (∑ i ∈ range n, (n-i)*w i) + ∑ i ∈ range (n+1), w i := by
      rw [sum_range_succ,sum_range_succ w,← add_assoc,← sum_add_distrib]
      congr 1
      · refine sum_congr rfl ?_
        intro i hi
        rw [Nat.sub_add_comm (mem_range.mp hi).le, Nat.add_mul,one_mul]
      · simp
    rw [grow]
    ring
theorem opposite_formula (n : ℕ) (w : ℕ → ℕ) :
    oppositeBudget n w = ∑ i ∈ range n, w (delta i (n-1-i)) := by
  unfold oppositeBudget
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq,mem_univ,if_true]
  rw [← Fin.sum_univ_eq_sum_range (fun i => w (delta i (n-1-i)))]
  apply sum_congr rfl
  intro i _
  simp only [leg,delta,Fin.val_rev]
  congr 1
  omega
def cost (n : ℕ) (turn : Bool) :=
  2 * (∑ i ∈ range n, (n-i)*weight n i) +
    if turn then (∑ i ∈ range n, weight n (delta i (n-1-i))) else 0
def quick (n S : ℕ) (turn : Bool) : Prop :=
  cost n turn + (ledger n turn (n-1)).2 < unit n * S
instance (n S : ℕ) (turn : Bool) : Decidable (quick n S turn) := by
  unfold quick
  infer_instance
theorem quick_clears {S : ℕ} {t : Bool} (h : quick n S t) : clears n S t := by
  unfold clears
  rw [bill,budget_formula n (weight n) (by simp [weight]),opposite_formula]
  exact h
end RookProof.Stream
namespace RookProof.Quick
open Finset OMA.S_oeis_a320574
def slot (p i : ℕ) := Nat.land (Nat.shiftRight p (Nat.mul 10 i)) 1023
def dist (p i j : ℕ) :=
  let x := slot p i
  let y := slot p j
  let d := Nat.add (Nat.sub x y) (Nat.sub y x)
  Nat.add (Nat.mul (Nat.sub i j) (Nat.sub i j)) (Nat.mul d d)
def relabel (q : ℕ) :=
  let lut : ℕ := 0xfbd000f0003b03a000e40038dc0000db5000d33000c80031030000bee02db0000000002baa9000a000279a50009000238a10000200007de00074001c01b0006990185c00005800005540004d20110100003c000e34000000c00b289000200007185000103002040
  Nat.add (Nat.mul 63 (Nat.div q 144)) (Nat.land (Nat.shiftRight lut (Nat.mul 6 (Nat.mod q 144))) 63)
def bits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.lor (bits f i) (f i)
def cols (p : ℕ) := bits (fun i => Nat.shiftLeft 1 (slot p i))
def rows (p : ℕ) := bits (fun i => bits (fun j => Nat.shiftLeft 1 (relabel (dist p i j))) i)
def stripe : ℕ → ℕ
  | 0 => 1
  | i+1 => stripe i ||| (stripe i <<< (16 <<< i))
def tally (x m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally x m i + (((x >>> i) &&& m) % 65535)
def trial (n p : ℕ) :=
  if cols p n == (1 <<< n) - 1 then tally (rows p n) (stripe 15) 16 else 0
variable {n p t i j : ℕ}
theorem bits_mem {f : ℕ → ℕ} (h : (bits f i).testBit j = true) :
    ∃ a < i, (f a).testBit j = true := by
  induction i with
  | zero => simp [bits] at h
  | succ i ih =>
    rw [bits] at h
    change ((bits f i) ||| f i).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨a,ha,he⟩ := ih h
      exact ⟨a,by omega,he⟩
    · exact ⟨i,Nat.lt_succ_self _,h⟩
theorem decode (h : cols p n == (1 <<< n) - 1) :
    ∃ b : Equiv.Perm (Fin n), ∀ i, (b i).val = slot p i.val := by
  have surj (x : Fin n) : ∃ i : Fin n, slot p i.val = x.val := by
    have hit : (cols p n).testBit x.val = true := by
      rw [eq_of_beq h, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact x.isLt
    obtain ⟨a,ha,he⟩ := bits_mem hit
    change (1 <<< slot p a).testBit x.val = true at he
    simp only [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at he
    exact ⟨⟨a,ha⟩,he⟩
  choose f hf using surj
  have inj : Function.Injective f := fun i j he =>
    Fin.ext ((hf i).symm.trans ((congrArg (fun a : Fin n => slot p a.val) he).trans (hf j)))
  let g := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨g.symm, fun i => ?_⟩
  have hi : slot p (g (g.symm i)).val = (g.symm i).val := hf _
  rw [g.apply_symm_apply] at hi
  exact hi.symm
variable {b : Equiv.Perm (Fin n)}
theorem mark (hb : ∀ i, (b i).val = slot p i.val) (hi : i < n) (hj : j < i) :
    (dist p i j : ℤ) ∈ marks b := by
  refine mem_marks.mpr ⟨⟨i,hi⟩, ⟨j,hj.trans hi⟩, ne_of_gt hj, ?_⟩
  simp only [len, hb]
  let d := (slot p i - slot p j) + (slot p j - slot p i)
  change _ = ((↑((i-j)*(i-j) + d*d)) : ℤ)
  simp only [d, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj.le]
  rcases le_total (slot p i) (slot p j) with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
theorem rows_mem (hb : ∀ i, (b i).val = slot p i.val)
    (h : (rows p n).testBit t = true) :
    t ∈ (marks b).image (fun a => relabel a.toNat) := by
  obtain ⟨i,hi,hit⟩ := bits_mem h
  obtain ⟨j,hj,he⟩ := bits_mem hit
  change (1 <<< relabel (dist p i j)).testBit t = true at he
  simp only [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at he
  exact mem_image.mpr ⟨_,mark hb hi hj, by simpa only [Int.toNat_natCast] using he⟩
theorem striped (h : (stripe i).testBit j = true) : j % 16 = 0 := by
  induction i generalizing j with
  | zero =>
    rw [stripe, ← (pow_zero (2 : ℕ)), Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h ▸ rfl
  | succ i ih =>
    simp only [stripe, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h₁,h₂⟩
    · exact ih h
    · specialize ih h₂
      rw [Nat.shiftLeft_eq] at ih h₁
      omega
theorem rem_le (x : ℕ) (h : ∀ j, x.testBit j = true → j % 16 = 0) :
    x % 65535 ≤ x.bitIndices.toFinset.card := by
  have hs : ∑ j ∈ x.bitIndices.toFinset, 2 ^ j ≡
      ∑ _j ∈ x.bitIndices.toFinset, 1 [MOD 65535] := by
    refine Nat.ModEq.sum (fun j hj => ?_)
    have hd := h j (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj))
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero hd
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow k (show 2 ^ 16 ≡ 1 [MOD 65535] by decide))
  rw [sum_toFinset_bitIndices_two_pow, sum_const, smul_eq_mul, mul_one] at hs
  rw [show x % 65535 = _ from hs]
  exact Nat.mod_le _ _
theorem lane_le (x : ℕ) (hi : i < 16) :
    ((x >>> i) &&& stripe t) % 65535 ≤
      (x.bitIndices.toFinset.filter fun j => j % 16 = i).card := by
  apply (rem_le _ (by
    intro j hj
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact striped hj.2)).trans
  refine card_le_card_of_injOn (fun j => i+j) ?_ (fun _ _ _ _ he => Nat.add_left_cancel he)
  intro j hj
  have hb := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj)
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hb
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hb.1), ?_⟩
  change (i+j) % 16 = i
  have := striped hb.2
  omega
theorem tally_le (x t : ℕ) : tally x (stripe t) 16 ≤ x.bitIndices.toFinset.card := by
  have hs (a : ℕ) : tally x (stripe t) a =
      ∑ i ∈ range a, ((x >>> i) &&& stripe t) % 65535 := by
    induction a with
    | zero => simp [tally]
    | succ a ih => rw [tally,ih,sum_range_succ]
  rw [hs]
  apply (sum_le_sum (s := range 16) (fun i hi => lane_le (t := t) x (mem_range.mp hi))).trans
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_le_card (filter_subset _ _)
theorem cert {n k : ℕ} (p : ℕ) (h : trial n p = k) : k ≤ maxD n := by
  rw [← h, trial]
  split
  next hv =>
    obtain ⟨b,hb⟩ := decode hv
    have hs : (rows p n).bitIndices.toFinset ⊆ (marks b).image (fun a => relabel a.toNat) :=
      fun _ hi => rows_mem hb (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))
    apply (tally_le _ _).trans
    apply (card_le_card hs).trans
    apply card_image_le.trans
    rw [score]
    exact le_sup (f := numD n) (mem_univ b)
  next => exact Nat.zero_le _
end RookProof.Quick
open Finset
namespace RookProof
def rankRow {α β τ : Type*} (T : Finset τ) (J : Finset β)
    (W : α → τ → β → ℤ) (O : α → ℤ) (x : α) : ℤ :=
  (∑ t ∈ T, ∑ y ∈ J, W x t y) - O x
theorem rank_radial_sum (f : ℕ → ℤ) {j l : ℕ} (inside : j ≤ l) :
    (∑ y ∈ range (l + 1), f (Nat.dist j y)) =
      (∑ d ∈ range j, f (d + 1)) + ((∑ d ∈ range (l - j), f (d + 1)) + f 0) := by
  have left : (∑ y ∈ range j, f (Nat.dist j y)) = ∑ d ∈ range j, f (d + 1) := by
    rw [← sum_range_reflect (fun d => f (d + 1)) j]
    apply sum_congr rfl
    intro d hd
    have lt := mem_range.mp hd
    rw [Nat.dist_eq_sub_of_le_right lt.le]
    congr 1
    omega
  rw [show l + 1 = j + (l - j + 1) by omega, sum_range_add, left,
    ← sum_range_succ' f (l - j)]
  congr 1
  apply sum_congr rfl
  intro d _
  rw [Nat.dist_eq_sub_of_le (Nat.le_add_right j d), Nat.add_sub_cancel_left]
theorem rank_charge {ι : Type*} {S : Finset ι} {L : Finset ℤ}
    (q w : ι → ℤ) (P : ℤ → Prop) [DecidablePred P] {K : ℤ}
    (support : ∀ i ∈ S, w i ≠ 0 → (P (q i) ↔ q i ∈ L))
    (cap : ∀ a ∈ L, (∑ i ∈ S, if q i = a then w i else 0) ≤ K) :
    (∑ i ∈ S, if P (q i) then w i else 0) ≤ L.card * K := by
  have h := sum_le_card_nsmul L _ K cap
  rw [Int.nsmul_eq_mul, sum_comm] at h
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [sum_ite_eq]
  by_cases hw : w i = 0
  · simp [hw]
  simp only [support i hi hw]
open OMA.S_oeis_a320574
section ProbeRanks
variable {n : ℕ} {p : Equiv.Perm (Fin n)} {T J : Finset (Fin n)}
    {x y : Fin n} {S : ℤ}
def rankFresh (p : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (W : Fin n → Fin n → ℤ) (x y : Fin n) : ℤ :=
  ∑ t ∈ T, if probe p x y t ∉ marks p then W t y else 0
theorem rank_fresh_column (hp : p⁻¹ = p) (best : p ∈ opt n)
    (hx : p x ≠ x) (hy : p y ≠ y) (hne : x ≠ y) (out : x ∉ T)
    (W : Fin n → Fin n → ℤ) (hs : 0 ≤ S)
    (zero : ∀ t ∈ T, p t = y → W t y = 0)
    (cap : ∀ a : ℤ, (∑ t ∈ T, if probe p x y t = a then W t y else 0) ≤ S) :
    rankFresh p T W x y ≤ 3 * S := by
  let L := (T.erase (p y)).image (probe p x y) \ marks p
  have hL : L.card ≤ 3 :=
    diagonal_probe hp best hx hy hne _ (fun h => out (mem_erase.mp h).2) (notMem_erase _ _)
  have cover (t : Fin n) (ht : t ∈ T) (hw : W t y ≠ 0) :
      probe p x y t ∉ marks p ↔ probe p x y t ∈ L := by
    have hty : t ≠ p y := by
      rintro rfl
      exact hw (zero _ ht ((diagonal hp).twice y))
    have hm := mem_image_of_mem (probe p x y) (mem_erase.mpr ⟨hty, ht⟩)
    exact ⟨fun h => mem_sdiff.mpr ⟨hm, h⟩, fun h => (mem_sdiff.mp h).2⟩
  apply le_trans (rank_charge (probe p x y) (fun t => W t y)
    (fun a => a ∉ marks p) cover (fun a _ => cap a))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hs
theorem rank_fresh_all (hp : p⁻¹ = p) (best : p ∈ opt n)
    (moving : ∀ a ∈ J, p a ≠ a) (xJ : x ∈ J) (pxJ : p x ∈ J) (out : x ∉ T)
    (W : Fin n → Fin n → ℤ) (hs : 0 ≤ S)
    (single : ∀ t ∈ T, W t x ≤ S)
    (zero : ∀ y ∈ J, ∀ t ∈ T, p t = y → W t y = 0)
    (cap : ∀ y ∈ J, ∀ a : ℤ,
      (∑ t ∈ T, if probe p x y t = a then W t y else 0) ≤ S) :
    (∑ y ∈ J, rankFresh p T W x y) ≤
      (3 * ((J.card : ℤ) - 2) + T.card) * S := by
  have hx := moving x xJ
  have px : p x ∈ J.erase x := mem_erase.mpr ⟨hx, pxJ⟩
  have hdiag : rankFresh p T W x x ≤ (T.card : ℤ) * S := by
    rw [← Int.nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro t ht
    split
    · exact single _ ht
    · exact hs
  have hocc : rankFresh p T W x (p x) = 0 := by
    apply sum_eq_zero
    intro t ht
    have ne : x ≠ t := by rintro rfl; exact out ht
    have hm : probe p x (p x) t ∈ marks p := mem_marks.mpr ⟨x, t, ne, rfl⟩
    exact if_neg (not_not.mpr hm)
  have hrest : ∑ y ∈ (J.erase x).erase (p x), rankFresh p T W x y ≤
      ((J.erase x).erase (p x)).card • (3 * S) := by
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hne, hyJ⟩ := mem_erase.mp (mem_erase.mp hy).2
    exact rank_fresh_column hp best hx (moving y hyJ) hne.symm out W hs
      (zero y hyJ) (cap y hyJ)
  have pos := card_pos.mpr (show (J.erase x).Nonempty from ⟨p x, px⟩)
  rw [card_erase_of_mem xJ] at pos
  rw [Int.nsmul_eq_mul, card_erase_of_mem px, card_erase_of_mem xJ,
    Nat.cast_sub (by omega : 1 ≤ J.card - 1), Nat.cast_sub (by omega : 1 ≤ J.card),
    Nat.cast_one] at hrest
  rw [← sum_erase_add _ _ xJ, ← sum_erase_add _ _ px, hocc]
  linarith only [hdiag, hrest]
def rankPairs (n d : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2 ∧ n + e.1.val ≤ d + e.2.val
def rankLabels (p : Equiv.Perm (Fin n)) (d : ℕ) : Finset ℤ :=
  (rankPairs n d).image fun e => len p e.1 e.2
theorem rank_labels_card (p : Equiv.Perm (Fin n)) (d : ℕ) :
    2 * (rankLabels p d).card ≤ d * (d + 1) := by
  let tri : Finset (Σ _ : ℕ, ℕ) := (range d).sigma fun i => range (i + 1)
  let index : Fin n × Fin n → (Σ _ : ℕ, ℕ) :=
    fun e => ⟨n + e.1.val - e.2.val - 1, e.1.val⟩
  have le : (rankPairs n d).card ≤ tri.card := by
    apply card_le_card_of_injOn index
    · intro e he
      have h := (mem_filter.mp he).2
      simp only [tri, index, mem_coe, mem_sigma, mem_range]
      omega
    · intro a _ b _ h
      have h₁ := congrArg Sigma.fst h
      have h₂ := congrArg (fun e : (Σ _ : ℕ, ℕ) => e.2) h
      dsimp only [index] at h₁ h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have total : 2 * tri.card = d * (d + 1) := by
    have sum := sum_range_id_mul_two (d + 1)
    rw [sum_range_succ', add_zero, Nat.add_sub_cancel] at sum
    simp only [tri, card_sigma, card_range]
    rw [mul_comm, sum, mul_comm]
  have sub : (rankLabels p d).card ≤ tri.card := card_image_le.trans le
  omega
theorem rank_labels_old (p : Equiv.Perm (Fin n)) (d : ℕ) :
    rankLabels p d ⊆ marks p := by
  intro q hq
  obtain ⟨e, he, rfl⟩ := mem_image.mp hq
  exact mem_marks.mpr ⟨e.1, e.2, ((mem_filter.mp he).2.1).ne, rfl⟩
theorem rank_label_of_leg (hp : p⁻¹ = p) {d : ℕ} {i k : Fin n} (ne : i ≠ k)
    (leg : n ≤ d + Nat.dist i.val k.val ∨
           n ≤ d + Nat.dist (p i).val (p k).val) :
    len p i k ∈ rankLabels p d := by
  have row {a b : Fin n} (ab : a ≠ b) (wide : n ≤ d + Nat.dist a.val b.val) :
      len p a b ∈ rankLabels p d := by
    unfold Nat.dist at wide
    rcases lt_or_gt_of_ne ab with h | h
    · exact mem_image.mpr ⟨(a,b), mem_filter.mpr
        ⟨mem_univ _, h, show n + a.val ≤ d + b.val by omega⟩, rfl⟩
    · exact mem_image.mpr ⟨(b,a), mem_filter.mpr
        ⟨mem_univ _, h, show n + b.val ≤ d + a.val by omega⟩, len_comm p b a⟩
  rcases leg with h | h
  · exact row ne h
  rw [← (diagonal hp).same i k]
  exact row (p.injective.ne ne) h
theorem rank_weighted_row (hp : p⁻¹ = p) (best : p ∈ opt n)
    (moving : ∀ a ∈ J, p a ≠ a) (xJ : x ∈ J) (pxJ : p x ∈ J) (out : x ∉ T)
    (W : Fin n → Fin n → Fin n → ℤ) (O : Fin n → ℤ) (d : ℕ) (hs : 0 ≤ S)
    (single : ∀ t ∈ T, W x t x ≤ S)
    (zero : ∀ y ∈ J, ∀ t ∈ T, p t = y → W x t y = 0)
    (col : ∀ y ∈ J, ∀ a : ℤ,
      (∑ t ∈ T, if probe p x y t = a then W x t y else 0) ≤ S)
    (both : ∀ a : ℤ,
      (∑ t ∈ T, ∑ y ∈ J, if probe p x y t = a then W x t y else 0) ≤ 2 * S)
    (wide : ∀ t ∈ T, ∀ y ∈ J, W x t y ≠ 0 → ∀ i k : Fin n, i ≠ k →
      len p i k = probe p x y t →
      n ≤ d + Nat.dist i.val k.val ∨ n ≤ d + Nat.dist (p i).val (p k).val)
    (allowance : (d : ℤ) * (d + 1) * S ≤ O x) :
    rankRow T J W O x ≤ (3 * ((J.card : ℤ) - 2) + T.card) * S := by
  let q : Fin n × Fin n → ℤ := fun e => probe p x e.2 e.1
  let w : Fin n × Fin n → ℤ := fun e => W x e.1 e.2
  have support (e : Fin n × Fin n) (he : e ∈ T ×ˢ J) (hw : w e ≠ 0) :
      q e ∈ marks p ↔ q e ∈ rankLabels p d := by
    refine ⟨?_, fun h => rank_labels_old p d h⟩
    intro h
    obtain ⟨i, k, ne, eq⟩ := mem_marks.mp h
    have leg := wide _ (mem_product.mp he).1 _ (mem_product.mp he).2 hw i k ne eq
    exact eq ▸ rank_label_of_leg hp ne leg
  have cap (a : ℤ) (_ : a ∈ rankLabels p d) :
      (∑ e ∈ T ×ˢ J, if q e = a then w e else 0) ≤ 2 * S := by
    rw [sum_product]
    exact both a
  have old := rank_charge q w (fun a => a ∈ marks p) support cap
  rw [sum_product, sum_comm] at old
  have number : 2 * ((rankLabels p d).card : ℤ) ≤ (d : ℤ) * (d + 1) := by
    exact_mod_cast rank_labels_card p d
  have cost := mul_le_mul_of_nonneg_right number hs
  have fresh := rank_fresh_all hp best moving xJ pxJ out (W x) hs single zero col
  have splitSum : (∑ t ∈ T, ∑ y ∈ J, W x t y) =
      (∑ y ∈ J, ∑ t ∈ T, if q (t, y) ∈ marks p then w (t, y) else 0) +
      ∑ y ∈ J, rankFresh p T (W x) x y := by
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [rankFresh, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : probe p x y t ∈ marks p <;> simp [q, w, h]
  unfold rankRow
  rw [splitSum]
  linarith only [old, cost, allowance, fresh]
def rankRadius (p : Equiv.Perm (Fin n)) (t y : Fin n) : ℕ :=
  Nat.dist (p t).val y.val
def rankNorm (x t : Fin n) (r : ℕ) : ℤ :=
  ((x : ℤ) - t)^2 + (r : ℤ)^2
theorem rank_probe_norm (p : Equiv.Perm (Fin n)) (x t y : Fin n) :
    probe p x y t = rankNorm x t (rankRadius p t y) := by
  unfold rankNorm rankRadius probe
  rcases le_total (p t).val y.val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    ring
theorem rank_radius_mem (p : Equiv.Perm (Fin n)) (t y : Fin n) :
    rankRadius p t y ∈ range n := by
  rw [mem_range]
  unfold rankRadius Nat.dist
  omega
theorem rank_two_signs (p : Equiv.Perm (Fin n)) (t : Fin n) (J : Finset (Fin n))
    (r : ℕ) : (J.filter fun y => rankRadius p t y = r).card ≤ 2 := by
  let sign := fun y : Fin n => decide (p t ≤ y)
  have inj : Set.InjOn sign ↑(J.filter fun y => rankRadius p t y = r) := by
    intro a ha b hb eq
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    unfold rankRadius Nat.dist at ea eb
    have same : p t ≤ a ↔ p t ≤ b := by
      by_cases h : p t ≤ a <;> by_cases k : p t ≤ b <;> simp [sign, h, k] at eq ⊢
    exact Fin.ext (by omega)
  have h := card_le_card_of_injOn sign (t := univ) (fun _ _ => mem_univ _) inj
  simpa using h
theorem rank_radii_le (p : Equiv.Perm (Fin n)) (t : Fin n) (J : Finset (Fin n))
    (A : ℕ → ℤ) (pos : ∀ r ∈ range n, 0 ≤ A r) :
    (∑ y ∈ J, A (rankRadius p t y)) ≤ 2 * ∑ r ∈ range n, A r := by
  rw [← sum_fiberwise_of_maps_to (s := J) (t := range n) (g := rankRadius p t)
    (fun y _ => rank_radius_mem p t y), mul_sum]
  apply sum_le_sum
  intro r hr
  calc
    _ = ∑ _ ∈ J.filter (fun y => rankRadius p t y = r), A r := by
      apply sum_congr rfl
      intro y hy
      rw [(mem_filter.mp hy).2]
    _ ≤ _ := by
      rw [sum_const, Int.nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rank_two_signs p t J r) (pos r hr)
theorem rank_dist_square (i k : Fin n) :
    (Nat.dist i.val k.val : ℤ)^2 = ((i : ℤ) - k)^2 := by
  rcases le_total i.val k.val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
theorem rank_radial_row (hp : p⁻¹ = p) (best : p ∈ opt n)
    (moving : ∀ a ∈ J, p a ≠ a) (xJ : x ∈ J) (pxJ : p x ∈ J) (out : x ∉ T)
    (I : Fin n → Fin n → ℕ → ℤ) (O : Fin n → ℤ) (d : ℕ) (hs : 0 ≤ S)
    (nonneg : ∀ t ∈ T, ∀ r ∈ range n, 0 ≤ I x t r)
    (zero : ∀ t ∈ T, I x t 0 = 0)
    (cap : ∀ a : ℤ,
      (∑ t ∈ T, ∑ r ∈ range n, if rankNorm x t r = a then I x t r else 0) ≤ S)
    (wide : ∀ t ∈ T, ∀ r ∈ range n, I x t r ≠ 0 →
      ∀ u ∈ Ico 1 n, ∀ v ∈ Ico 1 n, (u : ℤ)^2 + (v : ℤ)^2 = rankNorm x t r →
      n ≤ d + u ∨ n ≤ d + v)
    (allowance : (d : ℤ) * (d + 1) * S ≤ O x) :
    rankRow T J (fun a t y => I a t (rankRadius p t y)) O x ≤
      (3 * ((J.card : ℤ) - 2) + T.card) * S := by
  let cost := fun (a : ℤ) t r => if rankNorm x t r = a then I x t r else 0
  have pos (a : ℤ) (t : Fin n) (ht : t ∈ T) (r : ℕ) (hr : r ∈ range n) :
      0 ≤ cost a t r := by
    dsimp [cost]
    split
    · exact nonneg t ht r hr
    · exact le_rfl
  have one (a : ℤ) (t : Fin n) (ht : t ∈ T) (y : Fin n) :
      cost a t (rankRadius p t y) ≤ ∑ r ∈ range n, cost a t r :=
    single_le_sum (pos a t ht) (rank_radius_mem p t y)
  refine rank_weighted_row hp best moving xJ pxJ out _ O d hs ?_ ?_ ?_ ?_ ?_ allowance
  · intro t ht
    let a := rankNorm x t (rankRadius p t x)
    have h : cost a t (rankRadius p t x) ≤ S :=
      (one a t ht x).trans ((single_le_sum
        (fun u hu => sum_nonneg (pos a u hu)) ht).trans (cap a))
    simpa [cost, a] using h
  · intro y _ t ht e
    simp [rankRadius, e, zero t ht]
  · intro y _ a
    apply le_trans _ (cap a)
    apply sum_le_sum
    intro t ht
    rw [rank_probe_norm]
    exact one a t ht y
  · intro a
    apply le_trans _ (mul_le_mul_of_nonneg_left (cap a) (by norm_num : (0 : ℤ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    simp_rw [rank_probe_norm]
    exact rank_radii_le p t J (cost a t) (pos a t ht)
  · intro t ht y _ hw i k ne eq
    have mem {a b : Fin n} (ab : a ≠ b) : Nat.dist a.val b.val ∈ Ico 1 n := by
      rw [mem_Ico]
      unfold Nat.dist
      omega
    apply wide t ht _ (rank_radius_mem p t y) hw _ (mem ne) _ (mem (p.injective.ne ne))
    rw [rank_dist_square, rank_dist_square, ← rank_probe_norm]
    exact eq
def rankReps (x : Fin n) (E : Finset (Fin n × ℕ)) (a : ℤ) :=
  E.filter fun e => rankNorm x e.1 e.2 = a
def rankShare (S : ℤ) (E : Fin n → Finset (Fin n × ℕ)) (x t : Fin n) (r : ℕ) : ℤ :=
  if (t, r) ∈ E x then S / (rankReps x (E x) (rankNorm x t r)).card else 0
theorem rank_share_cap {E : Fin n → Finset (Fin n × ℕ)}
    (hs : 0 ≤ S) (sub : E x ⊆ T ×ˢ range n) (a : ℤ) :
    (∑ t ∈ T, ∑ r ∈ range n,
      if rankNorm x t r = a then rankShare S E x t r else 0) ≤ S := by
  let A := rankReps x (E x) a
  let f := fun e : Fin n × ℕ =>
    if rankNorm x e.1 e.2 = a then rankShare S E x e.1 e.2 else 0
  have eq : (∑ e ∈ A, f e) = ∑ e ∈ T ×ˢ range n, f e := by
    apply sum_subset ((filter_subset _ _).trans sub)
    intro e _ h
    by_cases hq : rankNorm x e.1 e.2 = a
    · have he : e ∉ E x := fun he => h (mem_filter.mpr ⟨he, hq⟩)
      simp [f, rankShare, he]
    · simp [f, hq]
  have share : ∑ e ∈ A, f e = (A.card : ℤ) * (S / A.card) := by
    rw [← Int.nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro e he
    obtain ⟨hin, hq⟩ := mem_filter.mp he
    simp [f, rankShare, hin, hq, A]
  rw [sum_product] at eq
  change (∑ t ∈ T, ∑ r ∈ range n, f (t,r)) ≤ S
  rw [← eq, share, mul_comm]
  by_cases h : (A.card : ℤ) = 0
  · simpa [h] using hs
  exact Int.ediv_mul_le S h
def rankAllowance (d : Fin n → ℕ) (S : ℤ) (x : Fin n) : ℤ :=
  (d x : ℤ) * (d x + 1) * S
def rankAdmissible (T : Finset (Fin n)) (x : Fin n) (d : ℕ)
    (E : Finset (Fin n × ℕ)) : Prop :=
  E ⊆ T ×ˢ Ico 1 n ∧
  ∀ e ∈ E, ∀ u ∈ Ico 1 n, ∀ v ∈ Ico 1 n,
    (u : ℤ)^2 + (v : ℤ)^2 = rankNorm x e.1 e.2 → n ≤ d + u ∨ n ≤ d + v
theorem rank_share_row {E : Fin n → Finset (Fin n × ℕ)} {d : Fin n → ℕ}
    (hp : p⁻¹ = p) (best : p ∈ opt n)
    (moving : ∀ a ∈ J, p a ≠ a) (xJ : x ∈ J) (pxJ : p x ∈ J) (out : x ∉ T)
    (hs : 0 ≤ S) (ok : rankAdmissible T x (d x) (E x)) :
    rankRow T J (fun a t y => rankShare S E a t (rankRadius p t y))
        (rankAllowance d S) x ≤ (3 * ((J.card : ℤ) - 2) + T.card) * S := by
  refine rank_radial_row hp best moving xJ pxJ out (rankShare S E)
    (rankAllowance d S) (d x) hs ?_ ?_ ?_ ?_ le_rfl
  · intro t _ r _
    unfold rankShare
    split
    · exact Int.ediv_nonneg hs (by positivity)
    · exact le_rfl
  · intro t _
    have h : (t,0) ∉ E x := by
      intro he
      have h0 := (mem_Ico.mp (mem_product.mp (ok.1 he)).2).1
      exact Nat.not_succ_le_zero _ h0
    simp [rankShare, h]
  · apply rank_share_cap hs
    intro e he
    obtain ⟨ht, hr⟩ := mem_product.mp (ok.1 he)
    exact mem_product.mpr ⟨ht, mem_range.mpr (mem_Ico.mp hr).2⟩
  · intro t _ r _ hw
    have h : (t,r) ∈ E x := by
      by_contra hn
      simp [rankShare, hn] at hw
    exact ok.2 _ h
def rankLate (T : Finset (Fin n)) (x : Fin n) :=
  @Finset.filter _ (fun e : Fin n × ℕ =>
    x < e.1 ∧ e.2 ≤ e.1.val - x.val ∧
    ∀ u ∈ Ico 1 n, ∀ v ∈ Ico 1 n, (u : ℤ)^2 + (v : ℤ)^2 = rankNorm x e.1 e.2 →
      e.1.val - x.val ≤ u ∨ e.1.val - x.val ≤ v)
    (fun _ => by infer_instance) (T ×ˢ Ico 1 n)
theorem rank_late_admissible {d : ℕ} (large : ∀ t ∈ T, n ≤ d + (t.val - x.val)) :
    rankAdmissible T x d (rankLate T x) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro e he u hu v hv eq
  obtain ⟨hm, _, _, lower⟩ := mem_filter.mp he
  have lim := large e.1 (mem_product.mp hm).1
  have good := lower u hu v hv eq
  omega
theorem rank_late_unique {a b : Fin n × ℕ}
    (ha : a ∈ rankLate T x) (hb : b ∈ rankLate T x)
    (eq : rankNorm x a.1 a.2 = rankNorm x b.1 b.2) : a = b := by
  have le {i j : Fin n × ℕ} (hi : i ∈ rankLate T x) (hj : j ∈ rankLate T x)
      (h : rankNorm x i.1 i.2 = rankNorm x j.1 j.2) : i.1 ≤ j.1 := by
    obtain ⟨hmem, hx, hr, _⟩ := mem_filter.mp hj
    have leg : j.1.val - x.val ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, by omega⟩
    have he : ((j.1.val - x.val : ℕ) : ℤ)^2 + (j.2 : ℤ)^2 = rankNorm x i.1 i.2 := by
      rw [h, rankNorm, Nat.cast_sub (show x.val ≤ j.1.val by omega)]
      ring
    have hle := (mem_filter.mp hi).2.2.2 _ leg _ (mem_product.mp hmem).2 he
    omega
  have fst := le_antisymm (le ha hb eq) (le hb ha eq.symm)
  unfold rankNorm at eq
  rw [fst, add_right_inj] at eq
  have snd : a.2 = b.2 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have lt : (a.2 : ℤ) < b.2 := by exact_mod_cast h
      nlinarith
    · have lt : (b.2 : ℤ) < a.2 := by exact_mod_cast h
      nlinarith
  exact Prod.ext fst snd
theorem rank_late_share (T : Finset (Fin n)) (x t : Fin n) (r : ℕ) :
    rankShare 1 (rankLate T) x t r = if (t, r) ∈ rankLate T x then 1 else 0 := by
  unfold rankShare
  split
  · rename_i h
    have eq : rankReps x (rankLate T x) (rankNorm x t r) = {(t, r)} := by
      ext e
      rw [rankReps, mem_filter, mem_singleton]
      exact ⟨fun he => rank_late_unique he.1 h he.2, by rintro rfl; exact ⟨h, rfl⟩⟩
    simp [eq]
  · rfl
end ProbeRanks
end RookProof
open Finset OMA.S_oeis_a320574
namespace RookProof
variable {n : ℕ} {p : Equiv.Perm (Fin n)} {x : Fin n} {T J : Finset (Fin n)} {S : ℤ}
def turnGap (d : ℕ) : ℕ := ∑ i ∈ range d, (i + 2) / 2
theorem turnGap_bound (d : ℕ) : 4 * turnGap d ≤ d * (d + 1) + d + 1 := by
  induction d using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more d ih _ =>
    have h : turnGap (d + 2) = turnGap d + (d + 2) := by
      unfold turnGap
      rw [sum_range_succ, sum_range_succ]
      omega
    rw [h]
    nlinarith
def turnPairs (n d : ℕ) :=
  (rankPairs n d).filter fun e => e.1.val ≤ e.2.rev.val
theorem turn_gap_card (d : ℕ) : (turnPairs n d).card ≤ turnGap d := by
  let tri : Finset (Σ _ : ℕ, ℕ) := (range d).sigma fun i => range ((i + 2) / 2)
  let index : Fin n × Fin n → (Σ _ : ℕ, ℕ) :=
    fun e => ⟨n + e.1.val - e.2.val - 1, e.1.val⟩
  have eq : tri.card = turnGap d := by simp [tri, turnGap, card_sigma]
  rw [← eq]
  apply card_le_card_of_injOn index
  · intro e he
    obtain ⟨h, hle⟩ := mem_filter.mp he
    rw [Fin.val_rev] at hle
    have h' := (mem_filter.mp h).2
    simp only [tri, index, mem_coe, mem_sigma, mem_range]
    omega
  · intro a _ b _ h
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun e : (Σ _ : ℕ, ℕ) => e.2) h
    dsimp only [index] at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem turn_rev (hp : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) :
    p i.rev = (p i).rev := by
  have he := DFunLike.congr_fun hp i
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply] at he
  rw [← he,Fin.rev_rev]
theorem turn_inverse (hp : Fin.revPerm * p * Fin.revPerm = p) :
    Fin.revPerm * p⁻¹ * Fin.revPerm = p⁻¹ := by
  ext i
  apply congrArg Fin.val
  apply p.injective
  simp [turn_rev hp]
theorem turn_axis_card (hp : Fin.revPerm * p * Fin.revPerm = p) (d : ℕ) :
    (rankLabels p d).card ≤ turnGap d := by
  let f : Fin n × Fin n → ℤ := fun e => len p e.1 e.2
  have sub : rankLabels p d ⊆ (turnPairs n d).image f := by
    intro a ha
    obtain ⟨⟨i,j⟩, hm, rfl⟩ := mem_image.mp ha
    by_cases h : i.val ≤ j.rev.val
    · exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨hm,h⟩, rfl⟩
    obtain ⟨lt, le⟩ := (mem_filter.mp hm).2
    change i < j at lt
    change n + i.val ≤ d + j.val at le
    refine mem_image.mpr ⟨(j.rev,i.rev), mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Fin.lt_def,Fin.val_rev]
      omega
    · simp only [Fin.val_rev]
      omega
    · simpa using le_of_not_ge h
    · exact ((halfturn hp).same j i).trans (len_comm p j i)
  exact (card_le_card sub).trans (card_image_le.trans (turn_gap_card d))
def turnLabels (p : Equiv.Perm (Fin n)) (d : ℕ) :=
  rankLabels p d ∪ rankLabels p⁻¹ d
theorem turn_labels_card (hp : Fin.revPerm * p * Fin.revPerm = p) (d : ℕ) :
    (turnLabels p d).card ≤ 2 * turnGap d := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (turn_axis_card hp d) (turn_axis_card (turn_inverse hp) d))
theorem turn_len_inv (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    len p⁻¹ (p i) (p j) = len p i j := by
  simp [len, add_comm]
theorem turn_old (p : Equiv.Perm (Fin n)) (d : ℕ) : turnLabels p d ⊆ marks p := by
  intro a ha
  rcases mem_union.mp ha with h | h
  · exact rank_labels_old p d h
  obtain ⟨i, j, ne, eq⟩ := mem_marks.mp (rank_labels_old _ _ h)
  refine mem_marks.mpr ⟨p⁻¹ i, p⁻¹ j, (p⁻¹).injective.ne ne, ?_⟩
  simpa using (turn_len_inv p⁻¹ i j).trans eq
theorem turn_leg {d : ℕ} {i k : Fin n} (ne : i ≠ k)
    (leg : n ≤ d + Nat.dist i.val k.val ∨
           n ≤ d + Nat.dist (p i).val (p k).val) :
    len p i k ∈ turnLabels p d := by
  have row (q : Equiv.Perm (Fin n)) {a b : Fin n} (ab : a ≠ b)
      (wide : n ≤ d + Nat.dist a.val b.val) : len q a b ∈ rankLabels q d := by
    unfold Nat.dist at wide
    rcases lt_or_gt_of_ne ab with h | h
    · exact mem_image.mpr ⟨(a,b), mem_filter.mpr
        ⟨mem_univ _, h, show n + a.val ≤ d + b.val by omega⟩, rfl⟩
    · exact mem_image.mpr ⟨(b,a), mem_filter.mpr
        ⟨mem_univ _, h, show n + b.val ≤ d + a.val by omega⟩, len_comm q b a⟩
  rcases leg with h | h
  · exact mem_union_left _ (row p ne h)
  rw [← turn_len_inv]
  exact mem_union_right _ (row p⁻¹ (p.injective.ne ne) h)
def turnBad (p : Equiv.Perm (Fin n)) (x : Fin n) (J : Finset (Fin n)) :=
  J.filter fun y => y.rev = y ∨ y = p x.rev
theorem turn_bad_two (p : Equiv.Perm (Fin n)) (x : Fin n) (J : Finset (Fin n)) :
    (turnBad p x J).card ≤ 2 := by
  have one : (J.filter fun y => y.rev = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have a := congrArg Fin.val (mem_filter.mp hi).2
    have b := congrArg Fin.val (mem_filter.mp hj).2
    rw [Fin.val_rev] at a b
    exact Fin.ext (by omega)
  apply le_trans _ ((card_insert_le (p x.rev) _).trans (Nat.succ_le_succ one))
  apply card_le_card
  intro y hy
  obtain ⟨hy, h⟩ := mem_filter.mp hy
  exact mem_insert.mpr (h.symm.imp_right (fun e => mem_filter.mpr ⟨hy,e⟩))
theorem turn_fresh_column {y : Fin n} (hp : Fin.revPerm * p * Fin.revPerm = p)
    (best : p ∈ opt n) (hx : x.rev ≠ x) (hy : y.rev ≠ y) (hne : y ≠ p x.rev)
    (out : x ∉ T)
    (W : Fin n → Fin n → ℤ) (hs : 0 ≤ S)
    (zero : ∀ t ∈ T, p t = y → W t y = 0)
    (cap : ∀ a : ℤ, (∑ t ∈ T, if probe p x y t = a then W t y else 0) ≤ S) :
    rankFresh p T W x y ≤ 3 * S := by
  let b := p⁻¹ y
  have by' : p b = y := p.apply_symm_apply y
  have xb : x.rev ≠ b := by
    intro h
    exact hne (by rw [h, by'])
  have sep : Separate Fin.revPerm x b := by
    refine ⟨hx, xb, ?_, ?_⟩
    · intro h
      apply xb
      rw [← h, Fin.revPerm_apply, Fin.rev_rev]
    · intro h
      apply hy
      have e := congrArg p h
      simpa [turn_rev hp, by'] using e
  let L := (T.erase b).image (probe p x y) \ marks p
  have hL : L.card ≤ 3 := by
    have h := probe_bound (halfturn hp) sep best (T.erase b)
      (fun h => out (mem_erase.mp h).2) (notMem_erase _ _)
    rwa [by'] at h
  have cover (t : Fin n) (ht : t ∈ T) (hw : W t y ≠ 0) :
      probe p x y t ∉ marks p ↔ probe p x y t ∈ L := by
    have hty : t ≠ b := by
      rintro rfl
      exact hw (zero _ ht by')
    have hm := mem_image_of_mem (probe p x y) (mem_erase.mpr ⟨hty, ht⟩)
    exact ⟨fun h => mem_sdiff.mpr ⟨hm, h⟩, fun h => (mem_sdiff.mp h).2⟩
  apply le_trans (rank_charge (probe p x y) (fun t => W t y)
    (fun a => a ∉ marks p) cover (fun a _ => cap a))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hs
theorem turn_fresh_all {b : ℕ} (hp : Fin.revPerm * p * Fin.revPerm = p)
    (best : p ∈ opt n) (hx : x.rev ≠ x) (out : x ∉ T)
    (anchors : 3 ≤ T.card) (bad : (turnBad p x J).card ≤ b)
    (W : Fin n → Fin n → ℤ) (hs : 0 ≤ S)
    (single : ∀ t ∈ T, ∀ y, W t y ≤ S)
    (zero : ∀ y ∈ J, ∀ t ∈ T, p t = y → W t y = 0)
    (cap : ∀ y ∈ J, ∀ a : ℤ,
      (∑ t ∈ T, if probe p x y t = a then W t y else 0) ≤ S) :
    (∑ y ∈ J, rankFresh p T W x y) ≤
      (3 * (J.card : ℤ) + b * ((T.card : ℤ) - 3)) * S := by
  let K := turnBad p x J
  have sub : K ⊆ J := filter_subset _ _
  have paid : ∑ y ∈ K, rankFresh p T W x y ≤ K.card • ((T.card : ℤ) * S) := by
    apply sum_le_card_nsmul
    intro y _
    rw [← Int.nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro t ht
    split
    · exact single t ht y
    · exact hs
  have rest : ∑ y ∈ J \ K, rankFresh p T W x y ≤ (J \ K).card • (3 * S) := by
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    have ok : ¬(y.rev = y ∨ y = p x.rev) := fun h => hn (mem_filter.mpr ⟨hy,h⟩)
    exact turn_fresh_column hp best hx (not_or.mp ok).1 (not_or.mp ok).2
      out W hs (zero y hy) (cap y hy)
  rw [Int.nsmul_eq_mul] at paid
  rw [Int.nsmul_eq_mul, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at rest
  rw [← sum_sdiff sub]
  change K.card ≤ b at bad
  have prod := mul_nonneg (mul_nonneg (by omega : 0 ≤ (b : ℤ) - K.card)
    (by omega : 0 ≤ (T.card : ℤ) - 3)) hs
  linarith only [paid, rest, prod]
theorem turn_weighted_row (hp : Fin.revPerm * p * Fin.revPerm = p) (best : p ∈ opt n)
    (hx : x.rev ≠ x) (out : x ∉ T) (anchors : 3 ≤ T.card)
    {b : ℕ} (bad : (turnBad p x J).card ≤ b)
    (W : Fin n → Fin n → Fin n → ℤ) (O : Fin n → ℤ) (d : ℕ) (hs : 0 ≤ S)
    (single : ∀ t ∈ T, ∀ y, W x t y ≤ S)
    (zero : ∀ y ∈ J, ∀ t ∈ T, p t = y → W x t y = 0)
    (col : ∀ y ∈ J, ∀ a : ℤ,
      (∑ t ∈ T, if probe p x y t = a then W x t y else 0) ≤ S)
    (both : ∀ a : ℤ,
      (∑ t ∈ T, ∑ y ∈ J, if probe p x y t = a then W x t y else 0) ≤ 2 * S)
    (wide : ∀ t ∈ T, ∀ y ∈ J, W x t y ≠ 0 → ∀ i k : Fin n, i ≠ k →
      len p i k = probe p x y t →
      n ≤ d + Nat.dist i.val k.val ∨ n ≤ d + Nat.dist (p i).val (p k).val)
    (allowance : 4 * (turnGap d : ℤ) * S ≤ O x) :
    rankRow T J W O x ≤ (3 * (J.card : ℤ) + b * ((T.card : ℤ) - 3)) * S := by
  let q : Fin n × Fin n → ℤ := fun e => probe p x e.2 e.1
  let w : Fin n × Fin n → ℤ := fun e => W x e.1 e.2
  have support (e : Fin n × Fin n) (he : e ∈ T ×ˢ J) (hw : w e ≠ 0) :
      q e ∈ marks p ↔ q e ∈ turnLabels p d := by
    refine ⟨?_, fun h => turn_old p d h⟩
    intro h
    obtain ⟨i, k, ne, eq⟩ := mem_marks.mp h
    have leg := wide _ (mem_product.mp he).1 _ (mem_product.mp he).2 hw i k ne eq
    exact eq ▸ turn_leg ne leg
  have cap (a : ℤ) (_ : a ∈ turnLabels p d) :
      (∑ e ∈ T ×ˢ J, if q e = a then w e else 0) ≤ 2 * S := by
    rw [sum_product]
    exact both a
  have old := rank_charge q w (fun a => a ∈ marks p) support cap
  rw [sum_product, sum_comm] at old
  have number : ((turnLabels p d).card : ℤ) ≤ 2 * (turnGap d : ℤ) := by
    exact_mod_cast turn_labels_card hp d
  have cost := mul_le_mul_of_nonneg_right number hs
  have fresh := turn_fresh_all hp best hx out anchors bad (W x) hs single zero col
  have splitSum : (∑ t ∈ T, ∑ y ∈ J, W x t y) =
      (∑ y ∈ J, ∑ t ∈ T, if q (t, y) ∈ marks p then w (t, y) else 0) +
      ∑ y ∈ J, rankFresh p T (W x) x y := by
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [rankFresh, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : probe p x y t ∈ marks p <;> simp [q, w, h]
  unfold rankRow
  rw [splitSum]
  linarith only [old, cost, allowance, fresh]
theorem turn_radial_row (hp : Fin.revPerm * p * Fin.revPerm = p) (best : p ∈ opt n)
    (hx : x.rev ≠ x) (out : x ∉ T) (anchors : 3 ≤ T.card)
    {b : ℕ} (bad : (turnBad p x J).card ≤ b)
    (I : Fin n → Fin n → ℕ → ℤ) (O : Fin n → ℤ) (d : ℕ) (hs : 0 ≤ S)
    (nonneg : ∀ t ∈ T, ∀ r ∈ range n, 0 ≤ I x t r)
    (zero : ∀ t ∈ T, I x t 0 = 0)
    (cap : ∀ a : ℤ,
      (∑ t ∈ T, ∑ r ∈ range n, if rankNorm x t r = a then I x t r else 0) ≤ S)
    (wide : ∀ t ∈ T, ∀ r ∈ range n, I x t r ≠ 0 →
      ∀ u ∈ Ico 1 n, ∀ v ∈ Ico 1 n, (u : ℤ)^2 + (v : ℤ)^2 = rankNorm x t r →
      n ≤ d + u ∨ n ≤ d + v)
    (allowance : 4 * (turnGap d : ℤ) * S ≤ O x) :
    rankRow T J (fun a t y => I a t (rankRadius p t y)) O x ≤
      (3 * (J.card : ℤ) + b * ((T.card : ℤ) - 3)) * S := by
  let cost := fun (a : ℤ) t r => if rankNorm x t r = a then I x t r else 0
  have pos (a : ℤ) (t : Fin n) (ht : t ∈ T) (r : ℕ) (hr : r ∈ range n) :
      0 ≤ cost a t r := by
    dsimp [cost]
    split
    · exact nonneg t ht r hr
    · exact le_rfl
  have one (a : ℤ) (t : Fin n) (ht : t ∈ T) (y : Fin n) :
      cost a t (rankRadius p t y) ≤ ∑ r ∈ range n, cost a t r :=
    single_le_sum (pos a t ht) (rank_radius_mem p t y)
  refine turn_weighted_row hp best hx out anchors bad _ O d hs ?_ ?_ ?_ ?_ ?_ allowance
  · intro t ht y
    let a := rankNorm x t (rankRadius p t y)
    have h : cost a t (rankRadius p t y) ≤ S :=
      (one a t ht y).trans ((single_le_sum
        (fun u hu => sum_nonneg (pos a u hu)) ht).trans (cap a))
    simpa [cost, a] using h
  · intro y _ t ht e
    simp [rankRadius, e, zero t ht]
  · intro y _ a
    apply le_trans _ (cap a)
    apply sum_le_sum
    intro t ht
    rw [rank_probe_norm]
    exact one a t ht y
  · intro a
    apply le_trans _ (mul_le_mul_of_nonneg_left (cap a) (by norm_num : (0 : ℤ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    simp_rw [rank_probe_norm]
    exact rank_radii_le p t J (cost a t) (pos a t ht)
  · intro t ht y _ hw i k ne eq
    have mem {a b : Fin n} (ab : a ≠ b) : Nat.dist a.val b.val ∈ Ico 1 n := by
      rw [mem_Ico]
      unfold Nat.dist
      omega
    apply wide t ht _ (rank_radius_mem p t y) hw _ (mem ne) _ (mem (p.injective.ne ne))
    rw [rank_dist_square, rank_dist_square, ← rank_probe_norm]
    exact eq
theorem turn_share_row {E : Fin n → Finset (Fin n × ℕ)} {d : Fin n → ℕ}
    (hp : Fin.revPerm * p * Fin.revPerm = p) (best : p ∈ opt n)
    (hx : x.rev ≠ x) (out : x ∉ T) (anchors : 3 ≤ T.card)
    {b : ℕ} (bad : (turnBad p x J).card ≤ b)
    (hs : 0 ≤ S) (ok : rankAdmissible T x (d x) (E x)) :
    rankRow T J (fun a t y => rankShare S E a t (rankRadius p t y))
        (fun a => 4 * (turnGap (d a) : ℤ) * S) x ≤ (3 * (J.card : ℤ) + b * ((T.card : ℤ) - 3)) * S := by
  refine turn_radial_row hp best hx out anchors bad (rankShare S E)
    (fun a => 4 * (turnGap (d a) : ℤ) * S) (d x) hs ?_ ?_ ?_ ?_ le_rfl
  · intro t _ r _
    unfold rankShare
    split
    · exact Int.ediv_nonneg hs (by positivity)
    · exact le_rfl
  · intro t _
    have h : (t,0) ∉ E x := by
      intro he
      have h0 := (mem_Ico.mp (mem_product.mp (ok.1 he)).2).1
      exact Nat.not_succ_le_zero _ h0
    simp [rankShare, h]
  · apply rank_share_cap hs
    intro e he
    obtain ⟨ht, hr⟩ := mem_product.mp (ok.1 he)
    exact mem_product.mpr ⟨ht, mem_range.mpr (mem_Ico.mp hr).2⟩
  · intro t _ r _ hw
    have h : (t,r) ∈ E x := by
      by_contra hn
      simp [rankShare, hn] at hw
    exact ok.2 _ h
def turnHit (g r : ℕ) : ℤ :=
  if 0 < r ∧ r ≤ g ∧
    ∀ u ∈ Ico 1 g, ∀ v ∈ Ico 1 g,
      (u : ℤ)^2 + (v : ℤ)^2 ≠ (g : ℤ)^2 + (r : ℤ)^2 then 1 else 0
def turnP (g j : ℕ) : ℤ := ∑ k ∈ range j, turnHit g (k + 1)
theorem turn_at {t : Fin n} {r : ℕ} (hx : x.val = 0)
    (ht : t ∈ T) (hg : 0 < t.val) :
    rankShare 1 (rankLate T) x t r = turnHit t.val r := by
  have norm : rankNorm x t r = (t : ℤ)^2 + (r : ℤ)^2 := by
    simp [rankNorm, hx]
  rw [rank_late_share]
  unfold turnHit
  have eq : (t,r) ∈ rankLate T x ↔ 0 < r ∧ r ≤ t.val ∧
      ∀ u ∈ Ico 1 t.val, ∀ v ∈ Ico 1 t.val,
        (u : ℤ)^2 + (v : ℤ)^2 ≠ (t : ℤ)^2 + (r : ℤ)^2 := by
    simp only [rankLate, mem_filter, mem_product, ht, true_and,
      mem_Ico, Fin.lt_def, hx, Nat.sub_zero, norm]
    constructor
    · rintro ⟨hr, _, hrt, low⟩
      refine ⟨by omega, hrt, ?_⟩
      intro u hu v hv e
      have h := low u (by omega) v (by omega) e
      omega
    · rintro ⟨hr, hrt, low⟩
      refine ⟨by omega, hg, hrt, ?_⟩
      intro u hu v hv e
      by_contra! no
      exact low u (by omega) v (by omega) e
  simp only [eq]
theorem turnP_mono (g : ℕ) : Monotone (turnP g) := by
  intro i j h
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro k _ _
  unfold turnHit
  split <;> norm_num
theorem turn_anchor {t : Fin n} (hx : x.val = 0)
    (ht : t ∈ T) (hg : 0 < t.val) {a : ℤ}
    (bound : ∀ j ≤ t.val, a ≤ turnP t.val j + turnP t.val (t.val - j)) :
    a ≤ ∑ y : Fin n, rankShare 1 (rankLate T) x t (rankRadius p t y) := by
  simp_rw [turn_at hx ht hg, rankRadius]
  let j := (p t).val
  have hh := rank_radial_sum (turnHit t.val) (show j ≤ n - 1 by unfold j; omega)
  change a ≤ ∑ y : Fin n, turnHit t.val (Nat.dist j y.val)
  rw [Fin.sum_univ_eq_sum_range (fun y => turnHit t.val (Nat.dist j y)) n]
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hh
  rw [hh, show turnHit t.val 0 = 0 by simp [turnHit], add_zero]
  apply (bound (min j t.val) (min_le_right _ _)).trans
  exact add_le_add (turnP_mono _ (min_le_left _ _)) (turnP_mono _ (by omega))
theorem turn_band {G : Finset ℕ} {d : ℕ} {A : ℕ → ℤ}
    (hp : Fin.revPerm * p * Fin.revPerm = p) (best : p ∈ opt n)
    (size : 1 < n) (anchors : 3 ≤ G.card)
    (band : ∀ g ∈ G, 0 < g ∧ g < n ∧ n ≤ d + g)
    (bound : ∀ g ∈ G, ∀ j ≤ g, A g ≤ turnP g j + turnP g (g - j)) :
    ∑ g ∈ G, A g ≤ 4 * (turnGap d : ℤ) + 3 * n + 2 * ((G.card : ℤ) - 3) := by
  let T := univ.filter fun t : Fin n => t.val ∈ G
  let x : Fin n := ⟨0, by omega⟩
  have hx : x.val = 0 := rfl
  have eq : T.image Fin.val = G := by
    ext g
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ht).2
    · intro h
      exact mem_image.mpr ⟨⟨g,(band g h).2.1⟩,mem_filter.mpr ⟨mem_univ _, h⟩,rfl⟩
  have card : T.card = G.card := by
    rw [← eq, card_image_of_injective _ Fin.val_injective]
  have out : x ∉ T := by
    intro h
    have pos := (band _ (mem_filter.mp h).2).1
    omega
  have away : x.rev ≠ x := by
    intro e
    have he := congrArg Fin.val e
    rw [Fin.val_rev] at he
    omega
  have large : ∀ t ∈ T, n ≤ d + (t.val - x.val) := by
    intro t ht
    rw [hx, Nat.sub_zero]
    exact (band _ (mem_filter.mp ht).2).2.2
  have row := turn_share_row (E := rankLate T) (d := fun _ => d) (S := 1) hp best
    away out (by omega) (turn_bad_two p x univ) (by norm_num) (rank_late_admissible large)
  simp only [rankRow, card, card_univ, Fintype.card_fin, Nat.cast_ofNat, mul_one] at row
  have lower : ∑ g ∈ G, A g ≤
      ∑ t ∈ T, ∑ y : Fin n, rankShare 1 (rankLate T) x t (rankRadius p t y) := by
    rw [← eq, sum_image Fin.val_injective.injOn]
    apply sum_le_sum
    intro t ht
    have mem := (mem_filter.mp ht).2
    exact turn_anchor hx ht (band t.val mem).1 (bound t.val mem)
  linarith only [row, lower]
theorem turn_fifteen {A : ℕ → ℤ}
    (hp : Fin.revPerm * p * Fin.revPerm = p) (best : p ∈ opt n)
    (size : 15 < n)
    (bound : ∀ g ∈ Ico (n - 15) n, ∀ j ≤ g, A g ≤ turnP g j + turnP g (g - j)) :
    ∑ g ∈ Ico (n - 15) n, A g ≤ 3 * (n : ℤ) + 280 := by
  have count : (Ico (n - 15) n).card = 15 := by rw [Nat.card_Ico]; omega
  have h := turn_band (d := 15) hp best (by omega) (by omega)
    (fun g hg => by have := mem_Ico.mp hg; omega) bound
  rw [count, show turnGap 15 = 64 by decide] at h
  omega
end RookProof
open Finset OMA.S_oeis_a320574
namespace RookProof.TurnCheck
def sqBits : ℕ → ℕ
  | 0 => 0
  | g + 1 => sqBits g ||| (1 <<< ((g + 1) * (g + 1)))
def disk : ℕ → ℕ
  | 0 => 0
  | g + 1 => disk g ||| (sqBits (g + 1) <<< ((g + 1) * (g + 1)))
def flags (g : ℕ) := disk (g - 1) >>> (g*g)
def hit (flags r : ℕ) := 1 - ((flags >>> (r*r)) % 2)
def pop (f : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pop f k + hit f (k + 1)
def rise (f g : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rise f g k + hit f (k + 1) - hit f (g - k)
def slack (g : ℕ) := pop (flags g) g - rise (flags g) g g
def readRow : ℕ → ℕ
  | 0 => slack 0
  | g + 1 => slack (g + 1)
theorem readRow_eq (g : ℕ) : readRow g = slack g := by cases g <;> rfl
def total (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => total a k + readRow (a + k)
def pass (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => pass a k && decide (3 * (a + k) + 280 < total (a + k - 15) 15)
theorem sqBits_mem {u g : ℕ} (pos : 0 < u) (le : u ≤ g) :
    (sqBits g).testBit (u * u) = true := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [sqBits, Nat.testBit_or]
    by_cases hi : u ≤ g
    · simp [ih hi]
    have eq : u = g + 1 := by omega
    rw [eq, Nat.testBit_shiftLeft]
    simp [Nat.testBit_zero]
theorem disk_sorted {u v g : ℕ} (pos : 0 < u) (uv : u ≤ v) (le : v ≤ g) :
    (disk g).testBit (v * v + u * u) = true := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [disk, Nat.testBit_or]
    by_cases hi : v ≤ g
    · simp [ih hi]
    have eq : v = g + 1 := by omega
    rw [← eq, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, sqBits_mem pos uv]
    simp
theorem disk_mem {u v g : ℕ} (hu : u ∈ Ico 1 g) (hv : v ∈ Ico 1 g) :
    (disk (g - 1)).testBit (u * u + v * v) = true := by
  rw [mem_Ico] at hu hv
  rcases le_total u v with h | h
  · rw [add_comm]
    exact disk_sorted hu.1 h (by omega)
  exact disk_sorted hv.1 h (by omega)
theorem hit_le {g r : ℕ} (pos : 0 < r) (le : r ≤ g) :
    (hit (flags g) r : ℤ) ≤ turnHit g r := by
  unfold turnHit
  split
  · unfold hit
    omega
  rename_i h
  push Not at h
  obtain ⟨u, hu, v, hv, eq⟩ := h pos le
  have natural : u * u + v * v = g * g + r * r := by
    simp only [sq] at eq
    exact_mod_cast eq
  have good : ((flags g >>> (r * r)) : ℕ).testBit 0 = true := by
    rw [Nat.testBit_shiftRight, Nat.add_zero, flags, Nat.testBit_shiftRight, ← natural]
    exact disk_mem hu hv
  rw [Nat.testBit_zero, decide_eq_true_eq] at good
  simp [hit, good]
theorem pop_le (g : ℕ) {k : ℕ} (h : k ≤ g) :
    (pop (flags g) k : ℤ) ≤ turnP g k := by
  induction k with
  | zero => simp [pop, turnP]
  | succ k ih =>
    rw [pop, Nat.cast_add, turnP, sum_range_succ]
    exact add_le_add (ih (by omega)) (hit_le (by omega) h)
theorem rise_bound (f g : ℕ) {j k : ℕ} (lo : j ≤ k) (hi : k ≤ g) :
    pop f k + pop f (g - k) ≤ pop f j + pop f (g - j) + rise f g k := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    rw [this, rise]
    omega
  | succ k ih =>
    by_cases e : j = k + 1
    · rw [e]
      omega
    have h := ih (by omega) (by omega)
    have step : pop f (g - k) = pop f (g - (k + 1)) + hit f (g - k) := by
      have eq : g - k = (g - (k + 1)) + 1 := by omega
      rw [eq, pop]
    rw [pop, rise]
    omega
theorem slack_le (g j : ℕ) (h : j ≤ g) :
    (slack g : ℤ) ≤ turnP g j + turnP g (g - j) := by
  have a := pop_le g h
  have b := pop_le g (Nat.sub_le g j)
  have c := rise_bound (flags g) g h le_rfl
  unfold slack
  omega
theorem total_eq (a k : ℕ) :
    (total a k : ℤ) = ∑ i ∈ range k, (slack (a + i) : ℤ) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, readRow_eq, Nat.cast_add, sum_range_succ, ih]
theorem pass_spec {a k n : ℕ} (ok : pass a k = true) (lo : a ≤ n) (hi : n < a + k) :
    3 * n + 280 < total (n - 15) 15 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases e : n = a + k
    · rw [e]
      exact ok.2
    exact ih ok.1 (by omega)
theorem exclude {a k n : ℕ} {p : Equiv.Perm (Fin n)} (ok : pass a k = true)
    (size : 15 < n) (lo : a ≤ n) (hi : n < a + k)
    (best : p ∈ opt n) : Fin.revPerm * p * Fin.revPerm ≠ p := by
  intro hp
  have bad := turn_fifteen (A := fun g => slack g) hp best size
    (fun g _ j h => slack_le g j h)
  rw [sum_Ico_eq_sum_range, show n - (n - 15) = 15 by omega, ← total_eq] at bad
  have h := pass_spec ok lo hi
  omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem band79 : pass 79 101 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem band180 : pass 180 70 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem band250 : pass 250 50 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem band300 : pass 300 35 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem band335 : pass 335 25 = true := by decide +kernel
theorem small {n : ℕ} {p : Equiv.Perm (Fin n)} (lo : 79 ≤ n) (hi : n < 360)
    (best : p ∈ opt n) : Fin.revPerm * p * Fin.revPerm ≠ p := by
  by_cases q180 : n < 180
  · exact exclude band79 (by omega) (by omega) (by omega) best
  by_cases q250 : n < 250
  · exact exclude band180 (by omega) (by omega) (by omega) best
  by_cases q300 : n < 300
  · exact exclude band250 (by omega) (by omega) (by omega) best
  by_cases q335 : n < 335
  · exact exclude band300 (by omega) (by omega) (by omega) best
  exact exclude band335 (by omega) (by omega) (by omega) best
end RookProof.TurnCheck

open Finset OMA.S_oeis_a320574
namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

variable {n a b c d k : ℕ} {p : Equiv.Perm (Fin n)} {x y : Fin n} {T : Finset (Fin n)}

def fresh (p : Equiv.Perm (Fin n)) (x : Fin n) (T : Finset (Fin n)) (y : Fin n) :=
  (T.erase (p⁻¹ y)).image (probe p x y) \ marks p

theorem fresh_three (hp : Fin.revPerm * p * Fin.revPerm = p)
    (best : p ∈ opt n) (hx : x.rev ≠ x) (hy : y.rev ≠ y) (hne : y ≠ p x.rev)
    (out : x ∉ T) : (fresh p x T y).card ≤ 3 := by
  let b := p⁻¹ y
  have by' : p b = y := p.apply_symm_apply y
  have xb : x.rev ≠ b := by
    intro h
    exact hne (by rw [h, by'])
  have sep : Separate Fin.revPerm x b := by
    refine ⟨hx, xb, ?_, ?_⟩
    · intro h
      apply xb
      rw [← h, Fin.revPerm_apply, Fin.rev_rev]
    · intro h
      apply hy
      have e := congrArg p h
      simpa [turn_rev hp, by'] using e
  let L := (T.erase b).image (probe p x y) \ marks p
  have hL : L.card ≤ 3 := by
    have h := probe_bound (halfturn hp) sep best (T.erase b)
      (fun h => out (mem_erase.mp h).2) (notMem_erase _ _)
    rwa [by'] at h
  exact hL

theorem fresh_all (hp : Fin.revPerm * p * Fin.revPerm = p)
    (best : p ∈ opt n) (hx : x.rev ≠ x) (out : x ∉ T) :
    (univ.biUnion (fresh p x T)).card ≤ 3*n + 2*T.card := by
  let E := turnBad p x univ
  have hE : E.card ≤ 2 := turn_bad_two p x univ
  have main : ((univ \ E).biUnion (fresh p x T)).card ≤ n*3 := by
    apply card_biUnion_le.trans
    have sz : (univ \ E).card ≤ n := (card_le_card sdiff_subset).trans (by simp)
    apply le_trans _ (Nat.mul_le_mul_right 3 sz)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    have h : ¬ (y.rev = y ∨ y = p x.rev) :=
      fun bad => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
    exact fresh_three hp best hx (not_or.mp h).1 (not_or.mp h).2 out
  have rest : (E.biUnion (fresh p x T)).card ≤ 2*T.card := by
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right _ hE)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y _
    exact (card_le_card sdiff_subset).trans (card_image_le.trans (card_le_card (erase_subset _ _)))
  have split : univ.biUnion (fresh p x T) =
      (univ \ E).biUnion (fresh p x T) ∪ E.biUnion (fresh p x T) := by
    rw [← union_biUnion, sdiff_union_of_subset (subset_univ _)]
  rw [split,mul_comm 3]
  exact (card_union_le ..).trans (Nat.add_le_add main rest)


theorem side_exists (j : Fin n) (pos : 0 < d) (size : 2*d < n) :
    ∃ y : Fin n, y ≠ j ∧ Nat.dist y.val j.val = d := by
  by_cases h : d ≤ j.val
  · refine ⟨⟨j.val-d,by omega⟩, ?_, ?_⟩
    · intro e
      have t := congrArg Fin.val e
      dsimp at t
      omega
    · simp only [Nat.dist]
      omega
  · refine ⟨⟨j.val+d,by omega⟩, ?_, ?_⟩
    · intro e
      have t := congrArg Fin.val e
      dsimp at t
      omega
    · simp only [Nat.dist]
      omega

def rows (n a b k : ℕ) :=
  (univ : Finset (Fin n)).filter (fun i => ∃ g ∈ Ico a b, i.val = k*g)

theorem rows_le : (rows n a b k).card ≤ b-a := by
  have s : (rows n a b k).image Fin.val ⊆ (Ico a b).image (fun g => k*g) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨g,hg,e⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨g,hg,e.symm⟩
  have h := (card_le_card s).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h

end RookProof.Slab

namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

variable {n a b c d k m g : ℕ} {p : Equiv.Perm (Fin n)} {i j : Fin n}

def axis (p : Equiv.Perm (Fin n)) (a m k : ℕ) :=
  ((range k) ×ˢ turnPairs m (m-a)).image fun t =>
    let x := t.1 + k*t.2.1.val
    let y := t.1 + k*t.2.2.val
    if h : x < n ∧ y < n then len p ⟨x,h.1⟩ ⟨y,h.2⟩ else 0

theorem axis_card :
    (axis p a m k).card ≤ k * turnGap (m-a) := by
  apply card_image_le.trans
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (turn_gap_card _)

theorem direct_axis (big : n ≤ k*m) (pos : 0 < k) (low : 0 < a)
    (le : a ≤ g) (gap : j.val = i.val + k*g) (ord : i.val ≤ j.rev.val) :
    len p i j ∈ axis p a m k := by
  let u := i.val / k
  let v := u + g
  let r := i.val % k
  have small : r < k := Nat.mod_lt i.val pos
  have ie : r + k*u = i.val := Nat.mod_add_div _ _
  have je : r + k*v = j.val := by
    rw [gap, ← ie]
    unfold v
    rw [Nat.mul_add]
    omega
  rw [Fin.val_rev] at ord
  have both : u + v < m := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    rw [Nat.mul_add]
    omega
  let U : Fin m := ⟨u,by omega⟩
  let V : Fin m := ⟨v,lt_of_le_of_lt (Nat.le_add_left v u) both⟩
  have pair : (U,V) ∈ turnPairs m (m-a) := by
    simp only [turnPairs,rankPairs,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.val_rev,U,V]
    unfold v at *
    omega
  refine mem_image.mpr ⟨(r,U,V),mem_product.mpr ⟨mem_range.mpr small,pair⟩,?_⟩
  dsimp only [U,V]
  simp [ie,je]


theorem axis_ordered (hp : Fin.revPerm * p * Fin.revPerm = p)
    (big : n ≤ k*m) (pos : 0 < k) (low : 0 < a) (le : a ≤ g)
    (gap : j.val = i.val + k*g) : len p i j ∈ axis p a m k := by
  by_cases h : i.val ≤ j.rev.val
  · exact direct_axis big pos low le gap h
  have h' : len p j.rev i.rev ∈ axis p a m k := by
    rw [Fin.val_rev] at h
    apply direct_axis big pos low le
    · simp only [Fin.val_rev]
      omega
    · simp only [Fin.rev_rev,Fin.val_rev]
      omega
  rwa [show len p j.rev i.rev = len p i j from
    ((halfturn hp).same j i).trans (len_comm p j i)] at h'

theorem axis_cover (hp : Fin.revPerm * p * Fin.revPerm = p)
    (big : n ≤ k*m) (pos : 0 < k) (low : 0 < a) (le : a ≤ g)
    (gap : Nat.dist i.val j.val = k*g) : len p i j ∈ axis p a m k := by
  unfold Nat.dist at gap
  rcases le_total i.val j.val with h|h
  · exact axis_ordered hp big pos low le (by omega)
  rw [len_comm]
  exact axis_ordered hp big pos low le (by omega)

end RookProof.Slab

namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

variable {n a b c d k m g q : ℕ} {p : Equiv.Perm (Fin n)} {i j : Fin n}

def factor (k : ℕ) := ∀ u v : ℕ, k^2 ∣ u^2+v^2 → k ∣ u ∧ k ∣ v

theorem factor23 (h : 1 ≤ k ∧ k ≤ 3) : factor k := by
  intro u v hd
  have red (r : ℕ) (d : r ∣ k^2) : ((u%r)^2+(v%r)^2)%r = 0 := by
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd (dvd_trans d hd)
  obtain ⟨hl,hr⟩ := h
  interval_cases k
  · simp
  · have := red 4 (by decide)
    have tests : ∀ x y : Fin 4, ((x.val)^2+(y.val)^2)%4 = 0 →
        x.val % 2 = 0 ∧ y.val % 2 = 0 := by decide +kernel
    have H := tests ⟨u%4,by omega⟩ ⟨v%4,by omega⟩ this
    dsimp at H
    omega
  · have := red 3 (by decide)
    have tests : ∀ x y : Fin 3, ((x.val)^2+(y.val)^2)%3 = 0 →
        x.val = 0 ∧ y.val = 0 := by decide +kernel
    have H := tests ⟨u%3,by omega⟩ ⟨v%3,by omega⟩ this
    dsimp at H
    omega

def large (a q : ℕ) := ∀ u v : ℕ, 0 < u → 0 < v → u^2 + v^2 = q → a ≤ u ∨ a ≤ v
def label (k q : ℕ) : ℤ := ↑(k^2*q)


theorem prior (hp : Fin.revPerm * p * Fin.revPerm = p)
    (big : n ≤ k*m) (pos : 0 < k) (low : 0 < a)
    (fac : factor k) (wide : large a q) (old : label k q ∈ marks p) :
    label k q ∈ axis p a m k ∪ axis p⁻¹ a m k := by
  obtain ⟨i,j,ne,e⟩ := mem_marks.mp old
  have eq : (Nat.dist i.val j.val)^2 + (Nat.dist (p i).val (p j).val)^2 = k^2*q := by
    have h := e
    unfold label len at h
    rw [← rank_dist_square, ← rank_dist_square] at h
    exact_mod_cast h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := fac _ _ ⟨q,eq⟩
  rw [hu,hv,mul_pow,mul_pow,← mul_add] at eq
  have split := wide u v (by
    have : i.val ≠ j.val := fun h => ne (Fin.ext h)
    by_contra! bad
    rw [show u = 0 by omega, mul_zero] at hu
    unfold Nat.dist at hu
    omega) (by
    have : (p i).val ≠ (p j).val := fun h => ne (p.injective (Fin.ext h))
    by_contra! bad
    rw [show v = 0 by omega, mul_zero] at hv
    unfold Nat.dist at hv
    omega) (Nat.eq_of_mul_eq_mul_left (by positivity) eq)
  rw [← e]
  rcases split with le|le
  · exact mem_union_left _ (axis_cover hp big pos low le hu)
  rw [← turn_len_inv]
  exact mem_union_right _ (axis_cover (turn_inverse hp) big pos low le hv)

end RookProof.Slab

namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

variable {n a b c d k m g q : ℕ} {p : Equiv.Perm (Fin n)} {x : Fin n}

def trial (a b c q : ℕ) :=
  ∃ g d : ℕ, a ≤ g ∧ g < b ∧ 0 < d ∧ d ≤ c ∧ g^2+d^2 = q

theorem place (pos : 0 < k) (fit : k*(b-1) < n)
    (size : 2*(k*c) < n) (edge : x.val = 0) (use : trial a b c q)
    (absent : label k q ∉ marks p) :
    label k q ∈ univ.biUnion (fresh p x (rows n a b k)) := by
  obtain ⟨g,d,hg,gt,hd,dc,rfl⟩ := use
  have small : k*g < n := (Nat.mul_le_mul_left k (by omega : g ≤ b-1)).trans_lt fit
  let i : Fin n := ⟨k*g,small⟩
  have mem : i ∈ rows n a b k :=
    mem_filter.mpr ⟨mem_univ _, g, mem_Ico.mpr ⟨hg,gt⟩, rfl⟩
  obtain ⟨y,ne,dist⟩ := side_exists (p i) (Nat.mul_pos pos hd)
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k dc)).trans_lt size)
  have diff : i ≠ p⁻¹ y := by
    intro eq
    exact ne (by rw [eq]; simp)
  refine mem_biUnion.mpr ⟨y,mem_univ _,mem_sdiff.mpr
    ⟨mem_image.mpr ⟨i,mem_erase.mpr ⟨diff,mem⟩,?_⟩,absent⟩⟩
  unfold probe label
  rw [← rank_dist_square y (p i),dist]
  simp only [edge,i,Nat.cast_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  ring


theorem price (hp : Fin.revPerm * p * Fin.revPerm = p) (best : p ∈ opt n)
    (hn : 2 ≤ n) (big : n ≤ k*m) (scale : 1 ≤ k ∧ k ≤ 3)
    (low : 0 < a) (fit : k*(b-1) < n) (size : 2*(k*c) < n)
    (Q : Finset ℕ) (all : ∀ q ∈ Q, large a q ∧ trial a b c q) :
    2*Q.card ≤ k*(m-a+1)^2 + 6*(k*m) + 4*(b-a) := by
  let x : Fin n := ⟨0,by omega⟩
  have hx : x.rev ≠ x := by
    intro e
    have v := congrArg Fin.val e
    simp only [Fin.val_rev,x] at v
    omega
  have pos := scale.1
  have out : x ∉ rows n a b k := by
    intro h
    obtain ⟨g,hg,eq⟩ := (mem_filter.mp h).2
    have : 0 < k*g := Nat.mul_pos pos (low.trans_le (mem_Ico.mp hg).1)
    exact this.ne' eq.symm
  let F := univ.biUnion (fresh p x (rows n a b k))
  have sub : Q.image (label k) ⊆ (axis p a m k ∪ axis p⁻¹ a m k) ∪ F := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨wide,use⟩ := all q hq
    by_cases h : label k q ∈ marks p
    · exact mem_union_left _ (prior hp big pos low (factor23 scale) wide h)
    exact mem_union_right _ (place pos fit size (x := x) rfl use h)
  have inj : Function.Injective (label k) := by
    intro i j hij
    unfold label at hij
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k^2) (Int.ofNat_inj.mp hij)
  have small := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add axis_card axis_card))
      (fresh_all hp best hx out)))
  rw [card_image_of_injective _ inj] at small
  have costs := Nat.mul_le_mul_left k (turnGap_bound (m-a))
  have r := rows_le (n := n) (a := a) (b := b) (k := k)
  linarith only [small,big,costs,r]

end RookProof.Slab

namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

def cut (i : ℕ) := Nat.div (Nat.mul i i) 4
def tree (p a m : ℕ) : ℕ → ℕ
  | 0 => if Nat.beq (Nat.mod a 2) p then 1 else 0
  | j+1 =>
    if Nat.ble m 1 then (if Nat.beq (Nat.mod a 2) p then 1 else 0) else
    let h := m/2
    let b := a+h
    Nat.lor (tree p a h j) (Nat.shiftLeft (tree p b (m-h) j) (cut b-cut a))
def bits (p m : ℕ) := tree p 1 m 13
def pick (r u v i : ℕ) :=
  if Nat.beq (i%2) r then u else if Nat.beq (i%2+1) r then v else 0
def old (r a u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let g := a-1-j
    Nat.lor (old r a u v j) (Nat.shiftRight (pick r u v g) (cut a-cut g))
def added (r a u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let g := a+j
    Nat.lor (added r a u v j) (Nat.shiftLeft (pick r u v g) (cut g-cut a))
def got (a b c r : ℕ) :=
  let smaller := old r a (bits 0 (a-1)) (bits 1 (a-1)) (a*3/10+1)
  let more := added r a (bits 0 c) (bits 1 c) (b-a)
  Nat.xor (Nat.land more smaller) more

variable {p a b c d j m i r x y : ℕ}

theorem cut_eq (i : ℕ) : i^2 = 4*cut i + i%2 := by
  have sq : i^2%4 = i%2 := by
    have test : ∀ k : Fin 4, k.val^2%4 = k.val%2 := by decide +kernel
    have h := test ⟨i%4,by omega⟩
    dsimp at h
    rw [Nat.pow_mod]
    omega
  change i^2 = 4*(i*i/4)+i%2
  rw [← sq,pow_two]
  omega

theorem cut_le (h : i ≤ j) : cut i ≤ cut j := by
  have := Nat.pow_le_pow_left h 2
  rw [cut_eq,cut_eq j] at this
  omega

def entry (p a m i : ℕ) :=
  ∃ z : ℕ, a ≤ z ∧ z < a+m ∧ z%2 = p ∧ cut z = cut a+i

theorem leaf (p a i : ℕ) :
    (if Nat.beq (a%2) p then 1 else 0 : ℕ).testBit i = true ↔ entry p a 1 i := by
  simp only [Nat.beq_eq]
  split
  · rw [← pow_zero (2 : ℕ), Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨a,by omega,by omega,by omega,by omega⟩
    · rintro ⟨z,lo,hi,_,eq⟩
      rw [show z = a by omega] at eq
      omega
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨z,lo,hi,h,_⟩
    omega


theorem tree_bit (pos : 0 < m) (size : m ≤ 2^j) (p a i : ℕ) :
    (tree p a m j).testBit i = true ↔ entry p a m i := by
  induction j generalizing m a i with
  | zero =>
    rw [pow_zero] at size
    rw [show m = 1 by omega,tree]
    exact leaf _ _ _
  | succ j ih =>
    rw [tree]
    by_cases small : m ≤ 1
    · rw [show m = 1 by omega]
      exact leaf _ _ _
    rw [if_neg (by simpa only [Nat.ble_eq] using small : ¬ Nat.ble m 1 = true)]
    change ((tree p a (m/2) j) |||
      ((tree p (a+m/2) (m-m/2) j) <<< (cut (a+m/2)-cut a))).testBit i = true ↔ _
    rw [pow_succ] at size
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih (by omega) (by omega), ih (by omega) (by omega)]
    have base := cut_le (show a ≤ a+m/2 by omega)
    constructor
    · rintro (⟨z,lo,hi,h,e⟩|⟨_,z,lo,hi,h,e⟩)
      · exact ⟨z,lo,by omega,h,e⟩
      · exact ⟨z,by omega,by omega,h,by omega⟩
    · rintro ⟨z,lo,hi,h,e⟩
      by_cases low : z < a+m/2
      · exact Or.inl ⟨z,lo,low,h,e⟩
      have := cut_le (le_of_not_gt low)
      exact Or.inr ⟨by omega,z,by omega,by omega,h,by omega⟩


theorem bits_eq (pos : 0 < m) (size : m ≤ 8192) (p i : ℕ) :
    (bits p m).testBit i = true ↔
      ∃ z : ℕ, 0 < z ∧ z ≤ m ∧ z%2 = p ∧ cut z = i := by
  rw [bits,tree_bit pos (by exact size)]
  unfold entry
  rw [show cut 1 = 0 by decide,zero_add]
  exact exists_congr fun z => by omega

theorem pick_bit (pos : 0 < m) (size : m ≤ 8192) (r g i : ℕ) :
    (pick r (bits 0 m) (bits 1 m) g).testBit i = true ↔
      ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ g%2 + d%2 = r ∧ cut d = i := by
  simp only [pick, Nat.beq_eq]
  split
  · rw [bits_eq pos size]
    exact exists_congr fun d => by omega
  split
  · rw [bits_eq pos size]
    exact exists_congr fun d => by omega
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
  rintro ⟨d,_,_,h,_⟩
  omega

end RookProof.Slab

namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

variable {a b c d g j m i r x y : ℕ}

def value (a r i : ℕ) := 4*(cut a + i)+r

theorem seen (low : 2 ≤ a) (lim : a ≤ 8192)
    (hx : x < a) (hy : 0 < y) (ly : y < a)
    (sum : cut x + cut y = cut a + i) (rem : x%2+y%2 = r) (near : a ≤ x+j) :
    (old r a (bits 0 (a-1)) (bits 1 (a-1)) j).testBit i = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [old]
    change Nat.testBit ((_ : ℕ) ||| ((_ : ℕ) >>> _)) i = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases pre : a ≤ x+j
    · exact Or.inl (ih pre)
    right
    rw [show a-1-j = x by omega, Nat.testBit_shiftRight,
      pick_bit (by omega) (by omega)]
    have := cut_le hx.le
    exact ⟨y,hy,by omega,rem,by omega⟩


theorem near (ord : y ≤ x) (eq : x^2+y^2 = value a r i) :
    a ≤ x+(a*3/10+1) := by
  by_contra! bad
  have small := Nat.pow_le_pow_left (show 10*x+10 ≤ 7*a by omega) 2
  have sub := Nat.pow_le_pow_left ord 2
  unfold value at eq
  have h := cut_eq a
  have z : a%2 < 2 := Nat.mod_lt _ (by decide)
  nlinarith

theorem old_hit (low : 2 ≤ a) (lim : a ≤ 8192) (rem : r ≤ 2)
    (hx : 0 < x) (b1 : x < a) (hy : 0 < y) (b2 : y < a)
    (eq : x^2 + y^2 = value a r i) :
    (old r a (bits 0 (a-1)) (bits 1 (a-1)) (a*3/10+1)).testBit i = true := by
  have en := eq
  rw [cut_eq,cut_eq y,value] at en
  rcases le_total y x with h|h
  · exact seen low lim b1 hy b2 (by omega) (by omega) (near h eq)
  rw [add_comm] at eq
  exact seen low lim b2 hx b1 (by omega) (by omega) (near h eq)

theorem query (pos : 0 < c) (lim : c ≤ 8192)
    (h : (added r a (bits 0 c) (bits 1 c) j).testBit i = true) :
    trial a (a+j) c (value a r i) := by
  induction j with
  | zero => simp [added] at h
  | succ j ih =>
    simp only [added] at h
    change Nat.testBit ((_ : ℕ) ||| ((_ : ℕ) <<< _)) i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨g,d,lo,lt,hd,le,eq⟩ := ih h
      exact ⟨g,d,lo,by omega,hd,le,eq⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pick_bit pos lim] at h
    obtain ⟨le,d,hd,dc,rem,dist⟩ := h
    refine ⟨a+j,d,by omega,by omega,hd,dc,?_⟩
    have := cut_le (show a ≤ a+j by omega)
    rw [cut_eq,cut_eq d,value]
    omega


theorem got_value (low : 2 ≤ a) (ab : a ≤ b) (lim : a ≤ 8192)
    (dc : 0 < c) (cl : c ≤ 8192) (rem : r ≤ 2) (h : (got a b c r).testBit i = true) :
    large a (value a r i) ∧ trial a b c (value a r i) := by
  let s := old r a (bits 0 (a-1)) (bits 1 (a-1)) (a*3/10+1)
  let t := added r a (bits 0 c) (bits 1 c) (b-a)
  change ((t &&& s) ^^^ t).testBit i = true at h
  rw [Nat.testBit_xor,Nat.testBit_and] at h
  have pair : s.testBit i = false ∧ t.testBit i = true := by
    cases ht : t.testBit i <;> cases hs : s.testBit i <;> simp_all
  constructor
  · intro x y hx hy eq
    by_contra! small
    exact Bool.false_ne_true (pair.1.symm.trans (old_hit low lim rem hx small.1 hy small.2 eq))
  · have test := query dc cl pair.2
    rwa [Nat.add_sub_of_le ab] at test

end RookProof.Slab

namespace RookProof.Slab
open Finset OMA.S_oeis_a320574

variable {n a b c d k g m i r x y : ℕ} {p : Equiv.Perm (Fin n)}

def read (a b c r : ℕ) := Quick.tally (got a b c r) (Quick.stripe 17) 16

def labels (a b c r : ℕ) :=
  (got a b c r).bitIndices.toFinset.image (value a r)

theorem read_le : read a b c r ≤ (labels a b c r).card := by
  have inj : Function.Injective (value a r) := by
    intro i j h
    unfold value at h
    omega
  rw [labels, card_image_of_injective _ inj]
  exact Quick.tally_le _ _

theorem disjoint (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) (ne : x ≠ y) :
    Disjoint (labels a b c x) (labels a b c y) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  obtain ⟨i,_,rfl⟩ := mem_image.mp h1
  obtain ⟨j,_,e⟩ := mem_image.mp h2
  unfold value at e
  omega

theorem counted (low : 2 ≤ a) (ab : a ≤ b) (lim : a ≤ 8192)
    (dc : 0 < c) (cl : c ≤ 8192) (rem : r ≤ 2) (h : i ∈ labels a b c r) :
    large a i ∧ trial a b c i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact got_value low ab lim dc cl rem
    (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj))

def Free (l u : ℕ) := ∀ {n : ℕ} {p : Equiv.Perm (Fin n)},
  l ≤ n → n ≤ u → p ∈ opt n → Fin.revPerm * p * Fin.revPerm ≠ p

theorem join {l v u : ℕ} (one : Free l v) (two : Free (v+1) u) : Free l u := by
  intro n p lo hi best
  rcases le_or_gt n v with h|h
  · exact one lo h best
  exact two h hi best


theorem span (a b c k m X Y Z : ℕ) {l u : ℕ}
    (zero : read a b c 0 = X) (one : read a b c 1 = Y) (two : read a b c 2 = Z)
    (h : 2 ≤ l ∧ u ≤ k*m ∧ (1 ≤ k ∧ k ≤ 3) ∧ 2 ≤ a ∧ a ≤ b ∧ a ≤ 8192 ∧
      0 < c ∧ c ≤ 8192 ∧ k*(b-1) < l ∧ 2*(k*c) < l ∧
      k*(m-a+1)^2 + 6*(k*m) + 4*(b-a) < 2*(X+Y+Z)) :
    Free l u := by
  intro n p lo hi best hp
  obtain ⟨base,big,scale,low,ab,lim,dc,cl,fit,size,gap⟩ := h
  let S := labels a b c
  have bound := price hp best (base.trans lo) (hi.trans big) scale
    (by omega : 0 < a) (fit.trans_le lo) (size.trans_le lo)
    (S 0 ∪ S 1 ∪ S 2) (by
      intro q hq
      rw [mem_union,mem_union] at hq
      rcases hq with (h|h)|h
      · exact counted low ab lim dc cl (r := 0) (by decide) h
      · exact counted low ab lim dc cl (r := 1) (by decide) h
      · exact counted low ab lim dc cl (r := 2) (by decide) h)
  have D (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) (ne : x ≠ y) :
      Disjoint (S x) (S y) := disjoint x y hx hy ne
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨D 0 2 (by decide) (by decide) (by decide),D 1 2 (by decide) (by decide) (by decide)⟩),
    card_union_of_disjoint (D 0 1 (by decide) (by decide) (by decide))] at bound
  have check : X+Y+Z ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [← zero,← one,← two]
    exact Nat.add_le_add (Nat.add_le_add read_le read_le) read_le
  exact (not_lt_of_ge (Nat.mul_le_mul_left 2 check)) (bound.trans_lt gap)

end RookProof.Slab

namespace RookProof.Slab

theorem ticket (a b c k m : ℕ) {l u : ℕ}
    (h : 2 ≤ l ∧ u ≤ k*m ∧ (1 ≤ k ∧ k ≤ 3) ∧ 2 ≤ a ∧ a ≤ b ∧ a ≤ 8192 ∧
      0 < c ∧ c ≤ 8192 ∧ k*(b-1) < l ∧ 2*(k*c) < l ∧
      k*(m-a+1)^2 + 6*(k*m) + 4*(b-a) <
      2*(read a b c 0 + read a b c 1 + read a b c 2) := by decide +kernel) :
    Free l u := span a b c k m _ _ _ rfl rfl rfl h

def cert_win360 : RookProof.Checked (Free 360 383) := ⟨ticket 303 360 179 1 383⟩
theorem win360 : Free 360 383 := cert_win360.proof
def cert_win384 : RookProof.Checked (Free 384 409) := ⟨ticket 323 384 191 1 409⟩
theorem win384 : Free 384 409 := cert_win384.proof
def cert_win410 : RookProof.Checked (Free 410 438) := ⟨ticket 345 410 204 1 438⟩
theorem win410 : Free 410 438 := cert_win410.proof
def cert_win439 : RookProof.Checked (Free 439 470) := ⟨ticket 369 439 219 1 470⟩
theorem win439 : Free 439 470 := cert_win439.proof
def cert_win471 : RookProof.Checked (Free 471 504) := ⟨ticket 396 471 235 1 504⟩
theorem win471 : Free 471 504 := cert_win471.proof
def cert_win505 : RookProof.Checked (Free 505 542) := ⟨ticket 425 505 252 1 542⟩
theorem win505 : Free 505 542 := cert_win505.proof
def cert_win543 : RookProof.Checked (Free 543 583) := ⟨ticket 457 543 271 1 583⟩
theorem win543 : Free 543 583 := cert_win543.proof
def cert_win584 : RookProof.Checked (Free 584 627) := ⟨ticket 491 584 291 1 627⟩
theorem win584 : Free 584 627 := cert_win584.proof
def cert_win628 : RookProof.Checked (Free 628 675) := ⟨ticket 528 628 313 1 675⟩
theorem win628 : Free 628 675 := cert_win628.proof
def cert_win676 : RookProof.Checked (Free 676 727) := ⟨ticket 568 676 337 1 727⟩
theorem win676 : Free 676 727 := cert_win676.proof
def cert_win728 : RookProof.Checked (Free 728 784) := ⟨ticket 612 728 363 1 784⟩
theorem win728 : Free 728 784 := cert_win728.proof
def cert_win785 : RookProof.Checked (Free 785 846) := ⟨ticket 660 785 392 1 846⟩
theorem win785 : Free 785 846 := cert_win785.proof
def cert_win847 : RookProof.Checked (Free 847 913) := ⟨ticket 712 847 423 1 913⟩
theorem win847 : Free 847 913 := cert_win847.proof
def cert_win914 : RookProof.Checked (Free 914 986) := ⟨ticket 768 914 456 1 986⟩
theorem win914 : Free 914 986 := cert_win914.proof
def cert_win987 : RookProof.Checked (Free 987 1065) := ⟨ticket 830 987 493 1 1065⟩
theorem win987 : Free 987 1065 := cert_win987.proof
def cert_win1066 : RookProof.Checked (Free 1066 1150) := ⟨ticket 896 1066 532 1 1150⟩
theorem win1066 : Free 1066 1150 := cert_win1066.proof
def cert_win1151 : RookProof.Checked (Free 1151 1242) := ⟨ticket 967 1151 575 1 1242⟩
theorem win1151 : Free 1151 1242 := cert_win1151.proof
def cert_win1243 : RookProof.Checked (Free 1243 1341) := ⟨ticket 1045 1243 621 1 1341⟩
theorem win1243 : Free 1243 1341 := cert_win1243.proof
def cert_win1342 : RookProof.Checked (Free 1342 1448) := ⟨ticket 1128 1342 670 1 1448⟩
theorem win1342 : Free 1342 1448 := cert_win1342.proof
def cert_win1449 : RookProof.Checked (Free 1449 1564) := ⟨ticket 1218 1449 724 1 1564⟩
theorem win1449 : Free 1449 1564 := cert_win1449.proof
def cert_win1565 : RookProof.Checked (Free 1565 1689) := ⟨ticket 1315 1565 782 1 1689⟩
theorem win1565 : Free 1565 1689 := cert_win1565.proof
def cert_win1690 : RookProof.Checked (Free 1690 1823) := ⟨ticket 1420 1690 844 1 1823⟩
theorem win1690 : Free 1690 1823 := cert_win1690.proof
def cert_win1824 : RookProof.Checked (Free 1824 1968) := ⟨ticket 1533 1824 911 1 1968⟩
theorem win1824 : Free 1824 1968 := cert_win1824.proof
def cert_win1969 : RookProof.Checked (Free 1969 2124) := ⟨ticket 1654 1969 984 1 2124⟩
theorem win1969 : Free 1969 2124 := cert_win1969.proof
def cert_win2125 : RookProof.Checked (Free 2125 2291) := ⟨ticket 1785 2125 1062 1 2291⟩
theorem win2125 : Free 2125 2291 := cert_win2125.proof
def cert_win2292 : RookProof.Checked (Free 2292 2322) := ⟨ticket 1055 1146 572 2 1161⟩
theorem win2292 : Free 2292 2322 := cert_win2292.proof
def cert_win2323 : RookProof.Checked (Free 2323 2356) := ⟨ticket 1070 1162 580 2 1178⟩
theorem win2323 : Free 2323 2356 := cert_win2323.proof
def cert_win2357 : RookProof.Checked (Free 2357 2392) := ⟨ticket 1085 1179 589 2 1196⟩
theorem win2357 : Free 2357 2392 := cert_win2357.proof
def cert_win2393 : RookProof.Checked (Free 2393 2428) := ⟨ticket 1102 1197 598 2 1214⟩
theorem win2393 : Free 2393 2428 := cert_win2393.proof
def cert_win2429 : RookProof.Checked (Free 2429 2466) := ⟨ticket 1118 1215 607 2 1233⟩
theorem win2429 : Free 2429 2466 := cert_win2429.proof
def cert_win2467 : RookProof.Checked (Free 2467 2504) := ⟨ticket 1136 1234 616 2 1252⟩
theorem win2467 : Free 2467 2504 := cert_win2467.proof
def cert_win2505 : RookProof.Checked (Free 2505 2544) := ⟨ticket 1153 1253 626 2 1272⟩
theorem win2505 : Free 2505 2544 := cert_win2505.proof
def cert_win2545 : RookProof.Checked (Free 2545 2586) := ⟨ticket 1172 1273 636 2 1293⟩
theorem win2545 : Free 2545 2586 := cert_win2545.proof
def cert_win2587 : RookProof.Checked (Free 2587 2628) := ⟨ticket 1191 1294 646 2 1314⟩
theorem win2587 : Free 2587 2628 := cert_win2587.proof
def cert_win2629 : RookProof.Checked (Free 2629 2672) := ⟨ticket 1210 1315 657 2 1336⟩
theorem win2629 : Free 2629 2672 := cert_win2629.proof
def cert_win2673 : RookProof.Checked (Free 2673 2718) := ⟨ticket 1231 1337 668 2 1359⟩
theorem win2673 : Free 2673 2718 := cert_win2673.proof
def cert_win2719 : RookProof.Checked (Free 2719 2766) := ⟨ticket 1252 1360 679 2 1383⟩
theorem win2719 : Free 2719 2766 := cert_win2719.proof
def cert_win2767 : RookProof.Checked (Free 2767 2814) := ⟨ticket 1274 1384 691 2 1407⟩
theorem win2767 : Free 2767 2814 := cert_win2767.proof
def cert_win2815 : RookProof.Checked (Free 2815 2864) := ⟨ticket 1296 1408 703 2 1432⟩
theorem win2815 : Free 2815 2864 := cert_win2815.proof
def cert_win2865 : RookProof.Checked (Free 2865 2916) := ⟨ticket 1319 1433 716 2 1458⟩
theorem win2865 : Free 2865 2916 := cert_win2865.proof
def cert_win2917 : RookProof.Checked (Free 2917 2970) := ⟨ticket 1343 1459 729 2 1485⟩
theorem win2917 : Free 2917 2970 := cert_win2917.proof
def cert_win2971 : RookProof.Checked (Free 2971 3026) := ⟨ticket 1368 1486 742 2 1513⟩
theorem win2971 : Free 2971 3026 := cert_win2971.proof
def cert_win3027 : RookProof.Checked (Free 3027 3084) := ⟨ticket 1393 1514 756 2 1542⟩
theorem win3027 : Free 3027 3084 := cert_win3027.proof
def cert_win3085 : RookProof.Checked (Free 3085 3144) := ⟨ticket 1420 1543 771 2 1572⟩
theorem win3085 : Free 3085 3144 := cert_win3085.proof
def cert_win3145 : RookProof.Checked (Free 3145 3206) := ⟨ticket 1448 1573 786 2 1603⟩
theorem win3145 : Free 3145 3206 := cert_win3145.proof
def cert_win3207 : RookProof.Checked (Free 3207 3270) := ⟨ticket 1476 1604 801 2 1635⟩
theorem win3207 : Free 3207 3270 := cert_win3207.proof
def cert_win3271 : RookProof.Checked (Free 3271 3336) := ⟨ticket 1506 1636 817 2 1668⟩
theorem win3271 : Free 3271 3336 := cert_win3271.proof
def cert_win3337 : RookProof.Checked (Free 3337 3404) := ⟨ticket 1536 1669 834 2 1702⟩
theorem win3337 : Free 3337 3404 := cert_win3337.proof
def cert_win3405 : RookProof.Checked (Free 3405 3474) := ⟨ticket 1567 1703 851 2 1737⟩
theorem win3405 : Free 3405 3474 := cert_win3405.proof
def cert_win3475 : RookProof.Checked (Free 3475 3546) := ⟨ticket 1599 1738 868 2 1773⟩
theorem win3475 : Free 3475 3546 := cert_win3475.proof
def cert_win3547 : RookProof.Checked (Free 3547 3620) := ⟨ticket 1633 1774 886 2 1810⟩
theorem win3547 : Free 3547 3620 := cert_win3547.proof
def cert_win3621 : RookProof.Checked (Free 3621 3696) := ⟨ticket 1667 1811 905 2 1848⟩
theorem win3621 : Free 3621 3696 := cert_win3621.proof
def cert_win3697 : RookProof.Checked (Free 3697 3776) := ⟨ticket 1702 1849 924 2 1888⟩
theorem win3697 : Free 3697 3776 := cert_win3697.proof
def cert_win3777 : RookProof.Checked (Free 3777 3858) := ⟨ticket 1738 1889 944 2 1929⟩
theorem win3777 : Free 3777 3858 := cert_win3777.proof
def cert_win3859 : RookProof.Checked (Free 3859 3942) := ⟨ticket 1776 1930 964 2 1971⟩
theorem win3859 : Free 3859 3942 := cert_win3859.proof
def cert_win3943 : RookProof.Checked (Free 3943 4028) := ⟨ticket 1815 1972 985 2 2014⟩
theorem win3943 : Free 3943 4028 := cert_win3943.proof
def cert_win4029 : RookProof.Checked (Free 4029 4118) := ⟨ticket 1854 2015 1007 2 2059⟩
theorem win4029 : Free 4029 4118 := cert_win4029.proof
def cert_win4119 : RookProof.Checked (Free 4119 4210) := ⟨ticket 1896 2060 1029 2 2105⟩
theorem win4119 : Free 4119 4210 := cert_win4119.proof
def cert_win4211 : RookProof.Checked (Free 4211 4306) := ⟨ticket 1938 2106 1052 2 2153⟩
theorem win4211 : Free 4211 4306 := cert_win4211.proof
def cert_win4307 : RookProof.Checked (Free 4307 4404) := ⟨ticket 1982 2154 1076 2 2202⟩
theorem win4307 : Free 4307 4404 := cert_win4307.proof
def cert_win4405 : RookProof.Checked (Free 4405 4506) := ⟨ticket 2027 2203 1101 2 2253⟩
theorem win4405 : Free 4405 4506 := cert_win4405.proof
def cert_win4507 : RookProof.Checked (Free 4507 4610) := ⟨ticket 2074 2254 1126 2 2305⟩
theorem win4507 : Free 4507 4610 := cert_win4507.proof
def cert_win4611 : RookProof.Checked (Free 4611 4718) := ⟨ticket 2122 2306 1152 2 2359⟩
theorem win4611 : Free 4611 4718 := cert_win4611.proof
def cert_win4719 : RookProof.Checked (Free 4719 4828) := ⟨ticket 2172 2360 1179 2 2414⟩
theorem win4719 : Free 4719 4828 := cert_win4719.proof
def cert_win4829 : RookProof.Checked (Free 4829 4942) := ⟨ticket 2222 2415 1207 2 2471⟩
theorem win4829 : Free 4829 4942 := cert_win4829.proof
def cert_win4943 : RookProof.Checked (Free 4943 5060) := ⟨ticket 2275 2472 1235 2 2530⟩
theorem win4943 : Free 4943 5060 := cert_win4943.proof
def cert_slb5061_0 : RookProof.Checked (read 2329 2531 1265 0 = 22814) := ⟨by decide +kernel⟩
theorem slb5061_0 : read 2329 2531 1265 0 = 22814 := cert_slb5061_0.proof
def cert_slb5061_1 : RookProof.Checked (read 2329 2531 1265 1 = 41200) := ⟨by decide +kernel⟩
theorem slb5061_1 : read 2329 2531 1265 1 = 41200 := cert_slb5061_1.proof
def cert_slb5061_2 : RookProof.Checked (read 2329 2531 1265 2 = 21289) := ⟨by decide +kernel⟩
theorem slb5061_2 : read 2329 2531 1265 2 = 21289 := cert_slb5061_2.proof
def cert_win5061 : RookProof.Checked (Free 5061 5182) := ⟨span 2329 2531 1265 2 2591 22814 41200 21289 slb5061_0 slb5061_1 slb5061_2 (by decide +kernel)⟩
theorem win5061 : Free 5061 5182 := cert_win5061.proof
def cert_slb5183_0 : RookProof.Checked (read 2385 2592 1295 0 = 23700) := ⟨by decide +kernel⟩
theorem slb5183_0 : read 2385 2592 1295 0 = 23700 := cert_slb5183_0.proof
def cert_slb5183_1 : RookProof.Checked (read 2385 2592 1295 1 = 43098) := ⟨by decide +kernel⟩
theorem slb5183_1 : read 2385 2592 1295 1 = 43098 := cert_slb5183_1.proof
def cert_slb5183_2 : RookProof.Checked (read 2385 2592 1295 2 = 22419) := ⟨by decide +kernel⟩
theorem slb5183_2 : read 2385 2592 1295 2 = 22419 := cert_slb5183_2.proof
def cert_win5183 : RookProof.Checked (Free 5183 5306) := ⟨span 2385 2592 1295 2 2653 23700 43098 22419 slb5183_0 slb5183_1 slb5183_2 (by decide +kernel)⟩
theorem win5183 : Free 5183 5306 := cert_win5183.proof
def cert_slb5307_0 : RookProof.Checked (read 2442 2654 1326 0 = 24957) := ⟨by decide +kernel⟩
theorem slb5307_0 : read 2442 2654 1326 0 = 24957 := cert_slb5307_0.proof
def cert_slb5307_1 : RookProof.Checked (read 2442 2654 1326 1 = 45137) := ⟨by decide +kernel⟩
theorem slb5307_1 : read 2442 2654 1326 1 = 45137 := cert_slb5307_1.proof
def cert_slb5307_2 : RookProof.Checked (read 2442 2654 1326 2 = 23263) := ⟨by decide +kernel⟩
theorem slb5307_2 : read 2442 2654 1326 2 = 23263 := cert_slb5307_2.proof
def cert_win5307 : RookProof.Checked (Free 5307 5434) := ⟨span 2442 2654 1326 2 2717 24957 45137 23263 slb5307_0 slb5307_1 slb5307_2 (by decide +kernel)⟩
theorem win5307 : Free 5307 5434 := cert_win5307.proof
def cert_slb5435_0 : RookProof.Checked (read 2501 2718 1358 0 = 25962) := ⟨by decide +kernel⟩
theorem slb5435_0 : read 2501 2718 1358 0 = 25962 := cert_slb5435_0.proof
def cert_slb5435_1 : RookProof.Checked (read 2501 2718 1358 1 = 47128) := ⟨by decide +kernel⟩
theorem slb5435_1 : read 2501 2718 1358 1 = 47128 := cert_slb5435_1.proof
def cert_slb5435_2 : RookProof.Checked (read 2501 2718 1358 2 = 24443) := ⟨by decide +kernel⟩
theorem slb5435_2 : read 2501 2718 1358 2 = 24443 := cert_slb5435_2.proof
def cert_win5435 : RookProof.Checked (Free 5435 5566) := ⟨span 2501 2718 1358 2 2783 25962 47128 24443 slb5435_0 slb5435_1 slb5435_2 (by decide +kernel)⟩
theorem win5435 : Free 5435 5566 := cert_win5435.proof
def cert_slb5567_0 : RookProof.Checked (read 2562 2784 1391 0 = 27205) := ⟨by decide +kernel⟩
theorem slb5567_0 : read 2562 2784 1391 0 = 27205 := cert_slb5567_0.proof
def cert_slb5567_1 : RookProof.Checked (read 2562 2784 1391 1 = 49319) := ⟨by decide +kernel⟩
theorem slb5567_1 : read 2562 2784 1391 1 = 49319 := cert_slb5567_1.proof
def cert_slb5567_2 : RookProof.Checked (read 2562 2784 1391 2 = 25455) := ⟨by decide +kernel⟩
theorem slb5567_2 : read 2562 2784 1391 2 = 25455 := cert_slb5567_2.proof
def cert_win5567 : RookProof.Checked (Free 5567 5702) := ⟨span 2562 2784 1391 2 2851 27205 49319 25455 slb5567_0 slb5567_1 slb5567_2 (by decide +kernel)⟩
theorem win5567 : Free 5567 5702 := cert_win5567.proof
def cert_slb5703_0 : RookProof.Checked (read 2624 2852 1425 0 = 28637) := ⟨by decide +kernel⟩
theorem slb5703_0 : read 2624 2852 1425 0 = 28637 := cert_slb5703_0.proof
def cert_slb5703_1 : RookProof.Checked (read 2624 2852 1425 1 = 51789) := ⟨by decide +kernel⟩
theorem slb5703_1 : read 2624 2852 1425 1 = 51789 := cert_slb5703_1.proof
def cert_slb5703_2 : RookProof.Checked (read 2624 2852 1425 2 = 26715) := ⟨by decide +kernel⟩
theorem slb5703_2 : read 2624 2852 1425 2 = 26715 := cert_slb5703_2.proof
def cert_win5703 : RookProof.Checked (Free 5703 5842) := ⟨span 2624 2852 1425 2 2921 28637 51789 26715 slb5703_0 slb5703_1 slb5703_2 (by decide +kernel)⟩
theorem win5703 : Free 5703 5842 := cert_win5703.proof
def cert_slb5843_0 : RookProof.Checked (read 2689 2922 1460 0 = 29769) := ⟨by decide +kernel⟩
theorem slb5843_0 : read 2689 2922 1460 0 = 29769 := cert_slb5843_0.proof
def cert_slb5843_1 : RookProof.Checked (read 2689 2922 1460 1 = 54063) := ⟨by decide +kernel⟩
theorem slb5843_1 : read 2689 2922 1460 1 = 54063 := cert_slb5843_1.proof
def cert_slb5843_2 : RookProof.Checked (read 2689 2922 1460 2 = 28018) := ⟨by decide +kernel⟩
theorem slb5843_2 : read 2689 2922 1460 2 = 28018 := cert_slb5843_2.proof
def cert_win5843 : RookProof.Checked (Free 5843 5986) := ⟨span 2689 2922 1460 2 2993 29769 54063 28018 slb5843_0 slb5843_1 slb5843_2 (by decide +kernel)⟩
theorem win5843 : Free 5843 5986 := cert_win5843.proof
def cert_slb5987_0 : RookProof.Checked (read 2755 2994 1496 0 = 31236) := ⟨by decide +kernel⟩
theorem slb5987_0 : read 2755 2994 1496 0 = 31236 := cert_slb5987_0.proof
def cert_slb5987_1 : RookProof.Checked (read 2755 2994 1496 1 = 56777) := ⟨by decide +kernel⟩
theorem slb5987_1 : read 2755 2994 1496 1 = 56777 := cert_slb5987_1.proof
def cert_slb5987_2 : RookProof.Checked (read 2755 2994 1496 2 = 29388) := ⟨by decide +kernel⟩
theorem slb5987_2 : read 2755 2994 1496 2 = 29388 := cert_slb5987_2.proof
def cert_win5987 : RookProof.Checked (Free 5987 6134) := ⟨span 2755 2994 1496 2 3067 31236 56777 29388 slb5987_0 slb5987_1 slb5987_2 (by decide +kernel)⟩
theorem win5987 : Free 5987 6134 := cert_win5987.proof
def cert_slb6135_0 : RookProof.Checked (read 2823 3068 1533 0 = 32611) := ⟨by decide +kernel⟩
theorem slb6135_0 : read 2823 3068 1533 0 = 32611 := cert_slb6135_0.proof
def cert_slb6135_1 : RookProof.Checked (read 2823 3068 1533 1 = 59464) := ⟨by decide +kernel⟩
theorem slb6135_1 : read 2823 3068 1533 1 = 59464 := cert_slb6135_1.proof
def cert_slb6135_2 : RookProof.Checked (read 2823 3068 1533 2 = 30911) := ⟨by decide +kernel⟩
theorem slb6135_2 : read 2823 3068 1533 2 = 30911 := cert_slb6135_2.proof
def cert_win6135 : RookProof.Checked (Free 6135 6286) := ⟨span 2823 3068 1533 2 3143 32611 59464 30911 slb6135_0 slb6135_1 slb6135_2 (by decide +kernel)⟩
theorem win6135 : Free 6135 6286 := cert_win6135.proof
def cert_slb6287_0 : RookProof.Checked (read 2893 3144 1571 0 = 34186) := ⟨by decide +kernel⟩
theorem slb6287_0 : read 2893 3144 1571 0 = 34186 := cert_slb6287_0.proof
def cert_slb6287_1 : RookProof.Checked (read 2893 3144 1571 1 = 62283) := ⟨by decide +kernel⟩
theorem slb6287_1 : read 2893 3144 1571 1 = 62283 := cert_slb6287_1.proof
def cert_slb6287_2 : RookProof.Checked (read 2893 3144 1571 2 = 32287) := ⟨by decide +kernel⟩
theorem slb6287_2 : read 2893 3144 1571 2 = 32287 := cert_slb6287_2.proof
def cert_win6287 : RookProof.Checked (Free 6287 6444) := ⟨span 2893 3144 1571 2 3222 34186 62283 32287 slb6287_0 slb6287_1 slb6287_2 (by decide +kernel)⟩
theorem win6287 : Free 6287 6444 := cert_win6287.proof
def cert_slb6445_0 : RookProof.Checked (read 2966 3223 1611 0 = 36202) := ⟨by decide +kernel⟩
theorem slb6445_0 : read 2966 3223 1611 0 = 36202 := cert_slb6445_0.proof
def cert_slb6445_1 : RookProof.Checked (read 2966 3223 1611 1 = 65230) := ⟨by decide +kernel⟩
theorem slb6445_1 : read 2966 3223 1611 1 = 65230 := cert_slb6445_1.proof
def cert_slb6445_2 : RookProof.Checked (read 2966 3223 1611 2 = 33509) := ⟨by decide +kernel⟩
theorem slb6445_2 : read 2966 3223 1611 2 = 33509 := cert_slb6445_2.proof
def cert_win6445 : RookProof.Checked (Free 6445 6606) := ⟨span 2966 3223 1611 2 3303 36202 65230 33509 slb6445_0 slb6445_1 slb6445_2 (by decide +kernel)⟩
theorem win6445 : Free 6445 6606 := cert_win6445.proof
def cert_slb6607_0 : RookProof.Checked (read 3040 3304 1651 0 = 37863) := ⟨by decide +kernel⟩
theorem slb6607_0 : read 3040 3304 1651 0 = 37863 := cert_slb6607_0.proof
def cert_slb6607_1 : RookProof.Checked (read 3040 3304 1651 1 = 68622) := ⟨by decide +kernel⟩
theorem slb6607_1 : read 3040 3304 1651 1 = 68622 := cert_slb6607_1.proof
def cert_slb6607_2 : RookProof.Checked (read 3040 3304 1651 2 = 35343) := ⟨by decide +kernel⟩
theorem slb6607_2 : read 3040 3304 1651 2 = 35343 := cert_slb6607_2.proof
def cert_win6607 : RookProof.Checked (Free 6607 6772) := ⟨span 3040 3304 1651 2 3386 37863 68622 35343 slb6607_0 slb6607_1 slb6607_2 (by decide +kernel)⟩
theorem win6607 : Free 6607 6772 := cert_win6607.proof
def cert_slb6773_0 : RookProof.Checked (read 3117 3387 1693 0 = 39563) := ⟨by decide +kernel⟩
theorem slb6773_0 : read 3117 3387 1693 0 = 39563 := cert_slb6773_0.proof
def cert_slb6773_1 : RookProof.Checked (read 3117 3387 1693 1 = 71755) := ⟨by decide +kernel⟩
theorem slb6773_1 : read 3117 3387 1693 1 = 71755 := cert_slb6773_1.proof
def cert_slb6773_2 : RookProof.Checked (read 3117 3387 1693 2 = 36981) := ⟨by decide +kernel⟩
theorem slb6773_2 : read 3117 3387 1693 2 = 36981 := cert_slb6773_2.proof
def cert_win6773 : RookProof.Checked (Free 6773 6944) := ⟨span 3117 3387 1693 2 3472 39563 71755 36981 slb6773_0 slb6773_1 slb6773_2 (by decide +kernel)⟩
theorem win6773 : Free 6773 6944 := cert_win6773.proof
def cert_slb6945_0 : RookProof.Checked (read 3196 3473 1736 0 = 41707) := ⟨by decide +kernel⟩
theorem slb6945_0 : read 3196 3473 1736 0 = 41707 := cert_slb6945_0.proof
def cert_slb6945_1 : RookProof.Checked (read 3196 3473 1736 1 = 75443) := ⟨by decide +kernel⟩
theorem slb6945_1 : read 3196 3473 1736 1 = 75443 := cert_slb6945_1.proof
def cert_slb6945_2 : RookProof.Checked (read 3196 3473 1736 2 = 38635) := ⟨by decide +kernel⟩
theorem slb6945_2 : read 3196 3473 1736 2 = 38635 := cert_slb6945_2.proof
def cert_win6945 : RookProof.Checked (Free 6945 7120) := ⟨span 3196 3473 1736 2 3560 41707 75443 38635 slb6945_0 slb6945_1 slb6945_2 (by decide +kernel)⟩
theorem win6945 : Free 6945 7120 := cert_win6945.proof
def cert_slb7121_0 : RookProof.Checked (read 3277 3561 1780 0 = 43605) := ⟨by decide +kernel⟩
theorem slb7121_0 : read 3277 3561 1780 0 = 43605 := cert_slb7121_0.proof
def cert_slb7121_1 : RookProof.Checked (read 3277 3561 1780 1 = 79024) := ⟨by decide +kernel⟩
theorem slb7121_1 : read 3277 3561 1780 1 = 79024 := cert_slb7121_1.proof
def cert_slb7121_2 : RookProof.Checked (read 3277 3561 1780 2 = 40745) := ⟨by decide +kernel⟩
theorem slb7121_2 : read 3277 3561 1780 2 = 40745 := cert_slb7121_2.proof
def cert_win7121 : RookProof.Checked (Free 7121 7302) := ⟨span 3277 3561 1780 2 3651 43605 79024 40745 slb7121_0 slb7121_1 slb7121_2 (by decide +kernel)⟩
theorem win7121 : Free 7121 7302 := cert_win7121.proof
def cert_slb7303_0 : RookProof.Checked (read 3360 3652 1825 0 = 45851) := ⟨by decide +kernel⟩
theorem slb7303_0 : read 3360 3652 1825 0 = 45851 := cert_slb7303_0.proof
def cert_slb7303_1 : RookProof.Checked (read 3360 3652 1825 1 = 83222) := ⟨by decide +kernel⟩
theorem slb7303_1 : read 3360 3652 1825 1 = 83222 := cert_slb7303_1.proof
def cert_slb7303_2 : RookProof.Checked (read 3360 3652 1825 2 = 42823) := ⟨by decide +kernel⟩
theorem slb7303_2 : read 3360 3652 1825 2 = 42823 := cert_slb7303_2.proof
def cert_win7303 : RookProof.Checked (Free 7303 7488) := ⟨span 3360 3652 1825 2 3744 45851 83222 42823 slb7303_0 slb7303_1 slb7303_2 (by decide +kernel)⟩
theorem win7303 : Free 7303 7488 := cert_win7303.proof
def cert_slb7489_0 : RookProof.Checked (read 3446 3745 1872 0 = 48276) := ⟨by decide +kernel⟩
theorem slb7489_0 : read 3446 3745 1872 0 = 48276 := cert_slb7489_0.proof
def cert_slb7489_1 : RookProof.Checked (read 3446 3745 1872 1 = 86995) := ⟨by decide +kernel⟩
theorem slb7489_1 : read 3446 3745 1872 1 = 86995 := cert_slb7489_1.proof
def cert_slb7489_2 : RookProof.Checked (read 3446 3745 1872 2 = 44688) := ⟨by decide +kernel⟩
theorem slb7489_2 : read 3446 3745 1872 2 = 44688 := cert_slb7489_2.proof
def cert_win7489 : RookProof.Checked (Free 7489 7680) := ⟨span 3446 3745 1872 2 3840 48276 86995 44688 slb7489_0 slb7489_1 slb7489_2 (by decide +kernel)⟩
theorem win7489 : Free 7489 7680 := cert_win7489.proof
def cert_slb7681_0 : RookProof.Checked (read 3534 3841 1920 0 = 50686) := ⟨by decide +kernel⟩
theorem slb7681_0 : read 3534 3841 1920 0 = 50686 := cert_slb7681_0.proof
def cert_slb7681_1 : RookProof.Checked (read 3534 3841 1920 1 = 91642) := ⟨by decide +kernel⟩
theorem slb7681_1 : read 3534 3841 1920 1 = 91642 := cert_slb7681_1.proof
def cert_slb7681_2 : RookProof.Checked (read 3534 3841 1920 2 = 47070) := ⟨by decide +kernel⟩
theorem slb7681_2 : read 3534 3841 1920 2 = 47070 := cert_slb7681_2.proof
def cert_win7681 : RookProof.Checked (Free 7681 7878) := ⟨span 3534 3841 1920 2 3939 50686 91642 47070 slb7681_0 slb7681_1 slb7681_2 (by decide +kernel)⟩
theorem win7681 : Free 7681 7878 := cert_win7681.proof
def cert_slb7879_0 : RookProof.Checked (read 3625 3940 1969 0 = 52681) := ⟨by decide +kernel⟩
theorem slb7879_0 : read 3625 3940 1969 0 = 52681 := cert_slb7879_0.proof
def cert_slb7879_1 : RookProof.Checked (read 3625 3940 1969 1 = 96164) := ⟨by decide +kernel⟩
theorem slb7879_1 : read 3625 3940 1969 1 = 96164 := cert_slb7879_1.proof
def cert_slb7879_2 : RookProof.Checked (read 3625 3940 1969 2 = 49746) := ⟨by decide +kernel⟩
theorem slb7879_2 : read 3625 3940 1969 2 = 49746 := cert_slb7879_2.proof
def cert_win7879 : RookProof.Checked (Free 7879 8080) := ⟨span 3625 3940 1969 2 4040 52681 96164 49746 slb7879_0 slb7879_1 slb7879_2 (by decide +kernel)⟩
theorem win7879 : Free 7879 8080 := cert_win7879.proof
theorem middle : Free 360 8080 :=
  (join (join (join (join (join (join win360 win384) (join win410 (join win439 win471))) (join (join win505 win543) (join win584 (join win628 win676)))) (join (join (join win728 win785) (join win847 (join win914 win987))) (join (join win1066 (join win1151 win1243)) (join win1342 (join win1449 win1565))))) (join (join (join (join win1690 win1824) (join win1969 (join win2125 win2292))) (join (join win2323 win2357) (join win2393 (join win2429 win2467)))) (join (join (join win2505 win2545) (join win2587 (join win2629 win2673))) (join (join win2719 (join win2767 win2815)) (join win2865 (join win2917 win2971)))))) (join (join (join (join (join win3027 win3085) (join win3145 (join win3207 win3271))) (join (join win3337 win3405) (join win3475 (join win3547 win3621)))) (join (join (join win3697 win3777) (join win3859 (join win3943 win4029))) (join (join win4119 (join win4211 win4307)) (join win4405 (join win4507 win4611))))) (join (join (join (join win4719 win4829) (join win4943 (join win5061 win5183))) (join (join win5307 (join win5435 win5567)) (join win5703 (join win5843 win5987)))) (join (join (join win6135 win6287) (join win6445 (join win6607 win6773))) (join (join win6945 (join win7121 win7303)) (join win7489 (join win7681 win7879)))))))

end RookProof.Slab
open Finset OMA.S_oeis_a320574
namespace RookProof.Prefix
open OMA.S_oeis_a320574 Quick
def b1 : ℕ := 0x20100300001
def cert_lo5 : RookProof.Checked (8 ≤ maxD 5) := ⟨cert b1 (by decide +kernel)⟩
theorem lo5 : 8 ≤ maxD 5 := cert_lo5.proof
def b2 : ℕ := 0xc050100100800
def cert_lo6 : RookProof.Checked (11 ≤ maxD 6) := ⟨cert b2 (by decide +kernel)⟩
theorem lo6 : 11 ≤ maxD 6 := cert_lo6.proof
def b3 : ℕ := 0xc02c0a0240801c060040200c0001005
def cert_lo7 : RookProof.Checked (14 ≤ maxD 7) := ⟨cert b3 (by decide +kernel)⟩
theorem lo7 : 14 ≤ maxD 7 := cert_lo7.proof
def cert_lo8 : RookProof.Checked (20 ≤ maxD 8) := ⟨cert b3 (by decide +kernel)⟩
theorem lo8 : 20 ≤ maxD 8 := cert_lo8.proof
def cert_lo9 : RookProof.Checked (25 ≤ maxD 9) := ⟨cert b3 (by decide +kernel)⟩
theorem lo9 : 25 ≤ maxD 9 := cert_lo9.proof
def cert_lo10 : RookProof.Checked (30 ≤ maxD 10) := ⟨cert b3 (by decide +kernel)⟩
theorem lo10 : 30 ≤ maxD 10 := cert_lo10.proof
def cert_lo11 : RookProof.Checked (35 ≤ maxD 11) := ⟨cert b3 (by decide +kernel)⟩
theorem lo11 : 35 ≤ maxD 11 := cert_lo11.proof
def cert_lo12 : RookProof.Checked (40 ≤ maxD 12) := ⟨cert b3 (by decide +kernel)⟩
theorem lo12 : 40 ≤ maxD 12 := cert_lo12.proof
def cert_lo13 : RookProof.Checked (45 ≤ maxD 13) := ⟨cert b3 (by decide +kernel)⟩
theorem lo13 : 45 ≤ maxD 13 := cert_lo13.proof
def b4 : ℕ := 0x3c0e014070100800c0900002028010340602c0c
def cert_lo14 : RookProof.Checked (55 ≤ maxD 14) := ⟨cert b4 (by decide +kernel)⟩
theorem lo14 : 55 ≤ maxD 14 := cert_lo14.proof
def cert_lo15 : RookProof.Checked (61 ≤ maxD 15) := ⟨cert b4 (by decide +kernel)⟩
theorem lo15 : 61 ≤ maxD 15 := cert_lo15.proof
def cert_lo16 : RookProof.Checked (68 ≤ maxD 16) := ⟨cert b4 (by decide +kernel)⟩
theorem lo16 : 68 ≤ maxD 16 := cert_lo16.proof
def b5 : ℕ := 0x4c120441003c08014070100200c090000c028010340602c0e
def cert_lo17 : RookProof.Checked (76 ≤ maxD 17) := ⟨cert b5 (by decide +kernel)⟩
theorem lo17 : 76 ≤ maxD 17 := cert_lo17.proof
def cert_lo18 : RookProof.Checked (84 ≤ maxD 18) := ⟨cert b5 (by decide +kernel)⟩
theorem lo18 : 84 ≤ maxD 18 := cert_lo18.proof
def cert_lo19 : RookProof.Checked (93 ≤ maxD 19) := ⟨cert b5 (by decide +kernel)⟩
theorem lo19 : 93 ≤ maxD 19 := cert_lo19.proof
def cert_lo20 : RookProof.Checked (101 ≤ maxD 20) := ⟨cert b5 (by decide +kernel)⟩
theorem lo20 : 101 ≤ maxD 20 := cert_lo20.proof
def b6 : ℕ := 0x842007c1e0741c06c1a0641805c160540704c0a03c12050010180000c0c014080100e02c0d0080904011
def cert_lo21 : RookProof.Checked (113 ≤ maxD 21) := ⟨cert b6 (by decide +kernel)⟩
theorem lo21 : 113 ≤ maxD 21 := cert_lo21.proof
def cert_lo22 : RookProof.Checked (127 ≤ maxD 22) := ⟨cert b6 (by decide +kernel)⟩
theorem lo22 : 127 ≤ maxD 22 := cert_lo22.proof
def cert_lo23 : RookProof.Checked (139 ≤ maxD 23) := ⟨cert b6 (by decide +kernel)⟩
theorem lo23 : 139 ≤ maxD 23 := cert_lo23.proof
def cert_lo24 : RookProof.Checked (151 ≤ maxD 24) := ⟨cert b6 (by decide +kernel)⟩
theorem lo24 : 151 ≤ maxD 24 := cert_lo24.proof
def cert_lo25 : RookProof.Checked (164 ≤ maxD 25) := ⟨cert b6 (by decide +kernel)⟩
theorem lo25 : 164 ≤ maxD 25 := cert_lo25.proof
def cert_lo26 : RookProof.Checked (175 ≤ maxD 26) := ⟨cert b6 (by decide +kernel)⟩
theorem lo26 : 175 ≤ maxD 26 := cert_lo26.proof
def cert_lo27 : RookProof.Checked (188 ≤ maxD 27) := ⟨cert b6 (by decide +kernel)⟩
theorem lo27 : 188 ≤ maxD 27 := cert_lo27.proof
def cert_lo28 : RookProof.Checked (200 ≤ maxD 28) := ⟨cert b6 (by decide +kernel)⟩
theorem lo28 : 200 ≤ maxD 28 := cert_lo28.proof
def cert_lo29 : RookProof.Checked (213 ≤ maxD 29) := ⟨cert b6 (by decide +kernel)⟩
theorem lo29 : 213 ≤ maxD 29 := cert_lo29.proof
def cert_lo30 : RookProof.Checked (225 ≤ maxD 30) := ⟨cert b6 (by decide +kernel)⟩
theorem lo30 : 225 ≤ maxD 30 := cert_lo30.proof
def cert_lo31 : RookProof.Checked (237 ≤ maxD 31) := ⟨cert b6 (by decide +kernel)⟩
theorem lo31 : 237 ≤ maxD 31 := cert_lo31.proof
def cert_lo32 : RookProof.Checked (251 ≤ maxD 32) := ⟨cert b6 (by decide +kernel)⟩
theorem lo32 : 251 ≤ maxD 32 := cert_lo32.proof
def cert_lo33 : RookProof.Checked (264 ≤ maxD 33) := ⟨cert b6 (by decide +kernel)⟩
theorem lo33 : 264 ≤ maxD 33 := cert_lo33.proof
def cert_lo34 : RookProof.Checked (278 ≤ maxD 34) := ⟨cert b6 (by decide +kernel)⟩
theorem lo34 : 278 ≤ maxD 34 := cert_lo34.proof
def b7 : ℕ := 0x340cc320c4300bc2e0b42c0ac2a0a42809c260942408c110281407c060881d0701a0001805c160800204c0403c090481e01c010640b0140806c0c038150342104003
def cert_lo35 : RookProof.Checked (303 ≤ maxD 35) := ⟨cert b7 (by decide +kernel)⟩
theorem lo35 : 303 ≤ maxD 35 := cert_lo35.proof
def cert_lo36 : RookProof.Checked (323 ≤ maxD 36) := ⟨cert b7 (by decide +kernel)⟩
theorem lo36 : 323 ≤ maxD 36 := cert_lo36.proof
def cert_lo37 : RookProof.Checked (341 ≤ maxD 37) := ⟨cert b7 (by decide +kernel)⟩
theorem lo37 : 341 ≤ maxD 37 := cert_lo37.proof
def cert_lo38 : RookProof.Checked (357 ≤ maxD 38) := ⟨cert b7 (by decide +kernel)⟩
theorem lo38 : 357 ≤ maxD 38 := cert_lo38.proof
def cert_lo39 : RookProof.Checked (371 ≤ maxD 39) := ⟨cert b7 (by decide +kernel)⟩
theorem lo39 : 371 ≤ maxD 39 := cert_lo39.proof
def cert_lo40 : RookProof.Checked (389 ≤ maxD 40) := ⟨cert b7 (by decide +kernel)⟩
theorem lo40 : 389 ≤ maxD 40 := cert_lo40.proof
def cert_lo41 : RookProof.Checked (411 ≤ maxD 41) := ⟨cert b7 (by decide +kernel)⟩
theorem lo41 : 411 ≤ maxD 41 := cert_lo41.proof
def cert_lo42 : RookProof.Checked (431 ≤ maxD 42) := ⟨cert b7 (by decide +kernel)⟩
theorem lo42 : 431 ≤ maxD 42 := cert_lo42.proof
def cert_lo43 : RookProof.Checked (450 ≤ maxD 43) := ⟨cert b7 (by decide +kernel)⟩
theorem lo43 : 450 ≤ maxD 43 := cert_lo43.proof
def cert_lo44 : RookProof.Checked (467 ≤ maxD 44) := ⟨cert b7 (by decide +kernel)⟩
theorem lo44 : 467 ≤ maxD 44 := cert_lo44.proof
def cert_lo45 : RookProof.Checked (487 ≤ maxD 45) := ⟨cert b7 (by decide +kernel)⟩
theorem lo45 : 487 ≤ maxD 45 := cert_lo45.proof
def cert_lo46 : RookProof.Checked (510 ≤ maxD 46) := ⟨cert b7 (by decide +kernel)⟩
theorem lo46 : 510 ≤ maxD 46 := cert_lo46.proof
def cert_lo47 : RookProof.Checked (529 ≤ maxD 47) := ⟨cert b7 (by decide +kernel)⟩
theorem lo47 : 529 ≤ maxD 47 := cert_lo47.proof
def cert_lo48 : RookProof.Checked (548 ≤ maxD 48) := ⟨cert b7 (by decide +kernel)⟩
theorem lo48 : 548 ≤ maxD 48 := cert_lo48.proof
def cert_lo49 : RookProof.Checked (568 ≤ maxD 49) := ⟨cert b7 (by decide +kernel)⟩
theorem lo49 : 568 ≤ maxD 49 := cert_lo49.proof
def cert_lo50 : RookProof.Checked (588 ≤ maxD 50) := ⟨cert b7 (by decide +kernel)⟩
theorem lo50 : 588 ≤ maxD 50 := cert_lo50.proof
def cert_lo51 : RookProof.Checked (608 ≤ maxD 51) := ⟨cert b7 (by decide +kernel)⟩
theorem lo51 : 608 ≤ maxD 51 := cert_lo51.proof
def cert_lo52 : RookProof.Checked (626 ≤ maxD 52) := ⟨cert b7 (by decide +kernel)⟩
theorem lo52 : 626 ≤ maxD 52 := cert_lo52.proof
def cert_lo53 : RookProof.Checked (647 ≤ maxD 53) := ⟨cert b7 (by decide +kernel)⟩
theorem lo53 : 647 ≤ maxD 53 := cert_lo53.proof
def b8 : ℕ := 0x1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340503203c300bc2e0b4130842a0a42809c1a0942408c1f078100cc0b0881d018040082c05c1800c26044200700900016004070642b014080280c038150341206c31
def cert_lo54 : RookProof.Checked (707 ≤ maxD 54) := ⟨cert b8 (by decide +kernel)⟩
theorem lo54 : 707 ≤ maxD 54 := cert_lo54.proof
def cert_lo55 : RookProof.Checked (731 ≤ maxD 55) := ⟨cert b8 (by decide +kernel)⟩
theorem lo55 : 731 ≤ maxD 55 := cert_lo55.proof
def cert_lo56 : RookProof.Checked (754 ≤ maxD 56) := ⟨cert b8 (by decide +kernel)⟩
theorem lo56 : 754 ≤ maxD 56 := cert_lo56.proof
def cert_lo57 : RookProof.Checked (778 ≤ maxD 57) := ⟨cert b8 (by decide +kernel)⟩
theorem lo57 : 778 ≤ maxD 57 := cert_lo57.proof
def cert_lo58 : RookProof.Checked (804 ≤ maxD 58) := ⟨cert b8 (by decide +kernel)⟩
theorem lo58 : 804 ≤ maxD 58 := cert_lo58.proof
def cert_lo59 : RookProof.Checked (832 ≤ maxD 59) := ⟨cert b8 (by decide +kernel)⟩
theorem lo59 : 832 ≤ maxD 59 := cert_lo59.proof
def cert_lo60 : RookProof.Checked (859 ≤ maxD 60) := ⟨cert b8 (by decide +kernel)⟩
theorem lo60 : 859 ≤ maxD 60 := cert_lo60.proof
def cert_lo61 : RookProof.Checked (885 ≤ maxD 61) := ⟨cert b8 (by decide +kernel)⟩
theorem lo61 : 885 ≤ maxD 61 := cert_lo61.proof
def cert_lo62 : RookProof.Checked (908 ≤ maxD 62) := ⟨cert b8 (by decide +kernel)⟩
theorem lo62 : 908 ≤ maxD 62 := cert_lo62.proof
def cert_lo63 : RookProof.Checked (933 ≤ maxD 63) := ⟨cert b8 (by decide +kernel)⟩
theorem lo63 : 933 ≤ maxD 63 := cert_lo63.proof
def cert_lo64 : RookProof.Checked (960 ≤ maxD 64) := ⟨cert b8 (by decide +kernel)⟩
theorem lo64 : 960 ≤ maxD 64 := cert_lo64.proof
def cert_lo65 : RookProof.Checked (984 ≤ maxD 65) := ⟨cert b8 (by decide +kernel)⟩
theorem lo65 : 984 ≤ maxD 65 := cert_lo65.proof
def cert_lo66 : RookProof.Checked (1010 ≤ maxD 66) := ⟨cert b8 (by decide +kernel)⟩
theorem lo66 : 1010 ≤ maxD 66 := cert_lo66.proof
def cert_lo67 : RookProof.Checked (1039 ≤ maxD 67) := ⟨cert b8 (by decide +kernel)⟩
theorem lo67 : 1039 ≤ maxD 67 := cert_lo67.proof
def cert_lo68 : RookProof.Checked (1065 ≤ maxD 68) := ⟨cert b8 (by decide +kernel)⟩
theorem lo68 : 1065 ≤ maxD 68 := cert_lo68.proof
def cert_lo69 : RookProof.Checked (1093 ≤ maxD 69) := ⟨cert b8 (by decide +kernel)⟩
theorem lo69 : 1093 ≤ maxD 69 := cert_lo69.proof
def cert_lo70 : RookProof.Checked (1119 ≤ maxD 70) := ⟨cert b8 (by decide +kernel)⟩
theorem lo70 : 1119 ≤ maxD 70 := cert_lo70.proof
def cert_lo71 : RookProof.Checked (1145 ≤ maxD 71) := ⟨cert b8 (by decide +kernel)⟩
theorem lo71 : 1145 ≤ maxD 71 := cert_lo71.proof
def cert_lo72 : RookProof.Checked (1171 ≤ maxD 72) := ⟨cert b8 (by decide +kernel)⟩
theorem lo72 : 1171 ≤ maxD 72 := cert_lo72.proof
def cert_lo73 : RookProof.Checked (1200 ≤ maxD 73) := ⟨cert b8 (by decide +kernel)⟩
theorem lo73 : 1200 ≤ maxD 73 := cert_lo73.proof
def cert_lo74 : RookProof.Checked (1224 ≤ maxD 74) := ⟨cert b8 (by decide +kernel)⟩
theorem lo74 : 1224 ≤ maxD 74 := cert_lo74.proof
def b9 : ℕ := 0x22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c1c1244811c461144410c42000400fc3e0f43c04c39040230dc0b0d42e03030074010541b0d00201c320204a0141a0382907c2b0cc0f00c180b01901804090280343b0e0140442007809104160a827028220bc260e8360943105c210b412
def cert_lo75 : RookProof.Checked (1255 ≤ maxD 75) := ⟨cert b9 (by decide +kernel)⟩
theorem lo75 : 1255 ≤ maxD 75 := cert_lo75.proof
def cert_lo76 : RookProof.Checked (1294 ≤ maxD 76) := ⟨cert b9 (by decide +kernel)⟩
theorem lo76 : 1294 ≤ maxD 76 := cert_lo76.proof
def cert_lo77 : RookProof.Checked (1335 ≤ maxD 77) := ⟨cert b9 (by decide +kernel)⟩
theorem lo77 : 1335 ≤ maxD 77 := cert_lo77.proof
def cert_lo78 : RookProof.Checked (1380 ≤ maxD 78) := ⟨cert b9 (by decide +kernel)⟩
theorem lo78 : 1380 ≤ maxD 78 := cert_lo78.proof
end RookProof.Prefix

open Finset OMA.S_oeis_a320574
namespace RookProof.Regrowth
open OMA.S_oeis_a320574 RookProof.Prefix

structure Claim where
  size : ℕ
  bound : ℕ
  proof : bound ≤ maxD size
  due : ℕ

def w {a s : ℕ} (p : s ≤ maxD a) (d : ℕ) : Claim := ⟨a,s,p,d⟩

def turns (a : ℕ) : List Claim → ℕ → Bool
  | [], b => decide (b ≤ a)
  | t :: ts, b =>
    decide (b = t.size ∧ Stream.quick t.size t.bound true) && turns a ts (b-1)

theorem noTurns {a : ℕ} (ts : List Claim) (b : ℕ) (prev : Slab.Free 5 a) (ok : turns a ts b = true) : Slab.Free 5 b := by
  induction ts generalizing b with
  | nil =>
    simp only [turns,decide_eq_true_eq] at ok
    intro n p lo hi
    exact prev lo (hi.trans ok)
  | cons t ts ih =>
    rw [turns,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨eq,price⟩,F⟩ := ok
    intro n p lo hi best
    by_cases same : n = t.size
    · subst n
      exact Stream.no_turn t.proof (Stream.quick_clears price) best
    exact ih _ F lo (by omega) best


theorem ut4 : Slab.Free 5 4 := by
  intro n p lo hi
  omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_ut6 : RookProof.Checked (Slab.Free 5 6) := ⟨noTurns [w lo6 0,w lo5 0] 6 ut4 (by decide +kernel)⟩
theorem ut6 : Slab.Free 5 6 := cert_ut6.proof
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_ut18 : RookProof.Checked (Slab.Free 5 18) := ⟨noTurns [w lo18 0,w lo17 0,w lo16 0,w lo15 0,w lo14 0,w lo13 0,w lo12 0,w lo11 0,w lo10 0,w lo9 0,w lo8 0,w lo7 0] 18 ut6 (by decide +kernel)⟩
theorem ut18 : Slab.Free 5 18 := cert_ut18.proof
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_ut30 : RookProof.Checked (Slab.Free 5 30) := ⟨noTurns [w lo30 0,w lo29 0,w lo28 0,w lo27 0,w lo26 0,w lo25 0,w lo24 0,w lo23 0,w lo22 0,w lo21 0,w lo20 0,w lo19 0] 30 ut18 (by decide +kernel)⟩
theorem ut30 : Slab.Free 5 30 := cert_ut30.proof
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_ut42 : RookProof.Checked (Slab.Free 5 42) := ⟨noTurns [w lo42 0,w lo41 0,w lo40 0,w lo39 0,w lo38 0,w lo37 0,w lo36 0,w lo35 0,w lo34 0,w lo33 0,w lo32 0,w lo31 0] 42 ut30 (by decide +kernel)⟩
theorem ut42 : Slab.Free 5 42 := cert_ut42.proof
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_ut54 : RookProof.Checked (Slab.Free 5 54) := ⟨noTurns [w lo54 0,w lo53 0,w lo52 0,w lo51 0,w lo50 0,w lo49 0,w lo48 0,w lo47 0,w lo46 0,w lo45 0,w lo44 0,w lo43 0] 54 ut42 (by decide +kernel)⟩
theorem ut54 : Slab.Free 5 54 := cert_ut54.proof
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_ut66 : RookProof.Checked (Slab.Free 5 66) := ⟨noTurns [w lo66 0,w lo65 0,w lo64 0,w lo63 0,w lo62 0,w lo61 0,w lo60 0,w lo59 0,w lo58 0,w lo57 0,w lo56 0,w lo55 0] 66 ut54 (by decide +kernel)⟩
theorem ut66 : Slab.Free 5 66 := cert_ut66.proof
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def cert_firstTurns : RookProof.Checked (Slab.Free 5 78) := ⟨noTurns [w lo78 0,w lo77 0,w lo76 0,w lo75 0,w lo74 0,w lo73 0,w lo72 0,w lo71 0,w lo70 0,w lo69 0,w lo68 0,w lo67 0] 78 ut66 (by decide +kernel)⟩
theorem firstTurns : Slab.Free 5 78 := cert_firstTurns.proof
end RookProof.Regrowth

open Finset OMA.S_oeis_a320574
namespace RookProof.Radial
open Finset OMA.S_oeis_a320574
variable {n k:ℕ}
def startV (k u:ℕ):=max (k+1) ((u^2+3)/4)
def overhead (k:ℕ):=∑ u∈range (k+1),startV k u
def cells (n k:ℕ):Finset (Σ _:ℕ,ℕ) :=
  (range (k+1)).sigma fun u=>Ico (startV k u) (n-k)
def paintCell (s:Σ _:ℕ,ℕ):ℤ :=
  2*((s.1:ℤ)^2+(s.2:ℤ)^2)
theorem cell_limits {u v:ℕ} (h:(⟨u,v⟩:Σ _:ℕ,ℕ)∈cells n k) :
    u<= k∧k< v∧v+k< n∧u^2<=4*v:=by
  simp only [cells,mem_sigma,mem_range,mem_Ico,startV] at h
  omega
def shadow (k:ℕ):Finset (Σ _:ℕ,ℕ) :=
  ((range (k+1)).sigma (fun u=>range u:ℕ → Finset ℕ)).image
    (fun z=>⟨z.1,(z.1^2-z.2^2-1)/2⟩)
theorem shadow_card:(shadow k).card<=(k+1)*k/2:=by
  apply card_image_le.trans
  rw [card_sigma]
  simp only [card_range,sum_range_id,Nat.add_sub_cancel,le_refl]
theorem shadow_of_equal {u v a b:ℕ} (huv:(⟨u,v⟩:Σ _:ℕ,ℕ)∈cells n k)
    (lt:v< b) (he:paintCell ⟨u,v⟩=paintCell ⟨a,b⟩) :
    (⟨u,v⟩:Σ _:ℕ,ℕ)∈shadow k:=by
  obtain ⟨hu,_,_,bd⟩:=cell_limits huv
  simp only [paintCell] at he
  have eq:u^2+v^2=a^2+b^2:=by
    exact_mod_cast (show (u:ℤ)^2+(v:ℤ)^2=(a:ℤ)^2+(b:ℤ)^2 by omega)
  have step:b=v+1:=by
    by_contra ne
    have hs:=Nat.pow_le_pow_left (by omega:v+2<= b) 2
    nlinarith
  subst b
  have ev:u^2=a^2+2*v+1:=by nlinarith
  have au:a< u:=by
    by_contra! bad
    have:=Nat.pow_le_pow_left bad 2
    omega
  have ec:(u^2-a^2-1)/2=v:=by omega
  exact mem_image.mpr ⟨⟨u,a⟩,mem_sigma.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hu),mem_range.mpr au⟩,by simp only [ec]⟩
theorem cell_inj :
    Set.InjOn paintCell ((cells n k \ shadow k:Finset (Σ _:ℕ,ℕ)):Set _):=by
  rintro ⟨u,v⟩ huv ⟨a,b⟩ hab he
  obtain ⟨hv,nv⟩:=mem_sdiff.mp huv
  obtain ⟨hb,nb⟩:=mem_sdiff.mp hab
  rcases lt_trichotomy v b with h|rfl|h
  · exact False.elim (nv (shadow_of_equal hv h he))
  · simp only [paintCell] at he
    have e:(u:ℤ)=(a:ℤ):=by nlinarith
    have ua:u=a:=by omega
    rw [ua]
  · exact False.elim (nb (shadow_of_equal hb h he.symm))
theorem first_val (h:2*k< n) (i:Fin n) :
    (firstBlock h i).val=if i.val<=2*k then 2*k-i.val else i.val:=by
  change (if i.val<=2*k then (⟨2*k-i.val,by omega⟩:Fin n) else i).val=_
  split <;> rfl
theorem cells_realized (h:2*k< n) :
    (cells n k).image paintCell ⊆ marks (firstBlock h):=by
  intro d hd
  obtain ⟨⟨u,v⟩,hm,rfl⟩:=mem_image.mp hd
  obtain ⟨hu,hv,hv',_⟩:=cell_limits hm
  let i:Fin n:=⟨u+k,by omega⟩
  let j:Fin n:=⟨v+k,hv'⟩
  have ei:(firstBlock h i:ℤ)=(k:ℤ)-u:=by
    rw [first_val,if_pos (by dsimp [i];omega)]
    dsimp [i]
    omega
  have ej:(firstBlock h j:ℤ)=(j:ℤ):=by
    rw [first_val,if_neg (by dsimp [j];omega)]
  refine mem_marks.mpr ⟨i,j,by intro he; have hx:=congrArg Fin.val he; simp only [i,j] at hx; omega,?_⟩
  rw [len,ei,ej]
  simp only [i,j,paintCell,Nat.cast_add]
  ring
theorem adaptive_lower (h:2*k< n) :
    (k+1)*(n-k)<= maxD n+((k+1)*k/2+overhead k):=by
  have sub:((cells n k \ shadow k).image paintCell) ⊆ marks (firstBlock h) :=
    Subset.trans (image_mono paintCell sdiff_subset) (cells_realized h)
  have le:=card_le_card sub
  rw [card_image_iff.mpr cell_inj,score] at le
  have kept:(cells n k \ shadow k).card<= maxD n:=le.trans (le_sup (f:=numD n) (mem_univ _))
  have lost:((cells n k) ∩ shadow k).card<=(k+1)*k/2 :=
    (card_le_card inter_subset_right).trans shadow_card
  have enough:(cells n k).card+overhead k<= maxD n+((k+1)*k/2+overhead k):=by
    have e:=card_sdiff_add_card_inter (cells n k) (shadow k)
    omega
  apply le_trans _ enough
  simp only [cells,card_sigma,Nat.card_Ico,overhead,← sum_add_distrib]
  rw [show (k+1)*(n-k)=∑ _u∈range (k+1),(n-k) by simp]
  exact sum_le_sum fun u _=>by omega
theorem overhead36:overhead 36=4379:=by decide +kernel
theorem overhead176:overhead 176=461479:=by decide +kernel
theorem adaptive_moving {p:Equiv.Perm (Fin n)} {a:ℕ} (h:2*k< n)
    (ha:2*a<= n-1)
    (ineq:(a+1)*(n-1)+((k+1)*k/2+overhead k)<(k+1)*(n-k)+a^2)
    (hp:p⁻¹=p) (ho:p∈opt n):2*(a+1)<=(moving p).card:=by
  have lb:=adaptive_lower h
  have par:=moving_card hp
  by_contra! bad
  have ub:=few_cycles (a:=a) hp ha (by omega)
  rw [(mem_filter.mp ho).2] at ub
  omega
theorem moving_38 {p:Equiv.Perm (Fin n)} (hn:336<= n)
    (hp:p⁻¹=p) (ho:p∈opt n):38<=(moving p).card:=by
  refine adaptive_moving (k:=36) (a:=18) (by omega) (by omega) ?_ hp ho
  rw [overhead36]
  omega
theorem moving_230 {p:Equiv.Perm (Fin n)} (hn:8001<= n)
    (hp:p⁻¹=p) (ho:p∈opt n):230<=(moving p).card:=by
  refine adaptive_moving (k:=176) (a:=114) (by omega) (by omega) ?_ hp ho
  rw [overhead176]
  omega
end RookProof.Radial
namespace RookProof
structure CornerBounds (N x y:ℤ):Prop where
  left:0<= x
  right:0<= y
  small:2*(x+y)<N
  product:(x+2)*(y+2)<2*N+2
  difference:(x-y)^2+4*(x+y)<8*N+4
theorem sqParity (z:ℤ):∃ k:ℤ,z ^ 2-z=2*k:=by
  obtain ⟨t,rfl | rfl⟩:∃ t:ℤ,z=2*t∨z=2*t+1:=⟨z / 2,by omega⟩
  · exact ⟨2*t ^ 2-t,by ring⟩
  · exact ⟨2*t ^ 2+t,by ring⟩
theorem legSumParity {A B U V:ℤ} (h:U^2+V^2=A^2+B^2) :
    ∃ k:ℤ,U+V=A+B+2*k:=by
  obtain ⟨a,ha⟩:=sqParity A
  obtain ⟨b,hb⟩:=sqParity B
  obtain ⟨u,hu⟩:=sqParity U
  obtain ⟨v,hv⟩:=sqParity V
  exact ⟨a+b-u-v,by omega⟩
theorem monoSquare {x y:ℤ} (hx:0<= x) (h:x<= y):x^2<= y^2:=by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0<= y+x by omega)]
variable {N x y u v:ℤ}
theorem shortNorm (hu:0<= u) (hv:0<= v) (un:u<=N) (vn:v<=N)
    {w:ℤ} (h:u+v<=N+w):u^2+v^2<=N^2+w^2:=by
  by_cases hN:u+v<=N
  · nlinarith only [monoSquare (add_nonneg hu hv) hN,mul_nonneg hu hv,sq_nonneg w]
  · have hl:0<= u+v-N:=by omega
    have hr:u+v-N<= w:=by omega
    nlinarith only [monoSquare hl hr,
      mul_nonneg (sub_nonneg.mpr un) (sub_nonneg.mpr vn)]
theorem CornerBounds.unique (h:CornerBounds N x y)
    (hu:0<= u) (hv:0<= v) (un:u<=N) (vn:v<=N)
    (heq:u^2+v^2=(N-x)^2+(N-y)^2) :
    (u=N-x∧v=N-y)∨(u=N-y∧v=N-x):=by
  obtain ⟨k,hk⟩:=legSumParity heq
  have hn:0<=2*N-x-y+2:=by
    have:=h.small
    have:=h.left
    have:=h.right
    omega
  have sum:u+v=2*N-x-y:=by
    rcases lt_trichotomy k 0 with kl | kz | kg
    · have hs:u+v<=N+(N-x-y-2):=by omega
      nlinarith only [heq,shortNorm hu hv un vn hs,h.product]
    · omega
    · have hs:2*N-x-y+2<= u+v:=by omega
      nlinarith only [heq,monoSquare hn hs,sq_nonneg (u-v),h.difference]
  have hv':v=2*N-x-y-u:=by omega
  rw [hv'] at heq
  have factor:(u-(N-x))*(u-(N-y))=0:=by
    nlinarith only [heq]
  rcases mul_eq_zero.mp factor with e | e
  · left
    constructor <;> omega
  · right
    constructor <;> omega
theorem CornerBounds.ordered (h:CornerBounds N x y) (hxy:x<= y)
    (hv:0<= v) (hvu:v<= u) (hu:u<=N)
    (heq:u^2+v^2=(N-x)^2+(N-y)^2) :
    u=N-x∧v=N-y:=by
  rcases h.unique (hv.trans hvu) hv hu (hvu.trans hu) heq with hd | ht
  · exact hd
  · omega
theorem CornerBounds.symm (h:CornerBounds N x y):CornerBounds N y x:=by
  refine ⟨h.right,h.left,by rw [add_comm]; exact h.small, ?_, ?_⟩
  · rw [mul_comm]
    exact h.product
  · nlinarith only [h.difference]
theorem cornerBox {N₀ X Y D:ℤ} (hN:N₀<=N)
    (hx:0<= x) (hy:0<= y) (hX:x<=X) (hY:y<=Y)
    (hl : -D<= x-y) (hr:x-y<=D)
    (hS:2*(X+Y)<N₀)
    (hp:(X+2)*(Y+2)<2*N₀+2)
    (hd:D^2+4*(X+Y)<8*N₀+4) :
    CornerBounds N x y:=by
  refine ⟨hx,hy,by omega, ?_, ?_⟩
  · have hle:(x+2)*(y+2)<=(X+2)*(Y+2) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  · have hsq:(x-y)^2<=D^2:=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
    omega
theorem corner248 (hN:8000<=N) (hx:0<= x) (hy:0<= y) (hs:x+y<=248) :
    CornerBounds N x y:=by
  refine ⟨hx,hy,by omega, ?_, ?_⟩
  · have a:(x+y+4)^2<=(252:ℤ)^2 :=
      monoSquare (by omega) (by omega)
    nlinarith only [sq_nonneg (x-y),a,hN]
  · have a:(x-y)^2<=(248:ℤ)^2:=by
      nlinarith only [mul_nonneg hx hy,
        monoSquare (add_nonneg hx hy) hs]
    omega
theorem corner60_250 (hN:8000<=N) (hx:0<= x) (hy:0<= y)
    (hX:x<=60) (hY:y<=250):CornerBounds N x y :=
  cornerBox (D:=250) hN hx hy hX hY (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
theorem cornerEnd {t d:ℤ} (hN:4000<=N)
    (ht:0<= t) (ht':t<=20) (hd:0<= d) (hd':d<=170) :
    CornerBounds N t (t+d) :=
  cornerBox (X:=20) (Y:=190) (D:=170) hN ht (by omega)
    ht' (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
theorem absLen (p:Equiv.Perm (Fin n)) (i j:Fin n) :
    |(j:ℤ)-i|^2 + |(p j:ℤ)-p i|^2=len p i j:=by
  rw [sq_abs,sq_abs,len_comm,len]
theorem finGap {i j:Fin n} (hn:(n:ℤ)<=N+1) :
    |(j:ℤ)-i| <= N:=by
  apply abs_le.mpr
  constructor <;> omega
theorem CornerBounds.orient (h:CornerBounds N x y) (hp:p⁻¹=p)
    {i j:Fin n} (hr : |(j:ℤ)-i| <= N) (hc : |(p j:ℤ)-p i| <= N)
    (heq:len p i j=(N-x)^2+(N-y)^2) :
    ∃ a b:Fin n,a< b∧(b:ℤ)-a=N-x ∧ |(p b:ℤ)-p a| = N-y:=by
  have hn:0<N-x:=by
    have:=h.left
    have:=h.right
    have:=h.small
    omega
  have sort {s t:Fin n} (hs : |(t:ℤ)-s| = N-x)
      (ht : |(p t:ℤ)-p s| = N-y) :
      ∃ a b:Fin n,a< b∧(b:ℤ)-a=N-x ∧ |(p b:ℤ)-p a| = N-y:=by
    by_cases hst:s<= t
    · rw [abs_of_nonneg (by omega)] at hs
      exact ⟨s,t,by omega,hs,ht⟩
    · rw [abs_sub_comm,abs_of_nonneg (by omega)] at hs
      exact ⟨t,s,by omega,hs,by rw [abs_sub_comm]; exact ht⟩
  have hu:=h.unique (abs_nonneg _) (abs_nonneg _) hr hc ((absLen p i j).trans heq)
  rcases hu with hd | ht
  · exact sort (s:=i) (t:=j) hd.1 hd.2
  · apply sort (s:=p i) (t:=p j) ht.2
    rw [(diagonal hp).twice,(diagonal hp).twice]
    exact ht.1
theorem CornerBounds.oldRows (h:CornerBounds N x y) (hn:(n:ℤ)<=N+1)
    (hp:p⁻¹=p) (hm:(N-x)^2+(N-y)^2∈marks p) :
    ∃ i j:Fin n,i< j∧(j:ℤ)-i=N-x ∧ |(p j:ℤ)-p i| = N-y:=by
  obtain ⟨i,j,_,heq⟩:=mem_marks.mp hm
  exact h.orient hp (finGap hn) (finGap hn) heq
open Finset OMA.S_oeis_a320574
theorem countOldIn (hn:(n:ℤ)<=N+1) (hp:p⁻¹=p) (x:ℤ)
    (S:Finset ℤ) (K:Finset ℕ)
    (bounds:∀ y∈S,CornerBounds N x y)
    (old:∀ y∈S,(N-x)^2+(N-y)^2∈marks p)
    (admissible:∀ y∈S,∀ i j:Fin n,
      (j:ℤ)-i=N-x → |(p j:ℤ)-p i| = N-y → i.val∈K) :
    S.card<=K.card:=by
  have existsRow:∀ y∈S,∃ m:ℕ,m∈K∧∃ i j:Fin n,i.val=m ∧
      (j:ℤ)-i=N-x ∧ |(p j:ℤ)-p i| = N-y:=by
    intro y hy
    obtain ⟨i,j,_,hr,hc⟩:=(bounds y hy).oldRows hn hp (old y hy)
    exact ⟨i.val,admissible y hy i j hr hc,i,j,rfl,hr,hc⟩
  choose! f hf using existsRow
  refine card_le_card_of_injOn f (fun y hy=>(hf y hy).1) ?_
  intro a ha b hb he
  obtain ⟨i,j,hi,hr,hc⟩:=(hf a ha).2
  obtain ⟨k,l,hk,hr',hc'⟩:=(hf b hb).2
  have e:i=k:=Fin.ext (hi.trans (he.trans hk.symm))
  subst k
  have g:j=l:=by omega
  subst l
  omega
theorem countOld (hn:(n:ℤ)<=N+1) (hp:p⁻¹=p) (x:ℤ)
    (S:Finset ℤ) (bounds:∀ y∈S,CornerBounds N x y)
    (old:∀ y∈S,(N-x)^2+(N-y)^2∈marks p) :
    S.card<= x.toNat+1:=by
  refine (countOldIn hn hp x S (range (x.toNat+1)) bounds old ?_).trans (card_range _).le
  intro y hy i j hr hc
  exact mem_range.mpr (by omega)
theorem countOldExcept (hn:(n:ℤ)<=N+1) (hp:p⁻¹=p) (x:ℤ)
    (S:Finset ℤ) (bounds:∀ y∈S,CornerBounds N x y)
    (old:∀ y∈S,(N-x)^2+(N-y)^2∈marks p)
    (a:Fin n) (ha:(a:ℤ)<= x)
    (free:∀ y∈S,∀ j:Fin n,(j:ℤ)-a=N-x → |(p j:ℤ)-p a| ≠ N-y) :
    S.card<= x.toNat:=by
  let K:=range (x.toNat+1)
  have hm:a.val∈K:=mem_range.mpr (by omega)
  have he:(K.erase a.val).card=x.toNat:=by
    rw [card_erase_of_mem hm]
    simp [K]
  refine (countOldIn hn hp x S (K.erase a.val) bounds old ?_).trans he.le
  intro y hy i j hr hc
  refine mem_erase.mpr ⟨?_,mem_range.mpr (by omega)⟩
  intro hval
  have ei:i=a:=Fin.ext hval
  subst i
  exact free y hy j hr hc
theorem firstLegs (hn:(n:ℤ)<=N+1)
    (a:Fin n) (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a) (i j:Fin n)
    (hmax:len p i j<=2*(N-a)^2) :
    |(j:ℤ)-i| <= N-a ∧ |(p j:ℤ)-p i| <= N-a:=by
  have move (s:Fin n) (hs:p s≠s) :
      a<= s∧a<= p s∧(s:ℤ)<=N-a∧(p s:ℤ)<=N-a :=
    ⟨first s hs,first (p s) (p.injective.ne hs),far s hs,far (p s) (p.injective.ne hs)⟩
  by_cases hi:p i=i
  · by_cases hj:p j=j
    · rw [← absLen,hi,hj] at hmax
      have hb : |(j:ℤ)-i| <= N-a:=by
        by_contra! h
        have h1:0 < |(j:ℤ)-i| - (N-a):=by omega
        have h2:0 < |(j:ℤ)-i| + (N-a):=by omega
        nlinarith only [mul_pos h1 h2,hmax]
      rw [hi,hj]
      exact ⟨hb,hb⟩
    · have hm:=move j hj
      rw [abs_le,abs_le]
      omega
  · have hm:=move i hi
    rw [abs_le,abs_le]
    omega
theorem CornerBounds.reducedRows {a:Fin n} (h:CornerBounds (N-a) x y)
    (hn:(n:ℤ)<=N+1) (hp:p⁻¹=p) (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (hm:(N-a-x)^2+(N-a-y)^2∈marks p) :
    ∃ i j:Fin n,i< j∧(j:ℤ)-i=N-a-x ∧ |(p j:ℤ)-p i| = N-a-y:=by
  obtain ⟨i,j,_,he⟩:=mem_marks.mp hm
  have:=h.left
  have:=h.right
  have:=h.small
  have hx:(N-a-x)^2<=(N-a)^2:=monoSquare (by omega) (by omega)
  have hy:(N-a-y)^2<=(N-a)^2:=monoSquare (by omega) (by omega)
  obtain ⟨hr,hc⟩:=firstLegs hn a first far i j (by rw [he]; omega)
  exact h.orient hp hr hc he
theorem CornerBounds.reducedCycle {a:Fin n} (h:CornerBounds (N-a) x y)
    (hxy:x< y) (hn:(n:ℤ)<=N+1) (hp:p⁻¹=p)
    (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (last:∀ j:Fin n,N-(j:ℤ)<= x → p j=j)
    (hm:(N-a-x)^2+(N-a-y)^2∈marks p) :
    ∃ z:Fin n,p z≠z ∧
      (((z:ℤ)<= a+x∧(p z:ℤ)-z=y-x) ∨
       (N-z<= a+x∧(z:ℤ)-p z=y-x)):=by
  obtain ⟨i,j,_,hr,hc⟩:=h.reducedRows hn hp first far hm
  have:=h.left
  have:=h.right
  have:=h.small
  by_cases hi:p i=i
  · rw [hi] at hc
    have hj:p j≠j:=by
      intro e
      rw [e,abs_of_nonneg (by omega)] at hc
      omega
    have ha:=first (p j) (p.injective.ne hj)
    have hh:(j:ℤ)-p j=y-x:=by
      rcases le_total (i:ℤ) (p j:ℤ) with hlo | hhi
      · rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at hc
        omega
      · rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hc
        omega
    exact ⟨j,hj,.inr ⟨by omega,hh⟩⟩
  · have ha:=first i hi
    have hj:=last j (by omega)
    rw [hj] at hc
    have hh:(p i:ℤ)-i=y-x:=by
      rcases le_total (p i:ℤ) (j:ℤ) with hlo | hhi
      · rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at hc
        omega
      · rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hc
        omega
    exact ⟨i,hi,.inl ⟨by omega,hh⟩⟩
theorem oldAtFour {a b:Fin n} (hn:(n:ℤ)=N+1) (hsize:4<= n)
    (hp:p⁻¹=p) (hmax:p∈opt n)
    (ha:p a≠a) (hb:p b≠b) (hab:a< b)
    (last:∀ j:Fin n,N-(j:ℤ)<=3 → p j=j) :
    ∃ t:ℤ,0<= t∧t<=3∧(N-a-t)^2+(N-b-t)^2∈marks p:=by
  let r:Fin n:=⟨n-4,by omega⟩
  have endRow (i:Fin n) (hi:i∈Ici r):N-(i:ℤ)<=3:=by
    have hri:r<= i:=mem_Ici.mp hi
    change n-4<= i.val at hri
    omega
  have fixed (i:Fin n) (hi:i∈Ici r):p i=i:=last i (endRow i hi)
  have above (i:Fin n) (hi:i∈Ici r):a< i∧b< i:=by
    have h:=endRow i hi
    have h':3<N-(b:ℤ):=lt_of_not_ge fun hle=>hb (last b hle)
    omega
  have hc:=old_readings hp hmax ha hb hab.ne (Ici r) fixed above
  have hr:(Ici r).card=4:=by
    rw [Fin.card_Ici]
    dsimp [r]
    omega
  obtain ⟨d,hd⟩:=card_pos.mp
    (show 0<(((Ici r).image (probe p a b)) ∩ marks p).card by omega)
  obtain ⟨im,hm⟩:=mem_inter.mp hd
  obtain ⟨i,hi,rfl⟩:=mem_image.mp im
  refine ⟨N-(i:ℤ),by omega,endRow i hi, ?_⟩
  have he:probe p a b i =
      (N-a-(N-(i:ℤ)))^2+(N-b-(N-(i:ℤ)))^2:=by
    rw [probe,fixed i hi]
    ring
  exact he ▸ hm
theorem fourCycle {a b:Fin n} (hn:(n:ℤ)=N+1) (hsize:4<= n)
    (hp:p⁻¹=p) (hmax:p∈opt n)
    (ha:p a≠a) (hb:p b≠b) (hab:a< b)
    (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (last:∀ j:Fin n,N-(j:ℤ)<=3 → p j=j)
    (bounds:∀ t:ℤ,0<= t → t<=3 → CornerBounds (N-a) t (t+((b:ℤ)-a))) :
    ∃ z:Fin n,p z≠z ∧
      (((z:ℤ)<= a+3∧(p z:ℤ)-z=(b:ℤ)-a) ∨
       (N-z<= a+3∧(z:ℤ)-p z=(b:ℤ)-a)):=by
  obtain ⟨t,ht,ht',hm⟩:=oldAtFour hn hsize hp hmax ha hb hab last
  rw [show N-b-t=N-a-(t+((b:ℤ)-a)) by ring] at hm
  obtain ⟨z,hz,hs⟩:=(bounds t ht ht').reducedCycle (by omega) hn.le hp first far
    (fun i hi=>last i (hi.trans ht')) hm
  refine ⟨z,hz, ?_⟩
  omega
theorem fourCount {a:Fin n} (hn:(n:ℤ)=N+1) (hsize:4<=N-a)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (last:∀ j:Fin n,N-(j:ℤ)<=3 → p j=j)
    (S:Finset (Fin n)) (moves:∀ b∈S,p b≠b)
    (bounds:∀ b∈S,∀ t:ℤ,0<= t → t<=3 →
      CornerBounds (N-a) t (t+((b:ℤ)-a))) :
    S.card<=5+min 4 a.val:=by
  let A:Fin n:=⟨a.val+3,by omega⟩
  let B:Fin n:=⟨n-a.val-4,by omega⟩
  let C:Fin n:=⟨n-1-max 4 a.val,by omega⟩
  let K:=Icc a A ∪ Icc B C
  have hk:K.card<=4+min 4 a.val:=by
    have hl:(Icc a A).card=4:=by
      rw [Fin.card_Icc]
      dsimp [A]
      omega
    have hr:(Icc B C).card=min 4 a.val:=by
      rw [Fin.card_Icc]
      dsimp [B,C]
      omega
    exact (card_union_le _ _).trans (by rw [hl,hr])
  let delta (b:Fin n):ℤ:=(b:ℤ)-a
  let gap (z:Fin n):ℤ := |(p z:ℤ)-z|
  have sub:S.image delta ⊆ insert 0 (K.image gap):=by
    intro d hd
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
    by_cases h:a=b
    · exact mem_insert.mpr (.inl (by simp [delta,h]))
    have mb:=moves b hb
    have hab:a< b:=lt_of_le_of_ne (first b mb) h
    obtain ⟨z,hz,hs⟩:=fourCycle hn (by omega) hp hmax ha mb hab first far last (bounds b hb)
    have hl:=first z hz
    have hr:=far z hz
    have h4:3<N-(z:ℤ):=lt_of_not_ge fun e=>hz (last z e)
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨z, ?_, ?_⟩))
    · apply mem_union.mpr
      rcases hs with hs | hs
      · exact .inl (mem_Icc.mpr ⟨hl,show z.val<= a.val+3 by omega⟩)
      · exact .inr (mem_Icc.mpr ⟨show n-a.val-4<= z.val by omega,
          show z.val<= n-1-max 4 a.val by omega⟩)
    · dsimp [gap,delta]
      rcases hs with hs | hs
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega)]
        omega
  have inj:Set.InjOn delta (S:Set (Fin n)):=by
    intro b hb c hc he
    dsimp [delta] at he
    omega
  have hfin:=(card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_iff.mpr inj] at hfin
  have him:(K.image gap).card<=K.card:=card_image_le
  omega
theorem atMostEightNear {a:Fin n} (hn:(n:ℤ)=N+1) (hN:8000<=N)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a) (ha3:a.val<=3)
    (first:∀ i,p i≠i → a<= i)
    (last:∀ j:Fin n,N-(j:ℤ)<=3 → p j=j)
    (S:Finset (Fin n)) (moves:∀ b∈S,p b≠b)
    (strip:∀ b∈S,b.val<= a.val+250):S.card<=8:=by
  have far (i:Fin n) (hi:p i≠i):(i:ℤ)<=N-a:=by
    have:3<N-(i:ℤ):=lt_of_not_ge fun h=>hi (last i h)
    omega
  refine (fourCount hn (by omega) hp hmax ha first far last S moves ?_).trans (by omega)
  intro b hb t ht ht'
  have:=first b (moves b hb)
  have:=strip b hb
  exact cornerBox (N₀:=7997) (X:=3) (Y:=253) (D:=250) (by omega) ht
    (by omega) ht' (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
theorem atMostNineFromStart {a:Fin n} (hn:(n:ℤ)=N+1)
    (hN:4000<=N-a)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i) (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (last:∀ j:Fin n,N-(j:ℤ)<=3 → p j=j)
    (S:Finset (Fin n)) (moves:∀ b∈S,p b≠b)
    (strip:∀ b∈S,b.val<= a.val+170):S.card<=9:=by
  refine (fourCount hn (by omega) hp hmax ha first far last S moves ?_).trans (by omega)
  intro b hb t ht ht'
  have:=first b (moves b hb)
  have:=strip b hb
  exact cornerEnd hN ht (by omega) (by omega) (by omega)
theorem singleAssignedCycle {a:Fin n} {H:ℕ} (hH:9<=H)
    (hp:p⁻¹=p) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i)
    (assign:∀ b:Fin n,p b≠b → a< b → b.val<= a.val+H →
      ∃ z:Fin n,p z≠z∧z.val<= a.val+3∧(p z:ℤ)-z=(b:ℤ)-a)
    {b:Fin n} (hb:p b≠b) (hab:a< b) (hB:b.val<= a.val+H):b=p a:=by
  obtain ⟨z,hz,hZ,he⟩:=assign b hb hab hB
  have az:=first z hz
  by_cases e:z=a
  · subst z
    omega
  have az':a< z:=lt_of_le_of_ne az (Ne.symm e)
  obtain ⟨r,hr,hR,er⟩:=assign z hz az' (by omega)
  have ar:=first r hr
  have rp:r< p r:=by omega
  have mr:p (p r)≠p r:=p.injective.ne hr
  obtain ⟨s,hs,hS,es⟩:=assign (p r) mr (by omega) (by omega)
  have asp:=first s hs
  have sp:s< p s:=by omega
  have ms:p (p s)≠p s:=p.injective.ne hs
  have pr:=(diagonal hp).twice r
  have ps:=(diagonal hp).twice s
  have ne:p r≠p s:=by
    intro h
    have e':=p.injective h
    subst s
    have ez:z=p r:=by omega
    rw [ez,pr] at he
    omega
  let S:=univ.filter (fun t:Fin n=>p t≠t∧t.val<= a.val+H)
  let K:=(S.erase (p r)).erase (p s)
  let gap (t:Fin n):ℤ:=(p t:ℤ)-t
  let delta (t:Fin n):ℤ:=(t:ℤ)-a
  have ma:a∈S:=mem_filter.mpr ⟨mem_univ _,ha,by omega⟩
  have mr':p r∈S:=mem_filter.mpr ⟨mem_univ _,mr,by omega⟩
  have ms':p s∈S.erase (p r) :=
    mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,ms,by omega⟩⟩
  have hk:K.card=S.card-1-1:=by
    rw [show K=(S.erase (p r)).erase (p s) from rfl,
      card_erase_of_mem ms',card_erase_of_mem mr']
  have sub:(S.erase a).image delta ⊆ K.image gap:=by
    intro d hd
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hd
    obtain ⟨ht',hts⟩:=mem_erase.mp ht
    obtain ⟨mt,wt⟩:=(mem_filter.mp hts).2
    have at':=lt_of_le_of_ne (first t mt) ht'.symm
    obtain ⟨u,mu,wu,eu⟩:=assign t mt at' wt
    have upr:u≠p r:=by
      intro e'
      rw [e',pr] at eu
      omega
    have ups:u≠p s:=by
      intro e'
      rw [e',ps] at eu
      omega
    have memu:u∈S:=mem_filter.mpr ⟨mem_univ _,mu,by omega⟩
    exact mem_image.mpr ⟨u,mem_erase.mpr ⟨ups,mem_erase.mpr ⟨upr,memu⟩⟩,eu⟩
  have inj:Set.InjOn delta (S.erase a:Set (Fin n)):=by
    intro i hi j hj e'
    dsimp [delta] at e'
    omega
  have hle:=(card_le_card sub).trans card_image_le
  rw [card_image_iff.mpr inj,card_erase_of_mem ma] at hle
  have hpos:=card_pos.mpr (show (S.erase (p r)).Nonempty from ⟨p s,ms'⟩)
  rw [card_erase_of_mem mr'] at hpos
  omega
theorem onlyFirstMate {a b:Fin n} (hn:(n:ℤ)=N+1)
    (hN:4000<=N-a)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i)
    (deep:∀ j:Fin n,N-(j:ℤ)<= a+3 → p j=j)
    (hb:p b≠b) (hab:a< b) (hB:b.val<= a.val+170) :
    b=p a:=by
  have far (i:Fin n) (hi:p i≠i):(i:ℤ)<=N-a:=by
    have:(a:ℤ)+3<N-i:=lt_of_not_ge fun h=>hi (deep i h)
    omega
  have last (i:Fin n) (hi:N-(i:ℤ)<=3):p i=i :=
    deep i (by omega)
  refine singleAssignedCycle (H:=170) (by norm_num) hp ha first ?_ hb hab hB
  intro q hq haq hQ
  obtain ⟨z,hz,hz'⟩:=fourCycle hn (by omega) hp hmax ha hq haq first far last
    (fun _ ht ht'=>cornerEnd hN ht (by omega) (by omega) (by omega))
  rcases hz' with h | h
  · exact ⟨z,hz,by omega,h.2⟩
  · exact False.elim (hz (deep z h.1))
theorem fixedProbeBudget {a:Fin n} (hn:(n:ℤ)=N+1)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (B T:Finset (Fin n))
    (moves:∀ b∈B,a< b∧p b≠b)
    (fixed:∀ t∈T,p t=t)
    (above:∀ b∈B,∀ t∈T,b< t)
    (bounds:∀ b∈B,∀ t∈T,
      CornerBounds N ((a:ℤ)+(N-t)) ((b:ℤ)+(N-t))) :
    B.card*(T.card-3)<=∑ t∈T,(((a:ℤ)+(N-t)).toNat+1):=by
  let hits (b:Fin n):=T.filter (fun t=>probe p a b t∈marks p)
  let cols (t:Fin n):=B.filter (fun b=>probe p a b t∈marks p)
  have low (b:Fin n) (hb:b∈B):T.card-3<=(hits b).card:=by
    obtain ⟨hab,mb⟩:=moves b hb
    have lim:=old_readings hp hmax ha mb hab.ne T fixed
      (fun t ht=>⟨hab.trans (above b hb t ht),above b hb t ht⟩)
    have sub:(T.image (probe p a b)) ∩ marks p ⊆ (hits b).image (probe p a b):=by
      intro q hq
      obtain ⟨h1,h2⟩:=mem_inter.mp hq
      obtain ⟨t,ht,rfl⟩:=mem_image.mp h1
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,h2⟩,rfl⟩
    have hc:=(card_le_card sub).trans card_image_le
    omega
  have high (t:Fin n) (ht:t∈T) :
      (cols t).card<=((a:ℤ)+(N-t)).toNat+1:=by
    let f (b:Fin n):=(b:ℤ)+(N-t)
    have inj:Set.InjOn f (cols t:Set (Fin n)):=by
      intro i hi j hj he
      dsimp [f] at he
      omega
    rw [← card_image_iff.mpr inj]
    refine countOld hn.le hp _ _ ?_ ?_
    · intro y hy
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
      exact bounds b (mem_filter.mp hb).1 t ht
    · intro y hy
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
      have hm:=(mem_filter.mp hb).2
      have he:probe p a b t=(N-((a:ℤ)+(N-t)))^2+(N-f b)^2:=by
        rw [probe,fixed t ht]
        dsimp [f]
        ring
      exact he ▸ hm
  calc
    _=∑ _b∈B,(T.card-3):=by simp
    _<=∑ b∈B,(hits b).card:=sum_le_sum low
    _=∑ t∈T,(cols t).card:=by
      simp only [hits,cols,card_filter]
      rw [sum_comm]
    _<=_:=sum_le_sum high
theorem fourteenAnchorBound {a:Fin n} {α:ℕ} (hn:(n:ℤ)=N+1) (hN:8000<=N)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (ha6:a.val<=6) (hα:a.val<=α+3)
    (B T:Finset (Fin n))
    (moves:∀ b∈B,a< b∧p b≠b)
    (strip:∀ b∈B,b.val<=200)
    (fixed:∀ t∈T,p t=t)
    (size:T.card=14) (depth:∀ t∈T,N-(t:ℤ)<=39)
    (total:(∑ t∈T,(N-(t:ℤ)).toNat)+26*α<=455) :
    B.card+1+α<=47:=by
  have bud:=fixedProbeBudget hn hp hmax ha B T moves fixed
    (fun b hb t ht=>by
      have:=strip b hb
      have:=depth t ht
      omega)
    (fun b hb t ht=>by
      have:=strip b hb
      have:=depth t ht
      exact corner60_250 hN (by omega) (by omega) (by omega) (by omega))
  have hs :
      (∑ t∈T,(((a:ℤ)+(N-t)).toNat+1)) =
      14*(a.val+1)+∑ t∈T,(N-(t:ℤ)).toNat:=by
    calc
      _=∑ t∈T,((a.val+1)+(N-(t:ℤ)).toNat):=by
        apply sum_congr rfl
        intro t ht
        omega
      _=_:=by simp [sum_add_distrib,size]
  rw [hs,size] at bud
  omega
theorem fourteenOrdered {a:Fin n} {α:ℕ} (hn:(n:ℤ)=N+1) (hN:8000<=N)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (ha6:a.val<=6) (hα:a.val<=α+3) (hα6:α<=6)
    (B:Finset (Fin n))
    (moves:∀ b∈B,a< b∧p b≠b)
    (strip:∀ b∈B,b.val<=200)
    (f:Fin 14 → Fin n) (inj:Function.Injective f)
    (fixed:∀ i,p (f i)=f i)
    (bound:∀ i,N-(f i:ℤ)<=26+i.val)
    (initial:∀ i:Fin 14,i.val<α → N-(f i:ℤ)=i.val) :
    B.card+1+α<=47:=by
  have hinj:Set.InjOn f ↑(univ:Finset (Fin 14)):=inj.injOn
  refine fourteenAnchorBound hn hN hp hmax ha ha6 hα B (univ.image f)
    moves strip ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,_,rfl⟩:=mem_image.mp hj
    exact fixed i
  · rw [card_image_iff.mpr hinj]
    simp
  · intro j hj
    obtain ⟨i,_,rfl⟩:=mem_image.mp hj
    have:=bound i
    omega
  · have hcount:(∑ i:Fin 14,if i.val<α then (26:ℕ) else 0)=26*α:=by
      rw [← sum_filter]
      let c:Fin 14:=⟨α,by omega⟩
      have ht:(univ.filter (fun i:Fin 14=>i.val<α))=Iio c:=by
        ext i
        simp only [mem_filter,mem_univ,true_and,mem_Iio]
        rfl
      rw [ht,sum_const,Fin.card_Iio,smul_eq_mul]
      exact Nat.mul_comm α 26
    have hsum:(∑ i:Fin 14,(26+i.val))=455:=by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun i=>i) 14,sum_range_id]
      norm_num
    rw [sum_image hinj, ← hcount, ← sum_add_distrib, ← hsum]
    apply sum_le_sum
    intro i hi
    have:=bound i
    split
    · rename_i h
      have:=initial i h
      omega
    · omega
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
def cornerTurn (p:Equiv.Perm (Fin n)):=Fin.revPerm*p*Fin.revPerm
theorem cornerTurn_apply (p:Equiv.Perm (Fin n)) (i:Fin n) :
    cornerTurn p i=(p i.rev).rev:=rfl
theorem cornerTurn_inv (hp:p⁻¹=p):(cornerTurn p)⁻¹=cornerTurn p:=by
  have h:(Fin.revPerm:Equiv.Perm (Fin n))⁻¹=Fin.revPerm:=Fin.revPerm_symm
  simp only [cornerTurn,mul_inv_rev,h,hp,mul_assoc]
theorem cornerTurn_best (best:p∈opt n):cornerTurn p∈opt n:=by
  have s:marks p ⊆ marks (cornerTurn p):=by
    intro d hd
    obtain ⟨i,j,hij,rfl⟩:=mem_marks.mp hd
    refine mem_marks.mpr ⟨i.rev,j.rev,Fin.revPerm.injective.ne hij,?_⟩
    rw [len_comm p i j]
    simp only [len,cornerTurn_apply,Fin.rev_rev,reverse_delta]
  have le:=card_le_card s
  rw [score,score,(mem_filter.mp best).2] at le
  exact mem_filter.mpr ⟨mem_univ _,le_antisymm (le_sup (f:=numD n) (mem_univ _)) le⟩
theorem cornerTurn_fixed (p:Equiv.Perm (Fin n)) (i:Fin n) :
    cornerTurn p i.rev=i.rev↔p i=i:=by
  rw [cornerTurn_apply,Fin.rev_rev]
  exact Fin.revPerm.injective.eq_iff
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
def safeCycle (p:Equiv.Perm (Fin n)) (x:Fin n) :=
  ∃ i j,p i=i∧p j=j∧i≠j∧len p i j=len p x (p x)
theorem safeCycle_mem {a b x:Fin n} (ha:p a≠a) (hb:p b≠b)
    (h:safeCycle p x):len p x (p x)∈marks (exchanged p a b):=by
  obtain ⟨i,j,fi,fj,ne,e⟩:=h
  have ia:i≠a:=by rintro rfl; exact ha fi
  have ib:i≠b:=by rintro rfl; exact hb fi
  have ja:j≠a:=by rintro rfl; exact ha fj
  have jb:j≠b:=by rintro rfl; exact hb fj
  refine mem_marks.mpr ⟨i,j,ne,?_⟩
  simp only [len,exchanged,Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne ia ib,Equiv.swap_apply_of_ne_of_ne ja jb]
  exact e
theorem safeCycle_probe {x y:Fin n} (hp:p⁻¹=p) (best:p∈opt n)
    (hx:p x≠x) (hy:p y≠y) (hxy:x≠y)
    (T:Finset (Fin n)) (ha:x ∉ T) (hb:p y ∉ T) :
    let fresh:=((T.image (probe p x y)) \ marks p).card
    ((safeCycle p x∨safeCycle p y) → fresh<=2) ∧
      (safeCycle p x → safeCycle p y → fresh<=1):=by
  let q:=exchanged p x (p y)
  let K:=marks q
  let R:=atRisk p p x (p y) \ K
  have h:=diagonal hp
  have r:Separate p x (p y) :=
    ⟨hx,p.injective.ne hxy,by rw [h.twice]; exact hxy.symm,
      by rw [h.twice]; exact hy.symm⟩
  have le:((T.image (probe p x y)) \ marks p).card<=R.card:=by
    refine le_trans (card_le_card ?_) (protected_le h r best K (by rfl))
    intro d hd
    obtain ⟨hd,old⟩:=mem_sdiff.mp hd
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hd
    have hn (v:Fin n) (hv:v ∉ T):i≠v:=by rintro rfl; exact hv hi
    refine mem_sdiff.mpr ⟨?_,old⟩
    simpa only [h.twice] using
      (read_probe (p:=p) (hn x ha) (hn (p y) hb))
  have used (d:ℤ) (hd:d∈R) :
      (d=len p x (p x)∧¬ safeCycle p x) ∨
      (d=len p y (p y)∧¬ safeCycle p y)∨d=len p x y:=by
    obtain ⟨risk,absent⟩:=mem_sdiff.mp hd
    simp only [atRisk,mem_insert,mem_singleton,h.twice,len_comm p (p y) y] at risk
    rcases risk with rfl | rfl | hxy'
    · exact .inl ⟨rfl,fun u=>absent (safeCycle_mem hx (p.injective.ne hy) u)⟩
    · exact .inr (.inl ⟨rfl,fun u=>absent (safeCycle_mem hx (p.injective.ne hy) u)⟩)
    · exact .inr (.inr hxy')
  refine ⟨?_,?_⟩
  · rintro (sx|sy)
    · have sub:R ⊆ {len p y (p y),len p x y}:=by
        intro d hd
        simp only [mem_insert,mem_singleton]
        have:=used d hd
        tauto
      exact le.trans ((card_le_card sub).trans ((card_insert_le _ _).trans (by simp)))
    · have sub:R ⊆ {len p x (p x),len p x y}:=by
        intro d hd
        simp only [mem_insert,mem_singleton]
        have:=used d hd
        tauto
      exact le.trans ((card_le_card sub).trans ((card_insert_le _ _).trans (by simp)))
  · intro sx sy
    have sub:R ⊆ {len p x y}:=by
      intro d hd
      rw [mem_singleton]
      have:=used d hd
      tauto
    exact le.trans ((card_le_card sub).trans (by simp))
variable {N:ℤ}
theorem oldAtThree {a b:Fin n} (hn:(n:ℤ)=N+1) (hsize:3<= n)
    (hp:p⁻¹=p) (hmax:p∈opt n)
    (ha:p a≠a) (hb:p b≠b) (hab:a< b)
    (safe:safeCycle p a∨safeCycle p b)
    (last:∀ j:Fin n,N-(j:ℤ)<=2 → p j=j) :
    ∃ t:ℤ,0<= t∧t<=2∧(N-a-t)^2+(N-b-t)^2∈marks p:=by
  let r:Fin n:=⟨n-3,by omega⟩
  have endRow (i:Fin n) (hi:i∈Ici r):N-(i:ℤ)<=2:=by
    have hri:r<= i:=mem_Ici.mp hi
    change n-3<= i.val at hri
    omega
  have fixed (i:Fin n) (hi:i∈Ici r):p i=i:=last i (endRow i hi)
  have above (i:Fin n) (hi:i∈Ici r):a< i∧b< i:=by
    have h:=endRow i hi
    have h':2<N-(b:ℤ):=lt_of_not_ge fun hle=>hb (last b hle)
    omega
  have noA:a ∉ Ici r:=fun h=>ha (fixed _ h)
  have noB:p b ∉ Ici r:=fun h=>hb (p.injective (fixed _ h))
  have lim:=(safeCycle_probe hp hmax ha hb hab.ne (Ici r) noA noB).1 safe
  have inj:Set.InjOn (probe p a b) (Ici r:Set (Fin n)):=by
    intro i hi j hj he
    have ua:=(above i hi).1
    have ub:=(above j hj).2
    simp only [probe,fixed i hi,fixed j hj] at he
    have hh:((i:ℤ)-j)*((i:ℤ)+j-a-b)=0:=by nlinarith only [he]
    rcases mul_eq_zero.mp hh with h | h <;> omega
  have hc:=card_sdiff_add_card_inter ((Ici r).image (probe p a b)) (marks p)
  rw [card_image_iff.mpr inj] at hc
  have hr:(Ici r).card=3:=by
    rw [Fin.card_Ici]
    dsimp [r]
    omega
  obtain ⟨d,hd⟩:=card_pos.mp
    (show 0<(((Ici r).image (probe p a b)) ∩ marks p).card by omega)
  obtain ⟨im,hm⟩:=mem_inter.mp hd
  obtain ⟨i,hi,rfl⟩:=mem_image.mp im
  refine ⟨N-(i:ℤ),by omega,endRow i hi, ?_⟩
  have he:probe p a b i =
      (N-a-(N-(i:ℤ)))^2+(N-b-(N-(i:ℤ)))^2:=by
    rw [probe,fixed i hi]
    ring
  exact he ▸ hm
theorem threeCycle {a b:Fin n} (hn:(n:ℤ)=N+1) (hsize:3<= n)
    (hp:p⁻¹=p) (hmax:p∈opt n)
    (ha:p a≠a) (hb:p b≠b) (hab:a< b)
    (safe:safeCycle p a∨safeCycle p b)
    (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (last:∀ j:Fin n,N-(j:ℤ)<=2 → p j=j)
    (bounds:∀ t:ℤ,0<= t → t<=2 → CornerBounds (N-a) t (t+((b:ℤ)-a))) :
    ∃ z:Fin n,p z≠z ∧
      (((z:ℤ)<= a+2∧(p z:ℤ)-z=(b:ℤ)-a) ∨
       (N-z<= a+2∧(z:ℤ)-p z=(b:ℤ)-a)):=by
  obtain ⟨t,ht,ht',hm⟩:=oldAtThree hn hsize hp hmax ha hb hab safe last
  rw [show N-b-t=N-a-(t+((b:ℤ)-a)) by ring] at hm
  obtain ⟨z,hz,hs⟩:=(bounds t ht ht').reducedCycle (by omega) hn.le hp first far
    (fun i hi=>last i (hi.trans ht')) hm
  refine ⟨z,hz, ?_⟩
  omega
theorem threeCount {a:Fin n} (hn:(n:ℤ)=N+1) (hsize:3<=N-a)
    (hp:p⁻¹=p) (hmax:p∈opt n) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → (i:ℤ)<=N-a)
    (last:∀ j:Fin n,N-(j:ℤ)<=2 → p j=j)
    (S:Finset (Fin n)) (moves:∀ b∈S,p b≠b)
    (safe:∀ b∈S,b≠a → safeCycle p a∨safeCycle p b)
    (bounds:∀ b∈S,∀ t:ℤ,0<= t → t<=2 →
      CornerBounds (N-a) t (t+((b:ℤ)-a))) :
    S.card<=4+min 3 a.val:=by
  let A:Fin n:=⟨a.val+2,by omega⟩
  let B:Fin n:=⟨n-a.val-3,by omega⟩
  let C:Fin n:=⟨n-1-max 3 a.val,by omega⟩
  let K:=Icc a A ∪ Icc B C
  have hk:K.card<=3+min 3 a.val:=by
    have hl:(Icc a A).card=3:=by
      rw [Fin.card_Icc]
      dsimp [A]
      omega
    have hr:(Icc B C).card=min 3 a.val:=by
      rw [Fin.card_Icc]
      dsimp [B,C]
      omega
    exact (card_union_le _ _).trans (by rw [hl,hr])
  let delta (b:Fin n):ℤ:=(b:ℤ)-a
  let gap (z:Fin n):ℤ := |(p z:ℤ)-z|
  have sub:S.image delta ⊆ insert 0 (K.image gap):=by
    intro d hd
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
    by_cases h:a=b
    · exact mem_insert.mpr (.inl (by simp [delta,h]))
    have mb:=moves b hb
    have hab:a< b:=lt_of_le_of_ne (first b mb) h
    obtain ⟨z,hz,hs⟩:=threeCycle hn (by omega) hp hmax ha mb hab (safe b hb (Ne.symm h)) first far last (bounds b hb)
    have hl:=first z hz
    have hr:=far z hz
    have h4:2<N-(z:ℤ):=lt_of_not_ge fun e=>hz (last z e)
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨z, ?_, ?_⟩))
    · apply mem_union.mpr
      rcases hs with hs | hs
      · exact .inl (mem_Icc.mpr ⟨hl,show z.val<= a.val+2 by omega⟩)
      · exact .inr (mem_Icc.mpr ⟨show n-a.val-3<= z.val by omega,
          show z.val<= n-1-max 3 a.val by omega⟩)
    · dsimp [gap,delta]
      rcases hs with hs | hs
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega)]
        omega
  have inj:Set.InjOn delta (S:Set (Fin n)):=by
    intro b hb c hc he
    dsimp [delta] at he
    omega
  have hfin:=(card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_iff.mpr inj] at hfin
  have him:(K.image gap).card<=K.card:=card_image_le
  omega
end RookProof
open Finset OMA.S_oeis_a320574
namespace RookProof
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {T J:Finset (Fin n)} {x y:Fin n}
theorem turn_collision (p:Equiv.Perm (Fin n)) (x:Fin n)
    {t u y z:Fin n} (ne:t≠u)
    (first:probe p x y t=probe p x y u)
    (second:probe p x z t=probe p x z u):y=z:=by
  have diff:((y:ℤ)-z)*((p t:ℤ)-p u)=0:=by
    unfold probe at first second
    linarith
  rcases mul_eq_zero.mp diff with h | h
  · exact Fin.ext (by omega)
  exact False.elim (ne (p.injective (Fin.ext (by omega))))
theorem turn_collisions (p:Equiv.Perm (Fin n)) (x:Fin n) (J T:Finset (Fin n)) :
    (∑ y∈J,(T.offDiag.filter fun e=>probe p x y e.1=probe p x y e.2).card)
      <= T.offDiag.card:=by
  simp_rw [card_filter]
  rw [sum_comm,card_eq_sum_ones T.offDiag]
  refine sum_le_sum fun e he => ?_
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  exact turn_collision p x (mem_offDiag.mp he).2.2 (mem_filter.mp hi).2 (mem_filter.mp hj).2
theorem turn_repeat (F:Finset (Fin n)) (f:Fin n → ℤ) :
    2*F.card<=2*(F.image f).card +
      (F.offDiag.filter fun e=>f e.1=f e.2).card:=by
  let P:=F.offDiag.filter fun e=>f e.1=f e.2
  have c (a:ℤ) :
      2*(F.filter fun t=>f t=a).card <=
        2+(P.filter fun e=>f e.1=a).card:=by
    have eq:P.filter (fun e=>f e.1=a)=(F.filter fun t=>f t=a).offDiag:=by
      ext e
      simp only [P,mem_filter,mem_offDiag]
      grind
    rw [eq,offDiag_card]
    generalize (F.filter fun t=>f t=a).card=k
    by_cases h:k<=1
    · omega
    have:2*k<=2+k*k-k:=by
      have h1:1<= k:=by omega
      have h2:2<= k:=by omega
      have hh:0<=((k:ℤ)-1)*(k-2):=mul_nonneg (by omega) (by omega)
      have hk:(3:ℤ)*k<=2+(k:ℤ)*k:=by linarith
      have nat:3*k<=2+k*k:=by exact_mod_cast hk
      omega
    omega
  have all:=sum_le_sum (s:=F.image f) (fun a _=>c a)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2,
    sum_card_fiberwise_eq_card_filter F (F.image f) f,
    sum_card_fiberwise_eq_card_filter P (F.image f) (fun e=>f e.1)] at all
  have eq:F.filter (fun t=>f t∈F.image f)=F :=
    filter_true_of_mem fun _ h=>mem_image_of_mem f h
  rw [eq] at all
  exact all.trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
theorem turn_fresh_size (hp:Fin.revPerm*p*Fin.revPerm=p)
    (best:p∈opt n) (hx:x.rev≠x) (hy:y.rev≠y) (hne:y≠p x.rev)
    (out:x ∉ T) (apart:∀ t∈T,p t≠y) :
    2*(T.filter fun t=>probe p x y t ∉ marks p).card <=
      6+(T.offDiag.filter fun e=>probe p x y e.1=probe p x y e.2).card:=by
  let b:=p⁻¹ y
  have by':p b=y:=p.apply_symm_apply y
  have xb:x.rev≠b:=fun h=>hne (by rw [h,by'])
  have sep:Separate Fin.revPerm x b:=by
    refine ⟨hx,xb, ?_, ?_⟩
    · intro h
      apply xb
      rw [← h,Fin.revPerm_apply,Fin.rev_rev]
    · intro h
      apply hy
      have e:=congrArg p h
      simpa [turn_rev hp,by'] using e
  have h:=probe_bound (halfturn hp) sep best T out (fun h=>apart b h by')
  rw [by'] at h
  let F:=T.filter fun t=>probe p x y t ∉ marks p
  apply (turn_repeat F (probe p x y)).trans
  apply Nat.add_le_add
  · have sub:F.image (probe p x y) ⊆ (T.image (probe p x y)) \ marks p:=by
      intro a ha
      obtain ⟨t,ht,rfl⟩:=mem_image.mp ha
      obtain ⟨ht,fresh⟩:=mem_filter.mp ht
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ ht,fresh⟩
    have:=(card_le_card sub).trans h
    omega
  · apply card_le_card
    intro e he
    obtain ⟨he,eq⟩:=mem_filter.mp he
    obtain ⟨i,j,ne⟩:=mem_offDiag.mp he
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp j).1,ne⟩,eq⟩
def turnAxis (p:Equiv.Perm (Fin n)) (g:ℕ):Finset ℤ :=
  ((turnPairs n (n-g)).filter (fun e=>e.1.val+g=e.2.val)).image
    (fun e=>len p e.1 e.2)
theorem turn_axis (p:Equiv.Perm (Fin n)) (g:ℕ) :
    (turnAxis p g).card<=(n-g+1) / 2:=by
  apply card_image_le.trans
  rw [← card_range ((n-g+1) / 2)]
  apply card_le_card_of_injOn (fun e:Fin n × Fin n=>e.1.val)
  · intro e he
    obtain ⟨he,gap⟩:=mem_filter.mp he
    have h:=(mem_filter.mp he).2
    rw [Fin.val_rev] at h
    rw [mem_coe,mem_range]
    change e.1.val<(n-g+1) / 2
    omega
  · intro a ha b hb eq
    have h1:=(mem_filter.mp ha).2
    have h2:=(mem_filter.mp hb).2
    exact Prod.ext (Fin.ext eq) (Fin.ext (h1.symm.trans ((congrArg (· + g) eq).trans h2)))
theorem turn_axis_mem (hp:Fin.revPerm*p*Fin.revPerm=p)
    {i j:Fin n} {g:ℕ} (ne:i≠j) (eq:Nat.dist i.val j.val=g) :
    len p i j∈turnAxis p g:=by
  have ordered (a b:Fin n) (lt:a< b) (gap:a.val+g=b.val)
      (le:a.val<= b.rev.val):len p a b∈turnAxis p g:=by
    refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,lt, ?_⟩,le⟩,gap⟩,rfl⟩
    change n+a.val<= n-g+b.val
    omega
  have row (a b:Fin n) (lt:a< b) (gap:a.val+g=b.val) :
      len p a b∈turnAxis p g:=by
    by_cases h:a.val<= b.rev.val
    · exact ordered _ _ lt gap h
    rw [len_comm, ← (halfturn hp).same]
    apply ordered
    · simp only [Fin.revPerm_apply,Fin.lt_def,Fin.val_rev]
      omega
    · simp only [Fin.revPerm_apply,Fin.val_rev]
      omega
    · simpa using le_of_not_ge h
  unfold Nat.dist at eq
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact row _ _ lt (by omega)
  rw [len_comm]
  exact row _ _ lt (by omega)
theorem turn_exact_count (hp:Fin.revPerm*p*Fin.revPerm=p)
    {t:Fin n} (above:∀ y∈J,y< p t)
    (exactLeg:∀ y∈J,∀ i j:Fin n,i≠j → len p i j=probe p x y t →
      Nat.dist i.val j.val=t.val∨Nat.dist (p i).val (p j).val=t.val) :
    (J.filter fun y=>probe p x y t∈marks p).card<= n-t.val+1:=by
  let F:=J.filter fun y=>probe p x y t∈marks p
  have inj:Set.InjOn (fun y=>probe p x y t) ↑F:=by
    intro a ha b hb eq
    have neg (v:Fin n) (hv:v∈F):(v:ℤ)-p t<0:=by
      have:=above v (mem_filter.mp hv).1
      omega
    unfold probe at eq
    have h:=add_left_cancel eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact Fin.ext (by omega)
    linarith [neg a ha,neg b hb]
  have sub:F.image (fun y=>probe p x y t) ⊆ turnAxis p t.val ∪ turnAxis p⁻¹ t.val:=by
    intro a ha
    obtain ⟨y,hy,rfl⟩:=mem_image.mp ha
    obtain ⟨hy,old⟩:=mem_filter.mp hy
    obtain ⟨i,j,ne,eq⟩:=mem_marks.mp old
    rw [← eq]
    rcases exactLeg y hy i j ne eq with h | h
    · exact mem_union_left _ (turn_axis_mem hp ne h)
    rw [← turn_len_inv]
    exact mem_union_right _ (turn_axis_mem (turn_inverse hp) (p.injective.ne ne) h)
  rw [← card_image_iff.mpr inj]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  have h:=turn_axis p t.val
  have k:=turn_axis p⁻¹ t.val
  omega
theorem turn_six_bound (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (hx:x.rev≠x) (out:x ∉ T) (size:T.card=6)
    (free:∀ y∈J,y.rev≠y∧y≠p x.rev)
    (above:∀ t∈T,∀ y∈J,y< p t)
    (exactLeg:∀ t∈T,∀ y∈J,∀ i j:Fin n,i≠j → len p i j=probe p x y t →
      Nat.dist i.val j.val=t.val∨Nat.dist (p i).val (p j).val=t.val) :
    3*J.card<=(∑ t∈T,(n-t.val+1))+15:=by
  let fresh:=fun y=>(T.filter fun t=>probe p x y t ∉ marks p).card
  let old:=fun t=>(J.filter fun y=>probe p x y t∈marks p).card
  have total:(∑ t∈T,old t)+(∑ y∈J,fresh y)=6*J.card:=by
    have merge:∑ y∈J,(T.filter fun t=>probe p x y t∈marks p).card =
        ∑ t∈T,old t:=by
      simp only [old,card_filter]
      exact sum_comm
    rw [← merge, ← sum_add_distrib]
    simp only [fresh,card_filter_add_card_filter_not,size,
      sum_const,smul_eq_mul,mul_comm]
  have h1:∑ t∈T,old t<=∑ t∈T,(n-t.val+1) :=
    sum_le_sum fun t ht=>turn_exact_count hp (above t ht) (exactLeg t ht)
  have h2:=sum_le_sum (s:=J) (fun y hy=>turn_fresh_size hp best hx
    (free y hy).1 (free y hy).2 out (fun t ht=>(above t ht y hy).ne'))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at h2
  have h3:=turn_collisions p x J T
  rw [offDiag_card,size] at h3
  change 2*(∑ y∈J,fresh y)<=_ at h2
  omega
theorem turn_square_parity (v:ℤ):(v^2) % 2=v % 2:=by
  rw [sq,Int.mul_emod]
  rcases (show v % 2=0∨v % 2=1 by omega) with h|h <;> rw [h] <;> decide
theorem turn_unique {N a b u v:ℤ}
    (size:8000<=N) (au:a<=N) (bu:b<=N) (near:2*N-248<= a+b)
    (ul:0<= u) (uu:u<=N) (vl:0<= v) (vu:v<=N)
    (eq:u^2+v^2=a^2+b^2):u=a∨v=a:=by
  have parity:(u+v) % 2=(a+b) % 2:=by
    have hh:=congrArg (fun k:ℤ=>k % 2) eq
    change (u^2+v^2) % 2=(a^2+b^2) % 2 at hh
    rw [Int.add_emod,Int.add_emod (a^2) (b^2),turn_square_parity,
      turn_square_parity,turn_square_parity,turn_square_parity] at hh
    rw [Int.add_emod,Int.add_emod a b]
    exact hh
  have sum_eq:u+v=a+b:=by
    rcases lt_trichotomy (u+v) (a+b) with h | h | h
    · have le:u+v<= a+b-2:=by omega
      have large:N<= u+v:=by
        by_contra! no
        nlinarith only [size,sq_nonneg (a-b),mul_nonneg ul vl,eq,
          mul_nonneg (sub_nonneg.mpr no.le) (show 0<=N+(u+v) by omega),
          mul_nonneg (show 0<= a+b-(2*N-248) by omega)
            (show 0<= a+b+(2*N-248) by omega),sq_nonneg (N-8000)]
      have maxnorm:u^2+v^2<=N^2+(a+b-2-N)^2:=by
        nlinarith only [mul_nonneg (sub_nonneg.mpr uu) (sub_nonneg.mpr vu),
          mul_nonneg (show 0<= a+b-2-(u+v) by omega)
            (show 0<= a+b-2+(u+v)-2*N by omega)]
      nlinarith only [size,eq,maxnorm,sq_nonneg (a-b),
        mul_nonneg (show 0<=252-(2*N+4-a-b) by omega)
          (show 0<=252+(2*N+4-a-b) by omega)]
    · exact h
    · have le:a+b+2<= u+v:=by omega
      nlinarith only [size,near,eq,sq_nonneg (u-v),
        mul_nonneg (show 0<=248-(a-b) by omega) (show 0<=248+(a-b) by omega),
        mul_nonneg (sub_nonneg.mpr le) (show 0<= u+v+(a+b+2) by omega)]
  have prod:(u-a)*(v-a)=0:=by
    have:=congrArg (fun k:ℤ=>k^2) sum_eq
    nlinarith [congrArg (fun k:ℤ=>k*a) sum_eq]
  simpa only [mul_eq_zero,sub_eq_zero] using prod
theorem turn_corner (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (size:8001<= n) (six:T.card=6)
    (corner:∀ t∈T,t.rev.val+(p t).rev.val<=119)
    (depth:∑ t∈T,t.rev.val<=357):False:=by
  let x:Fin n:=⟨0,by omega⟩
  have hx:x.val=0:=rfl
  let A:=univ.filter fun y:Fin n=>y.val<130
  let J:=A.erase (p x.rev)
  have large:129<=J.card:=by
    have eq:A.image Fin.val=range 130:=by
      ext j
      rw [mem_range]
      constructor
      · intro h
        obtain ⟨t,ht,rfl⟩:=mem_image.mp h
        exact (mem_filter.mp ht).2
      · intro h
        exact mem_image.mpr ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    have count:A.card=130:=by
      rw [← card_image_of_injective A Fin.val_injective,eq,card_range]
    unfold J
    by_cases e:p x.rev∈A
    · rw [card_erase_of_mem e]; omega
    rw [erase_eq_of_notMem e]; omega
  have near:∀ t∈T,2*n<= t.val+(p t).val+121:=by
    intro t ht
    have h:=corner t ht
    simp only [Fin.val_rev] at h
    omega
  have short:∀ y∈J,y.val<130:=fun _ h=>(mem_filter.mp (mem_erase.mp h).2).2
  have moved (y:Fin n) (hy:y.val<130):y.rev≠y:=by
    intro h
    have eq:=congrArg Fin.val h
    rw [Fin.val_rev] at eq
    omega
  have out:x ∉ T:=by
    intro h
    have:=near x h
    omega
  have free:∀ y∈J,y.rev≠y∧y≠p x.rev:=fun y h =>
    ⟨moved y (short y h),(mem_erase.mp h).1⟩
  have above:∀ t∈T,∀ y∈J,y< p t:=by
    intro t ht y hy
    have:=near t ht
    have:=short y hy
    omega
  have exactLeg:∀ t∈T,∀ y∈J,∀ i j:Fin n,i≠j → len p i j=probe p x y t →
      Nat.dist i.val j.val=t.val∨Nat.dist (p i).val (p j).val=t.val:=by
    intro t ht y hy i j _ eq
    have ht':=near t ht
    have hy':=short y hy
    have lim (a b:Fin n):(Nat.dist a.val b.val:ℤ)<=(n:ℤ)-1:=by
      unfold Nat.dist
      omega
    have h:=turn_unique (N:=(n:ℤ)-1) (a:=t) (b:=(p t:ℤ)-y)
      (by omega) (by omega) (by omega) (by omega)
      (by positivity) (lim i j) (by positivity) (lim (p i) (p j)) (by
        rw [rank_dist_square,rank_dist_square]
        unfold len probe at eq
        rw [hx] at eq
        rw [eq]
        ring)
    omega
  have bound:=turn_six_bound hp best (moved x (by omega)) out six free above exactLeg
  have sum:(∑ t∈T,(n-t.val+1))=(∑ t∈T,t.rev.val)+12:=by
    have eq:(∑ t∈T,(n-t.val+1))=∑ t∈T,(t.rev.val+2):=by
      refine sum_congr rfl fun t _ => ?_
      rw [Fin.val_rev]
      omega
    rw [eq,sum_add_distrib,sum_const,six]
    rfl
  omega
theorem turn_transport {q:Equiv.Perm (Fin n)} (best:p∈opt n)
    (kept:marks p ⊆ marks q):q∈opt n:=by
  have le:=card_le_card kept
  have ge:=optimal best q
  rw [score,score] at le ge
  exact mem_filter.mpr ⟨mem_univ _,(le_antisymm ge le).trans (mem_filter.mp best).2⟩
def turnCorner (p:Equiv.Perm (Fin n)) :=
  univ.filter fun t=>t.rev.val+(p t).rev.val<=119
theorem turn_corner_size (hp:Fin.revPerm*p*Fin.revPerm=p)
    (best:p∈opt n) (size:8001<= n):(turnCorner p).card<=5:=by
  by_contra no
  obtain ⟨T,sub,six⟩:=exists_subset_card_eq (show 6<=(turnCorner p).card by omega)
  have near (t:Fin n) (ht:t∈T):t.rev.val+(p t).rev.val<=119 :=
    (mem_filter.mp (sub ht)).2
  by_cases depth:∑ t∈T,t.rev.val<=357
  · exact turn_corner hp best size six near depth
  have both:=sum_le_sum (s:=T) near
  rw [sum_add_distrib,sum_const,smul_eq_mul,six] at both
  have inv:p⁻¹∈opt n:=by
    apply turn_transport best
    intro a ha
    obtain ⟨i,j,ne,eq⟩:=mem_marks.mp ha
    exact mem_marks.mpr ⟨p i,p j,p.injective.ne ne,(turn_len_inv p i j).trans eq⟩
  apply turn_corner (T:=T.image p) (turn_inverse hp) inv size
  · rw [card_image_of_injective _ p.injective,six]
  · intro t ht
    obtain ⟨u,hu,rfl⟩:=mem_image.mp ht
    simpa [add_comm] using near u hu
  · rw [sum_image p.injective.injOn]
    omega
def turnDepth (t:Fin n):=min t.val t.rev.val
theorem turn_concentration (hp:Fin.revPerm*p*Fin.revPerm=p)
    (best:p∈opt n) (size:8001<= n) :
    (univ.filter fun t=>turnDepth t+turnDepth (p t)<=119).card<=20:=by
  let q:=Fin.revPerm*p
  have flip:q∈opt n:=by
    apply turn_transport best
    intro a ha
    obtain ⟨i,j,ne,eq⟩:=mem_marks.mp ha
    refine mem_marks.mpr ⟨i,j,ne, ?_⟩
    rw [← eq]
    simp only [len,q,Equiv.Perm.mul_apply,Fin.revPerm_apply,reverse_delta]
    ring
  have sym:Fin.revPerm*q*Fin.revPerm=q:=by
    unfold q
    rw [mul_assoc,hp]
  let U:=turnCorner p ∪ turnCorner q
  have c:U.card<=10 :=
    (card_union_le _ _).trans (Nat.add_le_add
      (turn_corner_size hp best size) (turn_corner_size sym flip size))
  have sub:(univ.filter fun t=>turnDepth t+turnDepth (p t)<=119) ⊆
      U ∪ U.image Fin.rev:=by
    intro t ht
    have near:=(mem_filter.mp ht).2
    unfold turnDepth at near
    have ready (u:Fin n) (h:u.rev.val+(p u).rev.val<=119 ∨
        u.rev.val+(p u).val<=119):u∈U:=by
      simpa [U,turnCorner,q] using h
    by_cases h:t.rev.val<= t.val
    · exact mem_union_left _ (ready t (by omega))
    apply mem_union_right
    refine mem_image.mpr ⟨t.rev,ready _ ?_,Fin.rev_rev _⟩
    rw [turn_rev hp,Fin.rev_rev,Fin.rev_rev]
    omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add c (card_image_le.trans c)))
end RookProof
namespace RookProof.Corner
open Finset
variable {N L H x y X Y u v:ℤ}
def weight (N u v:ℤ):=u*(N-u)+v*(N-v)
def reading (N u v X Y:ℤ):=(N-u-X)^2+(N-v-Y)^2
structure Depth (N u:ℤ):Prop where
  lo:0<= u
  hi:2*u<=N
theorem lowerWeight (du:Depth N u) (dv:Depth N v) :
    (u+v)*(N-u-v)<= weight N u v∧N*(u+v)<=2*weight N u v:=by
  unfold weight
  constructor
  · nlinarith only [mul_nonneg du.lo dv.lo]
  · nlinarith only [mul_nonneg du.lo (sub_nonneg.mpr du.hi),
      mul_nonneg dv.lo (sub_nonneg.mpr dv.hi)]
theorem depthSum (hn:0<N) (du:Depth N u) (dv:Depth N v)
    (upper:4*weight N u v<=N*(N+40)):2*(u+v)<=N+40:=by
  apply le_of_mul_le_mul_left _ hn
  nlinarith only [upper,(lowerWeight du dv).2]
theorem residual {s:ℤ} (hn:8000<=N) (hl:1<=L) (small:14*L<=N)
    (height:2*N*L<=H) (low:s*(N-s)<=H)
    (ds:0<= s) (high:2*s<=N+40) :
    4*N*L+s^2-2*L*s-2*L^2<2*H:=by
  rcases le_total (3*s) (8*L) with h|h
  · nlinarith only [height,mul_nonneg ds (sub_nonneg.mpr h),
      mul_nonneg (show 0<=L by omega) (sub_nonneg.mpr h),
      mul_pos (show 0<L by omega) (show 0<L by omega)]
  · have lin:12*L+120<=N:=by omega
    nlinarith only [low,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr high),
      mul_nonneg ds (sub_nonneg.mpr lin),hl,sq_nonneg L]
theorem probeCut (hn:8000<=N) (hl:1<=L) (small:14*L<=N)
    (height:2*N*L<=H) (cap:4*H<=N*(N+40))
    (du:Depth N u) (dv:Depth N v) (anchor:weight N u v<=H)
    (hx:X<=L) (hy:Y<=L) :
    2*N^2-reading N u v X Y<2*(weight N u v+H):=by
  have high:=depthSum (by omega:0<N) du dv (le_trans
    (mul_le_mul_of_nonneg_left anchor (by norm_num:(0:ℤ)<=4)) cap)
  have low:(u+v)*(N-(u+v))<=H:=by
    rw [←sub_sub]
    exact (lowerWeight du dv).1.trans anchor
  have r:=residual hn hl small height low (add_nonneg du.lo dv.lo) high
  have ux:0<=2*(N-u)-X-L:=by have:=du.hi; omega
  have vy:0<=2*(N-v)-Y-L:=by have:=dv.hi; omega
  unfold reading weight
  nlinarith only [r,mul_nonneg du.lo dv.lo,mul_nonneg (sub_nonneg.mpr hx) ux,
    mul_nonneg (sub_nonneg.mpr hy) vy]
theorem pairIdentity (N a b c d:ℤ) :
    2*N^2-((a-b)^2+(c-d)^2) =
      2*(weight N a c+weight N b d)+(a+b-N)^2+(c+d-N)^2:=by
  unfold weight
  ring
theorem shallow (hn:8000<=N) (du:Depth N u) (dv:Depth N v)
    (h:weight N u v<=118*N):u+v<=119:=by
  obtain ⟨low,high⟩:=lowerWeight du dv
  have le:u+v<=236:=by
    apply le_of_mul_le_mul_left _ (show 0<N by omega)
    nlinarith only [high,h]
  by_contra! big
  nlinarith only [low,h,hn,mul_nonneg (show 0<= u+v-120 by omega)
    (show 0<=N-u-v-120 by omega)]
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
def side (n:ℕ):ℤ:=(n:ℤ)-1
def depth (i:Fin n):ℤ:=min (i:ℤ) (side n-i)
def mass (p:Equiv.Perm (Fin n)) (i:Fin n):=weight (side n) (depth i) (depth (p i))
theorem depth_ok (i:Fin n):Depth (side n) (depth i):=by
  unfold depth side
  constructor <;> omega
theorem depth_invariance (i:Fin n) :
    depth i*(side n-depth i)=i.val*(side n-i):=by
  unfold depth
  rcases le_total (i:ℤ) (side n-i) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    ring
theorem mass_eq (p:Equiv.Perm (Fin n)) (i:Fin n) :
    mass p i=weight (side n) i (p i):=by
  unfold mass weight
  rw [depth_invariance,depth_invariance]
theorem witnessCut (hn:8001<= n) (hl:1<=L) (small:14*L<= side n)
    (height:2*side n*L<=H) (cap:4*H<= side n*(side n+40))
    {i a b:Fin n} (anchor:mass p i<=H) (hx:X<=L) (hy:Y<=L)
    (e:len p a b=reading (side n) (depth i) (depth (p i)) X Y) :
    mass p a+mass p b< mass p i+H:=by
  have cut:=probeCut (by unfold side; omega:8000<= side n) hl small height cap
    (depth_ok i) (depth_ok (p i)) anchor hx hy
  rw [←e,len,pairIdentity,←mass_eq p a,←mass_eq p b] at cut
  unfold mass at *
  linarith only [cut,sq_nonneg ((a:ℤ)+b-side n),sq_nonneg ((p a:ℤ)+p b-side n)]
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H L:ℤ}
def below (p:Equiv.Perm (Fin n)) (H:ℤ):=univ.filter (fun i=>mass p i<H)
def atMost (p:Equiv.Perm (Fin n)) (H:ℤ):=univ.filter (fun i=>mass p i<=H)
def close (p:Equiv.Perm (Fin n)) :=
  univ.filter (fun i=>depth i+depth (p i)<=119)
structure Threshold (p:Equiv.Perm (Fin n)) (H:ℤ):Prop where
  cap:4*H<= side n*(side n+40)
  large:21<=(atMost p H).card
  few:(below p H).card<=20
  attained:∃ i,mass p i=H
theorem extremes (hn:8001<= n) :
    ∃ E:Finset (Fin n),E.card=21∧∀ i∈E,depth i<=10:=by
  let a:Fin n:=⟨10,by omega⟩
  let b:Fin n:=⟨n-10,by omega⟩
  have ha (i:Fin n) (hi:i∈Iic a):i.val<=10:=show i<= a from mem_Iic.mp hi
  have hb (i:Fin n) (hi:i∈Ici b):n-10<= i.val:=show b<= i from mem_Ici.mp hi
  have dis:Disjoint (Iic a) (Ici b):=disjoint_left.mpr fun i hi hj=>by
    have:=ha i hi
    have:=hb i hj
    omega
  refine ⟨Iic a ∪ Ici b,?_,?_⟩
  · rw [card_union_of_disjoint dis,Fin.card_Iic,Fin.card_Ici]
    dsimp [a,b]
    omega
  · intro i hi
    unfold depth side
    rcases mem_union.mp hi with h|h
    · have:=ha i h
      omega
    · have:=hb i h
      omega
theorem mass_cap (p:Equiv.Perm (Fin n)) (i:Fin n) (h:depth i<=10) :
    4*mass p i<= side n*(side n+40):=by
  have pos:0<= side n:=by have:=i.isLt; unfold side; omega
  unfold mass weight
  nlinarith only [sq_nonneg (depth i),sq_nonneg (side n-2*depth (p i)),
    mul_nonneg pos (sub_nonneg.mpr h)]
theorem threshold_exists (hn:8001<= n) (p:Equiv.Perm (Fin n)) :
    ∃ H:ℤ,Threshold p H:=by
  let levels:=univ.image (mass p)
  let ok:=levels.filter (fun h=>21<=(atMost p h).card)
  have choose {E:Finset (Fin n)} (size:21<=E.card) :
      ∃ i∈E,mass p i∈ok:=by
    have ne:=(card_pos.mp (show 0<E.card by omega)).image (mass p)
    obtain ⟨i,hi,he⟩:=mem_image.mp (max'_mem (E.image (mass p)) ne)
    have sub:E ⊆ atMost p (mass p i):=by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [he]
      exact le_max' (E.image (mass p)) _ (mem_image_of_mem _ hj)
    exact ⟨i,hi,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
      size.trans (card_le_card sub)⟩⟩
  obtain ⟨E,ce,short⟩:=extremes hn
  obtain ⟨i,hi,good⟩:=choose ce.ge
  have ne:ok.Nonempty:=⟨_,good⟩
  let h:=ok.min' ne
  have mem:h∈ok:=min'_mem ok ne
  obtain ⟨level,large⟩:=mem_filter.mp mem
  obtain ⟨a,_,eq⟩:=mem_image.mp level
  refine ⟨h,?_,large,?_,a,eq⟩
  · have le:h<= mass p i:=min'_le ok _ good
    have:=mass_cap p i (short i hi)
    omega
  · by_contra! many
    obtain ⟨b,hb,mb⟩:=choose (show 21<=(below p h).card by omega)
    exact (not_lt_of_ge (show h<= mass p b from min'_le ok _ mb)) (mem_filter.mp hb).2
theorem Threshold.close (th:Threshold p H) (hn:8001<= n)
    (h:H<=118*side n):21<=(Corner.close p).card:=by
  apply th.large.trans
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,shallow (by unfold side; omega)
    (depth_ok i) (depth_ok (p i)) ((mem_filter.mp hi).2.trans h)⟩
theorem Threshold.fixed (th:Threshold p H) (hn:8001<= n)
    (height:2*side n*L<=H) (hl:1<=L) :
    (univ.filter (fun i=>p i=i∧depth i<=L)).card<=20:=by
  refine le_trans (card_le_card ?_) th.few
  intro i hi
  obtain ⟨fix,near⟩:=(mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have pos:0< side n:=by unfold side; omega
  unfold mass weight
  rw [fix]
  rcases eq_or_lt_of_le near with h|h
  · rw [h]
    nlinarith only [height,mul_pos (show 0<L by omega) (show 0<L by omega)]
  · nlinarith only [height,sq_nonneg (depth i),mul_pos pos (sub_pos.mpr h)]
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {N u v x y a b X Y:ℤ}
theorem depth230 (hn:8000<=N) (du:Depth N u) (dv:Depth N v)
    (h:weight N u v<=224*N):u+v<=230:=by
  obtain ⟨low,high⟩:=lowerWeight du dv
  have le:u+v<=448:=by
    apply le_of_mul_le_mul_left _ (show 0<N by omega)
    nlinarith only [high,h]
  by_contra! big
  nlinarith only [low,h,hn,mul_nonneg (show 0<= u+v-231 by omega)
    (show 0<=N-u-v-231 by omega)]
theorem exceptional_sums (hn:8000<=N) (hx:0<= x) (hy:0<= y)
    (xn:x<=N) (yn:y<=N) (hs:2*N-348<= x+y) (hd : |x-y| <= 289)
    (ha:0<= a) (hb:0<= b) (an:a<=N) (bn:b<=N)
    (eq:a^2+b^2=x^2+y^2)
    (bad:¬ ((a=x∧b=y)∨(a=y∧b=x))) :
    (a+b=x+y-2∧250 <= |a-b|) ∨
    (a+b=x+y+2∧250 <= |x-y| ∧ |a-b| <= 144):=by
  obtain ⟨k,hk⟩:=legSumParity eq
  have big:15652<= x+y:=by omega
  have g : |a-b|^2=(a-b)^2:=sq_abs _
  have z : |x-y|^2=(x-y)^2:=sq_abs _
  have identity:(a-b)^2+4*k*(x+y+k)=(x-y)^2:=by
    nlinarith only [eq,congrArg (fun w:ℤ=>w^2) hk]
  rcases lt_trichotomy k 0 with h|h|h
  · let l := -k
    let D:=2*N-x-y
    have pos:1<= l:=by dsimp [l]; omega
    have dd:0<=D∧D<=348:=by dsimp [D]; omega
    have aa:a^2<=N*a:=by nlinarith only [mul_nonneg ha (sub_nonneg.mpr an)]
    have bb:b^2<=N*b:=by nlinarith only [mul_nonneg hb (sub_nonneg.mpr bn)]
    have dl:2*l<=D:=by
      apply le_of_mul_le_mul_left _ (show 0<N by omega)
      dsimp [l,D]
      nlinarith only [aa,bb,eq,sq_nonneg (N-x),sq_nonneg (N-y),
        congrArg (fun w:ℤ=>N*w) hk]
    have bound : |a-b| <= D+2*l:=by dsimp [D,l]; rw [abs_le]; constructor <;> omega
    have bound2 : |a-b|^2<=(D+2*l)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) bound 2
    have id : |a-b|^2=(x-y)^2+4*l*(2*N-D-l):=by
      dsimp [D,l]
      nlinarith only [identity,g]
    have small:8*l*(N-D-l)<=D^2:=by
      nlinarith only [bound2,id,sq_nonneg (x-y)]
    have one:l=1:=by
      by_contra ne
      have le:2*(N-D-2)<= l*(N-D-l):=by
        nlinarith only [mul_nonneg (show 0<= l-2 by omega)
          (show 0<=N-D-l-2 by omega)]
      have d2:D^2<=(348:ℤ)^2:=pow_le_pow_left₀ dd.1 dd.2 2
      nlinarith only [hn,dd.2,le,small,d2]
    rw [one] at id
    refine .inl ⟨by dsimp [l] at one; omega,?_⟩
    by_contra! tiny
    have lo:=pow_le_pow_left₀ (abs_nonneg (a-b)) tiny.le 2
    nlinarith only [lo,id,hn,dd.2,sq_nonneg (x-y)]
  · rw [h] at hk
    have same:a+b=x+y:=by omega
    have prod:(a-x)*(a-y)=0:=by
      nlinarith only [eq,congrArg (fun w:ℤ=>w^2) (show b=x+y-a by omega)]
    exfalso
    apply bad
    rcases mul_eq_zero.mp prod with hh|hh <;> omega
  · have upper : |x-y|^2<=(289:ℤ)^2:=pow_le_pow_left₀ (abs_nonneg _) hd 2
    have one:k=1:=by
      by_contra ne
      have le:(2:ℤ)*15652<= k*(x+y+k) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      nlinarith only [le,upper,z,identity,sq_nonneg (a-b)]
    rw [one] at identity
    refine .inr ⟨by omega,?_,?_⟩
    · by_contra! tiny
      have lo:=pow_le_pow_left₀ (abs_nonneg (x-y)) tiny.le 2
      nlinarith only [identity,z,lo,big,sq_nonneg (a-b)]
    · by_contra! large
      have lo:=pow_le_pow_left₀ (show (0:ℤ)<=145 by norm_num)
        (show 145 <= |a-b| by omega) 2
      nlinarith only [identity,z,g,upper,lo,big]
def Box (P:ℤ × ℤ):=0<=P.1∧P.1<=59∧0<=P.2∧P.2<=59
def Gap (u v:ℤ) (P:ℤ × ℤ):=v-u-P.1+P.2
def Total (N u v:ℤ) (P:ℤ × ℤ):=2*N-u-v-P.1-P.2
def Exceptional (N u v:ℤ) (P:ℤ × ℤ) :=
  Box P∧∃ a b:ℤ,0<= a∧a<=N∧0<= b∧b<=N ∧
    a^2+b^2=reading N u v P.1 P.2 ∧
    ¬ ((a=N-u-P.1∧b=N-v-P.2)∨(a=N-v-P.2∧b=N-u-P.1))
def Fits (N u v:ℤ) (P:ℤ × ℤ) (d:ℤ) :=
  Box P ∧
    ((d=P.2-P.1+59∧∃ g:ℤ,250<= g ∧
      g^2=(Gap u v P)^2+4*(Total N u v P-1)) ∨
     (119<= d∧d<=263∧250 <= |Gap u v P| ∧
       |Gap u v P|^2=(d-119)^2+4*(Total N u v P+1)))
theorem Exceptional.fits {P:ℤ × ℤ} (hn:8000<=N) (hu:0<= u)
    (hv:0<= v) (sum:u+v<=230) (he:Exceptional N u v P) :
    ∃ d∈Icc (0:ℤ) 263,Fits N u v P d:=by
  obtain ⟨bx,a,b,ha,an,hb,bn,eq,bad⟩:=he
  let x:=N-u-P.1
  let y:=N-v-P.2
  have g:Gap u v P=x-y:=by dsimp [x,y,Gap]; ring
  have s:Total N u v P=x+y:=by dsimp [x,y,Total]; ring
  have e:a^2+b^2=x^2+y^2:=eq
  have h:=bx
  unfold Box at h
  have small:=exceptional_sums (x:=x) (y:=y) hn
    (by dsimp [x]; omega) (by dsimp [y]; omega)
    (by dsimp [x]; omega) (by dsimp [y]; omega)
    (by dsimp [x,y]; omega) (by rw [abs_le]; dsimp [x,y]; constructor <;> omega)
    ha hb an bn e bad
  rcases small with ⟨hs,large⟩|⟨hs,large,tiny⟩
  · refine ⟨P.2-P.1+59,mem_Icc.mpr ⟨by omega,by omega⟩,bx,
      .inl ⟨rfl,|a-b|,large,?_⟩⟩
    rw [sq_abs,g,s]
    nlinarith only [e,congrArg (fun w:ℤ=>w^2) hs]
  · have pos:=abs_nonneg (a-b)
    refine ⟨119+|a-b|,mem_Icc.mpr ⟨by omega,by omega⟩,bx,
      .inr ⟨by omega,by omega,by rwa [g],?_⟩⟩
    rw [show (119:ℤ)+|a-b|-119 = |a-b| by omega,g,s,sq_abs,sq_abs]
    nlinarith only [e,congrArg (fun w:ℤ=>w^2) hs]
theorem square_separated {g h:ℤ} (pos:250<= g) (pos':250<= h)
    (le:g^2<= h^2+472) (ge:h^2<= g^2+472):g=h:=by
  rcases lt_trichotomy g h with a|a|a
  · have grow:(g+1)^2<= h^2 :=
      pow_le_pow_left₀ (by omega) (by omega) 2
    nlinarith only [pos,ge,grow]
  · exact a
  · have grow:(h+1)^2<= g^2 :=
      pow_le_pow_left₀ (by omega) (by omega) 2
    nlinarith only [pos',le,grow]
theorem recover {P Q:ℤ × ℤ} (s:Total N u v P=Total N u v Q)
    (g:Gap u v P=Gap u v Q):P=Q:=by
  unfold Gap at g
  unfold Total at s
  exact Prod.ext (by omega) (by omega)
theorem Fits.inj {P Q:ℤ × ℤ} {d:ℤ} (hp:Fits N u v P d) (hq:Fits N u v Q d) :
    P=Q:=by
  obtain ⟨bp,p⟩:=hp
  obtain ⟨bq,q⟩:=hq
  unfold Box at bp bq
  have a:Total N u v P<=Total N u v Q+118:=by unfold Total; omega
  have b:Total N u v Q<=Total N u v P+118:=by unfold Total; omega
  rcases p with ⟨dp,g,pg,ge⟩ | ⟨dp,_,pg,ge⟩ <;>
    rcases q with ⟨dq,h,qh,he⟩ | ⟨dq,_,qh,he⟩
  · have same:Gap u v P=Gap u v Q:=by unfold Gap; omega
    rw [same] at ge
    have gh:=square_separated pg qh (by omega) (by omega)
    rw [gh] at ge
    exact recover (N:=N) (u:=u) (v:=v) (by omega) same
  · omega
  · omega
  · have same:=square_separated pg qh (by omega) (by omega)
    rw [same] at ge
    refine recover (N:=N) (u:=u) (v:=v) (by omega) ?_
    unfold Gap at *
    rcases le_total 0 (v-u-P.1+P.2) with p|p <;>
      rcases le_total 0 (v-u-Q.1+Q.2) with q|q
    · rw [abs_of_nonneg p,abs_of_nonneg q] at same
      exact same
    · rw [abs_of_nonneg p] at pg
      rw [abs_of_nonpos q] at qh
      omega
    · rw [abs_of_nonpos p] at pg
      rw [abs_of_nonneg q] at qh
      omega
    · rw [abs_of_nonpos p,abs_of_nonpos q] at same
      omega
end RookProof.Corner
namespace RookProof.Corner
open Finset
theorem Fits.shorter {N u v d:ℤ} {P:ℤ × ℤ}
    (h:Fits N u v P d) (hn:8000<=N) (hu:0<= u) (hv:0<= v)
    (sum:u+v<=230):d<=262:=by
  obtain ⟨bx,hs⟩:=h
  unfold Box at bx
  rcases hs with ⟨e,_⟩ | ⟨_,up,_,e⟩
  · omega
  · by_contra! bad
    have top:d=263:=by omega
    have gap : |Gap u v P| <= 289:=by unfold Gap; rw [abs_le]; constructor <;> omega
    have big:15652<=Total N u v P:=by unfold Total; omega
    rw [top] at e
    rcases eq_or_lt_of_le gap with h|h
    · rw [h] at e
      norm_num at e
      omega
    · have sq:=pow_le_pow_left₀ (abs_nonneg (Gap u v P))
        (show |Gap u v P| <= 288 by omega) 2
      nlinarith only [big,e,sq]
theorem exceptional_263 {N u v:ℤ} (hn:8000<=N) (hu:0<= u) (hv:0<= v)
    (sum:u+v<=230) {S:Finset (ℤ × ℤ)}
    (all:∀ P∈S,Exceptional N u v P):S.card<=263:=by
  classical
  choose! f hf fits using fun P h=>Exceptional.fits hn hu hv sum (all P h)
  have incl:S.image f ⊆ Icc (0:ℤ) 262:=by
    intro d hd
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hf P hP)).1,(fits P hP).shorter hn hu hv sum⟩
  have inj:Set.InjOn f (S:Set (ℤ × ℤ)):=by
    intro P hP Q hQ eq
    have hg:=fits P hP
    rw [eq] at hg
    exact hg.inj (fits Q hQ)
  have le:=card_le_card incl
  rw [card_image_iff.mpr inj,Int.card_Icc] at le
  exact le
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H:ℤ}
def exactLegs (p:Equiv.Perm (Fin n)) (i:Fin n) (P:ℤ × ℤ) :=
  ∃ a b:Fin n,a≠b ∧
    ((|(a:ℤ)-b| = side n-depth i-P.1 ∧ |(p a:ℤ)-p b| = side n-depth (p i)-P.2) ∨
     (|(a:ℤ)-b| = side n-depth (p i)-P.2 ∧ |(p a:ℤ)-p b| = side n-depth i-P.1))
def oldCell (p:Equiv.Perm (Fin n)) (i:Fin n) (P:ℤ × ℤ) :=
  Box P∧reading (side n) (depth i) (depth (p i)) P.1 P.2∈marks p
theorem old_bound {i:Fin n} (hn:8001<= n) (h:mass p i<=224*side n)
    {S T:Finset (ℤ × ℤ)} (old:∀ P∈S,oldCell p i P)
    (covers:∀ P∈S,exactLegs p i P → P∈T) :
    S.card<=T.card+263:=by
  have n8:8000<= side n:=by unfold side; omega
  have sum:=depth230 n8 (depth_ok i) (depth_ok (p i)) h
  have gaps (a b:Fin n) : |(a:ℤ)-b| <= side n:=by
    rw [abs_le]
    unfold side
    constructor <;> omega
  have bad:(S \ T).card<=263:=by
    apply exceptional_263 n8 (depth_ok i).lo (depth_ok (p i)).lo sum
    intro P hP
    obtain ⟨hs,ht⟩:=mem_sdiff.mp hP
    obtain ⟨bx,mark⟩:=old P hs
    obtain ⟨a,b,ne,eq⟩:=mem_marks.mp mark
    refine ⟨bx,|(a:ℤ)-b|,|(p a:ℤ)-p b|,abs_nonneg _,gaps a b,abs_nonneg _,
      gaps _ _,?_,fun he=>ht (covers P hs ⟨a,b,ne,he⟩)⟩
    rw [sq_abs,sq_abs]
    exact eq
  have all:=card_sdiff_add_card_inter S T
  have small:(S ∩ T).card<=T.card:=card_le_card inter_subset_right
  omega
theorem Threshold.anchors (th:Threshold p H) :
    ∃ A:Finset (Fin n),A.card=21∧below p H ⊆ A∧A ⊆ atMost p H:=by
  have sub:below p H ⊆ atMost p H:=fun i hi =>
    mem_filter.mpr ⟨mem_univ _,le_of_lt (mem_filter.mp hi).2⟩
  obtain ⟨A,hA,hB,hC⟩:=exists_subsuperset_card_eq sub
    (show (below p H).card<=21 by have:=th.few; omega) th.large
  exact ⟨A,hC,hA,hB⟩
theorem early_sum {A:Finset (Fin n)} (size:A.card=21)
    (inner:below p H ⊆ A) (outer:A ⊆ atMost p H) :
    (∑ i∈A,(below p (mass p i)).card)<=210:=by
  let d (i j:Fin n):ℕ:=if mass p j< mass p i then 1 else 0
  have row (i:Fin n) (hi:i∈A) :
      (below p (mass p i)).card=∑ j∈A,d i j:=by
    have le:mass p i<=H:=(mem_filter.mp (outer hi)).2
    have eq:below p (mass p i)=A.filter (fun j=>mass p j< mass p i):=by
      ext j
      constructor
      · intro h
        have lt:=(mem_filter.mp h).2
        exact mem_filter.mpr ⟨inner (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le lt le⟩),lt⟩
      · intro h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    rw [eq]
    simp [d,sum_boole]
  have pair:∀ i∈A,(∑ j∈A,(d i j+d j i))<=20:=by
    intro i hi
    calc
      _<=∑ j∈A,(if j≠i then 1 else 0:ℕ):=by
        apply sum_le_sum
        intro j _
        by_cases h:j=i
        · simp [d,h]
        · simp only [d,if_pos h]
          split_ifs <;> omega
      _=20:=by
        rw [sum_boole,filter_ne',card_erase_of_mem hi,size]
        norm_num
  rw [sum_congr rfl row]
  have bound:=sum_le_card_nsmul A _ 20 pair
  simp only [sum_add_distrib,size,smul_eq_mul] at bound
  rw [sum_comm (s:=A) (t:=A) (f:= fun i j=>d j i)] at bound
  omega
theorem exact_linear {c e:ℕ} (lim:e<=20)
    (bound:2*c<=98*e+(20-e)^2):c<=200+39*e:=by
  have narrow:(20-e)^2<=20*(20-e):=by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  omega
theorem small_impossible {A:Finset (Fin n)}
    {S T:Fin n → Finset (ℤ × ℤ)} (hn:8001<= n) (th:Threshold p H)
    (low:H<=224*side n) (size:A.card=21)
    (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (old:∀ i∈A,∀ P∈S i,oldCell p i P)
    (covers:∀ i∈A,∀ P∈S i,exactLegs p i P → P∈T i)
    (many:17934<=∑ i∈A,(S i).card)
    (bound:∀ i∈A,let e:=(below p (mass p i)).card
      2*(T i).card<=98*e+(20-e)^2):False:=by
  have total:=early_sum size inner outer
  have up:(∑ i∈A,(S i).card) <=
      ∑ i∈A,(463+39*(below p (mass p i)).card):=by
    refine sum_le_sum ?_
    intro i hi
    have massle:mass p i<=H:=(mem_filter.mp (outer hi)).2
    have sub:below p (mass p i) ⊆ below p H:=fun j hj =>
      mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 massle⟩
    have e:=(card_le_card sub).trans th.few
    have t:=exact_linear e (bound i hi)
    have s:=old_bound hn (massle.trans low) (old i hi) (covers i hi)
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,size,←mul_sum] at up
  omega
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H:ℤ} {i:Fin n}
def fromPair (p:Equiv.Perm (Fin n)) (i:Fin n) (z:Fin n × Fin n):ℤ × ℤ :=
  (side n-depth i-|(z.1:ℤ)-z.2|,side n-depth (p i)-|(p z.1:ℤ)-p z.2|)
theorem swap_pair (p:Equiv.Perm (Fin n)) (i a b:Fin n) :
    fromPair p i (b,a)=fromPair p i (a,b):=by
  simp only [fromPair,abs_sub_comm (b:ℤ) a,abs_sub_comm (p b:ℤ) (p a)]
theorem fromPair_length (p:Equiv.Perm (Fin n)) (i a b:Fin n) :
    len p a b=reading (side n) (depth i) (depth (p i))
      (fromPair p i (a,b)).1 (fromPair p i (a,b)).2:=by
  simp only [fromPair,reading,sub_sub_cancel,sq_abs,len]
theorem exact_orient {P:ℤ × ℤ} (hp:p⁻¹=p) (e:exactLegs p i P) :
    ∃ a b:Fin n,a≠b∧fromPair p i (a,b)=P:=by
  obtain ⟨a,b,ne,h⟩:=e
  rcases h with ⟨r,c⟩ | ⟨r,c⟩
  · refine ⟨a,b,ne,?_⟩
    simp only [fromPair,r,c,sub_sub_cancel]
  · refine ⟨p a,p b,p.injective.ne ne,?_⟩
    simp only [fromPair,(diagonal hp).twice,r,c,sub_sub_cancel]
def headPairs (p:Equiv.Perm (Fin n)) (i:Fin n) (X:Finset ℤ) :=
  ((below p (mass p i)) ×ˢ univ).filter fun z=>(fromPair p i z).1∈X ∧
    side n<2 * |(z.1:ℤ)-z.2|
theorem head_count (p:Equiv.Perm (Fin n)) (i:Fin n) (X:Finset ℤ) :
    ((headPairs p i X).image (fromPair p i)).card <=
      (below p (mass p i)).card*X.card:=by
  let f:=fun z:Fin n × Fin n=>(z.1,(fromPair p i z).1)
  have incl:(headPairs p i X).image f ⊆ below p (mass p i) ×ˢ X:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.1⟩
  have inj:Set.InjOn f (headPairs p i X:Set (Fin n × Fin n)):=by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    have ac:a=c:=congrArg Prod.fst eq
    subst c
    have e:=congrArg Prod.snd eq
    have big:=(mem_filter.mp hab).2.2
    simp only [f,fromPair,side] at e big
    have bd:b=d:=by
      rcases le_total (a:ℤ) b with h|h <;> rcases le_total (a:ℤ) d with k|k
      · rw [abs_of_nonpos (by omega:(a:ℤ)-b<=0)] at e big
        rw [abs_of_nonpos (by omega:(a:ℤ)-d<=0)] at e
        omega
      · rw [abs_of_nonpos (by omega:(a:ℤ)-b<=0)] at e big
        rw [abs_of_nonneg (by omega:0<=(a:ℤ)-d)] at e
        omega
      · rw [abs_of_nonneg (by omega:0<=(a:ℤ)-b)] at e big
        rw [abs_of_nonpos (by omega:(a:ℤ)-d<=0)] at e
        omega
      · rw [abs_of_nonneg (by omega:0<=(a:ℤ)-b)] at e big
        rw [abs_of_nonneg (by omega:0<=(a:ℤ)-d)] at e
        omega
    rw [bd]
  have le:=card_le_card incl
  rw [card_image_iff.mpr inj,card_product] at le
  exact card_image_le.trans le
def ordered (M:Finset (Fin n)):=(M ×ˢ M).filter fun z=>z.1< z.2
theorem ordered_count (M:Finset (Fin n)):2*(ordered M).card<=M.card^2:=by
  have dis:Disjoint (ordered M) ((ordered M).image Prod.swap):=by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨w,hw,rfl⟩:=mem_image.mp h
    exact (not_lt_of_ge (mem_filter.mp hw).2.le) (mem_filter.mp hz).2
  have sub:ordered M ∪ (ordered M).image Prod.swap ⊆ M ×ˢ M:=by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact (mem_filter.mp h).1
    obtain ⟨w,hw,rfl⟩:=mem_image.mp h
    have hm:=mem_product.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨hm.2,hm.1⟩
  have le:=card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective,
    card_product,←two_mul,←sq] at le
  exact le
theorem exact_count {S:Finset (ℤ × ℤ)} {X:Finset ℤ}
    (hp:p⁻¹=p) (hn:8001<= n) (th:Threshold p H)
    (low:118*side n<=H) (high:H<=224*side n) (anchor:mass p i<=H)
    (size:X.card<=49)
    (cells:∀ P∈S,Box P∧exactLegs p i P∧P.1∈X) :
    let e:=(below p (mass p i)).card
    2*S.card<=98*e+(20-e)^2:=by
  let E:=below p (mass p i)
  let M:=below p H \ E
  have n8:8000<= side n:=by unfold side; omega
  have du:=depth_ok i
  have dv:=depth_ok (p i)
  have sum:=depth230 n8 du dv (anchor.trans high)
  let U:=(headPairs p i X).image (fromPair p i)
  let V:=(ordered M).image (fromPair p i)
  have sub:S ⊆ U ∪ V:=by
    intro P hP
    obtain ⟨bx,exactP,col⟩:=cells P hP
    obtain ⟨a,b,ne,pair⟩:=exact_orient hp exactP
    have eq:=fromPair_length p i a b
    rw [pair] at eq
    unfold Box at bx
    have cut:=witnessCut (L:=59) hn (by norm_num) (by omega) (by omega)
      th.cap anchor bx.2.1 bx.2.2.2 eq
    have big:side n<2 * |(a:ℤ)-b| := by
      have e:=congrArg Prod.fst pair
      simp only [fromPair] at e
      have:=dv.lo
      omega
    have head (x y:Fin n) (h:mass p x< mass p i)
        (same:fromPair p i (x,y)=P) (far:side n<2 * |(x:ℤ)-y|):P∈U:=by
      refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,?_,far⟩,same⟩
      rwa [same]
    have swap:=(swap_pair p i a b).trans pair
    by_cases ea:mass p a< mass p i
    · exact mem_union_left _ (head a b ea pair big)
    by_cases eb:mass p b< mass p i
    · exact mem_union_left _ (head b a eb swap (by rwa [abs_sub_comm]))
    have ma:a∈M:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
      fun h=>ea (mem_filter.mp h).2⟩
    have mb:b∈M:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
      fun h=>eb (mem_filter.mp h).2⟩
    apply mem_union_right
    rcases lt_or_gt_of_ne ne with h|h
    · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,h⟩,pair⟩
    · exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨mb,ma⟩,h⟩,swap⟩
  have le:=(card_le_card sub).trans (card_union_le U V)
  have us:U.card<=E.card*49:=(head_count p i X).trans (Nat.mul_le_mul_left _ size)
  have subE:E ⊆ below p H:=fun j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 anchor⟩
  have ms:M.card<=20-E.card:=by
    unfold M
    rw [card_sdiff_of_subset subE]
    exact Nat.sub_le_sub_right th.few _
  have vs:2*V.card<=(20-E.card)^2 :=
    (Nat.mul_le_mul_left 2 (show V.card<=(ordered M).card from card_image_le)).trans
      ((ordered_count M).trans (Nat.pow_le_pow_left ms 2))
  change 2*S.card<=98*E.card+(20-E.card)^2
  omega
theorem small_diagonal {A:Finset (Fin n)} {S:Fin n → Finset (ℤ × ℤ)}
    (hp:p⁻¹=p) (hn:8001<= n) (th:Threshold p H)
    (low:118*side n<=H) (high:H<=224*side n)
    (size:A.card=21) (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (old:∀ i∈A,∀ P∈S i,oldCell p i P)
    (rows:∀ i∈A,((S i).image Prod.fst).card<=49)
    (many:17934<=∑ i∈A,(S i).card):False:=by
  classical
  let T (i:Fin n):=(S i).filter (exactLegs p i)
  refine small_impossible (T:=T) hn th high size inner outer old
    (fun _ _ _ h e=>mem_filter.mpr ⟨h,e⟩) many ?_
  intro i hi
  apply exact_count hp hn th low high (mem_filter.mp (outer hi)).2 (rows i hi)
  intro P hP
  obtain ⟨hs,e⟩:=mem_filter.mp hP
  exact ⟨(old i hi P hs).1,e,mem_image_of_mem _ hs⟩
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H:ℤ}
theorem turnDepth_eq (t:Fin n):(turnDepth t:ℤ)=depth t:=by
  unfold turnDepth depth side
  rw [Fin.val_rev]
  omega
theorem turn_near (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (size:8001<= n):(close p).card<=20:=by
  have h:=turn_concentration hp best size
  refine le_trans (card_le_card ?_) h
  intro i hi
  have e:=(mem_filter.mp hi).2
  rw [← turnDepth_eq, ← turnDepth_eq] at e
  exact mem_filter.mpr ⟨mem_univ i,by omega⟩
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
def collisions (A:Finset (Fin n)) (f:Fin n → ℤ) :=
  (ordered A).filter (fun e=>f e.1=f e.2)
theorem point_charge (A:Finset (Fin n)) (f:Fin n → ℤ) (K:Finset ℤ)
    (fresh:(A.image f \ K).card<=3) :
    A.card<=3+(A.filter (fun i=>f i∈K)).card+(collisions A f).card:=by
  let O:=A.filter (fun i=>f i∈K)
  let D:=(collisions A f).image Prod.snd
  let Z:=A \ (O ∪ D)
  have az {i:Fin n} (hi:i∈Z):i∈A:=(mem_sdiff.mp hi).1
  have distinct {i j:Fin n} (hi:i∈Z) (hj:j∈Z) (lt:i< j) :
      f i≠f j:=by
    intro eq
    exact (mem_sdiff.mp hj).2 (mem_union_right _
      (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨az hi,az hj⟩,lt⟩,eq⟩,rfl⟩))
  have inj:Set.InjOn f (Z:Set (Fin n)):=by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct hi hj h eq).elim
    · exact h
    · exact (distinct hj hi h eq.symm).elim
  have sub:Z.image f ⊆ A.image f \ K:=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hd
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ (az hi),
      fun h=>(mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨az hi,h⟩))⟩
  have lim:=(card_le_card sub).trans fresh
  rw [card_image_iff.mpr inj] at lim
  have rest:Z.card+(A ∩ (O ∪ D)).card=A.card :=
    card_sdiff_add_card_inter A (O ∪ D)
  have le:(A ∩ (O ∪ D)).card<=O.card+D.card :=
    (card_le_card inter_subset_right).trans (card_union_le _ _)
  have dl:D.card<=(collisions A f).card:=card_image_le
  change A.card<=3+O.card+(collisions A f).card
  omega
theorem ordered_sharp (M:Finset (Fin n)) :
    2*(ordered M).card+M.card<=M.card^2:=by
  have dis:Disjoint (ordered M) ((ordered M).image Prod.swap):=by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨w,hw,rfl⟩:=mem_image.mp h
    exact (not_lt_of_ge (mem_filter.mp hw).2.le) (mem_filter.mp hz).2
  have sub:ordered M ∪ (ordered M).image Prod.swap ⊆ M.offDiag:=by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨hm,lt⟩:=mem_filter.mp h
      exact mem_offDiag.mpr ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,lt.ne⟩
    obtain ⟨w,hw,rfl⟩:=mem_image.mp h
    obtain ⟨hm,lt⟩:=mem_filter.mp hw
    exact mem_offDiag.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1,lt.ne.symm⟩
  have le:=card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective,
    offDiag_card,←sq,←two_mul] at le
  have h:M.card<=M.card^2:=Nat.le_self_pow (by norm_num) _
  omega
abbrev Grid (n:ℕ):=Finset (Fin n × Fin n)
def observations (p:Equiv.Perm (Fin n)) (G:Grid n) (i:Fin n) :=
  G.filter (fun z=>probe p z.1 z.2 i∈marks p)
theorem equal_probe_col {i j x y z:Fin n} (ne:i≠j)
    (hy:probe p x y i=probe p x y j) (hz:probe p x z i=probe p x z j) :
    y=z:=by
  unfold probe at hy hz
  have prod:((y:ℤ)-z)*((p i:ℤ)-p j)=0:=by
    nlinarith only [hy,hz]
  have pn:=p.injective.ne ne
  rcases mul_eq_zero.mp prod with h|h <;> omega
theorem collision_rows {G:Grid n} {i j:Fin n} (ne:i≠j) :
    (G.filter (fun z=>probe p z.1 z.2 i=probe p z.1 z.2 j)).card <=
      (G.image Prod.fst).card:=by
  let D:=G.filter (fun z=>probe p z.1 z.2 i=probe p z.1 z.2 j)
  have inj:Set.InjOn Prod.fst (D:Set (Fin n × Fin n)):=by
    rintro ⟨x,y⟩ hy ⟨w,z⟩ hz eq
    change x=w at eq
    subst w
    have he:=equal_probe_col (p:=p) (x:=x) (y:=y) (z:=z) ne
      (mem_filter.mp hy).2 (mem_filter.mp hz).2
    rw [he]
  rw [←card_image_iff.mpr inj]
  exact card_le_card (image_mono _ (filter_subset _ _))
theorem swap_filters {α β:Type*} (A:Finset α) (B:Finset β)
    (f:α → β → Prop) [∀ i j,Decidable (f i j)] :
    (∑ i∈A,(B.filter (fun j=>f i j)).card) =
      ∑ j∈B,(A.filter (fun i=>f i j)).card:=by
  calc
    _=∑ i∈A,∑ j∈B,(if f i j then 1 else 0:ℕ):=by simp [sum_boole]
    _=_:=by rw [sum_comm]; simp [sum_boole]
theorem grid_charge {A:Finset (Fin n)} {G:Grid n}
    (fresh:∀ z∈G,(A.image (probe p z.1 z.2) \ marks p).card<=3) :
    G.card*A.card<=G.card*3+(∑ i∈A,(observations p G i).card) +
      (ordered A).card*(G.image Prod.fst).card:=by
  let f (z:Fin n × Fin n):=probe p z.1 z.2
  have lim:=sum_le_sum (s:=G) fun z hz=>point_charge A (f z) (marks p) (fresh z hz)
  have co:(∑ z∈G,(collisions A (f z)).card) <=
      (ordered A).card*(G.image Prod.fst).card:=by
    unfold collisions
    rw [swap_filters G (ordered A) (fun z e=>f z e.1=f z e.2)]
    simpa only [smul_eq_mul] using
      (sum_le_card_nsmul (ordered A)
        (fun e=>(G.filter (fun z=>f z e.1=f z e.2)).card)
        (G.image Prod.fst).card (fun e he =>
          collision_rows (p:=p) (i:=e.1) (j:=e.2) (mem_filter.mp he).2.ne))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    swap_filters G A (fun z i=>f z i∈marks p)] at lim
  exact lim.trans (Nat.add_le_add_left co _)
def tests (R C:Finset (Fin n)):=(R ×ˢ C).filter (fun z=>z.1≠z.2)
theorem tests_card {R C:Finset (Fin n)} :
    R.card*C.card<=(tests R C).card+R.card:=by
  let diag:=R.image (fun i=>(i,i))
  have sub:R ×ˢ C ⊆ tests R C ∪ diag:=by
    intro z hz
    by_cases ne:z.1=z.2
    · exact mem_union_right _ (mem_image.mpr
        ⟨z.1,(mem_product.mp hz).1,Prod.ext rfl ne⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,ne⟩)
  have le:=(card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at le
  exact le.trans (Nat.add_le_add_left card_image_le _)
theorem tests_rows (R C:Finset (Fin n)) :
    ((tests R C).image Prod.fst).card<=R.card:=by
  apply card_le_card
  intro i hi
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hi
  exact (mem_product.mp (mem_filter.mp hz).1).1
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
def wing (i:Fin n):=decide (2*(i:ℤ)<= side n)
def quadrant (p:Equiv.Perm (Fin n)) (i:Fin n):=(wing i,wing (p i))
def depths (z:Fin n × Fin n):=(depth z.1,depth z.2)
theorem depth_left {i:Fin n} (hi:wing i=true):depth i=(i:ℤ):=by
  simp only [wing,decide_eq_true_eq] at hi
  exact min_eq_left (by omega)
theorem depth_right {i:Fin n} (hi:wing i=false):depth i=side n-i:=by
  simp only [wing,decide_eq_false_iff_not] at hi
  exact min_eq_right (by omega)
theorem depth_inj {i j:Fin n} (same:wing i=wing j) (eq:depth i=depth j):i=j:=by
  cases h:wing j with
  | false=>rw [depth_right (same.trans h),depth_right h] at eq; omega
  | true=>rw [depth_left (same.trans h),depth_left h] at eq; omega
theorem opposite_sq {i j:Fin n} (h:wing i≠wing j) :
    ((j:ℤ)-i)^2=(side n-depth i-depth j)^2:=by
  cases hi:wing i <;> cases hj:wing j
  · exact (h (hi.trans hj.symm)).elim
  · rw [depth_right hi,depth_left hj]
    ring
  · rw [depth_left hi,depth_right hj]
    ring
  · exact (h (hi.trans hj.symm)).elim
def strip (n:ℕ) (w:Bool) (L:ℕ) :=
  univ.filter (fun i:Fin n=>wing i=w∧depth i<=L)
theorem strip_card {L:ℕ} (hn:2*L+2<= n) (w:Bool) :
    (strip n w L).card=L+1:=by
  cases w
  · let a:Fin n:=⟨n-1-L,by omega⟩
    have eq:strip n false L=Ici a:=by
      ext i
      unfold strip
      rw [mem_filter]
      simp only [mem_univ,true_and,mem_Ici,wing,
        depth,Fin.le_def]
      dsimp only [a]
      rw [decide_eq_false_iff_not]
      unfold side
      omega
    rw [eq,Fin.card_Ici]
    dsimp [a]
    omega
  · let a:Fin n:=⟨L,by omega⟩
    have eq:strip n true L=Iic a:=by
      ext i
      unfold strip
      rw [mem_filter]
      simp only [mem_univ,true_and,mem_Iic,wing,
        depth,Fin.le_def]
      dsimp only [a]
      rw [decide_eq_true_eq]
      unfold side
      omega
    rw [eq,Fin.card_Iic]
def bandFixed (p:Equiv.Perm (Fin n)) (w:Bool) (L:ℕ) :=
  (strip n w L).filter (fun i=>p i=i)
theorem bands_total {H:ℤ} {L:ℕ} (th:Threshold p H) (hn:8001<= n)
    (height:2*side n*L<=H) (hl:1<=L) (w:Bool) :
    (bandFixed p w L).card+(bandFixed p (!w) L).card<=20:=by
  have dis:Disjoint (bandFixed p w L) (bandFixed p (!w) L):=by
    refine disjoint_left.mpr ?_
    intro i hi hj
    have a:=(mem_filter.mp (mem_filter.mp hi).1).2.1
    have b:=(mem_filter.mp (mem_filter.mp hj).1).2.1
    have:w = !w:=a.symm.trans b
    cases w <;> contradiction
  rw [←card_union_of_disjoint dis]
  refine le_trans (card_le_card ?_) (th.fixed hn height (by omega))
  intro i hi
  rcases mem_union.mp hi with h|h <;>
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,
      (mem_filter.mp (mem_filter.mp h).1).2.2⟩
theorem choose_strip {L:ℕ} (hn:2*L+2<= n) {w:Bool}
    (few:(bandFixed p w L).card<=11) :
    ∃ R:Finset (Fin n),R.card=L-10∧R ⊆ strip n w L∧∀ x∈R,p x≠x:=by
  have all:(bandFixed p w L).card+((strip n w L).filter (fun i=>p i≠i)).card =
      L+1:=(card_filter_add_card_filter_not (s:=strip n w L)
        (fun i=>p i=i)).trans (strip_card hn w)
  obtain ⟨R,sub,eq⟩:=exists_subset_card_eq (show L-10 <=
    ((strip n w L).filter (fun i=>p i≠i)).card by omega)
  exact ⟨R,eq,sub.trans (filter_subset _ _),fun _ h=>(mem_filter.mp (sub h)).2⟩
structure Opposite (p:Equiv.Perm (Fin n)) (A:Finset (Fin n))
    (G:Grid n) (L:ℕ):Prop where
  row:∀ z∈G,depth z.1<=L
  col:∀ z∈G,depth z.2<=L
  same₁:∀ z∈G,∀ z'∈G,wing z.1=wing z'.1
  same₂:∀ z∈G,∀ z'∈G,wing z.2=wing z'.2
  cross₁:∀ i∈A,∀ z∈G,wing i≠wing z.1
  cross₂:∀ i∈A,∀ z∈G,wing (p i)≠wing z.2
variable {G:Grid n} {A:Finset (Fin n)} {L:ℕ}
theorem Opposite.inj (op:Opposite p A G L):Set.InjOn depths (G:Set (Fin n × Fin n)):=by
  intro z hz w hw e
  exact Prod.ext (depth_inj (op.same₁ _ hz _ hw) (congrArg Prod.fst e))
    (depth_inj (op.same₂ _ hz _ hw) (congrArg Prod.snd e))
theorem Opposite.eval (op:Opposite p A G L) {z:Fin n × Fin n} (hz:z∈G)
    {i:Fin n} (hi:i∈A) :
    probe p z.1 z.2 i=reading (side n) (depth i) (depth (p i)) (depths z).1 (depths z).2:=by
  unfold probe reading depths
  rw [opposite_sq (op.cross₁ i hi z hz),opposite_sq (op.cross₂ i hi z hz)]
theorem Opposite.fresh (op:Opposite p A G L) (hp:p⁻¹=p) (best:p∈opt n)
    (legal:∀ z∈G,p z.1≠z.1∧p z.2≠z.2∧z.1≠z.2)
    (z:Fin n × Fin n) (hz:z∈G):(A.image (probe p z.1 z.2) \ marks p).card<=3:=by
  obtain ⟨hx,hy,ne⟩:=legal z hz
  refine diagonal_probe hp best hx hy ne A ?_ ?_
  · exact fun h=>op.cross₁ _ h z hz rfl
  · exact fun h=>op.cross₂ _ h z hz (congrArg wing ((diagonal hp).twice z.2))
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {L:ℕ} {A:Finset (Fin n)}
def oldDepth (p:Equiv.Perm (Fin n)) (i:Fin n) (L:ℕ) (P:ℤ × ℤ) :=
  (0<=P.1∧P.1<=L∧0<=P.2∧P.2<=L) ∧
  reading (side n) (depth i) (depth (p i)) P.1 P.2∈marks p
def Budget (p:Equiv.Perm (Fin n)) (i:Fin n) (L u:ℕ) :=
  ∀ S:Finset (ℤ × ℤ),(∀ P∈S,oldDepth p i L P) →
    (S.image Prod.fst).card<=L-10 → S.card<= u
theorem Opposite.budget {G:Grid n} {u:ℕ} {i:Fin n}
    (op:Opposite p A G L) (hi:i∈A)
    (rows:(G.image Prod.fst).card<=L-10) (cap:Budget p i L u) :
    (observations p G i).card<= u:=by
  let D:=observations p G i
  have sub:D ⊆ G:=filter_subset _ _
  have inj:Set.InjOn depths (D:Set (Fin n × Fin n)) :=
    fun _ h _ h'=>op.inj (sub h) (sub h')
  change D.card<= u
  rw [←card_image_iff.mpr inj]
  apply cap
  · intro P hP
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hP
    exact ⟨⟨(depth_ok z.1).lo,op.row z (sub hz),(depth_ok z.2).lo,op.col z (sub hz)⟩,
      (op.eval (sub hz) hi) ▸ (mem_filter.mp hz).2⟩
  · have incl:(D.image depths).image Prod.fst ⊆ (G.image Prod.fst).image depth:=by
      intro x hx
      obtain ⟨P,hP,rfl⟩:=mem_image.mp hx
      obtain ⟨z,hz,rfl⟩:=mem_image.mp hP
      exact mem_image_of_mem depth (mem_image_of_mem Prod.fst (sub hz))
    exact (card_le_card incl).trans (card_image_le.trans rows)
theorem packet {c:Bool × Bool}
    (hn:2*L+2<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (place:∀ i∈A,quadrant p i=c)
    (fr:(bandFixed p (!c.1) L).card<=11)
    (fc:(bandFixed p (!c.2) L).card<=11) :
    ∃ G:Grid n,Opposite p A G L ∧
      (∀ z∈G,p z.1≠z.1∧p z.2≠z.2∧z.1≠z.2) ∧
      (G.image Prod.fst).card<=L-10∧(L-10)^2<=G.card+(L-10) ∧
      G.card*A.card<=G.card*3+(∑ i∈A,(observations p G i).card) +
        (ordered A).card*(G.image Prod.fst).card:=by
  obtain ⟨R,r,rs,mr⟩:=choose_strip hn fr
  obtain ⟨C,k,cs,mc⟩:=choose_strip hn fc
  let G:=tests R C
  have xy {z:Fin n × Fin n} (h:z∈G):z.1∈R∧z.2∈C :=
    mem_product.mp (mem_filter.mp h).1
  have row {z:Fin n × Fin n} (h:z∈G):wing z.1 = !c.1∧depth z.1<=L :=
    (mem_filter.mp (rs (xy h).1)).2
  have col {z:Fin n × Fin n} (h:z∈G):wing z.2 = !c.2∧depth z.2<=L :=
    (mem_filter.mp (cs (xy h).2)).2
  have op:Opposite p A G L:=by
    refine ⟨fun _ h=>(row h).2,fun _ h=>(col h).2,
      fun _ h _ h'=>(row h).1.trans (row h').1.symm,
      fun _ h _ h'=>(col h).1.trans (col h').1.symm,?_,?_⟩
    · intro i hi z hz
      have w:wing i=c.1:=congrArg Prod.fst (place i hi)
      rw [w,(row hz).1]
      cases c.1 <;> decide
    · intro i hi z hz
      have w:wing (p i)=c.2:=congrArg Prod.snd (place i hi)
      rw [w,(col hz).1]
      cases c.2 <;> decide
  have legal:∀ z∈G,p z.1≠z.1∧p z.2≠z.2∧z.1≠z.2 :=
    fun _ h=>⟨mr _ (xy h).1,mc _ (xy h).2,(mem_filter.mp h).2⟩
  have sz:=tests_card (R:=R) (C:=C)
  rw [r,k,←sq] at sz
  exact ⟨G,op,legal,(tests_rows R C).trans r.le,sz,grid_charge (op.fresh hp best legal)⟩
theorem packet_cost {c:Bool × Bool} {u:Fin n → ℕ}
    (hn:2*L+2<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (place:∀ i∈A,quadrant p i=c)
    (fr:(bandFixed p (!c.1) L).card<=11)
    (fc:(bandFixed p (!c.2) L).card<=11)
    (cap:∀ i∈A,Budget p i L (u i)) (enough:3<=A.card) :
    let a:=L-10
    let q:=A.card
    2*a^2*q+6*a<=6*a^2+a*q+2*(∑ i∈A,u i)+a*q^2:=by
  obtain ⟨G,op,_,r,s,low⟩:=packet hn hp best place fr fc
  have total:=sum_le_sum (s:=A) (fun i hi=>op.budget hi r (cap i hi))
  have pairs:=Nat.mul_le_mul_left (L-10) (ordered_sharp A)
  have cost:=Nat.mul_le_mul_left (ordered A).card r
  have mult:=Nat.mul_le_mul_left (A.card-3) s
  have eq:=Nat.sub_add_cancel enough
  have e1:=congrArg (fun j=>j*(L-10)^2) eq
  have e2:=congrArg (fun j=>j*(G.card+(L-10))) eq
  dsimp only
  nlinarith only [low,total,pairs,cost,mult,e1,e2]
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {L:ℕ} {A:Finset (Fin n)}
    {H:ℤ} {u:Fin n → ℕ}
def tariff (a:ℕ):=a*(3*a-25)
theorem affine {q a v:ℕ} (ha:49<= a) (lo:4<= q) (hi:q<=12)
    (bound:2*a^2*q+6*a<=6*a^2+a*q+2*v+a*q^2) :
    tariff a*q<=3*v+3*tariff a:=by
  have poly:3*q^2+132<=47*q:=by
    zify at lo hi ⊢
    nlinarith only [mul_nonneg (show (0:ℤ)<=12-q by omega)
      (show (0:ℤ)<=3*q-11 by omega)]
  have gain:=Nat.mul_le_mul_left a poly
  have eq:=Nat.sub_add_cancel (show 25<=3*a by omega)
  have e1:=congrArg (fun j=>a*j) eq
  have e2:=congrArg (fun j=>a*j*q) eq
  unfold tariff
  nlinarith only [bound,gain,e1,e2]
theorem corner_affine {c:Bool × Bool} {B:Finset (Fin n)}
    (hn:2*L+2<= n) (hl:59<=L) (hp:p⁻¹=p) (best:p∈opt n)
    (place:∀ i∈B,quadrant p i=c)
    (fr:(bandFixed p (!c.1) L).card<=11)
    (fc:(bandFixed p (!c.2) L).card<=11)
    (cap:∀ i∈B,Budget p i L (u i)) (q:B.card<=12) :
    tariff (L-10)*B.card<=3*(∑ i∈B,u i)+3*tariff (L-10):=by
  rcases le_or_gt B.card 3 with few|many
  · have h:=Nat.mul_le_mul_left (tariff (L-10)) few
    omega
  exact affine (by omega) many q (packet_cost hn hp best place fr fc cap (by omega))
theorem no_twelve (hn:2*L+2<= n) (hl:59<=L) (hp:p⁻¹=p) (best:p∈opt n)
    (cap:∀ i∈A,Budget p i L (u i))
    (limited:(∑ i∈A,u i)<3*tariff (L-10))
    {c:Bool × Bool} {B:Finset (Fin n)} (sub:B ⊆ A)
    (place:∀ i∈B,quadrant p i=c)
    (fr:(bandFixed p (!c.1) L).card<=11)
    (fc:(bandFixed p (!c.2) L).card<=11):B.card<=11:=by
  by_contra! big
  obtain ⟨E,es,sz⟩:=exists_subset_card_eq (show 12<=B.card by omega)
  have cost:=corner_affine (u:=u) hn hl hp best (fun i hi=>place i (es hi))
    fr fc (fun i hi=>cap i (sub (es hi))) sz.le
  have le:(∑ i∈E,u i)<=∑ i∈A,u i :=
    sum_le_sum_of_subset (es.trans sub)
  rw [sz] at cost
  omega
theorem no_fixed_twelve (hn:8001<= n) (hs:2*L+2<= n) (hl:59<=L)
    (hp:p⁻¹=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (inner:below p H ⊆ A)
    (cap:∀ i∈A,Budget p i L (u i))
    (limited:(∑ i∈A,u i)<3*tariff (L-10)) (w:Bool) :
    (bandFixed p w L).card<=11:=by
  have all:=bands_total th hn height (by omega:1<=L) w
  by_contra! big
  have few:(bandFixed p (!w) L).card<=11:=by omega
  have sub:bandFixed p w L ⊆ A:=by
    intro i hi
    obtain ⟨hs,fix⟩:=mem_filter.mp hi
    have short:=(mem_filter.mp hs).2.2
    apply inner
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have pos:0< side n:=by unfold side; omega
    unfold mass weight
    rw [fix]
    rcases eq_or_lt_of_le short with h|h
    · rw [h]
      nlinarith only [height,mul_pos (show (0:ℤ)<L by omega) (show (0:ℤ)<L by omega)]
    · nlinarith only [height,sq_nonneg (depth i),mul_pos pos (sub_pos.mpr h)]
  have place:∀ i∈bandFixed p w L,quadrant p i=(w,w):=by
    intro i hi
    obtain ⟨hs,fix⟩:=mem_filter.mp hi
    unfold quadrant
    rw [fix,(mem_filter.mp hs).2.1]
  exact big.not_ge (no_twelve hs hl hp best cap limited sub place few few)
theorem four_cost (hn:8001<= n) (hs:2*L+2<= n) (hl:59<=L)
    (hp:p⁻¹=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (inner:below p H ⊆ A)
    (size:A.card=21) (cap:∀ i∈A,Budget p i L (u i)) :
    3*tariff (L-10)<=∑ i∈A,u i:=by
  by_contra! limited
  have few:=no_fixed_twelve hn hs hl hp best th height inner cap limited
  let B:=fun c=>A.filter (fun i=>quadrant p i=c)
  have pay (c:Bool × Bool) (_:c∈univ) :
      tariff (L-10)*(B c).card <=
        3*(∑ i∈B c,u i)+3*tariff (L-10):=by
    have sub:B c ⊆ A:=filter_subset _ _
    have place:∀ i∈B c,quadrant p i=c:=fun _ h=>(mem_filter.mp h).2
    have small:=no_twelve hs hl hp best cap limited sub place (few _) (few _)
    exact corner_affine hs hl hp best place (few _) (few _) (fun i hi=>cap i (sub hi))
      (by omega)
  have total:=sum_le_sum pay
  have ct:(∑ c:Bool × Bool,(B c).card)=A.card :=
    (card_eq_sum_card_fiberwise (f:=quadrant p) (fun _ _=>mem_univ _)).symm
  have sc:(∑ c:Bool × Bool,∑ i∈B c,u i)=∑ i∈A,u i :=
    sum_fiberwise A (quadrant p) u
  have four:(univ:Finset (Bool × Bool)).card=4:=by simp
  rw [←mul_sum,ct,size,sum_add_distrib,←mul_sum,sc,sum_const,smul_eq_mul,four] at total
  omega
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {L:ℕ} {A:Finset (Fin n)}
    {H:ℤ}
theorem attain (p:Equiv.Perm (Fin n)) (i:Fin n) (L:ℕ) :
    ∃ S:Finset (ℤ × ℤ),(∀ P∈S,oldDepth p i L P) ∧
      (S.image Prod.fst).card<=L-10∧Budget p i L S.card:=by
  classical
  let I:=Icc (0:ℤ) L
  let F:=(I ×ˢ I).powerset.filter fun S =>
    (∀ P∈S,oldDepth p i L P)∧(S.image Prod.fst).card<=L-10
  have nonempty:F.Nonempty:=by
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨S,hs,best⟩:=exists_max_image F card nonempty
  obtain ⟨old,rows⟩:=(mem_filter.mp hs).2
  refine ⟨S,old,rows,?_⟩
  intro T cells count
  apply best
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,cells,count⟩
  intro P hP
  obtain ⟨a,b,c,d⟩:=(cells P hP).1
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨c,d⟩⟩
theorem four_witness (hn:8001<= n) (hs:2*L+2<= n) (hl:59<=L)
    (hp:p⁻¹=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (inner:below p H ⊆ A)
    (size:A.card=21) :
    ∃ S:Fin n → Finset (ℤ × ℤ),
      (∀ i∈A,∀ P∈S i,oldDepth p i L P) ∧
      (∀ i∈A,((S i).image Prod.fst).card<=L-10) ∧
      3*tariff (L-10)<=∑ i∈A,(S i).card:=by
  choose S old rows cap using fun i=>attain p i L
  exact ⟨S,fun i _=>old i,fun i _=>rows i,
    four_cost (u:=fun i=>(S i).card) hn hs hl hp best th height inner size
      (fun i _=>cap i)⟩
theorem no_small_threshold (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (th:Threshold p H) (low:118*side n<=H) (high:H<=224*side n) :
    False:=by
  obtain ⟨A,size,inner,outer⟩:=th.anchors
  obtain ⟨S,old,rows,many⟩:=four_witness (L:=59) hn (by omega) (by omega)
    hp best th (by norm_num; linarith only [low]) inner size
  exact small_diagonal (S:=S) hp hn th low high size inner outer old rows many
theorem close_or_large (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    21<=(close p).card∨∃ H:ℤ,Threshold p H∧224*side n<H:=by
  obtain ⟨H,th⟩:=threshold_exists hn p
  by_cases low:H<=118*side n
  · exact .inl (th.close hn low)
  exact .inr ⟨H,th,lt_of_not_ge (fun h=>no_small_threshold hn hp best th
    (le_of_not_ge low) h)⟩
end RookProof.Corner
namespace RookProof.Corner.Turn
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H:ℤ} {i:Fin n}
    {A:Finset (Fin n)} {X:Finset ℤ}
theorem opposite_col (hp:Fin.revPerm*p*Fin.revPerm=p) (a:Fin n) :
    p a.rev=(p a).rev:=by
  have he:=DFunLike.congr_fun hp a
  simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply] at he
  rw [← he,Fin.rev_rev]
theorem depth_rev (a:Fin n):depth a.rev=depth a:=by
  simp only [depth,side,Fin.val_rev]
  omega
theorem mass_rev (hp:Fin.revPerm*p*Fin.revPerm=p) (a:Fin n) :
    mass p a.rev=mass p a:=by
  rw [mass,opposite_col hp,depth_rev,depth_rev]
  rfl
def reflect (z:Fin n × Fin n):=(z.1.rev,z.2.rev)
theorem reflected (hp:Fin.revPerm*p*Fin.revPerm=p) (i:Fin n)
    (z:Fin n × Fin n):fromPair p i (reflect z)=fromPair p i z:=by
  simp only [fromPair,reflect,opposite_col hp,reverse_delta]
  rw [abs_sub_comm (z.2:ℤ) z.1,abs_sub_comm (p z.2:ℤ) (p z.1)]
theorem head_card (p:Equiv.Perm (Fin n)) (i:Fin n) (X:Finset ℤ) :
    (headPairs p i X).card<=(below p (mass p i)).card*X.card:=by
  rw [← card_product]
  refine card_le_card_of_injOn (fun z=>(z.1,(fromPair p i z).1)) ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.1⟩
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
  have ac:a=c:=congrArg Prod.fst eq
  subst c
  have e:=congrArg Prod.snd eq
  have big:=(mem_filter.mp hab).2.2
  simp only [fromPair,side] at e big
  have bd:b=d:=by
    rcases le_total (a:ℤ) b with h|h <;> rcases le_total (a:ℤ) d with k|k
    · rw [abs_of_nonpos (by omega:(a:ℤ)-b<=0)] at e big
      rw [abs_of_nonpos (by omega:(a:ℤ)-d<=0)] at e
      omega
    · rw [abs_of_nonpos (by omega:(a:ℤ)-b<=0)] at e big
      rw [abs_of_nonneg (by omega:0<=(a:ℤ)-d)] at e
      omega
    · rw [abs_of_nonneg (by omega:0<=(a:ℤ)-b)] at e big
      rw [abs_of_nonpos (by omega:(a:ℤ)-d<=0)] at e
      omega
    · rw [abs_of_nonneg (by omega:0<=(a:ℤ)-b)] at e big
      rw [abs_of_nonneg (by omega:0<=(a:ℤ)-d)] at e
      omega
  rw [bd]
theorem head_twice (hp:Fin.revPerm*p*Fin.revPerm=p) (i:Fin n) (X:Finset ℤ) :
    2*((headPairs p i X).image (fromPair p i)).card <=
      (below p (mass p i)).card*X.card:=by
  let D:=headPairs p i X
  let L:=D.filter (fun z=>z.1< z.2)
  have flip (z:Fin n × Fin n) (h:z∈D):reflect z∈D:=by
    obtain ⟨h,first,big⟩:=mem_filter.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_univ _⟩,?_,?_⟩
    · rw [show (reflect z).1=z.1.rev from rfl,mass_rev hp]
      exact (mem_filter.mp (mem_product.mp h).1).2
    · rwa [reflected hp]
    · simp only [reflect,reverse_delta,abs_sub_comm (z.2:ℤ) z.1]
      exact big
  have cover:D.image (fromPair p i) ⊆ L.image (fromPair p i):=by
    intro P h
    obtain ⟨z,hz,rfl⟩:=mem_image.mp h
    rcases lt_trichotomy z.1 z.2 with lt | eq | gt
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,lt⟩,rfl⟩
    · have big:=(mem_filter.mp hz).2.2
      rw [eq,sub_self,abs_zero] at big
      have:=z.1.isLt
      unfold side at big
      omega
    · refine mem_image.mpr ⟨reflect z,mem_filter.mpr ⟨flip z hz,?_⟩,reflected hp i z⟩
      simp only [reflect,Fin.lt_def,Fin.val_rev]
      omega
  have inj:Function.Injective (reflect (n:=n)):=by
    intro z w e
    simpa only [reflect,Fin.rev_rev,Prod.mk.eta] using congrArg reflect e
  have dis:Disjoint L (L.image reflect):=by
    refine disjoint_left.mpr ?_
    intro z hz he
    obtain ⟨w,hw,rfl⟩:=mem_image.mp he
    have lt:=(mem_filter.mp hz).2
    have gt:=(mem_filter.mp hw).2
    simp only [reflect,Fin.lt_def,Fin.val_rev] at lt
    omega
  have sub:L ∪ L.image reflect ⊆ D:=by
    intro z hz
    rcases mem_union.mp hz with ha|ha
    · exact (mem_filter.mp ha).1
    obtain ⟨w,hw,rfl⟩:=mem_image.mp ha
    exact flip _ (mem_filter.mp hw).1
  have cnt:=(card_le_card sub).trans (head_card p i X)
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,←two_mul] at cnt
  exact (Nat.mul_le_mul_left 2 ((card_le_card cover).trans card_image_le)).trans cnt
def records (p:Equiv.Perm (Fin n)) (i:Fin n) (H:ℤ) (X:Finset ℤ) :=
  ((headPairs p i X).image (fromPair p i)) ∪
  ((ordered (below p H \ below p (mass p i))).image (fromPair p i))
theorem record_bound (hp:Fin.revPerm*p*Fin.revPerm=p) (th:Threshold p H)
    (anchor:mass p i<=H) (size:X.card<=60) :
    let e:=(below p (mass p i)).card
    2*(records p i H X).card<=60*e+(20-e)^2:=by
  let E:=below p (mass p i)
  let M:=below p H \ E
  have subE:E ⊆ below p H:=fun j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 anchor⟩
  have ms:M.card<=20-E.card:=by
    unfold M
    rw [card_sdiff_of_subset subE]
    exact Nat.sub_le_sub_right th.few _
  have head:=(head_twice hp i X).trans (Nat.mul_le_mul_left _ size)
  have tail:2*((ordered M).image (fromPair p i)).card<=(20-E.card)^2 :=
    (Nat.mul_le_mul_left 2 card_image_le).trans
      ((ordered_count M).trans (Nat.pow_le_pow_left ms 2))
  have both:(records p i H X).card <=
      ((headPairs p i X).image (fromPair p i)).card +
      ((ordered M).image (fromPair p i)).card:=card_union_le _ _
  dsimp only [E] at tail
  dsimp only
  omega
theorem record_of_pair {a b:Fin n} (ne:a≠b)
    (cut:mass p a+mass p b< mass p i+H)
    (big:side n<2 * |(a:ℤ)-b|) (col:(fromPair p i (a,b)).1∈X) :
    fromPair p i (a,b)∈records p i H X:=by
  let M:=below p H \ below p (mass p i)
  have head (x y:Fin n) (h:mass p x< mass p i)
      (same:fromPair p i (x,y)=fromPair p i (a,b)) (far:side n<2 * |(x:ℤ)-y|) :
      fromPair p i (a,b)∈(headPairs p i X).image (fromPair p i):=by
    refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,?_,far⟩,same⟩
    rwa [same]
  by_cases ea:mass p a< mass p i
  · exact mem_union_left _ (head a b ea rfl big)
  by_cases eb:mass p b< mass p i
  · exact mem_union_left _ (head b a eb (swap_pair p i a b) (by rwa [abs_sub_comm]))
  have ma:a∈M:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
    fun h=>ea (mem_filter.mp h).2⟩
  have mb:b∈M:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
    fun h=>eb (mem_filter.mp h).2⟩
  apply mem_union_right
  rcases lt_or_gt_of_ne ne with h|h
  · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,h⟩,rfl⟩
  · exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨mb,ma⟩,h⟩,swap_pair p i a b⟩
theorem exact_count {S:Finset (ℤ × ℤ)}
    (hp:Fin.revPerm*p*Fin.revPerm=p) (hn:8001<= n) (th:Threshold p H)
    (low:118*side n<=H) (high:H<=224*side n) (anchor:mass p i<=H)
    (cells:∀ P∈S,Box P∧exactLegs p i P) :
    let e:=(below p (mass p i)).card
    S.card<=60*e+(20-e)^2:=by
  let X:=Icc (0:ℤ) 59
  let Y:=Icc (depth (p i)-depth i) (depth (p i)-depth i+59)
  let f (P:ℤ × ℤ):=(P.2+depth (p i)-depth i,P.1+depth i-depth (p i))
  have ubX:=record_bound hp th anchor (X:=X) (by unfold X; rw [Int.card_Icc]; decide)
  have ubY:=record_bound hp th anchor (X:=Y) (by unfold Y; rw [Int.card_Icc]; omega)
  have n8:8000<= side n:=by unfold side; omega
  have du:=depth_ok i
  have dv:=depth_ok (p i)
  have sum:=depth230 n8 du dv (anchor.trans high)
  have ulo:=du.lo
  have vlo:=dv.lo
  have sub:S ⊆ records p i H X ∪ (records p i H Y).image f:=by
    intro P hP
    obtain ⟨bx,a,b,ne,legs⟩:=cells P hP
    unfold Box at bx
    have cut:mass p a+mass p b< mass p i+H:=by
      apply witnessCut (L:=59) hn (by norm_num) (by omega) (by omega) th.cap anchor
        bx.2.1 bx.2.2.2
      rw [len,← sq_abs,← sq_abs ((p a:ℤ)-p b)]
      rcases legs with ⟨r,c⟩ | ⟨r,c⟩
      · rw [r,c,reading]
      · rw [r,c,add_comm,reading]
    rcases legs with ⟨r,c⟩ | ⟨r,c⟩
    · have eq:fromPair p i (a,b)=P:=Prod.ext (by simp only [fromPair]; omega)
        (by simp only [fromPair]; omega)
      apply mem_union_left
      rw [← eq]
      refine record_of_pair ne cut (by omega) ?_
      rw [eq]
      exact mem_Icc.mpr ⟨bx.1,bx.2.1⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨fromPair p i (a,b),record_of_pair ne cut (by omega) ?_,?_⟩
      · simp only [Y,mem_Icc,fromPair]
        omega
      · exact Prod.ext (by simp only [f,fromPair]; omega) (by simp only [f,fromPair]; omega)
  have lim:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  dsimp only at ubX ubY ⊢
  omega
def quota (p:Equiv.Perm (Fin n)) (i:Fin n) :=
  663+40*(below p (mass p i)).card
theorem old_bound {S:Finset (ℤ × ℤ)}
    (hp:Fin.revPerm*p*Fin.revPerm=p) (hn:8001<= n) (th:Threshold p H)
    (low:118*side n<=H) (high:H<=224*side n) (anchor:mass p i<=H)
    (cells:∀ P∈S,oldCell p i P):S.card<= quota p i:=by
  classical
  let T:=S.filter (exactLegs p i)
  have lim:=Corner.old_bound hn (anchor.trans high) cells
    (T:=T) (fun _ hs h=>mem_filter.mpr ⟨hs,h⟩)
  have hit:=exact_count (S:=T) hp hn th low high anchor
    (fun P h=>⟨(cells P (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have sub:below p (mass p i) ⊆ below p H:=fun j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 anchor⟩
  have e:=(card_le_card sub).trans th.few
  have nar:(20-(below p (mass p i)).card)^2<=20*(20-(below p (mass p i)).card):=by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold quota
  dsimp only at hit
  omega
def board (p:Equiv.Perm (Fin n)) (R C:Finset (Fin n)) :=
  (R ×ˢ C).filter (fun z=>z.2≠p z.1.rev)
theorem board_size (p:Equiv.Perm (Fin n)) (R C:Finset (Fin n)) :
    R.card*C.card<=(board p R C).card+R.card:=by
  let diag:=R.image (fun x=>(x,p x.rev))
  have sub:R ×ˢ C ⊆ board p R C ∪ diag:=by
    intro z hz
    by_cases bad:z.2=p z.1.rev
    · exact mem_union_right _ (mem_image.mpr ⟨z.1,(mem_product.mp hz).1,
        Prod.ext rfl bad.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,bad⟩)
  have lim:=(card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at lim
  exact lim.trans (Nat.add_le_add_left card_image_le _)
variable {L:ℕ}
theorem edge_moved (hn:2*L+2<= n) {x:Fin n} (h:depth x<=L) :
    x.rev≠x:=by
  intro he
  have hv:=congrArg Fin.val he
  rw [Fin.val_rev] at hv
  unfold depth side at h
  omega
theorem fresh {G:Grid n} (op:Opposite p A G L)
    (hn:2*L+2<= n) (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (legal:∀ z∈G,z.2≠p z.1.rev)
    (z:Fin n × Fin n) (hz:z∈G):(A.image (probe p z.1 z.2) \ marks p).card<=3:=by
  let b:=p⁻¹ z.2
  have by':p b=z.2:=p.apply_symm_apply _
  have xb:z.1.rev≠b:=fun h=>legal z hz (by rw [h,by'])
  have sep:Separate Fin.revPerm z.1 b:=by
    refine ⟨edge_moved hn (op.row z hz),xb,?_,?_⟩
    · intro h
      apply xb
      rw [← h,Fin.revPerm_apply,Fin.rev_rev]
    · intro h
      apply edge_moved hn (op.col z hz)
      simpa [opposite_col hp,by'] using congrArg p h
  have ha:z.1 ∉ A:=fun h=>op.cross₁ _ h z hz rfl
  have hb:b ∉ A:=fun h=>op.cross₂ _ h z hz (congrArg wing by')
  have h:=probe_bound (halfturn hp) sep best A ha hb
  rwa [by'] at h
theorem packet {c:Bool × Bool}
    (hn:2*L+2<= n) (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (place:∀ i∈A,quadrant p i=c) :
    ∃ G:Grid n,Opposite p A G L ∧
      (G.image Prod.fst).card<=L+1∧(L+1)^2<=G.card+(L+1) ∧
      G.card*A.card<=G.card*3+(∑ i∈A,(observations p G i).card) +
        (ordered A).card*(G.image Prod.fst).card:=by
  let R:=strip n (!c.1) L
  let C:=strip n (!c.2) L
  let G:=board p R C
  have xy {z:Fin n × Fin n} (h:z∈G):z.1∈R∧z.2∈C :=
    mem_product.mp (mem_filter.mp h).1
  have row {z:Fin n × Fin n} (h:z∈G):wing z.1 = !c.1∧depth z.1<=L :=
    (mem_filter.mp (xy h).1).2
  have col {z:Fin n × Fin n} (h:z∈G):wing z.2 = !c.2∧depth z.2<=L :=
    (mem_filter.mp (xy h).2).2
  have op:Opposite p A G L:=by
    refine ⟨fun _ h=>(row h).2,fun _ h=>(col h).2,
      fun _ h _ h'=>(row h).1.trans (row h').1.symm,
      fun _ h _ h'=>(col h).1.trans (col h').1.symm,?_,?_⟩
    · intro i hi z hz
      have w:wing i=c.1:=congrArg Prod.fst (place i hi)
      rw [w,(row hz).1]
      cases c.1 <;> decide
    · intro i hi z hz
      have w:wing (p i)=c.2:=congrArg Prod.snd (place i hi)
      rw [w,(col hz).1]
      cases c.2 <;> decide
  have sz:=board_size p R C
  have r:R.card=L+1:=strip_card hn _
  have k:C.card=L+1:=strip_card hn _
  rw [r,k,←sq] at sz
  have incl:G.image Prod.fst ⊆ R:=by
    intro x hx
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    exact (xy hz).1
  exact ⟨G,op,(card_le_card incl).trans r.le,sz,
    grid_charge (fresh op hn hp best (fun _ h=>(mem_filter.mp h).2))⟩
def Limit (p:Equiv.Perm (Fin n)) (i:Fin n) (L u:ℕ) :=
  ∀ S:Finset (ℤ × ℤ),(∀ P∈S,oldDepth p i L P) → S.card<= u
theorem used {G:Grid n} {u:ℕ} (op:Opposite p A G L)
    (cap:Limit p i L u) (hi:i∈A):(observations p G i).card<= u:=by
  let D:=observations p G i
  have sub:D ⊆ G:=filter_subset _ _
  have inj:Set.InjOn depths (D:Set (Fin n × Fin n)) :=
    fun _ h _ h'=>op.inj (sub h) (sub h')
  change D.card<= u
  rw [←card_image_iff.mpr inj]
  apply cap
  intro P hP
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hP
  exact ⟨⟨(depth_ok z.1).lo,op.row z (sub hz),(depth_ok z.2).lo,op.col z (sub hz)⟩,
    (op.eval (sub hz) hi) ▸ (mem_filter.mp hz).2⟩
theorem fee {h q g r t v:ℕ} (hl:13<= h) (hq:q<=21)
    (rows:r<= h) (large:h^2<= g+h) (pairs:2*t+q<= q^2)
    (cost:g*q<= g*3+v+t*r) :
    h*(h-13)*q<= v+3*(h*(h-13)):=by
  rcases le_or_gt q 3 with few|many
  · have le:=Nat.mul_le_mul_left (h*(h-13)) few
    omega
  have poly:q^2+72<=25*q:=by
    zify at hq many ⊢
    nlinarith only [mul_nonneg (show (0:ℤ)<=21-q by omega) (show (0:ℤ)<= q-4 by omega)]
  have collision:=Nat.mul_le_mul (show t<=12*(q-3) by omega) rows
  have min:h*(h-13)+12*h<= g:=by
    have e:=congrArg (fun a=>h*a) (Nat.sub_add_cancel hl)
    nlinarith only [large,e]
  have min':=Nat.mul_le_mul_right (q-3) min
  have eq:=Nat.sub_add_cancel (show 3<= q by omega)
  have gq:=congrArg (fun a=>g*a) eq
  have pq:=congrArg (fun a=>h*(h-13)*a) eq
  nlinarith only [collision,cost,min',gq,pq]
theorem four_cost {u:Fin n → ℕ}
    (hn:2*L+2<= n) (hl:13<=L+1)
    (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (size:A.card=21) (cap:∀ i∈A,Limit p i L (u i)) :
    9*((L+1)*(L+1-13))<=∑ i∈A,u i:=by
  let B:=fun c=>A.filter (fun i=>quadrant p i=c)
  let price:=(L+1)*(L+1-13)
  have pay (c:Bool × Bool) (_:c∈univ) :
      price*(B c).card<=(∑ i∈B c,u i)+3*price:=by
    have sub:B c ⊆ A:=filter_subset _ _
    have place:∀ i∈B c,quadrant p i=c:=fun _ h=>(mem_filter.mp h).2
    obtain ⟨G,op,r,s,low⟩:=packet hn hp best place
    have bound:=sum_le_sum (s:=B c) (fun i hi=>used op (cap i (sub hi)) hi)
    refine fee hl ((card_le_card sub).trans size.le) r s (ordered_sharp _) ?_
    exact low.trans (Nat.add_le_add_right (Nat.add_le_add_left bound _) _)
  have total:=sum_le_sum pay
  have ct:(∑ c:Bool × Bool,(B c).card)=A.card :=
    (card_eq_sum_card_fiberwise (f:=quadrant p) (fun _ _=>mem_univ _)).symm
  have sc:(∑ c:Bool × Bool,∑ i∈B c,u i)=∑ i∈A,u i :=
    sum_fiberwise A (quadrant p) u
  have four:(univ:Finset (Bool × Bool)).card=4:=by simp
  rw [←mul_sum,ct,size,sum_add_distrib,sc,sum_const,smul_eq_mul,four] at total
  change 9*price<=_
  omega
theorem middle_impossible
    (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (hn:8001<= n) (th:Threshold p H)
    (low:118*side n<=H) (high:H<=224*side n):False:=by
  obtain ⟨A,size,inner,outer⟩:=th.anchors
  have cap (i:Fin n) (hi:i∈A):Limit p i 59 (quota p i):=by
    intro S hS
    apply old_bound hp hn th low high (mem_filter.mp (outer hi)).2
    exact hS
  have paid:=four_cost (L:=59) (by omega) (by norm_num) hp best size cap
  have total:=early_sum size inner outer
  unfold quota at paid
  rw [sum_add_distrib,sum_const,smul_eq_mul,size,←mul_sum] at paid
  omega
theorem above224
    (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (hn:8001<= n) (th:Threshold p H)
    (few:(close p).card<=20):224*side n<H:=by
  by_contra! high
  rcases le_total H (118*side n) with low|low
  · have:=th.close hn low
    omega
  exact middle_impossible hp best hn th low high
end RookProof.Corner.Turn
namespace RookProof.Corner
open Finset
section
variable {α β γ:Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
def different (S:Finset α) (g:α → γ) :=
  (S ×ˢ S).filter (fun z=>g z.1≠g z.2)
def coincident (S:Finset α) (f:α → β) (g:α → γ) :=
  (S ×ˢ S).filter (fun z=>f z.1=f z.2∧g z.1≠g z.2)
omit [DecidableEq α] in
theorem coincident_fibers (S:Finset α) (f:α → β) (g:α → γ) :
    (coincident S f g).card =
      ∑ w∈S.image f,(different (S.filter (fun x=>f x=w)) g).card:=by
  let T:=coincident S f g
  have mem (z:α × α) (hz:z∈T):f z.1∈S.image f :=
    mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1
  change T.card=_
  rw [card_eq_sum_card_fiberwise (s:=T) (t:=S.image f) (f:=fun z:α × α=>f z.1) (fun z=>mem z)]
  refine sum_congr rfl ?_
  intro w _
  apply congrArg Finset.card
  ext z
  simp only [T,coincident,different,mem_product,mem_filter]
  constructor
  · rintro ⟨⟨⟨a,b⟩,eq,ne⟩,h⟩
    exact ⟨⟨⟨a,h⟩,b,eq.symm.trans h⟩,ne⟩
  · rintro ⟨⟨⟨a,h⟩,b,k⟩,ne⟩
    exact ⟨⟨⟨a,b⟩,h.trans k.symm,ne⟩,h⟩
omit [DecidableEq α] in
theorem coincident_mono {S T:Finset α} (sub:S ⊆ T) (f:α → β) (g:α → γ) :
    coincident S f g ⊆ coincident T f g:=by
  intro z hz
  obtain ⟨m,h⟩:=mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp m).1,
    sub (mem_product.mp m).2⟩,h⟩
theorem different_id (S:Finset α) :
    6*S.card<=12+(different S id).card:=by
  have eq:different S id=S.offDiag:=by
    ext z
    simp only [different,mem_offDiag,mem_product,mem_filter,id_eq,and_assoc]
  rw [eq,offDiag_card]
  have pos:7*S.card<=12+S.card*S.card:=by
    rcases le_or_gt S.card 3 with h|h
    · zify at h ⊢
      nlinarith only [mul_nonneg (show (0:ℤ)<=3-S.card by omega)
        (show (0:ℤ)<=4-S.card by omega)]
    · zify at h ⊢
      nlinarith only [mul_nonneg (show (0:ℤ)<=S.card-3 by omega)
        (show (0:ℤ)<=S.card-4 by omega)]
  omega
theorem different_three {S:Finset α} {g:α → γ} (size:S.card=3)
    (small:∀ x∈S,(S.filter (fun y=>g y=g x)).card<=2) :
    4<=(different S g).card:=by
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
  let A:=S.filter (fun y=>g y=g x)
  let B:=S \ A
  have sub:A ⊆ S:=filter_subset _ _
  have lo:0<A.card:=card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hi:A.card<=2:=small x hx
  have total:B.card+A.card=3:=(card_sdiff_add_card_eq_card sub).trans size
  have cross (i:α) (a:i∈A) (j:α) (b:j∈B):g i≠g j:=by
    intro eq
    have val:=eq.symm.trans (mem_filter.mp a).2
    exact (mem_sdiff.mp b).2 (mem_filter.mpr ⟨(mem_sdiff.mp b).1,val⟩)
  have incl:(A ×ˢ B) ∪ (B ×ˢ A) ⊆ different S g:=by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨a,b⟩:=mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a,(mem_sdiff.mp b).1⟩,cross _ a _ b⟩
    · obtain ⟨b,a⟩:=mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp b).1,sub a⟩,(cross _ a _ b).symm⟩
  have dis:Disjoint (A ×ˢ B) (B ×ˢ A):=disjoint_left.mpr fun z h k =>
    (mem_sdiff.mp (mem_product.mp k).1).2 (mem_product.mp h).1
  have le:=card_le_card incl
  rw [card_union_of_disjoint dis,card_product,card_product] at le
  rcases le_or_gt A.card 1 with h|h
  · rw [show A.card=1 by omega,show B.card=2 by omega] at le
    exact le
  · rw [show A.card=2 by omega,show B.card=1 by omega] at le
    exact le
theorem different_two {S:Finset α} {g:α → γ}
    (small:∀ x∈S,(S.filter (fun y=>g y=g x)).card<=2) :
    4*S.card<=8+(different S g).card:=by
  rcases lt_trichotomy S.card 3 with h|h|h
  · omega
  · have:=different_three h small
    omega
  have row (x:α) (hx:x∈S) :
      S.card<=(S.filter (fun y=>g x≠g y)).card+2:=by
    have sum:=card_filter_add_card_filter_not (s:=S) (fun y=>g x=g y)
    have cap:=small x hx
    have swap (y:α):g x=g y↔g y=g x:=eq_comm
    simp only [swap] at sum
    change S.card<=(S.filter (fun y=>¬ g x=g y)).card+2
    simp only [swap]
    omega
  have sum:=sum_le_sum row
  have split:(different S g).card=∑ x∈S,(S.filter (fun y=>g x≠g y)).card:=by
    rw [different,card_filter,sum_product]
    simp only [card_filter]
  rw [sum_add_distrib,←split,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at sum
  zify at h sum ⊢
  nlinarith only [sum,mul_nonneg (show (0:ℤ)<=S.card-4 by omega)
    (show (0:ℤ)<=S.card-2 by omega)]
omit [DecidableEq α] in
theorem multiplicity_bound (S:Finset α) (f:α → β) (g:α → γ) {k:ℕ}
    (b:∀ w∈S.image f,let F:=S.filter (fun x=>f x=w)
      k*F.card<=2*k+(different F g).card) :
    k*S.card<=2*k*(S.image f).card+(coincident S f g).card:=by
  have le:=sum_le_sum b
  have split:S.card=∑ w∈S.image f,(S.filter (fun x=>f x=w)).card :=
    card_eq_sum_card_fiberwise (fun x hx=>mem_image_of_mem f hx)
  rw [←mul_sum,←split,sum_add_distrib,sum_const,smul_eq_mul,
    ←coincident_fibers,mul_comm (S.image f).card] at le
  exact le
theorem repetitions_bound (S:Finset α) (f:α → β) :
    6*S.card<=12*(S.image f).card+(coincident S f id).card :=
  multiplicity_bound S f id (fun _ _=>different_id _)
theorem shifts_bound (S:Finset α) (f:α → β) (g:α → γ)
    (small:∀ w a,(S.filter (fun x=>f x=w∧g x=a)).card<=2) :
    4*S.card<=8*(S.image f).card+(coincident S f g).card:=by
  refine multiplicity_bound S f g ?_
  intro w _
  apply different_two
  intro x _
  rw [filter_filter]
  exact small _ _
end
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {N u v:ℤ}
abbrev Cells:=Finset (ℤ × ℤ)
noncomputable def square (L:ℕ):Cells:=Icc (0:ℤ) L ×ˢ Icc (0:ℤ) L
def normAt (N u v:ℤ) (P:ℤ × ℤ):=reading N u v P.1 P.2
theorem same_total {P Q:ℤ × ℤ} (eq:normAt N u v P=normAt N u v Q)
    (sum:Total N u v P=Total N u v Q) :
    P=Q∨P=(v-u+Q.2,u-v+Q.1):=by
  unfold normAt reading at eq
  unfold Total at sum
  have h:P.2=Q.1+Q.2-P.1:=by omega
  rw [h] at eq
  have prod:(P.1-Q.1)*(P.1-(v-u+Q.2))=0:=by
    nlinarith only [eq]
  rcases mul_eq_zero.mp prod with a|a
  · exact .inl (Prod.ext (by omega) (by omega))
  · exact .inr (Prod.ext (by omega) (by omega))
theorem two_orders (S:Cells) (N u v w a:ℤ) :
    (S.filter (fun x=>normAt N u v x=w∧Total N u v x=a)).card<=2:=by
  let D:=S.filter (fun x=>normAt N u v x=w∧Total N u v x=a)
  by_cases h:D.Nonempty
  · obtain ⟨Q,hQ⟩:=h
    have sub:D ⊆ {Q,(v-u+Q.2,u-v+Q.1)}:=by
      intro P hP
      obtain ⟨p₁,p₂⟩:=(mem_filter.mp hP).2
      obtain ⟨q₁,q₂⟩:=(mem_filter.mp hQ).2
      rw [mem_insert,mem_singleton]
      exact same_total (p₁.trans q₁.symm) (p₂.trans q₂.symm)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · change D.card<=_
    rw [not_nonempty_iff_eq_empty.mp h]
    simp
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {L:ℕ} {H:ℤ}
def anchorNorm (p:Equiv.Perm (Fin n)) (i:Fin n) :=
  normAt (side n) (depth i) (depth (p i))
def anchorTotal (p:Equiv.Perm (Fin n)) (i:Fin n) :=
  Total (side n) (depth i) (depth (p i))
theorem norm_shifts (p:Equiv.Perm (Fin n)) (i:Fin n) (S:Cells) :
    4*S.card<=8*(S.image (anchorNorm p i)).card +
      (coincident S (anchorNorm p i) (anchorTotal p i)).card :=
  shifts_bound S _ _ (two_orders _ _ _ _)
theorem old_square {S:Cells} {i:Fin n} (old:∀ P∈S,oldDepth p i L P) :
    S ⊆ square L:=by
  intro P hP
  obtain ⟨a,b,c,d⟩:=(old P hP).1
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨c,d⟩⟩
theorem incidence_needed {γ:Type*} [DecidableEq γ] {A:Finset (Fin n)}
    (hn:8001<= n) (hs:2*L+2<= n) (hl:59<=L)
    (hp:p⁻¹=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (inner:below p H ⊆ A)
    (size:A.card=21)
    (k:ℕ) (g:Fin n → ℤ × ℤ → γ)
    (rule:∀ i∈A,∀ S:Cells,k*S.card<=2*k*(S.image (anchorNorm p i)).card +
      (coincident S (anchorNorm p i) (g i)).card) :
    ∃ S:Fin n → Cells,(∀ i∈A,∀ P∈S i,oldDepth p i L P) ∧
      k*(3*tariff (L-10)) <=
        2*k*(∑ i∈A,((S i).image (anchorNorm p i)).card) +
          ∑ i∈A,(coincident (square L) (anchorNorm p i) (g i)).card:=by
  obtain ⟨S,old,_,many⟩:=four_witness hn hs hl hp best th height inner size
  refine ⟨S,old,?_⟩
  rw [mul_sum,←sum_add_distrib]
  apply (Nat.mul_le_mul_left k many).trans
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  exact (rule i hi (S i)).trans (Nat.add_le_add_left
    (card_le_card (coincident_mono (old_square (old i hi)) _ _)) _)
end RookProof.Corner
namespace RookProof.Corner
open Finset
section
variable {α:Type*} [DecidableEq α]
def matching (S:Finset α) (f g:α → ℤ) :=
  (S ×ˢ S).filter (fun z=>f z.1=g z.2)
omit [DecidableEq α] in
theorem matching_dot {S:Finset α} {f g:α → ℤ} {T:Finset ℤ}
    (sub:S.image f ⊆ T) :
    (matching S f g).card =
      ∑ w∈T,(S.filter (fun x=>f x=w)).card*(S.filter (fun x=>g x=w)).card:=by
  have cover:Set.MapsTo (fun z:α × α=>f z.1) (matching S f g) T:=by
    intro z hz
    exact sub (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1)
  rw [card_eq_sum_card_fiberwise cover]
  refine sum_congr rfl ?_
  intro w _
  rw [←card_product]
  apply congrArg Finset.card
  ext z
  simp only [matching,mem_product,mem_filter]
  constructor
  · rintro ⟨⟨⟨a,b⟩,eq⟩,h⟩
    exact ⟨⟨a,h⟩,b,eq.symm.trans h⟩
  · rintro ⟨⟨a,h⟩,b,k⟩
    exact ⟨⟨⟨a,b⟩,h.trans k.symm⟩,h⟩
omit [DecidableEq α] in
theorem matching_cauchy (S:Finset α) (f g:α → ℤ) :
    2*(matching S f g).card<=(matching S f f).card+(matching S g g).card:=by
  let T:=S.image f ∪ S.image g
  have a:S.image f ⊆ T:=subset_union_left
  have b:S.image g ⊆ T:=subset_union_right
  rw [matching_dot a,matching_dot a,matching_dot b,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro w _
  have h (x y:ℕ):2*(x*y)<= x*x+y*y:=by
    zify
    nlinarith only [sq_nonneg ((x:ℤ)-y)]
  exact h _ _
theorem full_diagonal (S:Finset α) (f:α → ℤ) :
    (matching S f f).card=(coincident S f id).card+S.card:=by
  let D:=S.image (fun x=>(x,x))
  have eq:matching S f f=coincident S f id ∪ D:=by
    ext z
    constructor
    · intro hz
      obtain ⟨m,e⟩:=mem_filter.mp hz
      by_cases h:z.1=z.2
      · exact mem_union_right _ (mem_image.mpr
          ⟨z.1,(mem_product.mp m).1,Prod.ext rfl h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨m,e,h⟩)
    · intro hz
      rcases mem_union.mp hz with h|h
      · obtain ⟨m,e,_⟩:=mem_filter.mp h
        exact mem_filter.mpr ⟨m,e⟩
      · obtain ⟨x,hx,rfl⟩:=mem_image.mp h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩
  have dis:Disjoint (coincident S f id) D:=by
    refine disjoint_left.mpr ?_
    intro z hz hd
    obtain ⟨x,_,rfl⟩:=mem_image.mp hd
    exact (mem_filter.mp hz).2.2 rfl
  rw [eq,card_union_of_disjoint dis]
  have inj:Function.Injective (fun x:α=>(x,x)):=fun _ _ h=>congrArg Prod.fst h
  rw [show D.card=S.card from card_image_of_injective _ inj]
end
abbrev DoubleCells:=(ℤ × ℤ) × (ℤ × ℤ)
def deltaSq (N u:ℤ) (P:ℤ × ℤ):=(N-u-P.1)^2-(N-u-P.2)^2
def crossMap (z:DoubleCells):DoubleCells:=((z.1.1,z.2.1),(z.2.2,z.1.2))
def uncrossMap (z:DoubleCells):DoubleCells:=((z.1.1,z.2.2),(z.1.2,z.2.1))
theorem energy_dot (N u v:ℤ) (L:ℕ) :
    (matching (square L) (normAt N u v) (normAt N u v)).card =
      (matching (square L) (deltaSq N u) (deltaSq N v)).card:=by
  let T:=matching (square L) (normAt N u v) (normAt N u v)
  let U:=matching (square L) (deltaSq N u) (deltaSq N v)
  have a:T.image crossMap=U:=by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
      change x∈T at hx
      unfold T matching at hx
      unfold U matching
      rw [mem_filter] at hx ⊢
      simp only [square,mem_product,deltaSq,
        normAt,reading,crossMap] at hx ⊢
      obtain ⟨⟨⟨a,b⟩,c,d⟩,eq⟩:=hx
      exact ⟨⟨⟨a,c⟩,d,b⟩,by omega⟩
    · intro hz
      refine mem_image.mpr ⟨uncrossMap z,?_,rfl⟩
      unfold U matching at hz
      unfold T matching
      rw [mem_filter] at hz ⊢
      simp only [square,mem_product,deltaSq,
        normAt,reading,uncrossMap] at hz ⊢
      obtain ⟨⟨⟨a,b⟩,c,d⟩,eq⟩:=hz
      exact ⟨⟨⟨a,d⟩,b,c⟩,by omega⟩
  have left:Function.LeftInverse uncrossMap crossMap:=fun _=>rfl
  exact (card_image_of_injective _ left.injective).symm.trans (congrArg Finset.card a)
theorem energy_cauchy (N u v:ℤ) (L:ℕ) :
    (coincident (square L) (normAt N u v) id).card <=
      max (coincident (square L) (normAt N u u) id).card
        (coincident (square L) (normAt N v v) id).card:=by
  have h:=matching_cauchy (square L) (deltaSq N u) (deltaSq N v)
  rw [←energy_dot,←energy_dot,←energy_dot,full_diagonal,full_diagonal,full_diagonal] at h
  omega
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {N u v A B b m l:ℤ} {L:ℕ}
def shiftSlack (A B m:ℤ) (L:ℕ):=max ((L:ℤ)-m+A-B) 0
noncomputable def shiftSites (A B m l:ℤ) (L:ℕ):Cells :=
  (square L).filter fun z=>z.1+m<=L∧z.2+m+2*l<=L ∧
    m*z.1-(m+2*l)*z.2=2*l*(B+m+l)-m*(A-B)
def shiftIndex (z:ℤ × ℤ):=z.1-z.2
theorem shift_span (hm:0< m) (hl:0< l) (lower:b<=B)
    {P Q:ℤ × ℤ} (hP:P∈shiftSites A B m l L) (hQ:Q∈shiftSites A B m l L) :
    m*(P.1-Q.1)+2*l*b<= m*shiftSlack A B m L:=by
  have left:=(mem_filter.mp hP).2.1
  obtain ⟨hq,_,_,eq⟩:=mem_filter.mp hQ
  have low:=(mem_Icc.mp (mem_product.mp hq).2).1
  have cap:(L:ℤ)-m+A-B<= shiftSlack A B m L:=le_max_left _ _
  have h:P.1+A-B<= shiftSlack A B m L:=by omega
  linarith only [eq,mul_le_mul_of_nonneg_left h hm.le,
    mul_nonneg (show 0<= m+2*l by omega) low,
    mul_nonneg hl.le (show 0<=B+m+l-b by omega)]
theorem shift_index_eq {P Q:ℤ × ℤ}
    (hP:P∈shiftSites A B m l L) (hQ:Q∈shiftSites A B m l L) :
    (m+2*l)*(shiftIndex P-shiftIndex Q)=2*l*(P.1-Q.1):=by
  unfold shiftIndex
  linarith only [(mem_filter.mp hP).2.2.2,(mem_filter.mp hQ).2.2.2]
theorem shift_index_inj (hl:0< l) :
    Set.InjOn shiftIndex ↑(shiftSites A B m l L):=by
  intro P hP Q hQ eq
  have step:=shift_index_eq hP hQ
  rw [eq,sub_self,mul_zero] at step
  have a:P.1-Q.1=0 :=
    (mul_eq_zero.mp step.symm).resolve_left (by omega)
  unfold shiftIndex at eq
  exact Prod.ext (by omega) (by omega)
theorem shift_index_span (hm:0< m) (hl:0< l) (hb:0< b) (lower:b<=B)
    {P Q:ℤ × ℤ} (hP:P∈shiftSites A B m l L) (hQ:Q∈shiftSites A B m l L)
    (le:shiftIndex Q<= shiftIndex P) :
    4*b*(shiftIndex P-shiftIndex Q)<=(shiftSlack A B m L)^2:=by
  let p:=shiftSlack A B m L
  let z:=shiftIndex P-shiftIndex Q
  have eq:(m+2*l)*z=2*l*(P.1-Q.1):=shift_index_eq hP hQ
  have step:m*z<=2*l*(P.1-Q.1):=by
    linarith only [eq,mul_nonneg hl.le (show 0<= z from sub_nonneg.mpr le)]
  have cap:m*(P.1-Q.1)+2*l*b<= m*p:=shift_span hm hl lower hP hQ
  have bound:m^2*z<=2*l*(m*p-2*l*b):=by
    linarith only [mul_le_mul_of_nonneg_left step hm.le,mul_le_mul_of_nonneg_left cap hl.le]
  change 4*b*z<= p^2
  apply le_of_mul_le_mul_left _ (show 0< m^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left bound hb.le,sq_nonneg (m*p-4*l*b)]
theorem shift_sites_card (hm:0< m) (hl:0< l) (hb:0< b) (lower:b<=B) :
    4*b*((shiftSites A B m l L).card:ℤ)<=4*b+(shiftSlack A B m L)^2:=by
  let S:=shiftSites A B m l L
  let p:=shiftSlack A B m L
  change 4*b*(S.card:ℤ)<=4*b+p^2
  by_cases h:S.Nonempty
  · obtain ⟨Q,hQ,low⟩:=exists_min_image S shiftIndex h
    have sub:S.image shiftIndex ⊆ Icc (shiftIndex Q) (shiftIndex Q+p^2 / (4*b)):=by
      intro k hk
      obtain ⟨P,hP,rfl⟩:=mem_image.mp hk
      have bound:=shift_index_span hm hl hb lower hP hQ (low P hP)
      have span:shiftIndex P-shiftIndex Q<= p^2 / (4*b) :=
        (Int.le_ediv_iff_mul_le (by positivity)).mpr ((mul_comm _ _).le.trans bound)
      exact mem_Icc.mpr ⟨low P hP,by omega⟩
    have size:=card_le_card sub
    rw [card_image_iff.mpr (shift_index_inj hl),Int.card_Icc] at size
    change S.card<=_ at size
    have pos:0<= p^2 / (4*b):=Int.ediv_nonneg (sq_nonneg p) (by positivity)
    have bound:(S.card:ℤ)<= p^2 / (4*b)+1:=by omega
    linarith only [mul_le_mul_of_nonneg_left bound hb.le,
      Int.ediv_mul_le (p^2) (show 4*b≠0 by omega)]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
    positivity
def shiftedCells (m l:ℤ) (L:ℕ) (z:ℤ × ℤ):DoubleCells :=
  (((L:ℤ)-z.1-m,(L:ℤ)-z.2),((L:ℤ)-z.1,(L:ℤ)-z.2-m-2*l))
noncomputable def shiftStrip (A B b m:ℤ) (L:ℕ):Finset DoubleCells :=
  (Icc (1:ℤ) (m*shiftSlack A B m L / (2*b))).biUnion fun l =>
    (shiftSites A B m l L).image (shiftedCells m l L)
noncomputable def shiftBands (A B b:ℤ) (L:ℕ):Finset DoubleCells :=
  (Icc 1 L).biUnion fun m=>shiftStrip A B b m L
theorem shift_strip_card (hm:0< m) (hb:0< b) (lower:b<=B) :
    8*b^2*((shiftStrip A B b m L).card:ℤ) <=
      m*shiftSlack A B m L*(4*b+(shiftSlack A B m L)^2):=by
  let p:=shiftSlack A B m L
  let T:=Icc (1:ℤ) (m*p / (2*b))
  let F:=fun l=>(shiftSites A B m l L).image (shiftedCells m l L)
  have pp:0<= p:=le_max_right _ _
  have upper:((shiftStrip A B b m L).card:ℤ)<=∑ l∈T,((F l).card:ℤ):=by
    exact_mod_cast (card_biUnion_le (s:=T) (t:=F))
  have each:∀ l∈T,4*b*((F l).card:ℤ)<=4*b+p^2:=by
    intro l hl
    apply le_trans _ (shift_sites_card hm (mem_Icc.mp hl).1 hb lower)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (card_image_le (f:=shiftedCells m l L) (s:=shiftSites A B m l L))
  have cost:=sum_le_sum each
  rw [← mul_sum,sum_const,Int.nsmul_eq_mul] at cost
  have count:(T.card:ℤ)=m*p / (2*b):=by
    rw [show T=Icc (1:ℤ) (m*p/(2*b)) by rfl,Int.card_Icc,add_sub_cancel_right]
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))
  have le:T.card*(2*b)<= m*p:=by
    rw [count]
    exact Int.ediv_mul_le _ (by omega)
  have sum:=(mul_le_mul_of_nonneg_left upper (show 0<=4*b by positivity)).trans cost
  change 8*b^2*((shiftStrip A B b m L).card:ℤ)<= m*p*(4*b+p^2)
  linarith only [mul_le_mul_of_nonneg_left sum hb.le,
    mul_le_mul_of_nonneg_right le (show 0<=4*b+p^2 by positivity)]
theorem shift_bands_card (A:ℤ) (L:ℕ) (hb:0< b) (lower:b<=B) :
    8*b^2*((shiftBands A B b L).card:ℤ) <=
      ∑ m∈Icc 1 L,(m:ℤ)*shiftSlack A B m L*(4*b+(shiftSlack A B m L)^2):=by
  have upper:((shiftBands A B b L).card:ℤ) <=
      ∑ m∈Icc 1 L,((shiftStrip A B b m L).card:ℤ):=by
    exact_mod_cast (card_biUnion_le (s:=Icc 1 L) (t:=fun m=>shiftStrip A B b m L))
  apply (mul_le_mul_of_nonneg_left upper (show 0<=8*b^2 by positivity)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have:=(mem_Icc.mp hm).1
  exact shift_strip_card (by omega) hb lower
theorem shift_band_mem {P Q:ℤ × ℤ}
    (hP:P∈square L) (hQ:Q∈square L)
    (eq:normAt N u v P=normAt N u v Q)
    (inc:Total N u v P<Total N u v Q) (dir:P.1<Q.1)
    (hb:0< b) (lower:b<=N-v-L) :
    (P,Q)∈shiftBands (N-u-L) (N-v-L) b L:=by
  have h1:=mem_Icc.mp (mem_product.mp hP).1
  have h2:=mem_Icc.mp (mem_product.mp hP).2
  have k1:=mem_Icc.mp (mem_product.mp hQ).1
  have k2:=mem_Icc.mp (mem_product.mp hQ).2
  unfold normAt reading at eq
  unfold Total at inc
  obtain ⟨l,hl⟩:=legSumParity eq.symm
  let A:=N-u-L
  let B:=N-v-L
  let m:=(Q.1-P.1).toNat
  let i:=(L:ℤ)-Q.1
  let j:=(L:ℤ)-P.2
  have hm:(m:ℤ)=Q.1-P.1:=Int.toNat_of_nonneg (by omega)
  have mp:0<(m:ℤ):=by omega
  have lp:0< l:=by omega
  have norm:(A+i+m)^2+(B+j)^2=(A+i)^2+(B+j+m+2*l)^2:=by
    rw [show A+i+m=N-u-P.1 by dsimp [A,i]; omega,
        show A+i=N-u-Q.1 by dsimp [A,i]; omega,
        show B+j+m+2*l=N-v-Q.2 by dsimp [B,j]; omega,
        show B+j=N-v-P.2 by dsimp [B,j]; omega]
    exact eq
  have site:(i,j)∈shiftSites A B m l L:=by
    simp only [shiftSites,square,mem_filter,mem_product,mem_Icc]
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_,?_⟩
    all_goals first | (dsimp [i,j]; omega) | linarith only [norm]
  have cap:l<= m*shiftSlack A B m L / (2*b):=by
    apply (Int.le_ediv_iff_mul_le (by positivity)).mpr
    linarith only [shift_span mp lp lower site site]
  refine mem_biUnion.mpr ⟨m,mem_Icc.mpr (by omega),mem_biUnion.mpr
    ⟨l,mem_Icc.mpr ⟨lp,cap⟩,mem_image.mpr ⟨(i,j),site, ?_⟩⟩⟩
  exact Prod.ext (Prod.ext (by dsimp [shiftedCells,i]; omega)
    (by dsimp [shiftedCells,j]; omega)) (Prod.ext (by dsimp [shiftedCells,i]; omega)
    (by dsimp [shiftedCells,j]; omega))
theorem shift_direction {P Q:ℤ × ℤ}
    (hP:P∈square L) (_hQ:Q∈square L)
    (eq:normAt N u v P=normAt N u v Q)
    (inc:Total N u v P<Total N u v Q)
    (ha:0<=N-u-L) (hb:0<=N-v-L) :
    P.1<Q.1∨P.2<Q.2:=by
  have h1:=mem_Icc.mp (mem_product.mp hP).1
  have h2:=mem_Icc.mp (mem_product.mp hP).2
  unfold normAt reading at eq
  unfold Total at inc
  by_contra! ne
  have ax:=mul_nonneg (show 0<=P.1-Q.1 by omega) (show 0<=N-u-P.1 by omega)
  have ay:=mul_nonneg (show 0<=P.2-Q.2 by omega) (show 0<=N-v-P.2 by omega)
  have ord:Q.1<P.1∨Q.2<P.2:=by omega
  rcases ord with h | h
  · linarith only [eq,ax,ay,sq_pos_of_ne_zero (show P.1-Q.1≠0 by omega),
      sq_nonneg (P.2-Q.2)]
  · linarith only [eq,ax,ay,sq_pos_of_ne_zero (show P.2-Q.2≠0 by omega),
      sq_nonneg (P.1-Q.1)]
def shiftTranspose (z:DoubleCells):DoubleCells :=
  (z.1.swap,z.2.swap)
theorem shift_swap_mem {P:ℤ × ℤ} (h:P∈square L):P.swap∈square L :=
  mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩
theorem shift_cover (hb:0< b) (ha:b<=N-u-L) (hc:b<=N-v-L)
    {P Q:ℤ × ℤ} (hP:P∈square L) (hQ:Q∈square L)
    (eq:normAt N u v P=normAt N u v Q)
    (inc:Total N u v P<Total N u v Q) :
    (P,Q)∈shiftBands (N-u-L) (N-v-L) b L ∪
      (shiftBands (N-v-L) (N-u-L) b L).image shiftTranspose:=by
  rcases shift_direction hP hQ eq inc (by omega) (by omega) with dir | dir
  · exact mem_union_left _ (shift_band_mem hP hQ eq inc dir hb hc)
  apply mem_union_right
  refine mem_image.mpr ⟨(P.swap,Q.swap), ?_,rfl⟩
  refine shift_band_mem (shift_swap_mem hP) (shift_swap_mem hQ) ?_ ?_ dir hb ha
  · simpa only [normAt,reading,Prod.fst_swap,Prod.snd_swap,add_comm] using eq
  · simp only [Total,Prod.fst_swap,Prod.snd_swap]
    unfold Total at inc
    omega
theorem shift_cover_count (hb:0< b) (ha:b<=N-u-L) (hc:b<=N-v-L) :
    (coincident (square L) (normAt N u v) (Total N u v)).card <=
      2*((shiftBands (N-u-L) (N-v-L) b L).card +
        (shiftBands (N-v-L) (N-u-L) b L).card):=by
  let X:=shiftBands (N-u-L) (N-v-L) b L
  let Y:=shiftBands (N-v-L) (N-u-L) b L
  let Z:=X ∪ Y.image shiftTranspose
  have sub:coincident (square L) (normAt N u v) (Total N u v) ⊆ Z ∪ Z.image Prod.swap:=by
    rintro ⟨P,Q⟩ h
    obtain ⟨inside,eq,ne⟩:=mem_filter.mp h
    obtain ⟨hP,hQ⟩:=mem_product.mp inside
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact mem_union_left _ (shift_cover hb ha hc hP hQ eq lt)
    · exact mem_union_right _ (mem_image.mpr ⟨(Q,P),shift_cover hb ha hc hQ hP eq.symm lt,rfl⟩)
  have small:Z.card<=X.card+Y.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add small (card_image_le.trans small)))
theorem coincident_shifts (hb:0< b) (ha:b<=N-u-L) (hc:b<=N-v-L) :
    4*b^2*((coincident (square L) (normAt N u v) (Total N u v)).card:ℤ) <=
      ∑ m∈Icc 1 L,(m:ℤ) *
        (max ((L:ℤ)-m+v-u) 0*(4*b+(max ((L:ℤ)-m+v-u) 0)^2) +
         max ((L:ℤ)-m+u-v) 0*(4*b+(max ((L:ℤ)-m+u-v) 0)^2)):=by
  have cover:=shift_cover_count hb ha hc
  zify at cover
  have mul:=mul_le_mul_of_nonneg_left cover (show (0:ℤ)<=4*b^2 by positivity)
  have both:=add_le_add (shift_bands_card (N-u-L) L hb hc)
    (shift_bands_card (N-v-L) L hb ha)
  rw [← sum_add_distrib] at both
  apply le_trans (le_trans mul (le_trans (le_of_eq ?_) both)) ?_
  · ring
  apply le_of_eq
  refine sum_congr rfl ?_
  intro m _
  unfold shiftSlack
  rw [show (L:ℤ)-m+(N-u-L)-(N-v-L)=(L:ℤ)-m+v-u by ring,
      show (L:ℤ)-m+(N-v-L)-(N-u-L)=(L:ℤ)-m+u-v by ring]
  ring
theorem coincident_id_diag (N u:ℤ) (L:ℕ) :
    (coincident (square L) (normAt N u u) id).card <=
      (L+1)*L+(coincident (square L) (normAt N u u) (Total N u u)).card:=by
  let I:=Icc (0:ℤ) L
  let extra:=I.offDiag.image fun z=>(z,z.swap)
  have sub:coincident (square L) (normAt N u u) id ⊆
      extra ∪ coincident (square L) (normAt N u u) (Total N u u):=by
    rintro ⟨P,Q⟩ h
    obtain ⟨inside,eq,ne⟩:=mem_filter.mp h
    change P≠Q at ne
    by_cases same:Total N u u P=Total N u u Q
    · have flip:=(same_total eq same).resolve_left ne
      simp only [sub_self,zero_add] at flip
      have e:P.swap=Q:=by rw [flip]; rfl
      obtain ⟨t,w⟩:=mem_product.mp (mem_product.mp inside).1
      have diff:P.1≠P.2:=by
        intro a
        exact ne (Prod.ext a a.symm |>.trans e)
      exact mem_union_left _ (mem_image.mpr ⟨P,mem_offDiag.mpr ⟨t,w,diff⟩,Prod.ext rfl e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,eq,same⟩)
  have count:I.card=L+1:=by rw [show I=Icc (0:ℤ) L by rfl,Int.card_Icc]; omega
  have bound:extra.card<=(L+1)*L:=by
    apply card_image_le.trans
    rw [offDiag_card,count,Nat.mul_succ (L+1),Nat.add_sub_cancel]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right bound _))
theorem coincident_equal_shifts (hb:0< b) (ha:b<=N-u-L) :
    2*b^2*((coincident (square L) (normAt N u u) (Total N u u)).card:ℤ) <=
      ∑ m∈Icc 1 L,(m:ℤ)*((L:ℤ)-m)*(4*b+((L:ℤ)-m)^2):=by
  have both:=coincident_shifts hb ha ha
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2 by norm_num)
  rw [show 2*(2*b^2*((coincident (square L) (normAt N u u) (Total N u u)).card:ℤ)) =
      4*b^2*((coincident (square L) (normAt N u u) (Total N u u)).card:ℤ) by ring,mul_sum]
  apply both.trans
  apply le_of_eq
  refine sum_congr rfl ?_
  intro m hm
  have le:=(mem_Icc.mp hm).2
  rw [add_sub_cancel_right,max_eq_left (by omega:0<=(L:ℤ)-m)]
  ring
theorem coincident_energy (hb:0< b) (ha:b<=N-u-L) (hc:b<=N-v-L) :
    2*b^2*((coincident (square L) (normAt N u v) id).card:ℤ) <=
      2*b^2*((L:ℤ)+1)*L +
      ∑ m∈Icc 1 L,(m:ℤ)*((L:ℤ)-m)*(4*b+((L:ℤ)-m)^2):=by
  have axis (a:ℤ) (low:b<=N-a-L) :
      2*b^2*((coincident (square L) (normAt N a a) id).card:ℤ) <=
        2*b^2*((L:ℤ)+1)*L +
        ∑ m∈Icc 1 L,(m:ℤ)*((L:ℤ)-m)*(4*b+((L:ℤ)-m)^2):=by
    have h:=coincident_id_diag N a L
    zify at h
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℤ)<=2*b^2 by positivity),
      coincident_equal_shifts hb low]
  rcases le_max_iff.mp (energy_cauchy N u v L) with a|a
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast a) (by positivity)).trans (axis u ha)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast a) (by positivity)).trans (axis v hc)
end RookProof.Corner
namespace RookProof.Corner
open Finset
theorem separated_card {α:Type*} (A:Finset α) (w:α → ℤ) (hA:A.card=21)
    (u:ℤ) :
    (∑ i∈A,∑ j∈A,if w j<= u∧u< w i then 1 else 0:ℕ)<=110:=by
  let F:=A.filter fun i=>u< w i
  let B:=A.filter fun j=>w j<= u
  have row (i:α):(∑ j∈A,if w j<= u∧u< w i then 1 else 0:ℕ) =
      if u< w i then B.card else 0:=by
    by_cases h:u< w i
    · simp only [h,and_true,if_true,← sum_filter]
      simp [B]
    simp [h]
  have eq:F.card+B.card=21:=by
    unfold F B
    simpa only [not_lt,hA] using card_filter_add_card_filter_not (s:=A) (fun i=>u< w i)
  simp_rw [row]
  rw [← sum_filter,sum_const,smul_eq_mul]
  change F.card*B.card<=110
  have bound:0<=((F.card:ℤ)-10)*((F.card:ℤ)-11):=by
    rcases le_or_gt F.card 10 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have h:(F.card:ℤ)+(B.card:ℤ)=21:=by omega
  have e:(F.card:ℤ)*(B.card:ℤ)<=110:=by nlinarith
  exact_mod_cast e
theorem diff_count {x y H:ℤ} (lx:0<= x) (ly:0<= y) (hx:x<=H) :
    (x-y).toNat=∑ k∈range H.toNat,if y<=(k:ℤ)∧(k:ℤ)< x then 1 else 0:=by
  rw [← sum_filter]
  have eq:(range H.toNat).filter (fun k:ℕ=>y<=(k:ℤ)∧(k:ℤ)< x)=Ico y.toNat x.toNat:=by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [eq,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  omega
theorem spread21 {α:Type*} (A:Finset α) (w:α → ℤ) {H:ℤ} (hA:A.card=21)
    (low:∀ i∈A,0<= w i) (hi:∀ i∈A,w i<=H) :
    (∑ i∈A,∑ j∈A,(w i-w j).toNat)<=110*H.toNat:=by
  let f:=fun (k:ℕ) (i j:α)=>if w j<=(k:ℤ)∧(k:ℤ)< w i then 1 else 0
  calc
    _=∑ i∈A,∑ j∈A,∑ k∈range H.toNat,f k i j:=by
      refine sum_congr rfl (fun i a=>sum_congr rfl (fun j b => ?_))
      exact diff_count (low i a) (low j b) (hi i a)
    _=∑ k∈range H.toNat,∑ i∈A,∑ j∈A,f k i j:=by
      rw [sum_comm (s:=range H.toNat)]
      exact sum_congr rfl (fun _ _=>sum_comm)
    _<=∑ _k∈range H.toNat,110 :=
      sum_le_sum (fun k _=>separated_card A w hA k)
    _=_:=by rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm]
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {α:Type*}
theorem rank_total (A:Finset α) (w:α → ℤ) (hA:A.card=21) :
    (∑ i∈A,(A.filter fun j=>w j< w i).card)<=210:=by
  classical
  let d (i j:α):ℕ:=if w j< w i then 1 else 0
  have pair:∀ i∈A,(∑ j∈A,(d i j+d j i))<=20:=by
    intro i hi
    calc
      _<=∑ j∈A,(if j≠i then 1 else 0:ℕ):=by
        apply sum_le_sum
        intro j _
        by_cases h:j=i
        · simp [d,h]
        · simp only [d,if_pos h]
          split_ifs <;> omega
      _=20:=by
        rw [sum_boole,filter_ne',card_erase_of_mem hi,hA]
        norm_num
  have bound:=sum_le_card_nsmul A _ 20 pair
  simp only [sum_add_distrib,hA,smul_eq_mul] at bound
  rw [sum_comm (s:=A) (t:=A) (f:=fun i j=>d j i)] at bound
  have row (i:α) (_:i∈A):(A.filter fun j=>w j< w i).card=∑ j∈A,d i j:=by
    simp [d,sum_boole]
  rw [sum_congr rfl row]
  omega
theorem top_five (A:Finset α) (w:α → ℤ) (hA:A.card=21) :
    (A.filter (fun i=>16<=(A.filter (fun j=>w j< w i)).card)).card<=5:=by
  classical
  let B:=A.filter fun i=>16<=(A.filter (fun j=>w j< w i)).card
  change B.card<=5
  by_cases h:B.Nonempty
  · obtain ⟨i,hi,least⟩:=B.exists_min_image w h
    let E:=A.filter fun j=>w j< w i
    have many:16<=E.card:=(mem_filter.mp hi).2
    have dis:Disjoint B E:=disjoint_left.mpr (fun j hj he =>
      (not_lt_of_ge (least j hj)) (mem_filter.mp he).2)
    have cnt:=card_le_card (union_subset (show B ⊆ A from filter_subset _ _)
      (show E ⊆ A from filter_subset _ _))
    rw [card_union_of_disjoint dis,hA] at cnt
    omega
  rw [not_nonempty_iff_eq_empty.mp h]
  simp
theorem old_total (A:Finset α) (w:α → ℤ) (S:α → ℕ) {N H D:ℤ}
    (hA:A.card=21) (hn:0<=N) (hd:224*N<=D)
    (low:∀ i∈A,0<= w i) (hi:∀ i∈A,w i<=H)
    (bound:∀ i∈A,let e:ℤ:=(A.filter (fun j=>w j< w i)).card
      4*N*(S i:ℤ)<=2*(2*N+D)*e+2*((∑ j∈A,(w i-w j).toNat:ℕ):ℤ) +
        N*((20-e)^2+(20-e))) :
    N*((∑ i∈A,S i:ℕ):ℤ)<=1176*N+55*H+105*D:=by
  classical
  let e (i:α):=(A.filter (fun j=>w j< w i)).card
  let d (i:α):=∑ j∈A,(w i-w j).toNat
  have per (i:α) (hi:i∈A) :
      4*N*(S i:ℤ)<=(2*D-22*N)*(e i:ℤ)+2*(d i:ℤ)+420*N +
        (if 16<= e i then 100*N else 0):=by
    have le:e i<=20:=by
      have sub:A.filter (fun j=>w j< w i) ⊆ A.erase i:=by
        intro j hj
        obtain ⟨mem,lt⟩:=mem_filter.mp hj
        exact mem_erase.mpr ⟨fun h=>lt.ne (congrArg w h),mem⟩
      have h:=card_le_card sub
      rw [card_erase_of_mem hi,hA] at h
      exact h
    have b:4*N*(S i:ℤ)<=2*(2*N+D)*(e i:ℤ)+2*(d i:ℤ) +
        N*((20-(e i:ℤ))^2+(20-(e i:ℤ))):=bound i hi
    split
    · have poly:(e i:ℤ)^2<=15*(e i:ℤ)+100:=by
        nlinarith [mul_nonneg (show 0<=20-(e i:ℤ) by omega) (show 0<=5+(e i:ℤ) by omega)]
      nlinarith only [b,mul_le_mul_of_nonneg_left poly hn]
    · have poly:(e i:ℤ)^2<=15*(e i:ℤ):=by
        nlinarith [mul_nonneg (show 0<=15-(e i:ℤ) by omega) (show 0<=(e i:ℤ) by omega)]
      nlinarith only [b,mul_le_mul_of_nonneg_left poly hn]
  obtain ⟨i,hi'⟩:=card_pos.mp (show 0<A.card by omega)
  have hH:=(low i hi').trans (hi i hi')
  have cnt:(∑ i∈A,(e i:ℤ))<=210:=by exact_mod_cast rank_total A w hA
  have gap:(∑ i∈A,(d i:ℤ))<=110*H:=by
    have h:(∑ i∈A,d i)<=110*H.toNat:=spread21 A w hA low hi
    have g:(∑ i∈A,(d i:ℤ))<=110*(H.toNat:ℤ):=by exact_mod_cast h
    rwa [Int.toNat_of_nonneg hH] at g
  have cost:(∑ i∈A,if 16<= e i then 100*N else 0)<=500*N:=by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have lim:((A.filter fun i=>16<= e i).card:ℤ)<=5:=by
      exact_mod_cast top_five A w hA
    nlinarith only [mul_le_mul_of_nonneg_right lim hn]
  have full:=sum_le_sum per
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hA,Nat.cast_ofNat] at full
  rw [Nat.cast_sum]
  nlinarith only [hn,gap,cost,full,mul_le_mul_of_nonneg_left cnt (show 0<=2*D-22*N by omega)]
end RookProof.Corner
namespace RookProof.Corner.Turn
open Finset OMA.S_oeis_a320574
variable {n L:ℕ} {p:Equiv.Perm (Fin n)} {i a b:Fin n}
    {H K D:ℤ} {A:Finset (Fin n)}
def reach (p:Equiv.Perm (Fin n)) (i:Fin n) (L:ℕ) :=
  depth i+depth (p i)+2*(L:ℤ)
def Wide (K:ℤ) (a b:Fin n):=2*(side n - |(a:ℤ)-b|)<=K
instance (K:ℤ) (a b:Fin n):Decidable (Wide K a b):=by unfold Wide; infer_instance
theorem wide_reading {P:ℤ × ℤ} (cell:oldDepth p i L P)
    (eq:len p a b=anchorNorm p i P) :
    Wide (reach p i L) a b∨Wide (reach p i L) (p a) (p b):=by
  obtain ⟨⟨_,hx,_,hy⟩,_⟩:=cell
  let x:=side n-depth i-P.1
  let y:=side n-depth (p i)-P.2
  have value : |(a:ℤ)-b|^2 + |(p a:ℤ)-p b|^2=x^2+y^2:=by
    rw [sq_abs,sq_abs]
    exact eq
  have lim:2*side n-reach p i L<= x+y:=by unfold x y reach; omega
  unfold Wide
  by_contra! bad
  have small {r:ℤ} (hr:reach p i L<2*(side n - |r|)) :
      (2*|r|)^2<(x+y)^2 :=
    pow_lt_pow_left₀ (by omega) (mul_nonneg (by norm_num) (abs_nonneg _)) (by norm_num)
  nlinarith only [small bad.1,small bad.2,value,sq_nonneg (x-y)]
theorem reach_lt (hn:8001<= n) (th:Threshold p H)
    (hl:14*(L:ℤ)<= side n) (ha:mass p i<=H):reach p i L< side n:=by
  have large:8000<= side n:=by unfold side; omega
  have ds:=depthSum (show 0< side n by omega) (depth_ok i) (depth_ok (p i))
    (le_trans (mul_le_mul_of_nonneg_left ha (show (0:ℤ)<=4 by norm_num)) th.cap)
  unfold reach
  omega
def line (K:ℤ) (a:Fin n):=univ.filter (Wide K a)
theorem line_bound (small:K< side n) (a:Fin n) :
    2*((line K a).card:ℤ)<= max 0 (K+2-2*depth a):=by
  let f (b:Fin n):=side n - |(a:ℤ)-b|
  have incl:(line K a).image f ⊆ Icc (depth a) (K/2):=by
    intro z h
    obtain ⟨b,hb,rfl⟩:=mem_image.mp h
    have bound:=(mem_filter.mp hb).2
    simp only [f,Wide,abs_eq_max_neg,depth,side,mem_Icc] at bound ⊢
    omega
  have inj:Set.InjOn f (line K a:Set (Fin n)):=by
    intro b hb c hc eq
    have big:=(mem_filter.mp hb).2
    simp only [f,Wide,side,abs_eq_max_neg] at eq big small
    omega
  have lim:=card_le_card incl
  rw [card_image_iff.mpr inj,Int.card_Icc] at lim
  omega
def choices (p:Equiv.Perm (Fin n)) (K:ℤ) (a:Fin n) :=
  (line K a) ∪ (line K (p a)).image p.symm
theorem mem_choices:b∈choices p K a↔Wide K a b∨Wide K (p a) (p b):=by
  simp only [choices,line,mem_union,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro (h|⟨c,h,rfl⟩)
    · exact .inl h
    · exact .inr (by simpa only [Equiv.apply_symm_apply] using h)
  · rintro (h|h)
    · exact .inl h
    · exact .inr ⟨_,h,p.symm_apply_apply _⟩
theorem mass_nonneg (p:Equiv.Perm (Fin n)) (i:Fin n):0<= mass p i:=by
  have pos (a:Fin n):0<= depth a*(side n-depth a):=by
    obtain ⟨lo,hi⟩:=depth_ok a
    exact mul_nonneg lo (by omega)
  exact add_nonneg (pos i) (pos (p i))
theorem room {N u v K B D P:ℤ} (hn:0<=N) (hu:0<= u) (hv:0<= v)
    (bk:N*K<=B+D) (bp:P<=B) (dp:P<=D) (sum:P<=N*(u+v)) (pd:0<=D) :
    N*(max 0 (K+2-2*u)+max 0 (K+2-2*v))<=2*(B-P+D+2*N):=by
  rcases le_total 0 (K+2-2*u) with h|h <;> rcases le_total 0 (K+2-2*v) with k|k
  · rw [max_eq_right h,max_eq_right k]
    nlinarith only [bk,sum]
  · rw [max_eq_right h,max_eq_left k]
    nlinarith only [bk,bp,dp,hn,mul_nonneg hn hu]
  · rw [max_eq_left h,max_eq_right k]
    nlinarith only [bk,bp,dp,hn,mul_nonneg hn hv]
  · rw [max_eq_left h,max_eq_left k]
    nlinarith only [bp,hn,pd]
theorem choice_bound (hn:0<= side n) (small:K< side n)
    (span:side n*K<= mass p i+D) (early:mass p a< mass p i)
    (limit:mass p i<=D) :
    side n*((choices p K a).card:ℤ)<= mass p i-mass p a+D+2*side n:=by
  have sum:mass p a<= side n*(depth a+depth (p a)):=by
    unfold mass weight
    nlinarith only [sq_nonneg (depth a),sq_nonneg (depth (p a))]
  have fit:=room hn (depth_ok a).lo (depth_ok (p a)).lo span early.le
    (le_trans early.le limit) sum ((mass_nonneg p i).trans limit)
  have count:(choices p K a).card<=(line K a).card+(line K (p a)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have total:2*((choices p K a).card:ℤ)<= max 0 (K+2-2*depth a) +
      max 0 (K+2-2*depth (p a)):=by
    have:=line_bound small a
    have:=line_bound small (p a)
    omega
  nlinarith only [fit,mul_le_mul_of_nonneg_left total hn]
def edgeNorm (p:Equiv.Perm (Fin n)) (z:Fin n × Fin n):=len p z.1 z.2
def front (p:Equiv.Perm (Fin n)) (i:Fin n) (K:ℤ) :=
  ((below p (mass p i)) ×ˢ univ).filter fun z=>z.2∈choices p K z.1
theorem mem_front {z:Fin n × Fin n} :
    z∈front p i K↔mass p z.1< mass p i ∧
      (Wide K z.1 z.2∨Wide K (p z.1) (p z.2)):=by
  simp only [front,below,mem_product,mem_filter,mem_choices,mem_univ,true_and,and_true]
theorem wide_rev (a b:Fin n):Wide K a.rev b.rev↔Wide K a b:=by
  rw [Wide,Wide,reverse_delta,abs_sub_comm]
theorem wide_ne (small:K< side n) (wide:Wide K a b):a.rev≠a:=by
  intro h
  have he:=congrArg Fin.val h
  rw [Fin.val_rev] at he
  simp only [Wide,side,abs_eq_max_neg] at wide small
  omega
theorem double_front (hp:Fin.revPerm*p*Fin.revPerm=p) (small:K< side n) (i:Fin n) :
    2*((front p i K).image (edgeNorm p)).card<=(front p i K).card:=by
  let B:=front p i K
  let L:=B.filter (fun z=>z.1< z.1.rev)
  have flip (z:Fin n × Fin n) (hz:z∈B):reflect z∈B:=by
    rw [mem_front] at hz
    simp only [B,mem_front,reflect,mass_rev hp,opposite_col hp,wide_rev]
    exact hz
  have away (z:Fin n × Fin n) (hz:z∈B):z.1.rev≠z.1:=by
    rcases (mem_front.mp hz).2 with row|col
    · exact wide_ne small row
    intro he
    exact wide_ne small col ((opposite_col hp z.1).symm.trans (congrArg p he))
  have cover:B.image (edgeNorm p) ⊆ L.image (edgeNorm p):=by
    intro d hd
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hd
    rcases lt_or_gt_of_ne (away z hz) with lt|gt
    · exact mem_image.mpr ⟨reflect z,mem_filter.mpr ⟨flip z hz,
        by simp only [reflect,Fin.rev_rev]; exact lt⟩,(halfturn hp).same z.1 z.2⟩
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,gt⟩,rfl⟩
  have inj:Function.Injective (reflect (n:=n)):=by
    intro z w e
    simpa only [reflect,Fin.rev_rev,Prod.mk.eta] using congrArg reflect e
  have dis:Disjoint L (L.image reflect):=by
    refine disjoint_left.mpr ?_
    intro z hz he
    obtain ⟨w,hw,rfl⟩:=mem_image.mp he
    have lt:=(mem_filter.mp hz).2
    simp only [reflect,Fin.rev_rev] at lt
    exact (not_lt_of_ge (mem_filter.mp hw).2.le) lt
  have sub:L ∪ L.image reflect ⊆ B:=by
    intro z hz
    rcases mem_union.mp hz with ha|ha
    · exact (mem_filter.mp ha).1
    obtain ⟨w,hw,rfl⟩:=mem_image.mp ha
    exact flip _ (mem_filter.mp hw).1
  have cnt:=card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,←two_mul] at cnt
  exact (Nat.mul_le_mul_left 2 ((card_le_card cover).trans card_image_le)).trans cnt
theorem front_bound (hp:Fin.revPerm*p*Fin.revPerm=p)
    (hn:0<= side n) (small:K< side n) (span:side n*K<= mass p i+D)
    (limit:mass p i<=D) (sub:below p (mass p i) ⊆ A) :
    2*side n*(((front p i K).image (edgeNorm p)).card:ℤ) <=
      (2*side n+D)*((below p (mass p i)).card:ℤ) +
      ((∑ j∈A,(mass p i-mass p j).toNat:ℕ):ℤ):=by
  let E:=below p (mass p i)
  let B:=front p i K
  let C (a:Fin n):=B.filter (fun z=>z.1=a)
  have eq:B.card=∑ a∈E,(C a).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ h =>
      mem_filter.mpr ⟨mem_univ _,(mem_front.mp h).1⟩)
  have cheap (a:Fin n) (ha:a∈E) :
      side n*((C a).card:ℤ)<=2*side n+D+((mass p i-mass p a).toNat:ℤ):=by
    have early:=(mem_filter.mp ha).2
    have count:(C a).card<=(choices p K a).card:=by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro z hz
        rw [← (mem_filter.mp hz).2]
        exact (mem_filter.mp (mem_filter.mp hz).1).2
      · intro z hz w hw he
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
    have smallC:=mul_le_mul_of_nonneg_left
      (show ((C a).card:ℤ)<=((choices p K a).card:ℤ) by exact_mod_cast count) hn
    have lim:=smallC.trans (choice_bound hn small span early limit)
    omega
  have total:=sum_le_sum cheap
  rw [←mul_sum,←Nat.cast_sum,←eq,sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have all:(∑ j∈E,((mass p i-mass p j).toNat:ℤ)) <=
      ((∑ j∈A,(mass p i-mass p j).toNat:ℕ):ℤ):=by
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_le_sum_of_subset (f:=fun j=>(mass p i-mass p j).toNat) sub)
  have paid:2*(((front p i K).image (edgeNorm p)).card:ℤ)<=(B.card:ℤ):=by
    exact_mod_cast double_front hp small i
  change 2*side n*(((front p i K).image (edgeNorm p)).card:ℤ) <=
    (2*side n+D)*(E.card:ℤ)+_
  nlinarith only [mul_le_mul_of_nonneg_left paid hn,total,all]
def flipEdge (z:Fin n × Fin n):=(z.2.rev,z.1.rev)
theorem late_pairs (hp:Fin.revPerm*p*Fin.revPerm=p) {M:Finset (Fin n)}
    (closed:∀ a∈M,a.rev∈M) :
    4*((ordered M).image (edgeNorm p)).card<=M.card^2+M.card:=by
  let L:=(ordered M).filter (fun z=>z.1<= z.2.rev)
  have flip (z:Fin n × Fin n) (hz:z∈ordered M):flipEdge z∈ordered M:=by
    obtain ⟨h,lt⟩:=mem_filter.mp hz
    obtain ⟨ha,hb⟩:=mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨closed _ hb,closed _ ha⟩,?_⟩
    simp only [flipEdge,Fin.lt_def,Fin.val_rev]
    omega
  have cover:(ordered M).image (edgeNorm p) ⊆ L.image (edgeNorm p):=by
    intro d hd
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hd
    rcases le_or_gt z.1 z.2.rev with le|gt
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,le⟩,rfl⟩
    refine mem_image.mpr ⟨flipEdge z,mem_filter.mpr ⟨flip z hz,?_⟩,?_⟩
    · simp only [flipEdge,Fin.rev_rev]
      exact gt.le
    · exact ((halfturn hp).same z.2 z.1).trans (len_comm _ _ _)
  have inj:Function.Injective (flipEdge (n:=n)):=by
    intro z w e
    simpa only [flipEdge,Fin.rev_rev,Prod.mk.eta] using congrArg flipEdge e
  have sub:L ∪ L.image flipEdge ⊆ ordered M:=by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨w,hw,rfl⟩:=mem_image.mp h
    exact flip _ (mem_filter.mp hw).1
  have fixed {z} (hz:z∈L ∩ L.image flipEdge):z.2=z.1.rev:=by
    obtain ⟨h,ht⟩:=mem_inter.mp hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp ht
    have le:=(mem_filter.mp h).2
    simp only [flipEdge,Fin.rev_rev] at le ⊢
    simpa only [Fin.rev_rev] using congrArg Fin.rev (le_antisymm (mem_filter.mp hw).2 le)
  have opposite:(L ∩ L.image flipEdge).card<=M.card:=by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp hz).1).1).1).1
    · intro z hz w hw he
      exact Prod.ext he ((fixed hz).trans ((congrArg Fin.rev he).trans (fixed hw).symm))
  have split:=card_union_add_card_inter L (L.image flipEdge)
  rw [card_image_of_injective _ inj] at split
  have few:=card_le_card sub
  have edges:=ordered_sharp M
  have copy:=(card_le_card cover).trans card_image_le
  omega
def later (p:Equiv.Perm (Fin n)) (i:Fin n) (H:ℤ) :=
  below p H \ below p (mass p i)
theorem late_bound (hp:Fin.revPerm*p*Fin.revPerm=p)
    (th:Threshold p H) (ha:mass p i<=H) :
    let e:ℤ:=(below p (mass p i)).card
    4*(((ordered (later p i H)).image (edgeNorm p)).card:ℤ) <=
      (20-e)^2+(20-e):=by
  let M:=later p i H
  have closed (a:Fin n) (h:a∈M):a.rev∈M:=by
    simp only [M,later,below,mem_sdiff,mem_filter,mem_univ,true_and,mass_rev hp] at h ⊢
    exact h
  have sub:below p (mass p i) ⊆ below p H:=fun _ h =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 ha⟩
  have size:(M.card:ℤ)<=20-((below p (mass p i)).card:ℤ):=by
    unfold M later
    rw [card_sdiff_of_subset sub]
    have:=card_le_card sub
    have:=th.few
    omega
  have cnt:4*(((ordered M).image (edgeNorm p)).card:ℤ)<=(M.card:ℤ)^2+M.card:=by
    exact_mod_cast late_pairs hp closed
  exact cnt.trans (add_le_add (pow_le_pow_left₀ (by positivity) size 2) size)
theorem old_cover {S:Cells} (hn:8001<= n) (th:Threshold p H)
    (hl:1<=L) (small:14*(L:ℤ)<= side n) (height:2*side n*L<=H)
    (anchor:mass p i<=H) (old:∀ P∈S,oldDepth p i L P) :
    S.image (anchorNorm p i) ⊆ (front p i (reach p i L)).image (edgeNorm p) ∪
      (ordered (later p i H)).image (edgeNorm p):=by
  intro d hd
  obtain ⟨P,hP,rfl⟩:=mem_image.mp hd
  have cell:=old P hP
  obtain ⟨a,b,ne,eq⟩:=mem_marks.mp cell.2
  have cut:=witnessCut hn (show 1<=(L:ℤ) by omega) small height th.cap anchor
    cell.1.2.1 cell.1.2.2.2 eq
  have swapped:=(len_comm p b a).trans eq
  by_cases ea:mass p a< mass p i
  · exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_front.mpr
      ⟨ea,wide_reading cell eq⟩,eq⟩)
  by_cases eb:mass p b< mass p i
  · exact mem_union_left _ (mem_image.mpr ⟨(b,a),mem_front.mpr
      ⟨eb,wide_reading cell swapped⟩,swapped⟩)
  have ma:a∈later p i H:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
    fun h=>ea (mem_filter.mp h).2⟩
  have mb:b∈later p i H:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
    fun h=>eb (mem_filter.mp h).2⟩
  apply mem_union_right
  rcases lt_or_gt_of_ne ne with h|h
  · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,h⟩,eq⟩
  · exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨mb,ma⟩,h⟩,swapped⟩
theorem anchor_bound {S:Cells} (hp:Fin.revPerm*p*Fin.revPerm=p)
    (hn:8001<= n) (th:Threshold p H) (hl:1<=L) (small:14*(L:ℤ)<= side n)
    (height:2*side n*L<=H) (inner:below p H ⊆ A)
    (anchor:mass p i<=H) (old:∀ P∈S,oldDepth p i L P)
    (hd:H<=D) (span:side n*reach p i L<= mass p i+D) :
    let e:ℤ:=(A.filter (fun j=>mass p j< mass p i)).card
    4*side n*((S.image (anchorNorm p i)).card:ℤ) <=
      2*(2*side n+D)*e+2*((∑ j∈A,(mass p i-mass p j).toNat:ℕ):ℤ) +
      side n*((20-e)^2+(20-e)):=by
  have sub:below p (mass p i) ⊆ A:=fun _ h =>
    inner (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 anchor⟩)
  have ex:A.filter (fun j=>mass p j< mass p i)=below p (mass p i):=by
    ext j
    exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h=>mem_filter.mpr ⟨sub h,(mem_filter.mp h).2⟩⟩
  have pos:0<= side n:=by unfold side; omega
  have head:=front_bound hp pos (reach_lt hn th small anchor) span (anchor.trans hd) sub
  have tail:=late_bound hp th anchor
  have copy:((S.image (anchorNorm p i)).card:ℤ) <=
      (((front p i (reach p i L)).image (edgeNorm p)).card:ℤ) +
      (((ordered (later p i H)).image (edgeNorm p)).card:ℤ):=by
    exact_mod_cast (card_le_card (old_cover hn th hl small height anchor old)).trans
      (card_union_le _ _)
  dsimp only at tail ⊢
  rw [ex]
  nlinarith only [head,mul_le_mul_of_nonneg_left tail pos,
    mul_le_mul_of_nonneg_left copy pos]
theorem mark_bound {S:Fin n → Cells} (hp:Fin.revPerm*p*Fin.revPerm=p)
    (hn:8001<= n) (th:Threshold p H) (hl:1<=L) (small:14*(L:ℤ)<= side n)
    (height:2*side n*L<=H) (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (size:A.card=21) (old:∀ i∈A,∀ P∈S i,oldDepth p i L P)
    (high:224*side n<=H) (hd:H<=D)
    (span:∀ i∈A,side n*reach p i L<= mass p i+D) :
    side n*((∑ i∈A,((S i).image (anchorNorm p i)).card:ℕ):ℤ) <=
      1176*side n+55*H+105*D:=by
  have hi:∀ i∈A,mass p i<=H:=fun _ h=>(mem_filter.mp (outer h)).2
  exact old_total A (mass p) _ size (by unfold side; omega) (high.trans hd)
    (fun i _=>mass_nonneg p i) hi
    (fun i h=>anchor_bound hp hn th hl small height inner (hi i h) (old i h) hd (span i h))
theorem span_of_sq {i:Fin n} (lim:2*side n*L+(depth i+depth (p i))^2<=D) :
    side n*reach p i L<= mass p i+D:=by
  unfold reach mass weight
  nlinarith only [lim,mul_nonneg (depth_ok i).lo (depth_ok (p i)).lo]
theorem tariff_le (hl:59<=L) :
    3*tariff (L-10)<=9*((L+1)*(L+1-13)):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hl
  unfold tariff
  rw [show 59+d-10=49+d by omega,show 3*(49+d)-25=122+3*d by omega,
    show 59+d+1-13=47+d by omega]
  nlinarith
theorem four_witness (hn:2*L+2<= n) (hl:59<=L)
    (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (size:A.card=21) :
    ∃ S:Fin n → Cells,(∀ i∈A,∀ P∈S i,oldDepth p i L P) ∧
      3*tariff (L-10)<=∑ i∈A,(S i).card:=by
  classical
  let S (i:Fin n):=(square L).filter (fun P=>anchorNorm p i P∈marks p)
  have old (i:Fin n) (P:ℤ × ℤ) (hP:P∈S i):oldDepth p i L P:=by
    obtain ⟨inside,me⟩:=mem_filter.mp hP
    obtain ⟨x,y⟩:=mem_product.mp inside
    exact ⟨⟨(mem_Icc.mp x).1,(mem_Icc.mp x).2,(mem_Icc.mp y).1,(mem_Icc.mp y).2⟩,me⟩
  have cap (i:Fin n):Limit p i L (S i).card:=by
    intro T good
    exact card_le_card (fun P hP=>mem_filter.mpr ⟨old_square good hP,(good P hP).2⟩)
  exact ⟨S,fun i _=>old i,(tariff_le hl).trans
    (four_cost hn (by omega) hp best size (fun i _=>cap i))⟩
theorem incidence_needed {γ:Type*} [DecidableEq γ]
    (hs:2*L+2<= n) (hl:59<=L)
    (hp:Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (size:A.card=21)
    (k:ℕ) (g:Fin n → ℤ × ℤ → γ)
    (rule:∀ i∈A,∀ S:Cells,k*S.card<=2*k*(S.image (anchorNorm p i)).card +
      (coincident S (anchorNorm p i) (g i)).card) :
    ∃ S:Fin n → Cells,(∀ i∈A,∀ P∈S i,oldDepth p i L P) ∧
      k*(3*tariff (L-10)) <=
        2*k*(∑ i∈A,((S i).image (anchorNorm p i)).card) +
          ∑ i∈A,(coincident (square L) (anchorNorm p i) (g i)).card:=by
  obtain ⟨S,old,many⟩:=four_witness hs hl hp best size
  refine ⟨S,old,?_⟩
  rw [mul_sum,←sum_add_distrib]
  apply (Nat.mul_le_mul_left k many).trans
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  exact (rule i hi (S i)).trans (Nat.add_le_add_left
    (card_le_card (coincident_mono (old_square (old i hi)) _ _)) _)
end RookProof.Corner.Turn
namespace RookProof.Corner
theorem middle_polynomial (h:ℤ) (lo:113<= h) (hi:h<=288) :
    4900000000*(9408+2560*h)+2572500000*h^2 +
      18816000*h^3+4410*h^5 <
    4900000000*(4*((h-11)*(9*h-174))):=by
  let q:=2977542330+584429370*h+1768410*h^2+4410*h^3
  have z:0<= h:=by omega
  have p:0<= q:=by dsimp only [q]; positivity
  have e:=mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) p
  have s:0<68408321157120+69125057050*(288-h):=by omega
  dsimp only [q] at e
  linarith only [e,s]
theorem middle_contradiction {N H D h Y Z:ℤ} (hn:8000<=N)
    (lo:113<= h) (hi:h<=288)
    (height:H<=2*N*h) (error:D<=2*N*h+5*h^2)
    (old:2*N*Y<=2352*N+110*H+210*D)
    (collisions:4900000000*Z<=18816000*h^3+4410*h^5)
    (cost:4*((h-11)*(9*h-174))<=8*Y+Z):False:=by
  have yp:2*N*Y<=2352*N+640*N*h+1050*h^2:=by
    linarith only [old,height,error]
  have cut:8000*(2*Y-2352-640*h)<=1050*h^2:=by
    rcases le_total (2*Y-2352-640*h) 0 with le|ge
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) le)
        (by positivity)
    have e:=mul_le_mul_of_nonneg_right hn ge
    linarith only [e,yp]
  linarith only [cut,collisions,cost,middle_polynomial h lo hi]
theorem cubic_lower {H x:ℤ} (pos:0<H) (low:27*H<=100*x)
    (high:2*x<=H):36*H^3<=25*(31*H-40*x)*x^2:=by
  have mono {a b c:ℤ} (ha:0<= a) (hab:a<= b) (h:2*b<= c) :
      (31*c-40*a)*a^2<=(31*c-40*b)*b^2:=by
    have hb:=ha.trans hab
    have f:0<=31*c*(a+b)-40*(a^2+a*b+b^2):=by
      nlinarith only [mul_nonneg ha (show 0<= c-2*a by omega),
        mul_nonneg hb (show 0<= c-2*b by omega),sq_nonneg (a-b),
        mul_nonneg (show 0<= c by omega) (add_nonneg ha hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr hab) f]
  have h:=mono (a:=27*H) (b:=100*x) (c:=100*H) (by omega) low (by omega)
  linarith only [h,show 0<=H^3 by positivity]
theorem long_square {H L N:ℤ} (hn:8000<=N) (pos:0<H)
    (cap:4*H<=N*(N+40)) (lin:2*N*L<=H) (quad:N*L^2<=144*H) :
    80*H^2<=(31*H-40*N*L)*N^2:=by
  rcases le_total (100*(N*L)) (27*H) with h|h
  · have a:80*H<=20*N^2+800*N:=by linarith only [cap]
    have b:400*H<=101*N^2:=by
      nlinarith only [a,mul_nonneg (show 0<=N by omega) (show 0<=N-4000 by omega)]
    linarith only [mul_le_mul_of_nonneg_right b pos.le,
      mul_le_mul_of_nonneg_right h (sq_nonneg N)]
  have g:=cubic_lower pos h (by linarith only [lin])
  have lt:0<25*(N*L)^2:=by
    have:0<N*L:=by omega
    positivity
  apply le_of_mul_le_mul_left _ lt
  have a:=mul_le_mul_of_nonneg_left quad (show 0<=N*H^2 by positivity)
  have b:=mul_nonneg (show 0<=N-8000 by omega) (show 0<=N*H^3 by positivity)
  have c:=mul_le_mul_of_nonneg_left g (sq_nonneg N)
  linarith only [a,b,c]
theorem long_error {H L N s:ℤ} (hn:8000<=N) (pos:0<H)
    (cap:4*H<=N*(N+40)) (lin:2*N*L<=H) (quad:N*L^2<=144*H)
    (ds:0<= s) (sz:N*s<=2*H):20*(s^2+2*N*L)<=31*H:=by
  have h:=long_square hn pos cap lin quad
  have sl:=pow_le_pow_left₀ (show 0<=N*s by positivity) sz 2
  apply le_of_mul_le_mul_left _ (show 0<N^2 by positivity)
  linarith only [h,sl]
theorem large_contradiction {N H D h Y Z:ℤ} (hn:8000<=N)
    (lo:289<= h) (height:576*N<=H) (scale:144*H<=N*h^2)
    (error:20*D<=31*H)
    (old:N*Y<=1176*N+55*H+105*D)
    (collisions:1000*Z<=21*1390*h^2)
    (cost:6*((h-11)*(9*h-174))<=12*Y+Z):False:=by
  have bound:1000*Y<=1533*h^2:=by
    apply le_of_mul_le_mul_left _ (show 0<N by omega)
    linarith only [old,error,scale,height,hn]
  have need:8064*h^2<=1000*((h-11)*(9*h-174)):=by
    nlinarith only [sq_nonneg (h-289),lo]
  linarith only [bound,collisions,cost,need,show 0< h^2 by positivity]
theorem middle_error {H N s h:ℤ} (hn:8000<=N) (hs:0<= s) (hr:2*s<=N+40)
    (cap:s*(N-s)<=H) (ht:H<=576*N) (bound:H<=2*N*h) :
    5*s<=11*h∧s^2<=5*h^2:=by
  have step:11*s<=N:=by
    by_contra! e
    have p:=mul_nonneg (show 0<=11*s-N by omega) (show 0<=10*N-11*s by omega)
    have a:=mul_pos (show 0<N by omega) (show 0<10*N-121*576 by omega)
    linarith only [p,a,ht,cap]
  have t:10*N*s<=11*H:=by
    linarith only [mul_nonneg hs (sub_nonneg.mpr step),cap]
  have b:5*s<=11*h:=by
    apply le_of_mul_le_mul_left _ (show 0<N by omega)
    linarith only [t,bound]
  refine ⟨b,?_⟩
  nlinarith only [sq_nonneg h,pow_le_pow_left₀ (show 0<=5*s by omega) b 2]
theorem mid_scale {H N:ℤ} (hn:8000<=N) (low:224*N<=H) (hi:H<576*N) :
    ∃ L:ℕ,112<=L∧L<=287∧14*(L:ℤ)<=N ∧
      2*N*L<=H∧H<=2*N*((L:ℤ)+1):=by
  have h:0<2*N:=by omega
  have p:112<=H / (2*N):=(Int.le_ediv_iff_mul_le h).mpr (by omega)
  have r:H / (2*N)<288:=(Int.ediv_lt_iff_lt_mul h).mpr (by omega)
  refine ⟨(H/(2*N)).toNat,by omega,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  constructor
  · rw [mul_comm]
    exact Int.ediv_mul_le _ h.ne'
  · rw [mul_comm]
    exact (Int.lt_ediv_add_one_mul_self H h).le
theorem high_scale {H N:ℤ} (hn:8000<=N) (low:576*N<=H)
    (cap:4*H<=N*(N+40)) :
    ∃ L:ℕ,288<=L∧14*(L:ℤ)<=N∧2*N*L<=H ∧
      N*(L:ℤ)^2<=144*H∧144*H<=N*((L:ℤ)+1)^2:=by
  let x:=144*H / N
  have n:0<N:=by omega
  have le:(288:ℤ)^2<= x:=(Int.le_ediv_iff_mul_le n).mpr (by linarith only [low])
  let L:=x.toNat.sqrt
  have hL:288<=L:=Nat.le_sqrt.mpr (by omega)
  have quad:N*(L:ℤ)^2<=144*H:=by
    rw [mul_comm]
    apply (Int.le_ediv_iff_mul_le n).mp
    have e:L^2<= x.toNat:=Nat.sqrt_le' _
    have g:(L:ℤ)^2<=(x.toNat:ℤ):=by exact_mod_cast e
    rwa [Int.toNat_of_nonneg (by omega)] at g
  have upper:144*H<N*((L:ℤ)+1)^2:=by
    rw [mul_comm N]
    apply (Int.ediv_lt_iff_lt_mul n).mp
    have e:x.toNat<(L+1)^2:=by rw [sq]; exact Nat.lt_succ_sqrt _
    have g:(x.toNat:ℤ)<((L:ℤ)+1)^2:=by exact_mod_cast e
    rwa [Int.toNat_of_nonneg (by omega)] at g
  refine ⟨L,hL,?_,?_,quad,upper.le⟩
  · have rough:(L:ℤ)^2<=36*(N+40):=by
      apply le_of_mul_le_mul_left _ n
      linarith only [quad,cap]
    have u:(14*(L:ℤ))^2<=N^2:=by nlinarith only [rough,hn,sq_nonneg (N-8000)]
    nlinarith only [u,n]
  · have a:=mul_nonneg (show 0<=N*(L:ℤ) by positivity) (show 0<=(L:ℤ)-288 by omega)
    linarith only [a,quad]
end RookProof.Corner
namespace RookProof.Corner
open Finset
theorem series1 (a c:ℤ) (L:ℕ) :
    6*(∑ m∈Icc 1 L,(m:ℤ)*(a-c*(m:ℤ))) =
      ((L:ℤ)+1)*L*(3*a-c*(2*L+1)):=by
  induction L with
  | zero=>simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega:1<=L+1),mul_add,ih]
    push_cast
    ring
theorem series3 (a c:ℤ) (L:ℕ) :
    60*(∑ m∈Icc 1 L,(m:ℤ)*(a-c*(m:ℤ))^3) =
      ((L:ℤ)+1)*L*(30*a^3-30*a^2*c*(2*L+1)+45*a*c^2*L*(L+1)-
        2*c^3*(2*L+1)*(3*L^2+3*L-1)):=by
  induction L with
  | zero=>simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega:1<=L+1),mul_add,ih]
    push_cast
    ring
def envelope (L:ℕ) (a c:ℤ) (m:ℕ):=a*((L:ℤ)+1)-c*m
theorem diagonal_sums (L:ℕ) :
    let h:ℤ:=L+1
    (6*(∑ m∈Icc 1 L,(m:ℤ)*envelope L 1 1 m)<= h^3) ∧
    (20*(∑ m∈Icc 1 L,(m:ℤ)*(envelope L 1 1 m)^3)<= h^5):=by
  dsimp only [envelope]
  have f:=series1 (1*((L:ℤ)+1)) 1 L
  have g:=series3 (1*((L:ℤ)+1)) 1 L
  constructor
  · linarith only [f,show (0:ℤ)<=L by positivity]
  · linarith only [g,show (0:ℤ)<=L by positivity,show (0:ℤ)<=(L:ℤ)^2 by positivity,
        show (0:ℤ)<=(L:ℤ)^3 by positivity]
theorem shifted_sums (L:ℕ) :
    let h:ℤ:=L+1
    (5*(∑ m∈Icc 1 L,(m:ℤ)*envelope L 16 5 m)<=32*h^3) ∧
    ((∑ m∈Icc 1 L,(m:ℤ)*(envelope L 16 5 m)^3)<=1050*h^5):=by
  dsimp only [envelope]
  have f:=series1 (16*((L:ℤ)+1)) 5 L
  have g:=series3 (16*((L:ℤ)+1)) 5 L
  have a:0<=(L:ℤ):=Int.natCast_nonneg _
  have b:0<=(L:ℤ)^2:=pow_nonneg a _
  have c:0<=(L:ℤ)^3:=pow_nonneg a _
  have d:0<=(L:ℤ)^4:=pow_nonneg a _
  have e:0<=(L:ℤ)^5:=pow_nonneg a _
  constructor
  · linarith only [f,a,b,c]
  · linarith only [g,a,b,c,d,e]
def spread (L:ℕ) (u v:ℤ) (m:ℕ):=max ((L:ℤ)-m+v-u) 0
def moment (b r:ℤ):=r*(4*b+r^2)
def estimate (L:ℕ) (u v b:ℤ) :=
  ∑ m∈Icc 1 L,(m:ℤ)*(moment b (spread L u v m)+moment b (spread L v u m))
theorem dominate {b p q x:ℤ} (hb:0<= b) (hp:0<= p) (hq:0<= q)
    (le:5*(p+q)<= x) :
    125*(moment b p+moment b q)<=100*b*x+x^3:=by
  have pow:=pow_le_pow_left₀ (by omega:0<=5*(p+q)) le 3
  have c:0<= p*q*(p+q):=by positivity
  unfold moment
  linarith only [pow,c,mul_le_mul_of_nonneg_left le hb]
theorem shifted_bound (L:ℕ) {u v:ℤ} (hu:0<= u) (hv:0<= v)
    (span:5*(u+v)<=11*((L:ℤ)+1)) :
    let h:ℤ:=L+1
    125*estimate L u v 7000<=4480000*h^3+1050*h^5:=by
  have t:125*estimate L u v 7000 <=
      700000*(∑ m∈Icc 1 L,(m:ℤ)*envelope L 16 5 m) +
      ∑ m∈Icc 1 L,(m:ℤ)*(envelope L 16 5 m)^3:=by
    rw [estimate,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    have hi:=(mem_Icc.mp hm).2
    have b:5*(spread L u v m+spread L v u m)<= envelope L 16 5 m:=by
      unfold spread envelope
      omega
    have a:=dominate (p:=spread L u v m) (q:=spread L v u m) (b:=7000) (by norm_num) (le_max_right _ _) (le_max_right _ _) b
    linarith only [mul_le_mul_of_nonneg_left a (show (0:ℤ)<= m by positivity)]
  obtain ⟨a,b⟩:=shifted_sums L
  dsimp only
  linarith only [a,b,t]
theorem diagonal_bound (L:ℕ) {b:ℤ} (hb:0<= b) :
    let h:ℤ:=L+1
    60*(∑ m∈Icc 1 L,(m:ℤ)*((L:ℤ)-m)*(4*b+((L:ℤ)-m)^2)) <=
      40*b*h^3+3*h^5:=by
  have t:(∑ m∈Icc 1 L,(m:ℤ)*((L:ℤ)-m)*(4*b+((L:ℤ)-m)^2)) <=
      4*b*(∑ m∈Icc 1 L,(m:ℤ)*envelope L 1 1 m) +
      ∑ m∈Icc 1 L,(m:ℤ)*(envelope L 1 1 m)^3:=by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    have hi:=(mem_Icc.mp hm).2
    have a:(L:ℤ)-m<= envelope L 1 1 m:=by unfold envelope; omega
    have c:=pow_le_pow_left₀ (show (0:ℤ)<=(L:ℤ)-m by omega) a 3
    have z:(0:ℤ)<= m:=Int.natCast_nonneg _
    linarith only [mul_le_mul_of_nonneg_left c z,
      mul_le_mul_of_nonneg_left a (mul_nonneg hb z)]
  obtain ⟨a,c⟩:=diagonal_sums L
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left a hb,c,t]
theorem energy_constant {b h Z:ℤ} (low:3456<= b) (pos:0<= h)
    (scale:h^2<=85*b)
    (bound:120*b^2*Z<=120*b^2*h^2+40*b*h^3+3*h^5) :
    1000*Z<=1390*h^2:=by
  have pb:0< b:=by omega
  have k:1000*h<=157*b:=by
    have g:=mul_le_mul_of_nonneg_left low pb.le
    have f:(1000*h)^2<=(157*b)^2:=by linarith only [scale,g,pb]
    nlinarith only [f,pb,pos]
  apply le_of_mul_le_mul_left _ (show 0< b^2 by positivity)
  have m:=mul_le_mul_of_nonneg_right k (show 0<= b*h^2 by positivity)
  have t:=mul_le_mul_of_nonneg_right scale (show 0<= h^3 by positivity)
  linarith only [t,m,bound,mul_nonneg (sq_nonneg b) (sq_nonneg h)]
theorem energy_scale {L:ℕ} {N H:ℤ} (hn:8000<=N) (lo:288<=L)
    (cap:4*H<=N*(N+40)) (quad:N*(L:ℤ)^2<=144*H) :
    ∃ b:ℤ,3456<= b∧2*(b+L)<=N∧((L:ℤ)+1)^2<=85*b:=by
  have rough:(L:ℤ)^2<=36*(N+40):=by
    apply le_of_mul_le_mul_left _ (show 0<N by omega)
    linarith only [quad,cap]
  have small:1000*(L:ℤ)<=68*N:=by
    have f:(1000*(L:ℤ))^2<=(68*N)^2:=by
      linarith only [rough,hn,sq_nonneg (N-8000)]
    nlinarith only [f,hn]
  refine ⟨N/2-L,by omega,by omega,?_⟩
  have p:288*((L:ℤ)+1)<=289*L:=by omega
  have f:=pow_le_pow_left₀ (show 0<=288*((L:ℤ)+1) by omega) p 2
  have g:1000*(N/2-(L:ℤ)) ≥ 432*N-500:=by omega
  linarith only [rough,f,g,hn]
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H D:ℤ} {L:ℕ} {i:Fin n}
def spanCost (p:Equiv.Perm (Fin n)) (i:Fin n) (L:ℕ) :=
  2*side n*L+(depth i+depth (p i))^2
theorem mass_nonneg (p:Equiv.Perm (Fin n)) (i:Fin n):0<= mass p i:=by
  obtain ⟨a,b⟩:=depth_ok i
  obtain ⟨c,d⟩:=depth_ok (p i)
  unfold mass weight
  exact add_nonneg (mul_nonneg a (by omega)) (mul_nonneg c (by omega))
theorem mass_mirror (hp:p⁻¹=p) (i:Fin n):mass p (p i)=mass p i:=by
  simp only [mass,weight,(diagonal hp).twice]
  exact add_comm _ _
theorem mass_top (p:Equiv.Perm (Fin n)) (i:Fin n) :
    mass p i<= side n*(depth i+depth (p i)):=by
  unfold mass weight
  nlinarith only [sq_nonneg (depth i),sq_nonneg (depth (p i))]
theorem mass_span (p:Equiv.Perm (Fin n)) (i:Fin n) (L:ℕ) :
    side n*(depth i+depth (p i)+2*L)<= mass p i+spanCost p i L:=by
  unfold mass weight spanCost
  nlinarith only [mul_nonneg (depth_ok i).lo (depth_ok (p i)).lo]
theorem longest_rows (hp:p⁻¹=p) {w:ℤ} (old:w∈marks p) :
    ∃ a b:Fin n,len p a b=w ∧ |(p a:ℤ)-p b| <= |(a:ℤ)-b| := by
  obtain ⟨a,b,_,eq⟩:=mem_marks.mp old
  rcases le_total |(p a:ℤ)-p b| |(a:ℤ)-b| with h|h
  · exact ⟨a,b,eq,h⟩
  · exact ⟨p a,p b,((diagonal hp).same a b).trans eq,by rwa [(diagonal hp).twice,
      (diagonal hp).twice]⟩
theorem longest_sum {a b:Fin n} {x y:ℤ} (he:len p a b=x^2+y^2)
    (wide : |(p a:ℤ)-p b| <= |(a:ℤ)-b|):x+y<=2 * |(a:ℤ)-b| := by
  have sq:=pow_le_pow_left₀ (abs_nonneg _) wide 2
  rw [sq_abs] at sq
  unfold len at he
  by_contra! lt
  have pos:=abs_nonneg ((a:ℤ)-b)
  nlinarith only [sq,he,sq_nonneg (x-y),sq_abs ((a:ℤ)-b),
    mul_pos (show 0< x+y-2*|(a:ℤ)-b| by omega)
      (show 0< x+y+2*|(a:ℤ)-b| by omega)]
def partners (n:ℕ) (R:ℤ) (a:Fin n) :=
  univ.filter (fun b:Fin n=>side n<2 * |(a:ℤ)-b| ∧
    2*side n*(side n - |(a:ℤ)-b|)<=R)
theorem old_long {P:ℤ × ℤ} (hn:8001<= n) (hl:1<=L)
    (small:14*(L:ℤ)<= side n) (height:2*side n*L<=H)
    (th:Threshold p H) (hp:p⁻¹=p) (anchor:mass p i<=H)
    (span:spanCost p i L<=D) (old:oldDepth p i L P) :
    ∃ a b:Fin n,len p a b=anchorNorm p i P ∧
      mass p a+mass p b< mass p i+H∧b∈partners n (mass p i+D) a:=by
  obtain ⟨⟨_,hx,_,hy⟩,mark⟩:=old
  obtain ⟨a,b,eq,wide⟩:=longest_rows hp mark
  have cut:=witnessCut hn (by omega) small height th.cap anchor hx hy eq
  have n8:8000<= side n:=by unfold side; omega
  have pos:0< side n:=by omega
  have dist:=longest_sum eq wide
  have lim:=depthSum pos (depth_ok i) (depth_ok (p i))
    (le_trans (mul_le_mul_of_nonneg_left anchor (by norm_num:(0:ℤ)<=4)) th.cap)
  refine ⟨a,b,eq,cut,mem_filter.mpr ⟨mem_univ _,by omega,?_⟩⟩
  have le:2*(side n - |(a:ℤ)-b|)<= depth i+depth (p i)+2*L:=by omega
  nlinarith only [mul_le_mul_of_nonneg_left le pos.le,mass_span p i L,span]
theorem partners_swap {R:ℤ} {a b:Fin n} (h:b∈partners n R a) :
    a∈partners n R b:=by
  apply mem_filter.mpr
  rw [abs_sub_comm]
  exact ⟨mem_univ _,(mem_filter.mp h).2⟩
theorem partners_cross {R:ℤ} {a b:Fin n} (h:b∈partners n R a) :
    wing a≠wing b:=by
  have far:=(mem_filter.mp h).2.1
  have:=a.isLt
  have:=b.isLt
  unfold wing
  unfold side at *
  rcases le_total (a:ℤ) b with hab|hab
  · rw [abs_of_nonpos (by omega:(a:ℤ)-b<=0)] at far
    rw [decide_eq_true (by omega),decide_eq_false (by omega)]
    decide
  · rw [abs_of_nonneg (by omega:0<=(a:ℤ)-b)] at far
    rw [decide_eq_false (by omega),decide_eq_true (by omega)]
    decide
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {R:ℤ}
theorem partners_depth {a b:Fin n} (h:b∈partners n R a) :
    2*side n*(depth a+depth b)<=R:=by
  have low:=(mem_filter.mp h).2.2
  have ne:=partners_cross h
  cases x:wing a <;> cases y:wing b
  · exact (ne (x.trans y.symm)).elim
  · rw [depth_right x,depth_left y]
    simp only [wing,decide_eq_false_iff_not] at x
    simp only [wing,decide_eq_true_eq] at y
    rw [abs_of_nonneg (show 0<=(a:ℤ)-b by omega)] at low
    convert low using 1
    ring
  · rw [depth_left x,depth_right y]
    simp only [wing,decide_eq_true_eq] at x
    simp only [wing,decide_eq_false_iff_not] at y
    rw [abs_of_nonpos (show (a:ℤ)-b<=0 by omega)] at low
    convert low using 1
    ring
  · exact (ne (x.trans y.symm)).elim
theorem partners_bound (hn:0< side n) (a:Fin n)
    (ne:(partners n R a).Nonempty) :
    2*side n*((partners n R a).card:ℤ)<=2*side n+R-2*side n*depth a:=by
  obtain ⟨b,hb,maxd⟩:=exists_max_image _ depth ne
  have inj:Set.InjOn depth (partners n R a:Set (Fin n)):=by
    intro c hc d hd eq
    apply depth_inj _ eq
    have x:=partners_cross hc
    have y:=partners_cross hd
    cases e:wing a <;> cases g:wing c <;> cases k:wing d <;>
      simp_all only [not_true_eq_false,ne_eq,Bool.false_eq_true,Bool.true_eq_false]
  have sub:(partners n R a).image depth ⊆ Icc (0:ℤ) (depth b):=by
    intro z hz
    obtain ⟨c,hc,rfl⟩:=mem_image.mp hz
    exact mem_Icc.mpr ⟨(depth_ok c).lo,maxd c hc⟩
  have le:=card_le_card sub
  rw [card_image_iff.mpr inj,Int.card_Icc] at le
  have le':((partners n R a).card:ℤ)<= depth b+1:=by
    have:=(depth_ok b).lo
    omega
  nlinarith only [partners_depth hb,
    mul_le_mul_of_nonneg_left le' hn.le]
theorem partners_pair (hn:0< side n) (p:Equiv.Perm (Fin n)) (a:Fin n)
    (cap:2*mass p a<=R) :
    2*side n*((partners n R a).card:ℤ)+2*side n*((partners n R (p a)).card:ℤ)
      <= 2*(2*side n+R-mass p a):=by
  have one (j:Fin n) :
      2*side n*((partners n R j).card:ℤ)<=2*side n+R-2*side n*depth j ∨
      2*side n*((partners n R j).card:ℤ)=0:=by
    by_cases h:(partners n R j).Nonempty
    · exact .inl (partners_bound hn j h)
    · exact .inr (by rw [not_nonempty_iff_eq_empty.mp h]; simp)
  have pa:=mul_nonneg hn.le (depth_ok a).lo
  have pb:=mul_nonneg hn.le (depth_ok (p a)).lo
  have ma:=mass_nonneg p a
  rcases one a with a'|a' <;> rcases one (p a) with b'|b' <;>
    nlinarith only [a',b',hn,pa,pb,ma,cap,mass_top p a]
theorem early_partner_sum (hn:0< side n) (hp:p⁻¹=p)
    (i:Fin n) (cap:2*mass p i<=R) :
    2*side n*(∑ j∈below p (mass p i),((partners n R j).card:ℤ)) <=
      ∑ j∈below p (mass p i),(2*side n+R-mass p j):=by
  let E:=below p (mass p i)
  have eq:E.image p=E:=by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,by rw [mass_mirror hp]; exact (mem_filter.mp hk).2⟩
    · intro hj
      exact mem_image.mpr ⟨p j,mem_filter.mpr ⟨mem_univ _,by
        rw [mass_mirror hp]; exact (mem_filter.mp hj).2⟩,(diagonal hp).twice j⟩
  have symm:(∑ j∈E,((partners n R (p j)).card:ℤ)) =
      ∑ j∈E,((partners n R j).card:ℤ):=by
    calc
      _=∑ j∈E.image p,((partners n R j).card:ℤ) :=
        (sum_image p.injective.injOn).symm
      _=_:=by rw [eq]
  have all:=sum_le_sum (s:=E) (fun j hj=>partners_pair hn p j (R:=R)
    (by have:=(mem_filter.mp hj).2; omega))
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,symm] at all
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2 by norm_num)
  rw [two_mul]
  exact all
end RookProof.Corner
namespace RookProof.Corner
open Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {i:Fin n} {L:ℕ} {R D H:ℤ}
def earlyMarks (p:Equiv.Perm (Fin n)) (i:Fin n) (R:ℤ) :=
  (below p (mass p i)).biUnion (fun j=>(partners n R j).image (len p j))
def later (p:Equiv.Perm (Fin n)) (i:Fin n) (H:ℤ) :=
  below p H \ below p (mass p i)
def across (M:Finset (Fin n)) :=
  M.filter (fun j=>wing j=true) ×ˢ M.filter (fun j=>wing j≠true)
def lateMarks (p:Equiv.Perm (Fin n)) (i:Fin n) (H:ℤ) :=
  (across (later p i H)).image (fun z=>len p z.1 z.2)
theorem early_marks_card (hn:0< side n) (hp:p⁻¹=p) (cap:2*mass p i<=R) :
    2*side n*((earlyMarks p i R).card:ℤ) <=
      ∑ j∈below p (mass p i),(2*side n+R-mass p j):=by
  have le:(earlyMarks p i R).card<=∑ j∈below p (mass p i),(partners n R j).card:=by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun _ _=>card_image_le)
  have le':((earlyMarks p i R).card:ℤ) <=
      ∑ j∈below p (mass p i),((partners n R j).card:ℤ):=by exact_mod_cast le
  exact (mul_le_mul_of_nonneg_left le' (by omega)).trans (early_partner_sum hn hp i cap)
theorem across_card (M:Finset (Fin n)) :
    4*(across M).card<=M.card^2:=by
  let X:=M.filter (fun j=>wing j=true)
  let Y:=M.filter (fun j=>wing j≠true)
  have eq:X.card+Y.card=M.card:=card_filter_add_card_filter_not (s:=M) (fun j=>wing j=true)
  change 4*(X ×ˢ Y).card<=M.card^2
  rw [card_product,←eq]
  zify
  nlinarith only [sq_nonneg ((X.card:ℤ)-Y.card)]
theorem late_marks_card (th:Threshold p H) (anchor:mass p i<=H) :
    4*((lateMarks p i H).card:ℤ)<=(20-((below p (mass p i)).card:ℤ))^2:=by
  have sub:below p (mass p i) ⊆ below p H:=fun _ hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 anchor⟩
  have eq:(later p i H).card+(below p (mass p i)).card=(below p H).card :=
    card_sdiff_add_card_eq_card sub
  have le:4*(lateMarks p i H).card<=(later p i H).card^2 :=
    (Nat.mul_le_mul_left 4 card_image_le).trans (across_card _)
  zify at le
  have few:=th.few
  exact le.trans (pow_le_pow_left₀ (by omega) (by omega) 2)
theorem assign_mark (p:Equiv.Perm (Fin n)) {a b:Fin n}
    (short:mass p a+mass p b< mass p i+H)
    (partner:b∈partners n R a) :
    len p a b∈earlyMarks p i R ∪ lateMarks p i H:=by
  by_cases ha:mass p a< mass p i
  · exact mem_union_left _ (mem_biUnion.mpr
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,mem_image_of_mem _ partner⟩)
  by_cases hb:mass p b< mass p i
  · rw [len_comm]
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩,mem_image_of_mem _ (partners_swap partner)⟩)
  have ma:a∈later p i H:=mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,fun h=>ha (mem_filter.mp h).2⟩
  have mb:b∈later p i H:=mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,fun h=>hb (mem_filter.mp h).2⟩
  have ne:=partners_cross partner
  apply mem_union_right
  by_cases wa:wing a=true
  · have wb:wing b≠true:=fun h=>ne (wa.trans h.symm)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨ma,wa⟩,mem_filter.mpr ⟨mb,wb⟩⟩,rfl⟩
  · have wb:wing b=true:=by
      cases h:wing b
      · cases h':wing a
        · exact (ne (h'.trans h.symm)).elim
        · exact (wa h').elim
      · rfl
    exact mem_image.mpr ⟨(b,a),mem_product.mpr
      ⟨mem_filter.mpr ⟨mb,wb⟩,mem_filter.mpr ⟨ma,wa⟩⟩,len_comm _ _ _⟩
theorem old_labels_at {S:Cells} (hn:8001<= n) (hl:1<=L)
    (small:14*(L:ℤ)<= side n) (height:2*side n*L<=H)
    (th:Threshold p H) (hp:p⁻¹=p) (anchor:mass p i<=H)
    (dom:H<=D) (span:spanCost p i L<=D) (old:∀ P∈S,oldDepth p i L P) :
    4*side n*((S.image (anchorNorm p i)).card:ℤ) <=
      2*(∑ j∈below p (mass p i),(2*side n+(mass p i+D)-mass p j)) +
        side n*(20-((below p (mass p i)).card:ℤ))^2:=by
  let E:=earlyMarks p i (mass p i+D)
  let F:=lateMarks p i H
  have sub:S.image (anchorNorm p i) ⊆ E ∪ F:=by
    intro w hw
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hw
    obtain ⟨a,b,eq,cut,partner⟩:=old_long hn hl small height th hp anchor span (old P hP)
    rw [←eq]
    exact assign_mark p cut partner
  have count:=(card_le_card sub).trans (card_union_le _ _)
  zify at count
  have pos:0< side n:=by unfold side; omega
  have ec:=early_marks_card (R:=mass p i+D) (i:=i) pos hp (by omega)
  have fc:=late_marks_card th anchor
  unfold E F at count
  nlinarith only [ec,mul_le_mul_of_nonneg_left fc pos.le,
    mul_le_mul_of_nonneg_left count pos.le]
end RookProof.Corner
namespace RookProof.Corner
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {i:Fin n} {L:ℕ} {D H:ℤ}
    {A:Finset (Fin n)} {S:Fin n → Cells}
theorem early_filter (anchor:mass p i<=H) (inner:below p H ⊆ A) :
    A.filter (fun j=>mass p j< mass p i)=below p (mass p i):=by
  ext j
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro h
    have lt:=(mem_filter.mp h).2
    exact mem_filter.mpr ⟨inner (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le lt anchor⟩),lt⟩
theorem early_expression (D:ℤ) (anchor:mass p i<=H) (inner:below p H ⊆ A) :
    (∑ j∈below p (mass p i),(2*side n+(mass p i+D)-mass p j)) =
      (2*side n+D)*((below p (mass p i)).card:ℤ) +
        ((∑ j∈A,(mass p i-mass p j).toNat:ℕ):ℤ):=by
  let E:=below p (mass p i)
  have sub:E ⊆ A:=by
    unfold E
    rw [←early_filter anchor inner]
    exact filter_subset _ _
  have gap:(∑ j∈E,(mass p i-mass p j).toNat) =
      ∑ j∈A,(mass p i-mass p j).toNat:=by
    refine sum_subset sub ?_
    intro j _ h
    have notLt:¬ mass p j< mass p i:=fun e=>h (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  have split:(∑ j∈E,(2*side n+(mass p i+D)-mass p j)) =
      ∑ j∈E,((2*side n+D)+((mass p i-mass p j).toNat:ℤ)):=by
    refine sum_congr rfl ?_
    intro j hj
    have lt:=(mem_filter.mp hj).2
    omega
  rw [←gap,split,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (E.card:ℤ),Nat.cast_sum]
theorem old_marks_six (hn:8001<= n) (hl:1<=L)
    (small:14*(L:ℤ)<= side n) (height:2*side n*L<=H)
    (th:Threshold p H) (hp:p⁻¹=p)
    (size:A.card=21) (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (low:224*side n<=H) (dom:H<=D)
    (span:∀ i∈A,spanCost p i L<=D)
    (old:∀ i∈A,∀ P∈S i,oldDepth p i L P) :
    side n*((∑ i∈A,((S i).image (anchorNorm p i)).card:ℕ):ℤ) <=
      1176*side n+55*H+105*D:=by
  have pos:0<= side n:=by unfold side; omega
  have high (i:Fin n) (hi:i∈A):mass p i<=H:=(mem_filter.mp (outer hi)).2
  refine old_total A (mass p) (fun i=>((S i).image (anchorNorm p i)).card)
    size pos (low.trans dom) (fun _ _=>mass_nonneg _ _) high ?_
  intro i hi
  have anchor:=high i hi
  have single:=old_labels_at hn hl small height th hp anchor dom (span i hi) (old i hi)
  rw [early_expression D anchor inner] at single
  have sub:below p (mass p i) ⊆ below p H:=fun j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 anchor⟩
  have le:=(card_le_card sub).trans th.few
  have bonus:=mul_nonneg pos (show 0<=20-((below p (mass p i)).card:ℤ) by omega)
  dsimp only
  rw [early_filter anchor inner]
  linarith only [single,bonus]
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {L:ℕ} {H D:ℤ} {A:Finset (Fin n)}
noncomputable def unequalPairs (N u v:ℤ) (L:ℕ):ℤ :=
  (coincident (square L) (normAt N u v) (Total N u v)).card
noncomputable def equalPairs (N u v:ℤ) (L:ℕ):ℤ :=
  (coincident (square L) (normAt N u v) id).card
theorem cost_cast (hl:59<=L) :
    ((3*tariff (L-10):ℕ):ℤ)=((L:ℤ)+1-11)*(9*((L:ℤ)+1)-174):=by
  unfold tariff
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:25<=3*(L-10)),
    Nat.cast_mul,Nat.cast_sub (by omega:10<=L)]
  norm_num
  ring
theorem incidence_old {γ:Type*} [DecidableEq γ]
    (hn:8001<= n) (hl:59<=L) (small:14*(L:ℤ)<= side n)
    (hp:p⁻¹=p∨Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (size:A.card=21)
    (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (low:224*side n<=H) (dom:H<=D)
    (span:∀ i∈A,spanCost p i L<=D)
    (k:ℕ) (g:Fin n → ℤ × ℤ → γ)
    (rule:∀ i∈A,∀ S:Cells,k*S.card<=2*k*(S.image (anchorNorm p i)).card +
      (coincident S (anchorNorm p i) (g i)).card) :
    ∃ Y:ℤ,side n*Y<=1176*side n+55*H+105*D ∧
      (k:ℤ)*(((L:ℤ)+1-11)*(9*((L:ℤ)+1)-174))<=2*k*Y +
        ∑ i∈A,((coincident (square L) (anchorNorm p i) (g i)).card:ℤ):=by
  have fits:2*L+2<= n:=by unfold side at small; omega
  rcases hp with diag|turn
  · obtain ⟨S,old,cost⟩:=incidence_needed hn fits hl diag best th height inner size k g rule
    have bound:=old_marks_six hn (by omega) small height th diag size inner outer low dom span old
    refine ⟨_,bound,?_⟩
    rw [←cost_cast hl]
    exact_mod_cast cost
  · obtain ⟨S,old,cost⟩:=Turn.incidence_needed fits hl turn best size k g rule
    have bound:=Turn.mark_bound turn hn th (by omega) small height inner outer size old low dom
      (fun i hi=>Turn.span_of_sq (span i hi))
    refine ⟨_,bound,?_⟩
    rw [←cost_cast hl]
    exact_mod_cast cost
theorem incidence_middle
    (hn:8001<= n) (hl:59<=L) (small:14*(L:ℤ)<= side n)
    (hp:p⁻¹=p∨Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (size:A.card=21)
    (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (low:224*side n<=H) (dom:H<=D)
    (span:∀ i∈A,spanCost p i L<=D) :
    ∃ Y:ℤ,2*side n*Y<=2352*side n+110*H+210*D ∧
      4*(((L:ℤ)+1-11)*(9*((L:ℤ)+1)-174))<=8*Y +
        ∑ i∈A,unequalPairs (side n) (depth i) (depth (p i)) L:=by
  obtain ⟨Y,old,cost⟩:=incidence_old hn hl small hp best th height size inner outer
    low dom span 4 (anchorTotal p) (fun i _=>norm_shifts p i)
  exact ⟨Y,by linarith only [old],cost⟩
theorem incidence_large
    (hn:8001<= n) (hl:59<=L) (small:14*(L:ℤ)<= side n)
    (hp:p⁻¹=p∨Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n) (th:Threshold p H)
    (height:2*side n*L<=H) (size:A.card=21)
    (inner:below p H ⊆ A) (outer:A ⊆ atMost p H)
    (low:224*side n<=H) (dom:H<=D)
    (span:∀ i∈A,spanCost p i L<=D) :
    ∃ Y:ℤ,side n*Y<=1176*side n+55*H+105*D ∧
      6*(((L:ℤ)+1-11)*(9*((L:ℤ)+1)-174))<=12*Y +
        ∑ i∈A,equalPairs (side n) (depth i) (depth (p i)) L:=by
  exact incidence_old hn hl small hp best th height size inner outer
    low dom span 6 (fun _=>id) (fun i _ S=>repetitions_bound S (anchorNorm p i))
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H:ℤ}
theorem middle_excluded (hn:8001<= n) (hp:p⁻¹=p∨Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (th:Threshold p H) (low:224*side n<=H) (hi:H<576*side n):False:=by
  have n8:8000<= side n:=by unfold side; omega
  obtain ⟨L,lo,up,small,height,high⟩:=mid_scale n8 low hi
  obtain ⟨A,size,inner,outer⟩:=th.anchors
  let h:ℤ:=L+1
  let D:=2*side n*h+5*h^2
  have dom:H<=D:=by
    change H<=2*side n*h at high
    unfold D
    nlinarith only [high,sq_nonneg h]
  have estimates (i:Fin n) (hi':i∈A) :
      5*(depth i+depth (p i))<=11*h∧(depth i+depth (p i))^2<=5*h^2:=by
    have m:mass p i<=H:=(mem_filter.mp (outer hi')).2
    have ds:=depthSum (show 0< side n by omega) (depth_ok i) (depth_ok (p i))
      ((mul_le_mul_of_nonneg_left m (by norm_num:(0:ℤ)<=4)).trans th.cap)
    have le:=(lowerWeight (depth_ok i) (depth_ok (p i))).1.trans m
    rw [sub_sub] at le
    have nonneg:=add_nonneg (depth_ok i).lo (depth_ok (p i)).lo
    exact middle_error n8 nonneg ds le hi.le high
  have span:∀ i∈A,spanCost p i L<=D:=by
    intro i hi'
    unfold spanCost D
    have e:=(estimates i hi').2
    dsimp only [h] at e ⊢
    linarith only [e,n8]
  obtain ⟨Y,old,cost⟩:=incidence_middle hn (by omega) small hp best th height
    size inner outer low dom span
  apply middle_contradiction n8 (h:=h) (by dsimp [h]; omega)
    (by dsimp [h]; omega) high le_rfl old _ cost
  have per (i:Fin n) (hA:i∈A) :
      4900000000*unequalPairs (side n) (depth i) (depth (p i)) L<=896000*h^3+210*h^5:=by
    have s:=(estimates i hA).1
    have u:=(depth_ok i).lo
    have v:=(depth_ok (p i)).lo
    dsimp only [h] at s
    have le:4*7000^2*unequalPairs (side n) (depth i) (depth (p i)) L <=
        estimate L (depth i) (depth (p i)) 7000 :=
      coincident_shifts (L:=L) (N:=side n) (b:=7000) (u:=depth i) (v:=depth (p i))
        (by norm_num) (by omega) (by omega)
    have tot:=shifted_bound L u v s
    dsimp only at tot
    dsimp only [h]
    linarith only [le,tot]
  have total:=sum_le_card_nsmul A _ _ per
  rw [←mul_sum,size,nsmul_eq_mul] at total
  norm_num at total
  linarith only [total]
end RookProof.Corner
namespace RookProof.Corner
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {H:ℤ}
theorem large_excluded (hn:8001<= n) (hp:p⁻¹=p∨Fin.revPerm*p*Fin.revPerm=p) (best:p∈opt n)
    (th:Threshold p H) (low:576*side n<=H):False:=by
  have n8:8000<= side n:=by unfold side; omega
  have pos:0<H:=by linarith only [n8,low]
  obtain ⟨L,lo,small,height,quad,scale⟩:=high_scale n8 low th.cap
  obtain ⟨A,size,inner,outer⟩:=th.anchors
  let D:=(31*H)/20
  have dom:H<=D:=by unfold D; omega
  have err:20*D<=31*H:=by unfold D; omega
  have span:∀ i∈A,spanCost p i L<=D:=by
    intro i hi
    have le:mass p i<=H:=(mem_filter.mp (outer hi)).2
    have bound:=(lowerWeight (depth_ok i) (depth_ok (p i))).2
    have sz:side n*(depth i+depth (p i))<=2*H:=by
      unfold mass at le
      omega
    have nonneg:=add_nonneg (depth_ok i).lo (depth_ok (p i)).lo
    have e:=long_error n8 pos th.cap height quad nonneg sz
    unfold spanCost D
    omega
  obtain ⟨Y,old,cost⟩:=incidence_large hn (by omega) small hp best th height size
    inner outer (by omega) dom span
  apply large_contradiction n8 (by omega) low scale err old _ cost
  obtain ⟨b,lb,fit,range_b⟩:=energy_scale n8 lo th.cap quad
  have hb:0< b:=by omega
  have per (i:Fin n) (_:i∈A) :
      1000*equalPairs (side n) (depth i) (depth (p i)) L<=1390*((L:ℤ)+1)^2:=by
    apply energy_constant lb (by omega) range_b
    have ha:=(depth_ok i).hi
    have hc:=(depth_ok (p i)).hi
    have f:=coincident_energy (L:=L) (N:=side n) (u:=depth i) (v:=depth (p i))
      hb (by omega) (by omega)
    unfold equalPairs
    have g:0<= b^2*((L:ℤ)+1):=by positivity
    linarith only [g,f,diagonal_bound L hb.le]
  have total:=sum_le_card_nsmul A _ _ per
  rw [←mul_sum,size,nsmul_eq_mul] at total
  norm_num at total
  linarith only [total]
theorem high_excluded (hn:8001<= n) (hp:p⁻¹=p∨Fin.revPerm*p*Fin.revPerm=p)
    (best:p∈opt n) (th:Threshold p H) (high:224*side n<=H):False:=by
  rcases lt_or_ge H (576*side n) with hm|hl
  · exact middle_excluded hn hp best th high hm
  · exact large_excluded hn hp best th hl
theorem no_halfturn (hn:8001<= n) (best:p∈opt n) :
    Fin.revPerm*p*Fin.revPerm≠p:=by
  intro hp
  obtain ⟨H,th⟩:=threshold_exists hn p
  exact high_excluded hn (.inr hp) best th
    (Turn.above224 hp best hn th (turn_near hp best hn)).le
theorem close_diagonal (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    21<=(close p).card:=by
  rcases close_or_large hn hp best with h | ⟨H,th,low⟩
  · exact h
  · exact (high_excluded hn (.inl hp) best th low.le).elim
end RookProof.Corner
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {i j a b x y:Fin n} {A:Finset (Fin n)}
def W (p:Equiv.Perm (Fin n)) (i:Fin n):=depth i+depth (p i)
def light (p:Equiv.Perm (Fin n)):=univ.filter fun i=>W p i<=120
def offset (r:Bool → Fin n) (i:Fin n):=depth i-depth (r (wing i))
def slot (r:Bool → Fin n) (A:Finset (Fin n)) (i:Fin n) :=
  A.filter fun j=>j≠i∧offset r j<= offset r i
theorem offset_inj (same:wing i=wing j) (eq:offset r i=offset r j) :
    i=j:=by
  unfold offset at eq
  rw [same] at eq
  exact depth_inj same (by omega)
theorem tied (r:Bool → Fin n) (A:Finset (Fin n)) (i:Fin n) :
    (A.filter fun j=>j≠i∧offset r j=offset r i).card<=1:=by
  refine card_le_one.mpr ?_
  intro j hj k hk
  obtain ⟨jne,je⟩:=(mem_filter.mp hj).2
  obtain ⟨kne,ke⟩:=(mem_filter.mp hk).2
  have fj:wing j≠wing i:=fun h=>jne (offset_inj h je)
  have fk:wing k≠wing i:=fun h=>kne (offset_inj h ke)
  have unique:∀ a b c:Bool,a≠c → b≠c → a=b:=by decide
  exact offset_inj (unique _ _ _ fj fk) (je.trans ke.symm)
structure Selected (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (A:Finset (Fin n)):Prop where
  lo:21<=A.card
  hi:A.card<=22
  small:∀ i∈A,W p i<=120
  down:∀ i∈A,∀ j,W p j<=120 → offset r j<= offset r i → j∈A
theorem choose_anchors (r:Bool → Fin n) (dense:21<=(close p).card) :
    ∃ A,Selected p r A:=by
  let U:=light p
  let B (i:Fin n):=U.filter (fun j=>offset r j<= offset r i)
  let C:=U.filter (fun i=>21<=(B i).card)
  have big:21<=U.card:=by
    apply dense.trans
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 (by norm_num)⟩
  have nonempty:C.Nonempty:=by
    obtain ⟨i,hi,maxi⟩:=U.exists_max_image (offset r) (card_pos.mp (by omega))
    have sub:U ⊆ B i:=fun j hj=>mem_filter.mpr ⟨hj,maxi j hj⟩
    exact ⟨i,mem_filter.mpr ⟨hi,big.trans (card_le_card sub)⟩⟩
  obtain ⟨i,hi,least⟩:=C.exists_min_image (offset r) nonempty
  have prior:(U.filter (fun j=>offset r j< offset r i)).card<=20:=by
    let T:=U.filter (fun j=>offset r j< offset r i)
    by_contra! many
    have good:21<=T.card:=many
    obtain ⟨j,hj,maxj⟩:=T.exists_max_image (offset r) (card_pos.mp (by omega))
    have sub:T ⊆ B j:=fun k hk=>mem_filter.mpr ⟨(mem_filter.mp hk).1,maxj k hk⟩
    have hj':=mem_filter.mp hj
    exact (not_lt_of_ge (least j (mem_filter.mpr ⟨hj'.1,good.trans (card_le_card sub)⟩))) hj'.2
  refine ⟨B i,(mem_filter.mp hi).2,?_,fun _ h=>(mem_filter.mp (mem_filter.mp h).1).2,?_⟩
  · let T:=U.filter fun j=>j≠i∧offset r j=offset r i
    have sub:B i ⊆ insert i ((U.filter (fun j=>offset r j< offset r i)) ∪ T):=by
      intro j hj
      obtain ⟨hu,le⟩:=mem_filter.mp hj
      by_cases same:j=i
      · exact mem_insert.mpr (.inl same)
      apply mem_insert_of_mem
      rcases lt_or_eq_of_le le with lt|eq
      · exact mem_union_left _ (mem_filter.mpr ⟨hu,lt⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hu,same,eq⟩)
    have bound:=(card_le_card sub).trans (card_insert_le _ _)
    have both:=card_union_le (U.filter (fun j=>offset r j< offset r i)) T
    have tie:T.card<=1:=tied r U i
    omega
  · intro j hj k small le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,small⟩,le.trans (mem_filter.mp hj).2⟩
theorem total_slots (r:Bool → Fin n) (A:Finset (Fin n)) :
    2*(∑ i∈A,(slot r A i).card)<=A.card^2:=by
  let d (i j:Fin n):ℕ:=if j≠i∧offset r j<= offset r i then 1 else 0
  have pair (i:Fin n) (hi:i∈A):(∑ j∈A,(d i j+d j i))<=A.card:=by
    calc
      _<=∑ j∈A,((if j≠i then 1 else 0:ℕ) +
          (if j≠i∧offset r j=offset r i then 1 else 0:ℕ)):=by
        apply sum_le_sum
        intro j _
        unfold d
        split_ifs <;> omega
      _<=_:=by
        rw [sum_add_distrib,sum_boole,sum_boole,filter_ne',card_erase_of_mem hi]
        simp only [Nat.cast_id]
        have:=tied r A i
        have:=card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
        omega
  have bound:=sum_le_card_nsmul A _ A.card pair
  simp only [sum_add_distrib,smul_eq_mul] at bound
  rw [sum_comm (s:=A) (t:=A) (f:=fun i j=>d j i),←two_mul,←sq] at bound
  have row (i:Fin n) (_:i∈A):(slot r A i).card=∑ j∈A,d i j:=by
    simp [d,slot,sum_boole]
  rw [sum_congr rfl row]
  exact bound
def group (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) (c:Bool × Bool) :=
  A.filter fun i=>quadrant p i=c
theorem rank_obstruction (sel:Selected p r A)
    (bound:∀ c,25*(group p A c).card<=75+∑ i∈group p A c,(slot r A i).card) :
    False:=by
  have all:=sum_le_sum (s:=univ) fun c _=>bound c
  have sizes:(∑ c:Bool × Bool,(group p A c).card)=A.card :=
    (card_eq_sum_card_fiberwise (f:=quadrant p) (fun _ _=>mem_univ _)).symm
  have fees:(∑ c:Bool × Bool,∑ i∈group p A c,(slot r A i).card) =
      ∑ i∈A,(slot r A i).card:=sum_fiberwise A (quadrant p) _
  have four:(univ:Finset (Bool × Bool)).card=4:=by simp
  rw [←mul_sum,sizes,sum_add_distrib,fees,sum_const,smul_eq_mul,four] at all
  have lim:=total_slots r A
  have lo:=sel.lo
  have hi:=sel.hi
  have cases:A.card=21∨A.card=22:=by omega
  rcases cases with h|h <;> rw [h] at all lim <;> omega
structure First (p:Equiv.Perm (Fin n)) (r:Bool → Fin n):Prop where
  which:∀ w,wing (r w)=w
  near:∀ w,depth (r w)<=6
  moves:∀ w,p (r w)≠r w
  least:∀ i,p i≠i → 0<= offset r i
theorem choose_first (shallow:∀ w,∃ i∈strip n w 6,p i≠i):∃ r,First p r:=by
  let E (w:Bool):=(strip n w 6).filter (fun i=>p i≠i)
  have ne (w:Bool):(E w).Nonempty:=by
    obtain ⟨i,hi,h⟩:=shallow w
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  choose r hr best using fun w=>(E w).exists_min_image depth (ne w)
  have near (w:Bool):wing (r w)=w∧depth (r w)<=6 :=
    (mem_filter.mp (mem_filter.mp (hr w)).1).2
  refine ⟨r,fun w=>(near w).1,fun w=>(near w).2,fun w=>(mem_filter.mp (hr w)).2,?_⟩
  intro i hi
  apply sub_nonneg.mpr
  by_cases h:depth i<=6
  · exact best _ i (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,h⟩,hi⟩)
  exact (near _).2.trans (le_of_not_ge h)
theorem First.neg (first:First p r) (neg:offset r i<0) :
    p i=i∧W p i<=120:=by
  have fix:p i=i:=by
    by_contra bad
    exact neg.not_ge (first.least i bad)
  refine ⟨fix,?_⟩
  have:=first.near (wing i)
  unfold W
  rw [fix]
  unfold offset at neg
  omega
def mobile (p:Equiv.Perm (Fin n)) (w:Bool) :=
  (strip n w 114).filter (fun i=>p i≠i)
structure Test (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (c:Bool × Bool)
    (x y:Fin n):Prop where
  rx:x=r (!c.1)
  cy:wing y = !c.2
  near:depth y<=114
  moved:p y≠y
  pos:0< offset r y
  free:p x≠y
theorem columns (first:First p r) (many:∀ w,27<=(mobile p w).card)
    (c:Bool × Bool):∃ x:Fin n,∃ Y:Finset (Fin n),Y.card=25 ∧
      ∀ y∈Y,Test p r c x y:=by
  let x:=r (!c.1)
  let w := !c.2
  let E:=mobile p w
  let T:=(E.erase (r w)).erase (p x)
  have large:25<=T.card:=by
    have loss (F:Finset (Fin n)) (i:Fin n):F.card<=(F.erase i).card+1:=by
      by_cases h:i∈F
      · rw [card_erase_of_mem h]
        omega
      rw [erase_eq_of_notMem h]
      omega
    have a:=loss E (r w)
    have b:=loss (E.erase (r w)) (p x)
    have m:27<=E.card:=many w
    unfold T
    omega
  obtain ⟨Y,sub,ct⟩:=exists_subset_card_eq large
  refine ⟨x,Y,ct,?_⟩
  intro y hy
  obtain ⟨free,h⟩:=mem_erase.mp (sub hy)
  obtain ⟨diff,h⟩:=mem_erase.mp h
  obtain ⟨inside,moved⟩:=mem_filter.mp h
  obtain ⟨cy,near⟩:=(mem_filter.mp inside).2
  refine ⟨rfl,cy,near,moved,?_,free.symm⟩
  have least:=first.least y moved
  by_contra! bad
  apply diff
  apply depth_inj (cy.trans (first.which w).symm)
  unfold offset at least bad
  rw [cy] at least bad
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {i j a b x y z:Fin n} {A:Finset (Fin n)} {c:Bool × Bool}
def bias (r:Bool → Fin n):=depth (r true)+depth (r false)
def gap (a b:Fin n):=depth a+depth b
theorem gap_offset (r:Bool → Fin n) (cross:wing a≠wing b) :
    gap a b=bias r+offset r a+offset r b:=by
  unfold gap bias offset
  cases ha:wing a <;> cases hb:wing b <;> first | omega | exact (cross (ha.trans hb.symm)).elim
theorem cross_abs (cross:wing a≠wing b) :
    |(a:ℤ)-b| = side n-gap a b:=by
  have diff:¬ ((2*(a:ℤ)<= side n)↔(2*(b:ℤ)<= side n)):=by
    intro eq
    apply cross
    simp only [wing,eq]
  unfold gap depth
  rw [abs_eq_max_neg]
  omega
theorem cross_of_gap {d:ℤ} (hn:8001<= n) (hd:d<=240)
    (eq : |(a:ℤ)-b| = side n-d):wing a≠wing b∧gap a b=d:=by
  have ne:wing a≠wing b:=by
    intro same
    have test:(2*(a:ℤ)<= side n)↔(2*(b:ℤ)<= side n):=by
      unfold wing at same
      simpa only [decide_eq_true_eq] using (show decide (2*(a:ℤ)<= side n)=true ↔
        decide (2*(b:ℤ)<= side n)=true by rw [same])
    rw [abs_eq_max_neg] at eq
    unfold side at test eq
    omega
  rw [cross_abs ne] at eq
  exact ⟨ne,by omega⟩
theorem recover (hn:8001<= n) {d:ℤ} (hd:d<=240)
    (h : |(a:ℤ)-b| = side n-d) (g : |(a:ℤ)-z| = side n-d):b=z:=by
  simp only [abs_eq_max_neg,side] at h g
  omega
theorem Test.ox (test:Test p r c x y) (first:First p r):offset r x=0:=by
  simp only [offset,test.rx,first.which,sub_self]
theorem Test.row (test:Test p r c x y) (first:First p r) (q:quadrant p i=c) :
    wing i≠wing x:=by
  have h:wing i=c.1:=congrArg Prod.fst q
  rw [h,test.rx,first.which]
  cases c.1 <;> decide
theorem Test.col (test:Test p r c x y) (q:quadrant p i=c) :
    wing (p i)≠wing y:=by
  have h:wing (p i)=c.2:=congrArg Prod.snd q
  rw [h,test.cy]
  cases c.2 <;> decide
theorem Test.sum (test:Test p r c x y) (first:First p r) (small:W p i<=120) :
    gap i x+gap (p i) y<=240:=by
  have a:depth x<=6:=test.rx.symm ▸ first.near _
  have b:=test.near
  unfold W at small
  unfold gap
  omega
theorem gap_nonneg (a b:Fin n):0<= gap a b:=add_nonneg (depth_ok a).lo (depth_ok b).lo
theorem Test.read (test:Test p r c x y) (first:First p r) (q:quadrant p i=c) :
    probe p x y i=(side n-gap i x)^2+(side n-gap (p i) y)^2:=by
  unfold probe
  rw [opposite_sq (test.row first q),opposite_sq (test.col q),gap,gap]
  ring
theorem Test.inj (test:Test p r c x y) (other:Test p r c x z)
    (q:quadrant p i=c) (eq:probe p x y i=probe p x z i):y=z:=by
  have cross:=test.col q
  have cy:=test.cy
  have cz:=other.cy
  have yz:=cy.trans cz.symm
  unfold probe at eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel eq) with h|h
  · omega
  cases he:wing y with
  | true =>
    have hy:wing z=true:=yz.symm.trans he
    have ne:wing (p i)≠true:=fun h'=>cross (h'.trans he.symm)
    simp only [wing,ne_eq,decide_eq_true_eq,not_le] at ne he hy
    omega
  | false =>
    have hy:wing z=false:=yz.symm.trans he
    have ne:wing (p i)≠false:=fun h'=>cross (h'.trans he.symm)
    simp only [wing,ne_eq,decide_eq_false_iff_not,not_le,not_lt] at ne he hy
    omega
def held (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (i j:Fin n) :=
  wing j=wing i∧0< offset r j∧offset r j< offset r i∧W p j=W p i
theorem Test.collision (test:Test p r c x y) (first:First p r) (hn:8001<= n)
    (qi:quadrant p i=c) (qj:quadrant p j=c)
    (si:W p i<=120) (sj:W p j<=120)
    (lt:offset r j< offset r i) (eq:probe p x y j=probe p x y i):held p r i j:=by
  have n8:8000<= side n:=by unfold side; omega
  have b:=corner248 n8 (gap_nonneg i x) (gap_nonneg (p i) y)
    (show gap i x+gap (p i) y<=248 from (test.sum first si).trans (by norm_num))
  have h:=test.sum first sj
  have h1:=gap_nonneg j x
  have h2:=gap_nonneg (p j) y
  rw [test.read first qj,test.read first qi] at eq
  have pair:=b.unique (by omega:0<= side n-gap j x)
    (by omega:0<= side n-gap (p j) y) (by omega) (by omega) eq
  have ej:=gap_offset r (test.row first qj)
  have ei:=gap_offset r (test.row first qi)
  rcases pair with same | ⟨flip,flip'⟩
  · omega
  refine ⟨congrArg Prod.fst (qj.trans qi.symm),?_,lt,?_⟩
  · have cy:=gap_offset r (test.col qi)
    have ox:=test.ox first
    have pos:=test.pos
    by_cases neg:offset r (p i)<0
    · have fix:p i=i:=p.injective (first.neg neg).1
      rw [fix] at cy
      rw [fix] at flip
      omega
    omega
  · unfold gap at flip flip'
    unfold W
    omega
def useEnd (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (i a:Fin n) :=
  W p a<=120∧offset r a<= offset r i∧¬ held p r i a
theorem usable (first:First p r) (si:W p i<=120)
    (notboth:¬ (offset r a<0∧offset r b<0)) (cross:wing a≠wing b)
    (off:offset r a+offset r b=offset r i)
    (sum:W p a+W p b<=W p i+120) :
    useEnd p r i a∨useEnd p r i b:=by
  by_cases ha:offset r a<0
  · exact .inl ⟨(first.neg ha).2,by omega,fun h=>ha.not_ge h.2.1.le⟩
  by_cases hb:offset r b<0
  · exact .inr ⟨(first.neg hb).2,by omega,fun h=>hb.not_ge h.2.1.le⟩
  by_cases wa:W p a<=120
  · by_cases reserved:held p r i a
    · have eq:=reserved.2.2.2
      exact .inr ⟨by omega,by omega,fun h=>cross (reserved.1.trans h.1.symm)⟩
    exact .inl ⟨wa,by omega,reserved⟩
  exact .inr ⟨by omega,by omega,fun h=>by have:=h.2.2.2; omega⟩
theorem Test.exclude (test:Test p r c x y) (first:First p r) (hn:8001<= n)
    (q:quadrant p i=c) (si:W p i<=120)
    (row : |(a:ℤ)-b| = side n-gap i x)
    (col : |(p a:ℤ)-p b| = side n-gap (p i) y):a≠i:=by
  intro e
  subst a
  have sum:=test.sum first si
  have:=gap_nonneg i x
  have:=gap_nonneg (p i) y
  have ex:=recover hn (by omega) row (cross_abs (test.row first q))
  have ey:=recover hn (by omega) col (cross_abs (test.col q))
  exact test.free (ex ▸ ey)
theorem Test.negative (test:Test p r c x y) (first:First p r)
    (q:quadrant p i=c)
    (row : |(a:ℤ)-b| = side n-gap i x)
    (col : |(p a:ℤ)-p b| = side n-gap (p i) y)
    (off:offset r a+offset r b=offset r i) :
    ¬ (offset r a<0∧offset r b<0):=by
  rintro ⟨ha,hb⟩
  have fix:=(first.neg (show offset r i<0 by omega)).1
  rw [(first.neg ha).1,(first.neg hb).1] at col
  have ox:=test.ox first
  have cy:=gap_offset r (test.col q)
  have rx:=gap_offset r (test.row first q)
  rw [fix] at cy col
  have:=test.pos
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {i j a b x y z:Fin n} {A Y:Finset (Fin n)} {c:Bool × Bool}
def witness (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (x y i j:Fin n) :=
  (held p r i j∧probe p x y j=probe p x y i) ∨
    (¬ held p r i j∧∃ a:Fin n, |(j:ℤ)-a| = side n-gap i x ∧
      len p j a=probe p x y i)
def paid (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (A:Finset (Fin n))
    (x y i:Fin n):=∃ j∈slot r A i,witness p r x y i j
theorem Test.paid_old (test:Test p r c x y) (first:First p r)
    (hn:8001<= n) (hp:p⁻¹=p) (sel:Selected p r A)
    (hi:i∈A) (q:quadrant p i=c) (old:probe p x y i∈marks p) :
    paid p r A x y i:=by
  obtain ⟨u,v,_,eq⟩:=mem_marks.mp old
  have n8:8000<= side n:=by unfold side; omega
  have sum:=test.sum first (sel.small i hi)
  have hx:=gap_nonneg i x
  have hy:=gap_nonneg (p i) y
  have bound:=corner248 n8 hx hy (show gap i x+gap (p i) y<=248 by omega)
  have absLim (a b:Fin n) : |(a:ℤ)-b| <= side n:=by
    rw [abs_le]
    unfold side
    omega
  obtain ⟨a,b,lt,rx,cy⟩:=bound.orient hp (absLim v u) (absLim (p v) (p u))
    (eq.trans (test.read first q))
  have row : |(a:ℤ)-b| = side n-gap i x:=by
    rw [abs_sub_comm,abs_of_nonneg (by omega:0<=(b:ℤ)-a)]
    exact rx
  have col : |(p a:ℤ)-p b| = side n-gap (p i) y:=by rwa [abs_sub_comm]
  obtain ⟨cross,dx⟩:=cross_of_gap hn (by omega) row
  have dy:=(cross_of_gap hn (by omega) col).2
  have off:offset r a+offset r b=offset r i:=by
    have:=gap_offset r cross
    have:=gap_offset r (test.row first q)
    have:=test.ox first
    omega
  have wt:W p a+W p b<=W p i+120:=by
    have h:depth x<=6:=test.rx.symm ▸ first.near _
    have:=test.near
    unfold W
    unfold gap at dx dy
    omega
  have aim:len p a b=probe p x y i:=by
    rw [len,←sq_abs,←sq_abs ((p a:ℤ)-p b),row,col,test.read first q]
  have pay (j k:Fin n) (use:useEnd p r i j)
      (rj : |(j:ℤ)-k| = side n-gap i x) (cj : |(p j:ℤ)-p k| = side n-gap (p i) y)
      (e:len p j k=probe p x y i):paid p r A x y i:=by
    obtain ⟨small,hj,free⟩:=use
    exact ⟨j,mem_filter.mpr ⟨sel.down i hi j small hj,
      test.exclude first hn q (sel.small i hi) rj cj,hj⟩, .inr ⟨free,k,rj,e⟩⟩
  rcases usable first (sel.small i hi) (test.negative first q row col off) cross off wt with ha|hb
  · exact pay a b ha row col aim
  · exact pay b a hb (by rwa [abs_sub_comm]) cy ((len_comm p b a).trans aim)
theorem Test.paid_tie (test:Test p r c x y) (first:First p r)
    (hn:8001<= n) (sel:Selected p r A)
    (hi:i∈group p A c) (hj:j∈group p A c)
    (lt:offset r j< offset r i) (eq:probe p x y j=probe p x y i):paid p r A x y i:=by
  obtain ⟨ai,qi⟩:=mem_filter.mp hi
  obtain ⟨aj,qj⟩:=mem_filter.mp hj
  have held':=test.collision first hn qi qj (sel.small i ai) (sel.small j aj) lt eq
  exact ⟨j,mem_filter.mpr ⟨aj,fun h=>lt.ne (congrArg (offset r) h),lt.le⟩,
    .inl ⟨held',eq⟩⟩
theorem Test.same_column (test:Test p r c x y) (other:Test p r c x z)
    (first:First p r) (hn:8001<= n) (sel:Selected p r A)
    (hi:i∈group p A c) (hj:j∈slot r A i)
    (one:witness p r x y i j) (two:witness p r x z i j):y=z:=by
  obtain ⟨ai,qi⟩:=mem_filter.mp hi
  rcases one with ⟨h,eq⟩|⟨h,b,eb,eq⟩ <;> rcases two with ⟨h',eq'⟩|⟨h',d,ed,eq'⟩
  · exact equal_probe_col (mem_filter.mp hj).2.1 eq eq'
  · exact (h' h).elim
  · exact (h h').elim
  · have:=test.sum first (sel.small i ai)
    have:=gap_nonneg (p i) y
    have same:=recover hn (by omega) eb ed
    rw [same] at eq
    exact test.inj other qi (eq.symm.trans eq')
theorem row_cost (first:First p r) (hn:8001<= n) (sel:Selected p r A)
    (legal:∀ y∈Y,Test p r c x y) (hi:i∈group p A c) :
    (Y.filter fun y=>paid p r A x y i).card<=(slot r A i).card:=by
  let B:=Y.filter fun y=>paid p r A x y i
  choose! f hf hf' using fun y (h:y∈B)=>(mem_filter.mp h).2
  refine card_le_card_of_injOn f (fun y h=>hf y h) ?_
  intro y hy z hz e
  have w:=hf' y hy
  rw [e] at w
  exact (legal y (mem_filter.mp hy).1).same_column (legal z (mem_filter.mp hz).1)
    first hn sel hi (hf z hz) w (hf' z hz)
theorem Test.column_cost (test:Test p r c x y) (first:First p r)
    (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (sel:Selected p r A) :
    ((group p A c).filter (fun i=>¬paid p r A x y i)).card<=3:=by
  let B:=group p A c
  let U:=B.filter (fun i=>¬paid p r A x y i)
  have ha:x ∉ B:=fun h=>test.row first (mem_filter.mp h).2 rfl
  have hb:p y ∉ B:=fun h =>
    test.col (mem_filter.mp h).2 (congrArg wing ((diagonal hp).twice y))
  have hx:p x≠x:=test.rx.symm ▸ first.moves _
  have ne:x≠y:=fun h=>test.pos.ne' ((congrArg (offset r) h.symm).trans (test.ox first))
  have fresh:=diagonal_probe hp best hx test.moved ne B ha hb
  have sub:U.image (probe p x y) ⊆ B.image (probe p x y) \ marks p:=by
    intro m hm
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hm
    obtain ⟨inside,no⟩:=mem_filter.mp hi
    obtain ⟨ai,qi⟩:=mem_filter.mp inside
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ inside,fun old =>
      no (test.paid_old first hn hp sel ai qi old)⟩
  have inj:Set.InjOn (probe p x y) (U:Set (Fin n)):=by
    intro i hi j hj he
    obtain ⟨bi,no⟩:=mem_filter.mp hi
    obtain ⟨bj,no'⟩:=mem_filter.mp hj
    rcases lt_trichotomy (offset r i) (offset r j) with lt|eq|gt
    · exact (no' (test.paid_tie first hn sel bj bi lt he)).elim
    · exact offset_inj (congrArg Prod.fst ((mem_filter.mp bi).2.trans (mem_filter.mp bj).2.symm)) eq
    · exact (no (test.paid_tie first hn sel bi bj gt he.symm)).elim
  have lim:=(card_le_card sub).trans fresh
  rwa [card_image_iff.mpr inj] at lim
theorem group_cost (first:First p r) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) (sel:Selected p r A)
    (many:∀ w,27<=(mobile p w).card) (c:Bool × Bool) :
    25*(group p A c).card<=75+∑ i∈group p A c,(slot r A i).card:=by
  obtain ⟨x,Y,size,legal⟩:=columns first many c
  let B:=group p A c
  let dead (y:Fin n):=B.filter (paid p r A x y)
  have per (y:Fin n) (hy:y∈Y):B.card<=3+(dead y).card:=by
    have free:=(legal y hy).column_cost first hn hp best sel
    have sum:=card_filter_add_card_filter_not (s:=B) (paid p r A x y)
    change (B.filter fun i=>¬paid p r A x y i).card<=3 at free
    unfold dead
    omega
  have tot:=sum_le_sum per
  simp only [sum_const,smul_eq_mul,size,sum_add_distrib,dead] at tot
  rw [swap_filters Y B (fun y i=>paid p r A x y i)] at tot
  exact tot.trans (Nat.add_le_add_left
    (sum_le_sum (s:=B) fun i hi=>row_cost first hn sel legal hi) _)
theorem edge_26 (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (dense:21<=(close p).card)
    (shallow:∀ w,∃ i∈strip n w 6,p i≠i) :
    ∃ w:Bool,((strip n w 114).filter fun i=>p i≠i).card<=26:=by
  obtain ⟨r,first⟩:=choose_first shallow
  obtain ⟨A,sel⟩:=choose_anchors r dense
  by_contra! bad
  have many:∀ w,27<=(mobile p w).card:=bad
  exact rank_obstruction sel (group_cost first hn hp best sel many)
end RookProof.Corner.Edge
namespace RookProof.Seven
structure Counts (a b x y e f i j ka kb da db J m:ℤ):Prop where
  nonneg:0<= b
  order:b<= a
  start:a<=3
  left:0<= x
  right:0<= y
  cross:0<=J
  full:f<= y
  nearA:x+e+i<= m
  nearB:y+f+j<= m
  stripA:2*x+i<= ka
  stripB:2*y+j<= kb
  both:2*(x+y+J)<= ka+kb
  few:2*min x y+J<=26
  pairsA:da<=(7-a)*e
  pairsB:db<=(7-b)*f
  repeatA:da<=(3-a)*e+2
  repeatB:db<=(3-b)*f+b
  first:4*ka+2*x<=25+7*a+(7-b)*j+db
  second:4*kb+2*y<=25+7*b+(7-a)*i+da
variable {a b x y e f i j ka kb da db J m L v z Z:ℤ}
theorem Counts.total (h:Counts a b x y e f i j ka kb da db J m)
    (hv:v=x+y) (gap:m=1+v+L) :
    4*(7+a)*v<=4*(58+13*a)+(a-b)*(7*b-a)+24*max L 0:=by
  have ha:=h.start
  have hb:=h.nonneg
  have ab:=h.order
  have k:0<= a-b:=by omega
  have aux:4*j+(3+a)*y<=32-a+7*b+(7-a)*L:=by
    have u:=mul_le_mul_of_nonneg_left h.nearA (show 0<=7-a by omega)
    rw [gap,hv] at u
    linarith only [h.stripB,h.second,h.pairsA,u]
  have diff:(a-b)*(4*(j+f))<=(a-b)*(32-a+7*b+(7-a)*L):=by
    rcases eq_or_lt_of_le ab with eq|lt
    · rw [eq,sub_self,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ k
    linarith only [aux,h.full,mul_nonneg (show 0<= a-1 by omega) h.right]
  have coeff:(24-8*a+(a-b)*(7-a))*L<=24*max L 0:=by
    have bot:0<=24-8*a+(a-b)*(7-a):=by
      have:=mul_nonneg k (show 0<=7-a by omega)
      omega
    have top:24-8*a+(a-b)*(7-a)<=24:=by
      linarith only [hb,ab,mul_nonneg k (show 0<= a by omega)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) bot).trans
      (mul_le_mul_of_nonneg_right top (le_max_right _ _))
  have t:i+e+j+f<=2+v+2*L:=by linarith only [gap,hv,h.nearA,h.nearB]
  have sum:=mul_le_mul_of_nonneg_left t (show 0<=3-a by omega)
  linarith only [h.stripA,h.stripB,h.first,h.second,h.repeatA,h.repeatB,hv,diff,coeff,sum]
theorem Counts.cycle_limit (h:Counts a b x y e f i j ka kb da db J m)
    (hv:v=x+y) (gap:m=1+v+L) (many:11<= m) :
    1<=L∧7*v<70+6*L:=by
  have ha:=h.start
  have hb:=h.nonneg
  have ab:=h.order
  have quad:(a-b)*(7*b-a)<12:=by
    linarith only [sq_nonneg (7*b-4*a),
      mul_nonneg (show 0<=3-a by omega) (show 0<=3+a by omega)]
  have T:4*(7+a)*v<40*(7+a)+24*max L 0:=by
    linarith only [h.total hv gap,quad,ha]
  have bound:7*v<70+6*max L 0:=by
    apply lt_of_mul_lt_mul_left _ (show 0<=7+a by omega)
    linarith only [T,mul_nonneg (show 0<= a by omega) (le_max_right L 0)]
  constructor <;> omega
theorem Counts.cross_limit (h:Counts a b x y e f i j ka kb da db J m)
    (hv:v=x+y) (gap:m=1+v+L) (many:11<= m) :
    8*J<=64+14*L-3*v+3*max (6-L) 0:=by
  have ha:=h.start
  have hb:=h.nonneg
  have ab:=h.order
  have fA:=mul_le_mul_of_nonneg_left h.nearA (show 0<=7-a by omega)
  have fB:=mul_le_mul_of_nonneg_left h.nearB (show 0<=7-b by omega)
  have step:8*J+10*v<=50+7*a+7*b+(7-a)*(m-v)+(7-b)*m:=by
    rw [hv]
    linarith only [h.pairsA,h.pairsB,h.first,h.second,h.both,fA,fB,
      mul_nonneg (sub_nonneg.mpr ab) h.right]
  have c:a*(6-L)<=3*max (6-L) 0:=by
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (show 0<= a by omega)).trans
      (mul_le_mul_of_nonneg_right ha (le_max_right _ _))
  have d:=mul_nonneg hb (show 0<= m-7 by omega)
  rw [gap] at step d
  linarith only [step,c,d]
theorem squeeze (hx:0<= x) (hy:0<= y) (cj:0<=J)
    (hv:v=x+y) (hz:z=min x y) (few:2*z+J<=26)
    (gap:m=1+v+L) (limit:7*v<70+6*L) (pos:1<=L)
    (old:Z=52-min m 26) (cover:2*L*Z<=4*x*y+J*(J-1)) :
    L<=12∧4*z<=Z:=by
  have a:2*z<= v:=by omega
  have b:0<= z:=by omega
  have xy:x*y=z*(v-z):=by
    rw [hz,hv]
    rcases le_total x y with le|le
    · rw [min_eq_left le]; ring
    · rw [min_eq_right le]; ring
  have w:J*(J-1)<=(26-2*z)*(25-2*z):=by
    by_cases e:J=0∧26-2*z=0
    · rw [e.1,e.2]; norm_num
    linarith only [mul_nonneg (show 0<=26-2*z-J by omega) (show 0<=25-2*z+J by omega)]
  have k:26*L<=325+z*(2*v-51):=by
    linarith only [cover,w,xy,mul_nonneg (show 0<=L by omega) (show 0<=Z-26 by omega)]
  have t:v<=25:=by
    by_contra! bad
    have high:=mul_le_mul_of_nonneg_right (show z<=13 by omega)
      (show 0<=2*v-51 by omega)
    linarith only [k,high,limit,pos]
  have low:=mul_nonneg b (show 0<=51-2*v by omega)
  constructor
  · linarith only [low,k]
  · by_contra! bad
    have high:=mul_le_mul_of_nonneg_right (show 7<= z by omega)
      (show 0<=51-2*v by omega)
    have step:26*L<=14*v-32:=by linarith only [high,k]
    have short:L<=7:=by omega
    have tiny:v<=15:=by omega
    have len:L<=6:=by omega
    omega
theorem crossed (cj:0<=J) (gap:m=1+v+L) (many:11<= m)
    (limit:7*v<70+6*L) (cross:8*J<=64+14*L-3*v+3*max (6-L) 0)
    (pos:1<=L) (top:L<=12) (old:Z=52-min m 26)
    (few:2*z+J<=26) (half:2*z<= v) (tight:4*z<=Z)
    (marked:2*L*(Z-2*z)<=J*(J-1)):False:=by
  have upper:0<Z-2*z:=by omega
  by_cases one:L=1
  · have p:J<=8:=by omega
    have j:J*(J-1)<=56:=by
      linarith only [mul_nonneg (show 0<=8-J by omega) (show 0<=J+7 by omega)]
    rw [one] at marked
    omega
  have mid:J<=Z-2*z:=by omega
  have strict:2*L<J:=by
    by_contra! bad
    have t:=mul_le_mul_of_nonneg_left mid (show 0<=2*L by omega)
    have q:=mul_le_mul_of_nonneg_right bad cj
    have zero:J<=0:=by linarith only [marked,t,q]
    have pre:=mul_pos (show 0<2*L by omega) upper
    have eq:J=0:=by omega
    rw [eq] at marked
    omega
  let s:=J-2*L
  have l:1<= s:=by unfold s; omega
  have t:s<=6:=by unfold s; omega
  have c:3*J+8*s-3<=3*(Z-2*z):=by unfold s; omega
  have jj:J=s+2*L:=by unfold s; ring
  have p:=mul_le_mul_of_nonneg_left c (show 0<=2*L by omega)
  rw [jj] at p marked
  have lt:=mul_pos (show 0< s by omega) (show 0<10*L-3*(s-1) by omega)
  linarith only [p,marked,lt]
theorem Counts.ten (h:Counts a b x y e f i j ka kb da db J m)
    (probe:11<= m → ∀ L:ℤ,1<=L → m=1+(x+y)+L →
      let Z:=52-min m 26
      2*L*Z<=4*x*y+J*(J-1) ∧
      ∃ r:ℤ,0<= r∧2*(L+r)*Z<=4*min x y*(L+2*r)+J*(J-1)) :
    m<=10:=by
  by_contra! bad
  have many:11<= m:=by omega
  let L:=m-1-(x+y)
  have gap:m=1+(x+y)+L:=by unfold L; omega
  obtain ⟨pos,limit⟩:=h.cycle_limit rfl gap many
  obtain ⟨cover,r,hr,marked⟩:=probe many L pos gap
  let Z:=52-min m 26
  obtain ⟨top,tight⟩:=squeeze h.left h.right h.cross rfl rfl h.few gap limit pos
    (show Z=_ from rfl) cover
  refine crossed h.cross gap many limit (h.cross_limit rfl gap many)
    pos top rfl h.few (by omega) tight ?_
  change 2*(L+r)*Z<=_ at marked
  linarith only [marked,mul_le_mul_of_nonneg_right tight hr]
end RookProof.Seven
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z t u i j:Fin n} {h:ℕ}
def activeRows (p:Equiv.Perm (Fin n)) (w:Bool) (h:ℕ) :=
  (strip n w h).filter fun i=>p i≠i
theorem active_iff:i∈activeRows p w h↔wing i=w∧depth i<= h∧p i≠i:=by
  simp only [activeRows,strip,mem_filter,mem_univ,true_and,and_assoc]
theorem active_mono {k:ℕ} (le:h<= k):activeRows p w h ⊆ activeRows p w k:=by
  intro a ha
  obtain ⟨hw,lim,m⟩:=active_iff.mp ha
  exact active_iff.mpr ⟨hw,by omega,m⟩
def starts (p:Equiv.Perm (Fin n)) (w:Bool) (h:ℕ) :=
  (strip n w h).filter fun i=>p i=i
theorem starts_iff:i∈starts p w h↔wing i=w∧depth i<= h∧p i=i:=by
  simp only [starts,strip,mem_filter,mem_univ,true_and,and_assoc]
theorem starts_card (size:2*h+2<= n) :
    (starts p w h).card+(activeRows p w h).card=h+1:=by
  rw [starts,activeRows,card_filter_add_card_filter_not,strip_card size]
structure Sample (p:Equiv.Perm (Fin n)) (w:Bool) (x y:Fin n):Prop where
  which:wing x=w
  near:depth x<=6
  moved:p x≠x
  tall:depth x< depth y
  mobile:y∈activeRows p w 114
theorem First.sample (first:First p r)
    (hy:y∈(activeRows p w 114).erase (r w)):Sample p w (r w) y:=by
  obtain ⟨ne,act⟩:=mem_erase.mp hy
  obtain ⟨hy',_,moved⟩:=active_iff.mp act
  have le:=first.least y moved
  rw [offset,hy'] at le
  refine ⟨first.which _,first.near _,first.moves _,?_,act⟩
  exact lt_of_le_of_ne (by omega) (fun e=>ne (depth_inj (hy'.trans (first.which w).symm) e.symm))
theorem Sample.shape (s:Sample p w x y) (ht:t∈starts p (!w) 54) :
    probe p x y t=(side n-gap t x)^2+(side n-gap t y)^2 ∧
      gap t x<=60∧gap t y<=168∧gap t x< gap t y:=by
  obtain ⟨hw,near,fix⟩:=starts_iff.mp ht
  obtain ⟨wy,lim,_⟩:=active_iff.mp s.mobile
  have cross:wing t≠w:=by rw [hw]; cases w <;> decide
  rw [probe,fix,opposite_sq (show wing t≠wing x by rw [s.which]; exact cross),
    opposite_sq (show wing t≠wing y by rw [wy]; exact cross)]
  unfold gap
  have:=s.near
  have:=s.tall
  refine ⟨by ring, ?_⟩
  omega
theorem Sample.inject (hn:8001<= n) (s:Sample p w x y) (o:Sample p w x z)
    (ht:t∈starts p (!w) 54) (hu:u∈starts p (!w) 54)
    (eq:probe p x y t=probe p x z u):y=z∧t=u:=by
  obtain ⟨f,a,b,c⟩:=s.shape ht
  obtain ⟨g,d,e,l⟩:=o.shape hu
  rw [f,g] at eq
  have n8:8000<= side n:=by unfold side; omega
  have ok:=corner248 n8 (gap_nonneg t x) (gap_nonneg t y) (by omega)
  have h1:=gap_nonneg u x
  have h2:=gap_nonneg u z
  have h3:=ok.unique (u:=side n-gap u x) (v:=side n-gap u z)
    (by omega) (by omega) (by omega) (by omega) eq.symm
  have facts:gap t x=gap u x∧gap t y=gap u z:=by omega
  have ht':=(starts_iff.mp ht).1
  have hu':=(starts_iff.mp hu).1
  have y':=(active_iff.mp s.mobile).1
  have z':=(active_iff.mp o.mobile).1
  unfold gap at facts
  exact ⟨depth_inj (y'.trans z'.symm) (by omega),depth_inj (ht'.trans hu'.symm) (by omega)⟩
def seen (p:Equiv.Perm (Fin n)) (w:Bool) (x y:Fin n) :=
  (starts p (!w) 54).filter fun t=>probe p x y t∈marks p
theorem Sample.supply (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (s:Sample p w x y) :
    (starts p (!w) 54).card<=(seen p w x y).card+3:=by
  let T:=starts p (!w) 54
  have fixed:∀ i∈T,p i=i:=fun _ h=>(starts_iff.mp h).2.2
  have hy:=(active_iff.mp s.mobile).2.2
  have xy:x≠y:=fun h=>s.tall.ne (congrArg depth h)
  have supply:=diagonal_probe hp best s.moved hy xy T (fun h=>s.moved (fixed x h))
    (fun h=>hy (p.injective (fixed (p y) h)))
  have inj:Set.InjOn (probe p x y) (T:Set (Fin n)) :=
    fun _ ht _ hu eq=>(s.inject hn s ht hu eq).2
  have sub:T.image (probe p x y) ∩ marks p ⊆ (seen p w x y).image (probe p x y):=by
    intro q h
    obtain ⟨a,b⟩:=mem_inter.mp h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp a
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,b⟩,rfl⟩
  have bound:=(card_le_card sub).trans card_image_le
  have d:=card_sdiff_add_card_inter (T.image (probe p x y)) (marks p)
  rw [card_image_iff.mpr inj] at d
  change T.card<=_
  omega
structure Endpoints (p:Equiv.Perm (Fin n)) (w:Bool) (x y t i j:Fin n):Prop where
  left:wing i=w
  right:wing j = !w
  apart:wing (p i)≠wing (p j)
  rows:gap i j=gap t x
  cols:gap (p i) (p j)=gap t y
theorem Sample.endpoints (hn:8001<= n) (hp:p⁻¹=p)
    (s:Sample p w x y) (ht:t∈seen p w x y) :
    ∃ i j:Fin n,Endpoints p w x y t i j:=by
  obtain ⟨ht',old⟩:=mem_filter.mp ht
  obtain ⟨u,v,_,eq⟩:=mem_marks.mp old
  obtain ⟨e,a,b,_⟩:=s.shape ht'
  have n8:8000<= side n:=by unfold side; omega
  have ok:=corner248 n8 (gap_nonneg t x) (gap_nonneg t y) (by omega)
  have absLim (a b:Fin n) : |(a:ℤ)-b| <= side n:=by
    rw [abs_le]
    unfold side
    omega
  obtain ⟨i,j,lt,rx,cy⟩:=ok.orient hp (absLim v u) (absLim (p v) (p u)) (eq.trans e)
  have row : |(i:ℤ)-j| = side n-gap t x:=by
    rw [abs_sub_comm,abs_of_nonneg (by omega:0<=(j:ℤ)-i)]
    exact rx
  have col : |(p i:ℤ)-p j| = side n-gap t y:=by rwa [abs_sub_comm]
  obtain ⟨ij,dx⟩:=cross_of_gap hn (by omega) row
  obtain ⟨ab,dy⟩:=cross_of_gap hn (by omega) col
  by_cases same:wing i=w
  · have opp:wing j = !w:=by rw [same] at ij; revert ij; cases w <;> cases wing j <;> decide
    exact ⟨i,j,same,opp,ab,dx,dy⟩
  have opp:wing i = !w:=by revert same; cases w <;> cases wing i <;> decide
  have r:wing j=w:=by rw [opp] at ij; revert ij; cases w <;> cases wing j <;> decide
  exact ⟨j,i,r,opp,ab.symm,by simp only [gap,add_comm] at dx dy ⊢; omega,by simp only [gap,add_comm] at dx dy ⊢; omega⟩
def changeDepth (p:Equiv.Perm (Fin n)) (i:Fin n):=depth (p i)-depth i
def Tag (p:Equiv.Perm (Fin n)) (x y i:Fin n):Prop :=
  depth i<= depth x+54∧wing (p i)=wing i∧changeDepth p i=depth y-depth x
def farRows (p:Equiv.Perm (Fin n)) (w:Bool) (x:Fin n) (h:ℕ) :=
  (activeRows p w h).erase x
open scoped Classical
noncomputable def gaps (p:Equiv.Perm (Fin n)) (w:Bool) (x:Fin n) :=
  (farRows p w x 114).filter fun y=>¬ ∃ i,Tag p x y i
theorem Endpoints.diff (e:Endpoints p w x y t i j) :
    changeDepth p i+changeDepth p j=depth y-depth x:=by
  have a:=e.rows
  have b:=e.cols
  unfold gap at a b
  unfold changeDepth
  omega
theorem Endpoints.moves (e:Endpoints p w x y t i j)
    (s:Sample p w x y) (ht:t∈seen p w x y) (miss:y∈gaps p w x) :
    i∈activeRows p w 60∧j∈activeRows p (!w) 60:=by
  have d:=e.diff
  have no:¬ ∃ a,Tag p x y a:=(mem_filter.mp miss).2
  have h1:=(s.shape (mem_filter.mp ht).1).2.1
  have h2:=(starts_iff.mp (mem_filter.mp ht).1).2.1
  have h3:=e.rows
  unfold gap at h3
  rw [← e.rows,gap] at h1
  have:=(depth_ok i).lo
  have:=(depth_ok j).lo
  refine ⟨active_iff.mpr ⟨e.left,by omega,?_⟩,active_iff.mpr ⟨e.right,by omega,?_⟩⟩
  · intro hi
    have opp:wing (p j)≠w:=by simpa only [hi,e.left,ne_comm] using e.apart
    have same:wing (p j)=wing j:=by
      rw [e.right]
      revert opp
      cases w <;> cases wing (p j) <;> decide
    rw [show changeDepth p i=0 by unfold changeDepth; rw [hi,sub_self]] at d
    exact no ⟨j,by omega,same,by omega⟩
  · intro hj
    have opp:wing (p i) ≠ !w:=by simpa only [hj,e.right] using e.apart
    have same:wing (p i)=wing i:=by
      rw [e.left]
      revert opp
      cases w <;> cases wing (p i) <;> decide
    rw [show changeDepth p j=0 by unfold changeDepth; rw [hj,sub_self]] at d
    exact no ⟨i,by omega,same,by omega⟩
def bothRows (p:Equiv.Perm (Fin n)) (w:Bool) :=
  activeRows p w 114 ∪ activeRows p (!w) 114
structure Marked (p:Equiv.Perm (Fin n)) (w:Bool) (U:Finset (Fin n)):Prop where
  clear:Set.InjOn (changeDepth p) ((bothRows p w \ U:Finset _):Set (Fin n))
theorem offset_unique {a b:Fin n} (ha:a∈farRows p w x h)
    (hb:b∈farRows p w x h) (eq:depth a=depth b):a=b :=
  depth_inj ((active_iff.mp (mem_erase.mp ha).2).1.trans
    (active_iff.mp (mem_erase.mp hb).2).1.symm) eq
theorem Endpoints.determine {v:Fin n}
    (s:Sample p w x y) (o:Sample p w x z)
    (ht:t∈seen p w x y) (hv:v∈seen p w x z)
    (e:Endpoints p w x y t i j) (f:Endpoints p w x z v i j) :
    y=z∧t=v:=by
  have a:=e.rows
  have b:=f.rows
  have c:=e.cols
  have d:=f.cols
  unfold gap at a b c d
  have eq:y=z:=depth_inj ((active_iff.mp s.mobile).1.trans
    (active_iff.mp o.mobile).1.symm) (by omega)
  subst z
  refine ⟨rfl,?_⟩
  exact depth_inj ((starts_iff.mp (mem_filter.mp ht).1).1.trans
    (starts_iff.mp (mem_filter.mp hv).1).1.symm) (by omega)
theorem gap_sample (first:First p r) (miss:y∈gaps p w (r w)) :
    Sample p w (r w) y:=first.sample (mem_filter.mp miss).1
theorem finite_scarcity (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (w:Bool) {Z:ℕ} (enough:Z+3<=(starts p (!w) 54).card) :
    (gaps p w (r w)).card*Z <=
      (activeRows p w 60).card*(activeRows p (!w) 60).card:=by
  let x:=r w
  let G:=gaps p w x
  let B:=G.sigma (seen p w x)
  have a:G.card*Z<=B.card:=by
    rw [show B=G.sigma (seen p w x) from rfl,card_sigma]
    simpa using (sum_le_sum (s:=G) (f:=fun _=>Z)
      (g:=fun y=>(seen p w x y).card) (fun y hy=>by
        have:=(gap_sample first hy).supply hn hp best
        unfold x
        omega))
  apply a.trans
  rw [←card_product]
  have:Nonempty (Fin n):=⟨x⟩
  have each (b:(Σ _:Fin n,Fin n)) (hb:b∈B) :
      ∃ i j,Endpoints p w x b.1 b.2 i j :=
    (gap_sample first (mem_sigma.mp hb).1).endpoints hn hp (mem_sigma.mp hb).2
  choose! f g prop using each
  apply card_le_card_of_injOn (fun b=>(f b,g b))
  · intro b hb
    obtain ⟨hy,ht⟩:=mem_sigma.mp hb
    exact mem_product.mpr ((prop b hb).moves (gap_sample first hy) ht hy)
  intro b hb c hc eq
  obtain ⟨by',bt⟩:=mem_sigma.mp hb
  obtain ⟨cy,ct⟩:=mem_sigma.mp hc
  have fb:f b=f c:=congrArg Prod.fst eq
  have gb:g b=g c:=congrArg Prod.snd eq
  have e:=prop b hb
  rw [fb,gb] at e
  obtain ⟨he,he'⟩:=Endpoints.determine (gap_sample first by') (gap_sample first cy)
    bt ct e (prop c hc)
  exact Sigma.ext he (heq_of_eq he')
theorem Marked.bound {U:Finset (Fin n)} (marked:Marked p w U)
    (hn:8001<= n) (hp:p⁻¹=p) (first:First p r)
    (miss:y∈gaps p w (r w)) :
    (seen p w (r w) y).card<=(U.card+1)*(activeRows p (!w) 60).card:=by
  let x:=r w
  let T:=seen p w x y
  have:Nonempty (Fin n):=⟨x⟩
  have s:=gap_sample first miss
  choose! f g good using (fun t (ht:t∈T)=>s.endpoints hn hp ht)
  let bin (i:Fin n):=if i∈U then some i else none
  let C:Finset (Option (Fin n)):=insert none (U.image some)
  have sz:C.card<=U.card+1:=by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  apply le_trans _ (Nat.mul_le_mul_right _ sz)
  rw [←card_product]
  apply card_le_card_of_injOn (fun t=>(bin (f t),g t))
  · intro t ht
    refine mem_product.mpr ⟨?_,((good t ht).moves s ht miss).2⟩
    change bin (f t)∈C
    by_cases h:f t∈U
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨f t,h,by simp [bin,h]⟩))
    · simp [C,bin,h]
  intro t ht u hu eq
  have h1:bin (f t)=bin (f u):=congrArg Prod.fst eq
  have h2:g t=g u:=congrArg Prod.snd eq
  have a:=good t ht
  have b:=good u hu
  have m:=a.diff
  rw [h2] at m
  have same:=add_right_cancel (m.trans b.diff.symm)
  have sub (i:Fin n) (hi:i∈T):f i∈bothRows p w:=mem_union_left _
      (active_mono (by decide:60<=114) ((good i hi).moves s hi miss).1)
  have fe:f t=f u:=by
    by_cases lt:f t∈U <;> by_cases lu:f u∈U <;> simp [bin,lt,lu] at h1
    · exact h1
    · exact marked.clear (mem_sdiff.mpr ⟨sub t ht,lt⟩) (mem_sdiff.mpr ⟨sub u hu,lu⟩) same
  rw [fe,h2] at a
  exact (Endpoints.determine s s ht hu a b).2
theorem Tag.moved (s:Sample p w x y) (tag:Tag p x y i) :
    0< changeDepth p i∧p i≠i:=by
  have pos:0< changeDepth p i:=by rw [tag.2.2]; exact sub_pos.mpr s.tall
  exact ⟨pos,fun e=>by simp [changeDepth,e] at pos⟩
theorem Tag.both (hp:p⁻¹=p) (s:Sample p w x y) (tag:Tag p x y i)
    (small:depth y<=60) :
    depth (p i)<=114∧p (p i)≠p i:=by
  have move:=(tag.moved s).2
  obtain ⟨le,_,d⟩:=tag
  unfold changeDepth at d
  rw [(diagonal hp).twice]
  exact ⟨by omega,move.symm⟩
theorem both_mem (w:Bool) (small:depth i<=114) (moved:p i≠i) :
    i∈bothRows p w:=by
  by_cases h:wing i=w
  · exact mem_union_left _ (active_iff.mpr ⟨h,by omega,moved⟩)
  have opp:wing i = !w:=by revert h; cases w <;> cases wing i <;> decide
  exact mem_union_right _ (active_iff.mpr ⟨opp,by omega,moved⟩)
theorem marking (hp:p⁻¹=p) (first:First p r) (w:Bool) :
    ∃ U:Finset (Fin n),Marked p w U ∧
      U.card+(activeRows p w 60).card <=
        (activeRows p (!w) 114).card+2+2*(gaps p w (r w)).card:=by
  let x:=r w
  let G:=gaps p w x
  let R:=farRows p w x 114
  let S:=farRows p w x 60
  let A:=R \ G
  let B:=S \ G
  have sub:B ⊆ A:=by
    intro a ha
    obtain ⟨hb,miss⟩:=mem_sdiff.mp ha
    obtain ⟨ne,m⟩:=mem_erase.mp hb
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,active_mono (by decide:60<=114) m⟩,miss⟩
  have tag (a:Fin n) (h:a∈A):∃ i,Tag p x a i:=by
    obtain ⟨h1,h2⟩:=mem_sdiff.mp h
    by_contra bad
    exact h2 (mem_filter.mpr ⟨h1,bad⟩)
  have:Nonempty (Fin n):=⟨x⟩
  choose! f hf using tag
  let g:=fun a=>p (f a)
  let V:=(A.image f) ∪ (B.image g)
  have sample (a:Fin n) (ha:a∈A):Sample p w x a :=
    first.sample (mem_sdiff.mp ha).1
  have shift (a:Fin n) (ha:a∈A) :
      changeDepth p (f a)=depth a-depth x:=(hf a ha).2.2
  have shift' (a:Fin n) :
      changeDepth p (g a) = -changeDepth p (f a):=by
    unfold changeDepth g
    rw [(diagonal hp).twice]
    ring
  have pos (a:Fin n) (ha:a∈A):0< changeDepth p (f a) :=
    ((hf a ha).moved (sample a ha)).1
  have inj (a:Fin n) (ha:a∈A) (b:Fin n) (hb:b∈A)
      (eq:changeDepth p (f a)=changeDepth p (f b)):a=b:=by
    rw [shift a ha,shift b hb] at eq
    exact offset_unique (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 (by omega)
  have diff (a:Fin n) (ha:a∈A) (b:Fin n) (hb:b∈B) :
      changeDepth p (f a)≠changeDepth p (g b):=by
    rw [shift']
    have:=pos a ha
    have:=pos b (sub hb)
    omega
  have size:V.card=A.card+B.card:=by
    have dis:Disjoint (A.image f) (B.image g):=by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨j,hj,eq⟩:=mem_image.mp hb
      exact diff i hi j hj (congrArg (changeDepth p) eq.symm)
    have fi:Set.InjOn f (A:Set (Fin n)) :=
      fun i hi j hj eq=>inj i hi j hj (congrArg (changeDepth p) eq)
    have gi:Set.InjOn g (B:Set (Fin n)) :=
      fun _ hi _ hj eq=>fi (sub hi) (sub hj) (p.injective eq)
    rw [show V=_ ∪ _ from rfl,card_union_of_disjoint dis,
      card_image_iff.mpr fi,card_image_iff.mpr gi]
  have inside:V ⊆ bothRows p w:=by
    intro i hi
    rcases mem_union.mp hi with a|b
    · obtain ⟨j,hj,rfl⟩:=mem_image.mp a
      have:=(hf j hj).1
      have:=(sample j hj).near
      exact both_mem _ (by omega) ((hf j hj).moved (sample j hj)).2
    obtain ⟨j,hj,rfl⟩:=mem_image.mp b
    have lim:=(active_iff.mp (mem_erase.mp (mem_sdiff.mp hj).1).2).2.1
    have rj:=sub hj
    obtain ⟨u,v⟩:=(hf j rj).both hp (sample j rj) (by omega)
    exact both_mem _ u v
  refine ⟨bothRows p w \ V,⟨?_⟩,?_⟩
  · have incl {a:Fin n} (ha:a∈bothRows p w \ (bothRows p w \ V)):a∈V:=by
      by_contra bad
      exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,bad⟩)
    intro i hi j hj eq
    rcases mem_union.mp (incl hi) with hi|hi <;> rcases mem_union.mp (incl hj) with hj|hj <;>
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hi <;> obtain ⟨b,hb,rfl⟩:=mem_image.mp hj
    · exact congrArg f (inj a ha b hb eq)
    · exact (diff a ha b hb eq).elim
    · exact (diff b hb a ha eq.symm).elim
    · rw [shift',shift',neg_inj] at eq
      exact congrArg g (inj a (sub ha) b (sub hb) eq)
  · have bound:(bothRows p w).card<=(activeRows p w 114).card +
        (activeRows p (!w) 114).card:=card_union_le _ _
    have a:(activeRows p w 114).card<=A.card+G.card+1:=by
      have e:R.card<=A.card+G.card:=by
        have:=card_sdiff_add_card_inter R G
        have d:(R ∩ G).card<=G.card:=card_le_card inter_subset_right
        unfold A
        omega
      unfold R farRows at e
      by_cases u:x∈activeRows p w 114
      · rw [card_erase_of_mem u] at e
        omega
      rw [erase_eq_of_notMem u] at e
      omega
    have b:(activeRows p w 60).card<=B.card+G.card+1:=by
      have e:S.card<=B.card+G.card:=by
        have:=card_sdiff_add_card_inter S G
        have d:(S ∩ G).card<=G.card:=card_le_card inter_subset_right
        unfold B
        omega
      unfold S farRows at e
      by_cases u:x∈activeRows p w 60
      · rw [card_erase_of_mem u] at e
        omega
      rw [erase_eq_of_notMem u] at e
      omega
    have main:=card_sdiff_add_card_eq_card inside
    change _<=(activeRows p (!w) 114).card+2+2*G.card
    omega
theorem eight_ten (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:(activeRows p (!w) 114).card<=8) :
    (activeRows p w 60).card<=10:=by
  by_contra! many
  have h8:=(card_le_card (active_mono (p:=p) (w:=!w) (by decide:60<=114))).trans few
  have h54:=(card_le_card (active_mono (p:=p) (w:=!w) (by decide:54<=60))).trans h8
  have total:=starts_card (p:=p) (w:=!w) (h:=54) (by omega)
  have stock:44+3<=(starts p (!w) 54).card:=by omega
  have supply:=(finite_scarcity hn hp best first w stock).trans
    (Nat.mul_le_mul_left _ h8)
  obtain ⟨U,marks',size⟩:=marking hp first w
  have haveGap:0<(gaps p w (r w)).card:=by omega
  have bound:U.card<=3:=by omega
  obtain ⟨y,miss⟩:=card_pos.mp haveGap
  have low:=(gap_sample first miss).supply hn hp best
  have high:=(marks'.bound hn hp first miss).trans
    (Nat.mul_le_mul (Nat.add_le_add_right bound _) h8)
  omega
end RookProof.Corner.Edge
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
def frontMoves (p:Equiv.Perm (Fin n)) (h:ℕ) :=
  univ.filter (fun i=>p i≠i∧i.val<= h)
def backMoves (p:Equiv.Perm (Fin n)) (h:ℕ) :=
  univ.filter (fun i=>p i≠i∧i.rev.val<= h)
theorem frontMoves_mono (p:Equiv.Perm (Fin n)) {h k:ℕ} (le:h<= k) :
    frontMoves p h ⊆ frontMoves p k:=by
  intro i hi
  obtain ⟨move,bound⟩:=(mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,move,bound.trans le⟩
theorem backMoves_mono (p:Equiv.Perm (Fin n)) {h k:ℕ} (le:h<= k) :
    backMoves p h ⊆ backMoves p k:=by
  intro i hi
  obtain ⟨move,bound⟩:=(mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,move,bound.trans le⟩
theorem turn_frontMoves (p:Equiv.Perm (Fin n)) (h:ℕ) :
    (frontMoves (cornerTurn p) h).card=(backMoves p h).card:=by
  have eq:frontMoves (cornerTurn p) h=(backMoves p h).image Fin.revPerm:=by
    ext i
    constructor
    · intro hi
      obtain ⟨m,b⟩:=(mem_filter.mp hi).2
      refine mem_image.mpr ⟨i.rev,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,Fin.rev_rev i⟩
      · exact (cornerTurn_fixed p i.rev).not.mp (by simpa using m)
      · rwa [Fin.rev_rev]
    · intro hi
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
      obtain ⟨m,b⟩:=(mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,(cornerTurn_fixed p j).not.mpr m,b⟩
  rw [eq,card_image_of_injective _ Fin.revPerm.injective]
theorem turn_twice (p:Equiv.Perm (Fin n)):cornerTurn (cornerTurn p)=p:=by
  ext i
  simp only [cornerTurn_apply,Fin.rev_rev]
theorem turn_backMoves (p:Equiv.Perm (Fin n)) (h:ℕ) :
    (backMoves (cornerTurn p) h).card=(frontMoves p h).card:=by
  rw [←turn_frontMoves,turn_twice]
theorem select_by_rank {S:Finset (Fin n)} {k:ℕ} (size:k<=S.card) :
    ∃ f:Fin k → Fin n,StrictMono f∧(∀ i,f i∈S) ∧
      (∀ i,i.val<=(f i).val) ∧
      ∀ (i:Fin k) (b:ℕ),i.val<(S.filter (fun j=>j.val<= b)).card →
        (f i).val<= b:=by
  let g:=S.orderEmbOfFin rfl
  let phi (i:Fin k):Fin S.card:=⟨i.val,lt_of_lt_of_le i.isLt size⟩
  let f:=fun i=>g (phi i)
  have mono:StrictMono f:=by
    intro i j h
    exact g.strictMono (show phi i< phi j from h)
  refine ⟨f,mono,fun i=>orderEmbOfFin_mem S rfl (phi i),?_,?_⟩
  · intro i
    have sub:(Iio i).image f ⊆ Iio (f i):=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
      exact mem_Iio.mpr (mono (mem_Iio.mp hx))
    have le:=card_le_card sub
    rwa [card_image_of_injective _ mono.injective,Fin.card_Iio,Fin.card_Iio] at le
  · intro i b many
    by_contra! gt
    have sub:S.filter (fun j=>j.val<= b) ⊆ (Iio (phi i)).image g:=by
      intro y hy
      obtain ⟨ys,bound⟩:=mem_filter.mp hy
      have h:y∈univ.image g:=by
        rw [show univ.image g=S from image_orderEmbOfFin_univ S rfl]
        exact ys
      obtain ⟨x,_,rfl⟩:=mem_image.mp h
      have less:g x< g (phi i):=show (g x).val<(f i).val from lt_of_le_of_lt bound gt
      exact mem_image.mpr ⟨x,mem_Iio.mpr (g.lt_iff_lt.mp less),rfl⟩
    have le:=(card_le_card sub).trans card_image_le
    rw [Fin.card_Iio] at le
    exact many.not_ge le
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
theorem sparse_anchors {m k h α:ℕ} (hn:h< n)
    (fits:m+k<= h+1) (few:(frontMoves p h).card<= m)
    (initial:∀ i:Fin n,i.val<α → p i=i) :
    ∃ f:Fin k → Fin n,StrictMono f∧(∀ i,p (f i)=f i) ∧
      (∀ i,(f i).val<= m+i.val)∧∀ i,i.val<α → (f i).val=i.val:=by
  let S:=univ.filter (fun i=>p i=i)
  have precount (b:ℕ) (bh:b<= h) :
      b+1<=(S.filter (fun i=>i.val<= b)).card+m:=by
    let c:Fin n:=⟨b,by omega⟩
    have sub:Iic c ⊆ S.filter (fun i=>i.val<= b) ∪ frontMoves p h:=by
      intro i hi
      have ib:i.val<= b:=show i<= c from mem_Iic.mp hi
      by_cases fix:p i=i
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fix⟩,ib⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fix,ib.trans bh⟩)
    have le:=(card_le_card sub).trans (card_union_le _ _)
    rw [Fin.card_Iic] at le
    exact le.trans (Nat.add_le_add_left few _)
  have size:k<=S.card:=by
    have le:=(precount h le_rfl).trans
      (Nat.add_le_add_right (card_filter_le S (fun i=>i.val<= h)) m)
    omega
  obtain ⟨f,mono,mem,lo,hi⟩:=select_by_rank size
  refine ⟨f,mono,fun i=>(mem_filter.mp (mem i)).2,?_,?_⟩
  · intro i
    exact hi i _ (by have:=precount (m+i.val) (by omega); omega)
  · intro i lt
    let c:Fin n:=⟨i.val,by omega⟩
    have sub:Iic c ⊆ S.filter (fun j=>j.val<= i.val):=by
      intro j hj
      have le:j.val<= i.val:=show j<= c from mem_Iic.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,initial j (lt_of_le_of_lt le lt)⟩,le⟩
    have le:=card_le_card sub
    rw [Fin.card_Iic] at le
    exact le_antisymm (hi i _ le) (lo i)
theorem sparse_opposite_47 (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {a:Fin n} {α:ℕ} (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i)
    (ha6:a.val<=6) (alpha6:α<=6) (near:a.val<=α+3)
    (fixed:∀ j:Fin n,j.rev.val<α → p j=j)
    (few:(backMoves p 114).card<=26) :
    (frontMoves p 200).card+α<=47:=by
  rw [←turn_frontMoves] at few
  have precount (j:Fin n) (hj:j.val<α):cornerTurn p j=j:=by
    have h:=(cornerTurn_fixed p j.rev).mpr (fixed _ (by rwa [Fin.rev_rev]))
    rwa [Fin.rev_rev] at h
  obtain ⟨g,mono,fix,up,start⟩ :=
    sparse_anchors (k:=14) (by omega) (by omega) few precount
  let f (i:Fin 14):=(g i).rev
  have anchors (i:Fin 14):p (f i)=f i:=by
    exact (cornerTurn_fixed p (f i)).mp (by simp only [f,Fin.rev_rev,fix])
  let N:ℤ:=(n:ℤ)-1
  have dep (i:Fin 14):N-(f i:ℤ)=(g i:ℤ):=by
    unfold N f
    rw [Fin.val_rev]
    omega
  let B:=(frontMoves p 200).erase a
  have moves (b:Fin n) (hb:b∈B):a< b∧p b≠b:=by
    obtain ⟨ne,h⟩:=mem_erase.mp hb
    have move:=(mem_filter.mp h).2.1
    exact ⟨lt_of_le_of_ne (first _ move) ne.symm,move⟩
  have strip (b:Fin n) (hb:b∈B):b.val<=200 :=
    (mem_filter.mp (mem_erase.mp hb).2).2.2
  have hN:(n:ℤ)=N+1:=by unfold N; omega
  have lim:=fourteenOrdered hN (by omega) hp best ha ha6 near alpha6 B moves strip f
    (Fin.revPerm.injective.comp mono.injective) anchors
    (fun i=>by rw [dep]; have:=up i; omega)
    (fun i hi=>by rw [dep]; have:=start i hi; omega)
  have mem:a∈frontMoves p 200:=mem_filter.mpr ⟨mem_univ _,ha,by omega⟩
  have sz:B.card+1=(frontMoves p 200).card:=card_erase_add_one mem
  omega
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
theorem sparse_gaps {W m d:ℕ} {B:Finset ℕ} (few:B.card<= m)
    (width:4*m<=W) (gap:d+m<=W) :
    ∃ x:ℕ,x+d<=W∧x ∉ B∧x+d ∉ B:=by
  let C:=range (W+1-d)
  let D:=(C \ B).image (fun x=>x+d)
  have inj:Function.Injective (fun x:ℕ=>x+d):=fun _ _ eq=>Nat.add_right_cancel eq
  have dc:D.card=(C \ B).card:=card_image_of_injective _ inj
  have cc:C.card=W+1-d:=card_range _
  have count:=card_sdiff_add_card_inter C B
  by_contra! bad
  have sub:D ⊆ B:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨hc,hb⟩:=mem_sdiff.mp hx
    have lt:=mem_range.mp hc
    exact bad x (by omega) hb
  by_cases short:2*d<=W
  · have le:=card_le_card sub
    have lim:(C ∩ B).card<=B.card:=card_le_card inter_subset_right
    omega
  · have dis:Disjoint D (C ∩ B):=by
      refine disjoint_left.mpr ?_
      intro y hy hi
      obtain ⟨x,_,rfl⟩:=mem_image.mp hy
      have:=mem_range.mp (mem_inter.mp hi).1
      omega
    have le:(D ∪ (C ∩ B)).card<=B.card :=
      card_le_card (union_subset sub inter_subset_right)
    rw [card_union_of_disjoint dis] at le
    omega
theorem front_fixed_gap {W m d:ℕ} (hn:W< n) (few:(frontMoves p W).card<= m)
    (width:4*m<=W) (gap:d+m<=W) :
    ∃ i j:Fin n,p i=i∧p j=j∧i.val+d=j.val∧j.val<=W:=by
  let B:=(frontMoves p W).image Fin.val
  have small:B.card<= m:=card_image_le.trans few
  obtain ⟨x,le,hx,hy⟩:=sparse_gaps small width gap
  have fix (i:Fin n) (h:i.val<=W) (ok:i.val ∉ B):p i=i:=by
    by_contra! move
    exact ok (mem_image_of_mem Fin.val (mem_filter.mpr ⟨mem_univ _,move,h⟩))
  let i:Fin n:=⟨x,by omega⟩
  let j:Fin n:=⟨x+d,by omega⟩
  exact ⟨i,j,fix i (show x<=W by omega) hx,fix j le hy,rfl,le⟩
def protectedGaps (p:Equiv.Perm (Fin n)) (w:ℕ) :=
  ∀ d:ℕ,1<= d → d<= w →
    ∃ i j:Fin n,p i=i∧p j=j∧i.val+d=j.val
theorem front_protect {W m:ℕ} (hn:W< n) (few:(frontMoves p W).card<= m)
    (width:4*m<=W):protectedGaps p (W-m):=by
  intro d _ gap
  obtain ⟨i,j,fi,fj,diff,_⟩:=front_fixed_gap (d:=d) hn few width (by omega)
  exact ⟨i,j,fi,fj,diff⟩
theorem protectedGaps.turn {w:ℕ} (h:protectedGaps (cornerTurn p) w) :
    protectedGaps p w:=by
  intro d hd low
  obtain ⟨i,j,fi,fj,eq⟩:=h d hd low
  refine ⟨j.rev,i.rev,(cornerTurn_fixed p j.rev).mp (by simpa using fj),
    (cornerTurn_fixed p i.rev).mp (by simpa using fi),?_⟩
  rw [Fin.val_rev,Fin.val_rev]
  omega
theorem back_protect {W m:ℕ} (hn:W< n) (few:(backMoves p W).card<= m)
    (width:4*m<=W):protectedGaps p (W-m):=by
  rw [←turn_frontMoves] at few
  exact (front_protect hn few width).turn
theorem protectedGaps.safe {w:ℕ} (h:protectedGaps p w)
    (hp:p⁻¹=p) {x:Fin n} (move:p x≠x)
    (small : |(p x:ℤ)-x| <= w):safeCycle p x:=by
  let d := |(p x:ℤ)-x|.toNat
  have val:(d:ℤ) = |(p x:ℤ)-x| := Int.toNat_of_nonneg (abs_nonneg _)
  have pos:1<= d:=by
    rcases le_total (p x:ℤ) x with a|a
    · rw [abs_of_nonpos (by omega:(p x:ℤ)-x<=0)] at val
      omega
    · rw [abs_of_nonneg (by omega:0<=(p x:ℤ)-x)] at val
      omega
  obtain ⟨i,j,fi,fj,diff⟩:=h d pos (by omega)
  refine ⟨i,j,fi,fj,by omega,?_⟩
  have a:((j:ℤ)-i)^2=((p x:ℤ)-x)^2:=by
    rw [show (j:ℤ)-i=d by omega,val,sq_abs]
  rw [len,len,fi,fj,(diagonal hp).twice]
  nlinarith only [a]
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
theorem sparse_opposite_47_right (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {b:Fin n} {α:ℕ} (hb:p b≠b)
    (last:∀ i,p i≠i → i<= b)
    (hb6:b.rev.val<=6) (alpha6:α<=6) (near:b.rev.val<=α+3)
    (fixed:∀ j:Fin n,j.val<α → p j=j)
    (few:(frontMoves p 114).card<=26) :
    (backMoves p 200).card+α<=47:=by
  rw [←turn_frontMoves]
  rw [←turn_backMoves] at few
  refine sparse_opposite_47 hn (cornerTurn_inv hp) (cornerTurn_best best)
    ((cornerTurn_fixed p b).not.mpr hb) ?_ hb6 alpha6 near ?_ few
  · intro i mi
    have m:p i.rev≠i.rev :=
      (cornerTurn_fixed p i.rev).not.mp (by simpa using mi)
    have le:=last i.rev m
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
  · intro j hj
    have fix:=(cornerTurn_fixed p j.rev).mpr (fixed j.rev hj)
    rwa [Fin.rev_rev] at fix
structure StripBounds (p:Equiv.Perm (Fin n)) (a b:Fin n):Prop where
  left:(frontMoves p 114).card+b.rev.val<=47
  right:(backMoves p 114).card+a.val<=47
  large:((frontMoves p 114).card<=26∧(backMoves p 200).card+a.val<=47) ∨
    ((backMoves p 114).card<=26∧(frontMoves p 200).card+b.rev.val<=47)
  protected_rows:protectedGaps p 153
theorem both_strips (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {a b:Fin n} (ha:p a≠a) (hb:p b≠b)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<= b)
    (ha6:a.val<=6) (hb6:b.rev.val<=6)
    (nearA:a.val<= b.rev.val+3) (nearB:b.rev.val<= a.val+3)
    (few:(frontMoves p 114).card<=26∨(backMoves p 114).card<=26) :
    StripBounds p a b:=by
  rcases few with l | r
  · have fixed (j:Fin n) (hj:j.val< a.val):p j=j:=by
      by_contra m
      have le:=first j m
      omega
    have lim:=sparse_opposite_47_right hn hp best hb last hb6 ha6 nearB fixed l
    have sm:=card_le_card (backMoves_mono p (show 114<=200 by omega))
    refine ⟨by omega,by omega,.inl ⟨l,lim⟩,?_⟩
    exact back_protect (W:=200) (m:=47) (by omega) (by omega) (by omega)
  · have fixed (j:Fin n) (hj:j.rev.val< b.rev.val):p j=j:=by
      by_contra m
      have le:=last j m
      rw [Fin.val_rev,Fin.val_rev] at hj
      omega
    have lim:=sparse_opposite_47 hn hp best ha first ha6 hb6 nearA fixed r
    have sm:=card_le_card (frontMoves_mono p (show 114<=200 by omega))
    refine ⟨by omega,by omega,.inr ⟨r,lim⟩,?_⟩
    exact front_protect (W:=200) (m:=47) (by omega) (by omega) (by omega)
end RookProof
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
theorem first_depth (first:First p r):depth (r true)=(r true:ℤ) :=
  depth_left (first.which true)
theorem last_depth (first:First p r):depth (r false)=((r false).rev:ℤ):=by
  rw [depth_right (first.which false),Fin.val_rev]
  unfold side
  omega
theorem First.front (first:First p r) (i:Fin n) (m:p i≠i):r true<= i:=by
  have le:=first.least i m
  unfold offset at le
  have a:=first.which true
  cases e:wing i
  · simp only [wing,decide_eq_true_eq] at a
    simp only [wing,decide_eq_false_iff_not] at e
    omega
  · rw [e,first_depth first,depth_left e] at le
    omega
theorem First.back (first:First p r) (i:Fin n) (m:p i≠i):i<= r false:=by
  have le:=first.least i m
  unfold offset at le
  have a:=first.which false
  cases e:wing i
  · rw [e,depth_right e,depth_right a] at le
    omega
  · simp only [wing,decide_eq_false_iff_not] at a
    simp only [wing,decide_eq_true_eq] at e
    omega
theorem mobile_left (hn:8001<= n) (p:Equiv.Perm (Fin n)) :
    mobile p true=frontMoves p 114:=by
  ext i
  unfold mobile strip frontMoves
  rw [mem_filter,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨_,w,h⟩,m⟩
    rw [depth_left w] at h
    exact ⟨mem_univ _,m,by omega⟩
  · rintro ⟨_,m,h⟩
    have w:wing i=true:=decide_eq_true (by unfold side; omega)
    exact ⟨⟨mem_univ _,w,by rw [depth_left w]; omega⟩,m⟩
theorem mobile_right (hn:8001<= n) (p:Equiv.Perm (Fin n)) :
    mobile p false=backMoves p 114:=by
  ext i
  unfold mobile strip backMoves
  rw [mem_filter,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨_,w,h⟩,m⟩
    rw [depth_right w] at h
    unfold side at h
    exact ⟨mem_univ _,m,by rw [Fin.val_rev]; omega⟩
  · rintro ⟨_,m,h⟩
    rw [Fin.val_rev] at h
    have w:wing i=false:=decide_eq_false (by unfold side; omega)
    exact ⟨⟨mem_univ _,w,by rw [depth_right w]; unfold side; omega⟩,m⟩
theorem First.strips (first:First p r) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n)
    (near : |depth (r true)-depth (r false)| <= 3)
    (few:∃ w:Bool,(mobile p w).card<=26) :
    StripBounds p (r true) (r false):=by
  rw [first_depth first,last_depth first,abs_le] at near
  have a:=first.near true
  have b:=first.near false
  rw [first_depth first] at a
  rw [last_depth first] at b
  refine both_strips hn hp best (first.moves true) (first.moves false)
    first.front first.back (by omega) (by omega) (by omega) (by omega) ?_
  obtain ⟨w,h⟩:=few
  cases w
  · exact .inr (by rwa [←mobile_right hn])
  · exact .inl (by rwa [←mobile_left hn])
theorem First.cross_bounds (first:First p r) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n)
    (near : |depth (r true)-depth (r false)| <= 3)
    (few:∃ w:Bool,(mobile p w).card<=26) :
    (∀ w:Bool,((mobile p w).card:ℤ)+depth (r (!w))<=47) ∧
    protectedGaps p 153 ∧
    ∀ x:Fin n,p x≠x → |(p x:ℤ)-x| <= 153 → safeCycle p x:=by
  have b:=first.strips hn hp best near few
  refine ⟨?_,b.protected_rows,fun _ h d=>b.protected_rows.safe hp h d⟩
  intro w
  cases w
  · rw [mobile_right hn,Bool.not_false,first_depth first]
    have:=b.right
    omega
  · rw [mobile_left hn,Bool.not_true,last_depth first]
    have:=b.left
    omega
end RookProof.Corner.Edge
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)}
theorem corner295 {N x y:ℤ} (hn:8000<=N)
    (hx:0<= x) (lo:x<= y) (small:x<=45) (gap:y-x<=250) :
    CornerBounds N x y:=by
  refine ⟨hx,by omega,by omega,?_,?_⟩
  · have le:(x+2)*(y+2)<=(47:ℤ)*297 :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  · have le:=pow_le_pow_left₀ (sub_nonneg.mpr lo) gap 2
    nlinarith only [le,small,gap,hn]
theorem long_transfer (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {a:Fin n} {α m:ℕ} (ha:p a≠a) (first:∀ i,p i≠i → a<= i)
    (ha6:a.val<=6) (alpha6:α<=6)
    (fixed:∀ j:Fin n,j.rev.val<α → p j=j)
    (few:(backMoves p 114).card<= m) (sm:m<=26) :
    11*(frontMoves p (a.val+250)).card+m*α<=14*a.val+116+14*m:=by
  rw [←turn_frontMoves] at few
  have quiet (j:Fin n) (hj:j.val<α):cornerTurn p j=j:=by
    have h:=(cornerTurn_fixed p j.rev).mpr (fixed _ (by rwa [Fin.rev_rev]))
    rwa [Fin.rev_rev] at h
  obtain ⟨g,mono,fix,up,start⟩ :=
    sparse_anchors (k:=14) (by omega) (by omega) few quiet
  let f (i:Fin 14):=(g i).rev
  have inj:Function.Injective f:=Fin.revPerm.injective.comp mono.injective
  let T:=univ.image f
  have anchors (j:Fin n) (hj:j∈T):p j=j:=by
    obtain ⟨i,_,rfl⟩:=mem_image.mp hj
    exact (cornerTurn_fixed p (f i)).mp (by simp only [f,Fin.rev_rev,fix])
  let N:ℤ:=(n:ℤ)-1
  have hN:(n:ℤ)=N+1:=by unfold N; omega
  have dep (i:Fin 14):N-(f i:ℤ)=(g i:ℤ):=by
    unfold N f
    rw [Fin.val_rev]
    omega
  have size:T.card=14:=by
    unfold T
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have bound (t:Fin n) (ht:t∈T):N-(t:ℤ)<=39:=by
    obtain ⟨i,_,rfl⟩:=mem_image.mp ht
    rw [dep]
    have:=up i
    omega
  let B:=(frontMoves p (a.val+250)).erase a
  have moves (b:Fin n) (hb:b∈B):a< b∧p b≠b:=by
    obtain ⟨ne,h⟩:=mem_erase.mp hb
    have move:=(mem_filter.mp h).2.1
    exact ⟨lt_of_le_of_ne (first _ move) ne.symm,move⟩
  have strip (b:Fin n) (hb:b∈B):b.val<= a.val+250 :=
    (mem_filter.mp (mem_erase.mp hb).2).2.2
  have budget:=fixedProbeBudget hN hp best ha B T moves anchors
    (fun b hb t ht=>by
      have:=strip b hb
      have:=bound t ht
      omega)
    (fun b hb t ht=>by
      have:=strip b hb
      have:=bound t ht
      have:=(moves b hb).1
      exact corner295 (by omega) (by omega) (by omega) (by omega) (by omega))
  have correction:(∑ i:Fin 14,if i.val<α then m else 0)=m*α:=by
    rw [←sum_filter]
    let c:Fin 14:=⟨α,by omega⟩
    have eq:(univ.filter (fun i:Fin 14=>i.val<α))=Iio c:=by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      rfl
    rw [eq,sum_const,Fin.card_Iio,smul_eq_mul]
    exact Nat.mul_comm _ _
  have sum:(∑ t∈T,(((a:ℤ)+(N-t)).toNat+1))+m*α <=
      14*(a.val+1+m)+91:=by
    have total:(∑ i:Fin 14,((a.val+1+m)+i.val))=14*(a.val+1+m)+91:=by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun i=>i) 14,sum_range_id,smul_eq_mul]
    unfold T
    rw [sum_image inj.injOn,←correction,←sum_add_distrib,←total]
    refine sum_le_sum ?_
    intro i _
    rw [dep]
    split
    · rename_i h
      have:=start i h
      omega
    · have:=up i
      omega
  have mem:a∈frontMoves p (a.val+250):=mem_filter.mpr ⟨mem_univ _,ha,by omega⟩
  have sz:B.card+1=(frontMoves p (a.val+250)).card:=card_erase_add_one mem
  rw [size] at budget
  omega
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a b:Fin n}
structure NearStarts (p:Equiv.Perm (Fin n)) (a b:Fin n):Prop where
  left:p a≠a
  right:p b≠b
  first:∀ i,p i≠i → a<= i
  last:∀ i,p i≠i → i<= b
  left6:a.val<=6
  right6:b.rev.val<=6
  closeLeft:a.val<= b.rev.val+3
  closeRight:b.rev.val<= a.val+3
theorem NearStarts.turn (h:NearStarts p a b) :
    NearStarts (cornerTurn p) b.rev a.rev:=by
  refine ⟨(cornerTurn_fixed p b).not.mpr h.right,(cornerTurn_fixed p a).not.mpr h.left,
    ?_,?_,h.right6,by rw [Fin.rev_rev]; exact h.left6,
    by rw [Fin.rev_rev]; exact h.closeRight,by rw [Fin.rev_rev]; exact h.closeLeft⟩
  · intro i hi
    have le:=h.last i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using hi))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
  · intro i hi
    have le:=h.first i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using hi))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
theorem NearStarts.forward (h:NearStarts p a b)
    (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {m:ℕ} (few:(backMoves p 114).card<= m) (sm:m<=26) :
    11*(frontMoves p (a.val+250)).card+m*b.rev.val<=14*a.val+116+14*m:=by
  refine long_transfer hn hp best h.left h.first h.left6 h.right6 ?_ few sm
  intro j hj
  by_contra mv
  have le:=h.last _ mv
  rw [Fin.val_rev,Fin.val_rev] at hj
  omega
theorem NearStarts.backward (h:NearStarts p a b)
    (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {m:ℕ} (few:(frontMoves p 114).card<= m) (sm:m<=26) :
    11*(backMoves p (b.rev.val+250)).card+m*a.val<=14*b.rev.val+116+14*m:=by
  rw [←turn_backMoves] at few
  have le:=h.turn.forward hn (cornerTurn_inv hp) (cornerTurn_best best) few sm
  rwa [turn_frontMoves,Fin.rev_rev] at le
theorem NearStarts.extended (h:NearStarts p a b)
    (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (few:(frontMoves p 114).card<=26∨(backMoves p 114).card<=26) :
    (((frontMoves p 114).card<=26 ∧
        (backMoves p (b.rev.val+250)).card+a.val<=47) ∨
      ((backMoves p 114).card<=26 ∧
        (frontMoves p (a.val+250)).card+b.rev.val<=47)) ∧
    protectedGaps p (203+a.val+b.rev.val):=by
  have:=h.closeLeft
  have:=h.closeRight
  have:=h.left6
  have:=h.right6
  rcases few with l|r
  · have lim:=h.backward hn hp best l le_rfl
    refine ⟨.inl ⟨l,by omega⟩,?_⟩
    rw [show 203+a.val+b.rev.val=b.rev.val+250-(47-a.val) by omega]
    exact back_protect (by omega) (by omega) (by omega)
  · have lim:=h.forward hn hp best r le_rfl
    refine ⟨.inr ⟨r,by omega⟩,?_⟩
    rw [show 203+a.val+b.rev.val=a.val+250-(47-b.rev.val) by omega]
    exact front_protect (by omega) (by omega) (by omega)
namespace Corner.Edge
theorem First.nearStarts {r:Bool → Fin n} (first:First p r)
    (near : |depth (r true)-depth (r false)| <= 3) :
    NearStarts p (r true) (r false):=by
  rw [first_depth first,last_depth first,abs_le] at near
  have a:=first.near true
  have b:=first.near false
  rw [first_depth first] at a
  rw [last_depth first] at b
  exact ⟨first.moves true,first.moves false,first.front,first.back,
    by omega,by omega,by omega,by omega⟩
theorem First.protect203 {r:Bool → Fin n} (first:First p r)
    (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (near : |depth (r true)-depth (r false)| <= 3)
    (few:∃ w:Bool,(mobile p w).card<=26) :
    protectedGaps p (203+(r true).val+(r false).rev.val):=by
  apply ((first.nearStarts near).extended hn hp best ?_).2
  obtain ⟨w,h⟩:=few
  cases w
  · exact .inr (by rwa [←mobile_right hn])
  · exact .inl (by rwa [←mobile_left hn])
end Corner.Edge
end RookProof
namespace RookProof
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a b:Fin n}
theorem wide_start_pair (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (ha:p a≠a) (hb:p b≠b)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<= b)
    (ha3:a.val<=3) (hb4:4<= b.rev.val) (hb6:b.rev.val<=6) :
    (frontMoves p 250).card<=8∧(backMoves p 250).card<=28 ∧
      protectedGaps p 242:=by
  let N:ℤ:=(n:ℤ)-1
  have eq:(n:ℤ)=N+1:=by unfold N; omega
  have fix (j:Fin n) (hj:N-(j:ℤ)<=3):p j=j:=by
    by_contra m
    have le:=last _ m
    rw [Fin.val_rev] at hb4
    omega
  have few:=atMostEightNear eq (by omega) hp best ha ha3 first fix
    (frontMoves p 250) (fun _ h=>(mem_filter.mp h).2.1)
    (fun i h=>by have:=(mem_filter.mp h).2.2; omega)
  have last' (i:Fin n) (m:cornerTurn p i≠i):b.rev<= i:=by
    have le:=last i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using m))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
  have small:(backMoves (cornerTurn p) 114).card<=8:=by
    rw [turn_backMoves]
    exact (card_le_card (frontMoves_mono p (by omega))).trans few
  have bound:=long_transfer (α:=0) hn (cornerTurn_inv hp) (cornerTurn_best best)
    ((cornerTurn_fixed p b).not.mpr hb) last' hb6 (by omega)
    (fun _ h=>by omega) small (by omega)
  rw [turn_frontMoves] at bound
  have shrink:=card_le_card (backMoves_mono p (show 250<= b.rev.val+250 by omega))
  exact ⟨few,by omega,front_protect (by omega) few (by omega)⟩
theorem wide_start_pair_right (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (ha:p a≠a) (hb:p b≠b)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<= b)
    (hb3:b.rev.val<=3) (ha4:4<= a.val) (ha6:a.val<=6) :
    (backMoves p 250).card<=8∧(frontMoves p 250).card<=28 ∧
      protectedGaps p 242:=by
  have left (i:Fin n) (hi:cornerTurn p i≠i):b.rev<= i:=by
    have le:=last i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using hi))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
  have right (i:Fin n) (hi:cornerTurn p i≠i):i<= a.rev:=by
    have le:=first i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using hi))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
  obtain ⟨l,r,pro⟩:=wide_start_pair hn (cornerTurn_inv hp) (cornerTurn_best best)
    ((cornerTurn_fixed p b).not.mpr hb) ((cornerTurn_fixed p a).not.mpr ha)
    left right hb3 (by rwa [Fin.rev_rev]) (by rwa [Fin.rev_rev])
  rw [turn_frontMoves] at l
  rw [turn_backMoves] at r
  exact ⟨l,r,pro.turn⟩
end RookProof
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
theorem First.full_cross (first:First p r)
    (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    (∀ w:Bool,((mobile p w).card:ℤ)+depth (r (!w))<=47) ∧
    protectedGaps p 203:=by
  have shallow:∀ w,∃ i∈strip n w 6,p i≠i:=fun w =>
    ⟨r w,mem_filter.mpr ⟨mem_univ _,first.which w,first.near w⟩,first.moves w⟩
  have few:∃ w,(mobile p w).card<=26 :=
    edge_26 hn hp best (close_diagonal hn hp best) shallow
  by_cases near : |depth (r true)-depth (r false)| <= 3
  · have cross:=(first.cross_bounds hn hp best near few).1
    have pro:=first.protect203 hn hp best near few
    exact ⟨cross,fun d hd le=>pro d hd (by omega)⟩
  have a:=first.near true
  have b:=first.near false
  rw [first_depth first,last_depth first,abs_le] at near
  rw [first_depth first] at a
  rw [last_depth first] at b
  have limits:(frontMoves p 250).card<=28 ∧
      (backMoves p 250).card<=28∧protectedGaps p 242:=by
    by_cases h:4<=(r false).rev.val
    · obtain ⟨l,r',pro⟩:=wide_start_pair hn hp best (first.moves true)
        (first.moves false) first.front first.back (by omega) h (by omega)
      exact ⟨by omega,r',pro⟩
    · obtain ⟨l,r',pro⟩:=wide_start_pair_right hn hp best (first.moves true)
        (first.moves false) first.front first.back (by omega) (by omega) (by omega)
      exact ⟨r',by omega,pro⟩
  refine ⟨?_,fun d hd le=>limits.2.2 d hd (by omega)⟩
  intro w
  cases w
  · rw [mobile_right hn,Bool.not_false,first_depth first]
    have:=(card_le_card (backMoves_mono p (show 114<=250 by omega))).trans limits.2.1
    omega
  · rw [mobile_left hn,Bool.not_true,last_depth first]
    have:=(card_le_card (frontMoves_mono p (show 114<=250 by omega))).trans limits.1
    omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a b:Fin n} {S:Finset (Fin n)}
theorem sparse_safe {m L:ℕ} (hn:L< n) (hp:p⁻¹=p)
    (ord:a< p a) (d:(p a).val-a.val+2*m<=L)
    (few:((univ.filter fun i:Fin n=>i.val<=L∧p i≠i)).card<= m) :
    safeCycle p a:=by
  let f (x:Fin (2*m+1)):Fin n:=⟨x.val,by omega⟩
  let g (x:Fin (2*m+1)):Fin n:=⟨x.val+((p a).val-a.val),by omega⟩
  have bound (u:Fin (2*m+1) → Fin n) (inj:Function.Injective u)
      (low:∀ x,(u x).val<=L):(univ.filter fun x=>p (u x)≠u x).card<= m:=by
    rw [← card_image_of_injective _ inj]
    refine le_trans (card_le_card ?_) few
    intro i hi
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,low x,(mem_filter.mp hx).2⟩
  have fixed:∃ x,p (f x)=f x∧p (g x)=g x:=by
    by_contra! bad
    let F:=univ.filter fun x=>p (f x)≠f x
    let G:=univ.filter fun x=>p (g x)≠g x
    have all:univ ⊆ F ∪ G:=by
      intro x hx
      by_cases h:p (f x)=f x
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,bad x h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    have le:=(card_le_card all).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at le
    have hf:F.card<= m:=bound f (fun i j eq=>Fin.ext (congrArg (@Fin.val n) eq))
      (fun x=>by dsimp [f]; omega)
    have hg:G.card<= m:=bound g (by
      intro i j eq
      have:=congrArg Fin.val eq
      dsimp [g] at this
      omega) (fun x=>by dsimp [g]; omega)
    omega
  obtain ⟨x,hf,hg⟩:=fixed
  have diff:(f x:ℤ)-g x=(a:ℤ)-p a:=by dsimp [f,g]; omega
  refine ⟨f x,g x,hf,hg,?_,?_⟩
  · intro eq
    rw [eq] at diff
    omega
  · rw [len,len,hf,hg,diff,(diagonal hp).twice]
    ring
theorem eight_start (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (ha:p a≠a) (first:∀ i,p i≠i → a<= i)
    (far:∀ i,p i≠i → i.val+a.val< n)
    (last:∀ i:Fin n,n<= i.val+4 → p i=i)
    (moves:∀ i∈S,p i≠i) (rows:∀ i∈S,i.val<=114) :
    S.card<=8:=by
  by_contra! many
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
  have low:a.val<=114:=le_trans (first x (moves x hx)) (rows x hx)
  let N:=(n:ℤ)-1
  have nN:(n:ℤ)=N+1:=by unfold N; omega
  have far' (i) (hi:p i≠i):(i:ℤ)<=N-a:=by have:=far i hi; omega
  have last' (i:Fin n) (hi:N-(i:ℤ)<=3):p i=i:=last i (by omega)
  have bounds (i) (hi:i∈S) (t:ℤ) (t0:0<= t) (t3:t<=3) :
      CornerBounds (N-a) t (t+((i:ℤ)-a)):=by
    have:=first i (moves i hi)
    have:=rows i hi
    exact cornerEnd (by omega) t0 (by omega) (by omega) (by omega)
  have unprotected:¬ safeCycle p a:=by
    intro safe
    have le:=threeCount nN (by omega) hp best ha first far'
      (fun i hi=>last' i (by omega)) S moves (fun _ _ _ => .inl safe)
      (fun i hi t ht hu=>bounds i hi t ht (by omega))
    omega
  have high:114<(p a).val:=by
    by_contra! short
    apply unprotected
    have mov:p (p a)≠p a:=p.injective.ne ha
    have lt:=lt_of_le_of_ne (first _ mov) ha.symm
    refine sparse_safe (m:=9) (L:=170) (by omega) hp lt (by omega) ?_
    exact atMostNineFromStart nN (by omega) hp best ha first far' last' _
      (fun _ hi=>(mem_filter.mp hi).2.2)
      (fun _ hi=>by have:=(mem_filter.mp hi).2.1; omega)
  let A:Fin n:=⟨a.val+3,by omega⟩
  let B:Fin n:=⟨n-a.val-4,by omega⟩
  let C:Fin n:=⟨n-a.val-1,by omega⟩
  let K:=Ioc a A ∪ Icc B C
  have hk:K.card<=7:=by
    refine le_trans (card_union_le _ _) ?_
    rw [Fin.card_Ioc,Fin.card_Icc]
    dsimp [A,B,C]
    omega
  let next (z:Fin n):ℤ:=(a:ℤ) + |(p z:ℤ)-z|
  have sub:S.image (fun i:Fin n=>(i:ℤ)) ⊆ insert (a:ℤ) (K.image next):=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hd
    by_cases same:a=i
    · exact mem_insert.mpr (.inl (by rw [same]))
    have mi:=moves i hi
    have lt:=lt_of_le_of_ne (first _ mi) same
    obtain ⟨z,hz,hs⟩:=fourCycle nN (by omega) hp best ha mi lt first far' last' (bounds i hi)
    have left:=first z hz
    have right:=far z hz
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨z,?_,?_⟩))
    · rcases hs with hl | hr
      · have diff:a≠z:=by
          rintro rfl
          have:=rows i hi
          omega
        exact mem_union_left _ (mem_Ioc.mpr ⟨lt_of_le_of_ne left diff,show z.val<= a.val+3 by omega⟩)
      exact mem_union_right _ (mem_Icc.mpr ⟨show n-a.val-4<= z.val by omega,show z.val<= n-a.val-1 by omega⟩)
    · unfold next
      rcases hs with hl | hr
      · rw [abs_of_nonneg (by omega)]
        omega
      rw [abs_of_nonpos (by omega)]
      omega
  have le:=(card_le_card sub).trans (card_insert_le _ _)
  have inj:Function.Injective (fun i:Fin n=>(i:ℤ)):=by intro i j h; dsimp at h; omega
  rw [card_image_of_injective _ inj] at le
  have sm:(K.image next).card<=7:=card_image_le.trans hk
  omega
theorem eight_outermost (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (ha:p a≠a) (least:∀ i,p i≠i → depth a<= depth i)
    (last:∀ i∈strip n (!wing a) 3,p i=i) :
    (mobile p (wing a)).card<=8:=by
  cases w:wing a with
  | true =>
    rw [w] at last
    have bounds (i) (hi:p i≠i):a<= i∧i.val+a.val< n:=by
      have h:=least i hi
      rw [depth_left w] at h
      unfold depth side at h
      omega
    refine eight_start hn hp best ha (fun i hi=>(bounds i hi).1)
      (fun i hi=>(bounds i hi).2) ?_ (fun i hi=>(mem_filter.mp hi).2) ?_
    · intro i hi
      apply last
      simp only [strip,mem_filter,mem_univ,true_and,wing,depth,
        Bool.not_true]
      rw [decide_eq_false_iff_not]
      unfold side
      omega
    · intro i hi
      obtain ⟨hs,le⟩:=(mem_filter.mp (mem_filter.mp hi).1).2
      rw [depth_left hs] at le
      omega
  | false =>
    rw [w] at last
    have rev (i) (hi:cornerTurn p i≠i):p i.rev≠i.rev:=by
      exact (cornerTurn_fixed p i.rev).not.mp (by simpa using hi)
    have bounds (i) (hi:cornerTurn p i≠i):a.rev<= i∧i.val+a.rev.val< n:=by
      have h:=least i.rev (rev i hi)
      rw [depth_right w] at h
      simp only [depth,side,Fin.val_rev] at h
      rw [Fin.le_def,Fin.val_rev]
      omega
    rw [← card_image_of_injective _ Fin.revPerm.injective]
    refine eight_start hn (cornerTurn_inv hp) (cornerTurn_best best)
      ((cornerTurn_fixed p a).not.mpr ha) (fun i hi=>(bounds i hi).1)
      (fun i hi=>(bounds i hi).2) ?_ ?_ ?_
    · intro i hi
      rw [cornerTurn_apply,last i.rev,Fin.rev_rev]
      simp only [strip,mem_filter,mem_univ,true_and,wing,depth,
        Bool.not_false]
      rw [decide_eq_true_eq,Fin.val_rev]
      unfold side
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
      exact (cornerTurn_fixed p j).not.mpr (mem_filter.mp hj).2
    · intro i hi
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
      obtain ⟨hs,le⟩:=(mem_filter.mp (mem_filter.mp hj).1).2
      rw [depth_right hs] at le
      unfold side at le
      rw [Fin.revPerm_apply,Fin.val_rev]
      omega
theorem edge_3 (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (many:∀ w,9<=(mobile p w).card) :
    ∀ w,∃ i∈strip n w 3,p i≠i:=by
  let M:=univ.filter (fun i=>p i≠i)
  obtain ⟨x,hx⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<9) (many true))
  have ne:M.Nonempty:=⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩
  obtain ⟨a,ha,lo⟩:=M.exists_min_image depth ne
  have ma:=(mem_filter.mp ha).2
  have least (i) (hi:p i≠i):=lo i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have other:∃ i∈strip n (!wing a) 3,p i≠i:=by
    by_contra! last
    have le:=eight_outermost hn hp best ma least last
    have:=many (wing a)
    omega
  intro w
  by_cases h:w=wing a
  · obtain ⟨i,hi,mi⟩:=other
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,h.symm,(least i mi).trans (mem_filter.mp hi).2.2⟩,ma⟩
  have eq:w = !wing a:=by cases w <;> cases he:wing a <;> simp_all
  rw [eq]
  exact other
end RookProof.Corner.Edge
namespace RookProof
open Finset OMA.S_oeis_a320574
variable {R d g:ℤ}
theorem start_chord {x y X Y C a:ℤ}
    (big:0<R) (left:0< x) (step:X-x=2*a) (pos:0< a)
    (low:R<= y) (up:R<=Y) (nz:C≠0) (cap : -R^2<=C)
    (e:y^2-x^2=C) (f:Y^2-X^2=C) :
    ∃ c:ℤ,Y-y=2*c∧0< c∧c^2<=2*a^2∧c≠a:=by
  obtain ⟨k,hk⟩:=legSumParity (show Y^2+x^2=y^2+X^2 by linarith only [e,f])
  let c:=a+k
  have diff:Y-y=2*c:=by unfold c; omega
  have cross:c*(Y+y)=a*(X+x):=by
    linarith only [e,f,congrArg (fun z=>z*(Y+y)) diff,congrArg (fun z=>z*(X+x)) step]
  have cp:0< c:=by
    apply pos_of_mul_pos_left _ (show 0<=Y+y by omega)
    rw [cross]
    exact mul_pos pos (by omega)
  refine ⟨c,diff,cp,?_,?_⟩
  · have sq:(X+x)^2<=2*(Y+y)^2:=by
      linarith only [e,f,cap,sq_nonneg (X-x),mul_le_mul up low (by omega) (by omega)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0<Y+y by omega))
    linarith only [congrArg (fun z=>z^2) cross,mul_le_mul_of_nonneg_left sq (sq_nonneg a)]
  · intro eq
    rw [eq] at cross
    have sum:=mul_left_cancel₀ pos.ne' cross
    have same:y=x:=by omega
    exact nz (by rw [← e,same]; ring)
theorem start_area {a b c e y:ℤ}
    (ha:0< a) (hb:0< b) (high:4000<= y)
    (hc:0< c) (he:0< e) (small:c^2<=2*a^2) (tiny:e^2<=2*b^2)
    (diff:c≠a)
    (area:y*(b*c-a*e)=b*(c^2-a^2)+a*(e^2-b^2)):4000<= a*b*(a+b):=by
  by_contra! cap
  have low : -4000< b*(c^2-a^2)+a*(e^2-b^2):=by
    linarith only [cap,mul_nonneg hb.le (sq_nonneg c),mul_nonneg ha.le (sq_nonneg e)]
  have up:b*(c^2-a^2)+a*(e^2-b^2)<4000:=by
    linarith only [cap,mul_le_mul_of_nonneg_left small hb.le,
      mul_le_mul_of_nonneg_left tiny ha.le]
  have flat:b*c-a*e=0:=by
    rcases lt_trichotomy (b*c-a*e) 0 with h|h|h
    · linarith only [low,area,high,
        mul_nonneg (show 0<= y by omega) (show 0<= a*e-b*c-1 by omega)]
    · exact h
    · linarith only [up,area,high,
        mul_nonneg (show 0<= y by omega) (show 0<= b*c-a*e-1 by omega)]
  rw [flat,mul_zero] at area
  rcases lt_or_gt_of_ne diff with h|h
  · have eb:e< b:=by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith only [flat,mul_lt_mul_of_pos_left h hb]
    linarith only [area,mul_pos hb (mul_pos (sub_pos.mpr h) (show 0< a+c by omega)),
      mul_pos ha (mul_pos (sub_pos.mpr eb) (show 0< b+e by omega))]
  · have eb:b< e:=by
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith only [flat,mul_lt_mul_of_pos_left h hb]
    linarith only [area,mul_pos hb (mul_pos (sub_pos.mpr h) (show 0< a+c by omega)),
      mul_pos ha (mul_pos (sub_pos.mpr eb) (show 0< b+e by omega))]
def startX (R d t:ℤ):=2*(R-t)-d
def StartHit (R d g t:ℤ):Prop :=
  0< startX R d t∧∃ y:ℤ,R<= y∧y^2-(startX R d t)^2=d^2-g^2
theorem start_three {u v w:ℤ} (big:4000<=R)
    (pos:0< d) (nonneg:0<= g) (cap:g<=R) (ne:g≠d)
    (uv:u< v) (vw:v< w)
    (hu:StartHit R d g u) (hv:StartHit R d g v) (hw:StartHit R d g w) :
    4000<=(v-u)*(w-v)*(w-u):=by
  have nz:d^2-g^2≠0:=by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with hh | hh <;> omega
  have lower : -R^2<= d^2-g^2:=by
    linarith only [pow_le_pow_left₀ nonneg cap 2,sq_nonneg d]
  obtain ⟨_,z,hz,fz⟩:=hu
  obtain ⟨sv,Y,hY,fY⟩:=hv
  obtain ⟨sw,y,hy,fy⟩:=hw
  have a:startX R d v-startX R d w=2*(w-v):=by unfold startX; ring
  have b:startX R d u-startX R d v=2*(v-u):=by unfold startX; ring
  obtain ⟨c,cy,hc,sc,nc⟩:=start_chord (by omega) sw a (by omega) hy hY nz lower fy fY
  obtain ⟨e,ey,he,se,_⟩:=start_chord (by omega) sv b (by omega) hY hz nz lower fY fz
  rw [show (v-u)*(w-v)*(w-u)=(w-v)*(v-u)*((w-v)+(v-u)) by ring]
  apply start_area (by omega) (by omega) (y:=Y) (by omega) hc he sc se nc
  rw [show y=Y-2*c by omega,show startX R d w=startX R d v-2*(w-v) by omega] at fy
  rw [show z=Y+2*e by omega,show startX R d u=startX R d v+2*(v-u) by omega] at fz
  linarith only [congrArg (fun s:ℤ=>(v-u)*s) (fY.trans fy.symm),
    congrArg (fun s:ℤ=>(w-v)*s) (fz.trans fY.symm)]
theorem start_hits_short (big:4000<=R)
    (pos:0< d) (nonneg:0<= g) (cap:g<=R) (ne:g≠d)
    (S:Finset ℤ) (span:∀ u∈S,∀ v∈S,v-u<=25)
    (ok:∀ t∈S,StartHit R d g t):S.card<=2:=by
  by_contra! no
  have hS:=card_pos.mp (show 0<S.card by omega)
  let a:=S.min' hS
  let c:=S.max' hS
  have ha:a∈S:=S.min'_mem hS
  have hc:c∈S:=S.max'_mem hS
  have few:({a,c}:Finset ℤ).card<=2:=(card_insert_le _ _).trans (by simp)
  obtain ⟨b,hb,exc⟩:=exists_mem_notMem_of_card_lt_card (few.trans_lt no)
  have left:a< b:=lt_of_le_of_ne (S.min'_le b hb)
    (fun e=>exc (mem_insert.mpr (.inl e.symm)))
  have right:b< c:=lt_of_le_of_ne (S.le_max' b hb)
    (fun e=>exc (mem_insert.mpr (.inr (mem_singleton.mpr e))))
  have step:=span a ha c hc
  have ab:(b-a)*(c-b)<=157:=by
    linarith only [sq_nonneg ((b-a)-(c-b)),mul_nonneg
      (show 0<=25-(c-a) by omega) (show 0<=25+(c-a) by omega)]
  linarith only [mul_le_mul_of_nonneg_right ab (show 0<= c-a by omega),step,
    start_three big pos nonneg cap ne left right (ok _ ha) (ok _ hb) (ok _ hc)]
noncomputable def startHits (R d g:ℤ):Finset ℤ:=by
  classical
  exact (Icc (0:ℤ) 11).filter fun t=>∃ y:ℤ,R<= y∧y^2-(startX R d t)^2=d^2-g^2
theorem start_hits_le (big:4000<=R) (pos:0< d) (half:2*d<=R+112)
    (nonneg:0<= g) (cap:g<=R) (ne:g≠d):(startHits R d g).card<=2:=by
  classical
  refine start_hits_short big pos nonneg cap ne _ ?_ ?_
  · intro u hu v hv
    have:=mem_Icc.mp (mem_filter.mp hu).1
    have:=mem_Icc.mp (mem_filter.mp hv).1
    omega
  · intro t ht
    have:=mem_Icc.mp (mem_filter.mp ht).1
    exact ⟨by unfold startX; omega,(mem_filter.mp ht).2⟩
noncomputable def startSmall (R d:ℤ):Finset ℤ:=by
  classical
  exact (Icc (0:ℤ) 11).filter fun t=>∃ g:ℤ,0<= g ∧
    g^2=d^2-4*(startX R d t+1)
theorem start_small_le (R d:ℤ):(startSmall R d).card<=5:=by
  classical
  let S:=startSmall R d
  by_cases hS:S.Nonempty
  · let a:=S.min' hS
    have ha:a∈S:=S.min'_mem hS
    obtain ⟨ha,g,hg,eg⟩:=mem_filter.mp ha
    rw [mem_Icc] at ha
    let index:=fun k:ℤ=>((g+2*k)^2-d^2+4*(2*R-d+1))/8
    have sub:S ⊆ (Icc (0:ℤ) 4).image index:=by
      intro t ht
      have lt:a<= t:=S.min'_le t ht
      obtain ⟨ht,h,hh,eh⟩:=mem_filter.mp ht
      rw [mem_Icc] at ht
      have diff:h^2-g^2=8*(t-a):=by
        unfold startX at eg eh
        linarith only [eg,eh]
      have le:g<= h:=by
        by_contra! no
        linarith only [diff,lt,mul_pos (sub_pos.mpr no) (show 0< g+h by omega)]
      have span:h-g<=9:=by
        by_contra! no
        have cap:=mul_le_mul (show 10<= h-g by omega) (show 10<= h+g by omega)
          (by omega) (by omega)
        linarith only [cap,diff,ha.1,ht.2]
      have parity (i:ℤ):i^2 % 2=i % 2:=by
        rw [sq,Int.mul_emod]
        rcases (show i % 2=0∨i % 2=1 by omega) with h|h <;> rw [h] <;> decide
      have:=parity g
      have:=parity h
      have even:h=g+2*((h-g)/2):=by omega
      refine mem_image.mpr ⟨(h-g)/2,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      unfold index
      rw [←even]
      apply Int.ediv_eq_of_eq_mul_left (by decide:(8:ℤ)≠0)
      unfold startX at eh
      linarith only [eh]
    exact (card_le_card sub).trans (card_image_le.trans (by rw [Int.card_Icc]; decide))
  change S.card<=_
  rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
  decide
def StartAdmit (R d δ w t:ℤ):Prop :=
  ∃ y g k:ℤ,R<= y∧0<= g∧g<=R ∧
    y=startX R d t+2*k∧y^2-(startX R d t)^2=d^2-g^2 ∧
    (g=w∨g=0∨y+g<=2*(R-δ))
theorem start_clamp {δ w t:ℤ} (_big:4000<=R) (pos:171<= d)
    (half:2*d<=R+112) (limit:d<=δ+112)
    (ht:t∈Icc (0:ℤ) 11) (ok:StartAdmit R d δ w t) :
    t∈startHits R d w ∨
      ∃ y g k:ℤ,R<= y∧0<= g∧startX R d t< y ∧
        y=startX R d t+2*k∧y^2-(startX R d t)^2=d^2-g^2 ∧
        (g=0∨d<=245):=by
  classical
  obtain ⟨y,g,k,hy,hg,up,par,curve,which⟩:=ok
  rcases which with same|other
  · subst g
    exact .inl (mem_filter.mpr ⟨ht,y,hy,curve⟩)
  rw [mem_Icc] at ht
  let x:=startX R d t
  have large:R< x:=by unfold x startX; omega
  have rise:x< y:=by
    by_contra! no
    have ge:d<= g:=by
      by_contra! small
      linarith only [curve,pow_le_pow_left₀ (by omega:0<= y) no 2,
        mul_pos (sub_pos.mpr small) (by omega:0< d+g)]
    have lower:y+g<=2*(R-δ):=other.resolve_left (by omega)
    have lt:g-d< x-y:=by unfold x startX; omega
    have gap:(g-d)*(g+d)<(x-y)*(x+y) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt (by omega) (by omega) (by omega)
    change y^2-x^2=d^2-g^2 at curve
    linarith only [curve,gap]
  refine .inr ⟨y,g,k,hy,hg,rise,par,curve,?_⟩
  unfold x startX at rise
  omega
theorem start_admit_le {δ w:ℤ} (big:4000<=R) (pos:171<= d)
    (half:2*d<=R+112) (limit:d<=δ+112) (hw:0<= w) (cap:w<=R) (ne:w≠d)
    (S:Finset ℤ) (rangeS:S ⊆ Icc 0 11) (ok:∀ t∈S,StartAdmit R d δ w t) :
    S.card<=7:=by
  classical
  have first:=start_hits_le big (by omega:0< d) half hw cap ne
  have classify (t:ℤ) (ht:t∈S) :=
    start_clamp big pos half limit (rangeS ht) (ok t ht)
  by_cases small:d<=245
  · have sub:S ⊆ startHits R d w ∪ startSmall R d:=by
      intro t ht
      rcases classify t ht with h|⟨y,g,k,_,hg,rise,par,curve,_⟩
      · exact mem_union_left _ h
      have whereT:=mem_Icc.mp (rangeS ht)
      have bound:7733<= startX R d t:=by unfold startX; omega
      have one:k=1:=by
        by_contra no
        have h:startX R d t+4<= y:=by omega
        linarith only [curve,pow_le_pow_left₀ (by omega:0<= startX R d t+4) h 2,
          pow_le_pow_left₀ (by omega:0<= d) small 2,bound,sq_nonneg g]
      rw [one] at par
      exact mem_union_right _ (mem_filter.mpr ⟨rangeS ht,g,hg,by rw [par] at curve; linarith⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add first (start_small_le R d)))
  have sub:S ⊆ startHits R d w ∪ startHits R d 0:=by
    intro t ht
    rcases classify t ht with h|⟨y,g,_,hy,_,_,_,curve,alt⟩
    · exact mem_union_left _ h
    rw [alt.resolve_right small] at curve
    exact mem_union_right _ (mem_filter.mpr ⟨rangeS ht,y,hy,curve⟩)
  have second:=start_hits_le big (by omega:0< d) half le_rfl (by omega) (by omega:(0:ℤ)≠d)
  have total:=(card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add first second))
  omega
variable {n:ℕ} {N:ℤ} {p:Equiv.Perm (Fin n)} {a A q:Fin n}
theorem start_orient (hp:p⁻¹=p) {w:ℤ} (old:w∈marks p) :
    ∃ i j:Fin n,i< j ∧ |(p j:ℤ)-p i| <= (j:ℤ)-i ∧
      ((j:ℤ)-i)^2 + |(p j:ℤ)-p i|^2=w:=by
  obtain ⟨i,j,ne,eq⟩:=mem_marks.mp old
  have sort {s t:Fin n} (diff:s≠t) (le : |(p t:ℤ)-p s| <= |(t:ℤ)-s|)
      (same:len p s t=w) :
      ∃ u v:Fin n,u< v ∧ |(p v:ℤ)-p u| <= (v:ℤ)-u ∧
        ((v:ℤ)-u)^2 + |(p v:ℤ)-p u|^2=w:=by
    rcases lt_or_gt_of_ne diff with h|h
    · rw [abs_of_nonneg (show 0<=(t:ℤ)-s by omega)] at le
      refine ⟨s,t,h,le,?_⟩
      rw [sq_abs, ← same,len_comm,len]
    · rw [abs_sub_comm,abs_sub_comm (t:ℤ),abs_of_nonneg (show 0<=(s:ℤ)-t by omega)] at le
      refine ⟨t,s,h,le,?_⟩
      rw [sq_abs, ← same,len]
  rcases le_total |(p j:ℤ)-p i| |(j:ℤ)-i| with h|h
  · exact sort ne h eq
  exact sort (p.injective.ne ne) (by rw [(diagonal hp).twice,(diagonal hp).twice]; exact h)
    (((diagonal hp).same i j).trans eq)
theorem start_geometry {t U V:ℤ} (big:4000<=R) (pos:171<= d)
    (half:2*d<=R+112) (ht:t∈Icc (0:ℤ) 11)
    (ord:0<=V) (upper:V<=U) (gap:U-V<=R)
    (eq:U^2+V^2=(R-t)^2+(R-t-d)^2) :
    startX R d t<2*U∧R<=U+V:=by
  have tr:=mem_Icc.mp ht
  let X:=startX R d t
  have high:145*R<=100*X:=by dsimp [X,startX]; omega
  have id:(U+V)^2+(U-V)^2=X^2+d^2:=by
    dsimp [X,startX]
    linarith only [eq]
  have more:2*R^2<X^2:=by
    linarith only [pow_le_pow_left₀ (show 0<=145*R by omega) high 2,
      sq_pos_of_ne_zero (show R≠0 by omega)]
  constructor
  · change X<2*U
    by_contra! no
    linarith only [id,pow_le_pow_left₀ (by omega:0<=2*U) no 2,
      pow_le_pow_left₀ ord upper 2,sq_pos_of_ne_zero (show d≠0 by omega)]
  · by_contra! no
    linarith only [id,more,sq_nonneg d,pow_le_pow_left₀ (by omega:0<=U-V) gap 2,
      pow_le_pow_left₀ (by omega:0<=U+V) no.le 2]
theorem start_admit_of_old {t:ℤ}
    (hn:(n:ℤ)=N+1) (big:4000<=N-a)
    (hp:p⁻¹=p) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<=A)
    (gap:(a:ℤ)+4<=N-A)
    (before:∀ i,p i≠i → i< q → i=a∨i=p a)
    (pos:171<=(q:ℤ)-a) (half:2*((q:ℤ)-a)<=N-a+112)
    (ht:t∈Icc (0:ℤ) 11)
    (old:(N-a-t)^2+(N-q-t)^2∈marks p) :
    StartAdmit (N-a) (q-a:ℤ) (N-A-a) (p a-a:ℤ) t:=by
  obtain ⟨i,j,hij,le,eq⟩:=start_orient hp old
  let U:=(j:ℤ)-i
  let V := |(p j:ℤ)-p i|
  let D:=(q:ℤ)-a
  let W:=(p a:ℤ)-a
  let X:=startX (N-a) D t
  have sign:0<=V:=abs_nonneg _
  change V<=U at le
  have form:U^2+V^2=(N-a-t)^2+(N-a-t-D)^2:=by
    rw [show N-a-t-D=N-q-t by unfold D; ring]
    exact eq
  have first_bound:=first (p a) (p.injective.ne ha)
  have last_bound:=last (p a) (p.injective.ne ha)
  have wlim:W<=N-a:=by dsimp [W]; omega
  have hh:=mem_Icc.mp ht
  have relation:(U+V)^2-X^2=D^2-(U-V)^2:=by
    unfold X startX
    linarith only [form]
  have tall:X<2*U:=by
    by_contra! no
    linarith only [relation,pow_le_pow_left₀ (by omega:0<=2*U) no 2,pow_le_pow_left₀ sign le 2,
      sq_pos_of_ne_zero (show D≠0 by unfold D; omega)]
  have classify:U-V=W∨U-V=0∨U+V+(U-V)<=2*((N-a)-(N-A-a)):=by
    by_cases low:U<=(A:ℤ)
    · omega
    have fixed:p j=j:=by
      by_contra ne
      have:=last j ne
      dsimp [U] at low
      omega
    have earlier:i< q:=by
      dsimp [U,X,startX,D] at tall
      omega
    by_cases hi:p i=i
    · right; left
      dsimp [U,V]
      rw [fixed,hi,abs_of_nonneg (by omega)]
      omega
    have bound:=last (p i) (p.injective.ne hi)
    have step:U-V=(p i:ℤ)-i:=by
      dsimp [U,V]
      dsimp [U] at low
      rw [fixed,abs_of_nonneg (by omega)]
      omega
    rcases before i hi earlier with hi | hi
    · left; rw [step,hi]
    · rw [hi,(diagonal hp).twice] at step
      omega
  have width:U-V<=N-a:=by omega
  have high:=(start_geometry big pos half ht sign le width form).2
  obtain ⟨k,hk⟩:=legSumParity form
  exact ⟨U+V,U-V,k,high,by omega,width,by unfold startX; omega,relation,classify⟩
theorem start_twelve (hn:(n:ℤ)=N+1) (hp:p⁻¹=p) (best:p∈opt n)
    (ha:p a≠a) (hq:p q≠q) (lt:a< q)
    (last:∀ i,p i≠i → i<=A) (far:12<=N-A) :
    9<=((Icc (0:ℤ) 11).filter fun t=>(N-a-t)^2+(N-q-t)^2∈marks p).card:=by
  let r:Fin n:=⟨n-12,by omega⟩
  have endRow (i:Fin n) (hi:i∈Ici r):N-(i:ℤ)<=11:=by
    have hri:r<= i:=mem_Ici.mp hi
    change n-12<= i.val at hri
    omega
  have fixed (i:Fin n) (hi:i∈Ici r):p i=i:=by
    by_contra ne
    have:=last i ne
    have:=endRow i hi
    omega
  have above (i:Fin n) (hi:i∈Ici r):a< i∧q< i:=by
    have:=endRow i hi
    have:=last q hq
    omega
  have need:=old_readings hp best ha hq lt.ne (Ici r) fixed above
  have size:(Ici r).card=12:=by
    rw [Fin.card_Ici]
    dsimp [r]
    omega
  let f (t:ℤ):=(N-a-t)^2+(N-q-t)^2
  let S:=(Icc (0:ℤ) 11).filter fun t=>f t∈marks p
  have sub:(Ici r).image (probe p a q) ∩ marks p ⊆ S.image f:=by
    intro w hw
    obtain ⟨im,hm⟩:=mem_inter.mp hw
    obtain ⟨i,hi,rfl⟩:=mem_image.mp im
    have he:probe p a q i=f (N-i):=by
      rw [probe,fixed i hi]
      dsimp [f]
      ring
    exact mem_image.mpr ⟨N-i,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,endRow i hi⟩,he ▸ hm⟩,he.symm⟩
  have:=(card_le_card sub).trans card_image_le
  change 9<=S.card
  omega
theorem startLongMate (hn:(n:ℤ)=N+1) (big:4000<=N-a)
    (hp:p⁻¹=p) (best:p∈opt n) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<=A)
    (gap:(a:ℤ)+4<=N-A)
    {x:Fin n} (hx:p x≠x) (ax:a< x) (bx:(x:ℤ)<=N-A+112) :
    x=p a:=by
  by_contra no
  let F:=univ.filter fun i=>p i≠i∧a< i∧i≠p a∧(i:ℤ)<=N-A+112
  have full:F.Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,ax,no,bx⟩⟩
  obtain ⟨q,hq,minimal⟩:=exists_min_image F Fin.val full
  obtain ⟨mobile,alt,ne,limit⟩:=(mem_filter.mp hq).2
  have before (i:Fin n) (hi:p i≠i) (iq:i< q):i=a∨i=p a:=by
    by_cases ia:i=a
    · exact .inl ia
    right
    by_contra ip
    have ai:=first i hi
    have:=minimal i (mem_filter.mpr ⟨mem_univ _,hi,by omega,ip,by omega⟩)
    omega
  have deep (j:Fin n) (hj:N-(j:ℤ)<= a+3):p j=j:=by
    by_contra nj
    have:=last j nj
    omega
  have pos:171<=(q:ℤ)-a:=by
    by_contra! lt
    exact ne (onlyFirstMate hn big hp best ha first deep mobile alt (by omega))
  have lq:=last q mobile
  have half:2*((q:ℤ)-a)<=N-a+112:=by omega
  have need:=start_twelve hn hp best ha mobile alt last (by omega)
  have pa:=first (p a) (p.injective.ne ha)
  have bound:=start_admit_le (δ:=N-A-a) (w:=(p a:ℤ)-a) big pos half
    (by omega) (by omega) (by omega) (by omega)
    ((Icc (0:ℤ) 11).filter fun t=>(N-a-t)^2+(N-q-t)^2∈marks p)
    (filter_subset _ _) (fun _ h=>start_admit_of_old hn big hp ha first last gap
      before pos half (mem_filter.mp h).1 (mem_filter.mp h).2)
  omega
theorem startLongDeep (hn:(n:ℤ)=N+1) (big:4000<=N-a)
    (hp:p⁻¹=p) (best:p∈opt n) (ha:p a≠a)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<=A)
    (gap:(a:ℤ)+4<=N-A):N-A+112<(A:ℤ):=by
  by_contra! small
  have sub:moving p ⊆ {a,p a}:=by
    intro x hx
    have mobile:p x≠x:=(mem_filter.mp hx).2
    rcases (first x mobile).eq_or_lt with eq | lt
    · simp [eq]
    have ax:=last x mobile
    have h:=startLongMate hn big hp best ha first last gap mobile lt (by omega)
    simp [h]
  have upper:=card_le_card sub
  rw [card_pair ha.symm] at upper
  have:=many_moving (by omega) hp best
  omega
theorem start_right_old {t:ℤ}
    (hn:(n:ℤ)=N+1) (big:4000<=(A:ℤ))
    (hp:p⁻¹=p) (first:∀ i,p i≠i → a<= i)
    (last:∀ i,p i≠i → i<=A) (ha:p a≠a)
    (only:∀ i,p i≠i → (i:ℤ)<=N-A+112 → i=a∨i=p a)
    (td:t∈Icc (0:ℤ) 20) (hd:0< d) (small:d<=170) (ne:(p a:ℤ)-a≠d)
    (old:((A:ℤ)-t)^2+((A:ℤ)-(t+d))^2∈marks p) :
    StartHit A d ((p a:ℤ)-a) t ∨
      (∃ j:Fin n,p j≠j∧(A:ℤ)-j<= t∧(j:ℤ)-p j=d) ∨
      ∃ i j:Fin n,i< j∧p i≠i∧p j≠j∧(i:ℤ)<= t∧(A:ℤ)-j<= t ∧
        (j:ℤ)-i=(A:ℤ)-t ∧ |(p j:ℤ)-p i| = (A:ℤ)-(t+d):=by
  obtain ⟨i,j,hij,le,eq⟩:=start_orient hp old
  have sign:0 <= |(p j:ℤ)-p i| := abs_nonneg _
  obtain ⟨ht,hu⟩:=mem_Icc.mp td
  have mate:=first (p a) (p.injective.ne ha)
  by_cases bound:(j:ℤ)-i<=A
  · right
    have legs:=(cornerEnd big ht hu hd.le small).ordered (by omega) sign le bound eq
    by_cases hj:p j=j
    · rw [hj] at legs
      have pi:(p i:ℤ)<=A∨p i=i:=by
        by_cases hi:p i=i
        · exact .inr hi
        exact .inl (by have:=last (p i) (p.injective.ne hi); omega)
      have diff:(j:ℤ)-p i=(A:ℤ)-(t+d):=by
        rcases le_total (p i:ℤ) j with less|more
        · rw [abs_of_nonneg (sub_nonneg.mpr less)] at legs
          exact legs.2
        · rw [abs_of_nonpos (sub_nonpos.mpr more)] at legs
          omega
      have up:(i:ℤ)< p i:=by omega
      rcases only i (by omega) (by omega) with ia|ia
      · rw [ia] at diff
        omega
      · rw [ia,(diagonal hp).twice] at diff
        omega
    have endj:=last j hj
    by_cases hi:p i=i
    · rw [hi] at legs
      rcases le_total (i:ℤ) (p j:ℤ) with less|more
      · rw [abs_of_nonneg (sub_nonneg.mpr less)] at legs
        exact .inl ⟨j,hj,by omega,by omega⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr more)] at legs
        omega
    exact .inr ⟨i,j,hij,hi,hj,by omega,by omega,legs⟩
  left
  have fixed:p j=j:=by
    by_contra diff
    have:=last j diff
    omega
  rw [fixed] at le eq sign
  have strict : |(j:ℤ)-p i| < (j:ℤ)-i:=by
    by_contra! no
    linarith only [eq,
      pow_le_pow_left₀ (by omega:0<=(A:ℤ)-t)
        (by omega:(A:ℤ)-t<=(j:ℤ)-i) 2,
      pow_lt_pow_left₀ (by omega:(A:ℤ)-(t+d) < |(j:ℤ)-p i|)
        (by omega:0<=(A:ℤ)-(t+d)) (by decide:2≠(0:ℕ))]
  have up:(i:ℤ)< p i:=by
    have:=le_abs_self ((j:ℤ)-p i)
    omega
  have ia:i=a:=by
    rcases only i (by omega) (by omega) with ia|ia
    · exact ia
    rw [ia,(diagonal hp).twice] at up
    omega
  have pi:=last (p a) (p.injective.ne ha)
  rw [ia,abs_of_nonneg (by omega)] at eq
  refine ⟨by unfold startX; omega,(j:ℤ)-a+((j:ℤ)-p a),by omega,?_⟩
  unfold startX
  linarith only [eq]
theorem start_right_miss (hn:(n:ℤ)=N+1) (big:4000<=(A:ℤ))
    (hp:p⁻¹=p) (best:p∈opt n)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<=A)
    (ha:p a≠a) (hA:p A≠A) (gap:(a:ℤ)+4<=N-A)
    (hq:p q≠q) (off:(A:ℤ)-q=d) (hd:0< d) (small:d<=170)
    (ne:(p a:ℤ)-a≠d)
    (miss:¬ ∃ j:Fin n,p j≠j∧(A:ℤ)-j<=20∧(j:ℤ)-p j=d) :
    ∃ S:Finset ℤ,14<=S.card∧S ⊆ Icc 0 20 ∧
      ∀ t∈S,∃ i j:Fin n,i< j∧p i≠i∧p j≠j ∧
        (i:ℤ)<= t∧(A:ℤ)-j<= t ∧
        (j:ℤ)-i=(A:ℤ)-t ∧ |(p j:ℤ)-p i| = (A:ℤ)-(t+d):=by
  classical
  have only (i:Fin n) (hi:p i≠i) (lim:(i:ℤ)<=N-A+112) :
      i=a∨i=p a:=by
    rcases (first i hi).eq_or_lt with h|h
    · exact .inl h.symm
    exact .inr (startLongMate hn (by omega) hp best ha first last gap hi h lim)
  let r:Fin n:=⟨20,by omega⟩
  let T:=(Iic r).filter fun i=>p i=i
  have fixed (i:Fin n) (hi:i∈T):p i=i:=(mem_filter.mp hi).2
  have up (i:Fin n) (hi:i∈T):(i:ℤ)<=20:=by
    have h:=mem_Iic.mp (mem_filter.mp hi).1
    change i.val<=20 at h
    omega
  have size:19<=T.card:=by
    have sub:Iic r ⊆ T ∪ {a,p a}:=by
      intro i hi
      by_cases m:p i=i
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,m⟩)
      have le:=mem_Iic.mp hi
      change i.val<=20 at le
      exact mem_union_right _ (by simpa only [mem_insert,mem_singleton] using only i m (by omega))
    have lim:=(card_le_card sub).trans (card_union_le _ _)
    rw [Fin.card_Iic,card_pair ha.symm] at lim
    change 20+1<=T.card+2 at lim
    omega
  let f:=probe p A q
  have inj:Set.InjOn f (T:Set (Fin n)):=by
    have dec {i j:Fin n} (hi:i∈T) (hj:j∈T) (lt:i< j):f j< f i:=by
      simp only [f,probe,fixed i hi,fixed j hj]
      have:=up i hi
      have:=up j hj
      have s:0<(j:ℤ)-i:=by omega
      have h:0<(A:ℤ)+q-i-j:=by omega
      linarith only [mul_pos s h]
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((dec hi hj h).ne eq.symm)
    · exact h
    · exact False.elim ((dec hj hi h).ne eq)
  let B:=T.filter fun i=>f i ∉ marks p
  have bad:B.card<=3:=by
    have sub:B.image f ⊆ T.image f \ marks p:=by
      intro y hy
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,(mem_filter.mp hi).1,rfl⟩,(mem_filter.mp hi).2⟩
    have cap:=(card_le_card sub).trans (diagonal_probe hp best hA hq (by omega) T
      (fun h=>hA (fixed _ h)) (fun h=>hq (p.injective (fixed _ h))))
    rw [card_image_iff.mpr (inj.mono (show (B:Set (Fin n)) ⊆ ↑T from
      fun _ h=>(mem_filter.mp h).1))] at cap
    exact cap
  let V:=(T \ B).image (fun i:Fin n=>(i:ℤ))
  have many:16<=V.card:=by
    have injC:Set.InjOn (fun i:Fin n=>(i:ℤ)) ((T \ B):Finset (Fin n)):=by
      intro i hi j hj eq
      change (i:ℤ)=j at eq
      omega
    unfold V
    rw [card_image_iff.mpr injC]
    have:=le_card_sdiff B T
    omega
  have old (t:ℤ) (ht:t∈V):t∈Icc (0:ℤ) 20 ∧
      ((A:ℤ)-t)^2+((A:ℤ)-(t+d))^2∈marks p:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ht
    obtain ⟨hi,nb⟩:=mem_sdiff.mp hi
    have pr:f i∈marks p:=by
      by_contra no
      exact nb (mem_filter.mpr ⟨hi,no⟩)
    refine ⟨mem_Icc.mpr ⟨by omega,up i hi⟩,?_⟩
    rw [show (A:ℤ)-((i:ℤ)+d)=(q:ℤ)-i by omega]
    simpa only [f,probe,fixed i hi] using pr
  let E:=V.filter fun t=>StartHit A d ((p a:ℤ)-a) t
  have few:E.card<=2:=by
    have lo:=first (p a) (p.injective.ne ha)
    have hi:=last (p a) (p.injective.ne ha)
    refine start_hits_short big hd (by omega) (by omega) ne E ?_ (fun _ h=>(mem_filter.mp h).2)
    intro u hu v hv
    have:=mem_Icc.mp (old u (mem_filter.mp hu).1).1
    have:=mem_Icc.mp (old v (mem_filter.mp hv).1).1
    omega
  refine ⟨V \ E,by have:=le_card_sdiff E V; omega,?_,?_⟩
  · exact fun t ht=>(old t (mem_sdiff.mp ht).1).1
  intro t ht
  obtain ⟨hv,hne⟩:=mem_sdiff.mp ht
  obtain ⟨td,rd⟩:=old t hv
  rcases start_right_old hn big hp first last ha only td hd small ne rd with h|⟨j,hj,le,dj⟩|h
  · exact False.elim (hne (mem_filter.mpr ⟨hv,h⟩))
  · exact False.elim (miss ⟨j,hj,le.trans (mem_Icc.mp td).2,dj⟩)
  · exact h
theorem start_right_budget (hn:(n:ℤ)=N+1) (big:4000<=(A:ℤ))
    (hp:p⁻¹=p) (best:p∈opt n)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<=A)
    (ha:p a≠a) (hA:p A≠A) (gap:(a:ℤ)+4<=N-A)
    (Q:Finset ℤ) (miss:∀ d∈Q,(∃ q:Fin n,p q≠q∧(A:ℤ)-q=d) ∧
      0< d∧d<=170∧(p a:ℤ)-a≠d ∧
      ¬ ∃ j:Fin n,p j≠j∧(A:ℤ)-j<=20∧(j:ℤ)-p j=d) :
    14*Q.card<=2*((moving p).filter fun j:Fin n=>(A:ℤ)-j<=20).card:=by
  let X:=(moving p).filter fun j:Fin n=>(A:ℤ)-j<=20
  let F (z:Fin n × Fin n):=(z.2:ℤ)-z.1-|(p z.2:ℤ)-p z.1|
  let G (z:Fin n × Fin n):=(A:ℤ)-((z.2:ℤ)-z.1)
  let P:=({a,p a}:Finset (Fin n)) ×ˢ X
  let T:=P.filter fun z=>F z∈Q
  have cap (d:ℤ) (hd:d∈Q):14<=(T.filter fun z=>F z=d).card:=by
    obtain ⟨⟨q,hq,eq⟩,pos,small,ne,no⟩:=miss d hd
    obtain ⟨S,cn,band,pairs⟩:=start_right_miss hn big hp best first last ha hA gap
      hq eq pos small ne no
    have sub:S ⊆ (T.filter fun z=>F z=d).image G:=by
      intro t ht
      obtain ⟨i,j,_,hi,hj,it,jt,u,v⟩:=pairs t ht
      have lim:=(mem_Icc.mp (band ht)).2
      have left:i∈({a,p a}:Finset (Fin n)):=by
        rcases (first i hi).eq_or_lt with h|h
        · simp [h]
        have:=startLongMate hn (by omega) hp best ha first last gap hi h (by omega)
        simp [this]
      have right:j∈X:=mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,jt.trans lim⟩
      have f:F (i,j)=d:=by dsimp [F]; omega
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨left,right⟩,f.symm ▸ hd⟩,f⟩,by dsimp [G]; omega⟩
    exact cn.trans ((card_le_card sub).trans card_image_le)
  calc
    14*Q.card=∑ _∈Q,14:=by simp [Nat.mul_comm]
    _<=∑ d∈Q,(T.filter fun z=>F z=d).card:=sum_le_sum cap
    _=T.card:=(card_eq_sum_card_fiberwise (f:=F) (fun _ h=>(mem_filter.mp h).2)).symm
    _<=P.card:=card_le_card (filter_subset _ _)
    _=2*X.card:=by unfold P; rw [card_product,card_pair ha.symm]
theorem start_right_assignment (hn:(n:ℤ)=N+1) (big:4000<=(A:ℤ))
    (hp:p⁻¹=p) (best:p∈opt n)
    (first:∀ i,p i≠i → a<= i) (last:∀ i,p i≠i → i<=A)
    (ha:p a≠a) (hA:p A≠A) (gap:(a:ℤ)+4<=N-A)
    (hq:p q≠q) (off:(A:ℤ)-q=d) (hd:0< d) (small:d<=170)
    (ne:(p a:ℤ)-a≠d) :
    ∃ j:Fin n,p j≠j∧(A:ℤ)-j<=20∧(j:ℤ)-p j=d:=by
  let f (j:Fin n):=(A:ℤ)-j
  let g (j:Fin n):=(j:ℤ)-p j
  let S:=(moving p).filter fun j=>f j<=170
  let X:=(moving p).filter fun j=>f j<=20
  let U:=X.filter fun j=>0< g j
  let V:=U.filter fun j=>g j<=20
  let E:=({0,(p a:ℤ)-a}:Finset ℤ)
  let Q:=S.image f \ (E ∪ U.image g)
  have inj:Function.Injective f:=by
    intro u v eq
    unfold f at eq
    omega
  have ub:14*Q.card<=2*X.card:=by
    refine start_right_budget hn big hp best first last ha hA gap Q ?_
    intro r hr
    obtain ⟨im,nm⟩:=mem_sdiff.mp hr
    obtain ⟨j,hj,rfl⟩:=mem_image.mp im
    obtain ⟨hm,le⟩:=mem_filter.mp hj
    have move:=(mem_filter.mp hm).2
    have nonneg:0<= f j:=by have:=last j move; unfold f; omega
    simp only [mem_union,E,mem_insert,mem_singleton,not_or] at nm
    refine ⟨⟨j,move,rfl⟩,by omega,le,fun h=>nm.1.2 h.symm,?_⟩
    rintro ⟨i,hi,lim,len⟩
    have ix:i∈X:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,lim⟩
    have gi:g i=f j:=len
    exact nm.2 (mem_image.mpr ⟨i,mem_filter.mpr ⟨ix,by omega⟩,gi⟩)
  have ec:E.card<=2:=(card_insert_le _ _).trans (by simp)
  have upper (Y Z:Finset (Fin n)) (sub:Y.image f ⊆ Q ∪ (E ∪ Z.image g)) :
      Y.card<=Q.card+2+Z.card:=by
    have bound:=(card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injective _ inj] at bound
    have:=(card_union_le E (Z.image g)).trans (Nat.add_le_add ec card_image_le)
    omega
  have s:S.card<=Q.card+2+U.card:=by
    apply upper
    intro r hr
    by_cases m:r∈E ∪ U.image g
    · exact mem_union_right _ m
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hr,m⟩)
  have x:X.card<=Q.card+2+V.card:=by
    apply upper
    intro r hr
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hr
    obtain ⟨hm,le⟩:=mem_filter.mp hj
    have sj:j∈S:=mem_filter.mpr ⟨hm,by omega⟩
    have sub:S.image f ⊆ Q ∪ (E ∪ U.image g):=by
      intro y hy
      by_cases m:y∈E ∪ U.image g
      · exact mem_union_right _ m
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,m⟩)
    rcases mem_union.mp (sub (mem_image.mpr ⟨j,sj,rfl⟩)) with h|h
    · exact mem_union_left _ h
    apply mem_union_right
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    obtain ⟨i,hi,eq⟩:=mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,eq⟩)
  have sep:U ∪ V.image p ⊆ S:=by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨hm,le⟩:=mem_filter.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨hm,by omega⟩
    obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨u,le⟩:=mem_filter.mp hj
    obtain ⟨hm,lim⟩:=mem_filter.mp (mem_filter.mp u).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,p.injective.ne (mem_filter.mp hm).2⟩,?_⟩
    unfold g at le
    unfold f at lim ⊢
    omega
  have dis:Disjoint U (V.image p):=by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hi'
    have left:=(mem_filter.mp hi).2
    have right:=(mem_filter.mp (mem_filter.mp hj).1).2
    unfold g at left right
    rw [(diagonal hp).twice] at left
    omega
  have low:=card_le_card sep
  rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective] at low
  have zero:Q = ∅ := card_eq_zero.mp (by omega)
  have mem:d∈S.image f :=
    mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq⟩,off.le.trans small⟩,off⟩
  have old:d∈E ∪ U.image g:=by
    by_contra no
    have:d∈Q:=mem_sdiff.mpr ⟨mem,no⟩
    simp [zero] at this
  have notE:d ∉ E:=by simp only [E,mem_insert,mem_singleton]; omega
  obtain ⟨j,hj,eq⟩:=mem_image.mp ((mem_union.mp old).resolve_left notE)
  obtain ⟨hm,le⟩:=mem_filter.mp (mem_filter.mp hj).1
  exact ⟨j,(mem_filter.mp hm).2,le,eq⟩
end RookProof
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
def missed (p:Equiv.Perm (Fin n)) (w:Bool) :=
  (strip n w 60).filter fun i=>p i ∉ strip n w 114
def inners (p:Equiv.Perm (Fin n)) (w:Bool) :=
  (strip n w 60).filter fun i=>p i∈strip n w 60∧depth i< depth (p i)
def internal (p:Equiv.Perm (Fin n)) (w:Bool) :=
  (strip n w 60).filter fun i=>p i∈strip n w 114∧depth i< depth (p i)
def bridges (p:Equiv.Perm (Fin n)) (w:Bool) :=
  (strip n w 114).filter fun i=>p i∈strip n (!w) 114
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge.PairCover
open OMA.S_oeis_a320574 Finset
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w c:Bool} {x y z t i j:Fin n} {A B C G:Finset (Fin n)}
    {D:Finset ℤ}
def ends (p:Equiv.Perm (Fin n)) (B:Finset (Fin n)):=B ∪ B.image p
def signs (D:Finset ℤ):=D ∪ D.image Neg.neg
def eligible (p:Equiv.Perm (Fin n)) (B:Finset (Fin n)) (D:Finset ℤ) (i:Fin n) :=
  (ends p B).filter fun j=>changeDepth p i+changeDepth p j∈signs D
def straight (p:Equiv.Perm (Fin n)) (A B:Finset (Fin n)) (D:Finset ℤ) :=
  A.biUnion fun i=>(eligible p B D i).image (len p i)
def crossed (p:Equiv.Perm (Fin n)) (C:Finset (Fin n)) :=
  (ordered C).image fun a=>len p a.1 (p a.2)
theorem reverse (hp:p⁻¹=p) (i:Fin n) :
    changeDepth p (p i) = -changeDepth p i:=by
  unfold changeDepth
  rw [(diagonal hp).twice]
  omega
theorem signs_le (D:Finset ℤ):(signs D).card<=2*D.card:=by
  unfold signs
  exact (card_union_le _ _).trans (by have:=card_image_le (s:=D) (f:=Neg.neg); omega)
theorem signs_eq (pos:∀ d∈D,0< d):(signs D).card=2*D.card:=by
  have dis:Disjoint D (D.image Neg.neg):=by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    have:=pos _ hd
    have:=pos _ ha
    omega
  rw [signs,card_union_of_disjoint dis,card_image_of_injective _ neg_injective,two_mul]
theorem ends_le (p:Equiv.Perm (Fin n)) (B:Finset (Fin n)) :
    (ends p B).card<=2*B.card:=by
  unfold ends
  apply (card_union_le _ _).trans
  rw [card_image_of_injective _ p.injective,two_mul]
theorem image_ends (hp:p⁻¹=p) (B:Finset (Fin n)) :
    (ends p B).image (changeDepth p)=signs (B.image (changeDepth p)):=by
  rw [ends,signs,image_union,image_image,image_image]
  simp only [Function.comp_def,reverse hp]
theorem image_deficit {α β:Type*} [DecidableEq α] [DecidableEq β] {U V:Finset α}
    (sub:U ⊆ V) (f:α → β) :
    U.card+(V.image f).card<=V.card+(U.image f).card:=by
  have le:(V.image f).card<=((V \ U).image f).card+(U.image f).card:=by
    have bound:=card_union_le ((V \ U).image f) (U.image f)
    rw [← image_union,sdiff_union_of_subset sub] at bound
    exact bound
  have diff:=card_sdiff_add_card_eq_card sub
  have:=card_image_le (s:=V \ U) (f:=f)
  omega
theorem capacity (hp:p⁻¹=p) (pos:∀ j∈B,0< changeDepth p j)
    (D:Finset ℤ) (i:Fin n) :
    (eligible p B D i).card<=2*B.card ∧
    (eligible p B D i).card+2*(B.image (changeDepth p)).card<=2*B.card+2*D.card:=by
  let U:=eligible p B D i
  have sub:U ⊆ ends p B:=filter_subset _ _
  have direct:=ends_le p B
  refine ⟨(card_le_card sub).trans direct,?_⟩
  have pos':∀ d∈B.image (changeDepth p),0< d:=by
    intro d hd
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hd
    exact pos _ hj
  have gaps:=image_deficit sub (changeDepth p)
  rw [image_ends hp,signs_eq pos'] at gaps
  have size:(U.image (changeDepth p)).card<=(signs D).card:=by
    refine card_le_card_of_injOn (fun d=>changeDepth p i+d) ?_ ?_
    · intro d hd
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hd
      exact (mem_filter.mp hj).2
    intro a _ b _ e
    exact add_left_cancel e
  have lim:=signs_le D
  change U.card+_<=_
  omega
theorem straight_le (A:Finset (Fin n)) {k:ℕ}
    (each:∀ i∈A,(eligible p B D i).card<= k) :
    (straight p A B D).card<=A.card*k:=by
  unfold straight
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum (s:=A)
    (f:=fun i=>((eligible p B D i).image (len p i)).card)
    (g:=fun _=>k) (fun i hi=>card_image_le.trans (each i hi)))
theorem straight_bounds (hp:p⁻¹=p) (pos:∀ j∈B,0< changeDepth p j)
    (A:Finset (Fin n)) (D:Finset ℤ) :
    (straight p A B D).card<=A.card*(2*B.card) ∧
    (straight p A B D).card<=A.card*(2*(B.card-(B.image (changeDepth p)).card+D.card)):=by
  constructor
  · exact straight_le _ (fun i _=>(capacity hp pos D i).1)
  refine straight_le _ (fun i _ => ?_)
  have:=(capacity hp pos D i).2
  omega
theorem crossed_bound (p:Equiv.Perm (Fin n)) (C:Finset (Fin n)) :
    2*(crossed p C).card+C.card<=C.card^2:=by
  have bound:(crossed p C).card<=(ordered C).card:=card_image_le
  have:=ordered_sharp C
  omega
end RookProof.Corner.Edge.PairCover
namespace RookProof.Corner.Edge.PairCover
open OMA.S_oeis_a320574 Finset
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w c:Bool} {x y z t i j:Fin n} {A B C G:Finset (Fin n)}
    {D:Finset ℤ}
theorem internal_pos (hj:j∈internal p w):0< changeDepth p j :=
  sub_pos.mpr (mem_filter.mp hj).2.2
theorem internal_orbit (hp:p⁻¹=p) (hi:i∈activeRows p w 60)
    (same:wing (p i)=w) (lim:depth (p i)<=114) :
    i∈internal p w∨p i∈internal p w:=by
  obtain ⟨wi,si,mi⟩:=active_iff.mp hi
  have ne:depth (p i)≠depth i:=fun eq=>mi (depth_inj (same.trans wi.symm) eq)
  by_cases h:depth i< depth (p i)
  · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wi,si⟩,
      mem_filter.mpr ⟨mem_univ _,same,by omega⟩,h⟩)
  right
  rw [internal,mem_filter,(diagonal hp).twice]
  exact ⟨mem_filter.mpr ⟨mem_univ _,same,by omega⟩,
    mem_filter.mpr ⟨mem_univ _,wi,by omega⟩,by omega⟩
theorem both_ends (hp:p⁻¹=p) (h:i∈B∨p i∈B) :
    i∈ends p B∧p i∈ends p B:=by
  rcases h with a | b
  · exact ⟨mem_union_left _ a,mem_union_right _ (mem_image_of_mem p a)⟩
  exact ⟨mem_union_right _ (mem_image.mpr ⟨p i,b,(diagonal hp).twice i⟩),mem_union_left _ b⟩
theorem straight_member (ha:i∈A) (hb:j∈ends p B)
    (eq:changeDepth p i+changeDepth p j∈signs D) :
    len p i j∈straight p A B D :=
  mem_biUnion.mpr ⟨i,ha,mem_image_of_mem _ (mem_filter.mpr ⟨hb,eq⟩)⟩
theorem crossed_member (hp:p⁻¹=p) (hi:i∈C) (hj:p j∈C) (ne:i≠p j) :
    len p i j∈crossed p C:=by
  rcases lt_or_gt_of_ne ne with l|l
  · refine mem_image.mpr ⟨(i,p j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,l⟩,?_⟩
    exact congrArg (len p i) ((diagonal hp).twice _)
  refine mem_image.mpr ⟨(p j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,l⟩,?_⟩
  exact ((diagonal hp).same j i).trans (len_comm p j i)
theorem oriented (hp:p⁻¹=p) (hi:i∈activeRows p c 60)
    (hj:j∈activeRows p (!c) 60)
    (apart:wing (p i)≠wing (p j))
    (li:depth (p i)<=114) (lj:depth (p j)<=114)
    (pos:0< changeDepth p i+changeDepth p j)
    (dif:changeDepth p i+changeDepth p j∈D) :
    len p i j∈straight p (internal p c) (internal p (!c)) D ∪ crossed p (bridges p c):=by
  have cases':∀ a b c:Bool,a≠b → (a=c∧b = !c)∨(a = !c∧b=c):=by decide
  rcases cases' _ _ c apart with ⟨wi,wj⟩ | ⟨wi,wj⟩
  · have h:=internal_orbit hp hi wi li
    obtain ⟨f,g⟩:=both_ends hp (internal_orbit hp hj wj lj)
    apply mem_union_left
    rcases h with a|a
    · exact straight_member a f (mem_union_left _ dif)
    rw [← (diagonal hp).same i j]
    apply straight_member a g
    rw [reverse hp,reverse hp,← neg_add]
    exact mem_union_right _ (mem_image_of_mem _ dif)
  apply mem_union_right
  obtain ⟨si,di,_⟩:=active_iff.mp hi
  obtain ⟨sj,dj,_⟩:=active_iff.mp hj
  apply crossed_member hp
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,si,by omega⟩,
      mem_filter.mpr ⟨mem_univ _,wi,by omega⟩⟩
  · rw [bridges,mem_filter,(diagonal hp).twice]
    exact ⟨mem_filter.mpr ⟨mem_univ _,wj,by omega⟩,
      mem_filter.mpr ⟨mem_univ _,sj,by omega⟩⟩
  intro e
  rw [e,reverse hp] at pos
  omega
noncomputable def wanted (p:Equiv.Perm (Fin n)) (w:Bool) (x:Fin n) :=
  farRows p w x 60 ∩ gaps p w x
def deltas (x:Fin n) (G:Finset (Fin n)):=G.image fun y=>depth y-depth x
set_option maxHeartbeats 600000 in
theorem old_member (hn:8001<= n) (hp:p⁻¹=p) (first:First p r) (c:Bool)
    (hy:y∈wanted p w (r w)) (ht:t∈seen p w (r w) y) :
    probe p (r w) y t ∈
      straight p (internal p c) (internal p (!c)) (deltas (r w) (wanted p w (r w))) ∪
      crossed p (bridges p c):=by
  obtain ⟨far,miss⟩:=mem_inter.mp hy
  have s:=gap_sample first miss
  obtain ⟨i,j,e⟩:=s.endpoints hn hp ht
  obtain ⟨hi,hj⟩:=e.moves s ht miss
  have pos:0< changeDepth p i+changeDepth p j:=by rw [e.diff]; exact sub_pos.mpr s.tall
  have dif:changeDepth p i+changeDepth p j∈deltas (r w) (wanted p w (r w)):=by
    rw [e.diff]
    exact mem_image.mpr ⟨y,hy,rfl⟩
  have lim:depth (p i)<=114∧depth (p j)<=114:=by
    have cs:=e.cols
    have:=(active_iff.mp (mem_erase.mp far).2).2.1
    have:=(starts_iff.mp (mem_filter.mp ht).1).2.1
    have:=(depth_ok (p i)).lo
    have:=(depth_ok (p j)).lo
    unfold gap at cs
    omega
  have mem:probe p (r w) y t=len p i j:=by
    have apart:wing i≠wing j:=by rw [e.left,e.right]; cases w <;> decide
    rw [(s.shape (mem_filter.mp ht).1).1,len,← sq_abs ((i:ℤ)-j),
      ← sq_abs ((p i:ℤ)-p j),cross_abs apart,cross_abs e.apart,e.rows,e.cols]
  rw [mem]
  by_cases h:w=c
  · subst c
    exact oriented hp hi hj e.apart lim.1 lim.2 pos dif
  have other:c = !w:=by revert h; cases c <;> cases w <;> decide
  rw [other,len_comm]
  rw [add_comm] at pos dif
  exact oriented hp hj (by rw [Bool.not_not]; exact hi) e.apart.symm lim.2 lim.1 pos dif
end RookProof.Corner.Edge.PairCover
namespace RookProof.Corner.Edge.PairCover
open OMA.S_oeis_a320574 Finset
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w c:Bool} {x y z t i j:Fin n} {A B C G:Finset (Fin n)}
    {D:Finset ℤ}
theorem supply (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (w c:Bool) {Z:ℕ} (enough:Z+3<=(starts p (!w) 54).card) :
    (wanted p w (r w)).card*Z <=
      (straight p (internal p c) (internal p (!c)) (deltas (r w) (wanted p w (r w)))).card +
      (crossed p (bridges p c)).card:=by
  let G:=wanted p w (r w)
  let T:=G.sigma (seen p w (r w))
  have lower:G.card*Z<=T.card:=by
    unfold T
    rw [card_sigma]
    simpa using (sum_le_sum (s:=G) (f:=fun _=>Z)
      (g:=fun y=>(seen p w (r w) y).card) (fun _ hy=>by
        have:=(gap_sample first (mem_inter.mp hy).2).supply hn hp best
        omega))
  apply lower.trans
  apply le_trans _ (card_union_le _ _)
  apply card_le_card_of_injOn (fun b:Σ _:Fin n,Fin n=>probe p (r w) b.1 b.2)
  · intro b hb
    obtain ⟨hy,ht⟩:=mem_sigma.mp hb
    exact old_member hn hp first c hy ht
  intro b hb d hd eq
  obtain ⟨hy,ht⟩:=mem_sigma.mp hb
  obtain ⟨hz,hu⟩:=mem_sigma.mp hd
  obtain ⟨e,g⟩:=Sample.inject hn (gap_sample first (mem_inter.mp hy).2)
    (gap_sample first (mem_inter.mp hz).2) (mem_filter.mp ht).1 (mem_filter.mp hu).1 eq
  exact Sigma.ext e (heq_of_eq g)
theorem tag_internal (s:Sample p w x y) (far:y∈farRows p w x 60)
    (tag:Tag p x y i):i∈internal p (wing i):=by
  obtain ⟨near,same,eq⟩:=tag
  have:=(active_iff.mp (mem_erase.mp far).2).2.1
  have:=s.near
  have:=s.tall
  unfold changeDepth at eq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,by omega⟩,
    mem_filter.mpr ⟨mem_univ _,same,by omega⟩,by omega⟩
theorem unwanted (first:First p r) (c:Bool)
    (hy:y∈farRows p w (r w) 60 \ wanted p w (r w)) :
    depth y-depth (r w)∈(internal p c).image (changeDepth p) ∪
      (internal p (!c)).image (changeDepth p):=by
  obtain ⟨far,out⟩:=mem_sdiff.mp hy
  have late:y∈farRows p w (r w) 114 :=
    mem_erase.mpr ⟨(mem_erase.mp far).1,active_mono (by decide:60<=114) (mem_erase.mp far).2⟩
  have tag:∃ i,Tag p (r w) y i:=by
    by_contra no
    exact out (mem_inter.mpr ⟨far,mem_filter.mpr ⟨late,no⟩⟩)
  obtain ⟨i,h⟩:=tag
  have ok:=tag_internal (first.sample late) far h
  have choices:∀ a b:Bool,a=b∨a = !b:=by decide
  rcases choices (wing i) c with e|e
  · rw [e] at ok
    exact mem_union_left _ (mem_image.mpr ⟨i,ok,h.2.2⟩)
  rw [e] at ok
  exact mem_union_right _ (mem_image.mpr ⟨i,ok,h.2.2⟩)
theorem remaining (first:First p r) (w c:Bool) :
    (activeRows p w 60).card <=
      1+(internal p c).card+((internal p (!c)).image (changeDepth p)).card +
        (wanted p w (r w)).card:=by
  let Q:=farRows p w (r w) 60
  let G:=wanted p w (r w)
  let A:=internal p c
  let B:=internal p (!c)
  have sub:G ⊆ Q:=inter_subset_left
  have count:=card_sdiff_add_card_eq_card sub
  have l:(Q \ G).card<=(A.image (changeDepth p)).card+(B.image (changeDepth p)).card:=by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card_of_injOn (fun y=>depth y-depth (r w))
    · exact fun _ h=>unwanted first c h
    intro i hi j hj eq
    exact offset_unique (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (sub_left_inj.mp eq)
  have member:r w∈activeRows p w 60:=by
    have:=first.near w
    exact active_iff.mpr ⟨first.which w,by omega,first.moves w⟩
  have size:Q.card+1=(activeRows p w 60).card:=card_erase_add_one member
  have:=card_image_le (s:=A) (f:=changeDepth p)
  change _<=1+A.card+(B.image (changeDepth p)).card+G.card
  omega
theorem totals (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (w c:Bool) {Z:ℕ} (enough:Z+3<=(starts p (!w) 54).card) :
    let a:=(internal p c).card
    let b:=(internal p (!c)).card
    let b':=((internal p (!c)).image (changeDepth p)).card
    let j:=(bridges p c).card
    let g:=(wanted p w (r w)).card
    (activeRows p w 60).card<=1+a+b'+g∧b'<= b ∧
    2*g*Z+j<=4*a*b+j^2 ∧
    2*g*Z+j<=4*a*(b-b'+g)+j^2:=by
  have lower:=supply hn hp best first w c enough
  have upper:=crossed_bound p (bridges p c)
  let G:=wanted p w (r w)
  let D:=deltas (r w) G
  let B:=internal p (!c)
  have pos:∀ j∈B,0< changeDepth p j:=fun _ hj=>internal_pos hj
  obtain ⟨coarse,fine⟩:=straight_bounds hp pos (internal p c) D
  have dr:D.card<=G.card:=card_image_le
  have refine':=fine.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left dr (B.card-(B.image (changeDepth p)).card))))
  refine ⟨remaining first w c,card_image_le,?_,?_⟩
  · linarith only [lower,upper,coarse]
  · linarith only [lower,upper,refine']
end RookProof.Corner.Edge.PairCover
namespace RookProof.Corner.Edge.PairCover
open OMA.S_oeis_a320574 Finset
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w c:Bool} {x y z t i j:Fin n} {A B C G:Finset (Fin n)}
    {D:Finset ℤ}
theorem transfer {m a b b' j g z:ℕ} {L:ℤ}
    (tot:m<=1+a+b'+g∧b'<= b ∧
      2*g*z+j<=4*a*b+j^2∧2*g*z+j<=4*a*(b-b'+g)+j^2)
    (gap:(m:ℤ)=1+((a:ℤ)+b)+L) :
    2*L*(z:ℤ)<=4*(a:ℤ)*b+j*((j:ℤ)-1) ∧
    ∃ v:ℤ,0<= v∧2*(L+v)*(z:ℤ)<=4*(a:ℤ)*(L+2*v)+j*((j:ℤ)-1):=by
  obtain ⟨base,le,low,high⟩:=tot
  zify [le] at base low high
  have repeat':(b:ℤ)-b'<=(g:ℤ)-L:=by omega
  have nonneg:0<=(g:ℤ)-L:=by omega
  constructor
  · have scaled:=mul_le_mul_of_nonneg_right (show L<=(g:ℤ) by omega)
      (Int.natCast_nonneg z)
    linarith only [low,scaled]
  refine ⟨(g:ℤ)-L,nonneg,?_⟩
  have scaled:=mul_le_mul_of_nonneg_left repeat' (Int.natCast_nonneg a)
  linarith only [scaled,high]
theorem bridges_flip (hp:p⁻¹=p) (w:Bool) :
    (bridges p w).card=(bridges p (!w)).card:=by
  have sub (v:Bool):(bridges p v).card<=(bridges p (!v)).card:=by
    apply card_le_card_of_injOn p _ p.injective.injOn
    intro i hi
    obtain ⟨a,b⟩:=mem_filter.mp hi
    rw [mem_coe,bridges,mem_filter,(diagonal hp).twice,Bool.not_not]
    exact ⟨b,a⟩
  exact le_antisymm (sub w) (by simpa only [Bool.not_not] using sub (!w))
theorem enough_starts (hn:8001<= n) (few:∃ q,(mobile p q).card<=26)
    (hi:(activeRows p (!w) 60).card<=(activeRows p w 60).card) :
    (52-min ((activeRows p w 60).card:ℤ) 26).toNat+3<=(starts p (!w) 54).card:=by
  have lim:=card_le_card (active_mono (p:=p) (w:=!w) (by decide:54<=60))
  have eq:=starts_card (p:=p) (w:=!w) (h:=54) (by omega)
  have inc (q:Bool):(activeRows p q 60).card<=(mobile p q).card :=
    card_le_card (active_mono (by decide:60<=114))
  obtain ⟨q,hq⟩:=few
  have choices:∀ a b:Bool,a=b∨a = !b:=by decide
  have small:=(inc q).trans hq
  rcases choices q w with e|e <;> rw [e] at small <;> omega
theorem oriented_probe (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∃ q,(mobile p q).card<=26)
    (hi:(activeRows p (!w) 60).card<=(activeRows p w 60).card)
    (c:Bool) :
    let m:ℤ:=(activeRows p w 60).card
    let a:ℤ:=(internal p c).card
    let b:ℤ:=(internal p (!c)).card
    let J:ℤ:=(bridges p c).card
    ∀ L:ℤ,m=1+(a+b)+L →
      let Z:=52-min m 26
      2*L*Z<=4*a*b+J*(J-1) ∧
      ∃ v:ℤ,0<= v∧2*(L+v)*Z<=4*a*(L+2*v)+J*(J-1):=by
  intro m a b J L gap
  let Z:=52-min m 26
  have eq:(Z.toNat:ℤ)=Z:=Int.toNat_of_nonneg (by unfold Z; omega)
  have h:=transfer (totals hn hp best first w c (enough_starts hn few hi)) gap
  change 2*L*(Z.toNat:ℤ)<=_∧∃ v:ℤ,0<= v∧2*(L+v)*(Z.toNat:ℤ)<=_ at h
  rw [eq] at h
  exact h
theorem probe_bounds (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∃ q,(mobile p q).card<=26) (s:Bool) :
    let m:ℤ:=max ((activeRows p s 60).card:ℤ) ((activeRows p (!s) 60).card:ℤ)
    let x:ℤ:=(internal p s).card
    let y:ℤ:=(internal p (!s)).card
    let J:ℤ:=(bridges p s).card
    11<= m → ∀ L:ℤ,1<=L → m=1+(x+y)+L →
      let Z:=52-min m 26
      2*L*Z<=4*x*y+J*(J-1) ∧
      ∃ v:ℤ,0<= v∧2*(L+v)*Z<=4*min x y*(L+2*v)+J*(J-1):=by
  intro m x y J _ L _ gap Z
  have choose:∃ w:Bool,(activeRows p (!w) 60).card<=(activeRows p w 60).card ∧
      m=((activeRows p w 60).card:ℤ):=by
    unfold m
    by_cases a:(activeRows p (!s) 60).card<=(activeRows p s 60).card
    · exact ⟨s,a,by omega⟩
    exact ⟨!s,by rw [Bool.not_not]; omega,by omega⟩
  obtain ⟨w,hi,em⟩:=choose
  unfold Z
  rw [em] at gap ⊢
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    exact oriented_probe hn hp best first few hi s L gap
  rw [min_eq_right h,show 4*x*y=4*y*x by ring]
  have g:=oriented_probe hn hp best first few hi (!s)
  rw [Bool.not_not,← bridges_flip hp s] at g
  rw [add_comm x y] at gap
  exact g L gap
theorem ten (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∃ q,(mobile p q).card<=26) (s:Bool)
    {a b e f u v ka kb da db:ℤ}
    (counts:RookProof.Seven.Counts a b (internal p s).card (internal p (!s)).card
      e f u v ka kb da db (bridges p s).card
      (max ((activeRows p s 60).card:ℤ) ((activeRows p (!s) 60).card:ℤ))) :
    max ((activeRows p s 60).card:ℤ) ((activeRows p (!s) 60).card:ℤ)<=10 :=
  counts.ten (probe_bounds hn hp best first few s)
end RookProof.Corner.Edge.PairCover
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {α β:Type*} [DecidableEq α]
    {A B:Finset α} {T:Finset β} {f:α → ℤ}
def repeats (S:Finset α) (f:α → ℤ):=S.card-(S.image f).card
omit [DecidableEq α] in
theorem repeats_add (S:Finset α) (f:α → ℤ) :
    repeats S f+(S.image f).card=S.card :=
  Nat.sub_add_cancel card_image_le
theorem repeats_mono (f:α → ℤ) (sub:A ⊆ B):repeats A f<= repeats B f:=by
  have incl:B.image f ⊆ A.image f ∪ (B \ A).image f:=by
    intro c hc
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hc
    by_cases h:a∈A
    · exact mem_union_left _ (mem_image_of_mem f h)
    exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨ha,h⟩))
  have k:=(card_le_card incl).trans (card_union_le _ _)
  have e:=card_sdiff_add_card_eq_card sub
  have d:((B \ A).image f).card<=(B \ A).card:=card_image_le
  have:=repeats_add A f
  have:=repeats_add B f
  omega
theorem select_distinct (A:Finset α) (f:α → ℤ) :
    ∃ U ⊆ A,U.card=repeats A f∧Set.InjOn f ((A \ U:Finset _):Set α):=by
  classical
  rcases isEmpty_or_nonempty α with empty|ne
  · have e:A = ∅ := eq_empty_of_forall_notMem (fun x _=>empty.false x)
    subst A
    exact ⟨∅,by simp,by simp [repeats],by simp⟩
  have ex (v:ℤ) (hv:v∈A.image f):∃ a∈A,f a=v:=mem_image.mp hv
  choose! g hg eq using ex
  let P:=(A.image f).image g
  have incl:P ⊆ A:=by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=mem_image.mp ha
    exact hg v hv
  have size:P.card=(A.image f).card:=by
    apply card_image_iff.mpr
    intro v hv w hw h
    rw [←eq v hv,←eq w hw,h]
  refine ⟨A \ P,sdiff_subset,by rw [card_sdiff_of_subset incl,size]; rfl,?_⟩
  have sub (a:α) (ha:a∈A \ (A \ P)):a∈P:=by
    by_contra no
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,no⟩)
  intro a ha b hb h
  obtain ⟨v,hv,rfl⟩:=mem_image.mp (sub _ ha)
  obtain ⟨w,hw,rfl⟩:=mem_image.mp (sub _ hb)
  rw [eq v hv,eq w hw] at h
  exact congrArg g h
theorem pairs_one {d:ℤ} (x y:β → α)
    (left:∀ i∈T,x i∈A) (right:∀ i∈T,y i∈B)
    (diff:∀ i∈T,f (x i)+f (y i)=d)
    (inj:∀ i∈T,∀ j∈T,x i=x j → y i=y j → i=j) :
    T.card<=A.card+repeats B f+repeats A f*repeats B f:=by
  obtain ⟨U,_,hu,iu⟩:=select_distinct A f
  obtain ⟨V,_,hv,iv⟩:=select_distinct B f
  let S:=T.filter (fun t=>y t∈V)
  have a:(T.filter (fun i=>y i ∉ V)).card<=A.card:=by
    apply card_le_card_of_injOn x (fun i hi=>left i (mem_filter.mp hi).1)
    intro i hi j hj eq
    obtain ⟨h,u⟩:=mem_filter.mp hi
    obtain ⟨k,v⟩:=mem_filter.mp hj
    have e:=diff i h
    rw [eq] at e
    exact inj i h j k eq (iv (mem_sdiff.mpr ⟨right i h,u⟩)
      (mem_sdiff.mpr ⟨right j k,v⟩) (add_left_cancel (e.trans (diff j k).symm)))
  have b:(S.filter (fun i=>x i ∉ U)).card<=V.card:=by
    apply card_le_card_of_injOn y (fun i hi=>(mem_filter.mp (mem_filter.mp hi).1).2)
    intro i hi j hj eq
    obtain ⟨h,u⟩:=mem_filter.mp hi
    obtain ⟨k,v⟩:=mem_filter.mp hj
    have h':=(mem_filter.mp h).1
    have k':=(mem_filter.mp k).1
    have e:=diff i h'
    rw [eq] at e
    exact inj i h' j k' (iu (mem_sdiff.mpr ⟨left i h',u⟩)
      (mem_sdiff.mpr ⟨left j k',v⟩) (add_right_cancel (e.trans (diff j k').symm))) eq
  have c:(S.filter (fun i=>x i∈U)).card<=U.card*V.card:=by
    rw [←card_product]
    apply card_le_card_of_injOn (fun t=>(x t,y t))
    · intro i hi
      obtain ⟨h,k⟩:=mem_filter.mp hi
      exact mem_product.mpr ⟨k,(mem_filter.mp h).2⟩
    intro i hi j hj eq
    exact inj i (mem_filter.mp (mem_filter.mp hi).1).1 j
      (mem_filter.mp (mem_filter.mp hj).1).1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rw [←hu,←hv]
  have size:S.card+(T.filter (fun i=>y i ∉ V)).card=T.card :=
    card_filter_add_card_filter_not (s:=T) (fun i=>y i∈V)
  have size':=card_filter_add_card_filter_not (s:=S) (fun i=>x i∈U)
  omega
theorem pairs_total {d:ℤ} (x y:β → α)
    (left:∀ i∈T,x i∈A) (right:∀ i∈T,y i∈B)
    (diff:∀ i∈T,f (x i)+f (y i)=d)
    (inj:∀ i∈T,∀ j∈T,x i=x j → y i=y j → i=j)
    (apart:Disjoint A B) {K:ℕ} (bound:repeats (A ∪ B) f<=K) :
    4*T.card<=2*(A.card+B.card)+2*K+K^2:=by
  have a:=pairs_one x y left right diff inj
  have b:=pairs_one y x right left
    (fun i hi=>(add_comm _ _).trans (diff i hi))
    (fun i hi j hj u v=>inj i hi j hj v u)
  have s:repeats A f+repeats B f<=K:=by
    have e:=repeats_add (A ∪ B) f
    rw [card_union_of_disjoint apart,image_union] at e
    have:=card_union_le (A.image f) (B.image f)
    have:=repeats_add A f
    have:=repeats_add B f
    omega
  have c:=Nat.pow_le_pow_left s 2
  have t:4*repeats A f*repeats B f<=(repeats A f+repeats B f)^2:=by
    rcases le_total (repeats A f) (repeats B f) with h|h <;> nlinarith only [h]
  linarith only [a,b,t,c,s]
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n} {w:Bool}
    {x y i:Fin n} {h H:ℕ}
def region (p:Equiv.Perm (Fin n)) (h:ℕ) :=
  activeRows p true h ∪ activeRows p false h
theorem region_pair (p:Equiv.Perm (Fin n)) (w:Bool) (h:ℕ) :
    region p h=activeRows p w h ∪ activeRows p (!w) h:=by
  cases w <;> simp [region,union_comm]
theorem region_apart (p:Equiv.Perm (Fin n)) (w:Bool) (h:ℕ) :
    Disjoint (activeRows p w h) (activeRows p (!w) h):=by
  apply disjoint_left.mpr
  intro i hi hj
  have e:=(active_iff.mp hi).1.symm.trans (active_iff.mp hj).1
  cases w <;> contradiction
theorem region_size (p:Equiv.Perm (Fin n)) (w:Bool) (h:ℕ) :
    (region p h).card=(activeRows p w h).card+(activeRows p (!w) h).card:=by
  rw [region_pair p w h,card_union_of_disjoint (region_apart p w h)]
theorem region_iff:i∈region p h↔depth i<= h∧p i≠i:=by
  simp only [region,mem_union,active_iff]
  cases wing i <;> simp
theorem region_mono (p:Equiv.Perm (Fin n)) (le:h<=H) :
    region p h ⊆ region p H:=by
  intro i hi
  rw [region_iff] at hi ⊢
  exact ⟨by omega,hi.2⟩
def errors (p:Equiv.Perm (Fin n)) (h:ℕ):=repeats (region p h) (changeDepth p)
theorem Marked.errors_le {U:Finset (Fin n)} (m:Marked p w U) :
    errors p 60<=U.card:=by
  have sub:region p 60 ⊆ bothRows p w:=by
    unfold bothRows
    rw [←region_pair p w 114]
    exact region_mono _ (by decide)
  apply (repeats_mono (changeDepth p) sub).trans
  let R:=bothRows p w
  have lim:(R \ U).card<=(R.image (changeDepth p)).card:=by
    apply card_le_card_of_injOn (changeDepth p) _ m.clear
    exact fun i hi=>mem_image_of_mem _ (mem_sdiff.mp hi).1
  have:=card_sdiff_add_card_inter R U
  have cap:(R ∩ U).card<=U.card:=card_le_card inter_subset_right
  change R.card-(R.image (changeDepth p)).card<=U.card
  omega
theorem errors_front (first:First p r) (w:Bool) :
    errors p 60+(activeRows p w 114).card <=
      (region p 60).card+(gaps p w (r w)).card+1:=by
  let x:=r w
  let T:=farRows p w x 114
  let G:=gaps p w x
  have lim:(T \ G).card<=((region p 60).image (changeDepth p)).card:=by
    apply card_le_card_of_injOn (fun y=>depth y-depth x)
    · intro y hy
      obtain ⟨hr,no⟩:=mem_sdiff.mp hy
      have tag:∃ i,Tag p x y i:=by
        by_contra bad
        exact no (mem_filter.mpr ⟨hr,bad⟩)
      obtain ⟨i,hi⟩:=tag
      have s:=first.sample hr
      have a:=s.near
      have b:=hi.1
      exact mem_image.mpr ⟨i,region_iff.mpr ⟨by unfold x at b; omega,
        (hi.moved s).2⟩,hi.2.2⟩
    intro i hi j hj eq
    exact offset_unique (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (sub_left_inj.mp eq)
  have hx:x∈activeRows p w 114 :=
    active_iff.mpr ⟨first.which _,by have:=first.near w; unfold x; omega,first.moves _⟩
  have t:T.card=(activeRows p w 114).card-1:=card_erase_of_mem hx
  have e:errors p 60+((region p 60).image (changeDepth p)).card=(region p 60).card :=
    repeats_add _ _
  have:=card_sdiff_add_card_inter T G
  have cap:(T ∩ G).card<=G.card:=card_le_card inter_subset_right
  change _<=(region p 60).card+G.card+1
  omega
theorem errors_bound (hp:p⁻¹=p) (first:First p r)
    (few:∀ w,(activeRows p w 60).card<=10)
    {g:ℕ} (bound:∀ w,(gaps p w (r w)).card<= g) :
    2*errors p 60<=13+3*g:=by
  obtain ⟨w,hw⟩:∃ w,(activeRows p (!w) 114).card<=(activeRows p w 114).card:=by
    rcases le_total (activeRows p false 114).card (activeRows p true 114).card with le|le
    · exact ⟨true,le⟩
    exact ⟨false,le⟩
  have a:=errors_front first w
  rw [region_size p w 60] at a
  obtain ⟨U,hU,lim⟩:=marking hp first w
  have:=hU.errors_le
  have:=few (!w)
  have:=bound w
  omega
theorem gaps_stock (hn:8001<= n) (few:∀ w,(activeRows p w 60).card<=10)
    (w:Bool):42+3<=(starts p (!w) 54).card:=by
  have t:=(card_le_card (active_mono (p:=p) (w:=!w) (by decide:54<=60))).trans
    (few (!w))
  have:=starts_card (p:=p) (w:=!w) (h:=54) (by omega)
  omega
theorem no_gaps (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∀ w,(activeRows p w 60).card<=10)
    (w:Bool):(gaps p w (r w)).card<=0:=by
  have two (v:Bool):(gaps p v (r v)).card<=2:=by
    have:=(finite_scarcity hn hp best first v (gaps_stock hn few v)).trans
      (Nat.mul_le_mul (few v) (few (!v)))
    omega
  have e:=errors_bound hp first few two
  have err:repeats (activeRows p w 60 ∪ activeRows p (!w) 60) (changeDepth p)<=9:=by
    rw [← region_pair p w 60]
    unfold errors at e
    omega
  by_contra! pos
  obtain ⟨y,miss⟩:=card_pos.mp pos
  have s:=gap_sample first miss
  let T:=seen p w (r w) y
  have:Nonempty (Fin n):=⟨y⟩
  choose! f g good using (fun t (ht:t∈T)=>s.endpoints hn hp ht)
  have lim:=pairs_total (T:=T) f g
    (fun i hi=>((good i hi).moves s hi miss).1)
    (fun i hi=>((good i hi).moves s hi miss).2)
    (fun i hi=>(good i hi).diff) (by
      intro i hi j hj eq et
      have h:=good i hi
      rw [eq,et] at h
      exact (Endpoints.determine s s hi hj h (good j hj)).2)
    (region_apart p w 60) err
  have:=few w
  have:=few (!w)
  have:=gaps_stock hn few w
  have:=s.supply hn hp best
  unfold T at lim
  omega
theorem six_repeats (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∀ w,(activeRows p w 60).card<=10) :
    errors p 60<=6:=by
  have:=errors_bound hp first few (no_gaps hn hp best first few)
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z t u i j:Fin n} {h:ℕ}
structure Long (p:Equiv.Perm (Fin n)) (w:Bool) (x y:Fin n) (h:ℕ):Prop where
  which:wing x=w
  near:depth x<=6
  moved:p x≠x
  tall:depth x< depth y
  length:depth y-depth x<=250
  col:wing y=w
  mobile:p y≠y
  width:h<=35
def Assigned (p:Equiv.Perm (Fin n)) (x y:Fin n) (h:ℕ):Prop :=
  ∃ i,depth i<= depth x+h∧wing (p i)=wing i∧changeDepth p i=depth y-depth x
theorem cross291 {a b:Fin n} {d:ℤ} (hn:8001<= n) (hd:d<=291)
    (eq : |(a:ℤ)-b| = side n-d):wing a≠wing b∧gap a b=d:=by
  have ne:wing a≠wing b:=by
    intro same
    have test:(2*(a:ℤ)<= side n)↔(2*(b:ℤ)<= side n):=by
      unfold wing at same
      simpa only [decide_eq_true_eq] using (show decide (2*(a:ℤ)<= side n)=true ↔
        decide (2*(b:ℤ)<= side n)=true by rw [same])
    rw [abs_eq_max_neg] at eq
    unfold side at test eq
    omega
  rw [cross_abs ne] at eq
  exact ⟨ne,by omega⟩
theorem Long.shape (s:Long p w x y h) (ht:t∈starts p (!w) h) :
    probe p x y t=(side n-gap t x)^2+(side n-gap t y)^2 ∧
      gap t x<=41∧gap t y<=291∧gap t x< gap t y:=by
  obtain ⟨hw,near,fix⟩:=starts_iff.mp ht
  have wy:=s.col
  have:=s.length
  have:=s.width
  have cross:wing t≠w:=by rw [hw]; cases w <;> decide
  rw [probe,fix,opposite_sq (show wing t≠wing x by rw [s.which]; exact cross),
    opposite_sq (show wing t≠wing y by rw [wy]; exact cross)]
  unfold gap
  have:=s.near
  have:=s.tall
  refine ⟨by ring, ?_⟩
  omega
theorem Long.bound (s:Long p w x y h) (hn:8001<= n) (ht:t∈starts p (!w) h) :
    CornerBounds (side n) (gap t x) (gap t y):=by
  obtain ⟨_,a,b,c⟩:=s.shape ht
  have d:gap t y-gap t x<=250:=by unfold gap; have:=s.length; omega
  have m:8000<= side n:=by unfold side; omega
  have u:=gap_nonneg t x
  have v:=gap_nonneg t y
  refine ⟨u,v,by omega,?_,?_⟩
  · have e:=mul_le_mul (show gap t x+2<=43 by omega)
      (show gap t y+2<=293 by omega) (by omega) (by norm_num)
    linarith only [e,m]
  · have e:=pow_le_pow_left₀ (show 0<= gap t y-gap t x by omega) d 2
    linarith only [e,m,a,b]
theorem Long.inject (hn:8001<= n) (s:Long p w x y h) (o:Long p w x z h)
    (ht:t∈starts p (!w) h) (hu:u∈starts p (!w) h)
    (eq:probe p x y t=probe p x z u):y=z∧t=u:=by
  obtain ⟨f,a,b,c⟩:=s.shape ht
  obtain ⟨g,d,e,l⟩:=o.shape hu
  rw [f,g] at eq
  have n8:8000<= side n:=by unfold side; omega
  have ok:=s.bound hn ht
  have h1:=gap_nonneg u x
  have h2:=gap_nonneg u z
  have h3:=ok.unique (u:=side n-gap u x) (v:=side n-gap u z)
    (by omega) (by omega) (by omega) (by omega) eq.symm
  have facts:gap t x=gap u x∧gap t y=gap u z:=by omega
  have ht':=(starts_iff.mp ht).1
  have hu':=(starts_iff.mp hu).1
  have y':=s.col
  have z':=o.col
  unfold gap at facts
  exact ⟨depth_inj (y'.trans z'.symm) (by omega),depth_inj (ht'.trans hu'.symm) (by omega)⟩
def longSeen (p:Equiv.Perm (Fin n)) (w:Bool) (x y:Fin n) (h:ℕ) :=
  (starts p (!w) h).filter fun t=>probe p x y t∈marks p
theorem Long.supply (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (s:Long p w x y h) :
    (starts p (!w) h).card<=(longSeen p w x y h).card+3:=by
  let T:=starts p (!w) h
  have fixed:∀ i∈T,p i=i:=fun _ h=>(starts_iff.mp h).2.2
  have hy:=s.mobile
  have xy:x≠y:=fun h=>s.tall.ne (congrArg depth h)
  have supply:=diagonal_probe hp best s.moved hy xy T (fun h=>s.moved (fixed x h))
    (fun h=>hy (p.injective (fixed (p y) h)))
  have inj:Set.InjOn (probe p x y) (T:Set (Fin n)) :=
    fun _ ht _ hu eq=>(s.inject hn s ht hu eq).2
  have sub:T.image (probe p x y) ∩ marks p ⊆ (longSeen p w x y h).image (probe p x y):=by
    intro q h
    obtain ⟨a,b⟩:=mem_inter.mp h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp a
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,b⟩,rfl⟩
  have bound:=(card_le_card sub).trans card_image_le
  have d:=card_sdiff_add_card_inter (T.image (probe p x y)) (marks p)
  rw [card_image_iff.mpr inj] at d
  change T.card<=_
  omega
theorem Long.endpoints (hn:8001<= n) (hp:p⁻¹=p)
    (s:Long p w x y h) (ht:t∈longSeen p w x y h) :
    ∃ i j:Fin n,Endpoints p w x y t i j:=by
  obtain ⟨ht',old⟩:=mem_filter.mp ht
  obtain ⟨u,v,_,eq⟩:=mem_marks.mp old
  obtain ⟨e,a,b,_⟩:=s.shape ht'
  have ok:=s.bound hn ht'
  have absLim (a b:Fin n) : |(a:ℤ)-b| <= side n:=by
    rw [abs_le]
    unfold side
    omega
  obtain ⟨i,j,lt,rx,cy⟩:=ok.orient hp (absLim v u) (absLim (p v) (p u)) (eq.trans e)
  have row : |(i:ℤ)-j| = side n-gap t x:=by
    rw [abs_sub_comm,abs_of_nonneg (by omega:0<=(j:ℤ)-i)]
    exact rx
  have col : |(p i:ℤ)-p j| = side n-gap t y:=by rwa [abs_sub_comm]
  obtain ⟨ij,dx⟩:=cross291 hn (by omega) row
  obtain ⟨ab,dy⟩:=cross291 hn (by omega) col
  by_cases same:wing i=w
  · have opp:wing j = !w:=by rw [same] at ij; revert ij; cases w <;> cases wing j <;> decide
    exact ⟨i,j,same,opp,ab,dx,dy⟩
  have opp:wing i = !w:=by revert same; cases w <;> cases wing i <;> decide
  have r:wing j=w:=by rw [opp] at ij; revert ij; cases w <;> cases wing j <;> decide
  exact ⟨j,i,r,opp,ab.symm,by simp only [gap,add_comm] at dx dy ⊢; omega,by simp only [gap,add_comm] at dx dy ⊢; omega⟩
theorem Endpoints.move_long (e:Endpoints p w x y t i j)
    (s:Long p w x y h) (ht:t∈longSeen p w x y h) (no:¬Assigned p x y h) :
    i∈activeRows p w (h+6)∧j∈activeRows p (!w) (h+6):=by
  have d:=e.diff
  have near:=s.near
  have h1:=(s.shape (mem_filter.mp ht).1).2.1
  have h2:=(starts_iff.mp (mem_filter.mp ht).1).2.1
  have h3:=e.rows
  unfold gap at h3
  rw [← e.rows,gap] at h1
  have:=(depth_ok i).lo
  have:=(depth_ok j).lo
  refine ⟨active_iff.mpr ⟨e.left,by omega,?_⟩,active_iff.mpr ⟨e.right,by omega,?_⟩⟩
  · intro hi
    have opp:wing (p j)≠w:=by simpa only [hi,e.left,ne_comm] using e.apart
    have same:wing (p j)=wing j:=by
      rw [e.right]
      revert opp
      cases w <;> cases wing (p j) <;> decide
    rw [show changeDepth p i=0 by unfold changeDepth; rw [hi,sub_self]] at d
    exact no ⟨j,by omega,same,by omega⟩
  · intro hj
    have opp:wing (p i) ≠ !w:=by simpa only [hj,e.right] using e.apart
    have same:wing (p i)=wing i:=by
      rw [e.left]
      revert opp
      cases w <;> cases wing (p i) <;> decide
    rw [show changeDepth p j=0 by unfold changeDepth; rw [hj,sub_self]] at d
    exact no ⟨i,by omega,same,by omega⟩
theorem Endpoints.first_excluded (s:Long p w x y h) (ht:t∈longSeen p w x y h)
    (e:Endpoints p w x y t i j) (no:¬Assigned p x y h):i≠x:=by
  intro eq
  obtain ⟨hw,_,fix⟩:=starts_iff.mp (mem_filter.mp ht).1
  have a:=e.rows
  rw [eq,gap,gap] at a
  have jt:=depth_inj (e.right.trans hw.symm) (by omega:depth j=depth t)
  exact (active_iff.mp (e.move_long s ht no).2).2.2 (by rwa [jt])
theorem Long.cost (s:Long p w x y h) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) (no:¬Assigned p x y h)
    {K:ℕ} (bound:errors p (h+6)<=K) :
    4*(starts p (!w) h).card+2 <=
      12+2*(region p (h+6)).card+2*K+K^2:=by
  let T:=longSeen p w x y h
  let A:=(activeRows p w (h+6)).erase x
  let B:=activeRows p (!w) (h+6)
  have lim:repeats (A ∪ B) (changeDepth p)<=K:=by
    apply le_trans _ bound
    apply repeats_mono
    rw [region_pair p w (h+6)]
    exact union_subset_union (erase_subset _ _) (Subset.refl _)
  have dis:Disjoint A B:=Disjoint.mono_left (erase_subset _ _) (region_apart _ _ _)
  have:Nonempty (Fin n):=⟨x⟩
  choose! f g good using (fun t (ht:t∈T)=>s.endpoints hn hp ht)
  have left (t:Fin n) (ht:t∈T):f t∈A :=
    mem_erase.mpr ⟨Endpoints.first_excluded s ht (good t ht) no,
      ((good t ht).move_long s ht no).1⟩
  have right (t:Fin n) (ht:t∈T):g t∈B :=
    ((good t ht).move_long s ht no).2
  have eq:=pairs_total f g left right (fun t ht=>(good t ht).diff) (by
    intro i hi j hj e k
    have u:=(good i hi).rows
    rw [e,k,(good j hj).rows] at u
    unfold gap at u
    have a:=(starts_iff.mp (mem_filter.mp hi).1).1
    have b:=(starts_iff.mp (mem_filter.mp hj).1).1
    exact depth_inj (a.trans b.symm) (by omega)) dis lim
  have m:x∈activeRows p w (h+6) :=
    active_iff.mpr ⟨s.which,by have:=s.near; omega,s.moved⟩
  have a:A.card=(activeRows p w (h+6)).card-1:=card_erase_of_mem m
  have:=card_pos.mpr ⟨x,m⟩
  rw [region_size p w]
  have:=s.supply hn hp best
  unfold B T at eq
  omega
def peak (p:Equiv.Perm (Fin n)) (h:ℕ) :=
  max (activeRows p true h).card (activeRows p false h).card
theorem peak_le {c:ℕ} (few:∀ w,(activeRows p w h).card<= c):peak p h<= c :=
  max_le (few true) (few false)
theorem peak_side (p:Equiv.Perm (Fin n)) (w:Bool) (h:ℕ) :
    (activeRows p w h).card<= peak p h:=by
  cases w
  · exact le_max_right _ _
  exact le_max_left _ _
theorem peak_mono (p:Equiv.Perm (Fin n)) {a b:ℕ} (le:a<= b) :
    peak p a<= peak p b :=
  peak_le (fun w=>(card_le_card (active_mono le)).trans (peak_side p w b))
theorem region_peak (p:Equiv.Perm (Fin n)) (h:ℕ) :
    (region p h).card<=2*peak p h:=by
  rw [region_size p true h]
  have:=peak_side p true h
  have:=peak_side p (!true) h
  omega
theorem errors_mono (p:Equiv.Perm (Fin n)) {a b:ℕ} (le:a<= b) :
    errors p a<= errors p b:=repeats_mono _ (region_mono p le)
theorem Long.limit (s:Long p w x y h) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) (no:¬Assigned p x y h)
    {K:ℕ} (bound:errors p (h+6)<=K) :
    4*h<=6+8*peak p (h+6)+2*K+K^2:=by
  have:=s.cost hn hp best no bound
  have:=s.width
  have:=starts_card (p:=p) (w:=!w) (h:=h) (by omega)
  have:=region_peak p (h+6)
  have:=(peak_side p (!w) h).trans (peak_mono p (show h<= h+6 by omega))
  omega
def Valid (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (y:Fin n) :=
  p y≠y∧0< offset r y∧offset r y<=250
def offsets (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) :=
  (univ.filter fun y=>p y≠y∧0< offset r y∧offset r y<=250).image (offset r)
def System (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (h:ℕ) :=
  ∀ y:Fin n,Valid p r y → Assigned p (r (wing y)) y h
theorem Valid.long (first:First p r) (valid:Valid p r y) (hh:h<=35) :
    Long p (wing y) (r (wing y)) y h :=
  ⟨first.which _,first.near _,first.moves _,sub_pos.mp valid.2.1,valid.2.2,rfl,valid.1,hh⟩
theorem system_35 (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∀ w,(activeRows p w 60).card<=10) :
    System p r 35:=by
  intro y hy
  by_contra no
  have k:=(errors_mono p (by decide:35+6<=60)).trans (six_repeats hn hp best first few)
  have:=(peak_mono p (by decide:35+6<=60)).trans (peak_le few)
  have:=(hy.long first (by decide:35<=35)).limit hn hp best no k
  omega
theorem Assigned.movement (a:Assigned p (r (wing y)) y h) (valid:Valid p r y) :
    ∃ i:Fin n,p i≠i∧depth i<= depth (r (wing y))+h∧depth (p i)<= depth y+h ∧
      changeDepth p i=offset r y:=by
  obtain ⟨i,hi,_,e⟩:=a
  have pos:=valid.2.1
  unfold offset at pos
  have neat:=e
  unfold changeDepth at neat
  refine ⟨i,?_,hi,by omega,e⟩
  intro fix
  rw [fix] at neat
  omega
theorem First.valid {H:ℕ} (first:First p r) (hy:y∈farRows p w (r w) H)
    (lim:H<=250):Valid p r y:=by
  obtain ⟨ne,h⟩:=mem_erase.mp hy
  obtain ⟨wy,upper,m⟩:=active_iff.mp h
  have l:=first.least y m
  have same:depth y≠depth (r w):=fun e=>ne (depth_inj (wy.trans (first.which w).symm) e)
  have:=(depth_ok (r w)).lo
  rw [offset,wy] at l
  refine ⟨m,?_⟩
  rw [offset,wy]
  omega
theorem System.front {H:ℕ} (sys:System p r h) (first:First p r) (fit:h+6<=H) :
    offsets p r ⊆ (region p H).image (changeDepth p):=by
  intro d hd
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
  have v:Valid p r y:=(mem_filter.mp hy).2
  obtain ⟨i,m,a,_,eq⟩:=(sys y v).movement v
  have e:=first.near (wing y)
  exact mem_image.mpr ⟨i,region_iff.mpr ⟨by omega,m⟩,eq⟩
theorem System.pack {H K:ℕ} (sys:System p r h) (first:First p r) (hp:p⁻¹=p)
    (fit:h+6<=H) (size:h+K<=H) (lim:K<=250) :
    (offsets p r).card+peak p K+errors p H<=(region p H).card+1:=by
  let D:=offsets p r
  let T:=(region p H).image (changeDepth p)
  obtain ⟨w,eq⟩:∃ w,peak p K=(activeRows p w K).card:=by
    rcases le_total (activeRows p true K).card (activeRows p false K).card with le|le
    · exact ⟨false,max_eq_right le⟩
    exact ⟨true,max_eq_left le⟩
  let B:=farRows p w (r w) K
  let g (i:Fin n) := -offset r i
  have incl:B.image g ⊆ T:=by
    intro d hd
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
    have v:=first.valid hy lim
    obtain ⟨i,m,_,a,e⟩:=(sys y v).movement v
    have:=(active_iff.mp (mem_erase.mp hy).2).2.1
    refine mem_image.mpr ⟨p i,region_iff.mpr ⟨by omega,p.injective.ne m⟩,?_⟩
    unfold g
    rw [←e]
    unfold changeDepth
    rw [(diagonal hp).twice]
    ring
  have dis:Disjoint D (B.image g):=by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    obtain ⟨b,hb,e⟩:=mem_image.mp hd
    have:=(first.valid ha lim).2.1
    have:=(mem_filter.mp hb).2.2.1
    unfold g at e
    omega
  have inj:Set.InjOn g (B:Set (Fin n)):=by
    intro i hi j hj e
    have u:=(active_iff.mp (mem_erase.mp hi).2).1
    have v:=(active_iff.mp (mem_erase.mp hj).2).1
    exact offset_inj (u.trans v.symm) (neg_inj.mp e)
  have count:=card_le_card (union_subset (sys.front first fit) incl)
  rw [card_union_of_disjoint dis,card_image_iff.mpr inj] at count
  have le:peak p K<=B.card+1:=by
    rw [eq]
    unfold B farRows
    by_cases m:r w∈activeRows p w K
    · rw [card_erase_of_mem m]; omega
    rw [erase_eq_of_notMem m]
    omega
  have d:errors p H+T.card=(region p H).card:=repeats_add _ _
  change (offsets p r).card+B.card<=T.card at count
  omega
theorem dense_18 (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∀ w,(activeRows p w 60).card<=10)
    (many:13<=(offsets p r).card):System p r 18:=by
  have sys:=system_35 hn hp best first few
  have a:=sys.pack first hp (by decide:35+6<=60) (by decide:35+24<=60) (by decide)
  have b:=region_peak p 60
  have c:=peak_le few
  have e:=errors_mono p (by decide:24<=60)
  have g:errors p 24+peak p 24<=8:=by omega
  intro i hi
  by_contra no
  have cost:=(hi.long first (by decide:18<=35)).limit hn hp best no
    (le_refl (errors p 24))
  have e':errors p 24<=(region p 24).card:=Nat.sub_le _ _
  have size:=region_peak p 24
  have lim:errors p 24<=6:=by omega
  change 4*18<=6+8*peak p 24+2*errors p 24+(errors p 24)^2 at cost
  linarith only [cost,g,Nat.mul_le_mul_left (errors p 24) lim]
theorem twelve_offsets (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (few:∀ w,(activeRows p w 60).card<=10) :
    (offsets p r).card<=12:=by
  by_contra! large
  have s:=dense_18 hn hp best first few large
  have c:=peak_le few
  have a:=s.pack first hp (by decide:18+6<=60) (by decide:18+42<=60) (by decide)
  have b:=s.pack first hp (by decide:18+6<=42) (by decide:18+24<=42) (by decide)
  have d:=(card_le_card (s.front first (by decide:18+6<=24))).trans card_image_le
  have:=region_peak p 60
  have:=region_peak p 42
  have:=region_peak p 24
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
theorem missed_sub (p:Equiv.Perm (Fin n)) (w:Bool):missed p w ⊆ mobile p w:=by
  intro i hi
  obtain ⟨mem,off⟩:=mem_filter.mp hi
  obtain ⟨wi,si⟩:=(mem_filter.mp mem).2
  have inside:i∈strip n w 114:=mem_filter.mpr ⟨mem_univ _,wi,by omega⟩
  exact mem_filter.mpr ⟨inside,fun eq=>off (eq.symm ▸ inside)⟩
structure SevenRows (p:Equiv.Perm (Fin n)) (w:Bool) (A:Finset (Fin n)):Prop where
  size:A.card=7
  row:∀ i∈A,i∈strip n w 60
  col:∀ i∈A,p i∈strip n w 114
  down:∀ i∈A,∀ j∈strip n w 60,p j∈strip n w 114 → depth j<= depth i → j∈A
theorem take_seven (hn:8001<= n) (few:(mobile p w).card<=47) :
    ∃ A,SevenRows p w A:=by
  let S:=(strip n w 60).filter (fun i=>p i∈strip n w 114)
  have big:7<=S.card:=by
    have h:S.card+(missed p w).card=61 :=
      (card_filter_add_card_filter_not (s:=strip n w 60) (fun i=>p i∈strip n w 114)).trans
        (strip_card (by omega) w)
    have:=card_le_card (missed_sub p w)
    omega
  let B (x:Fin n):=S.filter fun i=>depth i<= depth x
  let C:=S.filter fun i=>7<=(B i).card
  have ne:C.Nonempty:=by
    obtain ⟨x,hx,high⟩:=S.exists_max_image depth (card_pos.mp (by omega))
    have sub:S ⊆ B x:=fun i hi=>mem_filter.mpr ⟨hi,high i hi⟩
    exact ⟨x,mem_filter.mpr ⟨hx,big.trans (card_le_card sub)⟩⟩
  obtain ⟨x,hx,low⟩:=C.exists_min_image depth ne
  obtain ⟨sx,cx⟩:=mem_filter.mp hx
  refine ⟨B x,?_,fun i hi=>(mem_filter.mp (mem_filter.mp hi).1).1,
    fun i hi=>(mem_filter.mp (mem_filter.mp hi).1).2,?_⟩
  · have mem:x∈B x:=mem_filter.mpr ⟨sx,le_rfl⟩
    let T:=(B x).erase x
    by_contra! bad
    have small:7<=T.card:=by unfold T; rw [card_erase_of_mem mem]; omega
    obtain ⟨j,hj,high⟩:=T.exists_max_image depth (card_pos.mp (by omega))
    obtain ⟨ne',bj⟩:=mem_erase.mp hj
    obtain ⟨sj,le⟩:=mem_filter.mp bj
    have sub:T ⊆ B j:=fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hi).2).1,high i hi⟩
    have eq:=le.antisymm (low j (mem_filter.mpr ⟨sj,small.trans (card_le_card sub)⟩))
    have wingS (i) (hi:i∈S):=(mem_filter.mp (mem_filter.mp hi).1).2.1
    exact ne' (depth_inj ((wingS _ sj).trans (wingS _ sx).symm) eq)
  · intro i hi j hj hj' le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hj'⟩,le.trans (mem_filter.mp hi).2⟩
theorem SevenRows.wing (s:SevenRows p w A) (hi:i∈A) :
    wing i=w∧wing (p i)=w :=
  ⟨(mem_filter.mp (s.row _ hi)).2.1,(mem_filter.mp (s.col _ hi)).2.1⟩
theorem SevenRows.limits (s:SevenRows p w A) (hi:i∈A) :
    depth i<=60∧depth (p i)<=114:=by
  have:=(mem_filter.mp (s.row _ hi)).2.2
  have:=(mem_filter.mp (s.col _ hi)).2.2
  omega
theorem SevenRows.closed (s:SevenRows p w A) (hp:p⁻¹=p)
    (hi:i∈A) (hj:j∈A) (le:depth (p j)<= depth i):p j∈A:=by
  refine s.down i hi _ (mem_filter.mpr ⟨mem_univ _,(s.wing hj).2,?_⟩) ?_ le
  · have:=(s.limits hi).1
    omega
  rw [(diagonal hp).twice]
  exact mem_filter.mpr ⟨mem_univ _,(s.wing hj).1,by have:=(s.limits hj).1; omega⟩
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
theorem prior_card (hn:8001<= n) (wi:wing i=w) (ne:depth i<=60) :
    (((strip n w (depth i).toNat).erase i).card:ℤ)=depth i:=by
  have mem:i∈strip n w (depth i).toNat :=
    mem_filter.mpr ⟨mem_univ _,wi,by omega⟩
  rw [card_erase_of_mem mem,strip_card (by omega)]
  have:=(depth_ok i).lo
  omega
theorem prior_mem {j:Fin n} (wi:wing i=w) (ne:depth i<=60)
    (hj:j∈(strip n w (depth i).toNat).erase i) :
    j∈strip n w 60∧depth j< depth i:=by
  obtain ⟨diff,m⟩:=mem_erase.mp hj
  obtain ⟨wj,le⟩:=(mem_filter.mp m).2
  have neq:depth j≠depth i:=fun e=>diff (depth_inj (wj.trans wi.symm) e)
  have:=(depth_ok i).lo
  exact ⟨mem_filter.mpr ⟨mem_univ _,wj,by omega⟩,by omega⟩
theorem SevenRows.early (s:SevenRows p w A) (hn:8001<= n) (first:First p r) :
    ((A.filter fun j=>depth (r w)<= depth j).card:ℤ)<=7-depth (r w):=by
  let b:=r w
  have wb:Corner.wing b=w:=first.which w
  have lb:depth b<=6:=first.near w
  have deep:∃ i∈A,depth b<= depth i:=by
    by_contra! bad
    have sub:A ⊆ strip n w 5:=fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(s.wing hi).1,by have:=bad i hi; omega⟩
    have:=card_le_card sub
    rw [s.size,strip_card (by omega)] at this
    omega
  obtain ⟨i,hi,le⟩:=deep
  have sub:(strip n w (depth b).toNat).erase b ⊆ A.filter (fun j=>¬depth b<= depth j):=by
    intro j hj
    obtain ⟨mj,lt⟩:=prior_mem wb (by omega) hj
    obtain ⟨wj,sj⟩:=(mem_filter.mp mj).2
    have fixed:p j=j:=(first.neg (i:=j) (by rw [offset,wj]; exact sub_neg.mpr lt)).1
    refine mem_filter.mpr ⟨s.down i hi j mj ?_ (by omega),not_le_of_gt lt⟩
    rw [fixed]
    exact mem_filter.mpr ⟨mem_univ _,wj,by omega⟩
  have h:=card_filter_add_card_filter_not (s:=A) (fun j=>depth b<= depth j)
  have:=card_le_card sub
  rw [s.size] at h
  have:=prior_card hn wb (by omega)
  change ((A.filter fun j=>depth b<= depth j).card:ℤ)<=7-depth b
  omega
theorem SevenRows.rank (s:SevenRows p w A) (hn:8001<= n) (first:First p r)
    (hi:i∈A) :
    depth i<=((A.filter (fun j=>depth j< depth i)).card:ℤ)
      + if depth (r w)<= depth i then ((missed p w).card:ℤ) else 0:=by
  have wi:=(s.wing hi).1
  have ne:=(s.limits hi).1
  let B:=A.filter (fun j=>depth j< depth i)
  let U:=(strip n w (depth i).toNat).erase i
  have count:(U.card:ℤ)=depth i:=prior_card hn wi ne
  let T:=if depth (r w)<= depth i then missed p w else ∅
  have sub:U ⊆ B ∪ T:=by
    intro j hj
    obtain ⟨mj,lt⟩:=prior_mem wi ne hj
    by_cases h:p j∈strip n w 114
    · exact mem_union_left _ (mem_filter.mpr ⟨s.down i hi j mj h lt.le,lt⟩)
    have mis:j∈missed p w:=mem_filter.mpr ⟨mj,h⟩
    have m:=(mem_filter.mp (missed_sub p w mis)).2
    have min:=first.least _ m
    rw [offset,(mem_filter.mp mj).2.1] at min
    have eq:T=missed p w:=if_pos (by omega)
    exact mem_union_right _ (eq.symm ▸ mis)
  have le:=(card_le_card sub).trans (card_union_le _ _)
  unfold T B at le
  split_ifs at le ⊢ <;> first | omega | (rw [card_empty] at le; omega)
theorem depth_pairs (s:SevenRows p w A) :
    (∑ i∈A,((A.filter fun j=>depth j< depth i).card:ℤ))<=21:=by
  let d (i j:Fin n):ℤ:=if depth j< depth i then 1 else 0
  have pair (i) (hi:i∈A):(∑ j∈A,(d i j+d j i))<=6:=by
    calc
      _<=∑ j∈A,(if j≠i then 1 else 0:ℤ):=by
        apply sum_le_sum
        intro j _
        by_cases h:j=i
        · simp [d,h]
        simp only [d,if_pos h]
        split_ifs <;> omega
      _=6:=by rw [sum_boole,filter_ne',card_erase_of_mem hi,s.size]; norm_num
  have bound:=sum_le_sum pair
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,s.size] at bound
  rw [sum_comm (s:=A) (t:=A) (f:=fun i j=>d j i)] at bound
  simp only [d,sum_boole] at bound
  omega
theorem SevenRows.sum_depth (s:SevenRows p w A) (hn:8001<= n) (first:First p r) :
    (∑ i∈A,depth i)<=21+(7-depth (r w))*((missed p w).card:ℤ):=by
  have bound:=sum_le_sum (fun _ hi=>s.rank hn first hi)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at bound
  exact bound.trans (add_le_add (depth_pairs s)
    (mul_le_mul_of_nonneg_right (s.early hn first) (by positivity)))
theorem SevenRows.max_depth (s:SevenRows p w A) (hn:8001<= n) (first:First p r)
    (few:((mobile p w).card:ℤ)+depth (r (!w))<=47)
    (hi:i∈A):depth i+depth (r (!w))<=53:=by
  have sub:(A.filter fun j=>depth j< depth i) ⊆ A.erase i:=by
    intro j hj
    obtain ⟨m,lt⟩:=mem_filter.mp hj
    exact mem_erase.mpr ⟨fun e=>lt.ne (congrArg depth e),m⟩
  have bound:=card_le_card sub
  rw [card_erase_of_mem hi,s.size] at bound
  have:=card_le_card (missed_sub p w)
  have:=s.rank hn first hi
  split_ifs at this <;> omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
def innerEnds (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) :=
  A.filter fun i=>p i∈A∧depth (p i)< depth i
def nested (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) (i:Fin n) :=
  A.filter fun j=>depth (p i)< depth j∧depth j< depth i∧W p j=W p i
def sevenRepeats (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) :=
  ∑ i∈innerEnds p A,(nested p A i).card
theorem SevenRows.ends_in (s:SevenRows p w A) (hp:p⁻¹=p) :
    (innerEnds p A).card<=(inners p w).card:=by
  rw [← card_image_of_injective _ p.injective]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
  obtain ⟨ai,ap,lt⟩:=mem_filter.mp hi
  rw [inners,mem_filter,(diagonal hp).twice]
  exact ⟨s.row _ ap,s.row _ ai,lt⟩
theorem end_data (s:SevenRows p w A) (first:First p r)
    (hi:i∈innerEnds p A) :
    i∈A∧p i∈A∧depth (r w)<= depth (p i)∧depth (p i)< depth i:=by
  obtain ⟨ai,ap,lt⟩:=mem_filter.mp hi
  have neq:p i≠i:=fun h=>lt.ne (congrArg depth h)
  have m:=first.least (p i) (p.injective.ne neq)
  rw [offset,(s.wing ai).2] at m
  exact ⟨ai,ap,by omega,lt⟩
theorem SevenRows.ends (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) :
    2*((innerEnds p A).card:ℤ)<=7-depth (r w) ∧
    (∀ i∈innerEnds p A,∀ j∈nested p A i,p j=j →
      2*((innerEnds p A).card:ℤ)<7-depth (r w)):=by
  let E:=innerEnds p A
  let T:=E ∪ E.image p
  let S:=A.filter fun j=>depth (r w)<= depth j
  have dis:Disjoint E (E.image p):=by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,ej,rfl⟩:=mem_image.mp hj
    have h1:=(mem_filter.mp hi).2.2
    have h2:=(mem_filter.mp ej).2.2
    rw [(diagonal hp).twice] at h1
    omega
  have card:(T.card:ℤ)=2*((innerEnds p A).card:ℤ):=by
    unfold T
    rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective]
    unfold E
    omega
  have sub:T ⊆ S:=by
    intro j hj
    rcases mem_union.mp hj with e|e
    · obtain ⟨aj,_,lo,lt⟩:=end_data s first e
      exact mem_filter.mpr ⟨aj,lo.trans lt.le⟩
    obtain ⟨i,ei,rfl⟩:=mem_image.mp e
    obtain ⟨_,ap,lo,_⟩:=end_data s first ei
    exact mem_filter.mpr ⟨ap,lo⟩
  have le:(S.card:ℤ)<=7-depth (r w):=s.early hn first
  refine ⟨by have:=card_le_card sub; omega,?_⟩
  intro i hi j hj fix
  have sj:j∈S:=mem_filter.mpr ⟨(mem_filter.mp hj).1,
    (end_data s first hi).2.2.1.trans (mem_filter.mp hj).2.1.le⟩
  have notend:j ∉ E:=by
    intro h
    have lt:=(mem_filter.mp h).2.2
    rw [fix] at lt
    exact lt_irrefl _ lt
  have notin:j ∉ T:=by
    intro h
    obtain ⟨k,ek,e⟩:=mem_image.mp ((mem_union.mp h).resolve_left notend)
    exact notend (p.injective (e.trans fix.symm) ▸ ek)
  have lt:=card_lt_card (show T ⊂ S from ⟨sub,fun h=>notin (h sj)⟩)
  omega
theorem SevenRows.nested_le (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) (hi:i∈innerEnds p A) :
    ((nested p A i).card:ℤ) <=
      2*((((innerEnds p A).filter fun j=>depth j< depth i).card):ℤ) +
      (if 2*((innerEnds p A).card:ℤ)=7-depth (r w) then 0 else 1):=by
  let D:=(innerEnds p A).filter fun j=>depth j< depth i
  let F:=(nested p A i).filter fun j=>p j=j
  have one:F.card<=1:=by
    refine card_le_one.mpr ?_
    intro j hj k hk
    obtain ⟨nj,fj⟩:=mem_filter.mp hj
    obtain ⟨nk,fk⟩:=mem_filter.mp hk
    obtain ⟨aj,_,_,ej⟩:=mem_filter.mp nj
    obtain ⟨ak,_,_,ek⟩:=mem_filter.mp nk
    rw [W,fj] at ej
    rw [W,fk] at ek
    exact depth_inj ((s.wing aj).1.trans (s.wing ak).1.symm) (by omega)
  have zero (sat:2*((innerEnds p A).card:ℤ)=7-depth (r w)):F.card=0:=by
    by_contra! ne
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<F.card by omega)
    obtain ⟨nj,fj⟩:=mem_filter.mp hj
    exact (s.ends hn hp first).2 i hi j nj fj |>.ne sat
  have sub:nested p A i ⊆ D ∪ D.image p ∪ F:=by
    intro j hj
    obtain ⟨aj,lt,lti,eq⟩:=mem_filter.mp hj
    unfold W at eq
    have dep:depth (p j)< depth i:=by omega
    have ap:=s.closed hp (mem_filter.mp hi).1 aj dep.le
    rcases lt_trichotomy (depth (p j)) (depth j) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨aj,ap,h⟩,lti⟩))
    · have fix:=depth_inj ((s.wing aj).2.trans (s.wing aj).1.symm) h
      exact mem_union_right _ (mem_filter.mpr ⟨hj,fix⟩)
    have cj:p j∈innerEnds p A:=by
      rw [innerEnds,mem_filter,(diagonal hp).twice]
      exact ⟨ap,aj,h⟩
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨p j,mem_filter.mpr ⟨cj,dep⟩,(diagonal hp).twice j⟩))
  have lim:=(card_le_card sub).trans (card_union_le _ _)
  have du:=card_union_le D (D.image p)
  rw [card_image_of_injective _ p.injective] at du
  change ((nested p A i).card:ℤ)<=2*(D.card:ℤ)+_
  split_ifs with h
  · have:=zero h
    omega
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
theorem depth_order_pairs (A:Finset (Fin n)) :
    2*(∑ i∈A,((A.filter fun j=>depth j< depth i).card:ℤ))
      <= (A.card:ℤ)*((A.card:ℤ)-1):=by
  let d (i j:Fin n):ℤ:=if depth j< depth i then 1 else 0
  have pair (i) (hi:i∈A):(∑ j∈A,(d i j+d j i))<=(A.card:ℤ)-1:=by
    calc
      _<=∑ j∈A,(if j≠i then 1 else 0:ℤ):=by
        apply sum_le_sum
        intro j _
        by_cases h:j=i
        · simp [d,h]
        simp only [d,if_pos h]
        split_ifs <;> omega
      _=_:=by
        rw [sum_boole,filter_ne',card_erase_of_mem hi]
        have:=card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
        omega
  have bound:=sum_le_sum pair
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at bound
  rw [sum_comm (s:=A) (t:=A) (f:=fun i j=>d j i),← two_mul] at bound
  simpa only [d,sum_boole] using bound
theorem SevenRows.square (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) :
    (sevenRepeats p A:ℤ)<=((innerEnds p A).card:ℤ)^2 -
      (if 2*((innerEnds p A).card:ℤ)=7-depth (r w) then ((innerEnds p A).card:ℤ) else 0):=by
  have le:=sum_le_sum fun _ hi=>s.nested_le hn hp first hi
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← Nat.cast_sum] at le
  have pair:=depth_order_pairs (innerEnds p A)
  unfold sevenRepeats
  split_ifs at le ⊢ <;> linarith only [pair,le]
theorem sevenRepeats_arith {b k f d:ℤ} (b0:0<= b) (b3:b<=3)
    (k0:0<= k) (kf:k<= f) (two:2*k<=7-b)
    (sq:d<= k^2-(if 2*k=7-b then k else 0)) :
    d<=(7-b)*f∧d<=(3-b)*f+min b 2:=by
  have le:d<= k^2:=by split_ifs at sq <;> omega
  refine ⟨?_,?_⟩
  · rw [pow_two] at le
    exact le.trans (mul_le_mul (by omega) kf k0 (by omega))
  have quad:0<=(k-2)*(k-3):=by
    rcases lt_or_ge k 3 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have wk:d<=(3-b)*k+min b 2:=by
    rcases lt_or_eq_of_le two with lt|sat
    · by_cases sm:k<=1
      · have q:k*k<= k*1:=mul_le_mul_of_nonneg_left sm k0
        have m:=mul_le_mul_of_nonneg_left sm b0
        by_cases hb:b<=2
        · rw [min_eq_left hb]
          linarith only [le,q,m,k0]
        have prod:=mul_nonneg (show 0<=3-b by omega) k0
        linarith only [le,q,sm,prod,show 1<= min b 2 by omega]
      have prod:=mul_nonneg (show 0<=6-2*k-b by omega) (show 0<= k-1 by omega)
      rw [min_eq_left (by omega)]
      linarith only [prod,quad,le]
    rw [if_pos sat] at sq
    linarith only [congrArg (fun t=>t*k) sat,sat,quad,sq,show b-1<= min b 2 by omega]
  exact wk.trans (add_le_add (mul_le_mul_of_nonneg_left kf (by omega)) le_rfl)
theorem SevenRows.delta (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) (low:depth (r w)<=3) :
    (sevenRepeats p A:ℤ)<=(7-depth (r w))*((inners p w).card:ℤ) ∧
    (sevenRepeats p A:ℤ)<=(3-depth (r w))*((inners p w).card:ℤ)+min (depth (r w)) 2 :=
  sevenRepeats_arith (depth_ok (r w)).lo low (show 0<=((innerEnds p A).card:ℤ) by positivity) (by exact_mod_cast s.ends_in hp)
    (s.ends hn hp first).1 (s.square hn hp first)
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
def sevenCols (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (w:Bool) :=
  ((mobile p (!w)).erase (r (!w))).erase (p (r (!w)))
theorem First.seven_test (first:First p r) (hy:y∈sevenCols p r w) :
    Test p r (w,w) (r (!w)) y:=by
  obtain ⟨free,row⟩:=mem_erase.mp hy
  obtain ⟨ne,m⟩:=mem_erase.mp row
  obtain ⟨lim,mv⟩:=mem_filter.mp m
  obtain ⟨wy,ly⟩:=(mem_filter.mp lim).2
  refine ⟨rfl,wy,by omega,mv,lt_of_le_of_ne (first.least _ mv) ?_,free.symm⟩
  intro eq
  rw [offset,wy] at eq
  exact ne (depth_inj (wy.trans (first.which _).symm) (by omega))
theorem SevenRows.quad (s:SevenRows p w A) (hi:i∈A):quadrant p i=(w,w) :=
  Prod.ext (s.wing hi).1 (s.wing hi).2
theorem SevenRows.old_at (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) (few:((mobile p w).card:ℤ)+depth (r (!w))<=47)
    (hi:i∈A) :
    ((((sevenCols p r w).filter fun y=>probe p (r (!w)) y i∈marks p).card):ℤ)
      <= depth i+depth (r (!w)):=by
  let x:=r (!w)
  let S:=(sevenCols p r w).filter fun y=>probe p x y i∈marks p
  let D:=S.image (gap (p i))
  have n8:8000<= side n:=by unfold side; omega
  have wx:Corner.wing x = !w:=first.which _
  have ix:Corner.wing i≠Corner.wing x:=by rw [(s.wing hi).1,wx]; cases w <;> decide
  have dx:=cross_abs ix
  have xi:=gap_nonneg i x
  have le:gap i x<=53:=s.max_depth hn first few hi
  have maxy (y) (hy:y∈S):gap (p i) y<=228:=by
    have:=(first.seven_test (mem_filter.mp hy).1).near
    have:=(s.limits hi).2
    unfold gap
    omega
  have inj:Set.InjOn (gap (p i)) (S:Set (Fin n)):=by
    intro y hy z hz eq
    have wy:=(first.seven_test (mem_filter.mp hy).1).cy
    have wz:=(first.seven_test (mem_filter.mp hz).1).cy
    exact depth_inj (wy.trans wz.symm) (add_left_cancel eq)
  have dcard:D.card=S.card:=card_image_iff.mpr inj
  have hv:D.card<=(gap i x).toNat:=by
    refine countOldExcept (by unfold side; omega:(n:ℤ)<= side n+1) hp _ D
      ?_ ?_ (min i x) ?_ ?_
    · intro d hd
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
      exact corner60_250 n8 xi (gap_nonneg _ _) (by omega) (by have:=maxy y hy; omega)
    · intro d hd
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
      obtain ⟨col,old⟩:=mem_filter.mp hy
      rw [(first.seven_test col).read first (s.quad hi)] at old
      exact old
    · unfold side at dx
      rw [abs_eq_max_neg] at dx
      rcases le_total i x with h|h
      · rw [min_eq_left h]; omega
      rw [min_eq_right h]; omega
    · intro d hd j row col
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
      have test:=first.seven_test (mem_filter.mp hy).1
      have e : |(p i:ℤ)-p x| = side n-gap (p i) y:=by
        rw [abs_eq_max_neg] at dx
        rcases le_total i x with h|h
        · rw [min_eq_left h] at row col
          rw [show j=x by omega,abs_sub_comm] at col
          exact col
        rw [min_eq_right h] at row col
        rw [show j=i by omega] at col
        exact col
      have lim:=maxy y hy
      exact test.free (recover hn (by omega) e (cross_abs (test.col (s.quad hi))))
  change (S.card:ℤ)<= gap i x
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
open scoped Classical
def earlier (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) (x y i:Fin n) :=
  i∈innerEnds p A∧∃ j∈nested p A i,gap i x=gap (p j) y
theorem SevenRows.tie (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) (few:((mobile p w).card:ℤ)+depth (r (!w))<=47)
    (hi:i∈A) (hj:j∈A) (hy:y∈sevenCols p r w) (lt:depth j< depth i)
    (eq:probe p (r (!w)) y j=probe p (r (!w)) y i) :
    earlier p A (r (!w)) y i:=by
  let x:=r (!w)
  have test:=first.seven_test hy
  have n8:8000<= side n:=by unfold side; omega
  have row (k) (hk:k∈A):gap k x<=53:=s.max_depth hn first few hk
  have col (k) (hk:k∈A):gap (p k) y<=228:=by
    unfold gap
    have:=(s.limits hk).2
    have:=test.near
    omega
  have height:depth x< depth y:=by
    have h:=test.pos
    rw [offset,test.cy] at h
    exact sub_pos.mp h
  have bound:=corner60_250 n8 (gap_nonneg i x) (gap_nonneg (p i) y)
    ((row _ hi).trans (by norm_num)) ((col _ hi).trans (by norm_num))
  rw [test.read first (s.quad hj),test.read first (s.quad hi)] at eq
  have rj:=row j hj
  have cj:=col j hj
  have hj0:=gap_nonneg j x
  have hc0:=gap_nonneg (p j) y
  have pair:=bound.unique (by omega:0<= side n-gap j x)
    (by omega:0<= side n-gap (p j) y) (by omega) (by omega) eq
  rcases pair with same|⟨a,b⟩
  · have ne:gap j x< gap i x:=add_lt_add_left lt _
    omega
  have leg:gap i x=gap (p j) y:=by omega
  unfold gap at a b
  have left:depth (p i)< depth j:=by omega
  have low:=left.trans lt
  have inner:i∈innerEnds p A :=
    mem_filter.mpr ⟨hi,s.closed hp hi hi low.le,low⟩
  exact ⟨inner,j,mem_filter.mpr ⟨hj,left,lt,by unfold W; omega⟩,leg⟩
theorem earlier_count (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) (r:Bool → Fin n) (w:Bool)
    (first:First p r) :
    (∑ y∈sevenCols p r w,(A.filter (earlier p A (r (!w)) y)).card)<= sevenRepeats p A:=by
  let x:=r (!w)
  let cols (i:Fin n):=(sevenCols p r w).filter (fun y=>earlier p A x y i)
  have row (i) (_hi:i∈A):(cols i).card <=
      if i∈innerEnds p A then (nested p A i).card else 0:=by
    split_ifs with e
    · have pay (y) (hy:y∈cols i):∃ j∈nested p A i,gap i x=gap (p j) y :=
        (mem_filter.mp hy).2.2
      choose! f hf using pay
      refine card_le_card_of_injOn f (fun y hy=>(hf y hy).1) ?_
      intro y hy z hz eq
      have eqy:=(hf y hy).2
      rw [eq] at eqy
      have yp:=(first.seven_test (mem_filter.mp hy).1).cy
      have zp:=(first.seven_test (mem_filter.mp hz).1).cy
      exact depth_inj (yp.trans zp.symm) (add_left_cancel (eqy.symm.trans (hf z hz).2))
    have empty:cols i = ∅ := eq_empty_of_forall_notMem fun _ h=>e (mem_filter.mp h).2.1
    rw [empty,card_empty]
  rw [swap_filters _ _ (fun y i=>earlier p A (r (!w)) y i)]
  have bound:=sum_le_sum row
  rw [← sum_filter] at bound
  have eq:A.filter (fun i=>i∈innerEnds p A)=innerEnds p A:=by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp fun h=>(mem_filter.mp h).1
  rw [eq] at bound
  exact bound
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
open scoped Classical
def fresh7 (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) (x y:Fin n) :=
  ((A.image (probe p x y)) \ marks p).card
theorem SevenRows.per_column (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) (few:((mobile p w).card:ℤ)+depth (r (!w))<=47)
    (hy:y∈sevenCols p r w) :
    7<= fresh7 p A (r (!w)) y +
      (A.filter fun i=>probe p (r (!w)) y i∈marks p).card +
      (A.filter (earlier p A (r (!w)) y)).card:=by
  let x:=r (!w)
  let f:=probe p x y
  let old:=A.filter fun i=>f i∈marks p
  let same:=A.filter (earlier p A x y)
  let U:=A \ (old ∪ same)
  have clear (i) (hi:i∈U) :
      i∈A∧f i ∉ marks p∧¬ earlier p A x y i:=by
    obtain ⟨a,ne⟩:=mem_sdiff.mp hi
    exact ⟨a,fun h=>ne (mem_union_left _ (mem_filter.mpr ⟨a,h⟩)),
      fun h=>ne (mem_union_right _ (mem_filter.mpr ⟨a,h⟩))⟩
  have fresh:U.card<= fresh7 p A x y:=by
    refine card_le_card_of_injOn f (fun i hi => ?_) ?_
    · obtain ⟨m,ne,_⟩:=clear i hi
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ m,ne⟩
    intro i hi j hj eq
    obtain ⟨mi,_,ci⟩:=clear i hi
    obtain ⟨mj,_,cj⟩:=clear j hj
    rcases lt_trichotomy (depth i) (depth j) with lt|e|gt
    · exact (cj (s.tie hn hp first few mj mi hy lt eq)).elim
    · exact depth_inj ((s.wing mi).1.trans (s.wing mj).1.symm) e
    exact (ci (s.tie hn hp first few mi mj hy gt eq.symm)).elim
  have sub:A ⊆ U ∪ (old ∪ same):=by
    intro i hi
    by_cases h:i∈old ∪ same
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have total:=(card_le_card sub).trans (card_union_le _ _)
  have:=card_union_le old same
  rw [s.size] at total
  change 7<= fresh7 p A x y+old.card+same.card
  omega
theorem SevenRows.readings (s:SevenRows p w A) (hn:8001<= n) (hp:p⁻¹=p)
    (first:First p r) (few:((mobile p w).card:ℤ)+depth (r (!w))<=47) :
    7*((sevenCols p r w).card:ℤ) <=
      ((∑ y∈sevenCols p r w,fresh7 p A (r (!w)) y:ℕ):ℤ) +
        7*depth (r (!w))+21+(7-depth (r w))*((missed p w).card:ℤ)+(sevenRepeats p A:ℤ):=by
  have bound:=sum_le_sum fun _ hy=>s.per_column hn hp first few hy
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    swap_filters _ _ (fun y i=>probe p (r (!w)) y i∈marks p)] at bound
  have sm:=sum_le_sum fun _ hi=>s.old_at hn hp first few hi
  rw [← Nat.cast_sum,sum_add_distrib,sum_const,nsmul_eq_mul,s.size] at sm
  have de:=s.sum_depth hn first
  have tie:=earlier_count p A r w first
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
open scoped Classical
theorem safe_in_strip
    (safe:∀ x:Fin n,p x≠x → |(p x:ℤ)-x| <= 114 → safeCycle p x)
    (hi:i∈mobile p w) (hj:p i∈mobile p w):safeCycle p i:=by
  obtain ⟨wi,li⟩:=(mem_filter.mp (mem_filter.mp hi).1).2
  obtain ⟨wj,lj⟩:=(mem_filter.mp (mem_filter.mp hj).1).2
  have:=(depth_ok i).lo
  have:=(depth_ok (p i)).lo
  refine safe i (mem_filter.mp hi).2 ?_
  rw [abs_le]
  cases w
  · rw [depth_right wi] at li
    rw [depth_right wj] at lj
    unfold side at li lj
    omega
  rw [depth_left wi] at li
  rw [depth_left wj] at lj
  omega
theorem good_columns (hp:p⁻¹=p)
    (safe:∀ x:Fin n,p x≠x → |(p x:ℤ)-x| <= 114 → safeCycle p x) (w:Bool) :
    2*(internal p w).card<=((mobile p w).filter (safeCycle p)).card:=by
  let K:=internal p w
  have dis:Disjoint K (K.image p):=by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,ey,rfl⟩:=mem_image.mp hy
    have h1:=(mem_filter.mp hx).2.2
    have h2:=(mem_filter.mp ey).2.2
    rw [(diagonal hp).twice] at h1
    omega
  have sub:K ∪ K.image p ⊆ (mobile p w).filter (safeCycle p):=by
    have pair (x) (hx:x∈K):x∈mobile p w∧p x∈mobile p w:=by
      obtain ⟨row,col,lt⟩:=mem_filter.mp hx
      obtain ⟨wx,lx⟩:=(mem_filter.mp row).2
      have ne:p x≠x:=fun h=>lt.ne (congrArg depth h.symm)
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wx,by omega⟩,ne⟩,
        mem_filter.mpr ⟨col,p.injective.ne ne⟩⟩
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨mz,mp⟩:=pair z h
      exact mem_filter.mpr ⟨mz,safe_in_strip safe mz mp⟩
    obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    obtain ⟨mx,mp⟩:=pair x hx
    exact mem_filter.mpr ⟨mp,safe_in_strip safe mp (by rw [(diagonal hp).twice]; exact mx)⟩
  have card:=card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective,← two_mul] at card
  exact card
theorem SevenRows.probe_cost (s:SevenRows p w A) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (hy:y∈sevenCols p r w) :
    fresh7 p A (r (!w)) y+(if safeCycle p y then 1 else 0) +
      (if safeCycle p (r (!w)) then 1 else 0)<=3:=by
  have test:=first.seven_test hy
  let x:=r (!w)
  have mx:=first.moves (!w)
  have ne:x≠y:=(mem_erase.mp (mem_erase.mp hy).2).1.symm
  have na:x ∉ A:=fun h=>test.row first (s.quad h) rfl
  have nb:p y ∉ A:=fun h=>test.col (s.quad h) (congrArg Corner.wing ((diagonal hp).twice y))
  have p3:=diagonal_probe hp best mx test.moved ne A na nb
  obtain ⟨p2,p1⟩:=safeCycle_probe hp best mx test.moved ne A na nb
  unfold fresh7
  split_ifs with l u u
  · have:=p1 u l
    omega
  · have:=p2 (.inr l)
    omega
  · have:=p2 (.inl u)
    omega
  omega
theorem SevenRows.fresh_cost (s:SevenRows p w A) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (many:9<=(mobile p (!w)).card)
    (safe:∀ x:Fin n,p x≠x → |(p x:ℤ)-x| <= 114 → safeCycle p x) :
    (∑ y∈sevenCols p r w,fresh7 p A (r (!w)) y)
      + 2*(internal p (!w)).card+4*(mobile p (!w)).card<=7*(sevenCols p r w).card+4:=by
  let Y:=sevenCols p r w
  let M:=mobile p (!w)
  let x:=r (!w)
  have mx:x∈M :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,first.which _,by unfold x; have:=first.near (!w); omega⟩,first.moves _⟩
  have sm:=sum_le_sum (fun _ hy=>s.probe_cost hp best first hy)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at sm
  have good:=good_columns hp safe (!w)
  have mem (i) (hi:i∈M) (ne:i≠x) (ne':i≠p x):i∈Y :=
    mem_erase.mpr ⟨ne',mem_erase.mpr ⟨ne,hi⟩⟩
  have two {S T:Finset (Fin n)} (sub:∀ i∈S,i≠x → i≠p x → i∈T) :
      S.card<=T.card+2:=by
    have le:S ⊆ insert x (insert (p x) T):=by
      intro i hi
      by_cases eq:i=x
      · exact mem_insert.mpr (.inl eq)
      refine mem_insert_of_mem ?_
      by_cases eq':i=p x
      · exact mem_insert.mpr (.inl eq')
      exact mem_insert_of_mem (sub i hi eq eq')
    have:=(card_le_card le).trans (card_insert_le _ _)
    have:=card_insert_le (p x) T
    omega
  by_cases hx:safeCycle p x
  · have le:M.card<=Y.card+2:=two mem
    have bound:(M.filter (safeCycle p)).card<=(Y.filter (fun y=>safeCycle p y)).card+2 :=
      two (fun i hi diff dif=>mem_filter.mpr
        ⟨mem i (mem_filter.mp hi).1 diff dif,(mem_filter.mp hi).2⟩)
    change safeCycle p (r (!w)) at hx
    rw [if_pos hx,mul_one] at sm
    unfold M Y at le bound
    omega
  · have off:p x ∉ M:=fun h=>hx (safe_in_strip safe mx h)
    have sub:M.filter (safeCycle p) ⊆ Y.filter (fun y=>safeCycle p y):=by
      intro i hi
      obtain ⟨mi,si⟩:=mem_filter.mp hi
      exact mem_filter.mpr ⟨mem i mi (by rintro rfl; contradiction)
        (fun h=>off (h ▸ mi)),si⟩
    have size:M.card=Y.card+1:=by
      have eq:Y=M.erase x :=
        erase_eq_of_notMem (fun h=>off (mem_erase.mp h).2)
      rw [eq,card_erase_of_mem mx]
      have:=card_pos.mpr (show M.Nonempty from ⟨x,mx⟩)
      omega
    have bound:=card_le_card sub
    change ¬ safeCycle p (r (!w)) at hx
    rw [if_neg hx] at sm
    unfold M Y at size bound
    omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w:Bool} {x y z i j t u:Fin n} {A Y:Finset (Fin n)}
theorem seven_bound (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) (first:First p r)
    (low:∀ w,depth (r w)<=3) (many:∀ w,9<=(mobile p w).card)
    (few:∀ w,((mobile p w).card:ℤ)+depth (r (!w))<=47)
    (safe:∀ x:Fin n,p x≠x → |(p x:ℤ)-x| <= 114 → safeCycle p x)
    (w:Bool):∃ d:ℤ,
      d<=(7-depth (r w))*((inners p w).card:ℤ) ∧
      d<=(3-depth (r w))*((inners p w).card:ℤ)+min (depth (r w)) 2 ∧
      4*((mobile p (!w)).card:ℤ)+2*((internal p (!w)).card:ℤ) <=
        25+7*depth (r (!w))+(7-depth (r w))*((missed p w).card:ℤ)+d:=by
  have fw:=few w
  have nonneg:=(depth_ok (r (!w))).lo
  obtain ⟨A,s⟩:=take_seven (p:=p) (w:=w) hn (by omega)
  obtain ⟨d1,d2⟩:=s.delta hn hp first (low w)
  refine ⟨sevenRepeats p A,d1,d2,?_⟩
  have count:=s.readings hn hp first fw
  have fresh:=s.fresh_cost hp best first (many (!w)) safe
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge.PairCover
open OMA.S_oeis_a320574 Finset
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w c:Bool} {x y z t i j:Fin n} {A B C G:Finset (Fin n)}
    {D:Finset ℤ}
theorem lift_strip {h k:ℕ} (le:h<= k):strip n w h ⊆ strip n w k:=by
  intro i hi
  obtain ⟨wi,li⟩:=(mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,wi,by omega⟩
theorem inners_le (p:Equiv.Perm (Fin n)) (w:Bool):inners p w ⊆ internal p w:=by
  intro i hi
  obtain ⟨a,b,c⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨a,lift_strip (by decide:60<=114) b,c⟩
theorem pack (hp:p⁻¹=p) {h:ℕ} (lo:60<= h) (hi:h<=114)
    (sub:B ⊆ internal p w) (fit:∀ i∈B,p i∈strip n w h)
    (out:∀ i∈C,i∈strip n w h∧p i ∉ strip n w 114) :
    (internal p w).card+B.card+C.card<=(activeRows p w h).card:=by
  let U:=internal p w ∪ B.image p
  have dis:Disjoint (internal p w) (B.image p):=by
    refine disjoint_left.mpr ?_
    intro i h1 h2
    obtain ⟨j,hj,rfl⟩:=mem_image.mp h2
    have lt:=(mem_filter.mp h1).2.2
    have gt:=(mem_filter.mp (sub hj)).2.2
    rw [(diagonal hp).twice] at lt
    omega
  have good (i) (h1:i∈U):i∈activeRows p w h∧p i∈strip n w 114:=by
    rcases mem_union.mp h1 with a|a
    · obtain ⟨row,col,lt⟩:=mem_filter.mp a
      exact ⟨mem_filter.mpr ⟨lift_strip lo row,fun eq=>lt.ne (congrArg depth eq.symm)⟩,col⟩
    obtain ⟨j,hj,rfl⟩:=mem_image.mp a
    obtain ⟨row,_,lt⟩:=mem_filter.mp (sub hj)
    have moved:p j≠j:=fun eq=>lt.ne (congrArg depth eq.symm)
    exact ⟨mem_filter.mpr ⟨fit _ hj,p.injective.ne moved⟩,
      by rw [(diagonal hp).twice]; exact lift_strip (by decide:60<=114) row⟩
  have out_dis:Disjoint U C :=
    disjoint_left.mpr fun i ui ci=>(out _ ci).2 (good _ ui).2
  have inside:U ∪ C ⊆ activeRows p w h:=by
    intro i h1
    rcases mem_union.mp h1 with a | a
    · exact (good _ a).1
    obtain ⟨row,no⟩:=out _ a
    exact mem_filter.mpr ⟨row,fun e=>no (e.symm ▸ lift_strip hi row)⟩
  have count:=card_le_card inside
  rw [card_union_of_disjoint out_dis,show U=internal p w ∪ B.image p from rfl,card_union_of_disjoint dis,
    card_image_of_injective _ p.injective] at count
  exact count
theorem near (hp:p⁻¹=p) (w:Bool) :
    (internal p w).card+(inners p w).card+(missed p w).card <=
      (activeRows p w 60).card :=
  pack hp le_rfl (by decide) (inners_le p w)
    (fun _ hi=>(mem_filter.mp hi).2.1) (fun _ hi=>mem_filter.mp hi)
theorem broad (hp:p⁻¹=p) (w:Bool) :
    2*(internal p w).card+(missed p w).card<=(mobile p w).card:=by
  rw [two_mul]
  apply pack (w:=w) (h:=114) hp (by decide) le_rfl (Subset.refl _) (fun _ hi=>(mem_filter.mp hi).2.1)
  intro i hi
  obtain ⟨row,no⟩:=mem_filter.mp hi
  exact ⟨lift_strip (by decide:60<=114) row,no⟩
theorem bridges_le (hp:p⁻¹=p) (w:Bool) :
    2*(internal p w).card+(bridges p w).card<=(mobile p w).card:=by
  rw [two_mul]
  apply pack (w:=w) (h:=114) hp (by decide) le_rfl (Subset.refl _) (fun _ hi=>(mem_filter.mp hi).2.1)
  intro i hi
  obtain ⟨row,col⟩:=mem_filter.mp hi
  refine ⟨row,fun h => ?_⟩
  have eq:w = !w:=(mem_filter.mp h).2.1.symm.trans (mem_filter.mp col).2.1
  revert eq
  cases w <;> decide
end RookProof.Corner.Edge.PairCover
namespace RookProof.Corner.Edge.PairCover
open OMA.S_oeis_a320574 Finset
open scoped Classical
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {w c:Bool} {x y z t i j:Fin n} {A B C G:Finset (Fin n)}
    {D:Finset ℤ}
theorem small_cross (hp:p⁻¹=p) (few:∃ q,(mobile p q).card<=26) (s:Bool) :
    2*min ((internal p s).card:ℤ) ((internal p (!s)).card:ℤ)+(bridges p s).card<=26:=by
  obtain ⟨q,hq⟩:=few
  have choices:∀ a b:Bool,a=b∨a = !b:=by decide
  have le:=(bridges_le hp q).trans hq
  rcases choices q s with e|e
  · rw [e] at le
    omega
  rw [e,← bridges_flip hp s] at le
  omega
theorem joined (hp:p⁻¹=p) (s:Bool) :
    2*(((internal p s).card:ℤ)+(internal p (!s)).card+(bridges p s).card) <=
      ((mobile p s).card:ℤ)+(mobile p (!s)).card:=by
  have l:=bridges_le hp s
  have r':=bridges_le hp (!s)
  rw [← bridges_flip hp s] at r'
  omega
theorem ordered_counts (hp:p⁻¹=p)
    (low:∀ w,depth (r w)<=3) (few:∃ q,(mobile p q).card<=26)
    (bounds:∀ w:Bool,∃ d:ℤ,
      d<=(7-depth (r w))*((inners p w).card:ℤ) ∧
      d<=(3-depth (r w))*((inners p w).card:ℤ)+min (depth (r w)) 2 ∧
      4*((mobile p (!w)).card:ℤ)+2*((internal p (!w)).card:ℤ) <=
        25+7*depth (r (!w))+(7-depth (r w))*((missed p w).card:ℤ)+d)
    (s:Bool) (order:depth (r (!s))<= depth (r s)) :
    ∃ da db:ℤ,RookProof.Seven.Counts (depth (r s)) (depth (r (!s)))
      (internal p s).card (internal p (!s)).card (inners p s).card (inners p (!s)).card
      (missed p s).card (missed p (!s)).card (mobile p s).card (mobile p (!s)).card da db
      (bridges p s).card (max ((activeRows p s 60).card:ℤ) ((activeRows p (!s) 60).card:ℤ)):=by
  obtain ⟨da,pa,ra,second⟩:=bounds s
  obtain ⟨db,pb,rb,first⟩:=bounds (!s)
  rw [Bool.not_not] at first
  refine ⟨da,db,(depth_ok _).lo,order,low _,Int.natCast_nonneg _,Int.natCast_nonneg _,
    Int.natCast_nonneg _,?_,?_,?_,?_,?_,joined hp s,small_cross hp few s,pa,pb,?_,?_,first,second⟩
  · exact_mod_cast card_le_card (inners_le p (!s))
  · apply le_trans _ (le_max_left _ _)
    exact_mod_cast near hp s
  · apply le_trans _ (le_max_right _ _)
    exact_mod_cast near hp (!s)
  · exact_mod_cast broad hp s
  · exact_mod_cast broad hp (!s)
  · exact ra.trans (add_le_add_right (min_le_right _ _) _)
  · exact rb.trans (add_le_add_right (min_le_left _ _) _)
theorem from_bounds (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (first:First p r) (low:∀ w,depth (r w)<=3)
    (few:∃ q,(mobile p q).card<=26)
    (bounds:∀ w:Bool,∃ d:ℤ,
      d<=(7-depth (r w))*((inners p w).card:ℤ) ∧
      d<=(3-depth (r w))*((inners p w).card:ℤ)+min (depth (r w)) 2 ∧
      4*((mobile p (!w)).card:ℤ)+2*((internal p (!w)).card:ℤ) <=
        25+7*depth (r (!w))+(7-depth (r w))*((missed p w).card:ℤ)+d) :
    ∀ w,(activeRows p w 60).card<=10:=by
  have choose:∃ s:Bool,depth (r (!s))<= depth (r s):=by
    rcases le_total (depth (r true)) (depth (r false)) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨s,order⟩:=choose
  obtain ⟨da,db,counts⟩:=ordered_counts hp low few bounds s order
  have mx:=ten hn hp best first few s counts
  intro w
  have choices:∀ a b:Bool,a=b∨a = !b:=by decide
  rcases choices w s with e|e <;> rw [e] <;> omega
end RookProof.Corner.Edge.PairCover
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
theorem First.ten (first:First p r) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    ∀ w,(activeRows p w 60).card<=10:=by
  by_cases many:∀ w,9<=(mobile p w).card
  · have low (w:Bool):depth (r w)<=3:=by
      obtain ⟨i,hi,mi⟩:=edge_3 hn hp best many w
      obtain ⟨wi,li⟩:=(mem_filter.mp hi).2
      have le:=first.least i mi
      rw [offset,wi] at le
      omega
    have shallow:∀ w,∃ i∈strip n w 6,p i≠i:=fun w =>
      ⟨r w,mem_filter.mpr ⟨mem_univ _,first.which w,first.near w⟩,first.moves w⟩
    have few:∃ q,(mobile p q).card<=26 :=
      edge_26 hn hp best (close_diagonal hn hp best) shallow
    obtain ⟨cross,pro⟩:=first.full_cross hn hp best
    have safe:∀ x:Fin n,p x≠x → |(p x:ℤ)-x| <= 114 → safeCycle p x :=
      fun _ m h=>pro.safe hp m (by omega)
    exact PairCover.from_bounds hn hp best first low few
      (seven_bound hn hp best first low many cross safe)
  push Not at many
  obtain ⟨q,few⟩:=many
  intro w
  have choices:∀ a b:Bool,a=b∨a = !b:=by decide
  rcases choices q w with e|e
  · rw [e] at few
    have inc:(activeRows p w 60).card<=(mobile p w).card :=
      card_le_card (active_mono (by decide:60<=114))
    omega
  rw [e] at few
  exact eight_ten hn hp best first (show (mobile p (!w)).card<=8 by omega)
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {i y:Fin n} {d j:ℤ}
def limited (D:Finset ℤ) (j:ℤ):=D.filter fun d=>d<= j
def above (D:Finset ℤ) (j:ℤ):=D.card-(limited D j).card
def raw (p:Equiv.Perm (Fin n)) (i:Fin n):ℤ :=
  if wing i then (p i:ℤ)-i else (i:ℤ)-p i
def extras (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) :=
  ((region p 160).image fun i => |raw p i|) \ offsets p r
def allowed (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) :=
  offsets p r ∪ extras p r
def pool (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (j:ℤ) :=
  univ.filter fun i=>p i≠i∧offset r i<= j
theorem raw_abs (p:Equiv.Perm (Fin n)) (i:Fin n) :
    |raw p i| = |(p i:ℤ)-i| := by
  unfold raw
  split
  · rfl
  exact abs_sub_comm _ _
theorem raw_same (same:wing (p i)=wing i):raw p i=changeDepth p i:=by
  unfold raw changeDepth
  cases e:wing i with
  | true=>rw [depth_left e,depth_left (same.trans e)]; rfl
  | false =>
    rw [depth_right e,depth_right (same.trans e)]
    simp only [Bool.false_eq_true,↓reduceIte]
    ring
theorem offset_mem (hd:d∈offsets p r):0< d∧d<=250:=by
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
  exact (mem_filter.mp hy).2.2
theorem pool_bound (first:First p r) (hi:j<=250) :
    (pool p r j).card<=2*((limited (offsets p r) j).card+1):=by
  let D:=limited (offsets p r) j
  let B:=(univ:Finset Bool) ×ˢ insert 0 D
  have le:(pool p r j).card<=B.card:=by
    apply card_le_card_of_injOn (fun i=>(wing i,offset r i))
    · intro i hi'
      obtain ⟨m,up⟩:=(mem_filter.mp hi').2
      refine mem_product.mpr ⟨mem_univ _,mem_insert.mpr ?_⟩
      rcases (first.least i m).eq_or_lt with e|k
      · exact .inl e.symm
      exact .inr (mem_filter.mpr ⟨mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,m,k,up.trans hi⟩,rfl⟩,up⟩)
    intro i hi' y hy e
    exact offset_inj (congrArg Prod.fst e) (congrArg Prod.snd e)
  unfold B at le
  rw [card_product,show (univ:Finset Bool).card=2 by decide] at le
  exact le.trans (Nat.mul_le_mul_left _ (card_insert_le _ _))
theorem System.place (sys:System p r 35) (first:First p r) (hd:d∈offsets p r) :
    ∃ i:Fin n,p i≠i∧wing (p i)=wing i∧depth i<=41 ∧
      depth (p i)=depth i+d∧raw p i=d:=by
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hd
  have v:Valid p r y:=(mem_filter.mp hy).2
  obtain ⟨a,b,c,e⟩:=sys _ v
  have k:=first.near (wing y)
  change changeDepth p a=offset r y at e
  have t:=e
  unfold changeDepth at t
  have pos:=v.2.1
  refine ⟨a,?_,c,by omega,by omega,(raw_same c).trans e⟩
  intro eq
  rw [eq] at t
  omega
theorem pool_mem (r:Bool → Fin n) (move:p i≠i) (le:depth i<= j):i∈pool p r j :=
  mem_filter.mpr ⟨mem_univ _,move,sub_le_iff_le_add.mpr
    (le_add_of_le_of_nonneg le (depth_ok _).lo)⟩
theorem System.embed (sys:System p r 35) (first:First p r)
    (hp:p⁻¹=p) (lo:41<= j) :
    offsets p r ∪ ((limited (offsets p r) (j-41)).image Neg.neg) ⊆
      (pool p r j).image (raw p):=by
  intro d hd
  rcases mem_union.mp hd with h|h
  · obtain ⟨i,m,_,near,_,e⟩:=sys.place first h
    exact mem_image.mpr ⟨i,pool_mem r m (near.trans lo),e⟩
  obtain ⟨b,hb,rfl⟩:=mem_image.mp h
  obtain ⟨bD,le⟩:=mem_filter.mp hb
  obtain ⟨i,m,same,near,eq,t⟩:=sys.place first bD
  refine mem_image.mpr ⟨p i,pool_mem r (p.injective.ne m) (by omega),?_⟩
  rw [← t,raw,raw,(diagonal hp).twice,same]
  split <;> ring
theorem extras_embed (base:Finset ℤ) (lo:160<= j)
    (only:∀ z∈base, |z| ∈ offsets p r) :
    extras p r ⊆ (((pool p r j).image (raw p) \ base).image abs):=by
  intro d hd
  obtain ⟨h,no⟩:=mem_sdiff.mp hd
  obtain ⟨a,ha,rfl⟩:=mem_image.mp h
  obtain ⟨small,m⟩:=region_iff.mp ha
  exact mem_image.mpr ⟨raw p a,mem_sdiff.mpr ⟨mem_image_of_mem _
    (pool_mem r m (by omega)),fun f=>no (only _ f)⟩,rfl⟩
theorem above_add (D:Finset ℤ) (j:ℤ) :
    above D j+(limited D j).card=D.card :=
  Nat.sub_add_cancel (card_filter_le _ _)
theorem roll (sys:System p r 35) (first:First p r)
    (hp:p⁻¹=p) (lo:41<= j) (hi:j<=250) {e:ℕ}
    (extra:e=0∨160<= j∧e=(extras p r).card) :
    2*above (offsets p r) j+e<= above (offsets p r) (j-41)+2:=by
  let D:=offsets p r
  let C:=(limited D (j-41)).image Neg.neg
  let R:=(pool p r j).image (raw p)
  have sub:D ∪ C ⊆ R:=sys.embed first hp lo
  have dis:Disjoint D C:=by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨z,hz,rfl⟩:=mem_image.mp h
    have:=(offset_mem hd).1
    have:=(offset_mem (mem_filter.mp hz).1).1
    omega
  have inc:e<=(R \ (D ∪ C)).card:=by
    rcases extra with zero|⟨u,rfl⟩
    · omega
    refine (card_le_card (extras_embed (D ∪ C) u ?_)).trans card_image_le
    intro z hz
    rcases mem_union.mp hz with h|h
    · rwa [abs_of_pos (offset_mem h).1]
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    have ma:=(mem_filter.mp ha).1
    rw [abs_neg,abs_of_pos (offset_mem ma).1]
    exact ma
  have eq:=card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis] at eq
  have size:C.card=(limited D (j-41)).card:=card_image_of_injective _ neg_injective
  have le:R.card<=2*((limited D j).card+1) :=
    card_image_le.trans (pool_bound first hi)
  have:=above_add D j
  have:=above_add D (j-41)
  change 2*above D j+e<= above D (j-41)+2
  omega
theorem rolls (sys:System p r 35) (first:First p r)
    (hp:p⁻¹=p) (small:(offsets p r).card<=12) :
    above (offsets p r) 209+(extras p r).card<=2:=by
  have le:above (offsets p r) 4<=12:=(Nat.sub_le _ _).trans small
  have step (j:ℤ) (l:41<= j) (h:j<=250) :=
    roll sys first hp l h (e:=0) (.inl rfl)
  have tail (j:ℤ) (l:160<= j) (h:j<=250) :=
    roll sys first hp (by omega:41<= j) h (.inr ⟨l,rfl⟩)
  have a:=step 45 (by decide) (by decide)
  have b:=step 86 (by decide) (by decide)
  have c:=step 127 (by decide) (by decide)
  have d:=tail 168 (by decide) (by decide)
  have e:=tail 209 (by decide) (by decide)
  have f:=tail 250 (by decide) (by decide)
  norm_num at a b c d e f
  omega
theorem allowed_count (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) :
    (allowed p r).card=(offsets p r).card+(extras p r).card:=by
  apply card_union_of_disjoint
  exact disjoint_left.mpr (fun _ ha hb=>(mem_sdiff.mp hb).2 ha)
theorem allowed_cycle (r:Bool → Fin n) (move:p i≠i) (near:depth i<=160) :
    |(p i:ℤ)-i| ∈ allowed p r:=by
  rw [←raw_abs]
  by_cases h : |raw p i| ∈ offsets p r
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _
    (region_iff.mpr ⟨by omega,move⟩),h⟩)
theorem First.budget (first:First p r) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) :
    (offsets p r).card<=12∧(allowed p r).card<=14 ∧
      (allowed p r).card<=(limited (offsets p r) 209).card+2 ∧
      System p r 35:=by
  have few:=first.ten hn hp best
  have sys:=system_35 hn hp best first few
  have cap:=twelve_offsets hn hp best first few
  have bound:=rolls sys first hp cap
  have eq:=allowed_count p r
  have:=above_add (offsets p r) 209
  exact ⟨cap,by omega,by omega,sys⟩
end RookProof.Corner.Edge
namespace RookProof
open Finset
variable {R d g t u v w:ℤ}
def chordFour (B C D b c e:ℤ):ℤ :=
  B*c*e*(e-c)-C*b*e*(e-b)+D*b*c*(c-b)
theorem chord_four_even {B C D b c e:ℤ}
    (hb:∃ k:ℤ,B=b+2*k) (hc:∃ k:ℤ,C=c+2*k)
    (he:∃ k:ℤ,D=e+2*k) :
    ∃ k:ℤ,chordFour B C D b c e=4*k:=by
  have two (x y:ℤ):∃ k:ℤ,x*y*(y-x)=2*k:=by
    by_cases hx:x % 2=0
    · refine ⟨(x/2)*y*(y-x),?_⟩
      have h:x=2*(x/2):=by omega
      linear_combination y*(y-x)*h
    by_cases hy:y % 2=0
    · refine ⟨x*(y/2)*(y-x),?_⟩
      have h:y=2*(y/2):=by omega
      linear_combination x*(y-x)*h
    refine ⟨x*y*((y-x)/2),?_⟩
    have h:y-x=2*((y-x)/2):=by omega
    linear_combination x*y*h
  obtain ⟨l,rfl⟩:=hb
  obtain ⟨m,rfl⟩:=hc
  obtain ⟨n,rfl⟩:=he
  obtain ⟨i,hi⟩:=two c e
  obtain ⟨j,hj⟩:=two b e
  obtain ⟨k,hk⟩:=two b c
  refine ⟨l*i-m*j+n*k,?_⟩
  unfold chordFour
  linear_combination 2*l*hi-2*m*hj+2*n*hk
theorem chord_four_path {P Z B C D b c e:ℤ} (pos:0<P)
    (hb:(P+B)*(Z+b)=P*Z) (hc:(P+C)*(Z+c)=P*Z)
    (he:(P+D)*(Z+e)=P*Z) :
    P*(P+D)*chordFour B C D b c e=C*D*(D-B)*b*(c-b)*(e-c):=by
  have h:P*chordFour B C D b c e =
      B*(c-b)*(C*e*(c-e)+(Z+b)*(C*e-D*c)):=by
    unfold chordFour
    linear_combination B*e*(e-c)*hc-C*e*(e-b)*hb+D*c*(c-b)*hb
  have cross:P*(C*e-D*c)=C*D*(c-e):=by
    linear_combination C*he-D*hc
  have mid:P*(P+D)*(C*e*(c-e)+(Z+b)*(C*e-D*c)) =
      C*D*(c-e)*(D-B)*(Z+b):=by
    linear_combination (P+D)*(Z+b)*cross+P*C*(c-e)*he+C*D*(c-e)*hb
  apply mul_left_cancel₀ pos.ne'
  linear_combination P*(P+D)*h+B*(c-b)*mid+C*D*(c-b)*(c-e)*(D-B)*hb
structure LongPoint (R d g t:ℤ) where
  P:ℤ
  Z:ℤ
  axis:P+Z=startX R d t
  curve:4*(P*Z)=g^2-d^2
  size:4*R<=3*P
  low:50*(P-Z)<=53*(P+Z)
  high:20*(P+Z)<=21*(P-Z)
namespace LongPoint
variable (a:LongPoint R d g t) (b:LongPoint R d g u)
    (c:LongPoint R d g v) (e:LongPoint R d g w)
theorem same:(a.P+(b.P-a.P))*(a.Z+(b.Z-a.Z))=a.P*a.Z:=by
  linarith only [a.curve,b.curve]
theorem parity:∃ k:ℤ,b.P-a.P=b.Z-a.Z+2*k:=by
  have x:=a.axis
  have y:=b.axis
  unfold startX at x y
  exact ⟨t-u+a.Z-b.Z,by omega⟩
theorem apart (nz:g^2-d^2≠0) (ne:t≠u) :
    b.P-a.P≠0∧b.Z-a.Z≠0:=by
  have h:=a.curve
  have eq:a.P*a.Z=b.P*b.Z:=by linarith only [a.curve,b.curve]
  have left:a.P≠0:=by intro he; rw [he] at h; exact nz (by linarith)
  have right:a.Z≠0:=by intro he; rw [he] at h; exact nz (by linarith)
  have x:=a.axis
  have y:=b.axis
  unfold startX at x y
  constructor
  · intro bad
    rw [show b.P=a.P by omega] at eq
    have:=mul_left_cancel₀ left eq
    omega
  · intro bad
    rw [show b.Z=a.Z by omega] at eq
    have:=mul_right_cancel₀ right eq
    omega
def path:ℤ:=(c.P-a.P)*(e.P-a.P)*(e.P-b.P)*(b.Z-a.Z)*(c.Z-b.Z)*(e.Z-c.Z)
theorem path_bound (big:0<R) (nz:g^2-d^2≠0)
    (tu:t≠u) (tv:t≠v) (tw:t≠w) (uv:u≠v) (uw:u≠w) (vw:v≠w) :
    64*R^2<=9*|path a b c e| := by
  have left:=a.size
  have right:=e.size
  have ap:0< a.P:=by omega
  have ep:0< e.P:=by omega
  have nonzero:path a b c e≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (a.apart c nz tv).1 (a.apart e nz tw).1) (b.apart e nz uw).1)
      (a.apart b nz tu).2) (b.apart c nz uv).2) (c.apart e nz vw).2
  obtain ⟨k,hk⟩:=chord_four_even (a.parity b) (a.parity c) (a.parity e)
  have formula:path a b c e=4*a.P*e.P*k:=by
    have f:=chord_four_path ap (a.same b) (a.same c) (a.same e)
    rw [hk] at f
    unfold path
    linarith only [f]
  have kn:k≠0:=fun z=>nonzero (by rw [formula,z,mul_zero])
  rw [formula,abs_mul,abs_of_pos (by positivity:0<4*a.P*e.P)]
  linarith only [mul_le_mul left right (by omega) (by omega),
    mul_le_mul_of_nonneg_left (Int.one_le_abs kn) (show 0<=4*a.P*e.P by positivity)]
theorem gap (big:0<R):9*|(b.P-a.P)*(b.Z-a.Z)| <= (u-t)^2:=by
  let A:=(a.P+a.Z)+(b.P+b.Z)
  let B:=(a.P-a.Z)+(b.P-b.Z)
  have sx:50*B<=53*A:=by dsimp [A,B]; linarith only [a.low,b.low]
  have sy:20*A<=21*B:=by dsimp [A,B]; linarith only [a.high,b.high]
  have bp:0<B:=by
    have:=a.size
    have:=b.size
    dsimp [A,B] at *
    omega
  have ap:0<A:=by omega
  have low:8*B^2<=9*A^2:=by
    linarith only [pow_le_pow_left₀ (by omega:0<=50*B) sx 2,sq_nonneg B]
  have high:9*A^2<=10*B^2:=by
    linarith only [pow_le_pow_left₀ (by omega:0<=20*A) sy 2,sq_nonneg B]
  have delta:b.P-a.P+(b.Z-a.Z)=2*(t-u):=by
    have h:=a.axis
    have h':=b.axis
    unfold startX at h h'
    omega
  have cross:(b.P-a.P-(b.Z-a.Z))*B=2*(t-u)*A:=by
    rw [←delta]
    dsimp [A,B]
    linarith only [a.curve,b.curve]
  have eq:(b.P-a.P)*(b.Z-a.Z)*B^2=(u-t)^2*(B^2-A^2):=by
    linarith only [congrArg (fun x=>x^2) cross,congrArg (fun x=>x^2*B^2) delta]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos bp)
  rw [mul_assoc,←abs_of_nonneg (sq_nonneg B),←abs_mul,abs_of_nonneg (sq_nonneg B),eq,
    abs_mul,abs_of_nonneg (sq_nonneg (u-t))]
  have rem:9*|B^2-A^2| <= B^2:=by
    rcases le_total (B^2) (A^2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [high]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [low]
  linarith only [mul_le_mul_of_nonneg_left rem (sq_nonneg (u-t))]
include a b c e in
theorem product_lower (big:0<R) (nz:g^2-d^2≠0)
    (tu:t< u) (uv:u< v) (vw:v< w) :
    5184*R^2<=(u-t)*(v-t)*(w-t)*(v-u)*(w-u)*(w-v):=by
  have one:=path_bound a b c e big nz (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have two:=path_bound c a e b big nz (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have bound:=mul_le_mul one two (by positivity) (by positivity)
  have ij:=mul_le_mul (gap a b big) (gap a c big) (by positivity) (by positivity)
  have kl:=mul_le_mul (gap a e big) (gap b c big) (by positivity) (by positivity)
  have mn:=mul_le_mul (gap b e big) (gap c e big) (by positivity) (by positivity)
  have all:=mul_le_mul (mul_le_mul ij kl (by positivity) (by positivity)) mn
    (by positivity) (by positivity)
  have abseq : |path a b c e| * |path c a e b| =
      |((b.P-a.P)*(b.Z-a.Z)*( (c.P-a.P)*(c.Z-a.Z))) *
      ((e.P-a.P)*(e.Z-a.Z)*( (c.P-b.P)*(c.Z-b.Z))) *
      ((e.P-b.P)*(e.Z-b.Z)*( (e.P-c.P)*(e.Z-c.Z)))| := by
    unfold path
    simp only [abs_mul]
    rw [abs_sub_comm a.Z c.Z,abs_sub_comm b.Z e.Z,abs_sub_comm b.P c.P]
    ring
  simp only [abs_mul] at abseq all
  rw [show 9*|path a b c e| *(9*|path c a e b|) =
      81*(|path a b c e| * |path c a e b|) by ring,abseq] at bound
  apply (sq_le_sq₀ (by positivity) (by
    have:0< v-t:=by omega
    have:0< w-t:=by omega
    have:0< w-u:=by omega
    have:0< u-t:=by omega
    have:0< v-u:=by omega
    have:0< w-v:=by omega
    positivity)).mp
  simp only [mul_pow]
  linear_combination all+6561*bound
end LongPoint
theorem long_middle {x W:ℤ} (pos:0<= x) (up:x<=W) :
    55*x*(W^2-x^2)^2<=16*W^5:=by
  have h:0<=W:=by omega
  have hy:0<=W^2-x^2:=sub_nonneg.mpr (pow_le_pow_left₀ pos up 2)
  have p:0<=(W^2-5*x^2)^2 *
      (16*W^6+40*(W^2-x^2)*W^4+75*(W^2-x^2)^2*W^2+125*(W^2-x^2)^3) :=
    by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [p,sq_nonneg (x*(W^2-x^2)^2)]
theorem long_upper {a b c W:ℤ} (ha:0< a) (hb:0< b) (hc:0< c)
    (eq:W=a+b+c) :
    55*(a*(a+b)*W*b*(b+c)*c)<=W^6:=by
  have hw:0<=W:=by omega
  have L:4*(a*c)<=(W-b)^2:=by rw [eq]; linarith only [sq_nonneg (a-c)]
  have U:4*((a+b)*(b+c))<=(W+b)^2:=by rw [eq]; linarith only [sq_nonneg (a-c)]
  have sq:16*(a*c)*((a+b)*(b+c))<=(W^2-b^2)^2:=by
    linarith only [mul_le_mul L U (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left sq (show 0<=55*b*W by positivity),
    mul_le_mul_of_nonneg_right (long_middle hb.le (by omega:b<=W)) hw]
theorem long_four_forbidden (big:0<R) (nz:g^2-d^2≠0)
    (tu:t< u) (uv:u< v) (vw:v< w) (width:(w-t)^3<=525*R)
    (a:LongPoint R d g t) (b:LongPoint R d g u)
    (c:LongPoint R d g v) (e:LongPoint R d g w):False:=by
  have lo:=a.product_lower b c e big nz tu uv vw
  have up:=long_upper (sub_pos.mpr tu) (sub_pos.mpr uv) (sub_pos.mpr vw)
    (show w-t=(u-t)+(v-u)+(w-v) by ring)
  rw [show u-t+(v-u)=v-t by omega,show v-u+(w-v)=w-u by omega] at up
  have sq:=pow_le_pow_left₀ (pow_nonneg (by omega:0<= w-t) 3) width 2
  rw [←pow_mul,show (3:ℕ)*2=6 by decide] at sq
  have final:=(mul_le_mul_of_nonneg_left lo (by decide:(0:ℤ)<=55)).trans (up.trans sq)
  linarith only [final,sq_pos_of_pos big]
theorem long_points_le (big:0<R) (nz:g^2-d^2≠0)
    (S:Finset ℤ) (span:∀ t∈S,∀ w∈S,(w-t)^3<=525*R)
    (hit:∀ t∈S,Nonempty (LongPoint R d g t)):S.card<=3:=by
  by_contra! no
  have hS:=card_pos.mp (show 0<S.card by omega)
  let a:=S.min' hS
  let z:=S.max' hS
  have ha:a∈S:=S.min'_mem hS
  have hz:z∈S:=S.max'_mem hS
  have few:({a,z}:Finset ℤ).card<=2:=(card_insert_le _ _).trans (by simp)
  obtain ⟨b,hb,exc⟩:=exists_mem_notMem_of_card_lt_card
    (show ({a,z}:Finset ℤ).card<S.card by omega)
  have extra:=card_insert_le b ({a,z}:Finset ℤ)
  obtain ⟨c,hc,other⟩:=exists_mem_notMem_of_card_lt_card
    (show ({b,a,z}:Finset ℤ).card<S.card by omega)
  have adj {i:ℤ} (hi:i∈S) (ex:i ∉ ({a,z}:Finset ℤ)):a< i∧i< z :=
    ⟨lt_of_le_of_ne (S.min'_le i hi) (fun e=>ex (mem_insert.mpr (.inl e.symm))),
     lt_of_le_of_ne (S.le_max' i hi) (fun e=>ex (mem_insert.mpr (.inr (mem_singleton.mpr e))))⟩
  have an:=adj hb exc
  have az:=span a ha z hz
  rw [mem_insert,not_or] at other
  have bn:=adj hc other.2
  obtain ⟨A⟩:=hit _ ha
  obtain ⟨B⟩:=hit _ hb
  obtain ⟨C⟩:=hit _ hc
  obtain ⟨Z⟩:=hit _ hz
  rcases lt_or_gt_of_ne other.1 with lt|gt
  · exact long_four_forbidden big nz bn.1 lt an.2 az A C B Z
  · exact long_four_forbidden big nz an.1 gt bn.2 az A B C Z
theorem long_point {U V:ℤ}
    (big:0<R) (pos:0<= d) (half:2*d<=R)
    (tl:0<= t) (th:1000*t<=33*R)
    (vpos:0<=V) (legs:V<=U) (cap:U<=R) (diff:U-V=g)
    (eq:U^2+V^2=(R-t)^2+(R-t-d)^2):Nonempty (LongPoint R d g t):=by
  let X:=startX R d t
  let Y:=U+V
  have xn:1434*R<=1000*X:=by unfold X startX; omega
  have xn':0<X:=by omega
  have yn:R<=Y:=by
    unfold Y
    by_contra! bad
    have h:R^2<(R-t)^2+(R-t-d)^2:=by
      linarith only [pow_le_pow_left₀ (by omega:0<=1434*R)
        (show 1434*R<=1000*(2*(R-t)-d) by omega) 2,sq_nonneg d,sq_pos_of_pos big]
    linarith only [eq,h,mul_nonneg (vpos.trans legs) vpos,
      pow_le_pow_left₀ (by omega:0<=U+V) bad.le 2]
  have sharp:2*R-d-4*t<=Y:=by
    by_contra! bad
    have hh:=pow_lt_pow_left₀ (show Y-R<R-d-4*t by omega)
      (show 0<=Y-R by omega) (by decide:2≠(0:ℕ))
    unfold Y at hh
    linarith only [eq,hh,mul_nonneg (sub_nonneg.mpr cap)
      (sub_nonneg.mpr (legs.trans cap)),mul_nonneg tl (by omega:0<=4*R-6*d-14*t)]
  have line:Y^2-X^2=d^2-g^2:=by
    unfold Y X startX
    rw [←diff]
    linarith only [eq]
  have lower:50*Y<=53*X:=by
    apply (sq_le_sq₀ (by omega) (by omega)).mp
    linarith only [line,sq_nonneg g,pow_le_pow_left₀ (by omega:0<=2*d) half 2,
      pow_le_pow_left₀ (by omega:0<=1434*R) xn 2,sq_nonneg R]
  have higher:20*X<=21*Y:=by
    have gup:g<= d+4*t:=by unfold Y at sharp; omega
    have excess:20*(g^2-d^2)<=3*R^2:=by
      linarith only [pow_le_pow_left₀ (by omega:0<= g) gup 2,
        mul_le_mul half th (by omega) (by omega),pow_le_pow_left₀
          (by omega:0<=1000*t) th 2,sq_nonneg R]
    apply (sq_le_sq₀ (by omega) (by omega)).mp
    linarith only [line,excess,pow_le_pow_left₀ (by omega:0<=1434*R) xn 2,sq_nonneg R]
  obtain ⟨k,hk⟩:=legSumParity eq
  have rel:Y=X+2*k:=by unfold Y X startX; omega
  refine ⟨⟨X+k,-k,by change X+k+(-k)=X; omega,?_,?_,by omega,by omega⟩⟩
  · rw [rel] at line
    linarith only [line]
  · unfold X startX at *
    omega
def LongAdmit (R d g t:ℤ):Prop :=
  0<= t∧1000*t<=33*R∧∃ U V:ℤ,0<=V∧V<=U∧U<=R ∧
    U-V=g∧U^2+V^2=(R-t)^2+(R-t-d)^2
theorem long_hits_le (big:0<R) (pos:0<= d) (half:2*d<=R)
    (ne:g≠d) (S:Finset ℤ) (span:∀ t∈S,∀ w∈S,(w-t)^3<=525*R)
    (hit:∀ t∈S,LongAdmit R d g t):S.card<=3:=by
  by_cases emp:S.Nonempty
  · obtain ⟨t,ht⟩:=emp
    obtain ⟨_,_,U,V,_,le,_,eq,_⟩:=hit t ht
    have nz:g^2-d^2≠0:=by
      intro bad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp bad) with h|h <;> omega
    apply long_points_le big nz S span
    intro x hx
    obtain ⟨lo,hi,_,_,nonneg,ord,bound,diff,len⟩:=hit _ hx
    exact long_point big pos half lo hi nonneg ord bound diff len
  rw [not_nonempty_iff_eq_empty.mp emp,card_empty]
  decide
theorem long_strip_hits_le {T r:ℤ} (big:0<R) (pos:0<= d) (half:2*d<=R)
    (ne:g≠d) (width:T^3<=525*R) (S:Finset ℤ) (sub:S ⊆ Icc 0 T)
    (hit:∀ t∈S,LongAdmit R d g (r+t)):S.card<=3:=by
  let f (x:ℤ):=r+x
  have inj:Function.Injective f:=by intro x y h; unfold f at h; omega
  rw [←card_image_of_injective _ inj]
  apply long_hits_le big pos half ne
  · intro x hx y hy
    obtain ⟨s,hs,rfl⟩:=mem_image.mp hx
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hy
    have:=mem_Icc.mp (sub hs)
    have:=mem_Icc.mp (sub ht)
    by_cases le:0<= f t-f s
    · exact (pow_le_pow_left₀ le (by unfold f; omega:f t-f s<=T) 3).trans width
    have h:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f t-f s)) (lt_of_not_ge le).le
    rw [pow_succ]
    omega
  · intro y hy
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hy
    exact hit _ ht
def longNorm (R d r t:ℤ):ℤ:=(R-(r+t))^2+(R-(r+t)-d)^2
theorem long_shared {T r R' r':ℤ}
    (big:0<R) (pos:0<= d) (half:2*d<=R)
    (ne:g≠d) (ord:R'<=R) (gp:0<= g) (fit:r'+T+g<=R')
    (rp:0<= r) (rp':0<= r') (strip:1000*(r+T)<=33*R)
    (width:T^3<=525*R) :
    (((Icc 0 T).image (longNorm R d r)) ∩ (Icc 0 T).image (longNorm R' g r')).card<=3:=by
  let F:=longNorm R d r
  let B:=(Icc 0 T).image (longNorm R' g r')
  let S:=(Icc 0 T).filter fun t=>F t∈B
  have bound:S.card<=3:=by
    apply long_strip_hits_le (r:=r) big pos half ne width S (filter_subset _ _)
    intro t ht
    obtain ⟨td,inB⟩:=mem_filter.mp ht
    obtain ⟨u,ud,eq⟩:=mem_image.mp inB
    rw [mem_Icc] at td ud
    exact ⟨by omega,by omega,R'-(r'+u),R'-(r'+u)-g,by omega,by omega,by omega,by omega,eq⟩
  have sub:(Icc 0 T).image F ∩ B ⊆ S.image F:=by
    intro a ha
    obtain ⟨im,bel⟩:=mem_inter.mp ha
    obtain ⟨t,ht,rfl⟩:=mem_image.mp im
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,bel⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans bound)
end RookProof
namespace RookProof
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {N:ℤ} {p:Equiv.Perm (Fin n)} {a A:Fin n}
structure DeepSide (p:Equiv.Perm (Fin n)) (N:ℤ) (a A:Fin n):Prop where
  board:(n:ℤ)=N+1
  large:8000<=N
  invol:p⁻¹=p
  best:p∈opt n
  left:p a≠a
  right:p A≠A
  first:∀ i,p i≠i → a<= i
  last:∀ i,p i≠i → i<=A
  gap:(a:ℤ)+4<=N-A
namespace DeepSide
def band (p:Equiv.Perm (Fin n)) (A:Fin n) (h:ℤ) :=
  (moving p).filter fun i:Fin n=>(A:ℤ)-i<= h
def stepRight (p:Equiv.Perm (Fin n)) (i:Fin n):=(i:ℤ)-p i
def heads (p:Equiv.Perm (Fin n)) (A:Fin n) :=
  (band p A 20).filter fun i=>0< stepRight p i
def short (p:Equiv.Perm (Fin n)) (A:Fin n) :=
  (heads p A).filter fun i=>stepRight p i<=20
def length (p:Equiv.Perm (Fin n)) (i:Fin n) := |stepRight p i|
def offsets (p:Equiv.Perm (Fin n)) (a A:Fin n):Finset ℤ :=
  insert ((p a:ℤ)-a) ((band p A 170).image (length p))
theorem mem_band {i:Fin n} {h:ℤ} :
    i∈band p A h↔p i≠i∧(A:ℤ)-i<= h:=by
  simp [band,moving]
variable (D:DeepSide p N a A)
include D
theorem large_left:4000<=N-a:=by
  have:=D.large
  have:=D.last a D.left
  have:=D.gap
  omega
theorem large_right:4057<=(A:ℤ):=by
  have:=startLongDeep D.board D.large_left D.invol D.best D.left D.first D.last D.gap
  have:=D.large
  omega
theorem only_left (i:Fin n) (mi:p i≠i) (hi:(i:ℤ)<=N-A+112) :
    i=a∨i=p a:=by
  rcases (D.first i mi).eq_or_lt with eq|lt
  · exact .inl eq.symm
  exact .inr (startLongMate D.board D.large_left D.invol D.best D.left D.first D.last
    D.gap mi lt hi)
theorem assign (i:Fin n) (mi:p i≠i)
    (hi:(A:ℤ)-i<=170) (pos:0<(A:ℤ)-i)
    (ne:(A:ℤ)-i≠(p a:ℤ)-a) :
    ∃ j∈heads p A,stepRight p j=(A:ℤ)-i:=by
  have:=D.large_right
  obtain ⟨j,mj,lim,eq⟩:=start_right_assignment D.board (by omega) D.invol D.best D.first
    D.last D.left D.right D.gap mi rfl pos hi ne.symm
  exact ⟨j,mem_filter.mpr ⟨mem_band.mpr ⟨mj,lim⟩,by unfold stepRight; omega⟩,eq⟩
theorem cover {u:ℤ} (h:u<=170) :
    (band p A u).card<=((heads p A).filter fun i=>stepRight p i<= u).card+2:=by
  let f (i:Fin n):=(A:ℤ)-i
  let U:=(heads p A).filter fun i=>stepRight p i<= u
  let E:=({0,(p a:ℤ)-a}:Finset ℤ)
  have inj:Function.Injective f:=by intro i j eq; unfold f at eq; omega
  have sub:(band p A u).image f ⊆ U.image (stepRight p) ∪ E:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨mi,lim⟩:=mem_band.mp hi
    by_cases bad:f i∈E
    · exact mem_union_right _ bad
    have:=D.last i mi
    simp only [f,E,mem_insert,mem_singleton,not_or] at bad
    obtain ⟨j,hj,eq⟩:=D.assign i mi (lim.trans h) (by omega) bad.2
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,eq.le.trans lim⟩,eq⟩)
  have le:=(card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj] at le
  have ec:E.card<=2:=(card_insert_le _ _).trans (by simp)
  exact le.trans (Nat.add_le_add card_image_le ec)
theorem members :
    heads p A ⊆ band p A 170∧(short p A).image p ⊆ band p A 170 ∧
      Disjoint (heads p A) ((short p A).image p):=by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨mi,lim⟩:=mem_band.mp (mem_filter.mp hi).1
    exact mem_band.mpr ⟨mi,by omega⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨ui,step⟩:=mem_filter.mp hi
    obtain ⟨mi,lim⟩:=mem_band.mp (mem_filter.mp ui).1
    unfold stepRight at step
    exact mem_band.mpr ⟨p.injective.ne mi,by omega⟩
  · refine disjoint_left.mpr ?_
    intro x hx hm
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hm
    have right:=(mem_filter.mp hx).2
    have left:=(mem_filter.mp (mem_filter.mp hi).1).2
    unfold stepRight at right left
    rw [(diagonal D.invol).twice] at right
    omega
theorem strip_bounds :
    (band p A 20).card<=4∧(band p A 170).card<=6 ∧
      (band p A 170 \ (short p A).image p).card<=4:=by
  have small:(band p A 20).card<=(short p A).card+2:=D.cover (by decide)
  have wide:(band p A 170).card<=(heads p A).card+2:=by
    refine (D.cover le_rfl).trans (Nat.add_le_add_right ?_ _)
    exact card_le_card (filter_subset _ _)
  have sub:heads p A ⊆ band p A 20:=filter_subset _ _
  have count:=card_le_card sub
  obtain ⟨left,right,dis⟩:=D.members
  have low:=card_le_card (union_subset left right)
  rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective] at low
  rw [card_sdiff_of_subset right,card_image_of_injective _ p.injective]
  omega
theorem offsets_le:(offsets p a A).card<=5:=by
  let T:=band p A 170 \ (short p A).image p
  obtain ⟨sub,_,dis⟩:=D.members
  have rep:(band p A 170).image (length p) ⊆ T.image (length p):=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    by_cases mate:i∈(short p A).image p
    · obtain ⟨j,hj,rfl⟩:=mem_image.mp mate
      have head:=(mem_filter.mp hj).1
      refine mem_image.mpr ⟨j,mem_sdiff.mpr ⟨sub head,disjoint_left.mp dis head⟩,?_⟩
      unfold length stepRight
      rw [(diagonal D.invol).twice,abs_sub_comm]
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,mate⟩,rfl⟩
  have lim:=((card_le_card rep).trans card_image_le).trans D.strip_bounds.2.2
  exact (card_insert_le _ _).trans (by omega)
theorem left_length (i:Fin n) (mi:p i≠i) (hi:(i:ℤ)<=N-A+112) :
    length p i=(p a:ℤ)-a:=by
  have:=D.first (p a) (p.injective.ne D.left)
  unfold length stepRight
  rcases D.only_left i mi hi with h|h
  · rw [h,abs_sub_comm,abs_of_nonneg (by omega)]
  · rw [h,(diagonal D.invol).twice,abs_of_nonneg (by omega)]
theorem near_length (i:Fin n) (mi:p i≠i)
    (near:(i:ℤ)<=N-A+112∨N-i<=N-A+112) :
    length p i∈offsets p a A:=by
  rcases near with h|h
  · exact mem_insert.mpr (.inl (D.left_length i mi h))
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_band.mpr ⟨mi,by omega⟩,rfl⟩))
theorem near_offset (i:Fin n) (mi:p i≠i) {d:ℤ} (pos:0< d)
    (small:d<=170) (which:(i:ℤ)-a=d∨(A:ℤ)-i=d) :
    d∈offsets p a A:=by
  rcases which with hi|hi
  · have fixed (j:Fin n) (hj:N-(j:ℤ)<= a+3):p j=j:=by
      by_contra n
      have:=D.last j n
      have:=D.gap
      omega
    have h:=onlyFirstMate D.board D.large_left D.invol D.best D.left D.first fixed
      mi (by omega) (by omega)
    rw [h] at hi
    exact mem_insert.mpr (.inl hi.symm)
  by_cases eq:d=(p a:ℤ)-a
  · exact mem_insert.mpr (.inl eq)
  obtain ⟨j,hj,step⟩:=D.assign i mi (by omega) (by omega) (by omega)
  refine mem_insert.mpr (.inr (mem_image.mpr ⟨j,D.members.1 hj,?_⟩))
  unfold length
  rw [step,hi,abs_of_pos pos]
def depth (N:ℤ) (i:Fin n):=min (i:ℤ) (N-i)
def offset (N:ℤ) (a A i:Fin n) :=
  if (i:ℤ)<=N-i then (i:ℤ)-a else (A:ℤ)-i
def radius (N:ℤ) (a A i:Fin n) :=
  if (i:ℤ)<=N-i then N-a else (A:ℤ)
def lists (a A:Fin n) (X:Finset ℤ) :=
  (X.image (fun x=>(a:ℤ)+x)) ∪ (X.image (fun x=>(A:ℤ)-x))
omit D in
theorem lists_card (a A:Fin n) (X:Finset ℤ):(lists a A X).card<=2*X.card:=by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
omit D in
theorem lists_mem {i:Fin n} {X:Finset ℤ} (h:offset N a A i∈X) :
    (i:ℤ)∈lists a A X:=by
  unfold offset at h
  split at h
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,by omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩)
theorem offset_nonneg (i:Fin n) (mi:p i≠i):0<= offset N a A i:=by
  have:=D.first i mi
  have:=D.last i mi
  unfold offset
  split <;> omega
theorem exists_off_lists (X:Finset ℤ) (few:X.card<=18) :
    ∃ i:Fin n,p i≠i∧(i:ℤ) ∉ lists a A X:=by
  by_contra! bad
  let cast (i:Fin n):=(i:ℤ)
  have inj:Function.Injective cast:=by intro i j h; unfold cast at h; omega
  have sub:(moving p).image cast ⊆ lists a A X:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact bad i (mem_filter.mp hi).2
  have upper:=(card_le_card sub).trans (lists_card _ _ _)
  rw [card_image_of_injective _ inj] at upper
  have:=D.board
  have:=D.large
  have:=many_moving (by omega) D.invol D.best
  omega
structure Next (p:Equiv.Perm (Fin n)) (N:ℤ) (a A:Fin n)
    (X:Finset ℤ) (i:Fin n):Prop where
  mobile:p i≠i
  new:offset N a A i ∉ X
  large:170< offset N a A i
  big:4000<= radius N a A i
  half:2*offset N a A i<= radius N a A i
  axis:depth N i=N-radius N a A i+offset N a A i
  before:∀ j:Fin n,p j≠j → depth N j< depth N i → offset N a A j∈X
theorem next_exists {X:Finset ℤ} (few:X.card<=18) (zero:0∈X)
    (inside:offsets p a A ⊆ X):∃ i,Next p N a A X i:=by
  let B:=(moving p).filter fun i=>offset N a A i ∉ X
  obtain ⟨j,mj,nj⟩:=D.exists_off_lists X few
  have full:B.Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mj⟩,fun h=>nj (lists_mem h)⟩⟩
  obtain ⟨i,hi,minimum⟩:=exists_min_image B (depth N) full
  obtain ⟨mem,out⟩:=mem_filter.mp hi
  have mi:=(mem_filter.mp mem).2
  have lo:=D.offset_nonneg i mi
  have pos:0< offset N a A i:=lo.lt_of_ne (by intro h; rw [←h] at out; exact out zero)
  have:=D.large_left
  have:=D.large_right
  have:=D.board
  refine ⟨i,mi,out,?_,?_,?_,?_,?_⟩
  · by_contra! small
    exact out (inside (D.near_offset i mi pos small (by unfold offset; split <;> simp)))
  · unfold radius; split <;> omega
  · unfold radius offset; split <;> omega
  · unfold depth radius offset; split <;> omega
  · intro k mk low
    by_contra bad
    exact low.not_ge (minimum k (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mk⟩,bad⟩))
end DeepSide
end RookProof
namespace RookProof.DeepSide
open Finset
variable {R d t U V g:ℤ}
def trial (R d t:ℤ):=(R-t)^2+(R-t-d)^2
noncomputable def widthOne:Finset ℤ:=Icc 0 112
theorem short_blocks (big:4000<=R) (pos:0< d)
    (gp:0<= g) (cap:g<=R) (ne:g≠d)
    (k:ℕ) (S:Finset ℤ) (bounds:∀ t∈S,0<= t∧t<26*k)
    (hit:∀ t∈S,StartHit R d g t):S.card<=2*k:=by
  induction k generalizing S with
  | zero =>
    have emp:S = ∅ := eq_empty_of_forall_notMem fun t h=>by have:=bounds t h; omega
    simp [emp]
  | succ k ih =>
    let low:=S.filter fun t=>t<26*(k:ℤ)
    let high:=S.filter fun t=>¬t<26*(k:ℤ)
    have lo:low.card<=2*k:=ih low
      (fun t h=>⟨(bounds t (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (fun t h=>hit t (mem_filter.mp h).1)
    have hi:high.card<=2:=by
      refine start_hits_short big pos gp cap ne high ?_ (fun t h=>hit t (mem_filter.mp h).1)
      intro u hu v hv
      have:=(mem_filter.mp hu).2
      have:=bounds _ (mem_filter.mp hv).1
      omega
    have sum:=card_filter_add_card_filter_not (s:=S) (fun t=>t<26*(k:ℤ))
    change low.card+high.card=S.card at sum
    omega
noncomputable def outer (R d g:ℤ):Finset ℤ:=by
  classical
  exact widthOne.filter fun t=>StartHit R d g t
theorem outer_le (big:4000<=R) (pos:0< d)
    (gp:0<= g) (cap:g<=R) (ne:g≠d):(outer R d g).card<=10:=by
  classical
  refine short_blocks big pos gp cap ne 5 _ ?_ (fun t h=>(mem_filter.mp h).2)
  intro t h
  have:=mem_Icc.mp (mem_filter.mp h).1
  omega
noncomputable def fixedHits (R d:ℤ) (G:Finset ℤ):Finset ℤ:=by
  classical
  exact (G.erase d).biUnion fun g=>widthOne.filter fun t=>LongAdmit R d g t
theorem fixed_le (big:4000<=R) (pos:0< d) (half:2*d<=R)
    (G:Finset ℤ) (few:G.card<=13):(fixedHits R d G).card<=39:=by
  classical
  unfold fixedHits
  refine card_biUnion_le.trans ?_
  calc
    _<=∑ _∈G.erase d,3:=by
      apply sum_le_sum
      intro g hg
      have ne:=(mem_erase.mp hg).1
      refine long_strip_hits_le (r:=0) (by omega:0<R) pos.le half ne
        (by norm_num; omega:(112:ℤ)^3<=525*R) _ (filter_subset _ _) ?_
      intro t ht
      rw [zero_add]
      exact (mem_filter.mp ht).2
    _<=39:=by
      have:(G.erase d).card<=G.card:=card_erase_le
      simp only [sum_const,smul_eq_mul]
      omega
noncomputable def rise (R d:ℤ):Finset ℤ:=by
  classical
  exact (Icc (0:ℤ) 112).filter fun t=>∃ g:ℤ,0<= g ∧
    g^2=d^2-4*(startX R d t+1)
theorem rise_le (R d:ℤ):(rise R d).card<=15:=by
  classical
  let S:=rise R d
  by_cases hS:S.Nonempty
  · let a:=S.min' hS
    have ha:a∈S:=S.min'_mem hS
    obtain ⟨ha,g,hg,eg⟩:=mem_filter.mp ha
    rw [mem_Icc] at ha
    let index:=fun k:ℤ=>((g+2*k)^2-d^2+4*(2*R-d+1))/8
    have sub:S ⊆ (Icc (0:ℤ) 14).image index:=by
      intro t ht
      have lt:a<= t:=S.min'_le t ht
      obtain ⟨ht,h,hh,eh⟩:=mem_filter.mp ht
      rw [mem_Icc] at ht
      have diff:h^2-g^2=8*(t-a):=by
        unfold startX at eg eh
        linarith only [eg,eh]
      have le:g<= h:=by
        by_contra! no
        linarith only [diff,lt,mul_pos (sub_pos.mpr no) (show 0< g+h by omega)]
      have span:h-g<=29:=by
        by_contra! no
        have cap:=mul_le_mul (show 30<= h-g by omega) (show 30<= h+g by omega)
          (by omega) (by omega)
        linarith only [cap,diff,ha.1,ht.2]
      have parity (i:ℤ):i^2 % 2=i % 2:=by
        rw [sq,Int.mul_emod]
        rcases (show i % 2=0∨i % 2=1 by omega) with h|h <;> rw [h] <;> decide
      have:=parity g
      have:=parity h
      have even:h=g+2*((h-g)/2):=by omega
      refine mem_image.mpr ⟨(h-g)/2,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      unfold index
      rw [←even]
      apply Int.ediv_eq_of_eq_mul_left (by decide:(8:ℤ)≠0)
      unfold startX at eh
      linarith only [eh]
    exact (card_le_card sub).trans (card_image_le.trans (by rw [Int.card_Icc]; decide))
  change S.card<=_
  rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
  decide
theorem trial_size (big:4000<=R) (pos:170< d) (half:2*d<=R)
    (ht:t∈widthOne) :
    R^2< trial R d t∧trial R d t<2*R^2∧0< startX R d t:=by
  have:=mem_Icc.mp ht
  have lb:144*R<=100*(2*(R-t)-d):=by omega
  unfold trial startX
  refine ⟨?_,?_,by omega⟩
  · linarith only [pow_le_pow_left₀ (by omega:0<=144*R) lb 2,sq_nonneg d,
      sq_pos_of_pos (by omega:0<R)]
  · linarith only [pow_le_pow_left₀ (by omega:0<=R-t) (by omega:R-t<=R) 2,
      pow_lt_pow_left₀ (by omega:R-t-d<R) (by omega:0<=R-t-d) (by decide:2≠(0:ℕ))]
theorem trial_inj (big:4000<=R) (half:2*d<=R) :
    Set.InjOn (trial R d) (widthOne:Set ℤ):=by
  have dec {x y:ℤ} (hx:x∈widthOne) (hy:y∈widthOne) (lt:x< y) :
      trial R d y< trial R d x:=by
    have:=mem_Icc.mp hx
    have:=mem_Icc.mp hy
    unfold trial
    linarith only [mul_pos (sub_pos.mpr lt) (show 0<2*R-x-y-d by omega)]
  intro x hx y hy eq
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((dec hx hy h).ne eq.symm)
  · exact h
  · exact False.elim ((dec hy hx h).ne eq)
theorem trial_rise (big:4000<=R) (pos:170< d) (half:2*d<=R)
    (ht:t∈widthOne) (nonneg:0<=V) (ord:V<=U)
    (eq:U^2+V^2=trial R d t) (small:U<=R-d):t∈rise R d:=by
  classical
  have:=mem_Icc.mp ht
  have xhigh:=(trial_size big pos half ht).2.2
  let X:=startX R d t
  have low:0<X:=xhigh
  let Y:=U+V
  let g:=U-V
  unfold trial at eq
  have line:Y^2-X^2=d^2-g^2:=by
    unfold Y X startX g
    linarith only [eq]
  have tall:X<2*U:=by
    by_contra! no
    unfold Y g at line
    linarith only [line,pow_le_pow_left₀ (by omega:0<=2*U) no 2,
      pow_le_pow_left₀ nonneg ord 2,sq_pos_of_ne_zero (show d≠0 by omega)]
  have up:d<=223:=by unfold X startX at tall; omega
  have bound:7553<=X:=by unfold X startX; omega
  have gp:0<= g:=by unfold g; omega
  have yp:0<=Y:=by unfold Y; omega
  have inc:X<Y:=by
    by_contra! no
    have ge:d<= g:=by
      by_contra! bad
      linarith only [line,pow_le_pow_left₀ yp no 2,
        mul_pos (sub_pos.mpr bad) (show 0< d+g by omega)]
    have le:g-d<X-Y:=by unfold g Y X startX; omega
    have gt:g+d<X+Y:=by unfold g Y; omega
    have bad:=mul_lt_mul_of_lt_of_le_of_nonneg_of_pos le gt.le
      (by omega:0<= g-d) (by omega:0<X+Y)
    linarith only [line,bad]
  obtain ⟨k,hk⟩:=legSumParity eq
  have par:Y=X+2*k:=by unfold X startX Y; omega
  have one:k=1:=by
    by_contra no
    have four:X+4<=Y:=by omega
    linarith only [line,pow_le_pow_left₀ (by omega:0<=X+4) four 2,
      pow_le_pow_left₀ (by omega:0<= d) up 2,bound,sq_nonneg g]
  rw [one] at par
  rw [par] at line
  exact mem_filter.mpr ⟨ht,g,gp,by change g^2=d^2-4*(X+1); linarith only [line]⟩
theorem exact_long (big:4000<=R)
    (ht:t∈widthOne) (nonneg:0<=V)
    (eq:U^2+V^2=trial R d t) (same:U-V=d):U=R-t:=by
  have:=mem_Icc.mp ht
  unfold trial at eq
  have xs:(U+V)^2=(2*(R-t)-d)^2:=by
    rw [←same] at eq ⊢
    linarith only [eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp xs with h|h <;> omega
theorem one_impossible (big:4000<=R) (pos:170< d) (half:2*d<=R)
    (gp:0<= g) (cap:g<=R) (ne:g≠d)
    (bad fresh G pairs:Finset ℤ)
    (anchors:bad.card<=6) (loss:fresh.card<=3)
    (gaps:G.card<=13) (moving:pairs.card<=36)
    (cover:∀ t∈widthOne,trial R d t∈bad∨trial R d t∈fresh ∨
      t∈outer R d g∨t∈rise R d∨t∈fixedHits R d G∨trial R d t∈pairs) :
    False:=by
  let f:=trial R d
  let A:=outer R d g
  let B:=rise R d
  let C:=fixedHits R d G
  have sub:widthOne.image f ⊆ bad ∪ (fresh ∪ (A.image f ∪ (B.image f ∪ (C.image f ∪ pairs)))):=by
    intro y hy
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hy
    simp only [mem_union]
    rcases cover t ht with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (mem_image_of_mem f h)))
    · exact .inr (.inr (.inr (.inl (mem_image_of_mem f h))))
    · exact .inr (.inr (.inr (.inr (.inl (mem_image_of_mem f h)))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  have count:(widthOne.image f).card<=6+(3+(10+(15+(39+36)))):=by
    have ap:0< d:=by omega
    have a:(A.image f).card<=10:=card_image_le.trans (outer_le big ap gp cap ne)
    have b:(B.image f).card<=15:=card_image_le.trans (rise_le R d)
    have c:(C.image f).card<=39:=card_image_le.trans (fixed_le big ap half G gaps)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add anchors
      ((card_union_le _ _).trans (Nat.add_le_add loss
      ((card_union_le _ _).trans (Nat.add_le_add a
      ((card_union_le _ _).trans (Nat.add_le_add b
      ((card_union_le _ _).trans (Nat.add_le_add c moving))))))))))
  rw [card_image_iff.mpr (trial_inj big half),widthOne,Int.card_Icc] at count
  norm_num at count
end RookProof.DeepSide
namespace RookProof.DeepSide
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {N R d t:ℤ} {p:Equiv.Perm (Fin n)} {a A i:Fin n} {X:Finset ℤ}
def rows (n:ℕ) (X:Finset ℤ) :=
  univ.filter fun i:Fin n=>(i:ℤ)∈X
theorem rows_card (n:ℕ) (X:Finset ℤ):(rows n X).card<=X.card:=by
  let f (i:Fin n):=(i:ℤ)
  have inj:Function.Injective f:=by intro i j h; unfold f at h; omega
  rw [←card_image_of_injective _ inj]
  apply card_le_card
  intro x hx
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
  exact (mem_filter.mp hj).2
def visible (p:Equiv.Perm (Fin n)) (a A:Fin n) (X:Finset ℤ) :=
  insert (0:ℤ) ((rows n (lists a A X)).image (length p))
theorem visible_le (p:Equiv.Perm (Fin n)) (a A:Fin n) (few:X.card<=6) :
    (visible p a A X).card<=13:=by
  have cap:((rows n (lists a A X)).image (length p)).card<=2*X.card :=
    card_image_le.trans ((rows_card _ _).trans (lists_card _ _ _))
  exact (card_insert_le _ _).trans (by omega)
def pairs (p:Equiv.Perm (Fin n)) (a A:Fin n) (X:Finset ℤ) :=
  ((rows n (X.image fun z=>(a:ℤ)+z)) ×ˢ
   (rows n (X.image fun z=>(A:ℤ)-z))).image fun ij=>len p ij.1 ij.2
theorem pairs_le (p:Equiv.Perm (Fin n)) (a A:Fin n) (few:X.card<=6) :
    (pairs p a A X).card<=36:=by
  unfold pairs
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul ((rows_card _ _).trans (card_image_le.trans few))
    ((rows_card _ _).trans (card_image_le.trans few))
def base (N:ℤ) (a A i:Fin n):ℤ :=
  if (i:ℤ)<=N-i then N-A else a
def root (N:ℤ) (a A i:Fin n) :=
  if (i:ℤ)<=N-i then a else A
def badTrials (N:ℤ) (a A i:Fin n) (X:Finset ℤ) :=
  X.image fun z=>trial (radius N a A i) (offset N a A i) (base N a A i+z)
def newTrials (p:Equiv.Perm (Fin n)) (N:ℤ) (a A i:Fin n) :=
  ((univ.filter fun j=>p j=j).image (probe p (root N a A i) i)) \ marks p
variable (D:DeepSide p N a A) (M:Next p N a A X i)
include D M
theorem newTrials_le:(newTrials p N a A i).card<=3:=by
  have mobile:p (root N a A i)≠root N a A i:=by
    unfold root; split
    · exact D.left
    · exact D.right
  have ne:root N a A i≠i:=by
    have:=M.large
    unfold root
    unfold offset at this
    split <;> split at this <;> omega
  refine diagonal_probe D.invol D.best mobile M.mobile ne _ ?_ ?_
  · exact fun h=>mobile (mem_filter.mp h).2
  · exact fun h=>M.mobile (p.injective (mem_filter.mp h).2)
omit M in
theorem anchors (zero:0∈X) (sub:offsets p a A ⊆ X) (ht:t∈widthOne) :
    let z:=trial (radius N a A i) (offset N a A i) t
    z∈badTrials N a A i X∨z∈newTrials p N a A i∨z∈marks p:=by
  let y:=if (i:ℤ)<=N-i then N-t else t
  have:=mem_Icc.mp ht
  have:=D.large
  have:=D.board
  let j:Fin n:=⟨y.toNat,by unfold y; split <;> omega⟩
  have jy:(j:ℤ)=y:=by
    dsimp [j]
    unfold y
    split <;> omega
  by_cases mj:p j=j
  · right
    let z:=trial (radius N a A i) (offset N a A i) t
    have eq:probe p (root N a A i) i j=z:=by
      unfold z probe
      rw [mj,jy]
      unfold root y radius offset trial
      split <;> ring
    by_cases old:z∈marks p
    · exact .inr old
    exact .inl (mem_sdiff.mpr
      ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mj⟩,eq⟩,old⟩)
  left
  let b:=base N a A i
  have lo:=D.first j mj
  have up:=D.last j mj
  have val:0<= t-b∧t-b<=170∧((j:ℤ)-a=t-b∨(A:ℤ)-j=t-b):=by
    unfold y at jy
    unfold b base
    split <;> split at jy <;> omega
  have inside:t-b∈X:=by
    rcases val.1.eq_or_lt with eq|lt
    · rw [←eq]; exact zero
    exact sub (D.near_offset j mj lt val.2.1 val.2.2)
  exact mem_image.mpr ⟨t-b,inside,by dsimp [b]; rw [add_sub_cancel]⟩
variable {j k:Fin n} {U V:ℤ}
omit M in
theorem fixed_gap (high:(A:ℤ)<=R) (tall:R<U+V) (ord:V<=U)
    (row:(k:ℤ)-j=U) (col : |(p k:ℤ)-p j| = V)
    (fixed:p j=j∨p k=k) :
    U-V=0∨(p j≠j∧U-V=length p j)∨(p k≠k∧U-V=length p k):=by
  by_cases mj:p j=j
  · rw [mj] at col
    by_cases mk:p k=k
    · left
      rw [mk,abs_of_nonneg (by omega)] at col
      omega
    have:=D.last k mk
    have lt:(j:ℤ)< p k:=by
      by_contra! no
      rw [abs_of_nonpos (sub_nonpos.mpr no)] at col
      omega
    rw [abs_of_nonneg (sub_nonneg.mpr lt.le)] at col
    right; right
    refine ⟨mk,?_⟩
    unfold length stepRight
    rw [abs_of_nonneg (by omega)]
    omega
  rw [fixed.resolve_left mj] at col
  have:=D.last (p j) (p.injective.ne mj)
  have lt:(p j:ℤ)< k:=by
    by_contra! no
    rw [abs_of_nonpos (sub_nonpos.mpr no)] at col
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr lt.le)] at col
  right; left
  refine ⟨mj,?_⟩
  unfold length stepRight
  rw [abs_of_nonpos (by omega)]
  omega
omit M in
theorem outside_hit (big:4000<=R) (pos:170< d) (half:2*d<=R)
    (ht:t∈widthOne) (high:(A:ℤ)<=R)
    (row:(k:ℤ)-j=U) (col : |(p k:ℤ)-p j| = V)
    (ord:V<=U) (eq:U^2+V^2=trial R d t) (long:R<U) :
    t∈outer R d ((p a:ℤ)-a):=by
  classical
  have:=D.board
  have fixed:p k=k:=by
    by_contra mk
    have:=D.last k mk
    omega
  have vp:0<=V:=col ▸ abs_nonneg _
  have gap:=D.fixed_gap high (by omega) ord row col (.inr fixed)
  have diff:U-V=(p a:ℤ)-a:=by
    rcases gap with zero|⟨mj,len⟩|⟨mk,_⟩
    · linarith only [eq,(trial_size big pos half ht).2.1,
        pow_le_pow_left₀ (by omega:0<=R) long.le 2,
        pow_le_pow_left₀ (by omega:0<=R) (by omega:R<=V) 2]
    · exact len.trans (D.left_length j mj (by omega))
    · exact False.elim (mk fixed)
  refine mem_filter.mpr ⟨ht,(trial_size big pos half ht).2.2,U+V,by omega,?_⟩
  rw [←diff]
  unfold startX
  unfold trial at eq
  linarith only [eq]
omit M in
theorem bounded_fixed (zero:0∈X) (sub:offsets p a A ⊆ X) (new:d ∉ X)
    (big:4000<=R) (pos:170< d) (half:2*d<=R)
    (ht:t∈widthOne) (high:(A:ℤ)<=R)
    (row:(k:ℤ)-j=U) (col : |(p k:ℤ)-p j| = V)
    (ord:V<=U) (eq:U^2+V^2=trial R d t) (bound:U<=R)
    (early:∀ x,p x≠x → (x=j∨x=k) → offset N a A x∈X)
    (fixed:p j=j∨p k=k) :
    t∈fixedHits R d (visible p a A X):=by
  classical
  have vp:0<=V:=col ▸ abs_nonneg _
  have tall:R<U+V:=by
    by_contra! no
    linarith only [eq,(trial_size big pos half ht).1,mul_nonneg (vp.trans ord) vp,
      pow_le_pow_left₀ (by omega:0<=U+V) no 2]
  have mem (x:Fin n) (mx:p x≠x) (alt:x=j∨x=k) (len:U-V=length p x) :
      U-V∈visible p a A X∧U-V≠d:=by
    have inside:=lists_mem (early x mx alt)
    refine ⟨mem_insert.mpr (.inr (mem_image.mpr ⟨x,
      mem_filter.mpr ⟨mem_univ _,inside⟩,len.symm⟩)),?_⟩
    intro same
    have exactU:=exact_long big ht vp eq same
    have:=D.board
    have:=mem_Icc.mp ht
    apply new
    rw [←same,len]
    exact sub (D.near_length x mx (by rcases alt with h|h <;> omega))
  have classG:U-V∈visible p a A X∧U-V≠d:=by
    rcases D.fixed_gap high tall ord row col fixed with h|⟨mj,h⟩|⟨mk,h⟩
    · rw [h]
      exact ⟨mem_insert_self _ _,fun e=>new (e ▸ zero)⟩
    · exact mem j mj (.inl rfl) h
    · exact mem k mk (.inr rfl) h
  have:=mem_Icc.mp ht
  exact mem_biUnion.mpr ⟨U-V,mem_erase.mpr ⟨classG.2,classG.1⟩,
    mem_filter.mpr ⟨ht,by omega,by omega,U,V,vp,ord,bound,rfl,eq⟩⟩
theorem old_cover (zero:0∈X) (sub:offsets p a A ⊆ X)
    (rad:R=radius N a A i) (off:d=offset N a A i)
    (ht:t∈widthOne) (old:trial R d t∈marks p) :
    t∈outer R d ((p a:ℤ)-a)∨t∈rise R d ∨
      t∈fixedHits R d (visible p a A X)∨trial R d t∈pairs p a A X:=by
  obtain ⟨j,k,_,le,eq⟩:=start_orient D.invol old
  let U:=(k:ℤ)-j
  let V := |(p k:ℤ)-p j|
  have high:(A:ℤ)<=R:=by have:=D.gap; rw [rad]; unfold radius; split <;> omega
  have big:4000<=R:=by rw [rad]; exact M.big
  have pos:170< d:=by rw [off]; exact M.large
  have half:2*d<=R:=by rw [off,rad]; exact M.half
  have vp:0<=V:=abs_nonneg _
  change V<=U at le
  change U^2+V^2=trial R d t at eq
  by_cases ex:R<U
  · exact .inl (D.outside_hit big pos half ht high (j:=j) (k:=k) rfl rfl le eq ex)
  right
  by_cases short:U<=R-d
  · exact .inl (trial_rise big pos half ht vp le eq short)
  right
  have axis:depth N i=N-R+d:=by rw [rad,off]; exact M.axis
  have:=D.board
  have early (x:Fin n) (mx:p x≠x) (alt:x=j∨x=k) :
      offset N a A x∈X:=by
    apply M.before x mx
    unfold U at short
    unfold depth at axis ⊢
    rcases alt with h|h <;> omega
  by_cases fixed:p j=j∨p k=k
  · exact .inl (D.bounded_fixed zero sub (by rw [off]; exact M.new) big pos half ht
      high rfl rfl le eq (by omega) early fixed)
  rw [not_or] at fixed
  have lo:(j:ℤ)<=N-j:=by unfold U at short; unfold depth at axis; omega
  have hi:¬ (k:ℤ)<=N-k:=by unfold U at short; unfold depth at axis; omega
  have low:=early j fixed.1 (.inl rfl)
  have top:=early k fixed.2 (.inr rfl)
  rw [offset,if_pos lo] at low
  rw [offset,if_neg hi] at top
  right
  refine mem_image.mpr ⟨(j,k),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,mem_image.mpr ⟨_,low,by dsimp; omega⟩⟩,mem_filter.mpr
    ⟨mem_univ _,mem_image.mpr ⟨_,top,by dsimp; omega⟩⟩⟩,?_⟩
  change len p j k=_
  rw [len_comm,len]
  unfold U V at eq
  rw [sq_abs] at eq
  exact eq
theorem one_probe (zero:0∈X) (sub:offsets p a A ⊆ X)
    (few:X.card<=6):False:=by
  let R:=radius N a A i
  let d:=offset N a A i
  have cap:=D.last (p a) (p.injective.ne D.left)
  have low:=D.first (p a) (p.injective.ne D.left)
  have hi:(A:ℤ)<=R:=by have:=D.gap; unfold R radius; split <;> omega
  have ne:(p a:ℤ)-a≠d:=by
    intro eq
    exact M.new (sub (mem_insert.mpr (.inl eq.symm)))
  refine one_impossible M.big M.large M.half (by omega) (by omega) ne
    (badTrials N a A i X) (newTrials p N a A i) (visible p a A X) (pairs p a A X)
    (card_image_le.trans few) (D.newTrials_le M)
    (visible_le p a A few) (pairs_le p a A few) ?_
  intro t ht
  rcases D.anchors (i:=i) zero sub ht with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (D.old_cover M zero sub rfl rfl ht h))
omit M in
theorem impossible:False:=by
  let X:=insert 0 (offsets p a A)
  have few:X.card<=6:=(card_insert_le _ _).trans (by have:=D.offsets_le; omega)
  have zero:0∈X:=mem_insert_self _ _
  have sub:offsets p a A ⊆ X:=subset_insert _ _
  obtain ⟨i,M⟩:=D.next_exists (by omega) zero sub
  exact D.one_probe M zero sub few
omit D M in
theorem right_depth_le (hn:(n:ℤ)=N+1) (big:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) (ha:p a≠a) (hA:p A≠A)
    (first:∀ j,p j≠j → a<= j) (last:∀ j,p j≠j → j<=A) :
    N-A<=(a:ℤ)+3:=by
  by_contra! bad
  exact impossible (p:=p) (N:=N) (a:=a) (A:=A)
    ⟨hn,by omega,hp,best,ha,hA,first,last,by omega⟩
end RookProof.DeepSide
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {S:Finset ℤ} {x y:Fin n}
def sides (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (S:Finset ℤ) (w:Bool) :=
  (moving p).filter fun i=>wing i=w∧offset r i∈S
theorem sides_size (p:Equiv.Perm (Fin n)) (r:Bool → Fin n)
    (S:Finset ℤ) (w:Bool):(sides p r S w).card<=S.card:=by
  apply card_le_card_of_injOn (offset r) (fun i hi=>(mem_filter.mp hi).2.2)
  intro i hi j hj h
  exact offset_inj ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) h
structure Next (p:Equiv.Perm (Fin n)) (r:Bool → Fin n)
    (S:Finset ℤ) (y:Fin n):Prop where
  moved:p y≠y
  outside:offset r y ∉ S
  early:∀ i,p i≠i → depth i< depth y → offset r i∈S
theorem choose_next (r:Bool → Fin n) (count:38<=(moving p).card) (size:S.card<=17) :
    ∃ y,Next p r S y:=by
  let B:=(moving p).filter fun i=>offset r i ∉ S
  have ne:B.Nonempty:=by
    by_contra no
    have sub:moving p ⊆ sides p r S true ∪ sides p r S false:=by
      intro i hi
      have m:offset r i∈S:=by
        by_contra h
        exact no ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      cases e:wing i
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,e,m⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hi,e,m⟩)
    have a:=(card_le_card sub).trans (card_union_le _ _)
    have:=sides_size p r S true
    have:=sides_size p r S false
    omega
  obtain ⟨i,hi,small⟩:=B.exists_min_image depth ne
  obtain ⟨h,g⟩:=mem_filter.mp hi
  refine ⟨i,(mem_filter.mp h).2,g,?_⟩
  intro j hj lt
  by_contra no
  exact lt.not_ge (small j (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,no⟩))
theorem three_next (r:Bool → Fin n) (count:38<=(moving p).card) (size:S.card<=14) :
    ∃ a b c,Next p r (insert 0 S) a ∧
      Next p r (insert (offset r a) (insert 0 S)) b ∧
      Next p r (insert (offset r b) (insert (offset r a) (insert 0 S))) c ∧
      offset r a≠offset r b∧offset r a≠offset r c∧offset r b≠offset r c:=by
  have h:=card_insert_le 0 S
  obtain ⟨a,ha⟩:=choose_next r count (show (insert 0 S).card<=17 by omega)
  have h':=card_insert_le (offset r a) (insert 0 S)
  obtain ⟨b,hb⟩:=choose_next r count
    (show (insert (offset r a) (insert 0 S)).card<=17 by omega)
  have h'':=card_insert_le (offset r b) (insert (offset r a) (insert 0 S))
  obtain ⟨c,hc⟩:=choose_next r count
    (show (insert (offset r b) (insert (offset r a) (insert 0 S))).card<=17 by omega)
  have e:=hb.outside
  have f:=hc.outside
  simp only [mem_insert,not_or] at e f
  exact ⟨a,b,c,ha,hb,hc,Ne.symm e.1,Ne.symm f.2.1,Ne.symm f.1⟩
theorem Next.long (s:Next p r S y) (first:First p r)
    (all:insert 0 (allowed p r) ⊆ S) :
    250< offset r y∧2*offset r y<= side n∧p (r (wing y))≠y:=by
  have out:offset r y ∉ insert 0 (allowed p r):=fun h=>s.outside (all h)
  have pos:0< offset r y:=(first.least y s.moved).lt_of_ne
    (fun e=>out (mem_insert.mpr (.inl e.symm)))
  have hi:250< offset r y:=by
    by_contra! le
    exact out (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,s.moved,pos,le⟩,rfl⟩)))
  refine ⟨hi,by unfold offset; have:=(depth_ok y).hi; have:=(depth_ok (r (wing y))).lo; omega,?_⟩
  intro eq
  let a:=r (wing y)
  have same:wing (p a)=wing a:=by unfold a; rw [eq,first.which]
  have e:raw p a=offset r y:=by rw [raw_same same,changeDepth]; unfold a; rw [eq]; rfl
  have h:=allowed_cycle r (first.moves (wing y)) ((first.near _).trans (by norm_num))
  rw [←raw_abs,e,abs_of_pos pos] at h
  exact out (mem_insert_of_mem h)
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n} {a A i:Fin n}
structure Ends (p:Equiv.Perm (Fin n)) (a A:Fin n):Prop where
  left:p a≠a
  right:p A≠A
  first:∀ i,p i≠i → a<= i
  last:∀ i,p i≠i → i<=A
theorem Ends.turn (h:Ends p a A):Ends (cornerTurn p) A.rev a.rev:=by
  refine ⟨(cornerTurn_fixed p A).not.mpr h.right,(cornerTurn_fixed p a).not.mpr h.left,?_,?_⟩
  · intro i hi
    have le:=h.last i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using hi))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
  · intro i hi
    have le:=h.first i.rev ((cornerTurn_fixed p i.rev).not.mp (by simpa using hi))
    rw [Fin.le_def,Fin.val_rev] at le ⊢
    omega
theorem Ends.close (s:Ends p a A) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n) : |(a:ℤ)-(side n-A)| <= 3:=by
  have f:=DeepSide.right_depth_le (N:=side n) (by unfold side; omega) hn hp best
    s.left s.right s.first s.last
  have t:=s.turn
  have g:=DeepSide.right_depth_le (N:=side n) (by unfold side; omega) hn
    (cornerTurn_inv hp) (cornerTurn_best best) t.left t.right t.first t.last
  rw [abs_le]
  unfold side at *
  simp only [Fin.val_rev] at g
  omega
theorem ends_exist (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    ∃ a A,Ends p a A:=by
  have m:=Radial.moving_230 hn hp best
  have ne:(moving p).Nonempty:=card_pos.mp (by omega)
  obtain ⟨a,ha,lo⟩:=(moving p).exists_min_image id ne
  obtain ⟨A,hA,hi⟩:=(moving p).exists_max_image id ne
  exact ⟨a,A,(mem_filter.mp ha).2,(mem_filter.mp hA).2,
    fun i h=>lo i (mem_filter.mpr ⟨mem_univ _,h⟩),
    fun i h=>hi i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
theorem Ends.length (s:Ends p a A) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n):(a:ℤ)+229<=(A:ℤ):=by
  have sub:moving p ⊆ Icc a A:=by
    intro i hi
    have m:=(mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨s.first i m,s.last i m⟩
  have h:=(Radial.moving_230 hn hp best).trans (card_le_card sub)
  rw [Fin.card_Icc] at h
  omega
def endsMap (a A:Fin n) (w:Bool):=if w then a else A
end RookProof.Corner.Edge
namespace RookProof.Triple
open Finset
variable {n r k t:ℕ} {p:Equiv.Perm (Fin n)}
    {A B C D:Finset (Fin n)}
theorem paired_image {α β:Type*} [DecidableEq α] [DecidableEq β]
    {U S:Finset α} (f:α → β) (sub:U ⊆ S)
    (pair:∀ x∈U,∃ y∈U,y≠x∧f y=f x) :
    2*(S.image f).card+U.card<=2*S.card:=by
  have twice:2*(U.image f).card<=U.card:=by
    have each (z) (hz:z∈U.image f):2<=(U.filter fun x=>f x=z).card:=by
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
      obtain ⟨y,hy,ne,eq⟩:=pair _ hx
      by_contra! bad
      exact ne (card_le_one.mp (by omega:(U.filter fun a=>f a=f x).card<=1)
        _ (mem_filter.mpr ⟨hy,eq⟩) _ (mem_filter.mpr ⟨hx,rfl⟩))
    have bound:=sum_le_sum each
    rw [← card_eq_sum_card_image,sum_const,smul_eq_mul,mul_comm] at bound
    exact bound
  have total:=card_union_le ((S \ U).image f) (U.image f)
  rw [← image_union,sdiff_union_of_subset sub] at total
  have:=card_sdiff_add_card_eq_card sub
  have:=card_image_le (s:=S \ U) (f:=f)
  omega
def Full (p:Equiv.Perm (Fin n)) (A:Finset (Fin n)) :=
  ∀ x∈A,p x≠x∧p x∈A
structure Blocks (p:Equiv.Perm (Fin n)) (k r:ℕ) (A B:Finset (Fin n)):Prop where
  left:Full p A
  right:Full p B
  a:A.card<= k
  b:B.card<= k
  many:2*r<=A.card+B.card+4
def pairLabels (p:Equiv.Perm (Fin n)) (C D:Finset (Fin n)) :=
  (C ×ˢ D).image fun z=>len p z.1 z.2
def cycleLength (p:Equiv.Perm (Fin n)) (x:Fin n):ℤ := |(p x:ℤ)-x|
def lengths (p:Equiv.Perm (Fin n)) (C D:Finset (Fin n)) :=
  insert 0 ((C ∪ D).image (cycleLength p))
theorem pair_saving (hp:p⁻¹=p) (left:Full p A) (right:Full p B)
    (ac:A ⊆ C) (bd:B ⊆ D) :
    2*(pairLabels p C D).card+A.card*B.card<=2*(C.card*D.card):=by
  have sub:A ×ˢ B ⊆ C ×ˢ D:=by
    intro z hz
    obtain ⟨a,b⟩:=mem_product.mp hz
    exact mem_product.mpr ⟨ac a,bd b⟩
  have pair (z) (hz:z∈A ×ˢ B) :
      ∃ y∈A ×ˢ B,y≠z∧len p y.1 y.2=len p z.1 z.2:=by
    obtain ⟨a,b⟩:=mem_product.mp hz
    exact ⟨(p z.1,p z.2),mem_product.mpr ⟨(left _ a).2,(right _ b).2⟩,
      fun e=>(left _ a).1 (congrArg Prod.fst e),(diagonal hp).same _ _⟩
  have le:=paired_image (fun z=>len p z.1 z.2) sub pair
  rw [card_product,card_product] at le
  exact le
theorem length_saving (hp:p⁻¹=p) (left:Full p A) (ac:A ⊆ C) :
    2*(C.image (cycleLength p)).card+A.card<=2*C.card:=by
  refine paired_image _ ac ?_
  intro x hx
  refine ⟨p x,(left _ hx).2,(left _ hx).1,?_⟩
  rw [cycleLength,cycleLength,(diagonal hp).twice,abs_sub_comm]
theorem length_count (hp:p⁻¹=p) (left:Full p A) (right:Full p B)
    (ac:A ⊆ C) (bd:B ⊆ D) :
    2*(lengths p C D).card+A.card+B.card<=2*(1+C.card+D.card):=by
  have l:=length_saving hp left ac
  have g:=length_saving hp right bd
  have u:=card_union_le (C.image (cycleLength p)) (D.image (cycleLength p))
  rw [← image_union] at u
  have i:=card_insert_le (0:ℤ) ((C ∪ D).image (cycleLength p))
  unfold lengths
  omega
theorem Blocks.size (h:Blocks p k r A B):r<= k+2:=by
  have:=h.a
  have:=h.b
  have:=h.many
  omega
theorem Blocks.pairs (h:Blocks p k r A B) (hp:p⁻¹=p)
    (ac:A ⊆ C) (bd:B ⊆ D) (c:C.card<= r+3) (d:D.card<= r+3) :
    2*(pairLabels p C D).card<= k^2+20*k+50:=by
  have saving:=pair_saving hp h.left h.right ac bd
  have many:=h.many
  have bound:=Nat.mul_le_mul (by omega:2*C.card<=A.card+B.card+10)
    (by omega:2*D.card<=A.card+B.card+10)
  linarith only [saving,bound,h.a,h.b,Nat.mul_le_mul h.a h.a,Nat.mul_le_mul h.b h.b]
theorem Blocks.lengths_le {i:ℕ} (h:Blocks p k r A B) (hp:p⁻¹=p)
    (ac:A ⊆ C) (bd:B ⊆ D) (c:C.card<= r+i) (d:D.card<= r+i) :
    (lengths p C D).card<= r+3+2*i:=by
  have:=length_count hp h.left h.right ac bd
  have:=h.many
  omega
end RookProof.Triple
namespace RookProof.Triple
open Finset
theorem shared (P Q R M:Finset ℤ)
    (a:(P ∩ Q).card<=3) (b:(P ∩ R).card<=3) (c:(Q ∩ R).card<=3) :
    (P ∩ M).card+(Q ∩ M).card+(R ∩ M).card<=9+M.card:=by
  let U:=P ∩ M
  let V:=Q ∩ M
  let W:=R ∩ M
  have small {X Y:Finset ℤ} :
      ((X ∩ M) ∩ (Y ∩ M)).card<=(X ∩ Y).card:=by
    apply card_le_card
    intro z hz
    obtain ⟨u,v⟩:=mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_inter.mp u).1,(mem_inter.mp v).1⟩
  have e:(U ∩ V).card<=3:=small.trans a
  have f:(U ∩ W).card<=3:=small.trans b
  have g:(V ∩ W).card<=3:=small.trans c
  have subset:U ∪ V ∪ W ⊆ M :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have bound:=card_le_card subset
  have uv:=card_union_add_card_inter U V
  have all:=card_union_add_card_inter (U ∪ V) W
  rw [union_inter_distrib_right] at all
  have:=card_union_le (U ∩ W) (V ∩ W)
  change U.card+V.card+W.card<=_
  omega
end RookProof.Triple
namespace RookProof.Triple
open Finset
variable {α:Type*} {X:Finset α} {M:Finset ℤ} {q₁ q₂ q₃:α → ℤ} {k:ℕ}
theorem impossible_of_sdiff
    (mode:(k=8∧113<=X.card)∨(k=12∧155<=X.card))
    (pairs:2*M.card<= k^2+20*k+50)
    (i₁:Set.InjOn q₁ (X:Set α))
    (i₂:Set.InjOn q₂ (X:Set α))
    (i₃:Set.InjOn q₃ (X:Set α))
    (first:(X.image q₁ \ M).card<=(k+4)+3*(k+5+2*1))
    (second:(X.image q₂ \ M).card<=(k+4)+3*(k+5+2*2))
    (third:(X.image q₃ \ M).card<=(k+4)+3*(k+5+2*3))
    (ab:(X.image q₁ ∩ X.image q₂).card<=3)
    (ac:(X.image q₁ ∩ X.image q₃).card<=3)
    (bc:(X.image q₂ ∩ X.image q₃).card<=3):False:=by
  have a:=card_sdiff_add_card_inter (X.image q₁) M
  have b:=card_sdiff_add_card_inter (X.image q₂) M
  have c:=card_sdiff_add_card_inter (X.image q₃) M
  rw [card_image_iff.mpr i₁] at a
  rw [card_image_iff.mpr i₂] at b
  rw [card_image_iff.mpr i₃] at c
  have common:=shared _ _ _ M ab ac bc
  have bound:6*X.card<= k^2+44*k+254:=by omega
  rcases mode with ⟨rfl,size⟩|⟨rfl,size⟩ <;> norm_num at bound <;> omega
end RookProof.Triple
namespace RookProof.Triple
open Finset
theorem Full.even_card {n:ℕ} {p:Equiv.Perm (Fin n)} {A:Finset (Fin n)}
    (h:Full p A) (hp:p⁻¹=p) :
    A.card=2*(A.filter fun i=>i< p i).card:=by
  have eq:(A.filter fun i=>¬i< p i)=(A.filter fun i=>i< p i).image p:=by
    ext i
    constructor
    · intro hi
      obtain ⟨a,j⟩:=mem_filter.mp hi
      obtain ⟨ne,m⟩:=h _ a
      refine mem_image.mpr ⟨p i,mem_filter.mpr ⟨m,?_⟩,(diagonal hp).twice i⟩
      rw [(diagonal hp).twice]
      exact lt_of_le_of_ne (not_lt.mp j) ne
    intro hi
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
    obtain ⟨a,l⟩:=mem_filter.mp hj
    rw [mem_filter,(diagonal hp).twice]
    exact ⟨(h _ a).2,l.not_gt⟩
  have total:=card_filter_add_card_filter_not (s:=A) (fun i=>i< p i)
  rw [eq,card_image_of_injective _ p.injective,← two_mul] at total
  exact total.symm
end RookProof.Triple
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {i:Fin n} {w:Bool}
def completeRows (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (w:Bool) :=
  (sides p r (insert 0 (offsets p r)) w).filter
    fun i=>p i∈sides p r (insert 0 (offsets p r)) w
theorem complete_full (hp:p⁻¹=p) (r:Bool → Fin n) (w:Bool) :
    Triple.Full p (completeRows p r w):=by
  intro i hi
  obtain ⟨u,v⟩:=mem_filter.mp hi
  have m:=(mem_filter.mp (mem_filter.mp u).1).2
  exact ⟨m,mem_filter.mpr ⟨v,by rw [(diagonal hp).twice]; exact u⟩⟩
theorem complete_sub (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (w:Bool) :
    completeRows p r w ⊆ sides p r (insert 0 (allowed p r)) w:=by
  intro i hi
  obtain ⟨u,wi,mem⟩:=mem_filter.mp (mem_filter.mp hi).1
  refine mem_filter.mpr ⟨u,wi,?_⟩
  rcases mem_insert.mp mem with z|e
  · exact mem_insert.mpr (.inl z)
  exact mem_insert_of_mem (mem_union_left _ e)
theorem complete_size (hp:p⁻¹=p)
    (cap:(offsets p r).card<=12) (w:Bool):(completeRows p r w).card<=12:=by
  have le:(completeRows p r w).card<=(insert 0 (offsets p r)).card :=
    (card_le_card (filter_subset _ _)).trans (sides_size _ _ _ _)
  have:=(complete_full hp r w).even_card hp
  have:=card_insert_le 0 (offsets p r)
  omega
theorem First.offset_side (first:First p r) (m:p i≠i) (lim:depth i<=250)
    (wi:wing i=w):i∈sides p r (insert 0 (offsets p r)) w:=by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,wi,mem_insert.mpr ?_⟩
  rcases (first.least i m).eq_or_lt with h|h
  · exact .inl h.symm
  have bound:offset r i<=250:=by
    unfold offset
    have:=(depth_ok (r (wing i))).lo
    omega
  exact .inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,m,h,bound⟩,rfl⟩)
theorem First.complete_cover (first:First p r) (sys:System p r 35) :
    limited (offsets p r) 209 ⊆
      (completeRows p r true).image (Triple.cycleLength p) ∪
      (completeRows p r false).image (Triple.cycleLength p):=by
  intro d hd
  obtain ⟨base,lim⟩:=mem_filter.mp hd
  obtain ⟨i,m,same,near,e,h⟩:=sys.place first base
  have good:i∈completeRows p r (wing i) :=
    mem_filter.mpr ⟨first.offset_side m (by omega) rfl,
      first.offset_side (p.injective.ne m) (by omega) same⟩
  have label:Triple.cycleLength p i=d:=by
    rw [Triple.cycleLength,← raw_abs,h,abs_of_pos (offset_mem base).1]
  have mem:=mem_image.mpr ⟨i,good,label⟩
  cases wi:wing i
  · rw [wi] at mem; exact mem_union_right _ mem
  rw [wi] at mem; exact mem_union_left _ mem
theorem First.blocks (first:First p r) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n) :
    ∃ L R,Triple.Blocks p 12 (allowed p r).card L R ∧
      L ⊆ sides p r (insert 0 (allowed p r)) true ∧
      R ⊆ sides p r (insert 0 (allowed p r)) false:=by
  obtain ⟨cap,_,base,sys⟩:=first.budget hn hp best
  have left:=complete_full hp r true
  have right:=complete_full hp r false
  refine ⟨completeRows p r true,completeRows p r false,
    ⟨left,right,complete_size hp cap true,complete_size hp cap false,?_⟩,
    complete_sub _ _ _,complete_sub _ _ _⟩
  have a:=Triple.length_saving hp left (Subset.refl _)
  have b:=Triple.length_saving hp right (Subset.refl _)
  have size:=(card_le_card (first.complete_cover sys)).trans (card_union_le _ _)
  omega
theorem First.thirteen (first:First p r) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n) (w:Bool):(activeRows p w 154).card<=13:=by
  have cap:=(first.budget hn hp best).1
  have sub:activeRows p w 154 ⊆ sides p r (insert 0 (offsets p r)) w:=by
    intro i hi
    obtain ⟨wi,lim,m⟩:=active_iff.mp hi
    exact first.offset_side m (by omega) wi
  have le:=(card_le_card sub).trans (sides_size _ _ _ _)
  have:=card_insert_le 0 (offsets p r)
  omega
theorem First.excess (first:First p r) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n):((allowed p r).filter fun z=>250< z).card<=2:=by
  have sub:(allowed p r).filter (fun z=>250< z) ⊆ extras p r:=by
    intro z hz
    obtain ⟨ok,high⟩:=mem_filter.mp hz
    rcases mem_union.mp ok with a|a
    · exact (high.not_ge (offset_mem a).2).elim
    exact a
  obtain ⟨cap,_,_,sys⟩:=first.budget hn hp best
  have lim:=rolls sys first hp cap
  exact (card_le_card sub).trans (by omega)
end RookProof.Corner.Edge
namespace RookProof
open Finset OMA.S_oeis_a320574
variable {n m:ℕ} {p:Equiv.Perm (Fin n)}
  {N R r T d H t U V:ℤ} {G F P:Finset ℤ}
namespace ProbeOld
noncomputable def rise (R d:ℤ):Finset ℤ:=by
  classical
  exact (Icc (0:ℤ) 154).filter fun t=>∃ g:ℤ,0<= g ∧
    g^2=d^2-4*(startX R d t+1)
theorem rise_le (R d:ℤ):(rise R d).card<=18:=by
  classical
  let S:=rise R d
  by_cases hS:S.Nonempty
  · let a:=S.min' hS
    have ha:a∈S:=S.min'_mem hS
    obtain ⟨ha,g,hg,eg⟩:=mem_filter.mp ha
    rw [mem_Icc] at ha
    let index:=fun k:ℤ=>((g+2*k)^2-d^2+4*(2*R-d+1))/8
    have sub:S ⊆ (Icc (0:ℤ) 17).image index:=by
      intro t ht
      have lt:a<= t:=S.min'_le t ht
      obtain ⟨ht,h,hh,eh⟩:=mem_filter.mp ht
      rw [mem_Icc] at ht
      have diff:h^2-g^2=8*(t-a):=by
        unfold startX at eg eh
        linarith only [eg,eh]
      have le:g<= h:=by
        by_contra! no
        linarith only [diff,lt,mul_pos (sub_pos.mpr no) (show 0< g+h by omega)]
      have span:h-g<=35:=by
        by_contra! no
        have cap:=mul_le_mul (show 36<= h-g by omega) (show 36<= h+g by omega)
          (by omega) (by omega)
        linarith only [cap,diff,ha.1,ht.2]
      have parity (i:ℤ):i^2 % 2=i % 2:=by
        rw [sq,Int.mul_emod]
        rcases (show i % 2=0∨i % 2=1 by omega) with h|h <;> rw [h] <;> decide
      have:=parity g
      have:=parity h
      have even:h=g+2*((h-g)/2):=by omega
      refine mem_image.mpr ⟨(h-g)/2,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      unfold index
      rw [←even]
      apply Int.ediv_eq_of_eq_mul_left (by decide:(8:ℤ)≠0)
      unfold startX at eh
      linarith only [eh]
    exact (card_le_card sub).trans (card_image_le.trans (by rw [Int.card_Icc]; decide))
  change S.card<=_
  rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
  decide
structure Strip (R r T d:ℤ):Prop where
  rp:0<= r
  tp:0<=T
  band:(4000<=R∧T<=112∧r<=3)∨(8000<=R∧T<=154∧r<=6)
  far:T< d
  half:2*d<=R
namespace Strip
variable (s:Strip R r T d)
include s
theorem bounds :
    4000<=R∧0< d∧T<=154∧T^3<=525*R∧1000*(r+T)<=33*R:=by
  have:=s.tp
  have:=s.far
  have:=s.band
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  rcases s.band with h|h
  · exact (pow_le_pow_left₀ s.tp h.2.1 3).trans (by norm_num; omega)
  · exact (pow_le_pow_left₀ s.tp h.2.1 3).trans (by norm_num; omega)
theorem size (ht:t∈Icc 0 T) :
    R^2< longNorm R d r t∧longNorm R d r t<2*R^2∧0< startX R d (r+t):=by
  have:=mem_Icc.mp ht
  have:=s.rp
  have:=s.bounds
  have:=s.half
  have lb:1434*R<=1000*(2*(R-(r+t))-d):=by omega
  unfold longNorm startX
  refine ⟨?_,?_,by omega⟩
  · linarith only [pow_le_pow_left₀ (by omega:0<=1434*R) lb 2,
      sq_nonneg d,sq_pos_of_pos (by omega:0<R)]
  · linarith only [pow_le_pow_left₀ (by omega:0<=R-(r+t)) (by omega:R-(r+t)<=R) 2,
      pow_lt_pow_left₀ (by omega:R-(r+t)-d<R)
        (by omega:0<=R-(r+t)-d) (by decide:2≠(0:ℕ))]
theorem inj:Set.InjOn (longNorm R d r) (Icc 0 T:Finset ℤ):=by
  have dec {x y:ℤ} (hx:x∈Icc 0 T) (hy:y∈Icc 0 T) (lt:x< y) :
      longNorm R d r y< longNorm R d r x:=by
    have:=mem_Icc.mp hx
    have:=mem_Icc.mp hy
    have:=s.bounds
    have:=s.half
    unfold longNorm
    linarith only [mul_pos (sub_pos.mpr lt) (show 0<2*R-2*r-x-y-d by omega)]
  intro x hx y hy eq
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((dec hx hy h).ne eq.symm)
  · exact h
  · exact False.elim ((dec hy hx h).ne eq)
theorem card:((Icc 0 T).image (longNorm R d r)).card=T.toNat+1:=by
  rw [card_image_iff.mpr s.inj,Int.card_Icc]
  have:=s.tp
  omega
theorem small_sq (ht:t∈Icc 0 T) (small:d<2*T) :
    d^2<8*startX R d (r+t):=by
  have:=mem_Icc.mp ht
  have:=s.far
  have:=s.tp
  unfold startX
  rcases s.band with h|h
  · exact (pow_le_pow_left₀ (by omega:0<= d) (by omega:d<=223) 2).trans_lt
      (by norm_num; omega)
  · exact (pow_le_pow_left₀ (by omega:0<= d) (by omega:d<=307) 2).trans_lt
      (by norm_num; omega)
theorem shape (ht:t∈Icc 0 T) (vp:0<=V) (ord:V<=U)
    (eq:U^2+V^2=longNorm R d r t) :
    (d<2*T∧t∈rise (R-r) d) ∨
    (R-r-d<U∧(d<2*T → d<=U-V) ∧
      (U-V=d∨d<2*T → R-(r+t)<=U)):=by
  classical
  let X:=startX R d (r+t)
  let Y:=U+V
  let g:=U-V
  have:=mem_Icc.mp ht
  have:=s.bounds
  have:=s.far
  have xp:0<X:=(s.size ht).2.2
  have yp:0<=Y:=by unfold Y; omega
  have gp:0<= g:=by unfold g; omega
  unfold longNorm at eq
  have line:Y^2-X^2=d^2-g^2:=by
    unfold Y X startX g
    linarith only [eq]
  by_cases ex:d<2*T∧X<Y
  · left
    obtain ⟨k,hk⟩:=legSumParity eq
    have par:Y=X+2*k:=by unfold X startX Y; omega
    have one:k=1:=by
      by_contra no
      have four:X+4<=Y:=by omega
      have bound:d^2<8*X:=s.small_sq ht ex.1
      linarith only [line,pow_le_pow_left₀ (by omega:0<=X+4) four 2,bound,sq_nonneg g]
    rw [one] at par
    rw [par] at line
    refine ⟨ex.1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,g,gp,?_⟩⟩
    rw [show startX (R-r) d t=X by unfold X startX; ring]
    linarith only [line]
  right
  have tall:X<2*U:=by
    by_contra! no
    unfold Y g at line
    linarith only [line,pow_le_pow_left₀ (by omega:0<=2*U) no 2,
      pow_le_pow_left₀ vp ord 2,sq_pos_of_ne_zero (show d≠0 by omega)]
  have large (h:g=d∨d<2*T):d<= g∧R-(r+t)<=U:=by
    have no:Y<=X:=by
      rcases h with h|h
      · rw [h] at line
        by_contra! bad
        linarith only [line,mul_pos (sub_pos.mpr bad) (show 0<X+Y by omega)]
      · omega
    have ge:d<= g:=by
      by_contra! bad
      linarith only [line,pow_le_pow_left₀ yp no 2,
        mul_pos (sub_pos.mpr bad) (show 0< g+d by omega)]
    refine ⟨ge,?_⟩
    by_contra! bad
    have lt:g-d<X-Y:=by unfold g Y X startX; omega
    have gt:g+d<X+Y:=by unfold g Y; omega
    have diff:=mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt gt.le
      (by omega:0<= g-d) (by omega:0<X+Y)
    linarith only [line,diff]
  refine ⟨?_,fun h=>(large (.inr h)).1,fun h=>(large h).2⟩
  by_cases sm:d<2*T
  · have:=(large (.inr sm)).2
    omega
  unfold X startX at tall
  omega
end Strip
variable {j k:Fin n}
theorem legs (s:Strip R r T d) (ht:t∈Icc 0 T) (hn:(n:ℤ)=N+1)
    (mobile:∀ i,p i≠i → N-R<=(i:ℤ)∧(i:ℤ)<=R)
    (row:(k:ℤ)-j=U) (col : |(p k:ℤ)-p j| = V)
    (ord:V<=U) (eq:U^2+V^2=longNorm R d r t) :
    U<=R∧R<U+V:=by
  have:=s.bounds
  have vp:0<=V:=col ▸ abs_nonneg _
  constructor
  · by_contra! bad
    have mj:p j=j:=by
      by_contra no
      have:=mobile j no
      omega
    have mk:p k=k:=by
      by_contra no
      have:=mobile k no
      omega
    rw [mk,mj,row,abs_of_nonneg (by omega)] at col
    linarith only [eq,(s.size ht).2.1,
      pow_le_pow_left₀ (by omega:0<=R) bad.le 2,
      pow_le_pow_left₀ (by omega:0<=R) (by omega:R<=V) 2]
  · by_contra! no
    linarith only [eq,(s.size ht).1,mul_nonneg (vp.trans ord) vp,
      pow_le_pow_left₀ (by omega:0<=U+V) no 2]
theorem fixed_gap
    (mobile:∀ i,p i≠i → N-R<=(i:ℤ)∧(i:ℤ)<=R)
    (tall:R<U+V) (ord:V<=U)
    (row:(k:ℤ)-j=U) (col : |(p k:ℤ)-p j| = V)
    (fixed:p j=j∨p k=k) :
    U-V=0∨∃ x:Fin n,p x≠x∧(x=j∨x=k)∧U-V = |(x:ℤ)-p x| := by
  have vp:0<=V:=col ▸ abs_nonneg _
  by_cases mj:p j=j
  · rw [mj] at col
    by_cases mk:p k=k
    · left
      rw [mk,abs_of_nonneg (by omega)] at col
      omega
    have:=mobile k mk
    have lt:(j:ℤ)< p k:=by
      by_contra! no
      rw [abs_of_nonpos (sub_nonpos.mpr no)] at col
      omega
    rw [abs_of_nonneg (sub_nonneg.mpr lt.le)] at col
    right
    refine ⟨k,mk,.inr rfl,?_⟩
    rw [abs_of_nonneg (by omega)]
    omega
  rw [fixed.resolve_left mj] at col
  have:=mobile (p j) (p.injective.ne mj)
  have lt:(p j:ℤ)< k:=by
    by_contra! no
    rw [abs_of_nonpos (sub_nonpos.mpr no)] at col
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr lt.le)] at col
  right
  refine ⟨j,mj,.inl rfl,?_⟩
  rw [abs_of_nonpos (by omega)]
  omega
structure Book (p:Equiv.Perm (Fin n)) (N R r T d H:ℤ)
    (G F P:Finset ℤ):Prop where
  strip:Strip R r T d
  board:(n:ℤ)=N+1
  invol:p⁻¹=p
  mobile:∀ i,p i≠i → N-R<=(i:ℤ)∧(i:ℤ)<=R
  big:H< d
  new:d ∉ G
  zero:0∈F
  edge:∀ i,p i≠i → ((i:ℤ)<=N-R+r+T∨N-i<=N-R+r+T) → |(i:ℤ)-p i| ∈ G
  early:∀ i,p i≠i → ((i:ℤ)<N-R+r+d∨N-i<N-R+r+d) → |(i:ℤ)-p i| ∈ F
  pairs:∀ i j,p i≠i → p j≠j → (i:ℤ)<N-R+r+d → N-j<N-R+r+d →
    len p i j∈P
theorem Book.classify (b:Book p N R r T d H G F P) (ht:t∈Icc 0 T)
    (old:longNorm R d r t∈marks p) (out:longNorm R d r t ∉ P) :
    (d<2*T∧t∈rise (R-r) d) ∨
      ∃ g∈F,g≠d∧LongAdmit R d g (r+t) ∧
        (d<2*T → g∈G∧H< g):=by
  obtain ⟨j,k,_,le,eq⟩:=start_orient b.invol old
  let U:=(k:ℤ)-j
  let V := |(p k:ℤ)-p j|
  change V<=U at le
  change U^2+V^2=longNorm R d r t at eq
  have vp:0<=V:=abs_nonneg _
  obtain ⟨cap,tall⟩:=legs b.strip ht b.board b.mobile (j:=j) (k:=k) rfl rfl le eq
  rcases b.strip.shape ht vp le eq with ex|⟨long,sm,near⟩
  · exact .inl ex
  right
  have board:=b.board
  have time:=mem_Icc.mp ht
  have pos:=b.strip.bounds
  have bound:=b.strip.rp
  have left:(j:ℤ)<N-R+r+d:=by unfold U at long; omega
  have right:N-k<N-R+r+d:=by unfold U at long; omega
  have fixed:p j=j∨p k=k:=by
    by_contra! both
    apply out
    rw [←eq]
    have h:=b.pairs j k both.1 both.2 left right
    rw [len_comm,len] at h
    unfold U V
    rw [sq_abs]
    exact h
  have length:U-V∈F∧(U-V=d∨d<2*T → U-V∈G):=by
    rcases fixed_gap b.mobile tall le rfl rfl fixed with same|⟨x,mx,which,leg⟩
    · refine ⟨same.symm ▸ b.zero,?_⟩
      rintro (eqd|small)
      · omega
      · have:=sm small
        omega
    constructor
    · rw [leg]
      exact b.early x mx (by rcases which with h|h <;> omega)
    · intro h
      have y:=near h
      unfold U at y
      rw [leg]
      exact b.edge x mx (by rcases which with hx|hx <;> omega)
  have ne:U-V≠d:=by
    intro same
    exact b.new (same ▸ length.2 (.inl same))
  exact ⟨U-V,length.1,ne,⟨by omega,by omega,U,V,vp,le,cap,rfl,eq⟩,
    fun small=>⟨length.2 (.inr small),b.big.trans_le (sm small)⟩⟩
noncomputable def listed (R r T d:ℤ) (A:Finset ℤ):Finset ℤ:=by
  classical
  exact (A.erase d).biUnion fun g=>(Icc 0 T).filter fun t=>LongAdmit R d g (r+t)
theorem listed_mem {g:ℤ} (ht:t∈Icc 0 T) (hg:g∈F) (ne:g≠d)
    (hit:LongAdmit R d g (r+t)):t∈listed R r T d F:=by
  classical
  exact mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨ne,hg⟩,mem_filter.mpr ⟨ht,hit⟩⟩
theorem listed_le (s:Strip R r T d) (A:Finset ℤ) :
    (listed R r T d A).card<=3*A.card:=by
  classical
  unfold listed
  refine card_biUnion_le.trans ?_
  calc
    _<=∑ _∈A.erase d,3:=by
      apply sum_le_sum
      intro g hg
      have:=s.bounds
      have ne:=(mem_erase.mp hg).1
      refine long_strip_hits_le (r:=r) (by omega:0<R) (by omega) s.half ne
        (by omega:T^3<=525*R) _ (filter_subset _ _) ?_
      exact fun _ h=>(mem_filter.mp h).2
    _<=3*A.card:=by
      have:(A.erase d).card<=A.card:=card_erase_le
      simp only [sum_const,smul_eq_mul]
      omega
theorem Book.bound (b:Book p N R r T d H G F P) :
    (((Icc 0 T).image (longNorm R d r) ∩ marks p) \ P).card <=
      max (3*F.card) (18+3*(G.filter fun g=>H< g).card):=by
  classical
  by_cases small:d<2*T
  · let A:=G.filter fun g=>H< g
    have sub:((Icc 0 T).image (longNorm R d r) ∩ marks p) \ P ⊆
        (rise (R-r) d ∪ listed R r T d A).image (longNorm R d r):=by
      intro z hz
      obtain ⟨inside,out⟩:=mem_sdiff.mp hz
      obtain ⟨im,old⟩:=mem_inter.mp inside
      obtain ⟨t,ht,rfl⟩:=mem_image.mp im
      refine mem_image.mpr ⟨t,?_,rfl⟩
      rcases b.classify ht old out with exc|⟨g,_,ne,hit,heavy⟩
      · exact mem_union_left _ exc.2
      · exact mem_union_right _ (listed_mem ht (mem_filter.mpr (heavy small)) ne hit)
    exact le_max_of_le_right (((card_le_card sub).trans card_image_le).trans
      ((card_union_le _ _).trans (Nat.add_le_add (rise_le _ _) (listed_le b.strip A))))
  have sub:((Icc 0 T).image (longNorm R d r) ∩ marks p) \ P ⊆
      (listed R r T d F).image (longNorm R d r):=by
    intro z hz
    obtain ⟨inside,out⟩:=mem_sdiff.mp hz
    obtain ⟨im,old⟩:=mem_inter.mp inside
    obtain ⟨t,ht,rfl⟩:=mem_image.mp im
    rcases b.classify ht old out with exc|⟨g,hg,ne,hit,_⟩
    · exact False.elim (small exc.1)
    · exact mem_image.mpr ⟨t,listed_mem ht hg ne hit,rfl⟩
  exact le_max_of_le_left (((card_le_card sub).trans card_image_le).trans (listed_le b.strip F))
end ProbeOld
theorem old_probe_le
    (hp:p⁻¹=p) (hn:(n:ℤ)=N+1)
    (rp:0<= r) (tp:0<=T)
    (band:(4000<=R∧T<=112∧r<=3)∨(8000<=R∧T<=154∧r<=6))
    (far:T< d) (big:H< d) (mid:2*(N-R+r+d)<=N) (radius:R<=N)
    (mobile:∀ i,p i≠i → N-R<=(i:ℤ)∧(i:ℤ)<=R)
    (new:d ∉ G) (heavy:(G.filter fun g=>H< g).card<=2)
    (zero:0∈F) (few:F.card<= m) (budget:8<= m)
    (edge:∀ i,p i≠i → ((i:ℤ)<=N-R+r+T∨N-i<=N-R+r+T) → |(i:ℤ)-p i| ∈ G)
    (early:∀ i,p i≠i → ((i:ℤ)<N-R+r+d∨N-i<N-R+r+d) → |(i:ℤ)-p i| ∈ F)
    (pairs:∀ i j,p i≠i → p j≠j → (i:ℤ)<N-R+r+d → N-j<N-R+r+d →
      len p i j∈P) :
    (((Icc 0 T).image (longNorm R d r) ∩ marks p) \ P).card<=3*m:=by
  have s:ProbeOld.Strip R r T d:=⟨rp,tp,band,far,by omega⟩
  have b:ProbeOld.Book p N R r T d H G F P :=
    ⟨s,hn,hp,mobile,big,new,zero,edge,early,pairs⟩
  exact b.bound.trans (by omega)
end RookProof
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
structure Deep (p:Equiv.Perm (Fin n)) (a A:Fin n):Prop where
  left:p a≠a
  right:p A≠A
  first:∀ i,p i≠i → a<= i
  last:∀ i,p i≠i → i<=A
  low:4<=(a:ℤ)
  ordered:(a:ℤ)<= side n-A
  close:side n-A<=(a:ℤ)+3
theorem Deep.bounds (h:Deep p a A) (hn:8001<= n) :
    4000<= side n-a∧4<=(a:ℤ)∧(a:ℤ)<= side n-A∧side n-A<=(a:ℤ)+3:=by
  refine ⟨?_,h.low,h.ordered,h.close⟩
  have:=h.first _ h.right
  have:=h.ordered
  unfold side at *
  omega
theorem Deep.far (h:Deep p a A) (i:Fin n) (hi:p i≠i) :
    (i:ℤ)<= side n-a:=by
  have:=h.last i hi
  have:=h.ordered
  omega
theorem Deep.left_cycle (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (hi:p i≠i) (pos:a< i) (near:(i:ℤ)-a<=160) :
    ∃ z:Fin n,p z≠z ∧
      (((z:ℤ)<= a+3∧(p z:ℤ)-z=(i:ℤ)-a) ∨
       (side n-z<= a+3∧(z:ℤ)-p z=(i:ℤ)-a)):=by
  obtain ⟨big,low,ord,_⟩:=h.bounds hn
  refine fourCycle (by unfold side; omega:(n:ℤ)=side n+1) (by omega) hp best
    h.left hi pos h.first h.far ?_ ?_
  · intro j hj
    by_contra bad
    have:=h.last _ bad
    omega
  intro t ht ht'
  exact cornerEnd big ht (by omega) (by omega) (by omega)
theorem Deep.unturn (p:Equiv.Perm (Fin n)) :
    marks (cornerTurn p) ⊆ marks p:=by
  intro d hd
  obtain ⟨i,j,ne,rfl⟩:=mem_marks.mp hd
  refine mem_marks.mpr ⟨i.rev,j.rev,Fin.revPerm.injective.ne ne,?_⟩
  rw [len_comm (cornerTurn p)]
  simp only [len,cornerTurn_apply,reverse_delta]
theorem Deep.right_cycle (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (hi:p i≠i) (pos:i<A) (near:(A:ℤ)-i<=160) :
    ∃ z:Fin n,p z≠z ∧
      (((z:ℤ)<= side n-A+3∧(p z:ℤ)-z=(A:ℤ)-i) ∨
       (side n-z<= side n-A+3∧(z:ℤ)-p z=(A:ℤ)-i)):=by
  obtain ⟨big,low,ord,close⟩:=h.bounds hn
  have hN:(n:ℤ)=side n+1:=by unfold side; omega
  have rev (x:Fin n):(x.rev:ℤ)=side n-x:=by rw [Fin.val_rev]; omega
  have first:A.rev< i.rev:=by rw [Fin.lt_def,Fin.val_rev,Fin.val_rev]; omega
  have fixed (j:Fin n) (hj:side n-j<=3):cornerTurn p j=j:=by
    have fj:p j.rev=j.rev:=by
      by_contra bad
      have:=h.first _ bad
      have:=rev j
      omega
    rw [cornerTurn_apply,fj,Fin.rev_rev]
  obtain ⟨t,ht,ht',old⟩:=oldAtFour hN (by omega) (cornerTurn_inv hp) (cornerTurn_best best)
    ((cornerTurn_fixed p A).not.mpr h.right) ((cornerTurn_fixed p i).not.mpr hi) first fixed
  let τ:=side n-A-a+t
  have near':0<=τ∧τ<=6:=by unfold τ; omega
  have bounds:CornerBounds (side n-a) τ (τ+((A:ℤ)-i)) :=
    cornerEnd big near'.1 (by omega) (by omega) (by omega)
  rw [rev A,rev i,show side n-(side n-A)-t=side n-a-τ by unfold τ; ring,
    show side n-(side n-i)-t=side n-a-(τ+((A:ℤ)-i)) by unfold τ; ring] at old
  have quiet (j:Fin n) (hj:side n-j<=τ):p j=j:=by
    by_contra bad
    have:=h.last _ bad
    unfold τ at hj
    omega
  obtain ⟨z,hz,cy⟩:=bounds.reducedCycle (by omega) hN.le hp h.first h.far quiet (unturn p old)
  refine ⟨z,hz,?_⟩
  unfold τ at cy
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
noncomputable def Deep.D (p:Equiv.Perm (Fin n)) (a A:Fin n) :=
  (Icc (1:ℤ) 160).filter fun d =>
    ∃ i:Fin n,p i≠i∧((i:ℤ)-a=d∨(A:ℤ)-i=d)
theorem Deep.mem :
    d∈Deep.D p a A↔0< d∧d<=160 ∧
      ∃ i:Fin n,p i≠i∧((i:ℤ)-a=d∨(A:ℤ)-i=d):=by
  rw [Deep.D,mem_filter,mem_Icc,and_assoc,show 1<= d↔0< d by omega]
def Deep.Start (p:Equiv.Perm (Fin n)) (a A:Fin n) (d:ℤ) (z:Fin n) :=
  p z≠z∧((a<= z∧(z:ℤ)-a<=6∧(p z:ℤ)-z=d) ∨
    (z<=A∧(A:ℤ)-z<=3∧(z:ℤ)-p z=d))
theorem Deep.assign (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (hd:d∈Deep.D p a A):∃ z,Deep.Start p a A d z:=by
  obtain ⟨pos,near,i,hi,hi'⟩:=Deep.mem.mp hd
  have ord:=h.ordered
  have cl:=h.close
  rcases hi' with e|e
  · obtain ⟨z,hz,cy⟩:=h.left_cycle hn hp best hi (by omega) (by omega)
    have:=h.first _ hz
    have:=h.last _ hz
    exact ⟨z,hz,by omega⟩
  obtain ⟨z,hz,cy⟩:=h.right_cycle hn hp best hi (by omega) (by omega)
  have:=h.first _ hz
  have:=h.last _ hz
  exact ⟨z,hz,by omega⟩
theorem Deep.eleven (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    (Deep.D p a A).card<=11:=by
  let L:=Icc (a:ℤ) ((a:ℤ)+6)
  let R:=Icc ((A:ℤ)-3) (A:ℤ)
  let K:=univ.filter (fun i:Fin n=>(i:ℤ)∈L ∪ R)
  have width:(L ∪ R).card<=11:=by
    apply (card_union_le _ _).trans
    unfold L R
    rw [Int.card_Icc,Int.card_Icc]
    omega
  have small:K.card<=11:=by
    refine le_trans (card_le_card_of_injOn (fun i:Fin n=>(i:ℤ)) ?_ ?_) width
    · exact fun _ hi=>(mem_filter.mp hi).2
    intro i _ j _ eq
    dsimp at eq
    omega
  let gap (z:Fin n) := |(p z:ℤ)-z|
  have sub:Deep.D p a A ⊆ K.image gap:=by
    intro d hd
    obtain ⟨z,_,cy⟩:=h.assign hn hp best hd
    have pos:=(Deep.mem.mp hd).1
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · unfold L R
      rw [mem_union,mem_Icc,mem_Icc]
      omega
    · unfold gap
      rw [abs_eq_max_neg]
      omega
  exact (card_le_card sub).trans (card_image_le.trans small)
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
def Deep.L (p:Equiv.Perm (Fin n)) (a:Fin n) :=
  (moving p).filter fun i:Fin n=>(i:ℤ)-a<=160
def Deep.R (p:Equiv.Perm (Fin n)) (A:Fin n) :=
  (moving p).filter fun i:Fin n=>(A:ℤ)-i<=160
theorem Deep.left_nine (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    (Deep.L p a).card<=9:=by
  obtain ⟨big,low,ord,_⟩:=h.bounds hn
  refine atMostNineFromStart (by unfold side; omega:(n:ℤ)=side n+1) big hp best
    h.left h.first h.far ?_ _ (fun _ hi=>(mem_filter.mp (mem_filter.mp hi).1).2) ?_
  · intro j hj
    by_contra bad
    have:=h.last _ bad
    omega
  intro i hi
  have:=(mem_filter.mp hi).2
  omega
theorem Deep.right_twelve (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    (Deep.R p A).card<=12:=by
  have le:(Deep.R p A).card<=(insert 0 (Deep.D p a A)).card:=by
    apply card_le_card_of_injOn (fun i:Fin n=>(A:ℤ)-i)
    · intro i hi
      change (A:ℤ)-i∈insert 0 (Deep.D p a A)
      obtain ⟨mi,up⟩:=mem_filter.mp hi
      have m:=(mem_filter.mp mi).2
      rcases (h.last _ m).eq_or_lt with e|lt
      · exact mem_insert.mpr (.inl (by rw [e,sub_self]))
      exact mem_insert_of_mem (Deep.mem.mpr ⟨by omega,up,i,m,.inr rfl⟩)
    intro i _ j _ eq
    dsimp at eq
    omega
  have:=le.trans (card_insert_le _ _)
  have:=h.eleven hn hp best
  omega
theorem Deep.span (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    338<=(A:ℤ)-a:=by
  let B:=Icc ((a:ℤ)+161) ((A:ℤ)-161)
  let T:=(moving p).filter fun i:Fin n=>(i:ℤ)∈B
  have midd:T.card<=B.card:=by
    refine card_le_card_of_injOn (fun i:Fin n=>(i:ℤ)) (fun i hi=>(mem_filter.mp hi).2) ?_
    intro i _ j _ eq
    dsimp at eq
    omega
  unfold B at midd
  rw [Int.card_Icc] at midd
  have sub:moving p ⊆ Deep.L p a ∪ Deep.R p A ∪ T:=by
    intro i hi
    by_cases l:(i:ℤ)-a<=160
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,l⟩))
    by_cases r:(A:ℤ)-i<=160
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,r⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  have many:=(Radial.moving_38 (by omega) hp best).trans
    ((card_le_card sub).trans (card_union_le _ _))
  have:=card_union_le (Deep.L p a) (Deep.R p A)
  have:=h.left_nine hn hp best
  have:=h.right_twelve hn hp best
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
def Deep.completeL (p:Equiv.Perm (Fin n)) (a:Fin n) :=
  (Deep.L p a).filter fun z=>z< p z∧p z∈Deep.L p a
def Deep.completeR (p:Equiv.Perm (Fin n)) (A:Fin n) :=
  (Deep.R p A).filter fun z:Fin n=>(A:ℤ)-z<=3∧p z< z∧p z∈Deep.R p A
theorem Deep.full_left (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    (Deep.completeL p a).card<=4:=by
  let F:=Deep.completeL p a
  have dis:Disjoint F (F.image p):=by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,fj,rfl⟩:=mem_image.mp hj
    have up:=(mem_filter.mp hi).2.1
    rw [(diagonal hp).twice] at up
    exact (mem_filter.mp fj).2.1.not_ge up.le
  have sub:F ∪ F.image p ⊆ Deep.L p a:=by
    intro i hi
    rcases mem_union.mp hi with inside|mate
    · exact (mem_filter.mp inside).1
    obtain ⟨j,hj,rfl⟩:=mem_image.mp mate
    exact (mem_filter.mp hj).2.2
  have le:=(card_le_card sub).trans (h.left_nine hn hp best)
  rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective] at le
  change F.card<=4
  omega
theorem Deep.full_right (h:Deep p a A):(Deep.completeR p A).card<=4:=by
  have lim:(Icc ((A:ℤ)-3) (A:ℤ)).card<=4:=by rw [Int.card_Icc]; omega
  refine (card_le_card_of_injOn (fun i:Fin n=>(i:ℤ)) ?_ ?_).trans lim
  · intro i hi
    obtain ⟨near,le,_⟩:=mem_filter.mp hi
    have:=h.last _ (mem_filter.mp (mem_filter.mp near).1).2
    exact mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  intro i _ j _ eq
  dsimp at eq
  omega
theorem Deep.full_member (hd:d∈Deep.D p a A) (start:Deep.Start p a A d z)
    (le:d<=154):z∈Deep.completeL p a ∪ Deep.completeR p A:=by
  have pos:=(Deep.mem.mp hd).1
  obtain ⟨m,mv⟩:=start
  have m0:z∈moving p:=mem_filter.mpr ⟨mem_univ _,m⟩
  have m1:p z∈moving p:=mem_filter.mpr ⟨mem_univ _,p.injective.ne m⟩
  rcases mv with ⟨lo,hi,eq⟩|⟨lo,hi,eq⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m0,by omega⟩,by omega,
      mem_filter.mpr ⟨m1,by omega⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m0,by omega⟩,hi,by omega,
    mem_filter.mpr ⟨m1,by omega⟩⟩)
theorem Deep.complete_sum (h:Deep p a A) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) :
    (limited (Deep.D p a A) 154).card <=
      (Deep.completeL p a).card+(Deep.completeR p A).card:=by
  let F:=Deep.completeL p a ∪ Deep.completeR p A
  have sub:limited (Deep.D p a A) 154 ⊆ F.image (Triple.cycleLength p):=by
    intro d hd
    obtain ⟨mem,le⟩:=mem_filter.mp hd
    obtain ⟨z,hz⟩:=h.assign hn hp best mem
    have pos:=(Deep.mem.mp mem).1
    have eq:=hz.2
    exact mem_image.mpr ⟨z,Deep.full_member mem hz le,by rw [Triple.cycleLength,abs_eq_max_neg]; omega⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))
theorem Deep.eight_full (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    ((Deep.D p a A).filter fun d=>d<=154).card<=8:=by
  have lim:=h.complete_sum hn hp best
  unfold limited at lim
  have:=h.full_left hn hp best
  have:=h.full_right
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
theorem Ends.deep (s:Ends p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (lo:4<=(a:ℤ)) (ord:(a:ℤ)<= side n-A):Deep p a A:=by
  have t:=s.close hn hp best
  rw [abs_le] at t
  exact ⟨s.left,s.right,s.first,s.last,lo,ord,by omega⟩
theorem Deep.bands (h:Deep p a A) (space:338<=(A:ℤ)-a) (i:Fin n) :
    ((i:ℤ)-a<=166 → wing i=true)∧((A:ℤ)-i<=163 → wing i=false):=by
  have:=h.ordered
  have:=h.close
  unfold wing
  rw [decide_eq_true_eq,decide_eq_false_iff_not]
  omega
theorem Deep.which (h:Deep p a A) (space:338<=(A:ℤ)-a) (w:Bool) :
    wing (endsMap a A w)=w:=by
  cases w
  · exact (h.bands space A).2 (by omega)
  exact (h.bands space a).1 (by omega)
theorem Deep.coord (h:Deep p a A) (space:338<=(A:ℤ)-a) (i:Fin n) :
    offset (endsMap a A) i=if wing i then (i:ℤ)-a else (A:ℤ)-i:=by
  rw [offset]
  cases w:wing i
  · rw [depth_right w,depth_right (h.which space false)]
    simp only [endsMap,Bool.false_eq_true,↓reduceIte]
    ring
  rw [depth_left w,depth_left (h.which space true)]
  rfl
theorem Deep.least (h:Deep p a A) (space:338<=(A:ℤ)-a) (i:Fin n) (hi:p i≠i) :
    0<= offset (endsMap a A) i:=by
  rw [h.coord space]
  have:=h.first _ hi
  have:=h.last _ hi
  split <;> omega
theorem Deep.include_offset (h:Deep p a A) (space:338<=(A:ℤ)-a)
    (hi:p i≠i) (pos:0< offset (endsMap a A) i)
    (le:offset (endsMap a A) i<=160) :
    offset (endsMap a A) i∈Deep.D p a A:=by
  refine Deep.mem.mpr ⟨pos,le,i,hi,?_⟩
  rw [h.coord space]
  split <;> simp
theorem Deep.start_place (h:Deep p a A) (space:338<=(A:ℤ)-a)
    (hd:d∈Deep.D p a A) (start:Deep.Start p a A d z) :
    wing (p z)=wing z∧offset (endsMap a A) z<=6 ∧
    offset (endsMap a A) (p z)=offset (endsMap a A) z+d∧raw p z=d:=by
  have up:=(Deep.mem.mp hd).2.1
  rw [h.coord space z,h.coord space (p z),raw]
  rcases start.2 with ⟨lo,le,eq⟩|⟨lo,le,eq⟩
  · rw [(h.bands space z).1 (by omega),(h.bands space (p z)).1 (by omega)]
    simp only [↓reduceIte,true_and]
    omega
  rw [(h.bands space z).2 (by omega),(h.bands space (p z)).2 (by omega)]
  simp only [Bool.false_eq_true,↓reduceIte,true_and]
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
variable {j:ℤ}
noncomputable def Deep.E (p:Equiv.Perm (Fin n)) (a A:Fin n) :=
  (((moving p).filter fun i=>depth i<= side n-A+112).image fun i => |raw p i|) \ Deep.D p a A
noncomputable def Deep.G (p:Equiv.Perm (Fin n)) (a A:Fin n) :=
  Deep.D p a A ∪ Deep.E p a A
theorem Deep.count (p:Equiv.Perm (Fin n)) (a A:Fin n) :
    (Deep.G p a A).card=(Deep.D p a A).card+(Deep.E p a A).card:=by
  apply card_union_of_disjoint
  exact disjoint_left.mpr (fun _ ha hb=>(mem_sdiff.mp hb).2 ha)
theorem Deep.allowed_cycle (a A:Fin n) (move:p i≠i) (near:depth i<= side n-A+112) :
    |(p i:ℤ)-i| ∈ Deep.G p a A:=by
  rw [←raw_abs]
  by_cases h : |raw p i| ∈ Deep.D p a A
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _
    (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,move⟩,near⟩),h⟩)
theorem Deep.pool_le (h:Deep p a A) (space:338<=(A:ℤ)-a) (hi:j<=160) :
    (pool p (endsMap a A) j).card<=2*((limited (Deep.D p a A) j).card+1):=by
  let D:=limited (Deep.D p a A) j
  let B:=(univ:Finset Bool) ×ˢ insert 0 D
  have le:(pool p (endsMap a A) j).card<=B.card:=by
    apply card_le_card_of_injOn (fun i=>(wing i,offset (endsMap a A) i))
    · intro i hi'
      obtain ⟨m,up⟩:=(mem_filter.mp hi').2
      refine mem_product.mpr ⟨mem_univ _,mem_insert.mpr ?_⟩
      rcases (h.least space i m).eq_or_lt with e|k
      · exact .inl e.symm
      exact .inr (mem_filter.mpr ⟨h.include_offset space m k (up.trans hi),up⟩)
    intro i hi' y hy e
    exact offset_inj (congrArg Prod.fst e) (congrArg Prod.snd e)
  unfold B at le
  rw [card_product,show (univ:Finset Bool).card=2 by decide] at le
  exact le.trans (Nat.mul_le_mul_left _ (card_insert_le _ _))
theorem Deep.shallow (h:Deep p a A) (space:338<=(A:ℤ)-a)
    (sm:depth i<= side n-A+112):offset (endsMap a A) i<=115:=by
  have:=h.close
  rw [h.coord space]
  cases wh:wing i
  · rw [depth_right wh] at sm
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  rw [depth_left wh] at sm
  simp only [↓reduceIte]
  omega
theorem Deep.embed (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (lo:6<= j) :
    Deep.D p a A ∪ ((limited (Deep.D p a A) (j-6)).image Neg.neg) ⊆
      (pool p (endsMap a A) j).image (raw p):=by
  have space:=h.span hn hp best
  intro d hd
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨z,hz⟩:=h.assign hn hp best hd
    obtain ⟨_,le,_,eq⟩:=h.start_place space hd hz
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz.1,le.trans lo⟩,eq⟩
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
  obtain ⟨bD,le⟩:=mem_filter.mp hb
  obtain ⟨z,hz⟩:=h.assign hn hp best bD
  obtain ⟨same,near,eq,t⟩:=h.start_place space bD hz
  refine mem_image.mpr ⟨p z,mem_filter.mpr ⟨mem_univ _,p.injective.ne hz.1,by omega⟩,?_⟩
  rw [←t,raw,raw,(diagonal hp).twice,same]
  split <;> ring
theorem Deep.extras_embed (h:Deep p a A) (space:338<=(A:ℤ)-a)
    (base:Finset ℤ) (lo:115<= j) (only:∀ z∈base, |z| ∈ Deep.D p a A) :
    Deep.E p a A ⊆ (((pool p (endsMap a A) j).image (raw p) \ base).image abs):=by
  intro d hd
  obtain ⟨hit,no⟩:=mem_sdiff.mp hd
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hit
  obtain ⟨mx,near⟩:=mem_filter.mp hx
  exact mem_image.mpr ⟨raw p x,mem_sdiff.mpr ⟨mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mx).2,(h.shallow space near).trans lo⟩),
    fun f=>no (only _ f)⟩,rfl⟩
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
theorem Deep.roll (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    {j:ℤ} (lo:115<= j) (hi:j<=160) :
    2*above (Deep.D p a A) j+(Deep.E p a A).card<= above (Deep.D p a A) (j-6)+2:=by
  let D:=Deep.D p a A
  let C:=(limited D (j-6)).image Neg.neg
  let R:=(pool p (endsMap a A) j).image (raw p)
  have space:=h.span hn hp best
  have sub:D ∪ C ⊆ R:=h.embed hn hp best (by omega)
  have dis:Disjoint D C:=by
    refine disjoint_left.mpr ?_
    intro d hd hit
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hit
    have:=(Deep.mem.mp hd).1
    have:=(Deep.mem.mp (mem_filter.mp hz).1).1
    omega
  have inc:(Deep.E p a A).card<=(R \ (D ∪ C)).card:=by
    refine (card_le_card (h.extras_embed space (D ∪ C) lo ?_)).trans card_image_le
    intro z hz
    rcases mem_union.mp hz with good|mem
    · rwa [abs_of_pos (Deep.mem.mp good).1]
    obtain ⟨x,hx,rfl⟩:=mem_image.mp mem
    have mx:=(mem_filter.mp hx).1
    rw [abs_neg,abs_of_pos (Deep.mem.mp mx).1]
    exact mx
  have eq:=card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis] at eq
  have size:C.card=(limited D (j-6)).card:=card_image_of_injective _ neg_injective
  have le:R.card<=2*((limited D j).card+1):=card_image_le.trans (h.pool_le space hi)
  have:=above_add D j
  have:=above_add D (j-6)
  change 2*above D j+(Deep.E p a A).card<= above D (j-6)+2
  omega
theorem Deep.rolls (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    above (Deep.D p a A) 154+(Deep.E p a A).card<=2:=by
  have le:above (Deep.D p a A) 124<=11:=(Nat.sub_le _ _).trans (h.eleven hn hp best)
  have step (j:ℤ) (l:115<= j) (hi:j<=160):=h.roll hn hp best l hi
  have u:=step 130 (by decide) (by decide)
  have v:=step 136 (by decide) (by decide)
  have t:=step 142 (by decide) (by decide)
  have k:=step 148 (by decide) (by decide)
  have l:=step 154 (by decide) (by decide)
  norm_num at u v t k l
  omega
theorem Deep.budget (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    (Deep.G p a A).card<=(limited (Deep.D p a A) 154).card+2 ∧
    (Deep.G p a A).card<=10 ∧
    ((Deep.G p a A).filter fun z=>160< z).card<=2:=by
  have bound:=h.rolls hn hp best
  have eq:=Deep.count p a A
  have:=above_add (Deep.D p a A) 154
  have sm:(limited (Deep.D p a A) 154).card<=8:=h.eight_full hn hp best
  have sub:((Deep.G p a A).filter fun z=>160< z) ⊆ Deep.E p a A:=by
    intro z hz
    obtain ⟨mem,lt⟩:=mem_filter.mp hz
    exact (mem_union.mp mem).resolve_left (fun f=>lt.not_ge (Deep.mem.mp f).2.1)
  have:=card_le_card sub
  omega
theorem Deep.nine (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n)
    (w:Bool):(activeRows p w 112).card<=9:=by
  have space:=h.span hn hp best
  let B:=limited (Deep.D p a A) 154
  have sm:B.card<=8:=h.eight_full hn hp best
  have sub:activeRows p w 112 ⊆ sides p (endsMap a A) (insert 0 B) w:=by
    intro i hi
    obtain ⟨wi,li,mi⟩:=active_iff.mp hi
    have near:depth i<= side n-A+112:=by have:=h.low; have:=h.ordered; omega
    have:=h.shallow space near
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mi⟩,wi,mem_insert.mpr ?_⟩
    rcases (h.least space _ mi).eq_or_lt with eq|lt
    · exact .inl eq.symm
    exact .inr (mem_filter.mpr ⟨h.include_offset space mi lt (by omega),by omega⟩)
  have:=((card_le_card sub).trans (sides_size _ _ _ _)).trans (card_insert_le _ _)
  omega
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
theorem Deep.full_block (p:Equiv.Perm (Fin n)) (hp:p⁻¹=p)
    (B T:Finset (Fin n)) (m:∀ i∈B,p i≠i)
    (dis:∀ i∈B,p i ∉ B) (both:∀ i∈B,i∈T∧p i∈T) :
    ∃ S,Triple.Full p S∧S.card=2*B.card∧S ⊆ T:=by
  have sep:Disjoint B (B.image p):=by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,mem,rfl⟩:=mem_image.mp hj
    exact dis j mem hi
  refine ⟨B ∪ B.image p,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with a|a
    · exact ⟨m _ a,mem_union_right _ (mem_image_of_mem p a)⟩
    obtain ⟨j,mem,rfl⟩:=mem_image.mp a
    rw [(diagonal hp).twice]
    exact ⟨(m _ mem).symm,mem_union_left _ mem⟩
  · rw [card_union_of_disjoint sep,card_image_of_injective _ p.injective,two_mul]
  intro i hi
  rcases mem_union.mp hi with a|a
  · exact (both _ a).1
  obtain ⟨j,mem,rfl⟩:=mem_image.mp a
  exact (both _ mem).2
theorem Deep.left_sub (h:Deep p a A) (space:338<=(A:ℤ)-a) :
    Deep.L p a ⊆ sides p (endsMap a A) (insert 0 (Deep.G p a A)) true:=by
  intro i hi
  obtain ⟨mem,le⟩:=mem_filter.mp hi
  have mi:=(mem_filter.mp mem).2
  have wi:=(h.bands space i).1 (by omega)
  refine mem_filter.mpr ⟨mem,wi,mem_insert.mpr ?_⟩
  rcases (h.least space i mi).eq_or_lt with eq|lt
  · exact .inl eq.symm
  exact .inr (mem_union_left _ (h.include_offset space mi lt
    (by rw [h.coord space,wi,if_pos rfl]; exact le)))
theorem Deep.right_sub (h:Deep p a A) (space:338<=(A:ℤ)-a) :
    Deep.R p A ⊆ sides p (endsMap a A) (insert 0 (Deep.G p a A)) false:=by
  intro i hi
  obtain ⟨mem,le⟩:=mem_filter.mp hi
  have mi:=(mem_filter.mp mem).2
  have wi:=(h.bands space i).2 (by omega)
  refine mem_filter.mpr ⟨mem,wi,mem_insert.mpr ?_⟩
  rcases (h.least space i mi).eq_or_lt with eq|lt
  · exact .inl eq.symm
  exact .inr (mem_union_left _ (h.include_offset space mi lt
    (by rw [h.coord space,wi,if_neg (by decide)]; exact le)))
theorem Deep.blocks (h:Deep p a A) (hn:8001<= n) (hp:p⁻¹=p) (best:p∈opt n) :
    ∃ L R,Triple.Blocks p 8 (Deep.G p a A).card L R ∧
      L ⊆ sides p (endsMap a A) (insert 0 (Deep.G p a A)) true ∧
      R ⊆ sides p (endsMap a A) (insert 0 (Deep.G p a A)) false:=by
  have space:=h.span hn hp best
  have dl (i) (hi:i∈Deep.completeL p a) (hj:p i∈Deep.completeL p a):False:=by
    have eq:=(mem_filter.mp hj).2.1
    rw [(diagonal hp).twice] at eq
    exact (mem_filter.mp hi).2.1.not_ge eq.le
  have dr (i) (hi:i∈Deep.completeR p A) (hj:p i∈Deep.completeR p A):False:=by
    have eq:=(mem_filter.mp hj).2.2.1
    rw [(diagonal hp).twice] at eq
    exact (mem_filter.mp hi).2.2.1.not_ge eq.le
  obtain ⟨L,fL,sL,l⟩:=full_block p hp (Deep.completeL p a) (Deep.L p a)
    (fun _ hi=>(mem_filter.mp hi).2.1.ne') dl
    (fun _ hi=>⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩)
  obtain ⟨R,fR,sR,r⟩:=full_block p hp (Deep.completeR p A) (Deep.R p A)
    (fun _ hi=>(mem_filter.mp hi).2.2.1.ne) dr
    (fun _ hi=>⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2.2⟩)
  have:=h.full_left hn hp best
  have:=h.full_right
  have:=(h.budget hn hp best).1
  have:=h.complete_sum hn hp best
  exact ⟨L,R,⟨fL,fR,by omega,by omega,by omega⟩,l.trans (h.left_sub space),r.trans (h.right_sub space)⟩
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open Finset OMA.S_oeis_a320574
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {a A i z:Fin n} {d:ℤ}
theorem Deep.positive (hd:d∈Deep.G p a A):0< d:=by
  rcases mem_union.mp hd with inD|extra
  · exact (Deep.mem.mp inD).1
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_sdiff.mp extra).1
  have m:=(mem_filter.mp (mem_filter.mp hx).1).2
  rw [raw_abs,abs_pos]
  omega
theorem Ends.case_two (s:Ends p a A) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n) (lo:4<=(a:ℤ)) (ord:(a:ℤ)<= side n-A) :
    ∃ G:Finset ℤ,G.card<=10∧(∀ d∈G,0< d) ∧
      (G.filter fun z=>160< z).card<=2 ∧
      (∀ i,p i≠i → 0< offset (endsMap a A) i → offset (endsMap a A) i<=160 →
        offset (endsMap a A) i∈G) ∧
      (∀ i,p i≠i → depth i<= side n-A+112 → |(p i:ℤ)-i| ∈ G) ∧
      (∀ w,(activeRows p w 112).card<=9) ∧
      ∃ L R,Triple.Blocks p 8 G.card L R ∧
        L ⊆ sides p (endsMap a A) (insert 0 G) true ∧
        R ⊆ sides p (endsMap a A) (insert 0 G) false:=by
  have h:=s.deep hn hp best lo ord
  have wide:=h.span hn hp best
  obtain ⟨_,size,high⟩:=h.budget hn hp best
  exact ⟨Deep.G p a A,size,fun _ hd=>Deep.positive hd,high,
    fun _ m pos le=>mem_union_left _ (h.include_offset wide m pos le),
    fun _ m near=>Deep.allowed_cycle a A m near,
    h.nine hn hp best,h.blocks hn hp best⟩
end RookProof.Corner.Edge
namespace RookProof.Corner.Edge
open OMA.S_oeis_a320574 Finset Triple
structure Frame (p:Equiv.Perm (Fin n)) (r:Bool → Fin n)
    (G:Finset ℤ) (A B:Finset (Fin n)) (R H:ℤ) (T k:ℕ):Prop where
  large:8001<= n
  inv:p⁻¹=p
  best:p∈opt n
  which:∀ w,wing (r w)=w
  moves:∀ w,p (r w)≠r w
  least:∀ i,p i≠i → 0<= offset r i
  cap:R<= side n
  low:∀ w,side n-R<= depth (r w)
  mode:(4000<=R∧T=112∧H=160∧k=8∧∀ w,depth (r w)<= side n-R+3) ∨
    (8000<=R∧T=154∧H=250∧k=12∧∀ w,depth (r w)<= side n-R+6)
  width:∀ w,(activeRows p w T).card<= k+1
  includes:∀ i,p i≠i → 0< offset r i → offset r i<=H → offset r i∈G
  cycles:∀ w i,p i≠i → depth i<= depth (r w)+T → |(i:ℤ)-p i| ∈ G
  tails:(G.filter fun g=>H< g).card<=2
  blocks:Blocks p k G.card A B
  left:A ⊆ sides p r (insert 0 G) true
  right:B ⊆ sides p r (insert 0 G) false
variable {n:ℕ} {p:Equiv.Perm (Fin n)} {r:Bool → Fin n}
    {G S:Finset ℤ} {A B:Finset (Fin n)} {R H:ℤ} {T k:ℕ}
    {i x y t:Fin n}
def phaseShift (r:Bool → Fin n) (R:ℤ) (y:Fin n) :=
  depth (r (wing y))-(side n-R)
def testLabel (r:Bool → Fin n) (R:ℤ) (y:Fin n) :=
  longNorm R (offset r y) (phaseShift r R y)
noncomputable def probes (T:ℕ):=Icc (0:ℤ) (T:ℤ)
theorem Frame.params (F:Frame p r G A B R H T k) (y:Fin n) :
    (4000<=R∧T=112∧H=160∧k=8∧phaseShift r R y<=3) ∨
    (8000<=R∧T=154∧H=250∧k=12∧phaseShift r R y<=6):=by
  unfold phaseShift
  rcases F.mode with ⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩
  · left; have:=e (wing y); exact ⟨a,b,c,d,by omega⟩
  right; have:=e (wing y); exact ⟨a,b,c,d,by omega⟩
theorem Frame.total (F:Frame p r G A B R H T k):G.card<=14:=by
  have:=F.params (r true)
  have:=F.blocks.size
  omega
theorem Frame.wide (F:Frame p r G A B R H T k) (i:Fin n) (m:p i≠i) :
    side n-R<=(i:ℤ)∧(i:ℤ)<=R:=by
  have e:=F.least i m
  rw [offset] at e
  have:=F.low (wing i)
  unfold depth at *
  omega
theorem Frame.offsets_of_next (F:Frame p r G A B R H T k)
    (next:Next p r S y) (sub:insert 0 G ⊆ S) :
    H< offset r y∧offset r y ∉ G∧2*offset r y<=R ∧
      0<= phaseShift r R y∧2*(depth (r (wing y))+offset r y)<= side n:=by
  have a:offset r y ∉ insert 0 G:=fun h=>next.outside (sub h)
  simp only [mem_insert,not_or] at a
  have pos:=lt_of_le_of_ne (F.least y next.moved) (Ne.symm a.1)
  have large:H< offset r y :=
    lt_of_not_ge (fun le=>a.2 (F.includes _ next.moved pos le))
  have:=F.low (wing y)
  have:=F.cap
  have:=(depth_ok y).hi
  refine ⟨large,a.2,?_⟩
  unfold offset phaseShift
  omega
theorem Frame.inject (F:Frame p r G A B R H T k)
    (next:Next p r S y) (sub:insert 0 G ⊆ S) :
    Set.InjOn (testLabel r R y) (probes T:Set ℤ):=by
  have par:=F.params y
  have off:=F.offsets_of_next next sub
  have dec {i j:ℤ} (hi:i∈probes T) (hj:j∈probes T) (lt:i< j) :
      testLabel r R y j< testLabel r R y i:=by
    have:=mem_Icc.mp hi
    have:=mem_Icc.mp hj
    unfold testLabel longNorm
    linarith only [mul_pos (sub_pos.mpr lt)
      (show 0<2*R-i-j-offset r y-2*phaseShift r R y by omega)]
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact ((dec hi hj h).ne eq.symm).elim
  · exact h
  · exact ((dec hj hi h).ne eq).elim
theorem Frame.overlap {S':Finset ℤ} {z:Fin n} (F:Frame p r G A B R H T k)
    (ny:Next p r S y) (sy:insert 0 G ⊆ S)
    (nz:Next p r S' z) (sz:insert 0 G ⊆ S') (ne:offset r y≠offset r z) :
    ((probes T).image (testLabel r R y) ∩
      (probes T).image (testLabel r R z)).card<=3:=by
  have a:=F.params y
  have b:=F.params z
  have e:=F.offsets_of_next ny sy
  have f:=F.offsets_of_next nz sz
  have u:(T:ℤ)^3<=525*R:=by
    rcases a with h|h
    · rw [h.2.1]
      push_cast
      linarith only [h.1]
    · rw [h.2.1]
      push_cast
      linarith only [h.1]
  exact long_shared (T:=T) (R:=R) (R':=R) (r:=phaseShift r R y)
    (r':=phaseShift r R z) (by omega) (by omega) (by omega) ne.symm le_rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) u
theorem probes_card (T:ℕ):(probes T).card=T+1:=by
  rw [probes,Int.card_Icc]
  omega
theorem Frame.reading (F:Frame p r G A B R H T k)
    (ht:t∈starts p (!wing y) T) :
    testLabel r R y (depth t)=probe p (r (wing y)) y t:=by
  obtain ⟨w,_,fix⟩:=starts_iff.mp ht
  have ne:wing t≠wing y:=by rw [w]; cases wing y <;> decide
  have other:wing t≠wing (r (wing y)):=by rwa [F.which]
  rw [probe,fix,opposite_sq other,opposite_sq ne]
  unfold testLabel longNorm phaseShift offset
  ring
theorem Frame.fresh (F:Frame p r G A B R H T k)
    (next:Next p r S y) (sub:insert 0 G ⊆ S) :
    ((probes T).image (testLabel r R y) \ marks p).card<= k+4:=by
  let x:=r (wing y)
  let U:=starts p (!wing y) T
  let X:=probes T
  let q:=testLabel r R y
  have hx:p x≠x:=F.moves _
  have xy:x≠y:=by
    have:=F.params y
    have a:=(F.offsets_of_next next sub).1
    change H< depth y-depth x at a
    exact fun h=>by have:=congrArg depth h; omega
  have fix (t:Fin n) (ht:t∈U):=(starts_iff.mp ht).2.2
  have nFit:2*T+2<= n:=by
    have:=F.params y
    have:=F.large
    omega
  have lim:=diagonal_probe F.inv F.best hx next.moved xy U
    (fun h=>hx (fix x h)) (fun h=>next.moved (p.injective (fix (p y) h)))
  have small:(U.image depth).card=U.card:=by
    apply card_image_iff.mpr
    intro i hi j hj e
    exact depth_inj ((starts_iff.mp hi).1.trans (starts_iff.mp hj).1.symm) e
  have inc:U.image depth ⊆ X:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
    exact mem_Icc.mpr ⟨(depth_ok i).lo,(starts_iff.mp hi).2.1⟩
  have cut:(X \ U.image depth).card<= k+1:=by
    have e:=card_sdiff_add_card_eq_card inc
    rw [small,show X.card=T+1 from probes_card T] at e
    have s:U.card+(activeRows p (!wing y) T).card=T+1:=starts_card nFit
    have:=F.width (!wing y)
    omega
  have cover:X.image q \ marks p ⊆
      (U.image (probe p x y) \ marks p) ∪ ((X \ U.image depth).image q):=by
    intro v hv
    obtain ⟨inX,out⟩:=mem_sdiff.mp hv
    obtain ⟨d,hd,rfl⟩:=mem_image.mp inX
    by_cases h:d∈U.image depth
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hi,(F.reading hi).symm⟩,out⟩)
    exact mem_union_right _ (mem_image.mpr ⟨d,mem_sdiff.mpr ⟨hd,h⟩,rfl⟩)
  have t:=(card_le_card cover).trans (card_union_le _ _)
  have:=(card_image_le (f:=q)).trans cut
  change (X.image q \ marks p).card<=_
  omega
theorem sides_mono {D:Finset ℤ} (s:S ⊆ D) (p:Equiv.Perm (Fin n))
    (r:Bool → Fin n) (w:Bool):sides p r S w ⊆ sides p r D w:=by
  intro a ha
  obtain ⟨m,e,o⟩:=mem_filter.mp ha
  exact mem_filter.mpr ⟨m,e,s o⟩
def dualLabels (p:Equiv.Perm (Fin n)) (r:Bool → Fin n) (D:Finset ℤ) :=
  pairLabels p (sides p r D true) (sides p r D false)
theorem Frame.spend {D:Finset ℤ} {j:ℕ} (F:Frame p r G A B R H T k)
    (ny:Next p r S y) (sg:insert 0 G ⊆ S) (sd:S ⊆ D) (cnt:S.card<=G.card+j) :
    ((probes T).image (testLabel r R y) \ dualLabels p r D).card<=(k+4)+3*(k+5+2*j):=by
  let L:=sides p r S true
  let U:=sides p r S false
  let M:=dualLabels p r D
  let Q:=(probes T).image (testLabel r R y)
  have a:=F.params y
  have e:=F.offsets_of_next ny sg
  have f:=F.blocks.lengths_le F.inv (F.left.trans (sides_mono sg p r true))
    (F.right.trans (sides_mono sg p r false))
    ((sides_size _ _ _ _).trans cnt) ((sides_size _ _ _ _).trans cnt)
  have lim:(lengths p L U).card<= k+5+2*j:=by
    have:=F.blocks.size
    unfold L U
    omega
  have shift:side n-R+phaseShift r R y=depth (r (wing y)):=by
    unfold phaseShift
    omega
  have exactD:side n-R+phaseShift r R y+offset r y=depth y:=by
    unfold offset
    omega
  have old:((Q ∩ marks p) \ M).card<=3*(k+5+2*j):=by
    refine old_probe_le (N:=side n) (r:=phaseShift r R y) (R:=R) (H:=H)
      (T:=(T:ℤ)) (d:=offset r y) F.inv (by unfold side; omega)
      (by omega) (by omega) (by omega) (by omega) e.1 (by omega) F.cap F.wide
      e.2.1 F.tails (mem_insert_self _ _) lim (by omega) ?_ ?_ ?_
    · intro i mi le
      apply F.cycles (wing y) i mi
      rw [shift] at le
      exact min_le_iff.mpr le
    · intro i mi le
      have lt:depth i< depth y:=by
        rw [exactD] at le
        exact min_lt_iff.mpr le
      have small:=ny.early i mi lt
      have mem:i∈L ∪ U:=by
        cases w:wing i
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mi⟩,w,small⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mi⟩,w,small⟩)
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem,abs_sub_comm _ _⟩)
    · intro i l mi ml il ll
      rw [exactD] at il ll
      have hi:=(depth_ok y).hi
      have li:wing i=true:=by simp only [wing,decide_eq_true_eq]; omega
      have rl:wing l=false:=by simp only [wing,decide_eq_false_iff_not]; omega
      have si:=sd (ny.early i mi ((min_le_left _ _).trans_lt il))
      have sl:=sd (ny.early l ml ((min_le_right _ _).trans_lt ll))
      exact mem_image.mpr ⟨(i,l),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mi⟩,li,si⟩,
         mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ml⟩,rl,sl⟩⟩,rfl⟩
  have sub:Q \ M ⊆ (Q \ marks p) ∪ ((Q ∩ marks p) \ M):=by
    intro u hu
    obtain ⟨q,m⟩:=mem_sdiff.mp hu
    by_cases h:u∈marks p
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨q,h⟩,m⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨q,h⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add (F.fresh ny sg) old)
theorem Frame.impossible (F:Frame p r G A B R H T k):False:=by
  have movers:=Radial.moving_38 (n:=n) (by have:=F.large; omega) F.inv F.best
  obtain ⟨a,b,c,fa,fb,fc,ab,ac,bc⟩:=three_next r movers F.total
  let S:=insert 0 G
  let D:=insert (offset r a) S
  let U:=insert (offset r b) D
  have j:S ⊆ D:=subset_insert _ _
  have l:D ⊆ U:=subset_insert _ _
  have h:=j.trans l
  have s:S.card<=G.card+1:=card_insert_le _ _
  have d:D.card<=G.card+2:=(card_insert_le _ _).trans (by omega)
  have u:U.card<=G.card+3:=(card_insert_le _ _).trans (by omega)
  have size (w:Bool):(sides p r U w).card<=G.card+3:=(sides_size _ _ _ _).trans u
  have pairs:=F.blocks.pairs F.inv (F.left.trans (sides_mono h p r true))
    (F.right.trans (sides_mono h p r false)) (size true) (size false)
  have mode:(k=8∧113<=(probes T).card)∨(k=12∧155<=(probes T).card):=by
    have:=F.params a
    rw [probes_card]
    omega
  exact impossible_of_sdiff mode pairs (F.inject fa (Subset.refl _)) (F.inject fb j)
    (F.inject fc h)
    (F.spend fa (Subset.refl _) h s) (F.spend fb j l d) (F.spend fc h (Subset.refl _) u)
    (F.overlap fa (Subset.refl _) fb j ab)
    (F.overlap fa (Subset.refl _) fc h ac)
    (F.overlap fb j fc h bc)
theorem First.frame (first:First p r) (hn:8001<= n) (hp:p⁻¹=p)
    (best:p∈opt n) :
    ∃ L R,Frame p r (allowed p r) L R (side n) 250 154 12:=by
  obtain ⟨L,R,blocks,left,right⟩:=first.blocks hn hp best
  refine ⟨L,R,hn,hp,best,first.which,first.moves,first.least,le_rfl,?_,
    .inr ⟨by unfold side; omega,rfl,rfl,rfl,?_⟩,first.thirteen hn hp best,?_,?_,
    first.excess hn hp best,blocks,left,right⟩
  · intro w
    rw [sub_self]
    exact (depth_ok _).lo
  · intro w
    rw [sub_self,zero_add]
    exact first.near w
  · intro i m pos hi
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,m,pos,hi⟩,rfl⟩)
  intro w i m lim
  rw [abs_sub_comm]
  exact allowed_cycle r m (by have:=first.near w; omega)
theorem Ends.ordered_impossible {a b:Fin n} (s:Ends p a b) (hn:8001<= n)
    (hp:p⁻¹=p) (best:p∈opt n) (ord:(a:ℤ)<= side n-b):False:=by
  have close:=s.close hn hp best
  rw [abs_le] at close
  have span:=s.length hn hp best
  have n8:8000<= side n:=by unfold side; omega
  by_cases low:(a:ℤ)<=3
  · have shallow:∀ w,∃ i∈strip n w 6,p i≠i:=by
      intro w
      cases w
      · have wb:wing b=false:=by
          rw [wing,decide_eq_false_iff_not]
          omega
        exact ⟨b,mem_filter.mpr ⟨mem_univ _,wb,by rw [depth_right wb]; omega⟩,s.right⟩
      have wa:wing a=true:=by rw [wing,decide_eq_true_eq]; omega
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,wa,by rw [depth_left wa]; omega⟩,s.left⟩
    obtain ⟨r,first⟩:=choose_first shallow
    obtain ⟨_,_,F⟩:=first.frame hn hp best
    exact F.impossible
  have lo:4<=(a:ℤ):=by omega
  have d:=s.deep hn hp best lo ord
  have wide:=d.span hn hp best
  obtain ⟨U,_,_,tails,cover,cycles,width,L,M,blocks,li,ri⟩:=s.case_two hn hp best lo ord
  have ends (w:Bool) :
      (a:ℤ)<= depth (endsMap a b w)∧depth (endsMap a b w)<= side n-b:=by
    cases w
    · rw [depth_right (d.which wide false)]
      change (a:ℤ)<= side n-b∧side n-b<= side n-b
      exact ⟨ord,le_rfl⟩
    rw [depth_left (d.which wide true)]
    exact ⟨le_rfl,ord⟩
  apply Frame.impossible (p:=p) (r:=endsMap a b)
    (G:=U) (A:=L) (B:=M) (R:=side n-a) (H:=160) (T:=112) (k:=8)
  refine ⟨hn,hp,best,d.which wide,?_,d.least wide,by omega,?_,
    .inl ⟨by omega,rfl,rfl,rfl,?_⟩,width,cover,?_,tails,blocks,li,ri⟩
  · intro w
    cases w
    · exact s.right
    exact s.left
  · intro w
    have:=ends w
    omega
  · intro w
    have:=ends w
    omega
  intro w i m near
  have:=ends w
  rw [abs_sub_comm]
  exact cycles i m (by omega)
theorem no_involution (hn:8001<= n) (best:p∈opt n):p⁻¹≠p:=by
  intro hp
  obtain ⟨a,b,s⟩:=ends_exist hn hp best
  rcases le_total (a:ℤ) (side n-b) with h|h
  · exact s.ordered_impossible hn hp best h
  apply s.turn.ordered_impossible hn (cornerTurn_inv hp) (cornerTurn_best best)
  unfold side at *
  simp only [Fin.val_rev]
  omega
end RookProof.Corner.Edge
namespace RookProof
open OMA.S_oeis_a320574
theorem checked_tail (n:ℕ) (hn:8001<= n):8*orbitCount n=(opt n).card :=
  A320574Direct.count_of_free (by omega)
    (fun _ best=>Corner.Edge.no_involution hn best)
    (fun _ best=>Corner.no_halfturn hn best)
end RookProof

open RookProof OMA.S_oeis_a320574

theorem OMA.solution : OMA.R_oeis_a320574_R2.H2 := by
  intro n hn p best
  by_cases hi : 8001 ≤ n
  · exact ⟨Corner.no_halfturn hi best, fun hp => (Corner.Edge.no_involution hi best hp).elim⟩
  refine ⟨?_, fun _ => by omega⟩
  by_cases tiny : n = 4
  · subst n
    exact A320574Direct.four_half p best
  by_cases short : n ≤ 78
  · exact Regrowth.firstTurns (by omega) short best
  by_cases previous : n < 360
  · exact TurnCheck.small (by omega) previous best
  exact Slab.middle (by omega) (by omega) best
