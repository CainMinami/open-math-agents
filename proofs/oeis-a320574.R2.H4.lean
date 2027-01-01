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
namespace RookProof.Edges
open Finset
variable {F G U V D J R : Finset ℕ} {n m a b s t d l z : ℕ}
def partialSum (F : Finset ℕ) (s a : ℕ) :=
  ∃ U ⊆ F, U.card = s ∧ ∑ i ∈ U, i ≤ a
lemma low_count (h : F ⊆ range n) (ht : t ≤ n) :
    F.card+t ≤ (F ∩ range t).card+n := by
  have h₀ : F ∪ range t ⊆ range n :=
    union_subset h (range_mono ht)
  have h₁ := card_le_card h₀
  have h₂ := card_union_add_card_inter F (range t)
  rw [card_range] at h₁ h₂
  omega
lemma grow (A : partialSum F s a) (h : s < (F ∩ range (b+1)).card) :
    partialSum F (s+1) (a+b) := by
  obtain ⟨S,hS,c,v⟩ := A
  obtain ⟨i,hi,notin⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (F ∩ range (b+1)).card by omega)
  obtain ⟨hi,lt⟩ := mem_inter.mp hi
  refine ⟨insert i S,insert_subset hi hS,?_,?_⟩
  · rw [card_insert_of_notMem notin,c]
  · rw [sum_insert notin]
    rw [mem_range] at lt
    omega
def fixedPairs (F G : Finset ℕ) := ∑ i ∈ F, ∑ j ∈ G, if i+j<100 then 1 else 0
end RookProof.Edges
namespace RookProof.Edges
open Finset
variable {F G U V D J R : Finset ℕ} {m n P s f b : ℕ}
def price (b f : ℕ) := (4096*(f-b)+f-1)/f
theorem rounded (b f : ℕ) : 4096*(f-b) ≤ f * price b f := by
  by_cases hf : f=0
  · subst f
    simp
  have pos : 0 < f := by omega
  have r := Nat.mod_lt (4096*(f-b)+f-1) pos
  have d := Nat.div_add_mod (4096*(f-b)+f-1) f
  unfold price
  omega
theorem deficit (h : s ≤ f) (b : ℕ) : 4096*s ≤ 4096*b + s * price b f := by
  by_cases h' : b < s
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < f by omega)
    have hs := Nat.mul_le_mul_left s (rounded b f)
    have hb := Nat.mul_le_mul_left b h
    have e : f-b+b=f := by omega
    nlinarith only [hs,hb,congrArg (fun x => 4096*s*x) e]
  · omega
def unpaid (miss : ℕ → Finset ℕ) (D J : Finset ℕ) :=
  ∑ d ∈ D, (J ∩ miss d).card
variable {miss : ℕ → Finset ℕ}
end RookProof.Edges
namespace RookProof.Edges
open OMA.S_oeis_a320574 Finset
variable {n d u k : ℕ} {p : Equiv.Perm (Fin n)}
def lengths (n : ℕ) := Ico 1 (n/2+1)
def label (n d u : ℕ) : ℤ :=
  ((n:ℤ)-1-u)^2+((n:ℤ)-1-u-d)^2
def ranked (n d u : ℕ) : Prop :=
  ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x^2+y^2=label n d u →
    (n:ℤ)-1-u ≤ |x| ∨ (n:ℤ)-1-u ≤ |y|
open scoped Classical in
noncomputable def misses (n d : ℕ) := (range 100).filter fun u => ¬ ranked n d u
theorem miss_iff (u n d : ℕ) : u ∈ misses n d ↔ u<100 ∧ ¬ ranked n d u := by
  simp only [misses,mem_filter,mem_range]
theorem recover_leg {e v : ℕ}
    (hn : 1300 ≤ n) (he : e ∈ lengths n) (hv : v<100)
    (rk : ranked n d u) (eq : label n e v = label n d u) : v ≤ u := by
  obtain ⟨_,hi⟩ := mem_Ico.mp he
  have a : 0 ≤ (n:ℤ)-1-v := by omega
  have b : 0 ≤ (n:ℤ)-1-v-e := by omega
  have h := rk (n-1-(v:ℤ)) (n-1-v-(e:ℤ)) (by omega) (by omega) eq
  rw [abs_of_nonneg a,abs_of_nonneg b] at h
  omega
theorem recover {e v : ℕ}
    (hn : 1300 ≤ n) (hd : d ∈ lengths n) (hu : u<100)
    (he : e ∈ lengths n) (hv : v<100)
    (rk : ranked n d u) (sk : ranked n e v)
    (eq : label n d u = label n e v) : d=e ∧ u=v := by
  have eu := Nat.le_antisymm (recover_leg hn hd hu sk eq) (recover_leg hn he hv rk eq.symm)
  subst v
  obtain ⟨_,di⟩ := mem_Ico.mp hd
  obtain ⟨_,ei⟩ := mem_Ico.mp he
  have pos : 0 < 2*((n:ℤ)-1-u)-d-e := by omega
  have h : ((d:ℤ)-e)*(2*((n:ℤ)-1-u)-d-e) = 0 := by
    unfold label at eq
    linarith only [eq]
  exact ⟨by have := (mul_eq_zero.mp h).resolve_right pos.ne'; omega, rfl⟩
theorem orient (hp : p⁻¹=p) (rk : ranked n d u) (old : label n d u ∈ marks p)
    (hn : 1300 ≤ n) (hd : d ∈ lengths n) (hu : u<100) :
    ∃ i j : Fin n, i < j ∧ n-1-j.val+i.val ≤ u ∧
      (p i ≠ i ∨ p j ≠ j) ∧ len p i j = label n d u := by
  obtain ⟨i,j,ne,eq⟩ := mem_marks.mp old
  have ne' := p.injective.ne ne
  have h := rk ((i:ℤ)-j) ((p i:ℤ)-p j) (by omega) (by omega) eq
  have flip : ∀ a b : Fin n, len p a b = label n d u →
      (n:ℤ)-1-u ≤ |(a:ℤ)-b| →
      ∃ i j : Fin n, i<j ∧ n-1-j.val+i.val ≤ u ∧ len p i j = label n d u := by
    intro a b hab ab
    rcases le_total a b with l|l
    · rw [abs_of_nonpos (show (a:ℤ)-b ≤ 0 by omega)] at ab
      exact ⟨a,b,by omega,by omega,hab⟩
    · rw [abs_of_nonneg (show 0 ≤ (a:ℤ)-b by omega)] at ab
      exact ⟨b,a,by omega,by omega,(len_comm _ _ _).trans hab⟩
  obtain ⟨a,b,lt,v,he⟩ := h.elim (flip i j eq)
    (flip (p i) (p j) (((diagonal hp).same _ _).trans eq))
  refine ⟨a,b,lt,v,?_,he⟩
  by_contra! fix
  obtain ⟨lo,hi⟩ := mem_Ico.mp hd
  unfold len label at he
  rw [fix.1,fix.2] at he
  have x : ((n:ℤ)-1-u-d)^2 < ((n:ℤ)-1-u)^2 :=
    pow_lt_pow_left₀ (by omega) (by omega) (by decide)
  have y : ((n:ℤ)-1-u)^2 ≤ ((b:ℤ)-a)^2 := by
    exact pow_le_pow_left₀ (by omega) (by omega) _
  linarith only [x,y,he]
end RookProof.Edges
namespace RookProof.Edges
open OMA.S_oeis_a320574 Finset
variable {n m d u x : ℕ} {p : Equiv.Perm (Fin n)}
  {D F G J : Finset ℕ}
def corners := ((range 100) ×ˢ range 100).filter fun q => q.1+q.2<100
def rect (F G : Finset ℕ) := ((F ×ˢ G).filter fun q => q.1+q.2<100)
lemma rect_card (F G : Finset ℕ) : (rect F G).card = fixedPairs F G := by
  rw [rect,card_filter,sum_product]
  rfl
lemma corner_size : corners.card = 5050 := by
  change (rect (range 100) (range 100)).card = _
  rw [rect_card]
  have e (i : ℕ) : ∑ j ∈ range 100, (if i+j<100 then 1 else 0 : ℕ) = 100-i := by
    rw [← card_filter]
    have eq : (range 100).filter (fun j => i+j<100) = range (100-i) := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [eq,card_range]
  unfold fixedPairs
  simp_rw [e]
  decide +kernel
def paintDepth (p : Equiv.Perm (Fin n)) (q : ℕ × ℕ) :=
  if h : q.1<n ∧ n-1-q.2<n then len p ⟨q.1,h.1⟩ ⟨n-1-q.2,h.2⟩ else 0
def seated (p : Equiv.Perm (Fin n)) (F G : Finset ℕ) : Prop :=
  F ⊆ range 100 ∧ G ⊆ range 100 ∧
  (∀ i : Fin n, i.val ∈ F → p i=i) ∧
  (∀ j : Fin n, n-1-j.val ∈ G → p j=j)
def oldZone (p : Equiv.Perm (Fin n)) (F G : Finset ℕ) :=
  (corners \ rect F G).image (paintDepth p)
theorem zone_size (seat : seated p F G) :
    (oldZone p F G).card + fixedPairs F G ≤ 5050 := by
  have sub : rect F G ⊆ corners := filter_subset_filter _
    (product_subset_product seat.1 seat.2.1)
  have h := card_sdiff_add_card_eq_card sub
  rw [corner_size,rect_card] at h
  exact (Nat.add_le_add_right card_image_le _).trans_eq h
set_option maxRecDepth 4096 in
theorem seen_at_edge (hn : 1300 ≤ n) (hp : p⁻¹=p) (seat : seated p F G)
    (hd : d ∈ lengths n) (hu : u<100) (rk : ranked n d u)
    (old : label n d u ∈ marks p) : label n d u ∈ oldZone p F G := by
  obtain ⟨a,b,lt,v,h,he⟩ := orient hp rk old hn hd hu
  refine mem_image.mpr ⟨(a.val,n-1-b.val),mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      by dsimp; omega⟩
  · intro e
    have y := mem_product.mp (mem_filter.mp e).1
    exact h.elim (fun ha => ha (seat.2.2.1 a y.1)) (fun hb => hb (seat.2.2.2 b y.2))
  · have e : n-1-(n-1-b.val) = b.val := by omega
    simp only [paintDepth,e,dif_pos (And.intro a.isLt b.isLt)]
    exact he
end RookProof.Edges
namespace RookProof.Edges
open OMA.S_oeis_a320574 Finset
variable {n m d u x : ℕ} {p : Equiv.Perm (Fin n)}
  {D F G J : Finset ℕ}
noncomputable def tags (n : ℕ) (D J : Finset ℕ) :=
  (D ×ˢ J).filter fun q => q.2 ∉ misses n q.1
noncomputable def colors (n : ℕ) (D J : Finset ℕ) :=
  (tags n D J).image fun q => label n q.1 q.2
lemma tags_count (n : ℕ) (D J : Finset ℕ) :
    (tags n D J).card + unpaid (misses n) D J = D.card*J.card := by
  have e : ((D ×ˢ J).filter (fun q => q.2 ∈ misses n q.1)).card = unpaid (misses n) D J := by
    rw [card_filter,sum_product]
    simp only [← card_filter,filter_mem_eq_inter,unpaid]
  rw [← e,add_comm, tags,card_filter_add_card_filter_not,card_product]
lemma tags_mem {q : ℕ × ℕ} (j : J ⊆ range 100) (hq : q ∈ tags n D J) :
    q.1 ∈ D ∧ q.2 ∈ J ∧ q.2<100 ∧ ranked n q.1 q.2 := by
  obtain ⟨a,b⟩ := mem_filter.mp hq
  obtain ⟨c,e⟩ := mem_product.mp a
  have lt := mem_range.mp (j e)
  exact ⟨c,e,lt,by_contra fun bad => b ((miss_iff _ _ _).mpr ⟨lt,bad⟩)⟩
theorem colors_count (hn : 1300 ≤ n) (h : D ⊆ lengths n) (j : J ⊆ range 100) :
    (colors n D J).card + unpaid (misses n) D J = D.card*J.card := by
  rw [colors,card_image_iff.mpr _,tags_count]
  intro a ha b hb eq
  obtain ⟨c,_,u,r⟩ := tags_mem j ha
  obtain ⟨e,_,v,s⟩ := tags_mem j hb
  obtain ⟨f,g⟩ := recover hn (h c) u (h e) v r s eq
  exact Prod.ext f g
set_option maxRecDepth 4096 in
theorem colors_old (hn : 1300 ≤ n) (hp : p⁻¹=p) (seat : seated p F G)
    (h : D ⊆ lengths n) (j : J ⊆ range 100) :
    (colors n D J ∩ marks p).card + fixedPairs F G ≤ 5050 := by
  apply le_trans _ (zone_size seat)
  apply Nat.add_le_add_right
  apply card_le_card
  intro L hL
  obtain ⟨v,old⟩ := mem_inter.mp hL
  obtain ⟨q,mq,rfl⟩ := mem_image.mp v
  obtain ⟨c,_,u,r⟩ := tags_mem j mq
  exact seen_at_edge hn hp seat (h c) u r old
def realised (p : Equiv.Perm (Fin n)) (a : Fin n) (D J : Finset ℕ) : Prop :=
  p a ≠ a ∧ ∀ d ∈ D, ∃ y : Fin n, p y ≠ y ∧ a ≠ y ∧
    ∀ u ∈ J, ∃ i : Fin n, p i=i ∧ probe p a y i = label n d u
theorem colors_new {a : Fin n} (hp : p⁻¹=p) (hmax : p ∈ opt n)
    (r : realised p a D J) : (colors n D J \ marks p).card ≤ 3*D.card := by
  let block := fun d => J.image (label n d) \ marks p
  have sub : colors n D J \ marks p ⊆ D.biUnion block := by
    intro L hL
    obtain ⟨v,new⟩ := mem_sdiff.mp hL
    obtain ⟨q,mq,rfl⟩ := mem_image.mp v
    obtain ⟨c,e⟩ := mem_product.mp (mem_filter.mp mq).1
    exact mem_biUnion.mpr ⟨q.1,c,mem_sdiff.mpr ⟨mem_image.mpr ⟨q.2,e,rfl⟩,new⟩⟩
  calc
    _ ≤ (D.biUnion block).card := card_le_card sub
    _ ≤ ∑ d ∈ D, (block d).card := card_biUnion_le
    _ ≤ ∑ _ ∈ D, 3 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨y,hy,ne,fix⟩ := r.2 d hd
      let T := univ.filter fun i => p i=i
      have ha : a ∉ T := fun w => r.1 (mem_filter.mp w).2
      have hb : p y ∉ T := fun w => hy (p.injective (mem_filter.mp w).2)
      apply le_trans _ (diagonal_probe hp hmax r.1 hy ne T ha hb)
      apply card_le_card
      intro L hL
      obtain ⟨v,new⟩ := mem_sdiff.mp hL
      obtain ⟨u,hu,rfl⟩ := mem_image.mp v
      obtain ⟨i,hi,eq⟩ := fix u hu
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩,new⟩
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
end RookProof.Edges
namespace RookProof.Edges
open OMA.S_oeis_a320574 Finset
variable {n m d u x : ℕ} {p : Equiv.Perm (Fin n)}
  {D F G J : Finset ℕ}
def depth (r : Bool) (a : Fin n) := if r then n-1-a.val else a.val
def offsets (p : Equiv.Perm (Fin n)) (r : Bool) (a : Fin n) (D : Finset ℕ) : Prop :=
  p a ≠ a ∧ ∀ d ∈ D, ∃ y : Fin n, p y ≠ y ∧ depth r a+d=depth r y
lemma probe_eq {r : Bool} {a i y : Fin n}
    (fix : p i=i) (one : depth r a+depth (!r) i=u) (two : depth r a+d=depth r y) :
    probe p a y i = label n d u := by
  rw [probe,fix,label]
  cases r <;> simp only [depth,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    at one two
  · rw [show (a:ℤ)-i = -((n:ℤ)-1-u) by omega,show (y:ℤ)-i = -((n:ℤ)-1-u-d) by omega]
    ring
  · rw [show (a:ℤ)-i = (n:ℤ)-1-u by omega,show (y:ℤ)-i = (n:ℤ)-1-u-d by omega]
end RookProof.Edges
namespace RookProof.Edges
open OMA.S_oeis_a320574 Finset
variable {n m d u x : ℕ} {p : Equiv.Perm (Fin n)}
  {D F G J : Finset ℕ}
variable {r : Bool} {a : Fin n}
def band (p : Equiv.Perm (Fin n)) (r : Bool) (w : ℕ) :=
  ((moving p).image (depth r)) ∩ range w
def first (p : Equiv.Perm (Fin n)) (r : Bool) (a : Fin n) : Prop :=
  p a ≠ a ∧ ∀ y, p y ≠ y → depth r a ≤ depth r y
lemma covered (p : Equiv.Perm (Fin n)) :
    (moving p).card ≤ (band p false (n/2+1)).card+(band p true (n/2+1)).card := by
  let cut (r : Bool) := (moving p).filter fun i => depth r i ≤ n/2
  have inc : moving p ⊆ cut false ∪ cut true := by
    intro i hi
    simp only [cut,mem_union,mem_filter,hi,true_and,depth,Bool.false_eq_true,if_false,if_true]
    omega
  have count (r : Bool) : (cut r).card ≤ (band p r (n/2+1)).card := by
    have inj : Function.Injective (depth r : Fin n → ℕ) := by
      intro i j e
      cases r <;> simp [depth] at e <;> omega
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hm,rfl⟩,mem_range.mpr (Nat.lt_succ_of_le h)⟩
  exact (card_le_card inc).trans (card_union_le _ _ |>.trans (Nat.add_le_add (count _) (count _)))
theorem take_offsets (hn : 1300 ≤ n) (ha : first p r a) :
    ∃ D ⊆ lengths n, offsets p r a D ∧ (band p r (n/2+1)).card ≤ D.card+1 ∧
      (band p r 100).card ≤ (D ∩ range 100).card+1 := by
  let S := band p r (n/2+1)
  let f := fun u => u - depth r a
  have least : ∀ u ∈ S, depth r a ≤ u := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
    exact ha.2 i (mem_filter.mp hi).2
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    have := least i hi
    have := least j hj
    dsimp [f] at e
    omega
  let D := (S.image f).erase 0
  refine ⟨D,?_,⟨ha.1,?_⟩,?_,?_⟩
  · intro d hd
    obtain ⟨ne,i,hi,rfl⟩ := (show d≠0 ∧ ∃ i ∈ S, f i=d from
      ⟨(mem_erase.mp hd).1,mem_image.mp (mem_erase.mp hd).2⟩)
    have lt := mem_range.mp (mem_inter.mp hi).2
    apply mem_Ico.mpr
    dsimp [f] at *
    omega
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_erase.mp hd).2
    have le := least u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
    exact ⟨i,(mem_filter.mp hi).2,Nat.add_sub_of_le le⟩
  · have e := card_image_iff.mpr inj
    have c : (S.image f).card ≤ D.card+1 := by
      unfold D
      rw [card_erase_eq_ite]
      split <;> omega
    exact e ▸ c
  · have sub : band p r 100 ⊆ S :=
      inter_subset_inter (Subset.refl _) (range_mono (by omega))
    have h : (band p r 100).image f ⊆ insert 0 (D ∩ range 100) := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      by_cases hz : f i=0
      · exact mem_insert.mpr (Or.inl hz)
      have lt := mem_range.mp (mem_inter.mp hi).2
      exact mem_insert.mpr (Or.inr (mem_inter.mpr
        ⟨mem_erase.mpr ⟨hz,mem_image.mpr ⟨i,sub hi,rfl⟩⟩,mem_range.mpr (by dsimp [f]; omega)⟩))
    rw [← card_image_iff.mpr (inj.mono (show ↑(band p r 100) ⊆ (↑S : Set ℕ) from sub))]
    exact (card_le_card h).trans (card_insert_le _ _)
end RookProof.Edges
namespace RookProof.Edges
open OMA.S_oeis_a320574 Finset
variable {n m d u x : ℕ} {p : Equiv.Perm (Fin n)}
  {D F G J : Finset ℕ}
def fixedBand (p : Equiv.Perm (Fin n)) (r : Bool) := range 100 \ band p r 100
lemma fixed_seat (p : Equiv.Perm (Fin n)) :
    seated p (fixedBand p false) (fixedBand p true) := by
  have fix (r : Bool) (i : Fin n) (h : depth r i ∈ fixedBand p r) : p i = i := by
    by_contra ne
    obtain ⟨lt,miss⟩ := mem_sdiff.mp h
    exact miss (mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩,lt⟩)
  exact ⟨sdiff_subset,sdiff_subset,fix false,fix true⟩
lemma fixed_size (p : Equiv.Perm (Fin n)) (r : Bool) :
    (fixedBand p r).card+(band p r 100).card=100 := by
  exact (card_sdiff_add_card_eq_card (show band p r 100 ⊆ range 100 from
    inter_subset_right)).trans (card_range _)
end RookProof.Edges
namespace RookProof.Mover
open Finset OMA.S_oeis_a320574
variable {n m H r c u i j : ℕ} {p : Equiv.Perm (Fin n)}
def hit (g d : ℕ) : ℕ :=
  if 0 < d ∧ d ≤ g ∧ ∀ a ∈ Ico 1 g, ∀ b ∈ Ico 1 g, a^2 + b^2 ≠ g^2 + d^2
  then 1 else 0
def W (x u d : ℕ) : ℕ := hit (u-x) d
def O (x : ℕ) : ℕ := (40+x)*(40+x+1)
def radius (u : ℕ) : ℕ := min 7999 (u+39)
def deficit (H r c i j u d : ℕ) : ℕ :=
  2*c + r*(W i u d + W j u d) - 2*∑ x ∈ range H, W x u d
def pref (H r c i j u k : ℕ) : ℕ :=
  ∑ d ∈ range k, deficit H r c i j u (d+1)
def B (H r c i j u : ℕ) : ℕ :=
  let P := pref H r c i j u
  let R := radius u
  2*c + max (P (H+40) + P R) (P (R/2) + P (R-(H+40)))
def anchors (n : ℕ) : Finset (Fin n) :=
  univ.filter fun t => n-40 ≤ t.val
def Y (p : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  ∑ t ∈ anchors n, ∑ y ∈ moving p, W x t.val (rankRadius p t y)
theorem anchors_image (n : ℕ) :
    (anchors n).image Fin.val = Ico (n-40) n := by
  ext k
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_Ico.mpr ⟨(mem_filter.mp ht).2,t.isLt⟩
  · intro h
    obtain ⟨a,b⟩ := mem_Ico.mp h
    exact mem_image.mpr ⟨⟨k,b⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
theorem anchors_card (lo : 40 ≤ n) : (anchors n).card = 40 := by
  rw [← card_image_of_injective _ Fin.val_injective, anchors_image, Nat.card_Ico]
  omega
theorem within_share (x t : Fin n) (d : ℕ) (ht : t ∈ anchors n) :
    (W x.val t.val d : ℤ) ≤ rankShare 1 (rankLate (anchors n)) x t d := by
  rw [rank_late_share]
  unfold W hit
  split
  next h =>
    obtain ⟨hd,le,least⟩ := h
    have e : (t,d) ∈ rankLate (anchors n) x := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ht, mem_Ico.mpr ⟨hd, by omega⟩⟩,
        (show x < t by omega),le,?_⟩
      intro a ha b hb eq
      have leg : rankNorm x t d = ((t.val-x.val : ℕ) : ℤ)^2 + (d : ℤ)^2 := by
        rw [rankNorm,Nat.cast_sub (show x.val ≤ t.val by omega)]
        ring
      rw [leg] at eq
      have he : a^2+b^2 = (t.val-x.val)^2 + d^2 := by exact_mod_cast eq
      by_contra! bad
      exact least a (mem_Ico.mpr ⟨(mem_Ico.mp ha).1,bad.1⟩)
        b (mem_Ico.mpr ⟨(mem_Ico.mp hb).1,bad.2⟩) he
    rw [if_pos e]
    norm_num
  next => split <;> norm_num
theorem row (lo : 1800 ≤ n) (hp : p⁻¹ = p) (best : p ∈ opt n)
    {x : ℕ} (h : x ∈ Edges.band p false 22) :
    Y p x ≤ O x + (3*((moving p).card-2)+40) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp h).1
  have lt : a.val < 22 := mem_range.mp (mem_inter.mp h).2
  have hm : ∀ y ∈ moving p, p y ≠ y := fun _ hy => (mem_filter.mp hy).2
  have pm : p a ∈ moving p := mem_filter.mpr ⟨mem_univ _,p.injective.ne (hm a ha)⟩
  have out : a ∉ anchors n := by
    intro h'
    have := (mem_filter.mp h').2
    omega
  have wide (t : Fin n) (ht : t ∈ anchors n) : n ≤ 40+a.val+(t.val-a.val) := by
    have := (mem_filter.mp ht).2
    omega
  have upper := rank_share_row (d := fun y => 40+y.val) (E := rankLate (anchors n))
    hp best hm ha pm out (by norm_num : (0 : ℤ) ≤ 1) (rank_late_admissible wide)
  have cost : (Y p a.val : ℤ) ≤ ∑ t ∈ anchors n, ∑ y ∈ moving p,
      rankShare 1 (rankLate (anchors n)) a t (rankRadius p t y) := by
    unfold Y
    push_cast
    exact sum_le_sum fun t ht => sum_le_sum fun y _ => within_share a t _ ht
  have val : rankAllowance (fun y : Fin n => 40 + y.val) 1 a = (O a.val : ℤ) := by
    simp [rankAllowance,O]
  unfold rankRow at upper
  rw [val,anchors_card (by omega : 40 ≤ n)] at upper
  dsimp only at upper
  change Y p a.val ≤ O a.val + _
  omega
theorem deficit_zero (H r c i j u : ℕ) : deficit H r c i j u 0 = 2*c := by
  simp [deficit,W,hit]
theorem pref_mono {s t : ℕ} (hs : s ≤ t) :
    pref H r c i j u s ≤ pref H r c i j u t :=
  sum_le_sum_of_subset (range_mono hs)
theorem radial {k : ℕ} (hk : k ≤ radius u) :
    (∑ y ∈ range (radius u+1), deficit H r c i j u (Nat.dist k y)) ≤ B H r c i j u := by
  have e : (∑ y ∈ range (radius u+1), deficit H r c i j u (Nat.dist k y)) =
      pref H r c i j u k + (pref H r c i j u (radius u-k) + 2*c) := by
    have he := rank_radial_sum (fun d => (deficit H r c i j u d : ℤ)) hk
    rw [deficit_zero] at he
    unfold pref
    exact_mod_cast he
  let P := pref H r c i j u
  let R := radius u
  have bound (b : ℕ) (hb : b ≤ R/2) : P b + P (R-b) ≤
      max (P (H+40)+P R) (P (R/2)+P (R-(H+40))) := by
    by_cases h : b ≤ H+40
    · exact le_trans (Nat.add_le_add (pref_mono h) (pref_mono (Nat.sub_le _ _)))
        (le_max_left _ _)
    · exact le_trans (Nat.add_le_add (pref_mono hb) (pref_mono (by omega : R-b ≤ R-(H+40))))
        (le_max_right _ _)
  rw [e]
  change P k + (P (R-k) + 2*c) ≤ 2*c +
    max (P (H+40)+P R) (P (R/2)+P (R-(H+40)))
  change k ≤ R at hk
  by_cases h : k ≤ R/2
  · have := bound k h
    omega
  · have t := bound (R-k) (by omega)
    rw [show R-(R-k)=k by omega] at t
    omega
theorem anchor_cost (p : Equiv.Perm (Fin n)) {t : Fin n} (wide : n ≤ radius t.val + 1)
    (H r c i j : ℕ) :
    2*c*(moving p).card + r*((∑ y ∈ moving p, W i t.val (rankRadius p t y)) +
                              ∑ y ∈ moving p, W j t.val (rankRadius p t y)) ≤
      2*(∑ x ∈ range H, ∑ y ∈ moving p, W x t.val (rankRadius p t y)) + B H r c i j t.val := by
  let f := fun x y => W x t.val (rankRadius p t y)
  let D := fun y => deficit H r c i j t.val (Nat.dist (p t).val y)
  have charge : (∑ y ∈ moving p, D y.val) ≤ B H r c i j t.val := by
    have sub : (moving p).image Fin.val ⊆ range (radius t.val+1) := by
      intro v hv
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (by omega)
    rw [← sum_image Fin.val_injective.injOn]
    exact (sum_le_sum_of_subset sub).trans (radial (by omega : (p t).val ≤ radius t.val))
  calc
    _ = ∑ y ∈ moving p, (2*c + r*(f i y+f j y)) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm (moving p).card,
        ← mul_sum, sum_add_distrib]
    _ ≤ ∑ y ∈ moving p, (2*(∑ x ∈ range H, f x y) + D y.val) := by
      apply sum_le_sum
      intro y _
      change 2*c+r*(f i y+f j y) ≤ 2*(∑ x ∈ range H, f x y) +
        (2*c+r*(f i y+f j y)-2*(∑ x ∈ range H, f x y))
      omega
    _ = 2*(∑ x ∈ range H, ∑ y ∈ moving p, f x y) + ∑ y ∈ moving p, D y.val := by
      rw [sum_add_distrib, ← mul_sum, sum_comm]
    _ ≤ _ := Nat.add_le_add_left charge _
theorem aggregate (p : Equiv.Perm (Fin n)) (lo : 1800 ≤ n) (hi : n ≤ 8000)
    (H r c i j : ℕ) :
    40*(2*c*(moving p).card) + r*(Y p i+Y p j) ≤
      2*(∑ x ∈ range H, Y p x) + ∑ u ∈ Ico (n-40) n, B H r c i j u := by
  have per (t : Fin n) (ht : t ∈ anchors n) := anchor_cost p (t := t)
    (by have := (mem_filter.mp ht).2; unfold radius; omega) H r c i j
  have all := sum_le_sum per
  rw [sum_add_distrib, sum_const, smul_eq_mul, anchors_card (by omega : 40 ≤ n),
    ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum] at all
  rw [← anchors_image, sum_image Fin.val_injective.injOn]
  unfold Y
  simpa only [sum_comm (s := anchors n) (t := range H)] using all
theorem no_four {X : Finset ℕ} {F : ℕ → ℕ} {D : ℕ}
    (sub : X ⊆ range 22) (size : X.card = 18)
    (upper : ∀ x ∈ X, F x ≤ O x + D)
    (pairs : ∀ i < 22, ∀ j < i,
      2*(∑ x ∈ range 22, O x) + 36*D + 4*(F i+F j) <
      2*(∑ x ∈ range 22, F x) + 4*(O i+O j)) : False := by
  let U := range 22 \ X
  have cU : U.card = 4 := by
    rw [show U = range 22 \ X from rfl, card_sdiff_of_subset sub,card_range,size]
  have pair (P : Finset ℕ) (hP : P ⊆ U) (cp : P.card = 2) :
      2*(∑ x ∈ range 22, O x) + 36*D + 4*(∑ x ∈ P, F x) <
      2*(∑ x ∈ range 22, F x) + 4*(∑ x ∈ P, O x) := by
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp cp
    have hi := mem_range.mp (mem_sdiff.mp (hP (show i ∈ ({i,j} : Finset ℕ) by simp))).1
    have hj := mem_range.mp (mem_sdiff.mp (hP (show j ∈ ({i,j} : Finset ℕ) by simp))).1
    rw [sum_pair ne, sum_pair ne]
    rcases lt_or_gt_of_ne ne with lt | gt
    · have := pairs j hj i lt
      omega
    · exact pairs i hi j gt
  obtain ⟨P,hP,cp⟩ := exists_subset_card_eq (by omega : 2 ≤ U.card)
  have one := pair P hP cp
  have two := pair (U \ P) sdiff_subset (by rw [card_sdiff_of_subset hP,cU,cp])
  have up := sum_le_sum upper
  rw [sum_add_distrib, sum_const, smul_eq_mul, size] at up
  have e₁ : (∑ x ∈ U \ P, F x) + ∑ x ∈ P, F x = ∑ x ∈ U, F x := sum_sdiff hP
  have e₂ : (∑ x ∈ U \ P, O x) + ∑ x ∈ P, O x = ∑ x ∈ U, O x := sum_sdiff hP
  have e₃ : (∑ x ∈ U, F x) + ∑ x ∈ X, F x = ∑ x ∈ range 22, F x := sum_sdiff sub
  have e₄ : (∑ x ∈ U, O x) + ∑ x ∈ X, O x = ∑ x ∈ range 22, O x := sum_sdiff sub
  omega
def back (p : Equiv.Perm (Fin n)) := Fin.revPerm * p * Fin.revPerm
theorem back_mem (p : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ moving (back p) ↔ i.rev ∈ moving p := by
  simp only [moving,mem_filter,mem_univ,true_and,back,Equiv.Perm.mul_apply,Fin.revPerm_apply]
  constructor
  · intro h e
    exact h (by rw [e,Fin.rev_rev])
  · intro h e
    exact h (by simpa only [Fin.rev_rev] using congrArg Fin.rev e)
theorem back_size (p : Equiv.Perm (Fin n)) : (moving p).card ≤ (moving (back p)).card := by
  refine card_le_card_of_injOn Fin.rev ?_ (Fin.revPerm.injective.injOn)
  intro i hi
  change i.rev ∈ moving (back p)
  rwa [back_mem, Fin.rev_rev]
theorem back_band (p : Equiv.Perm (Fin n)) (k : ℕ) :
    Edges.band (back p) false k = Edges.band p true k := by
  unfold Edges.band
  have e : (moving (back p)).image (Edges.depth false) = (moving p).image (Edges.depth true) := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨i.rev, (back_mem _ _).mp hi, ?_⟩
      simp only [Edges.depth,Fin.val_rev, Bool.false_eq_true, ↓reduceIte]
      omega
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨i.rev, by rwa [back_mem, Fin.rev_rev], ?_⟩
      simp only [Edges.depth,Fin.val_rev, Bool.false_eq_true, ↓reduceIte]
      omega
  rw [e]
end RookProof.Mover
namespace RookProof.Mover
open Finset OMA.S_oeis_a320574
variable {n m : ℕ} {p : Equiv.Perm (Fin n)}
def single22 (n m : ℕ) : Prop :=
  ∀ i < 22,
    (∑ u ∈ Ico (n-40) n, B 22 4 4 i i u) + 2*(∑ x ∈ range 22, O x) +
      36*(3*(m-2)+40) < 320*m + 8*O i
theorem single_deficit (H i u d : ℕ) :
    deficit H 4 4 i i u d =
      let A := ∑ x ∈ range H, W x u d
      2*((4-A) + W i u d * ((8-A) - (4-A))) := by
  have bit : W i u d = 0 ∨ W i u d = 1 := by
    unfold W hit
    split <;> simp
  unfold deficit
  dsimp only
  rcases bit with h | h
  · rw [h,zero_mul]
    omega
  · rw [h,one_mul]
    omega
theorem leftSingle22 (lo : 1800 ≤ n) (hi : n ≤ 8000) (hp : p⁻¹=p) (best : p ∈ opt n)
    (mass : m ≤ (moving p).card) (h : single22 n m) :
    (Edges.band p false 22).card ≤ 17 := by
  by_contra hn
  obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (by omega : 18 ≤ (Edges.band p false 22).card)
  refine no_four (hX.trans inter_subset_right) cX
    (fun _ hx => row lo hp best (hX hx)) ?_
  intro i hi' j hj
  have num₁ := h i hi'
  have num₂ := h j (hj.trans hi')
  have sum₁ := aggregate p lo hi 22 4 4 i i
  have sum₂ := aggregate p lo hi 22 4 4 j j
  omega
theorem excludeSingle22 (lo : 1800 ≤ n) (hi : n ≤ 8000) (hp : p⁻¹=p) (best : p ∈ opt n)
    (mass : m ≤ (moving p).card) (h : single22 n m) (side : Bool) :
    (Edges.band p side 22).card ≤ 17 := by
  cases side
  · exact leftSingle22 lo hi hp best mass h
  · rw [← back_band]
    have inv : (back p)⁻¹ = back p := by
      simp only [back,mul_inv_rev,A320574Direct.r_inv,hp,mul_assoc]
    exact leftSingle22 lo hi inv (A320574Direct.right_opt (A320574Direct.left_opt best))
      (mass.trans (back_size p)) h
end RookProof.Mover
namespace RookProof.PackedCap
open Finset
def cap (w m t X : ℕ) : ℕ :=
  let W := Nat.shiftLeft 1 w
  let H := Nat.shiftLeft 1 (Nat.sub w 1)
  let O := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w m)) 1) (Nat.sub W 1)
  let Z := Nat.add X (Nat.mul (Nat.sub H t) O)
  let top := Nat.land Z (Nat.mul H O)
  let mask := Nat.sub top (Nat.shiftRight top (Nat.sub w 1))
  let extra := Nat.land Z mask
  Nat.mod (Nat.sub X extra) (Nat.sub W 1)
def pack (w m : ℕ) (f : ℕ → ℕ) := ∑ q ∈ range m, f q * (2^w)^q
variable {w m t X : ℕ} {f g : ℕ → ℕ}
theorem pack_lt (hf : ∀ q < m, f q < 2^w) : pack w m f < (2^w)^m := by
  unfold pack
  induction m with
  | zero => simp
  | succ m ih =>
    have old := ih (fun q hq => hf q (by omega))
    have step := Nat.mul_le_mul_right ((2^w)^m) (show f m + 1 ≤ 2^w from hf m (by omega))
    rw [sum_range_succ,pow_succ]
    linarith only [old,step]
theorem pack_and (hf : ∀ q < m, f q < 2^w) (hg : ∀ q < m, g q < 2^w) :
    pack w m f &&& pack w m g = pack w m (fun q => f q &&& g q) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have oldf := fun (q : ℕ) (hq : q < m) => hf q (by omega)
    have oldg := fun (q : ℕ) (hq : q < m) => hg q (by omega)
    have split (u : ℕ → ℕ) (hu : ∀ q < m, u q < 2^w) :
        pack w (m+1) u % 2^(w*m) = pack w m u ∧ pack w (m+1) u >>> (w*m) = u m := by
      have sm := pack_lt hu
      unfold pack at sm ⊢
      rw [Nat.shiftRight_eq_div_pow,pow_mul,sum_range_succ,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt sm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt sm,zero_add]
      exact ⟨rfl,rfl⟩
    have hi : (pack w (m+1) f &&& pack w (m+1) g) >>> (w*m) = f m &&& g m := by
      rw [←(split f oldf).2,←(split g oldg).2]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_shiftRight,Nat.testBit_and]
    rw [Nat.shiftRight_eq_div_pow] at hi
    rw [←Nat.mod_add_div' (pack w (m+1) f &&& pack w (m+1) g) (2^(w*m)),
      Nat.and_mod_two_pow,(split f oldf).1,(split g oldg).1,ih oldf oldg,hi,pow_mul]
    simp only [pack,sum_range_succ]
theorem pack_scale (w m c : ℕ) (u : ℕ → ℕ) :
    c * pack w m u = pack w m (fun q => c * u q) := by
  simp only [pack,mul_sum,mul_assoc]
theorem pack_add (w m : ℕ) (f g : ℕ → ℕ) :
    pack w m f + pack w m g = pack w m (fun q => f q + g q) := by
  simp only [pack,add_mul,sum_add_distrib]
theorem ones_eq (hw : 0 < w) (m : ℕ) :
    (2^(w*m) - 1) / (2^w - 1) = pack w m (fun _ => 1) := by
  have h : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  have e := geom_sum_mul_add (2^w - 1 : ℕ) m
  rw [Nat.sub_add_cancel h.le] at e
  simp only [pack,one_mul,pow_mul]
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [←e,Nat.add_sub_cancel]
theorem shifted {w : ℕ} (hw : 0 < w) (m : ℕ) :
    ((1 <<< (w*m))-1)/(2^w-1) = pack w m (fun _ => 1) := by
  rw [Nat.one_shiftLeft, ones_eq hw]
theorem pack_mod (hw : 0 < w) (m : ℕ) (f : ℕ → ℕ) :
    pack w m f % (2^w-1) = (∑ q ∈ range m, f q) % (2^w-1) := by
  have h : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  have e : 1 ≡ 2^w [MOD 2^w-1] := Nat.modEq_of_dvd' h.le (dvd_refl _)
  unfold pack
  apply Nat.ModEq.sum
  intro q _
  simpa only [one_pow,mul_one] using (e.symm.pow q).mul_left (f q)
theorem excess (hw : 0 < w) (hf : ∀ q < m, f q < 2^(w-1)) (ht : t ≤ 2^(w-1)) :
    let H := 2^(w-1)
    let O := pack w m (fun _ => 1)
    let Z := pack w m f + (H-t)*O
    let top := Z &&& (H*O)
    Z &&& (top - (top >>> (w-1))) = pack w m (fun q => f q - t) := by
  let H := 2^(w-1)
  have pos : 0 < H := by unfold H; positivity
  have width : 2^w = H*2 := by rw [←pow_succ,Nat.sub_add_cancel hw]
  let z (q : ℕ) := f q + (H-t)
  let bit (q : ℕ) := ((z q).testBit (w-1)).toNat
  have small : ∀ q < m, z q < 2^w := by
    intro q hq
    have e : f q < H := hf q hq
    unfold z
    omega
  have high : pack w m z &&& pack w m (fun _ => H) = H * pack w m bit := by
    rw [pack_and small (by intro _ _; omega),pack_scale]
    apply sum_congr rfl
    intro q _
    dsimp only [bit,H]
    rw [Nat.and_two_pow,mul_comm _ (2^(w-1))]
  have mask : H * pack w m bit - ((H * pack w m bit) >>> (w-1)) = (H-1) * pack w m bit := by
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ pos,Nat.sub_mul,one_mul]
  have low : ∀ q < m, (H-1) * bit q < 2^w := by
    intro q _
    have e : bit q ≤ 1 := by unfold bit; cases (z q).testBit (w-1) <;> decide
    exact (Nat.mul_le_mul_left _ e).trans_lt (by rw [mul_one]; omega)
  dsimp only
  rw [pack_scale _ _ (_-t),pack_scale _ _ (2^(w-1))]
  simp only [mul_one]
  change pack w m f + pack w m (fun _ => H-t) &&& _ = _
  rw [pack_add,high,mask,pack_scale,pack_and small low]
  apply sum_congr rfl
  intro q hq
  have e : f q < H := hf q (mem_range.mp hq)
  have bound : z q < H*2 := (small q (mem_range.mp hq)).trans_eq width
  dsimp only
  by_cases h : f q < t
  · have off : bit q = 0 := by
      have lt : z q < H := by unfold z; change t ≤ H at ht; omega
      unfold bit
      rw [Nat.testBit_eq_false_of_lt lt]
      rfl
    simp [off,Nat.sub_eq_zero_of_le h.le]
  · have le : H ≤ z q := by unfold z; change t ≤ H at ht; omega
    have on : bit q = 1 := by
      have div : z q / H = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      unfold bit
      rw [Nat.testBit_eq_decide_div_mod_eq,div]
      rfl
    rw [on,mul_one,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_sub_mod le,
      Nat.mod_eq_of_lt (by omega : z q - H < H)]
    unfold z
    change t ≤ H at ht
    rw [show f q + (H - t) - H = f q - t by omega]
theorem cap_eq (hw : 0 < w) (hf : ∀ q < m, f q < 2^(w-1)) (ht : t ≤ 2^(w-1))
    (hX : X = ∑ q ∈ range m, f q * (2^w)^q) :
    cap w m t X = (∑ q ∈ range m, min (f q) t) % (2^w-1) := by
  change X = pack w m f at hX
  subst X
  change
    (let W := 1 <<< w
     let H := 1 <<< (w-1)
     let O := ((1 <<< (w*m))-1)/(W-1)
     let Z := pack w m f + (H-t)*O
     let top := Z &&& (H*O)
     (pack w m f - (Z &&& (top - (top >>> (w-1))))) % (W-1)) = _
  simp only [Nat.shiftLeft_eq,one_mul,ones_eq hw]
  have e := excess hw hf ht
  dsimp only at e
  rw [e,←pack_mod hw m (fun q => min (f q) t)]
  congr 1
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  apply sum_congr rfl
  intro q _
  dsimp only
  rw [show min (f q) t + (f q - t) = f q by omega]
end RookProof.PackedCap
namespace RookProof.Rim
open OMA.S_oeis_a320574 Finset Edges
variable {n m u x y z a b k l K L : ℕ} {p : Equiv.Perm (Fin n)}
  {F G D J R : Finset ℕ}
theorem combine (left : 4096*((x+34)*a) ≤ 4096*(5050+17*a)+(x+34)*u)
    (right : 4096*((y+34)*b) ≤ 4096*(5050+17*b)+(y+34)*u)
    (many : 2*m ≤ a+b+2) (balance : 289 ≤ x*y)
    (strict : 4096*5050 + 51*u < 4096*34*(m-1)) : False := by
  let r := x+17
  let s := y+17
  let C := 4096*5050 + 17*u
  have bl : 17*(r+s) ≤ r*s := by unfold r s; nlinarith only [balance]
  have le : 4096*r*a ≤ C + r*u := by unfold r C; nlinarith only [left]
  have ri : 4096*s*b ≤ C + s*u := by unfold s C; nlinarith only [right]
  have gross : 4096*(r*s)*(a+b) ≤ (r+s)*C + 2*(r*s)*u := by
    nlinarith only [Nat.mul_le_mul_left s le, Nat.mul_le_mul_left r ri]
  have q : 2*(m-1) ≤ a+b := by omega
  have fin : 4096*34*(m-1)*(r*s) ≤ (C+34*u)*(r*s) := by
    nlinarith only [gross, Nat.mul_le_mul_left (4096*(r*s)) q, Nat.mul_le_mul_right C bl]
  have st : C+34*u < 4096*34*(m-1) := by unfold C; omega
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right st (by unfold r s; positivity))) fin
noncomputable def penalty (miss : ℕ → Finset ℕ) (R : Finset ℕ) (i : ℕ) :=
  ∑ d ∈ R, if i ∈ miss d then price 14 (miss d).card else 0
theorem bill_le {miss : ℕ → Finset ℕ} (inc : D ⊆ R) (sub : J ⊆ range 100)
    (cap : ∀ i ∈ range 100, penalty miss R i ≤ u) :
    4096 * unpaid miss D J ≤ 4096*14*D.card + J.card*u := by
  let w := fun d i => if i ∈ miss d then price 14 (miss d).card else 0
  have per (d : ℕ) :
      4096*(J ∩ miss d).card ≤ 4096*14 + ∑ i ∈ J, w d i := by
    simp only [w, ← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
    exact deficit (card_le_card inter_subset_right) 14
  have total : ∑ d ∈ D, ∑ i ∈ J, w d i ≤ J.card*u := by
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => le_trans (sum_le_sum_of_subset inc) (cap i (sub hi))
  have all := sum_le_sum (s:=D) fun d _ => per d
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm D.card] at all
  exact all.trans (Nat.add_le_add_left total _)
theorem counted {i : Fin n} (hn : 1300 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n)
    (h : D ⊆ lengths n) (j : J ⊆ range 100) (r : realised p i D J)
    (cap : ∀ e ∈ range 100, penalty (misses n) (lengths n) e ≤ u) :
    4096*(J.card*D.card) ≤ 4096*(5050+17*D.card)+J.card*u := by
  have old := colors_old hn hp (fixed_seat p) h j
  have fresh := colors_new hp best r
  have sum := colors_count hn h j
  have both := card_sdiff_add_card_inter (colors n D J) (marks p)
  have fee := bill_le h j cap
  rw [Nat.mul_comm J.card D.card]
  omega
lemma take_fixed {z : ℕ} (inside : G ⊆ range 100)
    (sz : G.card+z=100) (enough : x+z+K = 100) :
    ∃ J ⊆ range 100, J.card=K ∧ ∀ u ∈ J, ∃ t ∈ G, x+t=u := by
  have cnt := low_count inside (show 100-x ≤ 100 by omega)
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq (show K ≤ (G ∩ range (100-x)).card by omega)
  refine ⟨S.image (x+·),?_,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have := mem_range.mp (mem_inter.mp (sub ht)).2
    exact mem_range.mpr (by omega)
  · exact (card_image_of_injective S (fun _ _ h => Nat.add_left_cancel h)).trans c
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    exact ⟨t,(mem_inter.mp (sub ht)).1,rfl⟩
theorem charged {r : Bool} {a : Fin n} {z : ℕ} {S : Finset ℕ}
    (hn : 1300 ≤ n) (hp : p⁻¹=p) (hmax : p ∈ opt n)
    (inside : S ⊆ range 100) (sz : S.card+z=100) (enough : depth r a+z+K = 100)
    (keep : ∀ i : Fin n, depth (!r) i ∈ S → p i=i)
    (h : D ⊆ lengths n) (off : offsets p r a D)
    (cap : ∀ e ∈ range 100, penalty (misses n) (lengths n) e ≤ u) :
    4096*(K*D.card) ≤ 4096*(5050+17*D.card)+K*u := by
  obtain ⟨J,sub,c,fix⟩ := take_fixed inside sz enough
  rw [← c]
  refine counted (i:=a) hn hp hmax h sub ⟨off.1,?_⟩ cap
  intro d hd
  obtain ⟨y,hy,e⟩ := off.2 d hd
  have pos := (mem_Ico.mp (h hd)).1
  refine ⟨y,hy,?_,?_⟩
  · intro eq
    subst y
    omega
  · intro u hu
    obtain ⟨t,ht,eu⟩ := fix u hu
    have lt := mem_range.mp (inside ht)
    have ex : ∃ i : Fin n, depth (!r) i=t := by
      cases r
      · exact ⟨⟨n-1-t,by omega⟩,by simp [depth]; omega⟩
      · exact ⟨⟨t,by omega⟩,rfl⟩
    obtain ⟨i,ei⟩ := ex
    have fi := keep i (ei.symm ▸ ht)
    exact ⟨i,fi,probe_eq fi (ei.symm ▸ eu) e⟩
def balanced (a b l z : ℕ) := 289 ≤ (66-(a+z))*(66-(b+l))
def half (n : ℕ) := if n ≤ 2484 then (3*n+15)/16 else (n+5)/6
def margin (n : ℕ) :=
  ∃ u, (∀ e ∈ range 100, penalty (misses n) (lengths n) e ≤ u) ∧
      4096*5050 + 51*u < 4096*34*(half n-1)
theorem exclude {i j : Fin n}
    (hn : 1800 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n)
    (mass : n ≤ 3*(moving p).card) (strong : n ≤ 2484 → 3*n ≤ 8*(moving p).card)
    (price : margin n) (left : first p false i) (right : first p true j)
    (balance : balanced i.val (n-1-j.val) (band p false 100).card (band p true 100).card) :
    False := by
  have size : 2*half n ≤ (moving p).card := by
    have par := moving_card hp
    unfold half
    by_cases lt : n ≤ 2484
    · rw [if_pos lt]
      have hit := strong lt
      omega
    · rw [if_neg lt]
      omega
  obtain ⟨u,cap,strict⟩ := price
  obtain ⟨U,hU,L,mU,_⟩ := take_offsets (by omega) left
  obtain ⟨V,hV,B,mV,_⟩ := take_offsets (by omega) right
  have many : 2*half n ≤ U.card+V.card+2 := by
    have cv := covered p
    omega
  unfold balanced at balance
  have pos : i.val+(band p true 100).card < 66 := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad,zero_mul] at balance
    omega
  have oth : n-1-j.val+(band p false 100).card < 66 := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad,mul_zero] at balance
    omega
  have seat := fixed_seat p
  refine combine ?_ ?_ many balance strict
  · exact charged (r:=false) (a:=i) (by omega) hp best seat.2.1 (fixed_size p true)
      (by simp only [depth,Bool.false_eq_true,if_false]; omega) seat.2.2.2 hU L cap
  · exact charged (r:=true) (a:=j) (by omega) hp best seat.1 (fixed_size p false)
      (by simp only [depth,if_true]; omega) seat.2.2.1 hV B cap
theorem balance_line (L Z : ℕ) (hl : L ≤ 49) (hz : Z ≤ 58)
    (line : 8*L+17*Z ≤ 1225) : 289 ≤ (66-Z)*(66-L) := by
  have a : Z ≤ 66 := by omega
  have b : L ≤ 66 := by omega
  zify [a,b] at *
  nlinarith only [line,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hz)]
theorem balance_small (ord : a ≤ b) (hb : b ≤ 3)
    (hl : 2*(l+b)+15*b ≤ 99+5*a) (hz : 2*(z+a)+15*a ≤ 99+5*b) :
    balanced a b l z := by
  have left : l+b+7*b ≤ 49+3*a := by omega
  have right : z+a+7*a ≤ 49+3*b := by omega
  exact balance_line _ _ (by omega) (by omega) (by omega)
theorem balance_large (az : a+z ≤ 56) (bl : b+l ≤ 32) : balanced a b l z :=
  balance_line _ _ (by omega) (by omega) (by omega)
theorem balance_mixed (az : a+z ≤ 59) (bl : b+l ≤ 22) : balanced a b l z :=
  le_trans (by decide : 289 ≤ 7*44)
    (Nat.mul_le_mul (by omega : 7 ≤ 66-(a+z)) (by omega : 44 ≤ 66-(b+l)))
theorem flip (h : balanced b a z l) : balanced a b l z := by
  unfold balanced at *
  rwa [Nat.mul_comm]
end RookProof.Rim
namespace RookProof.Foot
open Finset RookProof.Edges
lemma square_mod_two (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;> rw [h] <;> norm_num
theorem near_ident {N u v A B : ℤ} (hn : 1799 ≤ N)
    (hu : 0 ≤ u) (hu' : u ≤ 27) (hv : u < v) (hv' : v ≤ 121) (hd : v-u ≤ 99)
    (ha : 0 ≤ A) (ha' : A ≤ N) (hb : 0 ≤ B) (hb' : B ≤ N)
    (eq : A^2+B^2 = (N-u)^2+(N-v)^2) :
    A = N-u ∨ B = N-u := by
  have parity (x y : ℤ) : (x^2+y^2)%2 = (x+y)%2 := by
    rw [Int.add_emod,square_mod_two,square_mod_two,←Int.add_emod]
  have par : (A+B)%2 = (N-u+(N-v))%2 := by rw [←parity,eq,parity]
  have lo : N ≤ A+B := by
    by_contra! h
    have h₁ := pow_le_pow_left₀ (show 0 ≤ A+B by omega) h.le 2
    have h₂ := pow_le_pow_left₀ (show 0 ≤ N-121 by omega) (show N-121 ≤ N-u by omega) 2
    have h₃ := pow_le_pow_left₀ (show 0 ≤ N-121 by omega) (show N-121 ≤ N-v by omega) 2
    linarith only [eq,h₁,h₂,h₃,mul_nonneg ha hb,
      mul_nonneg (show 0 ≤ N-484 by omega) (show 0 ≤ N by omega)]
  have sum : A+B=N-u+(N-v) := by
    by_contra ne
    rcases (show A+B ≤ N-u+(N-v)-2 ∨ N-u+(N-v)+2 ≤ A+B by omega) with h|h
    · have h₁ := pow_le_pow_left₀ (show 0 ≤ A+B-N by omega)
        (show A+B-N ≤ N-u-v-2 by omega) 2
      have h₂ := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
      have h₃ := mul_le_mul (show u+2 ≤ 29 by omega) (show v+2 ≤ 123 by omega)
        (show 0 ≤ v+2 by omega) (by norm_num : (0:ℤ) ≤ 29)
      linarith only [eq,h₁,h₂,h₃,hn]
    · have h₁ := pow_le_pow_left₀ (show 0 ≤ N-u+(N-v)+2 by omega) h 2
      have h₂ := pow_le_pow_left₀ (show 0 ≤ v-u by omega) hd 2
      linarith only [eq,h₁,h₂,hn,hu',hv',sq_nonneg (A-B)]
  have prod : (A-(N-u))*(B-(N-u))=0 := by
    linarith only [eq,congrArg (fun z : ℤ => z^2) sum,
      congrArg (fun z : ℤ => (N-u)*z) sum]
  simpa only [sub_eq_zero] using mul_eq_zero.mp prod
variable {n : ℕ} {p : Equiv.Perm (Fin n)} {r : Bool}
  {a b i y z : Fin n} {Y : Finset (Fin n)}
lemma depth_inj (r : Bool) : Function.Injective (depth r : Fin n → ℕ) := by
  intro i j e
  cases r <;> simp [depth] at e <;> omega
lemma leg_sq (r : Bool) (j k : Fin n) :
    ((j:ℤ)-k)^2 = ((n:ℤ)-1-((depth r j+depth (!r) k : ℕ):ℤ))^2 := by
  cases r <;> simp only [depth,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true]
  · rw [show (j:ℤ)-k = -((n:ℤ)-1-((j.val+(n-1-k.val) : ℕ):ℤ)) by omega]
    ring
  · rw [show (j:ℤ)-k = (n:ℤ)-1-((n-1-j.val+k.val : ℕ):ℤ) by omega]
lemma probe_inj (hn : 1800 ≤ n) (hi : p i=i) (ht : depth (!r) i ≤ 22)
    (hy : depth r y < 100) (eq : probe p a y i = probe p a z i) : y=z := by
  unfold probe at eq
  rw [hi] at eq
  have e : ((y:ℤ)-z)*((y:ℤ)+z-2*i) = 0 := by linarith only [eq]
  have nz : (y:ℤ)+z-2*i ≠ 0 := by
    cases r <;> simp [depth] at hy ht <;> omega
  have := (mul_eq_zero.mp e).resolve_right nz
  omega
lemma oriented {u : ℕ} {j k : Fin n} (r : Bool)
    (e : |(j:ℤ)-k| = (n:ℤ)-1-u) :
    depth r j + depth (!r) k = u ∨ depth r k + depth (!r) j = u := by
  rw [abs_eq_max_neg] at e
  cases r <;> simp [depth] <;> omega
theorem witness (hn : 1800 ≤ n) (hp : p⁻¹=p) (hi : p i=i)
    (ht : depth (!r) i ≤ 22) (hu : depth r a + depth (!r) i ≤ 27)
    (hy : depth r a < depth r y ∧ depth r y < 100) (ho : probe p a y i ∈ marks p) :
    ∃ j k : Fin n, depth r j + depth (!r) k = depth r a + depth (!r) i ∧
      len p j k = probe p a y i := by
  obtain ⟨j,k,_,e⟩ := mem_marks.mp ho
  have bound (v w : Fin n) : |(v:ℤ)-w| ≤ (n:ℤ)-1 := abs_le.mpr ⟨by omega,by omega⟩
  have pick := near_ident (N:=(n:ℤ)-1) (u:=((depth r a+depth (!r) i : ℕ):ℤ))
      (v:=((depth r y+depth (!r) i : ℕ):ℤ)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (abs_nonneg _) (bound j k)
      (abs_nonneg _) (bound (p j) (p k)) (by
        rw [sq_abs,sq_abs]
        refine e.trans ?_
        rw [probe,hi,leg_sq r a i,leg_sq r y i])
  rcases pick with f|f
  · rcases oriented r f with g|g
    · exact ⟨j,k,g,e⟩
    · exact ⟨k,j,g,(len_comm _ _ _).trans e⟩
  · have e' := ((diagonal hp).same j k).trans e
    rcases oriented r f with g|g
    · exact ⟨p j,p k,g,e'⟩
    · exact ⟨p k,p j,g,(len_comm _ _ _).trans e'⟩
theorem count_at (hn : 1800 ≤ n) (hp : p⁻¹=p) (hi : p i=i)
    (ht : depth (!r) i ≤ 22) (hu : depth r a + depth (!r) i ≤ 27)
    (hy : ∀ y ∈ Y, depth r a < depth r y ∧ depth r y < 100)
    (ho : ∀ y ∈ Y, probe p a y i ∈ marks p)
    (S : Finset ℕ) (sel : ∀ y ∈ Y, ∀ j k : Fin n,
      depth r j + depth (!r) k = depth r a + depth (!r) i →
      len p j k = probe p a y i → depth r j ∈ S) :
    Y.card ≤ S.card := by
  classical
  have pairs (y : Fin n) (m : y ∈ Y) := witness hn hp hi ht hu (hy y m) (ho y m)
  let _ : Nonempty (Fin n) := ⟨a⟩
  choose! j k spec using pairs
  apply card_le_card_of_injOn (fun y => depth r (j y))
  · intro y m
    exact sel y m (j y) (k y) (spec y m).1 (spec y m).2
  · intro y m z l eq
    change depth r (j y) = depth r (j z) at eq
    have ej := depth_inj r eq
    have ek : k y = k z := by
      apply depth_inj (!r)
      have s := (spec y m).1
      have t := (spec z l).1
      omega
    apply probe_inj hn hi ht (hy y m).2 (a:=a)
    rw [←(spec y m).2,←(spec z l).2,ej,ek]
theorem any_bound (hn : 1800 ≤ n) (hp : p⁻¹=p) (hi : p i=i)
    (ht : depth (!r) i ≤ 22) (hu : depth r a + depth (!r) i ≤ 27)
    (hy : ∀ y ∈ Y, depth r a < depth r y ∧ depth r y < 100)
    (ho : ∀ y ∈ Y, probe p a y i ∈ marks p) :
    Y.card ≤ depth r a + depth (!r) i + 1 := by
  refine (count_at hn hp hi ht hu hy ho (range (depth r a+depth (!r) i+1)) ?_).trans
    (card_range _).le
  intro y _ j k sum _
  exact mem_range.mpr (by omega)
theorem free_bound (hn : 1800 ≤ n) (hp : p⁻¹=p) (hi : p i=i)
    (ht : depth (!r) i ≤ 22) (hu : depth r a + depth (!r) i ≤ 27)
    (hy : ∀ y ∈ Y, depth r a < depth r y ∧ depth r y < 100)
    (ho : ∀ y ∈ Y, probe p a y i ∈ marks p) (free : ∀ y ∈ Y, p a ≠ y) :
    Y.card ≤ depth r a + depth (!r) i := by
  have cut := count_at hn hp hi ht hu hy ho
      ((range (depth r a+depth (!r) i+1)).erase (depth r a))
  have ha : depth r a ∈ range (depth r a+depth (!r) i+1) := mem_range.mpr (by omega)
  rw [card_erase_of_mem ha,card_range,Nat.add_sub_cancel] at cut
  apply cut
  intro y m j k sum eq
  refine mem_erase.mpr ⟨?_,mem_range.mpr (by omega)⟩
  intro same
  have ej := depth_inj r same
  have ek : k=i := depth_inj (!r) (by omega)
  rw [ej,ek] at eq
  exact free y m (probe_inj hn hi ht (hy y m).2 (a:=a) (z:=p a) eq.symm).symm
theorem end_bound (hn : 1800 ≤ n) (hp : p⁻¹=p) (hi : p i=i)
    (ht : depth (!r) i ≤ 22) (hu : depth r a + depth (!r) i ≤ 27)
    (hy : ∀ y ∈ Y, depth r a < depth r y ∧ depth r y < 100)
    (ho : ∀ y ∈ Y, probe p a y i ∈ marks p)
    (ha : first p r a) (hb : first p (!r) b) (short : depth (!r) i < depth (!r) b) :
    Y.card ≤ (depth (!r) i + 1) + (depth r a + depth (!r) i + 1 - depth (!r) b) := by
  let A := Icc (depth r a) (depth r a + depth (!r) i)
  let B := range (depth r a + depth (!r) i + 1 - depth (!r) b)
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro e he hf
    have := (mem_Icc.mp he).1
    have := mem_range.mp hf
    omega
  refine (count_at hn hp hi ht hu hy ho (A ∪ B) ?_).trans ?_
  · intro y m j k sum eq
    by_cases mj : p j ≠ j
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨ha.2 _ mj,by omega⟩))
    by_cases mk : p k ≠ k
    · have := hb.2 _ mk
      exact mem_union.mpr (Or.inr (mem_range.mpr (by omega)))
    have other : len p j k = probe p a a i := by
      rw [len,not_not.mp mj,not_not.mp mk,probe,hi,leg_sq r j k,sum,leg_sq r a i]
    have ey : y=a := probe_inj hn hi ht (hy y m).2 (a:=a) (eq.symm.trans other)
    exact False.elim ((hy y m).1.ne (congrArg (depth r) ey.symm))
  · rw [card_union_of_disjoint disj]
    unfold A B
    rw [Nat.card_Icc,card_range]
    omega
end RookProof.Foot
namespace RookProof.Start
open OMA.S_oeis_a320574 Finset Edges
variable {n G d e s t : ℕ} {p : Equiv.Perm (Fin n)}
  {r : Bool} {a b : Fin n}
open scoped Classical in
noncomputable def hits (G d : ℕ) : Finset ℕ :=
  (range 12).filter fun t => ranked (G+1) d t
noncomputable def bad (G : ℕ) : Finset ℕ :=
  (Icc 1 (G-12)).filter fun d => (hits G d).card ≤ 3
def bound (n : ℕ) : Prop :=
  ∀ G : ℕ, 2*n ≤ 3*(G+1) → G < n →
    (bad G).card + 157 < (max 1800 (G+1)+2)/3
lemma hit_iff : t ∈ hits G d ↔ t < 12 ∧ ranked (G+1) d t := by
  simp only [hits, mem_filter, mem_range]
lemma recover_le (hd : d ∈ Icc 1 (G-12)) (ht : t < 12) (hs : s ∈ hits G e)
    (eq : label (G+1) d t = label (G+1) e s) : t ≤ s := by
  obtain ⟨_,rk⟩ := hit_iff.mp hs
  obtain ⟨pd,ud⟩ := mem_Icc.mp hd
  let x : ℤ := ((G+1 : ℕ) : ℤ) - 1 - t
  have pos : 0 < x - d := by dsimp [x]; omega
  have xp : 0 < x := by omega
  have h := rk x (x-d) xp.ne' pos.ne' eq
  rw [abs_of_pos xp,abs_of_pos pos] at h
  dsimp [x] at h
  omega
lemma recover_hit (hd : d ∈ Icc 1 (G-12)) (he : e ∈ Icc 1 (G-12))
    (ht : t ∈ hits G d) (hs : s ∈ hits G e)
    (eq : label (G+1) d t = label (G+1) e s) : t=s ∧ d=e := by
  have lt := (hit_iff.mp ht).1
  have ls := (hit_iff.mp hs).1
  have ts := Nat.le_antisymm (recover_le hd lt hs eq) (recover_le he ls ht eq.symm)
  subst s
  obtain ⟨pd,ud⟩ := mem_Icc.mp hd
  obtain ⟨pe,ue⟩ := mem_Icc.mp he
  unfold label at eq
  have pos : 0 < 2*((((G+1 : ℕ) : ℤ)-1-t))-d-e := by omega
  have h : ((d:ℤ)-e)*(2*((((G+1 : ℕ) : ℤ)-1-t))-d-e)=0 := by
    linarith only [eq]
  exact ⟨rfl, by have := (mul_eq_zero.mp h).resolve_right pos.ne'; omega⟩
def triangle := ((range 12) ×ˢ range 12).filter fun q => q.1+q.2<12
def pool (p : Equiv.Perm (Fin n)) (A : ℕ) :=
  triangle.image (fun q => paintDepth p (A+q.1,q.2)) ∪
  triangle.image (fun q => paintDepth p (q.1,A+q.2))
lemma pool_size (p : Equiv.Perm (Fin n)) (A : ℕ) : (pool p A).card ≤ 156 := by
  have c : triangle.card = 78 := by decide +kernel
  unfold pool
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by rw [c]))
lemma ordered_depths (left : first p r a) (right : first p (!r) b)
    (order : depth r a ≤ depth (!r) b)
    (i : Fin n) (hi : p i ≠ i) :
    depth r a ≤ i.val ∧ depth r a ≤ n-1-i.val := by
  have one := left.2 i hi
  have two := order.trans (right.2 i hi)
  cases r
  · exact ⟨one,two⟩
  · exact ⟨two,one⟩
lemma orient_hit (hp : p⁻¹=p) (hd : d ∈ Icc 1 (G-12)) (ht : t ∈ hits G d)
    (old : label (G+1) d t ∈ marks p) :
    ∃ i j : Fin n, i<j ∧ G+i.val ≤ t+j.val ∧
      (p i ≠ i ∨ p j ≠ j) ∧ len p i j = label (G+1) d t := by
  obtain ⟨i,j,ne,eq⟩ := mem_marks.mp old
  have ne' := p.injective.ne ne
  obtain ⟨lt,rk⟩ := hit_iff.mp ht
  obtain ⟨pd,ud⟩ := mem_Icc.mp hd
  have h := rk ((i:ℤ)-j) ((p i:ℤ)-p j) (by omega) (by omega) eq
  have flip : ∀ a b : Fin n, len p a b = label (G+1) d t →
      ((G+1 : ℕ):ℤ)-1-t ≤ |(a:ℤ)-b| →
      ∃ i j : Fin n, i<j ∧ G+i.val ≤ t+j.val ∧ len p i j = label (G+1) d t := by
    intro a b hab ab
    rcases le_total a b with l|l
    · rw [abs_of_nonpos (show (a:ℤ)-b ≤ 0 by omega)] at ab
      exact ⟨a,b,by omega,by omega,hab⟩
    · rw [abs_of_nonneg (show 0 ≤ (a:ℤ)-b by omega)] at ab
      exact ⟨b,a,by omega,by omega,(len_comm _ _ _).trans hab⟩
  obtain ⟨a,b,ab,v,he⟩ := h.elim (flip i j eq)
    (flip (p i) (p j) (((diagonal hp).same _ _).trans eq))
  refine ⟨a,b,ab,v,?_,he⟩
  by_contra! fix
  unfold len label at he
  rw [fix.1,fix.2] at he
  have x : (((G+1 : ℕ):ℤ)-1-t-d)^2 < (((G+1 : ℕ):ℤ)-1-t)^2 :=
    pow_lt_pow_left₀ (by omega) (by omega) (by decide)
  have y : (((G+1 : ℕ):ℤ)-1-t)^2 ≤ ((b:ℤ)-a)^2 :=
    pow_le_pow_left₀ (by omega) (by omega) _
  linarith only [x,y,he]
lemma pool_mem (hp : p⁻¹ = p)
    (left : first p r a) (right : first p (!r) b)
    (order : depth r a ≤ depth (!r) b) (span : G=n-1-depth r a)
    (hd : d ∈ Icc 1 (G-12)) (ht : t ∈ hits G d)
    (old : label (G+1) d t ∈ marks p) :
    label (G+1) d t ∈ pool p (depth r a) := by
  obtain ⟨i,j,_,wide,mov,eq⟩ := orient_hit hp hd ht old
  have lt := (hit_iff.mp ht).1
  have sum : i.val + (n-1-j.val) ≤ depth r a + 11 := by omega
  have paint : paintDepth p (i.val,n-1-j.val) = label (G+1) d t := by
    have back : n-1-(n-1-j.val) = j.val := by omega
    simp only [paintDepth, back, dif_pos (And.intro i.isLt j.isLt)]
    exact eq
  have tri (x y : ℕ) (le : x+y ≤ 11) : (x,y) ∈ triangle := by
    simp only [triangle,mem_filter,mem_product,mem_range]
    omega
  rw [pool,mem_union]
  rcases mov with hi|hj
  · have low := (ordered_depths left right order i hi).1
    left
    refine mem_image.mpr ⟨(i.val-depth r a,n-1-j.val),tri _ _ (by omega),?_⟩
    change paintDepth p (depth r a+(i.val-depth r a),n-1-j.val) = _
    rw [Nat.add_sub_of_le low]
    exact paint
  · have low := (ordered_depths left right order j hj).2
    right
    refine mem_image.mpr ⟨(i.val,n-1-j.val-depth r a),tri _ _ (by omega),?_⟩
    change paintDepth p (i.val,depth r a+(n-1-j.val-depth r a)) = _
    rw [Nat.add_sub_of_le low]
    exact paint
lemma depth_inj (r : Bool) : Function.Injective (depth r : Fin n → ℕ) := by
  intro i j eq
  cases r <;> simp only [depth, Bool.false_eq_true, if_false, if_true] at eq <;> omega
lemma depth_sum (r : Bool) (i : Fin n) :
    depth r i + depth (!r) i = n-1 := by
  cases r <;> simp [depth] <;> omega
lemma opposite_anchor (lo : 1800 ≤ n) (right : first p (!r) b)
    (far : 12 ≤ depth (!r) b) (ht : t < 12) :
    ∃ i : Fin n, depth (!r) i=t ∧ p i=i := by
  have ex : ∃ i : Fin n, depth (!r) i=t := by
    cases r
    · exact ⟨⟨n-1-t,by omega⟩,by simp [depth]; omega⟩
    · exact ⟨⟨t,by omega⟩,rfl⟩
  obtain ⟨i,ei⟩ := ex
  refine ⟨i,ei,?_⟩
  by_contra mov
  have := right.2 i mov
  omega
lemma old_hit {y : Fin n} (lo : 1800 ≤ n)
    (hp : p⁻¹=p) (best : p ∈ opt n)
    (left : first p r a) (right : first p (!r) b)
    (far : 12 ≤ depth (!r) b) (span : G=n-1-depth r a)
    (hy : p y ≠ y) (hd : d ∈ Icc 1 (G-12))
    (off : depth r a+d=depth r y) (many : 4 ≤ (hits G d).card) :
    ∃ t ∈ hits G d, label (G+1) d t ∈ marks p := by
  let T := univ.filter fun i => p i=i
  have ha : a ∉ T := fun h => left.1 (mem_filter.mp h).2
  have hb : p y ∉ T := fun h => hy (p.injective (mem_filter.mp h).2)
  have pd := (mem_Icc.mp hd).1
  have ne : a≠y := by
    intro e
    subst y
    omega
  have few := diagonal_probe hp best left.1 hy ne T ha hb
  by_contra! allNew
  have sub : (hits G d).image (label (G+1) d) ⊆ T.image (probe p a y) \ marks p := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨i,ei,fix⟩ := opposite_anchor lo right far (hit_iff.mp ht).1
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fix⟩,?_⟩,allNew _ ht⟩
    rw [probe_eq (r:=r) fix (show depth r a+depth (!r) i=depth r a+t by rw [ei]) off]
    unfold label
    have h := depth_sum r a
    rw [show ((G+1 : ℕ):ℤ)-1-t=(n:ℤ)-1-(depth r a+t : ℕ) by omega]
  have cnt := card_le_card sub
  have inj : Set.InjOn (label (G+1) d) ↑(hits G d) :=
    fun _ hs _ ht eq => (recover_hit hd hd hs ht eq).1
  rw [card_image_iff.mpr inj] at cnt
  omega
lemma span_lower (lo : 1800 ≤ n) (mass : n ≤ 3*(moving p).card)
    (left : first p r a) (right : first p (!r) b)
    (order : depth r a ≤ depth (!r) b) (span : G=n-1-depth r a) :
    2*n ≤ 3*(G+1) := by
  have sub : (moving p).image (depth r) ⊆ Icc (depth r a) G := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have pi := (mem_filter.mp hi).2
    have low := order.trans (right.2 i pi)
    have := depth_sum r i
    exact mem_Icc.mpr ⟨left.2 i pi,by omega⟩
  have cnt := card_le_card sub
  rw [card_image_of_injective _ (depth_inj r), Nat.card_Icc] at cnt
  omega
def shifts (p : Equiv.Perm (Fin n)) (r : Bool) (a : Fin n) :=
  ((moving p).erase a).image fun y => depth r y - depth r a
lemma shifts_count (left : first p r a) :
    (moving p).card = (shifts p r a).card+1 := by
  have member : a ∈ moving p := mem_filter.mpr ⟨mem_univ _,left.1⟩
  unfold shifts
  rw [card_image_iff.mpr _, card_erase_add_one member]
  intro y hy z hz eq
  have l := left.2 y (mem_filter.mp (mem_erase.mp hy).2).2
  have k := left.2 z (mem_filter.mp (mem_erase.mp hz).2).2
  apply depth_inj r
  dsimp at eq
  omega
lemma shifts_mem (left : first p r a) (right : first p (!r) b)
    (far : 12 ≤ depth (!r) b) (span : G=n-1-depth r a)
    (hd : d ∈ shifts p r a) :
    d ∈ Icc 1 (G-12) ∧ ∃ y : Fin n, p y ≠ y ∧ depth r a+d=depth r y := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
  obtain ⟨ne,move⟩ := mem_erase.mp hy
  have pi := (mem_filter.mp move).2
  have lt := lt_of_le_of_ne (left.2 y pi) (fun eq => ne ((depth_inj r eq).symm))
  have high := far.trans (right.2 y pi)
  have := depth_sum r y
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,y,pi,by omega⟩
theorem shifts_cap (lo : 1800 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n)
    (left : first p r a) (right : first p (!r) b)
    (order : depth r a ≤ depth (!r) b)
    (far : 12 ≤ depth (!r) b) (span : G=n-1-depth r a) :
    (shifts p r a).card ≤ (bad G).card + 156 := by
  let good := shifts p r a \ bad G
  have read : ∀ d ∈ good, ∃ t ∈ hits G d, label (G+1) d t ∈ pool p (depth r a) := by
    intro d adm
    obtain ⟨hd,out⟩ := mem_sdiff.mp adm
    obtain ⟨rangeD,y,hy,off⟩ := shifts_mem left right far span hd
    have many : 4 ≤ (hits G d).card := by
      by_contra! small
      exact out (mem_filter.mpr ⟨rangeD,by omega⟩)
    obtain ⟨t,ht,old⟩ := old_hit lo hp best left right far span hy rangeD off many
    exact ⟨t,ht,pool_mem hp left right order span rangeD ht old⟩
  choose! tag keep inside using read
  have size : good.card ≤ (pool p (depth r a)).card := by
    apply card_le_card_of_injOn (fun d => label (G+1) d (tag d))
    · intro d hd
      exact inside d hd
    · intro d hd e he eq
      have rd := (shifts_mem left right far span (mem_sdiff.mp hd).1).1
      have re := (shifts_mem left right far span (mem_sdiff.mp he).1).1
      exact (recover_hit rd re (keep d hd) (keep e he) eq).2
  have cap := size.trans (pool_size p (depth r a))
  have count := card_sdiff_add_card_inter (shifts p r a) (bad G)
  have paid := card_le_card (inter_subset_right : shifts p r a ∩ bad G ⊆ bad G)
  unfold good at cap
  omega
theorem bound_first (lo : 1800 ≤ n) (hi : n ≤ 8000)
    (hp : p⁻¹ = p) (best : p ∈ opt n) (mass : n ≤ 3*(moving p).card)
    (start : bound n) (left : first p r a) (right : first p (!r) b)
    (order : depth r a ≤ depth (!r) b) :
    depth r a ≤ 11 ∧ depth (!r) b ≤ 11 := by
  suffices h : depth (!r) b ≤ 11 from ⟨order.trans h,h⟩
  by_contra! far
  let G := n-1-depth r a
  have span : G=n-1-depth r a := rfl
  have low := span_lower lo mass left right order span
  have boundG := start G low (by omega)
  have cap := shifts_cap lo hp best left right order (by omega) span
  have cnt := shifts_count left
  have small : max 1800 (G+1) ≤ n := max_le lo (by omega)
  omega
end RookProof.Start
namespace RookProof.Rim
open OMA.S_oeis_a320574 Finset Edges
variable {n u v t a b : ℕ} {p : Equiv.Perm (Fin n)} {r : Bool} {x y i j : Fin n}
  {Y : Finset (Fin n)} {F : Finset ℕ}
def FootBounds (p : Equiv.Perm (Fin n)) :=
  ∀ {r : Bool} {x i : Fin n} {Y : Finset (Fin n)}, p i = i →
    depth (!r) i ≤ 22 → depth r x + depth (!r) i ≤ 27 →
    (∀ y ∈ Y, depth r x < depth r y ∧ depth r y < 100) →
    (∀ y ∈ Y, probe p x y i ∈ marks p) →
    (Y.card ≤ depth r x + depth (!r) i + 1) ∧
    ((∀ y ∈ Y, p x ≠ y) → Y.card ≤ depth r x + depth (!r) i) ∧
    (∀ {j : Fin n}, first p r x → first p (!r) j → depth (!r) i < depth (!r) j →
     Y.card ≤ (depth (!r) i+1)+(depth r x+depth (!r) i+1-depth (!r) j))
def peg (r : Bool) (x : Fin n) (t : ℕ) :=
  let k := if h : t<n then (⟨t,h⟩ : Fin n) else x
  if r then k else k.rev
lemma peg_depth (x : Fin n) (r : Bool) (h : t<n) : depth (!r) (peg r x t) = t := by
  cases r <;> simp [depth,peg,h,Fin.val_rev]
  omega
lemma peg_fix (hn : 1800 ≤ n) (ht : t ∈ fixedBand p (!r)) :
    p (peg r x t) = peg r x t := by
  obtain ⟨lt,absent⟩ := mem_sdiff.mp ht
  have : t<100 := mem_range.mp lt
  by_contra e
  exact absent (mem_inter.mpr ⟨mem_image.mpr ⟨peg r x t,
    mem_filter.mpr ⟨mem_univ _,e⟩, peg_depth x r (by omega)⟩,lt⟩)
lemma distinct_depth (r : Bool) : Function.Injective (depth r : Fin n → ℕ) := by
  intro i j e
  cases r <;> simp [depth] at e <;> omega
lemma sample_rows (f : first p r x) :
    ∃ Y : Finset (Fin n), (band p r 100).card ≤ Y.card+1 ∧
      ∀ y ∈ Y, p y ≠ y ∧ depth r x < depth r y ∧ depth r y < 100 := by
  let A := (moving p).filter fun y => depth r y < 100
  refine ⟨A.erase x,?_,?_⟩
  · have inc : band p r 100 ⊆ A.image (depth r) := by
      intro k hk
      obtain ⟨m,h⟩ := mem_inter.mp hk
      obtain ⟨y,hy,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,mem_range.mp h⟩,rfl⟩
    have more := (card_le_card inc).trans card_image_le
    by_cases he : x ∈ A
    · rw [card_erase_of_mem he]
      omega
    · rw [erase_eq_of_notMem he]
      omega
  intro y hy
  obtain ⟨ne,ay⟩ := mem_erase.mp hy
  obtain ⟨m,lt⟩ := mem_filter.mp ay
  have move := (mem_filter.mp m).2
  exact ⟨move,lt_of_le_of_ne (f.2 y move) (fun h => ne ((distinct_depth r h).symm)),lt⟩
def read (p : Equiv.Perm (Fin n)) (r : Bool) (x y : Fin n) (t : ℕ) :=
  probe p x y (peg r x t)
lemma read_eq (hn : 1800 ≤ n) (ht : t ∈ fixedBand p (!r)) (h : depth r x ≤ depth r y) :
    read p r x y t = label n (depth r y-depth r x) (depth r x+t) := by
  have l := mem_range.mp (mem_sdiff.mp ht).1
  exact probe_eq (peg_fix hn ht) (by rw [peg_depth x r (by omega)]) (by omega)
lemma read_distinct (hn : 1800 ≤ n) (inc : F ⊆ fixedBand p (!r))
    (h : depth r x < depth r y ∧ depth r y < 100) :
    Set.InjOn (read p r x y) F := by
  have mono (t : ℕ) (ht : t ∈ F) (v : ℕ) (hv : v ∈ F) (lt : t < v) :
      read p r x y v < read p r x y t := by
    rw [read_eq hn (inc hv) h.1.le, read_eq hn (inc ht) h.1.le,label,label]
    have lt' := mem_range.mp (mem_sdiff.mp (inc hv)).1
    exact add_lt_add (pow_lt_pow_left₀ (by omega) (by omega) (by decide))
      (pow_lt_pow_left₀ (by omega) (by omega) (by decide))
  intro t ht v hv eq
  rcases lt_trichotomy t v with l|l|l
  · exact (ne_of_gt (mono t ht v hv l) eq).elim
  · exact l
  · exact (ne_of_lt (mono v hv t ht l) eq).elim
def atPeg (p : Equiv.Perm (Fin n)) (r : Bool) (x : Fin n) (Y : Finset (Fin n)) (t : ℕ) :=
  Y.filter fun y => read p r x y t ∈ marks p
def Tests (p : Equiv.Perm (Fin n)) (r : Bool) (x : Fin n) (Y : Finset (Fin n)) :=
  ∀ y ∈ Y, p y ≠ y ∧ depth r x < depth r y ∧ depth r y < 100
lemma observations (hn : 1800 ≤ n) (hp : p⁻¹ = p) (best : p ∈ opt n)
    (f : first p r x) (inc : F ⊆ fixedBand p (!r)) (ok : Tests p r x Y) :
    (F.card-3)*Y.card ≤ ∑ t ∈ F, (atPeg p r x Y t).card := by
  have good (y : Fin n) (hy : y ∈ Y) :
      F.card-3 ≤ (F.filter fun t => read p r x y t ∈ marks p).card := by
    obtain ⟨m,h⟩ := ok y hy
    let B := F.filter fun t => read p r x y t ∉ marks p
    let V := univ.filter fun i => p i=i
    have ne : x ≠ y := by rintro rfl; omega
    have out : x ∉ V := fun h => f.1 (mem_filter.mp h).2
    have apart : p y ∉ V := fun h => m (p.injective (mem_filter.mp h).2)
    have small : B.card ≤ 3 := by
      have inj : Set.InjOn (read p r x y) B := (read_distinct hn inc h).mono
        (fun _ ht => (mem_filter.mp ht).1)
      rw [← card_image_iff.mpr inj]
      apply le_trans _ (diagonal_probe hp best f.1 m ne V out apart)
      apply card_le_card
      intro d hd
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
      obtain ⟨tf,miss⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨peg r x t,mem_filter.mpr
        ⟨mem_univ _,peg_fix hn (inc tf)⟩,rfl⟩,miss⟩
    have count := card_filter_add_card_filter_not (s:=F) (fun t => read p r x y t ∈ marks p)
    unfold B at small
    omega
  have all := sum_le_sum good
  simp only [atPeg,card_filter] at all ⊢
  rw [sum_const,smul_eq_mul,Nat.mul_comm Y.card,sum_comm] at all
  exact all
lemma limits (hn : 1800 ≤ n) (bound : FootBounds p)
    (ok : Tests p r x Y) (fix : t ∈ fixedBand p (!r))
    (ht : t ≤ 22) (hu : depth r x+t ≤ 27) :
    (atPeg p r x Y t).card ≤ depth r x+t+1 ∧
    ((∀ y ∈ Y, p x ≠ y) → (atPeg p r x Y t).card ≤ depth r x+t) ∧
    (∀ {j : Fin n}, first p r x → first p (!r) j → t < depth (!r) j →
     (atPeg p r x Y t).card ≤ (t+1)+(depth r x+t+1-depth (!r) j)) := by
  have e := peg_depth x r (show t < n by omega)
  have h := bound (x:=x) (i:=peg r x t) (Y:=atPeg p r x Y t) (r:=r)
    (peg_fix hn fix) (by omega) (by omega)
    (fun y hy => (ok y (mem_filter.mp hy).1).2) (fun _ hy => (mem_filter.mp hy).2)
  rw [e] at h
  exact ⟨h.1,fun fr => h.2.1 (fun y hy => fr y (mem_filter.mp hy).1),h.2.2⟩
lemma fixed_before {b : Fin n} (fb : first p r b) (lt : t < depth r b)
    (small : t < 100) : t ∈ fixedBand p r := by
  refine mem_sdiff.mpr ⟨mem_range.mpr small,?_⟩
  intro m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp m).1
  exact not_le.mpr lt (fb.2 i (mem_filter.mp hi).2)
lemma fixed_part (p : Equiv.Perm (Fin n)) (r : Bool) {k : ℕ} (lt : k ≤ 100) :
    (fixedBand p r ∩ range k).card + (band p r k).card = k := by
  have e : fixedBand p r ∩ range k = range k \ band p r k := by
    ext i
    by_cases hm : i ∈ (moving p).image (depth r) <;>
      simp only [fixedBand,band,mem_inter,mem_sdiff,mem_range,hm,true_and,false_and,not_false_eq_true,and_true] <;> omega
  rw [e]
  exact (card_sdiff_add_card_eq_card (show band p r k ⊆ range k from inter_subset_right)).trans (card_range _)
def cutoff (b k : ℕ) := if k<b then k else 17+k
lemma five {j : Fin n} (f : first p r j) (sh : depth r j ≤ 3)
    (few : (band p r 22).card ≤ 17) :
    partialSum (fixedBand p r ∩ range 22) 5 (95-17*depth r j) := by
  let F := fixedBand p r ∩ range 22
  let b := depth r j
  have many : 5 ≤ F.card := by
    have := fixed_part p r (show 22 ≤ 100 by decide)
    unfold F
    omega
  have good (k : ℕ) (lt : k < 5) : k < (F ∩ range (cutoff b k+1)).card := by
    unfold cutoff
    split
    next h =>
      have inc : range (k+1) ⊆ F ∩ range (k+1) := by
        intro t ht
        have ht' := mem_range.mp ht
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨fixed_before f (by change t < b; omega)
          (by omega),mem_range.mpr (by omega)⟩,ht⟩
      have c := card_le_card inc
      rw [card_range] at c
      omega
    next =>
      have h := low_count (show F ⊆ range 22 from inter_subset_right)
        (show 17+k+1 ≤ 22 by omega)
      omega
  have init : partialSum F 0 0 := ⟨∅,empty_subset _,by simp,by simp⟩
  have h1 := grow init (good 0 (by decide))
  have h2 := grow h1 (good 1 (by decide))
  have h3 := grow h2 (good 2 (by decide))
  have h4 := grow h3 (good 3 (by decide))
  have h5 := grow h4 (good 4 (by decide))
  have e : 0+cutoff b 0+cutoff b 1+cutoff b 2+cutoff b 3+cutoff b 4 = 95-17*b := by
    have hb : b ≤ 3 := sh
    interval_cases b <;> decide
  rw [e] at h5
  exact h5
lemma six {l : ℕ} (eq : (band p r 100).card = l) (small : l ≤ 17) :
    partialSum (fixedBand p r ∩ range (l+6)) 6 (6*l+15) := by
  let F := fixedBand p r ∩ range (l+6)
  have enough : 6 ≤ F.card := by
    have := fixed_size p r
    have h := low_count (show fixedBand p r ⊆ range 100 from sdiff_subset)
      (show l+6 ≤ 100 by omega)
    unfold F
    omega
  have good (k : ℕ) (lt : k < 6) : k < (F ∩ range (l+k+1)).card := by
    have h := low_count (show F ⊆ range (l+6) from inter_subset_right)
      (show l+k+1 ≤ l+6 by omega)
    omega
  have init : partialSum F 0 0 := ⟨∅,empty_subset _,by simp,by simp⟩
  have h1 := grow init (good 0 (by decide))
  have h2 := grow h1 (good 1 (by decide))
  have h3 := grow h2 (good 2 (by decide))
  have h4 := grow h3 (good 3 (by decide))
  have h5 := grow h4 (good 4 (by decide))
  have h6 := grow h5 (good 5 (by decide))
  obtain ⟨S,hS,s,total⟩ := h6
  exact ⟨S,hS,s,by omega⟩
lemma at_small (hn : 1800 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n) (bound : FootBounds p)
    (fx : first p r x) (fj : first p (!r) j) (ax : depth r x ≤ 3) (bj : depth (!r) j ≤ 3)
    (few : (band p (!r) 22).card ≤ 17) :
    2*((band p r 100).card+depth (!r) j)+15*depth (!r) j ≤ 99+5*depth r x := by
  obtain ⟨F,sub,c,sum⟩ := five fj bj few
  obtain ⟨V,m,h⟩ := sample_rows fx
  let S := V.erase (p x)
  have width : V.card ≤ S.card+1 := by
    unfold S
    by_cases e : p x ∈ V
    · rw [card_erase_of_mem e]
      omega
    · rw [erase_eq_of_notMem e]
      omega
  have ok : Tests p r x S := fun y hy => h y (mem_erase.mp hy).2
  have ing := sub.trans inter_subset_left
  have step := observations hn hp best fx ing ok
  have le : ∑ t ∈ F, (atPeg p r x S t).card ≤ ∑ t ∈ F, (depth r x+t) := by
    apply sum_le_sum
    intro t ht
    have l := mem_range.mp (mem_inter.mp (sub ht)).2
    exact (limits hn bound ok (ing ht) (by omega) (by omega)).2.1
      (fun y hy => (mem_erase.mp hy).1.symm)
  have cost := step.trans le
  rw [sum_add_distrib,sum_const,smul_eq_mul,c] at cost
  omega
lemma at_four (hn : 1800 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n) (bound : FootBounds p)
    (fx : first p r x) (fj : first p (!r) j) (ax : depth r x ≤ 11) (bj : 4 ≤ depth (!r) j) :
    (band p r 100).card ≤ 11+(depth r x+1-depth (!r) j)+(depth r x+2-depth (!r) j)+
      (depth r x+3-depth (!r) j)+(depth r x+4-depth (!r) j) := by
  obtain ⟨Y,m,h⟩ := sample_rows fx
  have ing : range 4 ⊆ fixedBand p (!r) := by
    intro t ht
    have lt := mem_range.mp ht
    exact fixed_before fj (by omega) (by omega)
  have step := observations hn hp best fx ing (Y:=Y) h
  have le : ∑ t ∈ range 4, (atPeg p r x Y t).card ≤
      ∑ t ∈ range 4, ((t+1)+(depth r x+t+1-depth (!r) j)) := by
    apply sum_le_sum
    intro t ht
    have l := mem_range.mp ht
    exact (limits hn bound (Y:=Y) h (ing ht) (by omega) (by omega)).2.2 fx fj (by omega)
  have cost := step.trans le
  rw [card_range] at cost
  norm_num [sum_range_succ] at cost
  omega
lemma at_six (hn : 1800 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n) (bound : FootBounds p)
    (fx : first p r x) (thin : (band p (!r) 100).card ≤ 17)
    (close : depth r x + (band p (!r) 100).card ≤ 22) :
    (band p r 100).card ≤ 52 := by
  obtain ⟨F,sub,c,sum⟩ := six rfl thin
  obtain ⟨Y,m,h⟩ := sample_rows fx
  have ing := sub.trans inter_subset_left
  have step := observations hn hp best fx ing (Y:=Y) h
  have le : ∑ t ∈ F, (atPeg p r x Y t).card ≤ ∑ t ∈ F, (depth r x+t+1) := by
    apply sum_le_sum
    intro t ht
    have l := mem_range.mp (mem_inter.mp (sub ht)).2
    exact (limits hn bound (Y:=Y) h (ing ht) (by omega) (by omega)).1
  have cost := step.trans le
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,c] at cost
  omega
theorem width_product (hn : 1800 ≤ n) (hp : p⁻¹=p) (best : p ∈ opt n)
    (bound : FootBounds p) (few : ∀ s, (band p s 22).card ≤ 17)
    (fx : first p r x) (fj : first p (!r) j) (ord : depth r x ≤ depth (!r) j)
    (near : depth (!r) j ≤ 11) :
    balanced (depth r x) (depth (!r) j) (band p r 100).card (band p (!r) 100).card := by
  have fx' : first p (!(!r)) x := by simpa using fx
  by_cases sj : depth (!r) j ≤ 3
  · have le := at_small hn hp best bound fx fj (ord.trans sj) sj (few _)
    have ri := at_small hn hp best bound fj fx' sj
      (show depth (!(!r)) x ≤ 3 by simpa using ord.trans sj) (few _)
    rw [Bool.not_not] at ri
    exact balance_small ord sj le ri
  have left := at_four hn hp best bound fx fj (ord.trans near) (by omega)
  by_cases sx : depth r x ≤ 3
  · have back := at_six hn hp best bound fj
      (by rw [Bool.not_not]; omega) (by rw [Bool.not_not]; omega)
    exact balance_mixed (by omega) (by omega)
  have right := at_four hn hp best bound fj fx' near (by rw [Bool.not_not]; omega)
  rw [Bool.not_not] at right
  exact balance_large (by omega) (by omega)
lemma first_exists (pos : 0 < (moving p).card) (r : Bool) :
    ∃ x, first p r x := by
  obtain ⟨x,hx,least⟩ := exists_min_image (moving p) (depth r) (card_pos.mp pos)
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => least y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
lemma foot_complete (hn : 1800 ≤ n) (hp : p⁻¹=p) : FootBounds p := by
  intro r x i Y fix ht hu hy ho
  exact ⟨Foot.any_bound hn hp fix ht hu hy ho,Foot.free_bound hn hp fix ht hu hy ho,
    fun h j z => Foot.end_bound hn hp fix ht hu hy ho h j z⟩
end RookProof.Rim
namespace RookProof.Score22
open Finset PackedCap Mover
def totalRow (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (totalRow t k) (t k)
lemma totalRow_eq (t : ℕ → ℕ) (k : ℕ) : totalRow t k = ∑ i ∈ range k, t i := by
  induction k <;> simp [totalRow, *,sum_range_succ,Nat.add_eq]
lemma pack_sum (w m k : ℕ) (u : ℕ → ℕ → ℕ) :
    (∑ i ∈ range k, pack w m (u i)) = pack w m (fun q => ∑ i ∈ range k, u i q) := by
  unfold pack
  rw [sum_comm]
  simp only [sum_mul]
lemma pack_sub {w m : ℕ} {f g : ℕ → ℕ} (h : ∀ q < m, g q ≤ f q) :
    pack w m f - pack w m g = pack w m (fun q => f q - g q) := by
  suffices e : pack w m f = pack w m (fun q => f q - g q) + pack w m g by
    rw [e,Nat.add_sub_cancel]
  rw [pack_add]
  apply sum_congr rfl
  intro q hq
  dsimp only
  rw [Nat.sub_add_cancel (h q (mem_range.mp hq))]
def ones : ℕ := Nat.div (Nat.sub (Nat.shiftLeft 1 128000) 1) 65535
theorem ones_pack : ones = pack 16 8000 (fun _ => 1) :=
  shifted (by decide : 0<16) 8000
def aux (k a c : ℕ) : ℕ :=
  let z := Nat.sub (Nat.mul (Nat.add 32768 k) c) a
  let high := Nat.land z (Nat.mul 32768 c)
  Nat.land z (Nat.sub high (Nat.shiftRight high 15))
lemma aux_eq {m : ℕ} {f : ℕ → ℕ} (hf : ∀ q < m, f q ≤ 22) {k : ℕ} (hk : k ≤ 22) :
    aux k (pack 16 m f) (pack 16 m (fun _ => 1)) = pack 16 m (fun q => k - f q) := by
  let g (q : ℕ) := 22 - f q
  have small : ∀ q < m, g q < 2^(16-1) := by intro q h; unfold g; norm_num; omega
  have ex := excess (w:=16) (t:=22-k) (m:=m) (by decide) small (by norm_num; omega)
  let O := pack 16 m (fun _ => 1)
  have h : (2^(16-1)+k)*O - pack 16 m f = pack 16 m g + (2^(16-1)-(22-k))*O := by
    unfold O
    rw [pack_scale,pack_scale,pack_add, pack_sub]
    · apply sum_congr rfl
      intro q hq
      have := hf q (mem_range.mp hq)
      dsimp only [g]
      congr 1
      norm_num
      omega
    · intro q hq
      have := hf q hq
      norm_num
      omega
  unfold aux
  change let z := (2^(16-1)+k)*O - pack 16 m f
         let high := z &&& (2^(16-1)*O)
         z &&& (high - (high >>> (16-1))) = _
  rw [h]
  refine ex.trans ?_
  apply sum_congr rfl
  intro q _
  dsimp only [g]
  congr 1
  omega
def cut (k a : ℕ) : ℕ := aux k a ones
lemma cut_eq {f : ℕ → ℕ} (hf : ∀ q < 8000, f q ≤ 22) {k : ℕ} (hk : k ≤ 22) :
    cut k (pack 16 8000 f) = pack 16 8000 (fun q => k - f q) := by
  unfold cut
  rw [ones_pack]
  exact aux_eq hf hk
def count (u d : ℕ) := ∑ x ∈ range 22, W x u d
def half (u i d : ℕ) :=
  let a := count u d
  (4-a) + W i u d * ((8-a) - (4-a))
theorem bit (u i d : ℕ) : W i u d = 0 ∨ W i u d = 1 := by
  unfold W hit
  split <;> simp
theorem half_le (u i d : ℕ) : half u i d ≤ 8 := by
  unfold half
  dsimp only
  rcases bit u i d with h|h <;> rw [h] <;> simp only [zero_mul,one_mul] <;> omega
theorem count_le (u d : ℕ) : count u d ≤ 22 := by
  calc
    _ ≤ ∑ _ ∈ range 22, 1 := by
      apply sum_le_sum
      intro i _
      rcases bit u i d with h|h <;> omega
    _ = _ := by simp
def word (r : ℕ → ℕ) (u i : ℕ) :=
  let A := totalRow (fun x => r (Nat.sub u x)) 22
  let C := cut 4 A
  Nat.add C (Nat.land (Nat.mul 65535 (r (Nat.sub u i))) (Nat.sub (cut 8 A) C))
variable {r : ℕ → ℕ} {u i : ℕ}
def Rows (r : ℕ → ℕ) := ∀ g, 1739 ≤ g → g < 8000 → r g = pack 16 8000 (fun d => hit g d)
theorem word_eq (eq : Rows r) (lo : 1760 ≤ u) (hi : u < 8000) (small : i < 22) :
    word r u i = pack 16 8000 (half u i) := by
  have row (x : ℕ) (l : x < 22) : r (u-x) = pack 16 8000 (W x u) :=
    eq (u-x) (by omega) (by omega)
  have a : totalRow (fun x => r (u-x)) 22 = pack 16 8000 (count u) := by
    rw [totalRow_eq]
    exact (sum_congr rfl fun x h => row x (mem_range.mp h)).trans
      (pack_sum _ _ 22 (fun x => W x u))
  have hb : ∀ d < 8000, count u d ≤ 22 := fun d _ => count_le u d
  change cut 4 (totalRow (fun x => r (u-x)) 22) +
    ((65535*r (u-i)) &&& (cut 8 (totalRow (fun x => r (u-x)) 22) -
      cut 4 (totalRow (fun x => r (u-x)) 22))) = _
  rw [a,row i small,cut_eq hb (show 4 ≤ 22 by decide),cut_eq hb (show 8 ≤ 22 by decide),
      pack_scale,pack_sub (by intros; omega)]
  have mx : ∀ d < 8000, 65535 * W i u d < 2^16 := by
    intro d _
    rcases bit u i d with h|h <;> rw [h] <;> decide
  rw [pack_and mx (by intro d _; norm_num; omega),pack_add]
  apply sum_congr rfl
  intro d _
  dsimp only [half]
  rcases bit u i d with h|h
  · simp [h]
  · rw [h,mul_one,one_mul,show 65535 = 2^16 - 1 by decide,Nat.and_comm,
       Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by norm_num; omega)]
theorem pack_take {m k : ℕ} {f : ℕ → ℕ} (h : k ≤ m) (bounds : ∀ q < m, f q < 2^16) :
    pack 16 m f % 2^(16*k) = pack 16 k f := by
  induction m, h using Nat.le_induction with
  | base => rw [pow_mul,Nat.mod_eq_of_lt (pack_lt bounds)]
  | succ m le ih =>
    have hdiv : 2^(16*k) ∣ f m * (2^16)^m := by
      rw [pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ le) _
    rw [show pack 16 (m+1) f = pack 16 m f + f m * (2^16)^m by
          unfold pack; rw [sum_range_succ],Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,add_zero,
          Nat.mod_mod,ih (fun q hq => bounds q (by omega))]
def partialSum (z k : ℕ) :=
  let power := Nat.shiftLeft 1 (Nat.mul 16 (Nat.add k 1))
  Nat.mul 2 (Nat.sub (Nat.mod (Nat.mod z power) 65535) 4)
theorem partialSum_eq (z k : ℕ) :
    partialSum z k = 2 * (z % (1 <<< (16*(k+1))) % (2^16-1) - 4) := rfl
theorem part_eq {k : ℕ} (short : k < 8000) :
    partialSum (pack 16 8000 (half u i)) k = pref 22 4 4 i i u k := by
  have bound : ∀ d < 8000, half u i d < 2^16 :=
    fun d _ => (half_le u i d).trans_lt (by decide)
  have small : (∑ d ∈ range (k+1), half u i d) < 2^16-1 := by
    calc
      _ ≤ ∑ _ ∈ range (k+1), 8 := sum_le_sum fun d _ => half_le u i d
      _ < _ := by simp; omega
  have zero : half u i 0 = 4 := by simp [half,count,W,hit]
  rw [partialSum_eq,Nat.shiftLeft_eq,one_mul,pack_take short bound,pack_mod (by decide),
    Nat.mod_eq_of_lt small,sum_range_succ',zero,Nat.add_sub_cancel,mul_sum]
  apply sum_congr rfl
  intro d _
  exact (single_deficit 22 i u (d+1)).symm
def value (r : ℕ → ℕ) (u i : ℕ) : ℕ :=
  let R := Nat.min 7999 (Nat.add u 39)
  let P := partialSum (word r u i)
  Nat.add 8 (Nat.max (Nat.add (P 62) (P R)) (Nat.add (P (Nat.div R 2)) (P (Nat.sub R 62))))
theorem value_eq (eq : Rows r) (u : ℕ) (lo : 1760 ≤ u) (hi : u < 8000) (i : ℕ)
    (small : i < 22) : value r u i = B 22 4 4 i i u := by
  have rad : radius u < 8000 := by unfold radius; omega
  change 8 + max (partialSum (word r u i) 62 + partialSum (word r u i) (radius u))
    (partialSum (word r u i) (radius u / 2) + partialSum (word r u i) (radius u - 62)) = _
  rw [word_eq eq lo hi small,part_eq (by decide : 62 < 8000),part_eq rad,
    part_eq (by omega : radius u / 2 < 8000),part_eq (by omega : radius u - 62 < 8000)]
  rfl
end RookProof.Score22

namespace RookProof.RankFold
open Finset

def radix : ℕ := 16381

lemma prime : Nat.Prime radix := by unfold radix; norm_num

lemma sq_inj {x y : ℕ} (hx : x < 8000) (hy : y < 8000)
    (eq : x^2 % radix = y^2 % radix) : x=y := by
  have aux (i j : ℕ) (lt : i<j) (hi : j<8000) (same : i^2 % radix = j^2 % radix) : False := by
    have h : radix ∣ j^2-i^2 := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left lt.le 2)).mp same
    have e : j^2-i^2 = (j+i)*(j-i) := by
      rw [Nat.mul_sub,add_mul,add_mul]
      simp only [sq]
      rw [Nat.mul_comm i j]
      omega
    rw [e,prime.dvd_mul] at h
    rcases h with h|h
    · have := Nat.le_of_dvd (show 0 < j+i by omega) h
      unfold radix at this; omega
    · have := Nat.le_of_dvd (show 0 < j-i by omega) h
      unfold radix at this; omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact aux x y l hy eq
  · exact aux y x l hx eq.symm

def bits (S : Finset ℕ) := ∑ t ∈ S, 2^t

lemma bits_ok (m : ℕ) (S : Finset ℕ) (small : ∀ t ∈ S, t < m) :
    bits S < 2^m ∧ ∀ j : ℕ, (bits S).testBit j = true ↔ j ∈ S := by
  induction m generalizing S with
  | zero =>
    have nil : S = ∅ := eq_empty_of_forall_notMem fun t h => (Nat.not_lt_zero t) (small _ h)
    simp [nil,bits]
  | succ m ih =>
    have low : ∀ i ∈ S.erase m, i < m := by
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have := small _ mem
      omega
    by_cases mem : m ∈ S
    · obtain ⟨bd,bt⟩ := ih _ low
      have split : bits S = bits (S.erase m) + 2^m := (sum_erase_add _ (fun t => 2^t) mem).symm
      have bound : bits S < 2^(m+1) := by rw [split,pow_succ]; omega
      refine ⟨bound,fun j => ?_⟩
      rcases lt_trichotomy j m with lt|rfl|gt
      · have lo : bits S % 2^m = bits (S.erase m) := by
          rw [split,Nat.add_mod_right,Nat.mod_eq_of_lt bd]
        have e := congrArg (fun t : ℕ => t.testBit j) lo
        rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] at e
        rw [e,bt,mem_erase,and_iff_right lt.ne]
      · rw [Nat.testBit_eq_decide_div_mod_eq,split,Nat.add_div_right _ (by positivity),
          Nat.div_eq_of_lt bd]
        simp [mem]
      · have bs : bits S < 2^j := bound.trans_le (Nat.pow_le_pow_right (by decide) gt)
        have no : j ∉ S := fun a => by have := small _ a; omega
        simp [Nat.testBit_lt_two_pow bs,no]
    · rw [erase_eq_of_notMem mem] at low
      obtain ⟨bd,bt⟩ := ih _ low
      exact ⟨by rw [pow_succ]; omega,bt⟩



def squash (A : ℕ) : ℕ → ℕ
  | 0 => A
  | i+1 =>
    let v := squash A i
    let p := Nat.shiftLeft radix (Nat.sub 11 i)
    let mask := Nat.sub (Nat.shiftLeft 1 p) 1
    if Nat.ble v mask then v else Nat.lor (Nat.land v mask) (Nat.shiftRight v p)

def fold (squares prior : ℕ) := squash (Nat.land squares prior) 12

lemma squash_step (A i : ℕ) :
    squash A (i+1) = ((squash A i) &&& (2^(radix*2^(11-i))-1)) |||
      ((squash A i) >>> (radix*2^(11-i))) := by
  let v := squash A i
  let p := radix*2^(11-i)
  rw [squash]
  change (if Nat.ble v ((1 <<< (radix <<< (11-i)))-1) then v else
    (v &&& ((1 <<< (radix <<< (11-i)))-1)) ||| (v >>> (radix <<< (11-i)))) = _
  rw [Nat.one_shiftLeft,Nat.shiftLeft_eq]
  split
  · next h =>
    have bound : v < 2^p := by
      have := Nat.ble_eq.mp h
      have zp : 0 < (2:ℕ)^p := by positivity
      change v ≤ 2^p-1 at this
      omega
    change v=(v &&& (2^p-1)) ||| (v >>> p)
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt bound,Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt bound,Nat.or_zero]
  · rfl

def Resides (A d : ℕ) : Prop := ∃ i, A.testBit i = true ∧ i % radix = d

lemma squash_resides (A j d : ℕ) : Resides (squash A j) d ↔ Resides A d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [squash_step,←ih]
    have modp (i : ℕ) : (radix*2^(11-j) + i) % radix = i%radix := by
      rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
    unfold Resides
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Nat.testBit_shiftRight]
    constructor
    · rintro ⟨i,(⟨v,_⟩|v),eq⟩
      · exact ⟨i,v,eq⟩
      · exact ⟨_,v,(modp i).trans eq⟩
    · rintro ⟨i,v,e⟩
      by_cases h : i < radix * 2^(11-j)
      · exact ⟨i,Or.inl ⟨v,h⟩,e⟩
      · have y := Nat.add_sub_of_le (le_of_not_gt h)
        exact ⟨i-radix*2^(11-j),Or.inr (by rwa [y]),by rw [←modp,y,e]⟩

lemma squash_bound {A : ℕ} (small : ∀ k, A.testBit k=true → k < radix * 2^12)
    (j : ℕ) (hi : j ≤ 12) (k : ℕ) (bit : (squash A j).testBit k=true) :
    k < radix * 2^(12-j) := by
  induction j generalizing k with
  | zero => exact small k bit
  | succ j ih =>
    rw [squash_step,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Nat.testBit_shiftRight] at bit
    rw [show 12-(j+1)=11-j by omega]
    rcases bit with h|h
    · exact h.2
    · have := ih (by omega) _ h
      rw [show 12-j=11-j+1 by omega,pow_succ,←Nat.mul_assoc] at this
      omega

lemma squash_read {A : ℕ} (small : ∀ k, A.testBit k=true → k < radix*2^12)
    {d : ℕ} (lo : d < radix) :
    (squash A 12).testBit d = true ↔ Resides A d := by
  rw [←squash_resides A 12 d]
  constructor
  · exact fun h => ⟨d,h,Nat.mod_eq_of_lt lo⟩
  · rintro ⟨i,h,e⟩
    have b := squash_bound small 12 le_rfl i h
    rw [Nat.sub_self,pow_zero,mul_one] at b
    rwa [←e,Nat.mod_eq_of_lt b]

def SquareMask (g S : ℕ) : Prop :=
  ∀ k, S.testBit k = true ↔ ∃ t, 0 < t ∧ t ≤ g ∧ k=t^2

def Prior (g A : ℕ) : Prop :=
  ∀ x y k : ℕ, 0 < x → x < g → 0 < y → y < g → x^2+y^2=g^2+k → A.testBit k = true

variable {g S A d : ℕ}

def moreSquares (g S : ℕ) := Nat.lor S (Nat.shiftLeft 1 ((g+1)*(g+1)))
def advance (g S A : ℕ) := Nat.shiftRight (Nat.lor S A) (2*g+1)

theorem SquareMask.succ (hs : SquareMask g S) : SquareMask (g+1) (moreSquares g S) := by
  intro k
  change (S ||| (1 <<< ((g+1)*(g+1)))).testBit k = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true,hs,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro (⟨t,lo,hi,e⟩|e)
    · exact ⟨t,lo,by omega,e⟩
    · exact ⟨g+1,by omega,le_rfl,by rw [sq]; exact e.symm⟩
  · rintro ⟨t,lo,hi,rfl⟩
    rcases Nat.lt_or_eq_of_le hi with h|h
    · exact Or.inl ⟨t,lo,by omega,rfl⟩
    · exact Or.inr (by rw [h,sq])

theorem Prior.succ (ha : Prior g A) (hs : SquareMask g S) :
    Prior (g+1) (advance g S A) := by
  intro x y k px lx py ly sum
  change ((S ||| A) >>> (2*g+1)).testBit k = true
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true,hs]
  have shift : x^2+y^2=g^2+(2*g+1+k) := by linarith only [sum]
  by_cases X : x=g
  · subst x
    exact Or.inl ⟨y,py,by omega,by omega⟩
  by_cases Y : y=g
  · subst y
    exact Or.inl ⟨x,px,by omega,by omega⟩
  exact Or.inr (ha x y _ px (by omega) py (by omega) shift)



theorem fold_reads (hs : SquareMask g S) (small : g < 8000)
    (lo : 0 < d) (hi : d ≤ g) :
    (fold S A).testBit (d^2 % radix) = A.testBit (d^2) := by
  have sm (k : ℕ) (hk : (S &&& A).testBit k = true) : k < radix*2^12 := by
    rw [Nat.testBit_and,Bool.and_eq_true,hs] at hk
    obtain ⟨i,_,l,rfl⟩ := hk.1
    exact (Nat.pow_le_pow_left (l.trans small.le) 2).trans_lt (by decide)
  change (squash (S &&& A) 12).testBit _ = _
  apply Bool.eq_iff_iff.mpr
  rw [squash_read sm (Nat.mod_lt _ (by decide)),Resides]
  constructor
  · rintro ⟨k,e,m⟩
    rw [Nat.testBit_and,Bool.and_eq_true,hs] at e
    obtain ⟨⟨t,_,l,rfl⟩,e⟩ := e
    rwa [sq_inj (l.trans_lt small) (hi.trans_lt small) m] at e
  · intro e
    refine ⟨d^2,?_,rfl⟩
    rw [Nat.testBit_and,Bool.and_eq_true,hs]
    exact ⟨⟨d,lo,hi,rfl⟩,e⟩

/-- A hit word is indexed by its second leg, with 16 bits of spacing. -/
def GoodRow (g row : ℕ) : Prop :=
  ∀ x y d : ℕ, 0 < x → x < g → 0 < y → y < g → 0 < d → d < g →
    x^2+y^2=g^2+d^2 → row.testBit (16*d) = false

open Edges
theorem GoodRow.hit {G t row : ℕ} (ok : GoodRow g row) (rel : g+t=G)
    (pos : 0 < d) (lt : d < g) (bit : row.testBit (16*(g-d)) = true) :
    ranked (G+1) d t := by
  intro x y nx ny eq
  have E : ((G+1:ℕ):ℤ) - 1 - t = (g:ℤ) := by omega
  rw [E]
  by_contra! miss
  have sx : x.natAbs < g := by rw [←Int.ofNat_lt,Int.natCast_natAbs]; exact miss.1
  have sy : y.natAbs < g := by rw [←Int.ofNat_lt,Int.natCast_natAbs]; exact miss.2
  have equal : x.natAbs^2+y.natAbs^2 = g^2+(g-d)^2 := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_pow,Int.natAbs_sq,Nat.cast_sub lt.le]
    unfold label at eq
    rw [E] at eq
    exact eq
  have := ok _ _ _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr nx)) sx
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ny)) sy (by omega) (by omega) equal
  rw [bit] at this
  contradiction

end RookProof.RankFold


namespace RookProof.StartBits
open Finset RankFold PackedCap
def ones (m : ℕ) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 m)) 1) 65535
def pick (v m t : ℕ) :=
  Nat.land (Nat.shiftRight v (Nat.mul 16 (Nat.sub 12 t))) (ones m)
def roll (R : ℕ → ℕ) (G : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => Nat.add (roll R G t) (pick (R (G-t)) (G-12) t)
def score (R : ℕ → ℕ) (G : ℕ) :=
  let X := roll R G 12
  Nat.sub (cap 16 (G-12) 4 X) (cap 16 (G-12) 3 X)
lemma bit_word (m : ℕ) (f : ℕ → Bool) (k : ℕ) :
    (pack 16 m (fun j => (f j).toNat)).testBit k = true ↔
      ∃ j, j < m ∧ f j = true ∧ 16*j=k := by
  let T := ((range m).filter fun j => f j).image fun j => 16*j
  have repr : bits T = pack 16 m (fun j => (f j).toNat) := by
    unfold bits T pack
    rw [sum_image (by intro i _ j _ eq; dsimp at eq; omega),sum_filter]
    apply sum_congr rfl
    intro j _
    cases h : f j <;> simp [h,pow_mul]
  have sub : ∀ i ∈ T, i < 16*m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp (mem_filter.mp hj).1
    omega
  rw [←repr,(bits_ok _ _ sub).2]
  simp only [T,mem_image,mem_filter,mem_range,and_assoc]
lemma ones_bit (m k : ℕ) : (ones m).testBit k = true ↔ ∃ j, j < m ∧ 16*j=k := by
  have e : ones m = pack 16 m (fun _ => (true:Bool).toNat) := by
    change ((1 <<< (16*m))-1)/(2^16-1) = pack 16 m (fun _ => 1)
    rw [Nat.one_shiftLeft,ones_eq (by decide : 0<16)]
  simp only [e,bit_word,true_and]
lemma pick_eq (v m t : ℕ) :
    pick v m t = pack 16 m (fun j => (v.testBit (16*(12-t+j))).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  change (((v >>> (16*(12-t))) &&& ones m).testBit k = true ↔ _)
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,ones_bit,bit_word]
  constructor
  · rintro ⟨h,j,lt,rfl⟩
    exact ⟨j,lt,by rwa [Nat.mul_add],rfl⟩
  · rintro ⟨j,lt,h,rfl⟩
    rw [←Nat.mul_add]
    exact ⟨h,j,lt,rfl⟩
def taps (R : ℕ → ℕ) (G i j : ℕ) :=
  (range i).filter fun t => (R (G-t)).testBit (16*(12-t+j))
lemma roll_eq (R : ℕ → ℕ) (G i : ℕ) :
    roll R G i = pack 16 (G-12) (fun j => (taps R G i j).card) := by
  induction i with
  | zero => simp [roll,taps,pack]
  | succ i ih =>
    change roll R G i + pick (R (G-i)) (G-12) i = _
    rw [ih,pick_eq,pack_add]
    apply sum_congr rfl
    intro j _
    simp only [taps,card_filter,sum_range_succ]
    cases h : (R (G-i)).testBit (16*(12-i+j)) <;> simp
variable {R : ℕ → ℕ} {G : ℕ}
def low (R : ℕ → ℕ) (G : ℕ) := (range (G-12)).filter fun j => (taps R G 12 j).card ≤ 3
theorem score_eq (R : ℕ → ℕ) (hi : G < 8000) :
    score R G + (low R G).card = G-12 := by
  let m := G-12
  let f (j : ℕ) := (taps R G 12 j).card
  have size (j : ℕ) : f j ≤ 12 :=
    (card_filter_le _ _).trans (card_range _).le
  have cut (b : ℕ) (hb : b ≤ 4) :
      cap 16 m b (roll R G 12) = ∑ j ∈ range m, min (f j) b := by
    have hf (i : ℕ) (_ : i < m) : f i < 2^(16-1) := (size i).trans_lt (by decide)
    have h : (∑ j ∈ range m, min (f j) b) < 2^16-1 := by
      have a : (∑ j ∈ range m, min (f j) b) ≤ ∑ _j ∈ range m, b :=
        sum_le_sum fun _ _ => min_le_right _ _
      rw [sum_const,card_range,smul_eq_mul] at a
      have c := Nat.mul_le_mul_left m hb
      unfold m at *
      omega
    rw [cap_eq (by decide : 0 < 16) hf (hb.trans (by decide)) (roll_eq R G 12),
      Nat.mod_eq_of_lt h]
  have eq : cap 16 m 4 (roll R G 12) + (low R G).card =
      cap 16 m 3 (roll R G 12) + m := by
    rw [cut 4 le_rfl,cut 3 (by decide),low,card_filter]
    have c : m = ∑ _i ∈ range m, 1 := by simp
    change (∑ j ∈ range m, min (f j) 4) + (∑ j ∈ range m, if f j ≤ 3 then 1 else 0) =
      (∑ j ∈ range m, min (f j) 3) + m
    conv_rhs => rhs; rw [c]
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> omega
  have le : (low R G).card ≤ m := (card_filter_le _ _).trans (card_range _).le
  change cap 16 m 4 (roll R G 12) - cap 16 m 3 (roll R G 12) + _ = m
  omega
theorem bad_le (hG : 1199 ≤ G) (rows : ∀ t < 12, GoodRow (G-t) (R (G-t))) :
    (Start.bad G).card ≤ (low R G).card := by
  apply card_le_card_of_injOn (fun d => G-12-d)
  · intro d hd
    obtain ⟨rng,bad⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp rng
    refine mem_filter.mpr ⟨mem_range.mpr (by change G-12-d < G-12; omega),le_trans (card_le_card ?_) bad⟩
    intro t ht
    obtain ⟨lt,ok⟩ := mem_filter.mp ht
    have small := mem_range.mp lt
    rw [show 12-t+(G-12-d)=G-t-d by omega] at ok
    exact Start.hit_iff.mpr ⟨small,(rows t small).hit (by omega) lo (by omega) ok⟩
  · intro d hd e he eq
    have := (mem_Icc.mp (mem_filter.mp hd).1).2
    have := (mem_Icc.mp (mem_filter.mp he).1).2
    change G-12-d=G-12-e at eq
    omega
def check (R : ℕ → ℕ) (G : ℕ) : Bool :=
  Nat.ble (G-12+158) (score R G + (max 1800 (G+1)+2)/3)
theorem single (lo : 1199 ≤ G) (hi : G < 8000)
    (rows : ∀ t < 12, GoodRow (G-t) (R (G-t))) (test : check R G = true) :
    (Start.bad G).card + 157 < (max 1800 (G+1)+2)/3 := by
  have h := bad_le lo rows
  have e := score_eq R hi
  rw [check,Nat.ble_eq] at test
  omega
end RookProof.StartBits
namespace RookProof.RankFold
open Finset StartBits PackedCap
variable {g S A : ℕ}
def ExactPrior (g A : ℕ) : Prop :=
  ∀ k, A.testBit k = true ↔
    ∃ x ∈ Ico 1 g, ∃ y ∈ Ico 1 g, x^2+y^2=g^2+k
theorem ExactPrior.sound (h : ExactPrior g A) : Prior g A := by
  intro x y k px lx py ly eq
  exact (h k).mpr ⟨x,mem_Ico.mpr ⟨px,lx⟩,y,mem_Ico.mpr ⟨py,ly⟩,eq⟩
theorem empty_exact : ExactPrior 1 0 := by
  intro k
  simp
theorem ExactPrior.succ (h : ExactPrior g A) (hs : SquareMask g S) (pg : 0 < g) :
    ExactPrior (g+1) (advance g S A) := by
  intro k
  constructor
  · intro ok
    change ((S ||| A) >>> (2*g+1)).testBit k = true at ok
    rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true,hs,h] at ok
    rcases ok with ⟨d,p,l,e⟩|⟨x,hx,y,hy,e⟩
    · exact ⟨g,mem_Ico.mpr ⟨pg,by omega⟩,d,mem_Ico.mpr ⟨p,by omega⟩,by linarith only [e]⟩
    · obtain ⟨px,lx⟩ := mem_Ico.mp hx
      obtain ⟨py,ly⟩ := mem_Ico.mp hy
      exact ⟨x,mem_Ico.mpr ⟨px,by omega⟩,y,mem_Ico.mpr ⟨py,by omega⟩,by linarith only [e]⟩
  · rintro ⟨x,hx,y,hy,eq⟩
    exact (h.sound.succ hs) x y k (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
      (mem_Ico.mp hy).1 (mem_Ico.mp hy).2 eq
def Mapped (route : ℕ → ℕ) : Prop := ∀ v d : ℕ, 0 < d → d < 8000 →
  (route v).testBit (16*d) = v.testBit (d^2 % radix)
def dense (route : ℕ → ℕ) (g S A : ℕ) :=
  let O := Nat.shiftLeft (StartBits.ones g) 16
  Nat.land O (Nat.xor O (route (fold S A)))
variable {route : ℕ → ℕ}
theorem hit_iff {d : ℕ} (ha : ExactPrior g A) : Mover.hit g d = 1 ↔
    0 < d ∧ d ≤ g ∧ A.testBit (d^2) = false := by
  rw [←Bool.not_eq_true,ha]
  simp [Mover.hit]
theorem dense_bit (perm : Mapped route) (hs : SquareMask g S) (ha : ExactPrior g A)
    (small : g < 8000) (j : ℕ) : (dense route g S A).testBit j = true ↔
      ∃ d, Mover.hit g d = 1 ∧ 16*d=j := by
  let O := StartBits.ones g <<< 16
  have mask : O.testBit j = true ↔ ∃ d, 0 < d ∧ d ≤ g ∧ 16*d=j := by
    rw [show O = StartBits.ones g <<< 16 from rfl,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ones_bit]
    constructor
    · rintro ⟨le,d,lt,e⟩
      exact ⟨d+1,by omega,by omega,by omega⟩
    · rintro ⟨d,p,l,e⟩
      exact ⟨by omega,d-1,by omega,by omega⟩
  change (O &&& (O ^^^ route (fold S A))).testBit j = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true]
  constructor
  · rintro ⟨h,eq⟩
    obtain ⟨d,p,l,rfl⟩ := mask.mp h
    rw [h,perm _ d p (by omega),fold_reads hs small p l] at eq
    exact ⟨d,(hit_iff ha).mpr ⟨p,l,by simpa using eq⟩,rfl⟩
  · rintro ⟨d,h,rfl⟩
    obtain ⟨p,l,off⟩ := (hit_iff ha).mp h
    have ok := mask.mpr ⟨d,p,l,rfl⟩
    rw [ok,perm _ d p (by omega),fold_reads hs small p l,off]
    decide
theorem dense_pack (perm : Mapped route) (hs : SquareMask g S) (ha : ExactPrior g A)
    (small : g < 8000) {m : ℕ} (pad : g < m) :
    dense route g S A = PackedCap.pack 16 m (fun d => Mover.hit g d) := by
  let f (d : ℕ) := decide (Mover.hit g d = 1)
  have feq : (fun d => Mover.hit g d) = fun d => (f d).toNat := by
    funext d
    unfold f Mover.hit
    split <;> rfl
  rw [feq]
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [dense_bit perm hs ha small,bit_word]
  simp only [f,decide_eq_true_eq]
  constructor
  · rintro ⟨d,h,e⟩
    exact ⟨d,((hit_iff ha).mp h).2.1.trans_lt pad,h,e⟩
  · rintro ⟨d,_,h,e⟩
    exact ⟨d,h,e⟩
theorem dense_good (perm : Mapped route) (hs : SquareMask g S) (ha : ExactPrior g A)
    (small : g < 8000) : GoodRow g (dense route g S A) := by
  intro x y d px lx py ly pd ld eq
  rw [←Bool.not_eq_true,dense_bit perm hs ha small]
  rintro ⟨t,h,e⟩
  have off := ((hit_iff ha).mp h).2.2
  rw [show t=d by omega,ha.sound x y _ px lx py ly eq] at off
  contradiction
end RookProof.RankFold
namespace RookProof.RankFold
abbrev Gate := ℕ × ℕ × ℕ
def mux (mask x y : ℕ) := Nat.xor y (Nat.land mask (Nat.xor x y))
def wire : List Gate → ℕ → ℕ
  | [], x => x
  | m::c,x =>
    let z := wire c x
    mux m.2.1 (Nat.shiftRight z m.1) (mux m.2.2 (Nat.shiftLeft z m.1) z)
lemma mux_bit (mask x y j : ℕ) : (mux mask x y).testBit j =
    if mask.testBit j then x.testBit j else y.testBit j := by
  change (y ^^^ (mask &&& (x ^^^ y))).testBit j = _
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor]
  cases mask.testBit j <;> cases x.testBit j <;> cases y.testBit j <;> decide
lemma origin (c : List Gate) (j : ℕ) :
    (∀ x, (wire c x).testBit j = false) ∨ ∃ i, ∀ x, (wire c x).testBit j = x.testBit i := by
  induction c generalizing j with
  | nil => exact Or.inr ⟨j,fun _ => rfl⟩
  | cons g c ih =>
    have sr (x s : ℕ) : (Nat.shiftRight x s).testBit j = x.testBit (s+j) := Nat.testBit_shiftRight x
    have sl (x s : ℕ) : (Nat.shiftLeft x s).testBit j = (decide (j≥s) && x.testBit (j-s)) :=
      Nat.testBit_shiftLeft x
    simp only [wire,mux_bit]
    split
    · simp only [sr]
      exact ih _
    · split
      · simp only [sl]
        by_cases h : j ≥ g.1
        · simp only [decide_eq_true h,Bool.true_and]
          exact ih _
        · exact Or.inl (by simp [h])
      · exact ih j
def tag (b i : ℕ) := if Nat.beq b 14 then true else i.testBit b
/- A periodic bit plane at the input. The extra plane b = 14 is the
   live-wire test. The other planes encode the source index. -/
def bands (b : ℕ) : ℕ → ℕ
  | 0 => if Nat.beq b 14 then 1 else 0
  | h+1 =>
    let m := Nat.shiftLeft 1 h
    let y := bands b h
    let z := if Nat.beq b h then Nat.sub (Nat.shiftLeft 1 m) 1 else y
    Nat.lor y (Nat.shiftLeft z m)

lemma tag_high {h i : ℕ} (hi : i < 2^h) (b : ℕ) :
    tag b (2^h+i) = (if b=h then true else tag b i) := by
  unfold tag
  by_cases k : b=14
  · simp [k]
  simp only [Nat.beq_eq, if_neg k]
  rcases lt_trichotomy b h with low|eq|gt
  · rw [if_neg low.ne, ← Nat.mul_one (2^h), Nat.testBit_two_pow_mul_add 1 hi, if_pos low]
  · subst b
    rw [if_pos rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
    rfl
  · have bd : 2^h + i < 2^b := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) gt
      rw [pow_succ] at this
      omega
    rw [if_neg gt.ne', Nat.testBit_lt_two_pow bd, Nat.testBit_lt_two_pow (show i < 2^b by omega)]

lemma bands_bit (b h j : ℕ) :
    (bands b h).testBit j = true ↔ j < 2^h ∧ tag b j = true := by
  induction h generalizing j with
  | zero =>
    by_cases k : b=14
    · subst b
      change ((2^0 : ℕ).testBit j = true ↔ j < 2^0 ∧ true = true)
      rw [Nat.testBit_two_pow,decide_eq_true_eq,pow_zero,and_iff_left rfl]
      omega
    · simp [bands,tag,k]
      intro iszero
      rw [show j=0 by omega]
      simp
  | succ h ih =>
    rw [bands]
    change ((bands b h ||| ((if Nat.beq b h then (1 <<< (1 <<< h))-1 else bands b h) <<< (1 <<< h)))).testBit j = true ↔ _
    simp only [Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,ih,pow_succ]
    by_cases k : j < 2^h
    · simp [k,not_le.mpr k,show j < 2^h*2 by omega]
    have ge : j ≥ 2^h := by omega
    rw [and_iff_right ge,or_iff_right (fun l => k l.1)]
    by_cases top : j < 2^h*2
    · have sub : j-2^h < 2^h := by omega
      have eq := tag_high sub b
      rw [Nat.add_sub_of_le ge] at eq
      rw [eq]
      by_cases same : b=h <;> simp [same,ih,sub,top]
    · by_cases same : b=h <;> simp [same,ih,top,show ¬j-2^h < 2^h by omega]

/- Store all output addresses once in disjoint 16-bit fields. -/
def addresses : ℕ → ℕ → ℕ
  | 0,a => Nat.lor (Nat.mod (Nat.mul a a) radix) 16384
  | h+1,a =>
    let m := Nat.shiftLeft 1 h
    Nat.lor (addresses h a) (Nat.shiftLeft (addresses h (Nat.add a m)) (Nat.mul 16 m))

lemma addresses_bit (h a j b : ℕ) (hb : b < 15) :
    (addresses h a).testBit (16*j+b) = true ↔
      j < 2^h ∧ tag b ((a+j)^2%radix) = true := by
  induction h generalizing a j with
  | zero =>
    change ((a*a % radix ||| 2^14 : ℕ).testBit (16*j+b) = true ↔ _)
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,pow_zero]
    by_cases z : j=0
    · subst j
      by_cases k : b=14
      · simp [tag,k]
      · simp [tag,k,Ne.symm k,sq]
    · have bound : a*a%radix < 2^(16*j+b) :=
        (Nat.mod_lt _ (by decide : 0<radix)).trans_le
          ((by decide : radix ≤ 2^14).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_lt_two_pow bound]
      simp [show ¬14=16*j+b by omega,show ¬ j<1 by omega]
  | succ h ih =>
    rw [addresses]
    change ((addresses h a ||| (addresses h (a+(1 <<< h)) <<< (16*(1 <<< h)))).testBit (16*j+b) = true ↔ _)
    rw [Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ]
    by_cases k : j < 2^h
    · simp only [k,show ¬16*j+b ≥ 16*2^h by omega,show j<2^(h+1) by rw [pow_succ]; omega,false_and,or_false,true_and]
    rw [or_iff_right (fun l => k l.1),and_iff_right (by omega : 16*j+b ≥ 16*2^h),
      show 16*j+b-16*2^h = 16*(j-2^h)+b by omega,ih,
      show a+2^h+(j-2^h)=a+j by omega]
    exact and_congr_left fun _ => by omega

def verify (c : List Gate) (b : ℕ) : Bool :=
  let o := StartBits.ones 8000
  Nat.beq (Nat.land (wire c (bands b 14)) o) (Nat.land (Nat.shiftRight (addresses 13 0) b) o)

lemma verify_at {c : List Gate} {b d : ℕ} (hb : b<15) (hd : d < 8000) (ok : verify c b = true) :
    (wire c (bands b 14)).testBit (16*d) = true ↔ tag b (d^2 % radix) = true := by
  let o := StartBits.ones 8000
  have h : (wire c (bands b 14) &&& o) = ((addresses 13 0 >>> b) &&& o) := Nat.beq_eq.mp ok
  have e := congrArg (fun t : ℕ => t.testBit (16*d)) h
  have yes : o.testBit (16*d) = true := (StartBits.ones_bit _ _).mpr ⟨d,hd,rfl⟩
  rw [Nat.testBit_and,Nat.testBit_and,yes,Bool.and_true,Bool.and_true] at e
  rw [e,Nat.testBit_shiftRight,Nat.add_comm,addresses_bit _ _ _ _ hb,zero_add]
  exact and_iff_right (by omega)

theorem mapped {c : List Gate} (tests : ∀ b < 15, verify c b = true) : Mapped (wire c) := by
  intro x d _ hd
  have alive := (verify_at (b:=14) (by decide) hd (tests 14 (by decide))).mpr (by rfl)
  rcases origin c (16*d) with die|⟨i,hi⟩
  · rw [die] at alive
    contradiction
  have src (b : ℕ) (u : ℕ) : (bands b 14).testBit u = true ↔
      u < 2^14 ∧ tag b u = true := bands_bit b 14 u
  rw [hi,src] at alive
  have addr : i=d^2%radix := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases low : b < 14
    · have matchTag := verify_at (b:=b) (by omega) hd (tests b (by omega))
      rw [hi,src,and_iff_right alive.1] at matchTag
      apply Bool.eq_iff_iff.mpr
      simpa [tag,show b ≠ 14 by omega] using matchTag
    · have e : i < 2^b := alive.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have f : d^2%radix < 2^b := (Nat.mod_lt _ (by decide : 0 < radix)).trans_le
        ((by decide : radix ≤ 2^14).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_lt_two_pow e,Nat.testBit_lt_two_pow f]
  rw [hi,addr]
end RookProof.RankFold
namespace RookProof.RankFold
namespace Switches

def mark (k : ℕ) := Nat.sub (Nat.shiftLeft 1 k) 1
def repeated (d w b : ℕ) := Nat.mul (mark w) (Nat.div (mark (Nat.shiftLeft 16 d)) (mark b))

def series (h : ℕ) := Nat.div (mark (32*h)) 4294967295
def line : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let b := Nat.shiftLeft 1 k
    let z := line k
    Nat.lor z (Nat.shiftLeft (Nat.add z (Nat.mul b (series b))) (32*b))

def quad : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let b := Nat.shiftLeft 1 k
    let z := quad k
    let u := z+(b*b)*series b+2*b*line k
    Nat.lor z (Nat.shiftLeft u (32*b))

def strip (x : ℕ) :=
  let e := series 16384
  let f := Nat.land e (Nat.shiftRight (x+(65536-16381)*e) 16)
  x - 16381*f

def drop16 : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let y := drop16 k x
    let b := Nat.shiftLeft 16 k
    let mask := Nat.mul (mark (2*b)) (Nat.div (mark 524288) (mark (4*b)))
    Nat.land (Nat.lor y (Nat.shiftRight y b)) mask

def spawn :=
  let z := Nat.land (quad 13) (mark (32*8191))
  let x := Nat.lor z (Nat.shiftLeft (2*z) (32*8190))
  let hi := Nat.land (Nat.shiftRight x 14) (16383*series 16384)
  let lo := Nat.land x (16383*series 16384)
  let tags := strip (strip (lo+3*hi))
  Nat.lor (drop16 14 tags) (Nat.shiftLeft (16381+65536*(16382+65536*16383)) (16*16381))

def squeeze (d : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let y := squeeze d k x
    let t := Nat.shiftLeft 1 k
    Nat.land (Nat.lor y (Nat.shiftRight y (15*t))) (repeated d (2*t) (32*t))

def stage : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let h := stage k
    if Nat.beq (2*(k+1)) (h*(h+1)) then h+1 else h

def dist (k : ℕ) :=
  let n := stage k
  Nat.shiftLeft 1 (n*(n+1)/2-1-k)

def switches (d k v : ℕ) :=
  let cap := Nat.shiftLeft 16 d
  let z := Nat.shiftRight v (16*dist k)
  let m := Nat.div (mark cap) 65535
  let h := Nat.shiftLeft m 15
  let r := Nat.shiftRight (Nat.land (Nat.sub (Nat.add v h) z) h) 15
  let b := Nat.shiftLeft 16 (stage k)
  let descend := if Nat.beq b cap then 0 else Nat.land m (Nat.shiftLeft (repeated d b (2*b)) b)
  let s := 16*dist k
  Nat.land (Nat.xor r descend) (repeated d s (2*s))

def keys (d seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | k+1 =>
    let x := keys d seed k
    let s := 16*dist k
    let r := Nat.land (Nat.xor x (Nat.shiftRight x s)) (Nat.mul 65535 (switches d k x))
    Nat.xor x (Nat.lor r (Nat.shiftLeft r s))

def grid (d seed : ℕ) : ℕ → List Gate
  | 0 => []
  | j+1 =>
    let k := Nat.sub (d*(d+1)/2-1) j
    let a := squeeze d d (switches d k (keys d seed k))
    (dist k,a,Nat.shiftLeft a (dist k)) :: grid d seed j

def widen : ℕ → List Gate
  | 0 => grid 14 spawn 105
  | j+1 =>
    let t := Nat.shiftLeft 1 (Nat.sub 12 j)
    let u := Nat.div (mark 131072) (mark (32*t))
    (15*t,0,Nat.shiftLeft (Nat.mul (mark t) u) (16*t)) :: widen j

end Switches
def cable : List Gate := Switches.widen 13
end RookProof.RankFold


namespace RookProof.RankFold
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def checkedMap : RookProof.Checked ((((verify cable 0 = true ∧ (verify cable 1 = true ∧ verify cable 2 = true)) ∧ ((verify cable 3 = true ∧ verify cable 4 = true) ∧ (verify cable 5 = true ∧ verify cable 6 = true))) ∧ (((verify cable 7 = true ∧ verify cable 8 = true) ∧ (verify cable 9 = true ∧ verify cable 10 = true)) ∧ ((verify cable 11 = true ∧ verify cable 12 = true) ∧ (verify cable 13 = true ∧ verify cable 14 = true))))) := ⟨by decide +kernel⟩
theorem cable_mapped : Mapped (wire cable) := by
  apply mapped
  intro b h
  interval_cases b
  · exact checkedMap.proof.1.1.1
  · exact checkedMap.proof.1.1.2.1
  · exact checkedMap.proof.1.1.2.2
  · exact checkedMap.proof.1.2.1.1
  · exact checkedMap.proof.1.2.1.2
  · exact checkedMap.proof.1.2.2.1
  · exact checkedMap.proof.1.2.2.2
  · exact checkedMap.proof.2.1.1.1
  · exact checkedMap.proof.2.1.1.2
  · exact checkedMap.proof.2.1.2.1
  · exact checkedMap.proof.2.1.2.2
  · exact checkedMap.proof.2.2.1.1
  · exact checkedMap.proof.2.2.1.2
  · exact checkedMap.proof.2.2.2.1
  · exact checkedMap.proof.2.2.2.2
end RookProof.RankFold
namespace RookProof.RankFold
def masks : ℕ → ℕ
  | 0 => 0
  | g+1 => moreSquares g (masks g)
def table : ℕ → ℕ
  | 0 => 0
  | g+1 => advance g (masks g) (table g)
def book (g : ℕ) := dense (wire cable) g (masks g) (table g)
theorem masks_ok (g : ℕ) : SquareMask g (masks g) := by
  induction g with
  | zero =>
    intro k
    simp only [masks,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨t,l,h,_⟩
    omega
  | succ g ih => exact ih.succ
theorem table_ok (g : ℕ) (pos : 0 < g) : ExactPrior g (table g) := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases z : g=0
    · subst g
      exact empty_exact
    · have pg : 0 < g := by omega
      exact (ih pg).succ (masks_ok g) pg
theorem book_eq {g m : ℕ} (pos : 0 < g) (small : g < 8000) (pad : g < m) :
    book g = PackedCap.pack 16 m (fun d => Mover.hit g d) :=
  dense_pack cable_mapped (masks_ok g) (table_ok g pos) small pad
theorem book_good {g : ℕ} (pos : 0 < g) (small : g < 8000) : GoodRow g (book g) :=
  dense_good cable_mapped (masks_ok g) (table_ok g pos) small
end RookProof.RankFold
namespace RookProof.FastPrice
open Finset Edges Rim
variable {l n i j : ℕ} {f g : ℕ → ℕ}
def stencil := Nat.div (Nat.sub (Nat.shiftLeft 1 64000) 1) 4294967295
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => sumTo f j + f j
def thin (v j : ℕ) := (v >>> j) &&& stencil
def tally (rows : ℕ → ℕ) (j : ℕ) := sumTo (fun i => thin (rows i) (16*j)) 115
def fees (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fees x k + (price 14 (k+1)-price 14 k) * thin (x + (127-k)*stencil) 7
def table (rows : ℕ → ℕ) (j : ℕ) := fees (tally rows j) 115
def charge (rows : ℕ → ℕ) (i : ℕ) :=
  (sumTo (fun j => table rows j &&& (4294967295 * thin (rows i) (16*j))) 2) % 4294967295
def largest (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (largest f i) (f i)
def peak (rows : ℕ → ℕ) := largest (charge rows) 115
def word (l : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range l, f i * (2^32)^i
lemma word_zero (f : ℕ → ℕ) : word 0 f = 0 := by simp [word]
lemma word_head (f : ℕ → ℕ) (l : ℕ) :
    word (l+1) f = f 0 + 2^32 * word l (fun i => f (i+1)) := by
  rw [word, sum_range_succ', word, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring
lemma word_mod (hl : f 0 < 2^32) (l : ℕ) :
    word (l+1) f % 2^32 = f 0 := by
  rw [word_head, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
lemma word_div (hl : f 0 < 2^32) (l : ℕ) :
    word (l+1) f / 2^32 = word l (fun i => f (i+1)) := by
  rw [word_head, Nat.add_mul_div_left _ _ (by decide : 0 < 2^32),
    Nat.div_eq_of_lt hl, zero_add]
lemma ext32 {a b : ℕ} (low : a%2^32=b%2^32) (high : a/2^32=b/2^32) : a=b := by
  have x := Nat.mod_add_div a (2^32)
  have y := Nat.mod_add_div b (2^32)
  rw [low,high] at x
  exact x.symm.trans y
lemma word_and (hf : ∀ i, f i < 2^32) (hg : ∀ i, g i < 2^32) (l : ℕ) :
    word l f &&& word l g = word l (fun i => f i &&& g i) := by
  induction l generalizing f g with
  | zero => simp [word_zero]
  | succ l ih =>
    have low : f 0 &&& g 0 < 2^32 := Nat.and_lt_two_pow _ (hg 0)
    apply ext32
    · rw [Nat.and_mod_two_pow, word_mod (hf 0), word_mod (hg 0),word_mod low]
    · rw [Nat.and_div_two_pow, word_div (hf 0),word_div (hg 0), word_div low]
      exact ih (fun i => hf (i+1)) (fun i => hg (i+1))
lemma mask_eq : stencil = word 2000 (fun _ => 1) :=
  PackedCap.shifted (by decide : 0<32) 2000
def bit (x i : ℕ) := if x.testBit i then 1 else 0
lemma bit_small (x i : ℕ) : bit x i ≤ 1 := by unfold bit; split <;> decide
lemma word_pick (x l : ℕ) :
    x &&& word l (fun _ => 1) = word l (fun i => bit x (32*i)) := by
  induction l generalizing x with
  | zero => simp [word_zero]
  | succ l ih =>
    have low : bit x (32*0) < 2^32 := by have := bit_small x (32*0); omega
    have one : 1 < 2^32 := by decide
    apply ext32
    · rw [Nat.and_mod_two_pow,word_mod one,word_mod (f:=fun i => bit x (32*i)) low,Nat.and_one_is_mod]
      simp only [bit,mul_zero,Nat.testBit_zero,decide_eq_true_eq]
      split <;> omega
    · rw [Nat.and_div_two_pow,word_div one,word_div (f:=fun i => bit x (32*i)) low,ih]
      unfold word
      apply sum_congr rfl
      intro i _
      simp only [bit,Nat.testBit_div_two_pow,mul_add,mul_one]
lemma thin_eq (x j : ℕ) : thin x j = word 2000 (fun i => bit x (j+32*i)) := by
  simp only [thin,mask_eq,word_pick,bit,Nat.testBit_shiftRight]
lemma word_add (f g : ℕ → ℕ) (l : ℕ) :
    word l f + word l g = word l (fun i => f i + g i) := by
  simp only [word,add_mul,sum_add_distrib]
lemma word_mul (a : ℕ) (f : ℕ → ℕ) (l : ℕ) :
    a * word l f = word l (fun i => a*f i) := by
  simp only [word,mul_sum,mul_assoc]
lemma sumTo_eq (f : ℕ → ℕ) (l : ℕ) : sumTo f l = ∑ i ∈ range l, f i := by
  induction l with
  | zero => simp [sumTo]
  | succ l ih => rw [sumTo,ih,sum_range_succ]
lemma tally_eq (rows : ℕ → ℕ) (j : ℕ) :
    tally rows j = word 2000 (fun i => ∑ r ∈ range 115, bit (rows r) (16*j+32*i)) := by
  simp only [tally,sumTo_eq,thin_eq,word,sum_mul]
  rw [sum_comm]
lemma word_congr {f g : ℕ → ℕ} (eq : ∀ i < l, f i = g i) : word l f = word l g := by
  exact sum_congr rfl fun i h => by rw [eq i (mem_range.mp h)]
lemma word_bit (hf : ∀ i, f i < 2^32) (hi : i<l) (hj : j<32) :
    bit (word l f) (j+32*i) = bit (f i) j := by
  induction l generalizing i f with
  | zero => omega
  | succ l ih =>
    rw [word_head,add_comm (f 0)]
    cases i with
    | zero =>
      simp only [bit,Nat.testBit_two_pow_mul_add _ (hf 0),mul_zero,add_zero,if_pos hj]
    | succ i =>
      have lt : ¬ j+32*(i+1)<32 := by omega
      have eq : j+32*(i+1)-32=j+32*i := by omega
      have h := ih (i:=i) (f:=fun t => f (t+1)) (fun t => hf (t+1)) (by omega)
      simp only [bit,Nat.testBit_two_pow_mul_add _ (hf 0),if_neg lt,eq]
      exact h
lemma digit_test {x k : ℕ} (hx : x ≤ 115) (hk : k < 115) :
    bit (x + (127-k)) 7 = if k<x then 1 else 0 := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega
lemma threshold {k : ℕ} (hf : ∀ i, f i ≤ 115) (hk : k<115) :
    thin (word 2000 f+(127-k)*stencil) 7 =
      word 2000 (fun i => if k < f i then 1 else 0) := by
  rw [thin_eq,mask_eq,word_mul,word_add]
  simp only [Nat.mul_one]
  apply word_congr
  intro i hi
  have small : ∀ x, f x + (127-k) < 2^32 := by
    intro x
    have := hf x
    omega
  rw [word_bit small hi (by decide)]
  exact digit_test (hf i) hk
lemma price_mono {k : ℕ} (hk : k < 115) : price 14 k ≤ price 14 (k+1) := by
  have tab : ∀ i : Fin 115, price 14 i.val ≤ price 14 (i.val+1) := by decide +kernel
  exact tab ⟨k,hk⟩
lemma price_max {k : ℕ} (hk : k ≤ 115) : price 14 k ≤ 4096 := by
  have tab : ∀ i : Fin 116, price 14 i.val ≤ 4096 := by decide +kernel
  exact tab ⟨k,by omega⟩
lemma fees_eq {k : ℕ} (hf : ∀ i, f i ≤ 115) (hk : k ≤ 115) :
    fees (word 2000 f) k = word 2000 (fun i => price 14 (min (f i) k)) := by
  induction k with
  | zero =>
    have h : price 14 0 = 0 := by decide
    simp [fees,word,h]
  | succ k ih =>
    have small : k < 115 := by omega
    rw [fees,ih (by omega),threshold hf small,word_mul,word_add]
    apply word_congr
    intro i _
    by_cases gt : k < f i
    · rw [if_pos gt,min_eq_right gt.le,min_eq_right gt,Nat.mul_one]
      have := price_mono small
      omega
    · rw [if_neg gt,min_eq_left (by omega),min_eq_left (by omega),Nat.mul_zero,Nat.add_zero]
def col (rows : ℕ → ℕ) (d : ℕ) := ∑ r ∈ range 115, bit (rows r) (16*d)
def paid (rows : ℕ → ℕ) (i d : ℕ) := bit (rows i) (16*d) * price 14 (col rows d)
lemma col_le (rows : ℕ → ℕ) (d : ℕ) : col rows d ≤ 115 := by
  calc
    _ ≤ ∑ _r ∈ range 115, 1 := sum_le_sum fun _ _ => bit_small _ _
    _ = _ := by simp
lemma paid_le (rows : ℕ → ℕ) (i d : ℕ) : paid rows i d ≤ 4096 :=
  (Nat.mul_le_mul (bit_small _ _) (price_max (col_le _ _))).trans (by decide)
lemma table_eq (rows : ℕ → ℕ) (j : ℕ) :
    table rows j = word 2000 (fun k => price 14 (col rows (j+2*k))) := by
  rw [table,tally_eq]
  simp only [show ∀ j k : ℕ, 16*j+32*k = 16*(j+2*k) from fun j k => by omega]
  let f := fun k => col rows (j+2*k)
  have hf : ∀ k, f k ≤ 115 := fun k => col_le _ _
  exact (fees_eq hf (le_refl 115)).trans
    (word_congr fun i _ => by rw [min_eq_left (hf i)])
lemma paid_word (rows : ℕ → ℕ) (i j : ℕ) :
    table rows j &&& (4294967295 * thin (rows i) (16*j)) =
      word 2000 (fun k => paid rows i (j+2*k)) := by
  rw [table_eq,thin_eq,word_mul]
  have small (k : ℕ) : price 14 (col rows (j+2*k)) < 2^32 := by
    have := price_max (col_le rows (j+2*k))
    omega
  have lo (k : ℕ) : 4294967295 * bit (rows i) (16*j+32*k) < 2^32 := by
    have := bit_small (rows i) (16*j+32*k)
    omega
  rw [word_and small lo]
  apply word_congr
  intro k _
  unfold paid bit
  rw [show 16*(j+2*k) = 16*j+32*k by omega]
  split
  · rw [Nat.mul_one,Nat.one_mul]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (small k)
  · simp
lemma residue (f : ℕ → ℕ) (l : ℕ) :
    word l f % 4294967295 = (∑ i ∈ range l, f i) % 4294967295 := by
  induction l generalizing f with
  | zero => simp [word_zero]
  | succ l ih =>
    rw [word_head, sum_range_succ']
    have h := ih (fun i => f (i+1))
    omega
lemma sum_word (f : ℕ → ℕ → ℕ) :
    ∑ j ∈ range 2, word 2000 (f j) =
    word 2000 (fun k => ∑ j ∈ range 2, f j k) := by
  simp only [word,sum_mul]
  rw [sum_comm]
lemma group_by (f : ℕ → ℕ) (l : ℕ) :
    (∑ k ∈ range l, ∑ j ∈ range 2, f (j+2*k)) = ∑ d ∈ range (2*l), f d := by
  rw [← sum_product']
  refine sum_bij (fun p _ => p.2+2*p.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product,mem_range] at hp
    exact mem_range.mpr (by omega)
  · intro p hp q hq eq
    simp only [mem_product,mem_range] at hp hq
    exact Prod.ext (by omega) (by omega)
  · intro d hd
    have := mem_range.mp hd
    refine ⟨(d/2,d%2),?_,?_⟩
    · simp only [mem_product,mem_range]
      omega
    · exact Nat.mod_add_div d 2
  · intro p _
    rfl
lemma group (f : ℕ → ℕ) :
    (∑ k ∈ range 2000, ∑ j ∈ range 2, f (j+2*k)) = ∑ d ∈ range 4000, f d :=
  group_by f 2000
lemma charge_eq_sum (rows : ℕ → ℕ) (i : ℕ) :
    charge rows i = ∑ d ∈ range 4000, paid rows i d := by
  have small : (∑ d ∈ range 4000, paid rows i d) < 4294967295 := by
    calc
      _ ≤ ∑ _d ∈ range 4000, 4096 := sum_le_sum fun _ _ => paid_le _ _ _
      _ < 4294967295 := by rw [sum_const,card_range,smul_eq_mul]; decide
  simp only [charge,sumTo_eq,paid_word]
  rw [sum_word (fun j k => paid rows i (j+2*k)),residue,group,Nat.mod_eq_of_lt small]
lemma largest_le (f : ℕ → ℕ) (l v : ℕ) :
    largest f l ≤ v ↔ ∀ i < l, f i ≤ v := by
  induction l with
  | zero => simp [largest]
  | succ l ih =>
    rw [largest,max_le_iff,ih]
    constructor
    · rintro ⟨lo,eq⟩ i h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|rfl
      · exact lo _ lt
      · exact eq
    · intro h
      exact ⟨fun i l => h i (by omega),h _ (by omega)⟩
def passes (n : ℕ) (rows : ℕ → ℕ) :=
  4096*5050 + 51*peak rows < 4096*34*(half n-1)
instance (n : ℕ) (rows : ℕ → ℕ) : Decidable (passes n rows) := by
  unfold passes
  infer_instance
open RankFold
def cut (data : ℕ → ℕ) (n i : ℕ) :=
  let m := StartBits.ones (n/2)
  let g := n-1-i
  Nat.land m (Nat.xor m (Nat.shiftRight (data g) (16*(g-n/2))))
lemma cut_bit (data : ℕ → ℕ) (n i s : ℕ) :
    (cut data n i).testBit (16*s) = true ↔
      s < n/2 ∧ (data (n-1-i)).testBit (16*(n-1-i-n/2+s)) ≠ true := by
  let m := StartBits.ones (n/2)
  let g := n-1-i
  have eq : m.testBit (16*s) = true ↔ s < n/2 := by
    unfold m
    rw [StartBits.ones_bit]
    constructor
    · rintro ⟨d,h,e⟩
      omega
    · intro h
      exact ⟨s,h,rfl⟩
  change (m &&& (m ^^^ (data g >>> (16*(g-n/2))))).testBit (16*s) = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,Bool.and_eq_true,eq,←mul_add]
  by_cases h : s<n/2
  · rw [eq.mpr h]
    simp [g]
  · simp [h]
lemma book_bit {g d : ℕ} (pos : 0 < g) (small : g < 8000) :
    (book g).testBit (16*d) = true ↔ Mover.hit g d = 1 := by
  unfold book
  rw [dense_bit cable_mapped (masks_ok g) (table_ok g pos) small]
  constructor
  · rintro ⟨t,h,e⟩
    rwa [show d=t by omega]
  · intro h
    exact ⟨d,h,rfl⟩
lemma hit_rank {g d : ℕ} (pos : 0 < d) (lt : d < g) (small : g < 8000)
    (eq : g+i+1=n) :
    (book g).testBit (16*(g-d)) = true ↔ ranked n d i := by
  constructor
  · intro h
    rw [←eq]
    exact (book_good (g:=g) (by omega) small).hit rfl pos lt h
  · intro h
    rw [book_bit (by omega) small]
    unfold Mover.hit
    refine if_pos ⟨by omega,by omega,?_⟩
    intro x hx y hy e
    obtain ⟨px,lx⟩ := mem_Ico.mp hx
    obtain ⟨py,ly⟩ := mem_Ico.mp hy
    have same : (n:ℤ) - 1 - i = (g:ℤ) := by omega
    have rep : (x:ℤ)^2+(y:ℤ)^2 = label n d i := by
      rw [label,same,←Nat.cast_sub lt.le]
      exact_mod_cast e
    have := h x y (by omega) (by omega) rep
    rw [same,abs_of_nonneg (by omega),abs_of_nonneg (by omega)] at this
    omega
/- Within [a,b), the row g = n-1-i has index b-1-n+i in the common table.
   Use d ↦ (b-1)/2-d as the common column. Extra misses can only raise the
   upper bound, since the price is increasing. -/
def stack (r : ℕ → ℕ) (a b i : ℕ) :=
  if Nat.blt i (99+(b-a)) then cut r (b-1) i else 0

theorem stacked {r : ℕ → ℕ} {a b : ℕ}
    (exactRow : ∀ g, 1188 ≤ g → g < 8000 → r g = book g)
    (lo : 1800 ≤ a) (hi : b ≤ 8001) (short : b ≤ a+16)
    (left : a ≤ n) (right : n < b)
    (test : passes n (stack r a b)) : margin n := by
  let rows := stack r a b
  let pos := fun i => b-1-n+i
  let idx := fun d => (b-1)/2-d
  have inside (i : ℕ) (ii : i<100) : pos i < 115 ∧ pos i < 99+(b-a) := by
    unfold pos
    omega
  have sees (d : ℕ) (hd : d ∈ lengths n) (i : ℕ) (hm : i ∈ misses n d) :
      bit (rows (pos i)) (16*idx d) = 1 := by
    obtain ⟨ip,h⟩ := (miss_iff i n d).mp hm
    obtain ⟨dl,dh⟩ := mem_Ico.mp hd
    have lt := Nat.blt_eq.mpr (inside i ip).2
    unfold bit rows stack
    rw [if_pos lt]
    apply if_pos
    rw [cut_bit]
    have same : b-1-1-pos i = n-1-i := by unfold pos; omega
    rw [same,exactRow _ (by omega) (by omega)]
    refine ⟨by unfold idx; omega,?_⟩
    rw [show n-1-i-(b-1)/2+idx d = n-1-i-d by unfold idx; omega]
    exact fun hit => h ((hit_rank (g:=n-1-i) (i:=i) (by omega) (by omega)
      (by omega) (by omega)).mp hit)
  have dominates (d : ℕ) (hd : d ∈ lengths n) :
      (misses n d).card ≤ col rows (idx d) := by
    have sub : (misses n d).image pos ⊆ range 115 := by
      intro j hj
      obtain ⟨i,hm,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (inside i ((miss_iff i n d).mp hm).1).1
    have inj : Set.InjOn pos ↑(misses n d) := by
      intro x _ y _ eq
      exact Nat.add_left_cancel eq
    calc
      _ = ∑ _i ∈ misses n d, 1 := by simp
      _ = ∑ i ∈ (misses n d).image pos, bit (rows i) (16*idx d) := by
            rw [sum_image inj]
            exact sum_congr rfl fun i hm => (sees d hd i hm).symm
      _ ≤ col rows (idx d) := sum_le_sum_of_subset sub
  have sub : (lengths n).image idx ⊆ range 4000 := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨dl,dh⟩ := mem_Ico.mp hd
    exact mem_range.mpr (by unfold idx; omega)
  have inj : Set.InjOn idx ↑(lengths n) := by
    intro d hd e he eq
    obtain ⟨_,dh⟩ := mem_Ico.mp hd
    obtain ⟨_,eh⟩ := mem_Ico.mp he
    unfold idx at eq
    omega
  refine ⟨peak rows,?_,test⟩
  intro i hi'
  have cap : charge rows (pos i) ≤ peak rows :=
    (largest_le _ _ _).mp (le_refl (peak rows)) _ (inside i (mem_range.mp hi')).1
  apply le_trans _ cap
  rw [charge_eq_sum]
  apply le_trans _ (sum_le_sum_of_subset (f:=paid rows (pos i)) sub)
  rw [sum_image inj]
  apply sum_le_sum
  intro d hd
  by_cases hm : i ∈ misses n d
  · rw [if_pos hm,paid,sees d hd i hm,one_mul]
    have mono (x y : ℕ) (le : x ≤ y) (hy : y ≤ 115) : price 14 x ≤ price 14 y := by
      induction y, le using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih => exact (ih (by omega)).trans (price_mono (by omega))
    exact mono _ _ (dominates d hd) (col_le _ _)
  · rw [if_neg hm]
    exact Nat.zero_le _
end RookProof.FastPrice

namespace RookProof.Mover
open Finset
variable {V : ℕ → ℕ → ℕ} {a k l n : ℕ}
def windowPrefix (V : ℕ → ℕ → ℕ) (a i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (windowPrefix V a i j) (V (Nat.add a j) i)
def windowEvery (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => windowEvery f j && f j
def windowMass (n : ℕ) := Nat.max (Nat.add (Nat.div n 5) 450) (Nat.div n 3)
def window (V : ℕ → ℕ → ℕ) (a k : ℕ) : Bool :=
  windowEvery (fun i => windowEvery (fun j =>
    Nat.blt (Nat.add (windowPrefix V (Nat.sub a 40) i (Nat.add j 40)) 117428)
      (Nat.add (Nat.add (windowPrefix V (Nat.sub a 40) i j) (Nat.mul 212 (windowMass (Nat.add a j)))) (Nat.mul 8 (O i)))) k) 22
theorem windowPrefix_eq (V : ℕ → ℕ → ℕ) (a i k : ℕ) :
    windowPrefix V a i k = ∑ u ∈ Ico a (a+k), V u i := by
  induction k with
  | zero => simp [windowPrefix]
  | succ k ih =>
    rw [windowPrefix, ih, ← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right a k)]
    simp only [Nat.add_eq]
theorem windowEvery_iff (f : ℕ → Bool) (k : ℕ) :
    windowEvery f k = true ↔ ∀ j < k, f j = true := by
  induction k with
  | zero => simp [windowEvery]
  | succ k ih =>
    rw [windowEvery, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,last⟩ j hj
      by_cases e : j = k
      · rwa [e]
      exact h j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega),h k (by omega)⟩
theorem window_iff (V : ℕ → ℕ → ℕ) (a k : ℕ) (ha : 40 ≤ a) :
    window V a k = true ↔ ∀ n, a ≤ n → n < a+k → ∀ i < 22,
      (∑ u ∈ Ico (n-40) n, V u i) + 117428 < 212 * windowMass n + 8 * O i := by
  have step (i j : ℕ) :
      windowPrefix V (a-40) i (j+40) = windowPrefix V (a-40) i j +
        ∑ u ∈ Ico (a+j-40) (a+j), V u i := by
    rw [windowPrefix_eq,windowPrefix_eq,show a-40+(j+40)=a+j by omega,
      show a-40+j=a+j-40 by omega]
    exact (sum_Ico_consecutive (fun u => V u i) (by omega : a-40 ≤ a+j-40)
      (by omega : a+j-40 ≤ a+j)).symm
  simp only [window,windowEvery_iff,Nat.blt_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,step,
    Nat.add_assoc,Nat.add_lt_add_iff_left]
  constructor
  · intro h n hlo hhi i hi
    have b := h i hi (n-a) (by omega)
    rwa [show a+(n-a)=n by omega] at b
  · intro h i hi j hj
    exact h (a+j) (by omega) (by omega) i hi
theorem window_charge : (∑ x ∈ range 22, O x) = 58102 := by
  norm_num [sum_range_succ,O]
theorem window_scalar {t m v : ℕ} (hm : 2 ≤ m) (b : t + 117428 < 212*m + 8*v) :
    t + 2*58102 + 36*(3*(m-2)+40) < 320*m + 8*v := by
  linarith only [b, Nat.sub_add_cancel hm]
theorem window_spec
    (eq : ∀ u, 1760 ≤ u → u < 8000 → ∀ i < 22, V u i = B 22 4 4 i i u)
    (ok : window V a k = true) (ha : 40 ≤ a)
    (lo : 1800 ≤ n) (hi : n ≤ 8000) (left : a ≤ n) (right : n < a+k) :
    single22 n (max (n/5+450) (n/3)) := by
  intro i hi'
  have h := (window_iff V a k ha).mp ok n left right i hi'
  have same : (∑ u ∈ Ico (n-40) n, V u i) =
      ∑ u ∈ Ico (n-40) n, B 22 4 4 i i u := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hl,hr⟩ := mem_Ico.mp hu
    exact eq u (by omega) (by omega) i hi'
  rw [same] at h
  rw [window_charge]
  exact window_scalar (le_trans (le_trans (by decide : 2 ≤ 450) (Nat.le_add_left 450 (n/5)))
    (le_max_left _ (n/3))) h
end RookProof.Mover
namespace RookProof.RankFold
def tree (a n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    if Nat.ble n 1 then 1 else
    let m := Nat.div n 2
    let b := Nat.add a m
    Nat.lor (tree a m k) (Nat.shiftLeft (tree b (Nat.sub n m) k)
      (Nat.sub (Nat.mul b b) (Nat.mul a a)))
def sqTable (g : ℕ) := if Nat.beq g 0 then 0 else Nat.shiftLeft (tree 1 g 13) 1
def launch (hi bias a b r : ℕ) :=
  let z := Nat.mul a b
  let p := Nat.land (Nat.add z bias) hi
  Nat.shiftLeft (Nat.shiftRight p 15) r
def ones8 (m : ℕ) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 m)) 1) 255
def slice8 (S O r : ℕ) := Nat.land (Nat.shiftRight S r) O
def launch8 (hi bias a b r : ℕ) :=
  let z := Nat.mul a b
  let p := Nat.land (Nat.add z bias) hi
  Nat.shiftLeft (Nat.shiftRight p 7) r
def seed (g : ℕ) :=
  let S := sqTable (g-1)
  let m := Nat.add (Nat.div (Nat.mul g g) 8) 1
  let O := ones8 m
  let P := ones8 (2*m)
  let hi := Nat.shiftLeft P 7
  let bias := Nat.mul 127 P
  let x := slice8 S O 0
  let y := slice8 S O 1
  let z := slice8 S O 4
  let s := Nat.lor (launch8 hi bias x x 0) (launch8 hi bias x y 1)
  let s := Nat.lor s (launch8 hi bias y y 2)
  let s := Nat.lor s (launch8 hi bias x z 4)
  let s := Nat.lor s (launch8 hi bias y z 5)
  let s := Nat.lor s (launch8 hi bias z z 8)
  Nat.shiftRight s (Nat.mul g g)
end RookProof.RankFold
namespace RookProof.RankFold

def tailSquares (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => Nat.lor (tailSquares g t) (Nat.shiftLeft 1 (Nat.sub ((g+t)*(g+t)) (g*g)))

def tailPrior (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => Nat.lor (tailPrior g t)
    (Nat.shiftLeft (tailSquares g (t+1)) (Nat.sub ((g+t)*(g+t)) (g*g)))

def advanceLow (a S B : ℕ) : ℕ → ℕ
  | 0 => B
  | i+1 => advance (a+i) S (advanceLow a S B i)

def left (g i : ℕ) := Nat.add g (Nat.mul 30 i)

def resetS (g : ℕ) : ℕ → ℕ
  | 0 => sqTable (g-1)
  | i+1 =>
    let a := left g i
    Nat.lor (resetS g i) (Nat.shiftLeft (tailSquares a 30) (Nat.mul a a))

def resetA (g : ℕ) : ℕ → ℕ
  | 0 => seed g
  | i+1 =>
    let a := left g i
    let b := a+30
    let p := Nat.sub (2*a*a) (b*b)
    Nat.lor (advanceLow a (resetS g i) (resetA g i) 30)
      (Nat.shiftLeft (tailPrior a 30) p)

def jumpCore (g v j i : ℕ) :=
  let S := resetS g i
  dense (wire cable) v S (advanceLow (left g i) S (resetA g i) j)
def normalized (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => F 0
  | i+1 => F (i+1)

def jump (g v : ℕ) :=
  normalized (jumpCore g v (Nat.mod (Nat.sub v g) 30)) (Nat.div (Nat.sub v g) 30)
end RookProof.RankFold


namespace RookProof.RankFold
def window (g v : ℕ) := if Nat.ble 1188 g then jump g v else book v
end RookProof.RankFold
namespace RookProof.Booklet
open RankFold
def width (a : ℕ) := if Nat.ble 4000 a then 16 else if Nat.ble 3000 a then 10
  else if Nat.ble 2300 a then 2 else 4
def Extra (r : ℕ → ℕ) (a k : ℕ) : Bool :=
  let w := width a
  Mover.windowEvery (fun i =>
    let s := a+w*i
    let t := min (a+k) (s+w)
    Mover.windowEvery (fun j => decide (FastPrice.passes (s+j) (FastPrice.stack r s t))) (t-s))
    (k/w+1)
def light (r : ℕ → ℕ) (a k : ℕ) : Bool :=
  Mover.windowEvery (fun j => StartBits.check r (Nat.sub (Nat.add a j) 1)) k
def full (r : ℕ → ℕ) (a k : ℕ) : Bool :=
  light r a k && Mover.window (Score22.value r) a k &&
    Extra r a k
def Ready (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b →
    (Start.bad (n-1)).card + 157 < (max 1800 n+2)/3 ∧
    (6800 ≤ n → Mover.single22 n (max (n/5+450) (n/3)) ∧ Rim.margin n)
def Exact (r : ℕ → ℕ) : Prop := ∀ g, 1188 ≤ g → g < 8000 → r g = book g
variable {r : ℕ → ℕ} {a b c k n : ℕ}
theorem Ready.join (l : Ready a b) (h : Ready b c) : Ready a c := by
  intro n lo hi
  by_cases small : n < b
  · exact l n lo small
  · exact h n (by omega) hi
theorem smallOK (le : 1200 ≤ n) (hi : n ≤ 8000) (e : Exact r)
    (test : StartBits.check r (n-1) = true) :
    (Start.bad (n-1)).card + 157 < (max 1800 n+2)/3 := by
  have good (t : ℕ) (s : t < 12) : GoodRow (n-1-t) (r (n-1-t)) := by
    rw [e _ (by omega) (by omega)]
    exact book_good (by omega) (by omega)
  have h := StartBits.single (by omega : 1199 ≤ n-1) (by omega) good test
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
theorem extraOK (lo : 1800 ≤ a) (hi : a+k ≤ 8001) (e : Exact r)
    (test : Extra r a k = true) (left : a ≤ n) (right : n < a+k) : Rim.margin n := by
  let w := width a
  have bounds : 0 < w ∧ w ≤ 16 := by unfold w width; split_ifs <;> decide
  let i := (n-a)/w
  let s := a+w*i
  let t := min (a+k) (s+w)
  have eq : (n-a)%w + w*i = n-a := Nat.mod_add_div _ _
  have lt : (n-a)%w < w := Nat.mod_lt _ bounds.1
  have pos : s ≤ n := by unfold s; omega
  have high : n < t := by unfold t s; omega
  have small : i < k/w+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  unfold Extra at test
  dsimp only at test
  have test' := ((Mover.windowEvery_iff _ _).mp test) i small
  have ok := ((Mover.windowEvery_iff _ _).mp test') (n-s) (show n-s < t-s by omega)
  change decide (FastPrice.passes (s+(n-s)) (FastPrice.stack r s t)) = true at ok
  rw [Nat.add_sub_of_le pos] at ok
  exact FastPrice.stacked (a:=s) (b:=t) e (by unfold s; omega)
    (by unfold t; omega) (by unfold t; omega) pos high (of_decide_eq_true ok)
theorem lightOK (lo : 1200 ≤ a) (hi : a+k ≤ 6800) (e : Exact r)
    (test : light r a k = true) : Ready a (a+k) := by
  intro n left right
  refine ⟨smallOK (by omega) (by omega) e ?_, by omega⟩
  unfold light at test
  rw [Mover.windowEvery_iff] at test
  have t := test (n-a) (by omega)
  simpa only [Nat.add_eq,Nat.sub_eq,Nat.add_sub_of_le left] using t
theorem fullOK (lo : 1800 ≤ a) (hi : a+k ≤ 8001) (e : Exact r)
    (test : full r a k = true) : Ready a (a+k) := by
  simp only [full, light,Bool.and_eq_true,Mover.windowEvery_iff] at test
  obtain ⟨⟨l,w⟩,x⟩ := test
  intro n left right
  constructor
  · apply smallOK (by omega) (by omega) e
    simpa only [Nat.add_eq,Nat.sub_eq,Nat.add_sub_of_le left] using l (n-a) (by omega)
  intro le
  have eq : Score22.Rows r := by
    intro g low high
    rw [e g (by omega) high]
    exact book_eq (by omega) high high
  refine ⟨Mover.window_spec (Score22.value_eq eq) w (by omega) (by omega) (by omega) left right,
    extraOK lo hi e x left right⟩
def force (data : ℕ → ℕ) : ℕ → ℕ
  | 0 => data 0
  | g+1 => data (g+1)
theorem force_eq (r : ℕ → ℕ) : force r = r := by
  funext g
  cases g <;> rfl
def clip (a g : ℕ) : ℕ := if Nat.ble a g then RankFold.window a g else book g
theorem clip_exact {a : ℕ}
    (same : ∀ v, a ≤ v → v < 8000 → RankFold.window a v = book v) :
    Exact (force (clip a)) := by
  rw [force_eq]
  intro g _ hi
  unfold clip
  split
  next h => exact same _ (Nat.ble_eq.mp h) hi
  next => rfl
theorem start_ready (low : 6800 ≤ n) (high : n < 8001) (all : Ready 4533 8001) : Start.bound n := by
  intro g lo hi
  exact (all (g+1) (by omega) (by omega)).1
end RookProof.Booklet
namespace RookProof.Booklet
def Compatible : Prop :=
  ∀ g, 1188 ≤ g → ∀ v, g ≤ v → v < 8000 → RankFold.window g v = RankFold.book v
theorem early {a k : ℕ} (h : light (force (clip (a-12))) a k = true)
    (lo : 1200 ≤ a) (hi : a+k ≤ 6800) (ok : Compatible) : Ready a (a+k) :=
  lightOK lo hi (clip_exact (ok _ (by omega))) h
theorem later {a k : ℕ} (h : full (force (clip (a-100))) a k = true)
    (lo : 1800 ≤ a) (hi : a+k ≤ 8001) (ok : Compatible) : Ready a (a+k) :=
  fullOK lo hi (clip_exact (ok _ (by omega))) h
end RookProof.Booklet
namespace RookProof.Rim
open OMA.S_oeis_a320574 Finset Edges
variable {n : ℕ}
theorem middle_single {p : Equiv.Perm (Fin n)} (hn : 1800 ≤ n) (hi : n ≤ 8000)
    (low : 6800 ≤ n) (high : n < 8001) (all : Booklet.Ready 4533 8001) (best : p ∈ opt n)
    (mass : p⁻¹=p → n ≤ 3*(moving p).card)
    (linear : p⁻¹=p → n ≤ 3375 → n/5+450 ≤ (moving p).card) : p⁻¹ ≠ p := by
  intro hp
  have start := Booklet.start_ready low high all
  obtain ⟨row,clear⟩ := (all n (by omega) (by omega)).2 low
  have third := mass hp
  have bound : n/5+450 ≤ (moving p).card := by
    by_cases cut : n ≤ 3375
    · exact linear hp cut
    · omega
  have more : n ≤ 2484 → 3*n ≤ 8*(moving p).card := by omega
  have count : max (n/5+450) (n/3) ≤ (moving p).card := by omega
  have few := Mover.excludeSingle22 hn hi hp best count row
  have foot : FootBounds p := foot_complete hn hp
  have ordered {r : Bool} {i j : Fin n} (left : first p r i) (right : first p (!r) j)
      (lt : depth r i ≤ depth (!r) j) :
      balanced (depth r i) (depth (!r) j) (band p r 100).card (band p (!r) 100).card := by
    have near := Start.bound_first hn hi hp best third start left right lt
    exact width_product hn hp best foot few left right lt near.2
  have pos : 0 < (moving p).card := by omega
  obtain ⟨x,fx⟩ := first_exists pos false
  obtain ⟨y,fy⟩ := first_exists pos true
  apply exclude hn hp best third more clear fx fy
  rcases le_total (depth false x) (depth true y) with h|h
  · exact ordered fx fy h
  · exact flip (ordered fy fx h)
end RookProof.Rim

namespace RookProof.RankFold
open Finset PackedCap StartBits
lemma tree_bit {a n h : ℕ} (pos : 0 < n) (size : n ≤ 2^h) (i : ℕ) :
    (tree a n h).testBit i = true ↔ ∃ t, a ≤ t ∧ t < a+n ∧ t^2 = a^2+i := by
  have leaf (a i : ℕ) : (1:ℕ).testBit i = true ↔ ∃ t, a ≤ t ∧ t < a+1 ∧ t^2=a^2+i := by
    rw [←pow_zero (2:ℕ),Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro e
      exact ⟨a,le_rfl,by omega,by omega⟩
    · rintro ⟨t,p,l,e⟩
      rw [show t=a by omega] at e
      omega
  induction h generalizing a n i with
  | zero => rw [pow_zero] at size; rw [show n=1 by omega,tree,leaf]
  | succ h ih =>
    by_cases sm : n ≤ 1
    · rw [show n=1 by omega,tree]
      exact leaf _ _
    rw [tree,if_neg (by simpa only [Nat.ble_eq] using sm : ¬ Nat.ble n 1 = true)]
    change ((tree a (n/2) h ||| (tree (a+n/2) (n-n/2) h <<< ((a+n/2)*(a+n/2)-a*a)))).testBit i =
      true ↔ _
    rw [pow_succ] at size
    have h1 := ih (a:=a) (n:=n/2) (by omega) (by omega) i
    have h2 := ih (a:=a+n/2) (n:=n-n/2) (by omega) (by omega) (i - ((a+n/2)^2-a^2))
    rw [←sq,←sq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    have base := Nat.pow_le_pow_left (show a ≤ a+n/2 by omega) 2
    constructor
    · rintro (ok|⟨s,ok⟩)
      · obtain ⟨t,p,l,e⟩ := h1.mp ok
        exact ⟨t,p,by omega,e⟩
      · obtain ⟨t,p,l,e⟩ := h2.mp ok
        exact ⟨t,by omega,by omega,by omega⟩
    · rintro ⟨t,p,l,e⟩
      by_cases low : t < a+n/2
      · exact Or.inl (h1.mpr ⟨t,p,low,e⟩)
      · have := Nat.pow_le_pow_left (le_of_not_gt low) 2
        exact Or.inr ⟨by omega,h2.mpr ⟨t,by omega,by omega,by omega⟩⟩
theorem sqTable_ok {n : ℕ} (small : n < 8000) : SquareMask n (sqTable n) := by
  intro k
  by_cases zero : n=0
  · subst n
    simp only [sqTable,Nat.beq_eq,if_true,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨t,p,l,_⟩
    omega
  rw [sqTable,if_neg (by simpa only [Nat.beq_eq] using zero : ¬ Nat.beq n 0 = true)]
  change (tree 1 n 13 <<< 1).testBit k = true ↔ _
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    tree_bit (by omega) (by omega),one_pow]
  constructor
  · rintro ⟨p,t,q,l,e⟩
    exact ⟨t,by omega,by omega,by omega⟩
  · rintro ⟨t,p,l,rfl⟩
    have pp : 1 ≤ t^2 := pow_pos p _
    exact ⟨pp,t,p,by omega,(Nat.add_sub_of_le pp).symm⟩
def digitPoly (w : ℕ) (A : Finset ℕ) := ∑ t ∈ A, (2^w)^t
lemma bit_word8 (m : ℕ) (f : ℕ → Bool) (k : ℕ) :
    (pack 8 m (fun j => (f j).toNat)).testBit k = true ↔
      ∃ j, j < m ∧ f j = true ∧ 8*j=k := by
  let T := ((range m).filter fun j => f j).image fun j => 8*j
  have repr : bits T = pack 8 m (fun j => (f j).toNat) := by
    unfold bits T pack
    rw [sum_image (by intro i _ j _ eq; dsimp at eq; omega),sum_filter]
    apply sum_congr rfl
    intro j _
    cases h : f j <;> simp [h,pow_mul]
  have sub : ∀ i ∈ T, i < 8*m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp (mem_filter.mp hj).1
    omega
  rw [←repr,(bits_ok _ _ sub).2]
  simp only [T,mem_image,mem_filter,mem_range,and_assoc]
lemma ones8_bit (m k : ℕ) : (ones8 m).testBit k = true ↔ ∃ j, j < m ∧ 8*j=k := by
  have e : ones8 m = pack 8 m (fun _ => (true:Bool).toNat) := by
    change ((1 <<< (8*m))-1)/(2^8-1) = pack 8 m (fun _ => 1)
    rw [Nat.one_shiftLeft,ones_eq (by decide : 0<8)]
  simp only [e,bit_word8,true_and]
def indices (S m r : ℕ) := (range m).filter fun j => S.testBit (r+8*j)
lemma slice_eq (S m r : ℕ) :
    slice8 S (ones8 m) r = digitPoly 8 (indices S m r) := by
  have RHS : digitPoly 8 (indices S m r) = pack 8 m (fun t => (S.testBit (r+8*t)).toNat) := by
    rw [digitPoly,indices,sum_filter,pack]
    apply sum_congr rfl
    intro j _
    cases S.testBit (r+8*j) <;> simp
  rw [RHS]
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  change ((S >>> r) &&& ones8 m).testBit k = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,ones8_bit,bit_word8]
  constructor
  · rintro ⟨e,j,lt,rfl⟩
    exact ⟨j,lt,e,rfl⟩
  · rintro ⟨j,l,h,rfl⟩
    exact ⟨h,j,l,rfl⟩
def fibre (A B : Finset ℕ) (q : ℕ) :=
  ((A ×ˢ B).filter fun v => v.1+v.2=q)
lemma fibre_bound (A B : Finset ℕ) (q : ℕ) : (fibre A B q).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro v h
    exact (mem_product.mp (mem_filter.mp h).1).1
  · intro v hv w hw e
    have := (mem_filter.mp hv).2
    have := (mem_filter.mp hw).2
    exact Prod.ext e (by omega)
def placeSlot (a : ℕ) := 16*(a^2/8)
lemma place_mono : Monotone placeSlot := by
  intro a b h
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.pow_le_pow_left h 2))
def panelTree (a n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    if Nat.ble n 1 then 1 else
    let m := Nat.div n 2
    let b := Nat.add a m
    Nat.lor (panelTree a m k) (Nat.shiftLeft (panelTree b (Nat.sub n m) k)
      (Nat.sub (placeSlot b) (placeSlot a)))
lemma panelTree_bit {a n h : ℕ} (pos : 0 < n) (size : n ≤ 2^h) (i : ℕ) :
    (panelTree a n h).testBit i = true ↔ ∃ t, a ≤ t ∧ t < a+n ∧ placeSlot t = placeSlot a+i := by
  have leaf (a i : ℕ) : (1:ℕ).testBit i = true ↔ ∃ t, a ≤ t ∧ t < a+1 ∧ placeSlot t=placeSlot a+i := by
    rw [←pow_zero (2:ℕ),Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro e
      exact ⟨a,le_rfl,by omega,by omega⟩
    · rintro ⟨t,p,l,e⟩
      rw [show t=a by omega] at e
      omega
  induction h generalizing a n i with
  | zero => rw [pow_zero] at size; rw [show n=1 by omega,panelTree,leaf]
  | succ h ih =>
    by_cases sm : n ≤ 1
    · rw [show n=1 by omega,panelTree]
      exact leaf _ _
    rw [panelTree,if_neg (by simpa only [Nat.ble_eq] using sm : ¬ Nat.ble n 1 = true)]
    change ((panelTree a (n/2) h ||| (panelTree (a+n/2) (n-n/2) h <<< (placeSlot (a+n/2)-placeSlot a)))).testBit i =
      true ↔ _
    rw [pow_succ] at size
    have h1 := ih (a:=a) (n:=n/2) (by omega) (by omega) i
    have h2 := ih (a:=a+n/2) (n:=n-n/2) (by omega) (by omega) (i - (placeSlot (a+n/2)-placeSlot a))
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    have base := place_mono (show a ≤ a+n/2 by omega)
    constructor
    · rintro (ok|⟨s,ok⟩)
      · obtain ⟨t,p,l,e⟩ := h1.mp ok
        exact ⟨t,p,by omega,e⟩
      · obtain ⟨t,p,l,e⟩ := h2.mp ok
        exact ⟨t,by omega,by omega,by omega⟩
    · rintro ⟨t,p,l,e⟩
      by_cases low : t < a+n/2
      · exact Or.inl (h1.mpr ⟨t,p,low,e⟩)
      · have := place_mono (le_of_not_gt low)
        exact Or.inr ⟨by omega,h2.mpr ⟨t,by omega,by omega,by omega⟩⟩
lemma pair_digits (w : ℕ) {A B : Finset ℕ} {m : ℕ} (a : A ⊆ range m) (b : B ⊆ range m) :
    digitPoly w A * digitPoly w B = pack w (2*m) (fun q => (fibre A B q).card) := by
  let e (v : ℕ × ℕ) := v.1+v.2
  have reach (v) (hv : v ∈ A ×ˢ B) : e v ∈ range (2*m) := by
    have := mem_range.mp (a (mem_product.mp hv).1)
    have := mem_range.mp (b (mem_product.mp hv).2)
    exact mem_range.mpr (by unfold e; omega)
  calc
    _ = ∑ v ∈ A ×ˢ B, (2^w)^(e v) := by
      rw [digitPoly,digitPoly,sum_mul,sum_product]
      apply sum_congr rfl
      intro x _
      simp [mul_sum,e,pow_add]
    _ = _ := by
      rw [←sum_fiberwise_of_maps_to reach,pack]
      apply sum_congr rfl
      intro q _
      change (∑ v ∈ fibre A B q, (2^w)^(e v)) = _
      rw [←Nat.nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro v hv
      have he : e v=q := (mem_filter.mp hv).2
      rw [he]
/- Check the common envelope only once, at twice the working digit width.
   Repeated quotients are represented by one bit, just as in each slice.
   A coefficient of the product of any two slices is bounded by the
   corresponding coefficient of the square of the envelope. -/
def slots := (Ico 1 8000).image (fun i : ℕ => i^2/8)

lemma slot_mem {t : ℕ} : t ∈ slots ↔ ∃ i ∈ Ico 1 8000, i^2/8=t := mem_image

lemma slots_small : slots ⊆ range 8000000 := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := slot_mem.mp ht
  have h := Nat.pow_lt_pow_left (mem_Ico.mp hi).2 (by decide : 2 ≠ 0)
  exact mem_range.mpr (by omega)

def panel := panelTree 1 7999 13
theorem panel_ok : panel = digitPoly 16 slots := by
  let b := fun j => decide (j ∈ slots)
  have repr : digitPoly 16 slots = pack 16 8000000 (fun j => (b j).toNat) := by
    have sub : slots = (range 8000000).filter (· ∈ slots) := by
      ext j
      exact ⟨fun h => mem_filter.mpr ⟨slots_small h,h⟩, fun h => (mem_filter.mp h).2⟩
    unfold digitPoly
    rw [sub,sum_filter,pack]
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ slots <;> simp [b,h]
  rw [repr]
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [panel,panelTree_bit (by decide) (by decide),bit_word]
  simp only [b,decide_eq_true_eq,show placeSlot 1=0 by decide,zero_add]
  constructor
  · rintro ⟨t,p,l,e⟩
    have mem : t^2/8 ∈ slots := slot_mem.mpr ⟨t,mem_Ico.mpr ⟨p,l⟩,rfl⟩
    exact ⟨_,mem_range.mp (slots_small mem),mem,e⟩
  · rintro ⟨j,_,mem,eq⟩
    obtain ⟨t,ht,rfl⟩ := slot_mem.mp mem
    exact ⟨t,(mem_Ico.mp ht).1,(mem_Ico.mp ht).2,eq⟩

theorem panel_check :
    (panel * panel + 32640 * StartBits.ones (2*8000000)) &&&
      (32768 * StartBits.ones (2*8000000)) = 0 := by decide +kernel

lemma check_digit {n q : ℕ} {f : ℕ → ℕ} (bound : ∀ i, f i < 8000)
    (test : (pack 16 n f + 32640 * StartBits.ones n) &&& (32768 * StartBits.ones n) = 0)
    (hq : q < n) : f q < 128 := by
  have o : StartBits.ones n = pack 16 n (fun _ => 1) := shifted (by decide) n
  have lo : ∀ i < n, f i + 32640 < 2^16 := by
    intro i _
    have := bound i
    omega
  rw [o,pack_scale,pack_scale,pack_add] at test
  simp only [mul_one] at test
  rw [pack_and lo (by intro _ _; decide)] at test
  let value := fun i => ((f i + 32640) &&& 32768) * (2^16)^i
  have le : value q ≤ ∑ i ∈ range n, value i :=
    single_le_sum (fun i _ => Nat.zero_le (value i)) (mem_range.mpr hq)
  have zero : (f q + 32640) &&& 2^15 = 0 := by
    change value q ≤ pack 16 n (fun i => (f i + 32640) &&& 32768) at le
    rw [test] at le
    have z := Nat.eq_zero_of_le_zero le
    unfold value at z
    exact (Nat.mul_eq_zero.mp z).resolve_right (by positivity)
  have h := bound q
  rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq] at zero
  by_contra! large
  have bit : (f q + 32640) / 2^15 % 2 = 1 := by omega
  rw [decide_eq_true bit] at zero
  contradiction

lemma sparse_of {U A B : Finset ℕ} {m : ℕ}
    (subU : U ⊆ range m) (sizeU : U.card < 8000)
    (test : (pack 16 (2*m) (fun q => (fibre U U q).card) + 32640 * StartBits.ones (2*m)) &&&
      (32768 * StartBits.ones (2*m)) = 0)
    (a : A ⊆ U) (b : B ⊆ U) (q : ℕ) :
    (fibre A B q).card < 128 := by
  have sub : fibre A B q ⊆ fibre U U q := by
    intro i hi
    obtain ⟨hab,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a (mem_product.mp hab).1,b (mem_product.mp hab).2⟩,e⟩
  apply lt_of_le_of_lt (card_le_card sub)
  have small : ∀ j, (fibre U U j).card < 8000 := by
    intro j
    exact lt_of_le_of_lt (fibre_bound _ _ _) sizeU
  by_cases h : q < 2*m
  · exact check_digit small test h
  · have empty : fibre U U q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      have := mem_range.mp (subU (mem_product.mp m).1)
      have := mem_range.mp (subU (mem_product.mp m).2)
      omega
    rw [empty,card_empty]
    decide

theorem sparse {A B : Finset ℕ} (a : A ⊆ slots) (b : B ⊆ slots) (q : ℕ) :
    (fibre A B q).card < 128 := by
  have v := panel_check
  rw [panel_ok,pair_digits 16 slots_small slots_small] at v
  have sm : slots.card < 8000 := by
    apply lt_of_le_of_lt card_image_le
    rw [Nat.card_Ico]
    decide
  exact sparse_of slots_small sm v a b q
lemma onset8 {a : ℕ} (small : a < 128) :
    (a+127) &&& 2^7 = 2^7 * (decide (0<a)).toNat := by
  rw [Nat.and_two_pow,mul_comm _ (2^7)]
  by_cases h : 0 < a
  · have div : (a+127)/2^7 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq,div,decide_eq_true h]
    rfl
  · rw [show a=0 by omega]
    decide
lemma flag8_eq (n : ℕ) (f : ℕ → ℕ) (small : ∀ q, f q < 128) :
    ((pack 8 n f + 127*ones8 n) &&& (ones8 n <<< 7)) >>> 7 =
      pack 8 n (fun q => (decide (0 < f q)).toNat) := by
  have o : ones8 n = pack 8 n (fun _ => 1) := by
    change ((1 <<< (8*n))-1)/(2^8-1) = _
    rw [Nat.one_shiftLeft,ones_eq (by decide : 0<8)]
  have a (i : ℕ) (_ : i < n) : f i + 127 < 2^8 := by have := small i; omega
  have b : (pack 8 n f + 127*ones8 n) &&& (ones8 n <<< 7) =
      2^7 * pack 8 n (fun q => (decide (0 < f q)).toNat) := by
    rw [o,Nat.shiftLeft_eq,mul_comm _ (2^7),pack_scale,pack_scale,pack_scale,pack_add]
    simp only [mul_one]
    rw [pack_and a (by intro _ _; decide)]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun z : ℕ => z*(2^8)^i) (onset8 (small i))
  rw [b,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide)]
lemma launch8_bit {A B : Finset ℕ} {m : ℕ} (a : A ⊆ range m) (b : B ⊆ range m)
    (low : ∀ q, (fibre A B q).card < 128) (r k : ℕ) :
    (launch8 (ones8 (2*m) <<< 7) (127*ones8 (2*m)) (digitPoly 8 A) (digitPoly 8 B) r).testBit k = true ↔
      ∃ x ∈ A, ∃ y ∈ B, 8*(x+y)+r=k := by
  change (((((digitPoly 8 A * digitPoly 8 B + 127*ones8 (2*m)) &&& (ones8 (2*m) <<< 7))
    >>> 7) <<< r)).testBit k = true ↔ _
  rw [pair_digits 8 a b,flag8_eq _ _ low,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,bit_word8]
  simp only [decide_eq_true_eq,Finset.card_pos]
  constructor
  · rintro ⟨l,q,_,⟨⟨x,y⟩,h⟩,e⟩
    obtain ⟨xy,f⟩ := mem_filter.mp h
    obtain ⟨p,t⟩ := mem_product.mp xy
    change x+y=q at f
    exact ⟨x,p,y,t,by omega⟩
  · rintro ⟨x,hx,y,hy,e⟩
    have := mem_range.mp (a hx)
    have := mem_range.mp (b hy)
    exact ⟨by omega,x+y,by omega,⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩,by omega⟩
def batch (g : ℕ) := g*g/8+1
lemma occ {g r t : ℕ} (pos : 0 < g) (sm : g < 8000) :
    t ∈ indices (sqTable (g-1)) (batch g) r ↔
      ∃ x ∈ Ico 1 g, x^2=r+8*t := by
  rw [indices,mem_filter,sqTable_ok (by omega),mem_range]
  constructor
  · rintro ⟨_,x,p,q,e⟩
    exact ⟨x,mem_Ico.mpr ⟨p,by omega⟩,e.symm⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨p,l⟩ := mem_Ico.mp hx
    have xx := Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)
    refine ⟨?_,x,p,by omega,e.symm⟩
    unfold batch
    rw [←sq]
    omega
lemma subslots {g r : ℕ} (pos : 0 < g) (sm : g < 8000) (ur : r < 8) :
    indices (sqTable (g-1)) (batch g) r ⊆ slots := by
  intro t ht
  obtain ⟨x,hx,e⟩ := (occ pos sm).mp ht
  obtain ⟨p,l⟩ := mem_Ico.mp hx
  exact slot_mem.mpr ⟨x,mem_Ico.mpr ⟨p,by omega⟩,by omega⟩
def tile (g r s : ℕ) :=
  let m := batch g
  let S := sqTable (g-1)
  launch8 (ones8 (2*m) <<< 7) (127*ones8 (2*m))
    (slice8 S (ones8 m) r) (slice8 S (ones8 m) s) (r+s)
def Piece (g k r s : ℕ) : Prop :=
  ∃ x ∈ Ico 1 g, ∃ y ∈ Ico 1 g, x^2%8=r ∧ y^2%8=s ∧ x^2+y^2=k
lemma tile_bit {g r s : ℕ} (pos : 0<g) (sm : g<8000) (ur : r<8) (us : s<8) (k : ℕ) :
    (tile g r s).testBit k=true ↔ Piece g k r s := by
  unfold tile
  dsimp only
  have sub (r : ℕ) : indices (sqTable (g-1)) (batch g) r ⊆ range (batch g) := filter_subset _ _
  rw [slice_eq,slice_eq,launch8_bit (sub r) (sub s) (sparse (subslots pos sm ur) (subslots pos sm us))]
  constructor
  · rintro ⟨i,hi,j,hj,eq⟩
    obtain ⟨x,hx,ex⟩ := (occ pos sm).mp hi
    obtain ⟨y,hy,ey⟩ := (occ pos sm).mp hj
    exact ⟨x,hx,y,hy,by omega,by omega,by omega⟩
  · rintro ⟨x,hx,y,hy,ex,ey,eq⟩
    exact ⟨x^2/8,(occ pos sm).mpr ⟨x,hx,by omega⟩,
      y^2/8,(occ pos sm).mpr ⟨y,hy,by omega⟩,by omega⟩
lemma residues (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have valid : ∀ i : Fin 8, i.val^2%8=0 ∨ i.val^2%8=1 ∨ i.val^2%8=4 :=
    by decide +kernel
  rw [Nat.pow_mod]
  exact valid ⟨x%8,by omega⟩
theorem seed_ok {g : ℕ} (pos : 0 < g) (sm : g < 8000) : ExactPrior g (seed g) := by
  have form : seed g =
    (tile g 0 0 ||| tile g 0 1 ||| tile g 1 1 ||| tile g 0 4 ||| tile g 1 4 |||
     tile g 4 4) >>> (g^2) := by
    rw [sq]
    rfl
  intro k
  rw [form,Nat.testBit_shiftRight]
  have a : 0 < 8 := by decide
  have b : 1 < 8 := by decide
  have c : 4 < 8 := by decide
  simp only [Nat.testBit_or,Bool.or_eq_true,tile_bit pos sm a a,tile_bit pos sm a b,
    tile_bit pos sm b b,tile_bit pos sm a c,tile_bit pos sm b c,tile_bit pos sm c c]
  have full {r s : ℕ} (h : Piece g (g^2+k) r s) :
      ∃ x ∈ Ico 1 g, ∃ y ∈ Ico 1 g, x^2+y^2=g^2+k := by
    obtain ⟨x,hx,y,hy,_,_,e⟩ := h
    exact ⟨x,hx,y,hy,e⟩
  constructor
  · rintro (((((h|h)|h)|h)|h)|h) <;> exact full h
  · rintro ⟨x,hx,y,hy,e⟩
    have f : Piece g (g^2+k) (x^2%8) (y^2%8) := ⟨x,hx,y,hy,rfl,rfl,e⟩
    have u : Piece g (g^2+k) (y^2%8) (x^2%8) := ⟨y,hy,x,hx,rfl,rfl,by omega⟩
    rcases residues x with i|i|i <;> rcases residues y with j|j|j <;>
      rw [i,j] at f u <;> simp only [f,u,true_or,or_true]
def poly (A : Finset ℕ) := ∑ t ∈ A, (2^16)^t
lemma pair_poly {A B : Finset ℕ} {m : ℕ} (a : A ⊆ range m) (b : B ⊆ range m) :
    poly A * poly B = pack 16 (2*m) (fun q => (fibre A B q).card) :=
  pair_digits 16 a b
lemma onset {a : ℕ} (small : a < 32768) :
    (a+32767) &&& 2^15 = 2^15 * (decide (0<a)).toNat := by
  rw [Nat.and_two_pow,mul_comm _ (2^15)]
  by_cases h : 0 < a
  · have div : (a+32767)/2^15 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq,div,decide_eq_true h]
    rfl
  · rw [show a=0 by omega]
    decide
lemma flag_eq (n : ℕ) (f : ℕ → ℕ) (small : ∀ q, f q < 32768) :
    ((pack 16 n f + 32767*ones n) &&& (ones n <<< 15)) >>> 15 =
      pack 16 n (fun q => (decide (0 < f q)).toNat) := by
  have o : ones n = pack 16 n (fun _ => 1) := by
    change ((1 <<< (16*n))-1)/(2^16-1) = _
    rw [Nat.one_shiftLeft,ones_eq (by decide : 0<16)]
  have a (i : ℕ) (_ : i < n) : f i + 32767 < 2^16 := by have := small i; omega
  have b : (pack 16 n f + 32767*ones n) &&& (ones n <<< 15) =
      2^15 * pack 16 n (fun q => (decide (0 < f q)).toNat) := by
    rw [o,Nat.shiftLeft_eq,mul_comm _ (2^15),pack_scale,pack_scale,pack_scale,pack_add]
    simp only [mul_one]
    rw [pack_and a (by intro _ _; decide)]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun z : ℕ => z*(2^16)^i) (onset (small i))
  rw [b,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide)]
lemma launch_bit {A B : Finset ℕ} {m : ℕ} (a : A ⊆ range m) (b : B ⊆ range m)
    (sa : A.card < 32768) (r k : ℕ) :
    (launch (ones (2*m) <<< 15) (32767*ones (2*m)) (poly A) (poly B) r).testBit k = true ↔
      ∃ x ∈ A, ∃ y ∈ B, 16*(x+y)+r=k := by
  have low (q : ℕ) := (fibre_bound A B q).trans_lt sa
  change (((((poly A * poly B + 32767*ones (2*m)) &&& (ones (2*m) <<< 15))
    >>> 15) <<< r)).testBit k = true ↔ _
  rw [pair_poly a b,flag_eq _ _ low,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,bit_word]
  simp only [decide_eq_true_eq,Finset.card_pos]
  constructor
  · rintro ⟨l,q,_,⟨⟨x,y⟩,h⟩,e⟩
    obtain ⟨xy,f⟩ := mem_filter.mp h
    obtain ⟨p,t⟩ := mem_product.mp xy
    change x+y=q at f
    exact ⟨x,p,y,t,by omega⟩
  · rintro ⟨x,hx,y,hy,e⟩
    have := mem_range.mp (a hx)
    have := mem_range.mp (b hy)
    exact ⟨by omega,x+y,by omega,⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩,by omega⟩
end RookProof.RankFold
namespace RookProof.RankFold
open Finset

def LowTable (g v A : ℕ) :=
  ∀ k, A.testBit k=true ↔ ∃ x ∈ Ico 1 g, ∃ y ∈ Ico 1 v, x^2+y^2=v^2+k

variable {g S A v : ℕ}

lemma low_ok (pos : 0 < g) (hs : SquareMask (g-1) S) (ha : ExactPrior g A) (t : ℕ) :
    LowTable g (g+t) (advanceLow g S A t) := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    intro k
    change ((S ||| advanceLow g S A t) >>> (2*(g+t)+1)).testBit k = true ↔ _
    rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true,hs,ih]
    constructor
    · rintro (⟨x,p,l,e⟩|⟨x,hx,y,hy,e⟩)
      · exact ⟨x,mem_Ico.mpr ⟨p,by omega⟩,g+t,mem_Ico.mpr ⟨by omega,by omega⟩,
          by linarith only [e]⟩
      · obtain ⟨a,b⟩ := mem_Ico.mp hy
        exact ⟨x,hx,y,mem_Ico.mpr ⟨a,by omega⟩,by linarith only [e]⟩
    · rintro ⟨x,hx,y,hy,e⟩
      obtain ⟨px,lx⟩ := mem_Ico.mp hx
      obtain ⟨py,ly⟩ := mem_Ico.mp hy
      by_cases eq : y=g+t
      · subst y
        exact Or.inl ⟨x,px,by omega,by linarith only [e]⟩
      · exact Or.inr ⟨x,hx,y,mem_Ico.mpr ⟨py,by omega⟩,by linarith only [e]⟩

lemma ts_bit (g t k : ℕ) : (tailSquares g t).testBit k=true ↔
    ∃ x ∈ Ico g (g+t), x^2=g^2+k := by
  induction t with
  | zero => simp [tailSquares]
  | succ t ih =>
    change (tailSquares g t ||| (1 <<< ((g+t)*(g+t)-g*g))).testBit k=true ↔ _
    rw [←sq,←sq,Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih]
    have := Nat.pow_le_pow_left (show g≤g+t by omega) 2
    simp only [mem_Ico]
    constructor
    · rintro (⟨x,⟨a,b⟩,e⟩|e)
      · exact ⟨x,⟨a,by omega⟩,e⟩
      · exact ⟨g+t,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨x,⟨a,b⟩,e⟩
      by_cases h : x=g+t
      · subst x; exact Or.inr (by omega)
      · exact Or.inl ⟨x,⟨a,by omega⟩,e⟩

lemma ta_bit (g t k : ℕ) : (tailPrior g t).testBit k=true ↔
    ∃ x ∈ Ico g (g+t), ∃ y ∈ Ico g (g+t), x^2+y^2=2*g^2+k := by
  induction t generalizing k with
  | zero => simp [tailPrior]
  | succ t ih =>
    change (tailPrior g t ||| (tailSquares g (t+1) <<< ((g+t)*(g+t)-g*g))).testBit k=true ↔ _
    rw [←sq,←sq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ts_bit,ih]
    have := Nat.pow_le_pow_left (show g≤g+t by omega) 2
    simp only [mem_Ico]
    constructor
    · rintro (⟨x,hx,y,hy,e⟩|⟨_,x,hx,e⟩)
      · exact ⟨x,⟨hx.1,by omega⟩,y,⟨hy.1,by omega⟩,e⟩
      · exact ⟨x,hx,g+t,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨x,hx,y,hy,e⟩
      have lx := Nat.pow_le_pow_left hx.1 2
      have ly := Nat.pow_le_pow_left hy.1 2
      by_cases a : x=g+t
      · subst x; exact Or.inr ⟨by omega,y,hy,by omega⟩
      by_cases b : y=g+t
      · subst y; exact Or.inr ⟨by omega,x,hx,by omega⟩
      exact Or.inl ⟨x,⟨hx.1,by omega⟩,y,⟨hy.1,by omega⟩,e⟩

lemma reset_ok (lo : 1188 ≤ g) (small : g<8000) (i : ℕ) :
    SquareMask (left g i-1) (resetS g i) ∧ ExactPrior (left g i) (resetA g i) := by
  induction i with
  | zero =>
    rw [show left g 0=g by unfold left; simp,resetS,resetA]
    exact ⟨sqTable_ok (by omega),seed_ok (by omega) small⟩
  | succ i ih =>
    let a := left g i
    have base : 1188 ≤ a := by unfold a left; change 1188 ≤ g + 30*i; omega
    have step : left g (i+1)=a+30 := by
      change g+30*(i+1)=g+30*i+30
      omega
    rw [step]
    constructor
    · intro k
      change (resetS g i ||| (tailSquares a 30 <<< (a*a))).testBit k=true ↔ _
      rw [←sq,Nat.testBit_or,Bool.or_eq_true,ih.1,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,ts_bit]
      change (∃ x, 0<x ∧ x≤a-1 ∧ k=x^2) ∨ _ ↔ _
      simp only [mem_Ico]
      constructor
      · rintro (⟨x,p,l,e⟩|⟨_,x,⟨p,l⟩,e⟩)
        · exact ⟨x,p,by omega,e⟩
        · exact ⟨x,by omega,by omega,by omega⟩
      · rintro ⟨x,p,l,rfl⟩
        by_cases h : a≤x
        · have := Nat.pow_le_pow_left h 2
          exact Or.inr ⟨this,x,⟨h,by omega⟩,by omega⟩
        · exact Or.inl ⟨x,p,by omega,rfl⟩
    · intro k
      change (advanceLow a (resetS g i) (resetA g i) 30 |||
        (tailPrior a 30 <<< (2*a*a-(a+30)*(a+30)))).testBit k=true ↔ _
      have la : (a+30)^2 ≤ 2*a^2 := by nlinarith [show a≥1188 from base]
      have ok : LowTable a (a+30) (advanceLow a (resetS g i) (resetA g i) 30) :=
        low_ok (by omega) ih.1 ih.2 _
      rw [Nat.mul_assoc,←sq,←sq,Nat.testBit_or,Bool.or_eq_true,ok,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,ta_bit]
      simp only [mem_Ico]
      constructor
      · rintro (⟨x,hx,y,hy,e⟩|⟨_,x,hx,y,hy,e⟩)
        · exact ⟨x,⟨hx.1,by omega⟩,y,hy,e⟩
        · exact ⟨x,⟨by omega,hx.2⟩,y,⟨by omega,hy.2⟩,by omega⟩
      · rintro ⟨x,hx,y,hy,e⟩
        by_cases p : x<a
        · exact Or.inl ⟨x,⟨hx.1,p⟩,y,hy,e⟩
        by_cases q : y<a
        · exact Or.inl ⟨y,⟨hy.1,q⟩,x,hx,by omega⟩
        have lx := Nat.pow_le_pow_left (le_of_not_gt p) 2
        have ly := Nat.pow_le_pow_left (le_of_not_gt q) 2
        exact Or.inr ⟨by omega,x,⟨by omega,hx.2⟩,y,⟨by omega,hy.2⟩,by omega⟩

lemma one_small {x y d : ℕ} (base : 1188 ≤ g) (span : v < g+30)
    (px : x<v) (py : y<v) (e : x^2+y^2=v^2+d^2) : x<g ∨ y<g := by
  by_contra! h
  have tight : (v-x)*(v-y) ≤ 29*29 := Nat.mul_le_mul (by omega) (by omega)
  have pos : 0 < (v-x)*(v-y) := Nat.mul_pos (by omega) (by omega)
  let z := x+y-v
  have big : 1100 ≤ z := by unfold z; omega
  have form : z^2 = d^2 + 2*((v-x)*(v-y)) := by
    have c : x+y=v+z := by unfold z; omega
    have eq := congrArg (fun i : ℕ => i^2) c
    have m : (v-x)*(v-y)+v*x+v*y = v^2+x*y := by
      nlinarith only [show (v-x+x)*(v-y+y)=v*v by
        rw [Nat.sub_add_cancel px.le,Nat.sub_add_cancel py.le],
        congrArg (fun i : ℕ => i*y) (Nat.sub_add_cancel px.le),
        congrArg (fun i : ℕ => i*x) (Nat.sub_add_cancel py.le)]
    nlinarith only [eq,m,e,congrArg (fun i : ℕ => i*v) c]
  by_cases q : z ≤ d
  · have := Nat.pow_le_pow_left q 2
    omega
  have le := Nat.pow_le_pow_left (show d≤z-1 by omega) 2
  have sqz : (z-1)^2+2*z=z^2+1 := by
    nlinarith only [congrArg (fun i : ℕ => i^2) (Nat.sub_add_cancel (show 1≤z by omega)),
      Nat.sub_add_cancel (show 1≤z by omega)]
  omega

lemma static_eq (base : 1188 ≤ g) (lo : g≤v) (span : v<g+30)
    (hs : SquareMask (g-1) S) (ha : LowTable g v A) :
    S &&& A = masks v &&& table v := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    hs,masks_ok,ha,table_ok v (by omega)]
  simp only [mem_Ico]
  constructor
  · rintro ⟨⟨d,p,l,e⟩,x,hx,y,hy,u⟩
    exact ⟨⟨d,p,by omega,e⟩,x,⟨hx.1,by omega⟩,y,hy,u⟩
  · rintro ⟨⟨d,p,_,rfl⟩,x,hx,y,hy,u⟩
    have ex := Nat.pow_lt_pow_left hx.2 (by decide : 2≠0)
    have ey := Nat.pow_lt_pow_left hy.2 (by decide : 2≠0)
    have small : x<g ∨ y<g := one_small base span hx.2 hy.2 u
    have ld : d≤g-1 := by
      by_contra! bad
      rcases small with l|l
      · have := Nat.pow_le_pow_left (show x≤d by omega) 2; omega
      · have := Nat.pow_le_pow_left (show y≤d by omega) 2; omega
    refine ⟨⟨d,p,ld,rfl⟩,?_⟩
    rcases small with l|l
    · exact ⟨x,⟨hx.1,l⟩,y,hy,u⟩
    · exact ⟨y,⟨hy.1,l⟩,x,hx,by omega⟩

theorem jump_eq (lo : 1188≤g) (le : g≤v) (high : v<8000) : jump g v = book v := by
  have norm (F : ℕ → ℕ) (i : ℕ) : normalized F i = F i := by cases i <;> rfl
  let i := (v-g)/30
  let j := (v-g)%30
  let a := left g i
  have step : v=a+j := by change v=g+30*((v-g)/30)+(v-g)%30; omega
  have base : 1188 ≤ a := by change 1188 ≤ g+30*i; omega
  have len : j<30 := Nat.mod_lt _ (by decide)
  obtain ⟨hs,ha⟩ := reset_ok lo (le.trans_lt high) i
  have low : LowTable a v (advanceLow a (resetS g i) (resetA g i) j) :=
    step.symm ▸ low_ok (by omega : 0<a) hs ha j
  have bits := static_eq base (by omega : a≤v) (by omega) hs low
  rw [jump,norm]
  change dense (wire cable) v (resetS g i) (advanceLow a (resetS g i) (resetA g i) j) = _
  have eq : Nat.land (resetS g i) (advanceLow a (resetS g i) (resetA g i) j) =
      Nat.land (masks v) (table v) := bits
  unfold book dense fold
  rw [eq]

end RookProof.RankFold

namespace RookProof.RankFold
theorem window_eq {g v : ℕ} (_pos : 0<g) (le : g≤v) (small : v<8000) :
    window g v=book v := by
  unfold window
  split
  next h => exact jump_eq (Nat.ble_eq.mp h) le small
  next => rfl
end RookProof.RankFold
namespace RookProof.Booklet
theorem compatible : Compatible := by
  intro g lo v le hi
  exact RankFold.window_eq (by omega) le hi
end RookProof.Booklet

namespace RookProof.Booklet
lemma piece {a b : ℕ} (_u : Unit)
    (test : full (force (clip (a-100))) a (b-a) = true := by decide +kernel)
    (lo : 1800 ≤ a := by decide) (hi : a+(b-a) ≤ 8001 := by decide)
    (e : a+(b-a)=b := by decide) : Ready a b := by
  have h := later (a:=a) (k:=b-a) test lo hi compatible
  rwa [e] at h
structure BlockSeal (a b : ℕ) : Type where
  proof : Ready a b
def seal37 : BlockSeal 7975 8001 := ⟨piece ()⟩
def seal36 : BlockSeal 7948 7975 := ⟨piece ()⟩
def seal35 : BlockSeal 7921 7948 := ⟨piece ()⟩
def seal34 : BlockSeal 7895 7921 := ⟨piece ()⟩
def seal33 : BlockSeal 7868 7895 := ⟨piece ()⟩
def seal32 : BlockSeal 7841 7868 := ⟨piece ()⟩
def seal31 : BlockSeal 7814 7841 := ⟨piece ()⟩
def seal30 : BlockSeal 7788 7814 := ⟨piece ()⟩
def seal29 : BlockSeal 7761 7788 := ⟨piece ()⟩
def seal28 : BlockSeal 7734 7761 := ⟨piece ()⟩
def seal27 : BlockSeal 7707 7734 := ⟨piece ()⟩
def seal26 : BlockSeal 7681 7707 := ⟨piece ()⟩
def seal25 : BlockSeal 7654 7681 := ⟨piece ()⟩
def seal24 : BlockSeal 7627 7654 := ⟨piece ()⟩
def seal23 : BlockSeal 7600 7627 := ⟨piece ()⟩
def seal22 : BlockSeal 7567 7600 := ⟨piece ()⟩
def seal21 : BlockSeal 7534 7567 := ⟨piece ()⟩
def seal20 : BlockSeal 7500 7534 := ⟨piece ()⟩
def seal19 : BlockSeal 7467 7500 := ⟨piece ()⟩
def seal18 : BlockSeal 7434 7467 := ⟨piece ()⟩
def seal17 : BlockSeal 7400 7434 := ⟨piece ()⟩
def seal16 : BlockSeal 7367 7400 := ⟨piece ()⟩
def seal15 : BlockSeal 7334 7367 := ⟨piece ()⟩
def seal14 : BlockSeal 7300 7334 := ⟨piece ()⟩
def seal13 : BlockSeal 7267 7300 := ⟨piece ()⟩
def seal12 : BlockSeal 7234 7267 := ⟨piece ()⟩
def seal11 : BlockSeal 7200 7234 := ⟨piece ()⟩
def seal10 : BlockSeal 7160 7200 := ⟨piece ()⟩
def seal9 : BlockSeal 7120 7160 := ⟨piece ()⟩
def seal8 : BlockSeal 7080 7120 := ⟨piece ()⟩
def seal7 : BlockSeal 7040 7080 := ⟨piece ()⟩
def seal6 : BlockSeal 7000 7040 := ⟨piece ()⟩
def seal5 : BlockSeal 6960 7000 := ⟨piece ()⟩
def seal4 : BlockSeal 6920 6960 := ⟨piece ()⟩
def seal3 : BlockSeal 6880 6920 := ⟨piece ()⟩
def seal2 : BlockSeal 6840 6880 := ⟨piece ()⟩
def seal1 : BlockSeal 6800 6840 := ⟨piece ()⟩
def lead22 : BlockSeal 6774 6800 := ⟨early (a:=6774) (k:=26) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead21 : BlockSeal 6692 6774 := ⟨early (a:=6692) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead20 : BlockSeal 6610 6692 := ⟨early (a:=6610) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead19 : BlockSeal 6528 6610 := ⟨early (a:=6528) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead18 : BlockSeal 6446 6528 := ⟨early (a:=6446) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead17 : BlockSeal 6364 6446 := ⟨early (a:=6364) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead16 : BlockSeal 6282 6364 := ⟨early (a:=6282) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead15 : BlockSeal 6200 6282 := ⟨early (a:=6200) (k:=82) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead14 : BlockSeal 6100 6200 := ⟨early (a:=6100) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead13 : BlockSeal 6000 6100 := ⟨early (a:=6000) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead12 : BlockSeal 5900 6000 := ⟨early (a:=5900) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead11 : BlockSeal 5800 5900 := ⟨early (a:=5800) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead10 : BlockSeal 5700 5800 := ⟨early (a:=5700) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead9 : BlockSeal 5600 5700 := ⟨early (a:=5600) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead8 : BlockSeal 5500 5600 := ⟨early (a:=5500) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead7 : BlockSeal 5400 5500 := ⟨early (a:=5400) (k:=100) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead6 : BlockSeal 5373 5400 := ⟨early (a:=5373) (k:=27) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead5 : BlockSeal 5233 5373 := ⟨early (a:=5233) (k:=140) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead4 : BlockSeal 5093 5233 := ⟨early (a:=5093) (k:=140) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead3 : BlockSeal 4953 5093 := ⟨early (a:=4953) (k:=140) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead2 : BlockSeal 4813 4953 := ⟨early (a:=4813) (k:=140) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead1 : BlockSeal 4673 4813 := ⟨early (a:=4673) (k:=140) (by decide +kernel) (by decide) (by decide) compatible⟩
def lead0 : BlockSeal 4533 4673 := ⟨early (a:=4533) (k:=140) (by decide +kernel) (by decide) (by decide) compatible⟩
lemma certified : Ready 4533 8001 :=
  (Ready.join (Ready.join (Ready.join (Ready.join (Ready.join lead0.proof (Ready.join lead1.proof lead2.proof)) (Ready.join (Ready.join lead3.proof lead4.proof) (Ready.join lead5.proof lead6.proof))) (Ready.join (Ready.join (Ready.join lead7.proof lead8.proof) (Ready.join lead9.proof lead10.proof)) (Ready.join (Ready.join lead11.proof lead12.proof) (Ready.join lead13.proof lead14.proof)))) (Ready.join (Ready.join (Ready.join lead15.proof (Ready.join lead16.proof lead17.proof)) (Ready.join (Ready.join lead18.proof lead19.proof) (Ready.join lead20.proof lead21.proof))) (Ready.join (Ready.join (Ready.join lead22.proof seal1.proof) (Ready.join seal2.proof seal3.proof)) (Ready.join (Ready.join seal4.proof seal5.proof) (Ready.join seal6.proof seal7.proof))))) (Ready.join (Ready.join (Ready.join (Ready.join seal8.proof (Ready.join seal9.proof seal10.proof)) (Ready.join (Ready.join seal11.proof seal12.proof) (Ready.join seal13.proof seal14.proof))) (Ready.join (Ready.join (Ready.join seal15.proof seal16.proof) (Ready.join seal17.proof seal18.proof)) (Ready.join (Ready.join seal19.proof seal20.proof) (Ready.join seal21.proof seal22.proof)))) (Ready.join (Ready.join (Ready.join seal23.proof (Ready.join seal24.proof seal25.proof)) (Ready.join (Ready.join seal26.proof seal27.proof) (Ready.join seal28.proof seal29.proof))) (Ready.join (Ready.join (Ready.join seal30.proof seal31.proof) (Ready.join seal32.proof seal33.proof)) (Ready.join (Ready.join seal34.proof seal35.proof) (Ready.join seal36.proof seal37.proof))))))
end RookProof.Booklet

open RookProof OMA.S_oeis_a320574

theorem OMA.solution : OMA.R_oeis_a320574_R2.H4 := by
  intro n lo hi p best third
  exact Rim.middle_single (by omega) hi lo (by omega) Booklet.certified best (fun _ => third) (fun _ h => by omega)
