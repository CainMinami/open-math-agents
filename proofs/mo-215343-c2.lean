import OMAStatements.S_mo_215343_c2

open Finset
namespace OMA.S_mo_215343_c2

private def leftPart (n : ℕ) (s : Finset ℕ) (i : ℕ) :=
  (s.filter fun x => i ≤ x ∧ x < n).card

private def rightPart (n : ℕ) (s : Finset ℕ) (i : ℕ) :=
  (s.filter fun x => n ≤ x ∧ x < n + i).card

private def profile (n d : ℕ) (f : ℕ → ℕ) (j : Fin d) : Fin (n + 1) :=
  ⟨((range n).filter fun i => 2 ^ j.val ≤ f i).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans (card_range n).le)⟩

private theorem comparePart {n d : ℕ} {f g : ℕ → ℕ}
    (ord : ∀ i l, f i ≤ f l ∨ g l ≤ g i)
    (eq : profile n d f = profile n d g) {i : ℕ} (hi : i < n)
    (bd : f i < 2 ^ d) : f i ≤ 2 * g i := by
  by_contra! h
  have hp := Nat.pow_log_le_self 2 (x := f i) (by omega)
  have hj : Nat.log 2 (f i) < d := by
    by_contra! hh
    exact (not_le_of_gt bd) ((Nat.pow_le_pow_right (by decide) hh).trans hp)
  let j : Fin d := ⟨Nat.log 2 (f i), hj⟩
  have hg : g i < 2 ^ j.val := by
    have ht := Nat.lt_pow_succ_log_self (b := 2) (by decide) (f i)
    rw [pow_succ] at ht
    change g i < 2 ^ Nat.log 2 (f i)
    omega
  have hf : 2 ^ j.val ≤ f i := hp
  have sub : ((range n).filter fun l => 2 ^ j.val ≤ g l) ⊆
      ((range n).filter fun l => 2 ^ j.val ≤ f l) := by
    intro l hl
    obtain ⟨hl, he⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl, hf.trans ((ord i l).resolve_right (by omega))⟩
  have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hf⟩, fun hh => hg.not_ge (mem_filter.mp hh).2⟩)
  exact lt.ne (congrArg Fin.val (congrFun eq j)).symm

private def code (n d : ℕ) (s : Finset ℕ) :=
  (profile n d (leftPart n s), profile n d (rightPart n s))

private theorem oneSide {n d : ℕ} {s t : Finset ℕ} (hn : n < 2 ^ d)
    (e : code n d s = code n d t) {i : ℕ} (hi : i < n) :
    countArray n s i ≤ 2 * countArray n t i := by
  have ha (u : Finset ℕ) : Antitone (leftPart n u) := by
    intro a b hab
    apply card_le_card
    intro x hx
    obtain ⟨hx, h, h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hab.trans h, h'⟩
  have hb (u : Finset ℕ) : Monotone (rightPart n u) := by
    intro a b hab
    apply card_le_card
    intro x hx
    obtain ⟨hx, h, h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, h, by omega⟩
  have la : leftPart n s i ≤ (range n).card :=
    card_le_card fun _ hx => mem_range.mpr (mem_filter.mp hx).2.2
  have lb : rightPart n s i ≤ (Ico n (n+i)).card :=
    card_le_card fun _ hx => mem_Ico.mpr (mem_filter.mp hx).2
  rw [card_range] at la
  rw [Nat.card_Ico] at lb
  have a := comparePart (f := leftPart n s) (g := leftPart n t) (d := d)
    (fun u v => (le_total v u).imp (fun h => ha s h) (fun h => ha t h))
    (congrArg Prod.fst e) hi (by omega)
  have b := comparePart (f := rightPart n s) (g := rightPart n t) (d := d)
    (fun u v => (le_total u v).imp (fun h => hb s h) (fun h => hb t h))
    (congrArg Prod.snd e) hi (by omega)
  change leftPart n s i + rightPart n s i ≤ 2 * (leftPart n t i + rightPart n t i)
  omega

private theorem upper {k n : ℕ} (hk : 1 ≤ k) (hn : n < 16 ^ (k+1))
    {S : Finset (Finset ℕ)} (h : Independent n S) : S.card ≤ 2 ^ (128*k*k) := by
  have hd : n < 2 ^ (8*k) := by
    apply hn.trans_le
    change (2^4 : ℕ)^(k+1) ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bound := card_le_card_of_injOn (s := S) (t := univ) (code n (8*k))
    (fun _ _ => mem_univ _) (by
      intro s hs t ht e
      by_contra ne
      exact h.2 s hs t ht ne fun i hi => ⟨oneSide hd e hi, oneSide hd e.symm hi⟩)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at bound
  apply bound.trans
  have z := Nat.pow_le_pow_left (Nat.succ_le_of_lt hd) (8*k)
  apply (Nat.mul_le_mul z z).trans
  rw [← pow_mul, ← pow_add]
  exact le_of_eq (by ring_nf)

private abbrev Choices (k : ℕ) := Fin k → Fin (2^k)

private def digit {k : ℕ} (f : Choices k) (j : ℕ) : ℕ :=
  if h : j < k then (f ⟨j,h⟩).val else 0

private def start {k : ℕ} (f : Choices k) (j : ℕ) :=
  (j * 2^k + digit f j) * 4^k

private def block (n : ℕ) {k : ℕ} (f : Choices k) (j : ℕ) :=
  Ico (n + start f j) (n + start f j + 4^j)

private def word (n : ℕ) {k : ℕ} (f : Choices k) :=
  (range k).biUnion (block n f)

private theorem slotEnd {k j : ℕ} (f : Choices k) (hj : j < k) :
    start f j + 4^j ≤ (j+1) * 2^k * 4^k := by
  have hd : digit f j < 2^k := by
    simp only [digit, dif_pos hj]
    exact (f ⟨j,hj⟩).isLt
  unfold start
  apply (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 4) hj.le)
    ((j * 2^k + digit f j) * 4^k) : _).trans
  rw [← Nat.succ_mul, Nat.succ_mul j]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem fits {k n j : ℕ} (hn : 16^k ≤ n) (f : Choices k) (hj : j < k) :
    start f j + 4^j < n := by
  calc
    _ ≤ (j+1) * 2^k * 4^k := slotEnd f hj
    _ < 2^k * 2^k * 4^k := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hj Nat.lt_two_pow_self) (by positivity)
    _ = 16^k := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    _ ≤ n := hn

private theorem valid {k n : ℕ} (hn : 16^k ≤ n) (f : Choices k) :
    word n f ⊆ range (2*n-1) := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  have he := fits hn f (mem_range.mp hj)
  have hh := (mem_Ico.mp hx).2
  apply mem_range.mpr
  omega

private theorem smallSum (j : ℕ) : 2 * (∑ l ∈ range j, 4^l) < 4^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem before {k j : ℕ} (f g : Choices k) (hj : j < k)
    (hlt : digit f j < digit g j) {l : ℕ} (hl : j ≤ l) :
    start f j + 4^j ≤ start g l := by
  rcases hl.eq_or_lt with h|h
  · subst l
    unfold start
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) hj.le
    apply (Nat.add_le_add_left h4 ((j * 2^k + digit f j) * 4^k)).trans
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply (slotEnd f hj).trans
    unfold start
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right (2^k) h).trans (Nat.le_add_right _ _))

private theorem separated {k n j : ℕ} (hn : 16^k ≤ n) (f g : Choices k)
    (hj : j < k) (hlt : digit f j < digit g j) :
    ¬ Match n (word n f) (word n g) := by
  let i := start f j + 4^j
  have big : 4^j ≤ rightPart n (word n f) i := by
    have sub : block n f j ⊆ ((word n f).filter fun x => n ≤ x ∧ x < n + i) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, mem_range.mpr hj, hx⟩, ?_⟩
      obtain ⟨ha,hb⟩ := mem_Ico.mp hx
      unfold i
      omega
    have hc := card_le_card sub
    rw [block, Nat.card_Ico, Nat.add_sub_cancel_left] at hc
    exact hc
  have small : rightPart n (word n g) i ≤ ∑ l ∈ range j, 4^l := by
    have sub : ((word n g).filter fun x => n ≤ x ∧ x < n + i) ⊆
        (range j).biUnion (block n g) := by
      intro x hx
      obtain ⟨hw,_,hx⟩ := mem_filter.mp hx
      obtain ⟨l,_,hb⟩ := mem_biUnion.mp hw
      refine mem_biUnion.mpr ⟨l, mem_range.mpr ?_, hb⟩
      by_contra! hh
      have hi : i ≤ start g l := before f g hj hlt hh
      have he := (mem_Ico.mp hb).1
      omega
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    simp [block]
  have zero : leftPart n (word n g) i = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hw,_,hx⟩ := mem_filter.mp hx
    obtain ⟨l,_,hb⟩ := mem_biUnion.mp hw
    have he := (mem_Ico.mp hb).1
    omega
  intro hm
  have hh := (hm i (fits hn f hj)).1
  change leftPart n (word n f) i + rightPart n (word n f) i ≤
    2 * (leftPart n (word n g) i + rightPart n (word n g) i) at hh
  have := smallSum j
  omega

private theorem recover {k n : ℕ} (hn : 16^k ≤ n) {f g : Choices k}
    (hm : Match n (word n f) (word n g)) : f = g := by
  funext j
  apply Fin.ext
  have h : digit f j.val = digit g j.val := by
    rcases lt_trichotomy (digit f j.val) (digit g j.val) with h|h|h
    · exact (separated hn f g j.isLt h hm).elim
    · exact h
    · exact (separated hn g f j.isLt h fun i hi => (hm i hi).symm).elim
  simpa [digit] using h

private theorem lower {k n : ℕ} (hn : 16^k ≤ n) :
    ∃ S, Independent n S ∧ S.card = 2^(k*k) := by
  have inj : Function.Injective (fun f : Choices k => word n f) := by
    intro f g he
    apply recover hn
    change word n f = word n g at he
    rw [he]
    intro i _
    constructor <;> omega
  refine ⟨univ.image (fun f : Choices k => word n f), ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨f,_,rfl⟩ := mem_image.mp hs
    exact valid hn f
  · intro s hs t ht ne hm
    obtain ⟨f,_,rfl⟩ := mem_image.mp hs
    obtain ⟨g,_,rfl⟩ := mem_image.mp ht
    exact ne (congrArg (fun u : Choices k => word n u) (recover hn hm))
  · rw [card_image_of_injective _ inj, card_univ]
    simp [Choices, pow_mul]

end OMA.S_mo_215343_c2

open OMA.S_mo_215343_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_215343_c2.main := by
  classical
  intro k n hk hn hn'
  let fam := (range (2*n-1)).powerset.powerset.filter (Independent n)
  have mem (S : Finset (Finset ℕ)) : S ∈ fam ↔ Independent n S := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    exact mem_powerset.mpr fun s hs => mem_powerset.mpr (h.1 s hs)
  obtain ⟨T, ht, size⟩ := lower hn
  obtain ⟨S, hs, best⟩ := fam.exists_max_image Finset.card ⟨T, (mem T).mpr ht⟩
  have h := (mem S).mp hs
  refine ⟨S.card, ⟨⟨S,h,rfl⟩, ?_⟩, size ▸ best T ((mem T).mpr ht), upper hk hn' h⟩
  rintro m ⟨U, hu, rfl⟩
  exact best U ((mem U).mpr hu)
