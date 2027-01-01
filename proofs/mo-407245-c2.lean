import OMAStatements.S_mo_407245_c2

namespace OMA.P_mo_407245_c2

open Finset OMA.S_mo_407245_c2

/-- Reading a residue back as an index. -/
lemma cast_eq_iff (q : ℕ) [NeZero q] (X : ZMod q) (r : Fin q) :
    ((r.val : ZMod q) = X) ↔ r = ⟨X.val, ZMod.val_lt X⟩ := by
  constructor
  · intro h
    have hv : r.val = X.val := by
      have h2 := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt r.isLt] at h2
    exact Fin.ext hv
  · rintro rfl
    simp

lemma val_cast (q : ℕ) [NeZero q] (x : ZMod q) : ((x.val : ℕ) : ZMod q) = x := by
  simp [ZMod.natCast_val, ZMod.cast_id]

lemma val_inj (q : ℕ) [NeZero q] {x y : ZMod q} (h : x.val = y.val) : x = y := by
  have h2 := congrArg (fun m : ℕ => (m : ZMod q)) h
  simpa [val_cast] using h2

lemma fin_cast_inj (q m : ℕ) [NeZero q] {x y : Fin m} (hm : m ≤ q)
    (h : ((x.val : ZMod q)) = ((y.val : ZMod q))) : x = y := by
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (lt_of_lt_of_le x.isLt hm),
    ZMod.val_cast_of_lt (lt_of_lt_of_le y.isLt hm)] at h2
  exact Fin.ext h2

lemma sum_cast_eq (q : ℕ) [NeZero q] (X : ZMod q) :
    (∑ r : Fin q, if ((r.val : ZMod q) = X) then (1 : ℕ) else 0) = 1 := by
  have h : ∀ r : Fin q, (if ((r.val : ZMod q) = X) then (1 : ℕ) else 0)
      = (if r = (⟨X.val, ZMod.val_lt X⟩ : Fin q) then (1 : ℕ) else 0) := by
    intro r
    by_cases hr : ((r.val : ZMod q) = X)
    · rw [if_pos hr, if_pos ((cast_eq_iff q X r).mp hr)]
    · rw [if_neg hr, if_neg (fun hh => hr ((cast_eq_iff q X r).mpr hh))]
  rw [Finset.sum_congr rfl (fun r _ => h r)]
  simp

/-- The residue attached to a point by the slope-`m` labelling. -/
def z (n k : ℕ) [NeZero n] (m : ℕ) (p : Fin n × Fin k) : ZMod n :=
  (p.1.val : ZMod n) + (m : ZMod n) * (p.2.val : ZMod n)

/-- The slope-`m` block label of a point, as a natural number below `n`. -/
def lab (n k : ℕ) [NeZero n] (m : ℕ) (p : Fin n × Fin k) : ℕ := (z n k m p).val

lemma lab_lt (n k : ℕ) [NeZero n] (m : ℕ) (p : Fin n × Fin k) : lab n k m p < n :=
  ZMod.val_lt _

lemma lab_eq_iff (n k : ℕ) [NeZero n] (m : ℕ) (p p' : Fin n × Fin k) :
    lab n k m p = lab n k m p' ↔ z n k m p = z n k m p' := by
  constructor
  · intro h; exact val_inj n h
  · intro h; unfold lab; rw [h]

/-- Each label class of the slope-`m` labelling has exactly `k` points. -/
lemma fiber_card (n k : ℕ) [NeZero n] (m c : ℕ) (hc : c < n) :
    (univ.filter (fun p : Fin n × Fin k => lab n k m p = c)).card = k := by
  have hfil : (univ.filter (fun p : Fin n × Fin k => lab n k m p = c))
      = univ.filter (fun p : Fin n × Fin k => z n k m p = (c : ZMod n)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      apply val_inj n
      rw [ZMod.val_cast_of_lt hc]
      exact h
    · intro h
      show (z n k m p).val = c
      rw [h, ZMod.val_cast_of_lt hc]
  rw [hfil, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have inner : ∀ t : Fin k,
      (∑ x : Fin n, if z n k m (x, t) = (c : ZMod n) then (1 : ℕ) else 0) = 1 := by
    intro t
    have h : ∀ x : Fin n, (if z n k m (x, t) = (c : ZMod n) then (1 : ℕ) else 0)
        = (if ((x.val : ZMod n)) = (c : ZMod n) - (m : ZMod n) * (t.val : ZMod n)
            then (1 : ℕ) else 0) := by
      intro x
      have hiff : (z n k m (x, t) = (c : ZMod n))
          ↔ ((x.val : ZMod n)) = (c : ZMod n) - (m : ZMod n) * (t.val : ZMod n) := by
        unfold z
        constructor
        · intro hh; linear_combination hh
        · intro hh; linear_combination hh
      by_cases hx : z n k m (x, t) = (c : ZMod n)
      · rw [if_pos hx, if_pos (hiff.mp hx)]
      · rw [if_neg hx, if_neg (fun hh => hx (hiff.mpr hh))]
    rw [Finset.sum_congr rfl (fun x _ => h x)]
    exact sum_cast_eq n _
  rw [Finset.sum_congr rfl (fun t _ => inner t)]
  simp

/-- Two distinct points share a block of at most one of the slope labellings. -/
lemma overlap (n k l : ℕ) [NeZero n] (hn : Nat.Prime n) (hk : k ≤ n) (hl : l ≤ n)
    (p p' : Fin n × Fin k) (hpp : p ≠ p') :
    (univ.filter (fun i : Fin l => lab n k i.val p = lab n k i.val p')).card ≤ 1 := by
  haveI : Fact (Nat.Prime n) := ⟨hn⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and, lab_eq_iff] at ha hb
  unfold z at ha hb
  have ea : ((p.1.val : ZMod n)) - ((p'.1.val : ZMod n))
      = ((a.val : ZMod n)) * (((p'.2.val : ZMod n)) - ((p.2.val : ZMod n))) := by
    linear_combination ha
  have eb : ((p.1.val : ZMod n)) - ((p'.1.val : ZMod n))
      = ((b.val : ZMod n)) * (((p'.2.val : ZMod n)) - ((p.2.val : ZMod n))) := by
    linear_combination hb
  have ec : (((a.val : ZMod n)) - ((b.val : ZMod n)))
      * (((p'.2.val : ZMod n)) - ((p.2.val : ZMod n))) = 0 := by
    linear_combination eb - ea
  rcases mul_eq_zero.mp ec with h | h
  · exact fin_cast_inj n l hl (by linear_combination h)
  · exfalso
    have ht : p.2 = p'.2 := by
      apply fin_cast_inj n k hk
      linear_combination - h
    have hx : p.1 = p'.1 := by
      apply fin_cast_inj n n (le_refl n)
      rw [ht] at ea
      linear_combination ea
    exact hpp (Prod.ext hx ht)

/-- The slope labellings give pairwise different partitions. -/
lemma distinct (n k l : ℕ) [NeZero n] (hn : Nat.Prime n) (hk : 2 ≤ k) (hl : l ≤ n)
    (i j : Fin l) (hij : i ≠ j) :
    ¬ (∀ p p' : Fin n × Fin k,
      (lab n k i.val p = lab n k i.val p') ↔ (lab n k j.val p = lab n k j.val p')) := by
  haveI : Fact (Nat.Prime n) := ⟨hn⟩
  intro hall
  have hab : ((i.val : ZMod n)) ≠ ((j.val : ZMod n)) := by
    intro h
    exact hij (fin_cast_inj n l hl h)
  set A : ZMod n := ((i.val : ZMod n)) with hA
  set B : ZMod n := ((j.val : ZMod n)) with hB
  have hn0 : 0 < n := hn.pos
  let w : Fin n := ⟨(-A).val, ZMod.val_lt _⟩
  let p : Fin n × Fin k := (⟨0, hn0⟩, ⟨0, by omega⟩)
  let p' : Fin n × Fin k := (w, ⟨1, by omega⟩)
  have hwz : ((w.val : ZMod n)) = -A := by
    show (((-A).val : ℕ) : ZMod n) = -A
    exact val_cast n _
  have hzip : z n k i.val p = 0 := by
    show ((((0 : ℕ)) : ZMod n)) + A * (((0 : ℕ)) : ZMod n) = 0
    push_cast
    ring
  have hzip' : z n k i.val p' = 0 := by
    show ((w.val : ZMod n)) + A * (((1 : ℕ)) : ZMod n) = 0
    rw [hwz]
    push_cast
    ring
  have hzjp : z n k j.val p = 0 := by
    show ((((0 : ℕ)) : ZMod n)) + B * (((0 : ℕ)) : ZMod n) = 0
    push_cast
    ring
  have hzjp' : z n k j.val p' = B - A := by
    show ((w.val : ZMod n)) + B * (((1 : ℕ)) : ZMod n) = B - A
    rw [hwz]
    push_cast
    ring
  have hleft : lab n k i.val p = lab n k i.val p' := by
    rw [lab_eq_iff, hzip, hzip']
  have hright := (hall p p').mp hleft
  rw [lab_eq_iff, hzjp, hzjp'] at hright
  have : B - A = 0 := hright.symm
  exact hab (by linear_combination - this)

end OMA.P_mo_407245_c2

open Finset OMA.S_mo_407245_c2 OMA.P_mo_407245_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_407245_c2.main := by
  intro n k l hn hk hkn hl hln hF
  haveI : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨p, p', hpp, hcard⟩ := hF (Fin n × Fin k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm])
    (fun i => lab n k i.val)
    (fun i p => lab_lt n k i.val p)
    (fun i c hc => fiber_card n k i.val c hc)
    (fun i j hij => distinct n k l hn hk hln i j hij)
  have h1 := overlap n k l hn hkn hln p p' hpp
  omega
