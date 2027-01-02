import OMAStatements.S_mo_393670_c2

namespace Encircled

open OMA.S_mo_393670_c2 OMA.S_mo_393670_c2.Diagram

lemma pack_inj : Function.Injective pack := fun xs => by
  induction xs with
  | nil => rintro (_ | _) h <;> simp_all [pack]
  | cons x xs ih =>
    rintro (_ | ⟨y, ys⟩) h <;> simp [pack] at h
    obtain ⟨rfl, ht⟩ := List.append_inj h.2 h.1
    rw [ih ht]

lemma word_inj : Function.Injective word := fun x y h => by
  simpa using congrArg Multiset.ofList (pack_inj h)

lemma length_code (a : Diagram) : (word (code a)).length = size a := by
  have aux (k : Region) : (word k).length = (k.map (·.length + 1)).sum := by
    conv_rhs => rw [← k.sort_eq (· ≤ ·)]
    exact List.length_flatMap ..
  induction a <;> simp_all [code, circle, size]
  omega

lemma invariant {a b : Diagram} (h : Plane a b) :
    code a = code b ∧ ∀ k, below a k = below b k := by
  induction h <;>
    simp_all [code, below, add_comm, add_left_comm, add_assoc, Finset.union_comm,
      Finset.union_left_comm]

lemma extract (b : Diagram) (w : List ℕ) (h : w ∈ code b) :
    ∃ x r, Plane b (join x r) ∧ code x = {w} ∧ (x = dot ∨ ∃ y, x = ring y) := by
  induction b with
  | empty => simp [code] at h
  | join a b ha hb =>
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨x, r, hr, hw⟩ := ha h
      exact ⟨x, _, (Plane.add hr (.refl b)).trans (.assoc ..), hw⟩
    · obtain ⟨x, r, hr, hw⟩ := hb h
      exact ⟨x, _, (Plane.comm a b).trans ((Plane.add hr (.refl a)).trans (.assoc ..)), hw⟩
  | _ => exact ⟨_, _, (Plane.unit _).symm, by simp_all [code, circle], by simp⟩

lemma zero_code (z : Diagram) (h : code z = 0) : Plane z empty := by
  induction z with
  | empty => exact .refl _
  | join u v hu hv =>
    simp [code] at h
    exact (Plane.add (hu h.1) (hv h.2)).trans (.unit _)
  | _ => simp [code, circle] at h

lemma finish {a y : Diagram} : (∃ r, Plane y (join a r) ∧ code r = 0) → Plane y a
  | ⟨r, hr, e⟩ => hr.trans ((Plane.add (.refl a) (zero_code r e)).trans (.unit _))

lemma split_code (a b : Diagram) (k : Region) (h : code b = code a + k) :
    ∃ r, Plane b (join a r) ∧ code r = k := by
  induction a generalizing b k with
  | empty => exact ⟨b, (Plane.unit b).symm.trans (.comm ..), by simpa [code] using h⟩
  | dot =>
    obtain ⟨x, r, hr, hw, rfl | ⟨y, rfl⟩⟩ := extract b [] (by simp [h, code])
    · exact ⟨r, hr, add_left_cancel ((invariant hr).1.symm.trans h)⟩
    · simp [code, circle] at hw
  | ring a ih =>
    obtain ⟨x, r, hr, hw, rfl | ⟨y, rfl⟩⟩ :=
      extract b (0 :: word (code a)) (by simp [h, code, circle])
    · simp [code] at hw
    have e : code y = code a := word_inj (by simpa [code, circle] using hw)
    have hp := hr.trans (Plane.add (.wrap (finish (ih y 0 (by simpa using e)))) (.refl r))
    exact ⟨r, hp, add_left_cancel ((invariant hp).1.symm.trans h)⟩
  | join a c ha hc =>
    rw [code, add_assoc] at h
    obtain ⟨u, hu, eu⟩ := ha b _ h
    obtain ⟨r, hr, er⟩ := hc u _ eu
    exact ⟨r, hu.trans ((Plane.add (.refl a) hr).trans (Plane.assoc ..).symm), er⟩

lemma same_word {s a b} (h : Same s a b) : canonicalWord s a = canonicalWord s b := by
  induction h with
  | flat e => simp only [canonicalWord, (invariant e).1, (invariant e).2]
  | infinity a b e =>
    simp only [canonicalWord, e, if_true]
    congr 1
    ext
    simp [below, code, add_comm (circle _)]
    tauto
  | _ => simp_all

lemma realize (a k c : Diagram) (w : List ℕ) (hc : Same true c (join a k))
    (h : w ∈ below a (code k)) : ∃ b, Same true c b ∧ word (code b) = w := by
  induction a generalizing k with
  | empty | dot => simp [below] at h
  | ring a ih =>
    have flip := hc.trans ((Same.infinity a k rfl).trans (.flat (.comm ..)))
    rcases Finset.mem_insert.mp h with he | he
    · exact ⟨_, flip, he.symm⟩
    · exact ih (ring k) flip he
  | join a d ha hd =>
    rcases Finset.mem_union.mp h with he | he
    · exact ha (join d k) (hc.trans (.flat (.assoc ..))) he
    · exact hd (join a k)
        (hc.trans (.flat ((Plane.add (.comm a d) (.refl k)).trans (.assoc ..)))) he

lemma selected (s : Bool) (a : Diagram) :
    ∃ b, Same s a b ∧ word (code b) = canonicalWord s a := by
  cases s
  · exact ⟨a, .flat (.refl _), rfl⟩
  · rcases Finset.mem_insert.mp (Finset.min'_mem _
      (Finset.insert_nonempty (word (code a)) (below a 0))) with e | e
    · exact ⟨a, .flat (.refl _), e.symm⟩
    · exact realize a empty a _ (.flat (Plane.unit a).symm) e

lemma same_size {s a b} (h : Same s a b) : size a = size b := by
  induction h with
  | flat e => rw [← length_code, ← length_code, (invariant e).1]
  | infinity => simp [size]; omega
  | _ => omega

end Encircled

open Encircled OMA.S_mo_393670_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_393670_c2.main := by
  intro s a b
  obtain ⟨x, hx, ex⟩ := selected s a
  refine ⟨by rw [← ex, length_code, same_size hx], fun he => ?_, same_word⟩
  obtain ⟨y, hy, ey⟩ := selected s b
  have h := word_inj (ex.trans (he.trans ey.symm))
  exact hx.trans ((Same.flat (finish (split_code y x 0 (by simpa using h)))).trans hy.symm)
