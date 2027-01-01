import OMAStatements.S_mo_393670_c2

open OMA.S_mo_393670_c2 OMA.S_mo_393670_c2.Diagram

namespace Encircled

lemma pack_inj : Function.Injective pack := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [pack]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [pack] at h
    | cons y ys =>
      change x.length :: (x ++ pack xs) = y.length :: (y ++ pack ys) at h
      obtain ⟨hl, he⟩ := List.cons.inj h
      obtain ⟨rfl, ht⟩ := List.append_inj he hl
      rw [ih ht]

lemma word_inj : Function.Injective word := by
  intro x y h
  have e : x.sort (· ≤ ·) = y.sort (· ≤ ·) := pack_inj h
  simpa only [Multiset.sort_eq] using congrArg (fun l : List (List ℕ) => (l : Region)) e

def weight (k : Region) := (k.map (fun w => w.length + 1)).sum

lemma length_word (k : Region) : (word k).length = weight k := by
  have aux (xs : List (List ℕ)) : (pack xs).length = weight (xs : Region) := by
    simp only [weight, Multiset.map_coe, Multiset.sum_coe]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (x.length :: (x ++ pack xs)).length = _
      simp only [List.length_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      omega
  unfold word
  simpa only [Multiset.sort_eq] using aux (k.sort (· ≤ ·))

lemma length_code (a : Diagram) : (word (code a)).length = size a := by
  induction a with
  | empty => rw [length_word]; simp [weight, code, size]
  | dot => rw [length_word]; simp [weight, code, size]
  | ring a ih => rw [length_word]; simp [code, circle, weight, ih, size]
  | join a b ha hb =>
    rw [length_word] at ha hb ⊢
    simp only [code, size, weight, Multiset.map_add, Multiset.sum_add] at *
    rw [ha, hb]

lemma invariant {a b : Diagram} (h : Plane a b) :
    code a = code b ∧ ∀ k, below a k = below b k := by
  induction h with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, fun k => (ih.2 k).symm⟩
  | trans _ _ ih ig => exact ⟨ih.1.trans ig.1, fun k => (ih.2 k).trans (ig.2 k)⟩
  | unit => simp [code, below]
  | comm => simp only [code, below, add_comm, Finset.union_comm, true_and, forall_const]
  | assoc =>
    simp only [code, below, add_assoc, Finset.union_assoc, true_and]
    intro k
    simp only [add_left_comm, add_comm, add_assoc]
  | add _ _ ih ig => simp only [code, below, ih.1, ig.1, ih.2, ig.2, true_and, forall_const]
  | wrap _ ih => simp only [code, below, ih.1, ih.2, true_and, forall_const]

lemma extract (b : Diagram) (w : List ℕ) (h : w ∈ code b) :
    ∃ x r, Plane b (join x r) ∧
      ((x = dot ∧ w = []) ∨ ∃ y, x = ring y ∧ w = 0 :: word (code y)) := by
  induction b with
  | empty => simp [code] at h
  | dot => exact ⟨dot, empty, (Plane.unit _).symm, .inl ⟨rfl, by simpa [code] using h⟩⟩
  | ring y => exact ⟨ring y, empty, (Plane.unit _).symm,
      .inr ⟨y, rfl, by simpa [code, circle] using h⟩⟩
  | join a b ha hb =>
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨x, r, hr, hw⟩ := ha h
      exact ⟨x, join r b, (Plane.add hr (.refl b)).trans (.assoc ..), hw⟩
    · obtain ⟨x, r, hr, hw⟩ := hb h
      exact ⟨x, join r a, (Plane.comm a b).trans
        ((Plane.add hr (.refl a)).trans (.assoc ..)), hw⟩

lemma zero_code : ∀ z, code z = 0 → Plane z empty := by
  intro z
  induction z with
  | empty => exact fun _ => .refl _
  | dot => simp [code]
  | ring => simp [code, circle]
  | join u v hu hv =>
    intro h0
    have hh : code u = 0 ∧ code v = 0 := by simpa [code] using h0
    exact (Plane.add (hu hh.1) (hv hh.2)).trans (.unit _)

lemma split_code (a b : Diagram) (k : Region) (h : code b = code a + k) :
    ∃ r, Plane b (join a r) ∧ code r = k := by
  induction a generalizing b k with
  | empty =>
    exact ⟨b, (Plane.unit b).symm.trans (.comm ..), by simpa [code] using h⟩
  | dot =>
    obtain ⟨x, r, hr, hw⟩ := extract b [] (by rw [h]; simp [code])
    rcases hw with ⟨rfl, _⟩ | ⟨_, _, he⟩
    · exact ⟨r, hr, add_left_cancel ((invariant hr).1.symm.trans h)⟩
    · contradiction
  | ring a ih =>
    obtain ⟨x, r, hr, hw⟩ := extract b (0 :: word (code a)) (by rw [h]; simp [code, circle])
    rcases hw with ⟨_, he⟩ | ⟨y, rfl, he⟩
    · contradiction
    have e := word_inj (List.cons.inj he).2
    obtain ⟨t, ht, hz⟩ := ih y 0 (by rw [e, add_zero])
    have hy := ht.trans ((Plane.add (.refl a) (zero_code t hz)).trans (.unit _))
    have hp := hr.trans (Plane.add (.wrap hy) (.refl r))
    exact ⟨r, hp, add_left_cancel ((invariant hp).1.symm.trans h)⟩
  | join a c ha hc =>
    rw [code, add_assoc] at h
    obtain ⟨u, hu, eu⟩ := ha b _ h
    obtain ⟨r, hr, er⟩ := hc u _ eu
    exact ⟨r, hu.trans ((Plane.add (.refl a) hr).trans (Plane.assoc ..).symm), er⟩

lemma complete {a b : Diagram} (h : word (code a) = word (code b)) : Plane a b := by
  obtain ⟨r, hr, e⟩ := split_code b a 0 (by rw [add_zero]; exact word_inj h)
  exact hr.trans ((Plane.add (.refl b) (zero_code r e)).trans (.unit _))

def roots (a : Diagram) := insert (word (code a)) (below a 0)

lemma same_roots {a b : Diagram} (h : Same true a b) : roots a = roots b := by
  induction h with
  | flat e => rw [roots, roots, (invariant e).1, (invariant e).2]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | infinity a b _ =>
    ext w
    simp only [roots, below, code, add_zero, Finset.mem_insert, Finset.mem_union]
    rw [add_comm (circle (code a)), add_comm (circle (code b))]
    tauto

lemma realize (a k : Diagram) (w : List ℕ) (h : w ∈ below a (code k)) :
    ∃ b, Same true (join a k) b ∧ word (code b) = w := by
  induction a generalizing k with
  | empty | dot => simp [below] at h
  | ring a ih =>
    have flip : Same true (join (ring a) k) (join a (ring k)) :=
      (Same.infinity a k rfl).trans (.flat (.comm ..))
    rcases Finset.mem_insert.mp h with he | he
    · exact ⟨_, flip, he.symm⟩
    · obtain ⟨b, hb, eb⟩ := ih (ring k) he
      exact ⟨b, flip.trans hb, eb⟩
  | join a c ha hc =>
    rcases Finset.mem_union.mp h with he | he
    · obtain ⟨b, hb, eb⟩ := ha (join c k) he
      exact ⟨b, (Same.flat (.assoc ..)).trans hb, eb⟩
    · obtain ⟨b, hb, eb⟩ := hc (join a k) he
      have p := (Plane.add (.comm a c) (.refl k)).trans (.assoc ..)
      exact ⟨b, (Same.flat p).trans hb, eb⟩

lemma selected (s : Bool) (a : Diagram) :
    ∃ b, Same s a b ∧ word (code b) = canonicalWord s a := by
  cases s with
  | false => exact ⟨a, .flat (.refl _), rfl⟩
  | true =>
    have hm : canonicalWord true a ∈ roots a := Finset.min'_mem _ (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hm with e | e
    · exact ⟨a, .flat (.refl _), e.symm⟩
    · obtain ⟨b, hb, eb⟩ := realize a empty _ e
      exact ⟨b, (Same.flat (Plane.unit a).symm).trans hb, eb⟩

lemma same_size {s a b} (h : Same s a b) : size a = size b := by
  induction h with
  | flat e => rw [← length_code, ← length_code, (invariant e).1]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | infinity => simp only [size]; omega

lemma flat_only {a b} (h : Same false a b) : Plane a b := by
  induction h with
  | flat e => exact e
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | infinity _ _ e => contradiction

end Encircled

open Encircled in
theorem OMA.solution : type_of% @OMA.S_mo_393670_c2.main := by
  intro s a b
  obtain ⟨x, hx, ex⟩ := selected s a
  refine ⟨by rw [← ex, length_code, same_size hx], ?_, ?_⟩
  · intro he
    obtain ⟨y, hy, ey⟩ := selected s b
    exact hx.trans ((Same.flat (complete (ex.trans (he.trans ey.symm)))).trans hy.symm)
  · intro h
    cases s with
    | false => exact congrArg word (invariant (flat_only h)).1
    | true =>
      have e := same_roots h
      unfold roots at e
      simp only [canonicalWord, if_true, e]
