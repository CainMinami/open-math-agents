import OMAStatements.S_mo_27738_c2

open OMA.S_mo_27738_c2

private theorem rad {b : ℤ} (h : 0 ≤ b) :
    (radius b : ℤ)^2 ≤ b ∧ b < ((radius b : ℤ)+1)^2 := by
  have h₁ := Nat.sqrt_le b.toNat
  have h₂ := Nat.lt_succ_sqrt b.toNat
  unfold radius
  rw [← Int.toNat_of_nonneg h] at * ; simp_all [sq]

private theorem choiceMem {b z : ℤ} (hb : 0 ≤ b) :
    z ∈ choices b ↔ z^2 ≤ b := by
  simp only [choices, List.mem_map, List.mem_range]
  obtain ⟨h₁,h₂⟩ := rad hb
  constructor
  · rintro ⟨j,hj,rfl⟩
    apply le_trans _ h₁
    rw [sq_le_sq, abs_of_nonneg (Nat.cast_nonneg (radius b) : (0 : ℤ) ≤ ↑(radius b)), abs_le]
    omega
  · intro hz
    have h : -(radius b : ℤ) ≤ z ∧ z ≤ radius b := by
      constructor
      · by_contra! hn
        have : z ≤ -((radius b : ℤ)+1) := by omega
        nlinarith
      · by_contra! hn
        have : (radius b : ℤ)+1 ≤ z := by omega
        nlinarith
    exact ⟨(z + radius b).toNat, by omega, by omega⟩

private theorem rootMem (b z : ℤ) : z ∈ roots b ↔ z^2 = b := by
  unfold roots
  dsimp only
  split
  · rename_i he
    split
    · rename_i hz
      rw [hz] at he
      simp [← he]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := (radius b : ℤ))).symm.trans (by rw [he])
  · rename_i hn
    simp only [List.not_mem_nil, false_iff]
    intro he
    subst b
    apply hn
    have e : (z^2).toNat = z.natAbs * z.natAbs := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg (sq_nonneg z), Nat.cast_mul, Int.natCast_natAbs, ← sq, sq_abs]
    rw [radius, e, Nat.sqrt_eq, Int.natCast_natAbs, sq_abs]

private theorem uniqueExt {l : List (List ℤ)} (hl : l.Nodup)
    (f : List ℤ → List ℤ) (hf : ∀ x, (f x).Nodup) :
    (l.flatMap fun xs => (f xs).map (fun z => z :: xs)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (hf x).map (by intro a b h; simpa using h), ?_⟩
  apply List.Pairwise.imp _ hl
  intro a b h x ha hb
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨w,_,hw⟩ := List.mem_map.mp hb
  exact h (List.cons.inj hw).2.symm

@[simp] private theorem enCons (z : ℤ) (xs : List ℤ) :
    energy (z :: xs) = z^2 + energy xs := by simp [energy]

private theorem enPos (xs : List ℤ) : 0 ≤ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons z xs ih => rw [enCons]; exact add_nonneg (sq_nonneg _) ih

private theorem parts (b : ℤ) (k : ℕ) (xs : List ℤ) :
    xs ∈ partials b k ↔ xs.length = k ∧ energy xs ≤ b := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [partials, energy]
  | succ k ih =>
    cases xs with
    | nil => simp [partials]
    | cons z xs =>
      simp only [partials, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, enCons, ih]
      constructor
      · rintro ⟨ys,⟨hl,hb⟩,w,hw,rfl,rfl⟩
        exact ⟨hl, by have := (choiceMem (sub_nonneg.mpr hb)).mp hw; omega⟩
      · rintro ⟨hl,hb⟩
        have he : energy xs ≤ b := by linarith [sq_nonneg z]
        exact ⟨xs,⟨hl,he⟩,z,(choiceMem (sub_nonneg.mpr he)).mpr (by omega),rfl,rfl⟩

private theorem partsND (b : ℤ) (k : ℕ) : (partials b k).Nodup := by
  induction k with
  | zero => simp only [partials]; split <;> simp
  | succ k ih =>
    rw [partials]
    refine uniqueExt ih (fun xs => choices (b - energy xs)) ?_
    intro xs
    unfold choices
    exact List.nodup_range.map (by intro a c h; dsimp at h; omega)

private theorem flatBound (l : List (List ℤ)) (f : List ℤ → List (List ℤ))
    (m : ℕ) (h : ∀ xs, (f xs).length ≤ m) :
    (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

private theorem bound (a : ℤ) (k : ℕ) :
    (partials (a^2-1) k).length ≤ (2*a.natAbs+1)^k := by
  induction k with
  | zero => rw [partials]; split <;> simp
  | succ k ih =>
    rw [partials, pow_succ (2*a.natAbs+1) k]
    refine le_trans (flatBound _ _ _ ?_) (Nat.mul_le_mul_right _ ih)
    intro xs
    simp only [List.length_map, choices, List.length_range]
    have h : (a^2-1-energy xs).toNat ≤ a.natAbs * a.natAbs := by
      rw [Int.toNat_le, Nat.cast_mul, Int.natCast_natAbs, ← sq, sq_abs]
      have := enPos xs
      omega
    have hr := Nat.sqrt_le_sqrt h
    rw [Nat.sqrt_eq] at hr
    unfold radius
    omega

theorem OMA.solution : type_of% @OMA.S_mo_27738_c2.main := by
  intro n a
  refine ⟨?_, ?_, fun k _ => bound a k⟩
  · intro xs
    cases n with
    | zero =>
      cases xs <;> simp only [solve] <;> split <;> simp_all [energy]
    | succ k =>
      cases xs with
      | nil => simp [solve]
      | cons z xs =>
        simp only [solve, List.mem_flatMap, List.mem_map, List.cons.injEq,
          List.length_cons, Nat.succ.injEq, enCons, parts, rootMem]
        constructor
        · rintro ⟨ys,⟨hl,_⟩,w,hw,rfl,rfl⟩
          exact ⟨hl, by omega⟩
        · rintro ⟨hl,he⟩
          exact ⟨xs,⟨hl,by linarith [sq_nonneg z]⟩,z,by omega,rfl,rfl⟩
  · cases n with
    | zero => simp only [solve]; split <;> simp
    | succ k =>
      rw [solve]
      refine uniqueExt (partsND _ _) (fun xs => roots (a^2-1-energy xs)) ?_
      intro xs
      unfold roots
      dsimp only
      split
      · split
        · simp
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
            List.nodup_nil, or_false, not_false_eq_true, and_true]
          omega
      · simp
