import OMAStatements.S_mo_414650_c2

open OMA.S_mo_414650_c2
namespace RowCount
noncomputable section

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → ℚ

def space (A : Fin n → Row n) (k : ℕ) (x : Row n) : Prop :=
  ∀ i : Fin n, i.val < k → A i ⬝ᵥ x = 0

def detects (V : Row n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ x, V x → (∀ j ∈ S, x j = 0) → x = 0

/- Choose a vector of minimal support on S on which the next equation
is nonzero. Any coordinate in that support may be dropped. -/
theorem dropCoord (A : Fin n → Row n) (i : Fin n) (S : Finset (Fin n))
    (hS : detects (space A i.val) S) (hi : space A i.val (A i))
    (hne : A i ≠ 0) :
    ∃ j ∈ S, detects (space A (i.val + 1)) (S.erase j) := by
  classical
  let supp (x : Row n) := S.filter fun j => x j ≠ 0
  have ex : ∃ m : ℕ, ∃ x, space A i.val x ∧ A i ⬝ᵥ x ≠ 0 ∧ (supp x).card = m :=
    ⟨_, A i, hi, mt dotProduct_self_eq_zero.mp hne, rfl⟩
  obtain ⟨x, hx, hx', hm⟩ := Nat.find_spec ex
  have hj : ∃ j ∈ S, x j ≠ 0 := by
    by_contra! h
    exact hx' (by rw [hS x hx h, dotProduct_zero])
  obtain ⟨j, hj, hjx⟩ := hj
  refine ⟨j, hj, ?_⟩
  intro y hy hz
  by_cases h : y j = 0
  · apply hS y (fun l hl => hy l (by omega))
    intro l hl
    by_cases e : l = j
    · exact e.symm ▸ h
    exact hz l (Finset.mem_erase.mpr ⟨e, hl⟩)
  let z := x - (x j / y j) • y
  have hz' : space A i.val z := by
    intro l hl
    simp [z, dotProduct_sub, dotProduct_smul, hx l hl, hy l (by omega)]
  have hn : A i ⬝ᵥ z ≠ 0 := by
    simpa [z, dotProduct_sub, dotProduct_smul, hy i (by omega)] using hx'
  have sub : supp z ⊆ supp x := by
    intro l hl
    obtain ⟨hl, hnz⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_filter.mpr ⟨hl, ?_⟩
    by_cases e : l = j
    · exact e.symm ▸ hjx
    simpa [z, hz l (Finset.mem_erase.mpr ⟨e, hl⟩)] using hnz
  have lt : supp z ⊂ supp x := by
    refine (Finset.ssubset_iff_of_subset sub).mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjx⟩, ?_⟩
    simp [supp, z, div_mul_cancel₀ _ h]
  exact False.elim ((Nat.not_lt_of_ge (Nat.find_min' ex ⟨z, hz', hn, rfl⟩))
    (hm ▸ Finset.card_lt_card lt))

structure Good (A : Fin n → Row n) : Prop where
  tern : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1
  nz : ∀ i, A i ≠ 0
  orth : ∀ i j, i ≠ j → A i ⬝ᵥ A j = 0

theorem Good.mem {A : Fin n → Row n} (ha : Good A) (i : Fin n) :
    space A i.val (A i) :=
  fun j hj => ha.orth j i (ne_of_lt (show j < i from hj))

theorem coords {A : Fin n → Row n} (ha : Good A) (k : ℕ) (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = n - k ∧ detects (space A k) S := by
  induction k with
  | zero =>
    exact ⟨Finset.univ, by simp, fun x _ h => funext fun j => h j (Finset.mem_univ _)⟩
  | succ k ih =>
    obtain ⟨S, hc, hs⟩ := ih (by omega)
    let i : Fin n := ⟨k, hk⟩
    obtain ⟨j, hj, hd⟩ := dropCoord A i S hs (ha.mem i) (ha.nz i)
    exact ⟨S.erase j, by rw [Finset.card_erase_of_mem hj, hc]; omega, hd⟩

def CanRead (V : Row n → Prop) (d : ℕ) : Prop :=
  ∃ f : Fin d → Fin n, ∀ x, V x → (∀ j, x (f j) = 0) → x = 0

theorem readable {A : Fin n → Row n} (ha : Good A) (i : Fin n) :
    CanRead (space A i.val) (n - i.val) := by
  obtain ⟨S, hc, hs⟩ := coords ha i.val i.isLt.le
  let e : S ≃ Fin (n - i.val) := Fintype.equivFinOfCardEq (by simpa using hc)
  refine ⟨fun j => (e.symm j).val, fun x hx h => hs x hx ?_⟩
  intro j hj
  simpa using h (e ⟨j, hj⟩)

def digit (x : ℚ) : Fin 3 := if x = -1 then 0 else if x = 0 then 1 else 2

def Code (n : ℕ) := (i : Fin n) → Fin (n - i.val) → Fin 3

def encode (A : Fin n → Row n) (ha : Good A) : Code n :=
  fun i j => digit (A i (Classical.choose (readable ha i) j))

theorem recover {A B : Fin n → Row n} (ha : Good A) (hb : Good B)
    (he : encode A ha = encode B hb) : A = B := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv : space A i.val = space B i.val := by
      funext x
      apply propext
      exact ⟨fun h l hl => by rw [← ih l hl]; exact h l hl,
             fun h l hl => by rw [ih l hl]; exact h l hl⟩
    have hf : Classical.choose (readable ha i) = Classical.choose (readable hb i) := by
      generalize_proofs h₁ h₂
      revert h₁
      rw [hv]
      intro
      rfl
    apply sub_eq_zero.mp
    apply Classical.choose_spec (readable ha i)
    · have hm := hb.mem i
      rw [← hv] at hm
      intro l hl
      rw [dotProduct_sub, ha.mem i l hl, hm l hl, sub_zero]
    intro j
    have h := congrFun (congrFun he i) j
    unfold encode at h
    rw [← hf] at h
    rw [Pi.sub_apply, sub_eq_zero]
    generalize Classical.choose (readable ha i) j = l at *
    rcases ha.tern i l with ha'|ha'|ha' <;> rcases hb.tern i l with hb'|hb'|hb' <;>
      (revert h; rw [ha', hb']; decide)

abbrev Classes (n : ℕ) := Quot (@SignedPermutation n)
abbrev Choices (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

def sign (b : Bool) : ℚ := if b then -1 else 1

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

theorem sign_ne (b : Bool) : sign b ≠ 0 := by
  cases b <;> norm_num [sign]

def rows (A : OrthogonalTernary n) (g : Choices n) (i : Fin n) : Row n :=
  sign (g.2 i) • A.val (g.1 i)

theorem row_ne (A : OrthogonalTernary n) (i : Fin n) : A.val i ≠ 0 :=
  fun h => A.property.2.1 (Matrix.det_eq_zero_of_row_eq_zero i (fun j => congrFun h j))

theorem goodRows (A : OrthogonalTernary n) (g : Choices n) : Good (rows A g) where
  tern i j := by
    simp only [rows, Pi.smul_apply, smul_eq_mul]
    rcases sign_cases (g.2 i) with hs | hs <;>
      rcases A.property.1 (g.1 i) j with h | h | h <;> norm_num [hs, h]
  nz i := smul_ne_zero (sign_ne _) (row_ne A _)
  orth i j h := by
    have ho : A.val (g.1 i) ⬝ᵥ A.val (g.1 j) = 0 :=
      A.property.2.2 _ _ (g.1.injective.ne h)
    simp [rows, smul_dotProduct, dotProduct_smul, ho]

theorem sameClass {A B : OrthogonalTernary n} {g f : Choices n}
    (h : rows A g = rows B f) : SignedPermutation A B := by
  refine ⟨f.1.symm.trans g.1, Equiv.refl _, fun i =>
    sign (f.2 (f.1.symm i)) * sign (g.2 (f.1.symm i)), fun _ => 1, ?_, fun _ => Or.inl rfl, ?_⟩
  · intro i
    rcases sign_cases (f.2 (f.1.symm i)) with h₁|h₁ <;>
      rcases sign_cases (g.2 (f.1.symm i)) with h₂|h₂ <;> norm_num [h₁, h₂]
  intro i j
  have he := congrFun (congrFun h (f.1.symm i)) j
  simp only [rows, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at he
  simp only [Equiv.trans_apply, Equiv.refl_apply, mul_one, mul_assoc, he]
  rcases sign_cases (f.2 (f.1.symm i)) with hs|hs <;> simp [hs]

theorem freeRows (A : OrthogonalTernary n) {g f : Choices n}
    (h : rows A g = rows A f) : g = f := by
  have hp : g.1 = f.1 := by
    apply Equiv.ext; intro i
    by_contra hi
    have ho : A.val (g.1 i) ⬝ᵥ A.val (f.1 i) = 0 := A.property.2.2 _ _ hi
    have hz : rows A g i ⬝ᵥ rows A f i = 0 := by
      simp [rows, smul_dotProduct, dotProduct_smul, ho]
    rw [h, dotProduct_self_eq_zero] at hz
    exact (goodRows A f).nz i hz
  refine Prod.ext hp (funext fun i => ?_)
  have he := congrFun h i
  unfold rows at he
  rw [hp] at he
  have hs := smul_left_injective ℚ (row_ne A (f.1 i)) he
  exact (show ∀ a b : Bool, sign a = sign b → a = b by decide) _ _ hs

def pack (x : Classes n × Choices n) : Code n :=
  encode _ (goodRows x.1.out x.2)

theorem pack_inj : Function.Injective (@pack n) := by
  rintro ⟨a,g⟩ ⟨b,f⟩ he
  have h := recover (goodRows a.out g) (goodRows b.out f) he
  have hab : a = b := a.out_eq.symm.trans ((Quot.sound (sameClass h)).trans b.out_eq)
  subst b
  exact Prod.ext rfl (freeRows a.out h)

theorem triangle (n : ℕ) : ∑ i : Fin n, (n - i.val) = n * (n + 1) / 2 := by
  have h : ∑ i : Fin n, (n - i.val) = ∑ i : Fin n, (i.val + 1) := by
    refine Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ ?_
    intro i
    change n - i.val = n - (i.val + 1) + 1
    omega
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i + 1), ← Finset.sum_range_succ' (fun i => i) n |>.trans (Nat.add_zero _)]
  rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

end
end RowCount

open RowCount

theorem OMA.solution : type_of% @OMA.S_mo_414650_c2.main := by
  intro n
  classical
  let _ : Fintype (Code n) := by unfold Code; infer_instance
  have h := Nat.card_le_card_of_injective (@pack n) pack_inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Choices n),
      Nat.card_eq_fintype_card (α := Code n)] at h
  unfold Choices Code at h
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_pi, Finset.prod_pow_eq_pow_sum, triangle] at h
  exact h
