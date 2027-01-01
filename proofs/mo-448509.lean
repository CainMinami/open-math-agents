import OMAStatements.S_mo_448509
import Mathlib

namespace OMA.P448509
open OMA.S_mo_448509 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L7-L9 (via LTS Wiki)
lemma uniq {ι : Type*} [Fintype ι] (M : Mat ι) (v : ℕ) (h : freq M v = 1) (x y : ι × ι)
    (hx : entry M x = v) (hy : entry M y = v) : x = y := by
  exact Finset.card_le_one.mp h.le x (by simp [hx]) y (by simp [hy])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L11-L14 (via LTS Wiki)
lemma exists_of {ι : Type*} [Fintype ι] (M : Mat ι) (v : ℕ) (h : freq M v = 1) :
    ∃ x : ι × ι, entry M x = v := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < freq M v by omega)
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L16-L24 (via LTS Wiki)
lemma not_free {ι : Type*} [Fintype ι] (A : Mat ι) (i j : ι) (h : freq A (A i j) = 1) :
    i ∉ free A ∧ j ∉ free A := by
  exact ⟨fun hi => ((mem_filter.mp hi).2 j).1 h, fun hj => ((mem_filter.mp hj).2 i).2 h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L26-L32 (via LTS Wiki)
lemma of_not_free {ι : Type*} [Fintype ι] (A : Mat ι) (i : ι) (hi : i ∉ free A) :
    ∃ j, freq A (A i j) = 1 ∨ freq A (A j i) = 1 := by
  by_contra hc
  push Not at hc
  apply hi
  simp only [free, mem_filter, mem_univ, true_and]
  exact hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L34-L37 (via LTS Wiki)
lemma mem_cand {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (p : Equiv.Perm ι) :
    p ∈ cand A B ↔ ∀ i j, freq A (A i j) = 1 → B (p i) (p j) = A i j := by
  unfold cand
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L39-L44 (via LTS Wiki)
lemma freq_perm {ι : Type*} [Fintype ι] (A B : Mat ι) (p : Equiv.Perm ι)
    (h : ∀ i j, B (p i) (p j) = A i j) (v : ℕ) : freq A v = freq B v := by
  apply Finset.card_equiv (Equiv.prodCongr p p)
  rintro ⟨i, j⟩
  simp only [Finset.mem_filter]
  simp [entry, h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L46-L101 (via LTS Wiki)
lemma part1 {ι : Type*} [Fintype ι] (A : Mat ι) :
    (Fintype.card ι)^2-(Fintype.card ι-(free A).card)^2 ≤
      2*((Fintype.card ι)^2-(labels A).card) := by
  classical
  -- A singleton label has its unique position in the square on the pinned indices.
  let T := (free A)ᶜ ×ˢ (free A)ᶜ
  have sub : (labels A).filter (fun v => freq A v = 1) ⊆ T.image (entry A) := by
    intro v hv
    have h := (mem_filter.mp hv).2
    obtain ⟨⟨i,j⟩,eq⟩ := exists_of A v h
    refine mem_image.mpr ⟨(i,j), ?_, eq⟩
    rw [←eq] at h
    simpa only [T, mem_product, mem_compl] using not_free A i j h
  have cap := (card_le_card sub).trans card_image_le
  dsimp only [T] at cap
  rw [card_product, card_compl, ←sq] at cap
  -- Sum 2 ≤ multiplicity + indicator(multiplicity=1) over distinct labels.
  have total : (∑ v ∈ labels A, freq A v) = Fintype.card ι ^ 2 := by
    rw [show Fintype.card ι ^ 2 = (univ : Finset (ι × ι)).card by simp [sq],
      card_eq_sum_card_image (entry A)]
    rfl
  have count : (∑ _v ∈ labels A, 2) ≤
      ∑ v ∈ labels A, (freq A v + if freq A v = 1 then 1 else 0) := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    have : 0 < freq A (entry A x) := card_pos.mpr ⟨x,by simp⟩
    split <;> omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,total,←card_filter] at count
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L103-L115 (via LTS Wiki)
lemma part2 {ι : Type*} [Fintype ι] (A : Mat ι) (hN : 0 < Fintype.card ι) :
    (free A).card ≤ 2*((Fintype.card ι)^2-(labels A).card)/(Fintype.card ι) := by
  have h1 := part1 A
  have hF : (free A).card ≤ Fintype.card ι := card_le_univ _
  rw [Nat.le_div_iff_mul_le hN]
  generalize Fintype.card ι = N at *
  generalize (free A).card = F at *
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hF
  have e1 : (F + k)^2 = k^2 + F*(F+2*k) := by ring
  have e2 : F * (F + k) ≤ F * (F + 2*k) := Nat.mul_le_mul_left _ (by omega)
  have e3 : F + k - F = k := by omega
  rw [e3] at h1
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L117-L123 (via LTS Wiki)
lemma part3 {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) :
    similar A B ↔ (∀ v, freq A v = freq B v) ∧ ∃ p ∈ cand A B, ∀ i j, B (p i) (p j) = A i j := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨freq_perm A B p hp, p, (mem_cand A B p).mpr (fun i j _ => hp i j), hp⟩
  · rintro ⟨-, p, -, hp⟩
    exact ⟨p, hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L125-L133 (via LTS Wiki)
lemma forced_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}
    (hf : ∀ v, freq A v = freq B v) {p : Equiv.Perm ι} (hp : p ∈ cand A B) {i t : ι}
    (h : forced A B i t) : p i = t := by
  have hp' := (mem_cand A B p).mp hp
  rcases h with ⟨j, u, h1, h2⟩ | ⟨j, u, h1, h2⟩
  · have := uniq B (A i j) (by rw [← hf]; exact h1) (p i, p j) (t, u) (hp' i j h1) h2
    exact congrArg Prod.fst this
  · have := uniq B (A j i) (by rw [← hf]; exact h1) (p j, p i) (u, t) (hp' j i h1) h2
    exact congrArg Prod.snd this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L135-L169 (via LTS Wiki)
lemma part4a {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}
    (hf : ∀ v, freq A v = freq B v) : (cand A B).Nonempty ↔ consistent A B := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun i t u h1 h2 => ?_, fun i j t h1 h2 => ?_⟩
    · rw [← forced_eq hf hp h1, ← forced_eq hf hp h2]
    · apply p.injective
      rw [forced_eq hf hp h1, forced_eq hf hp h2]
  · rintro ⟨hfun, hinj⟩
    classical
    let D : ι → Prop := fun i => ∃ t, forced A B i t
    let f : {i // D i} → ι := fun i => i.2.choose
    have hfi : ∀ i, forced A B i.1 (f i) := fun i => i.2.choose_spec
    have finj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact hinj a.1 b.1 (f a) (hfi a) (hab ▸ hfi b)
    let e := Equiv.ofInjective f finj
    let p : Equiv.Perm ι := e.extendSubtype
    have hpi : ∀ i t, forced A B i t → p i = t := by
      intro i t h
      have hD : D i := ⟨t, h⟩
      have : p i = f ⟨i, hD⟩ := by
        simp only [p]
        rw [Equiv.extendSubtype_apply_of_mem e i hD]
        rfl
      rw [this]
      exact hfun i _ _ (hfi ⟨i, hD⟩) h
    refine ⟨p, (mem_cand A B p).mpr ?_⟩
    intro i j hij
    obtain ⟨⟨t, u⟩, htu⟩ := exists_of B (A i j) (by rw [← hf]; exact hij)
    have h1 : forced A B i t := Or.inl ⟨j, u, hij, htu⟩
    have h2 : forced A B j u := Or.inr ⟨i, t, hij, htu⟩
    rw [hpi i t h1, hpi j u h2]
    exact htu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L171-L186 (via LTS Wiki)
lemma part4b {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}
    (hf : ∀ v, freq A v = freq B v) {p : Equiv.Perm ι} (hp : p ∈ cand A B) :
    ∀ q : Equiv.Perm ι, q ∈ cand A B ↔ ∀ i ∉ free A, q i = p i := by
  have hp' := (mem_cand A B p).mp hp
  intro q
  constructor
  · intro hq i hi
    obtain ⟨j, hj | hj⟩ := of_not_free A i hi
    · exact forced_eq hf hq (Or.inl ⟨j, p j, hj, hp' i j hj⟩)
    · exact forced_eq hf hq (Or.inr ⟨j, p j, hj, hp' j i hj⟩)
  · intro hq
    rw [mem_cand]
    intro i j hij
    obtain ⟨hi, hj⟩ := not_free A i j hij
    rw [hq i hi, hq j hj]
    exact hp' i j hij

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L188-L206 (via LTS Wiki)
lemma part4c {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}
    (hf : ∀ v, freq A v = freq B v) {p : Equiv.Perm ι} (hp : p ∈ cand A B) :
    (cand A B).card = (free A).card.factorial := by
  classical
  have h : cand A B = univ.filter (fun q : Equiv.Perm ι => ∀ i ∉ free A, q i = p i) := by
    ext q
    simp only [mem_filter, mem_univ, true_and]
    exact part4b hf hp q
  rw [h, ← Fintype.card_subtype]
  let e1 : {q : Equiv.Perm ι // ∀ i ∉ free A, q i = p i} ≃
      {g : Equiv.Perm ι // ∀ a, ¬ (a ∈ free A) → g a = a} :=
    Equiv.subtypeEquiv (Equiv.mulLeft p⁻¹) (by
      intro q
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      show q a = p a ↔ p⁻¹ (q a) = a
      rw [Equiv.Perm.inv_eq_iff_eq])
  rw [Fintype.card_congr (e1.trans (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ free A)).symm),
    Fintype.card_perm]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L208-L242 (via LTS Wiki)
lemma part5a {n m : ℕ} (A B : Mat (Fin n)) (hA : ∀ i, A i i ≤ 2) :
    similar (padded A m) (padded B m) → similar A B := by
  rintro ⟨P, hP⟩
  have hl : ∀ a, ∃ b, P (.inl a) = .inl b := by
    intro a
    rcases hc : P (.inl a) with b | x
    · exact ⟨b, rfl⟩
    · have h := hP (.inl a) (.inl a)
      rw [hc] at h
      change 3 + (finProdFinEquiv (x,x)).val = A a a at h
      have := hA a
      omega
  choose f hf using hl
  have finj : Function.Injective f := by
    intro a b h
    have := hf a
    rw [h, ← hf b] at this
    exact Sum.inl_injective (P.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), fun i j => ?_⟩
  simp only [Equiv.ofBijective_apply]
  have := hP (.inl i) (.inl j)
  rw [hf i, hf j] at this
  exact this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L244-L250 (via LTS Wiki)
lemma part5a' {n m : ℕ} (A B : Mat (Fin n)) :
    similar A B → similar (padded A m) (padded B m) := by
  rintro ⟨p, hp⟩
  refine ⟨Equiv.sumCongr p (Equiv.refl _), ?_⟩
  rintro (i | i) (j | j)
  · exact hp i j
  all_goals rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L252-L259 (via LTS Wiki)
lemma part5b {n : ℕ} (A : Mat (Fin n)) (m : ℕ) : m^2 ≤ (labels (padded A m)).card := by
  have h : (univ : Finset (Fin m × Fin m)).card ≤ (labels (padded A m)).card := by
    apply card_le_card_of_injOn (fun p => 3 + (finProdFinEquiv p).val)
    · intro p _
      exact mem_image.mpr ⟨(.inr p.1, .inr p.2), mem_univ _, rfl⟩
    · intro p _ q _ h
      exact finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel h))
  simpa [sq] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L261-L272 (via LTS Wiki)
lemma part5c {n : ℕ} (A : Mat (Fin n)) (h : ℕ) :
    ((n+n^h)^2-(labels (padded A (n^h))).card)^h ≤ 2^h*(n+n^h)^(h+1) := by
  have hL := part5b A (n^h)
  generalize (labels (padded A (n^h))).card = L at *
  have h1 : (n+n^h)^2 - L ≤ 2*n*(n+n^h) := by
    rw [Nat.sub_le_iff_le_add]
    nlinarith
  calc ((n+n^h)^2 - L)^h ≤ (2*n*(n+n^h))^h := Nat.pow_le_pow_left h1 h
    _ = 2^h * (n^h * (n+n^h)^h) := by rw [mul_pow, mul_pow]; ring
    _ ≤ 2^h * ((n+n^h) * (n+n^h)^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2^h*(n+n^h)^(h+1) := by ring

end OMA.P448509

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/mo-448509.lean#L276-L281 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_448509.main := by
  refine ⟨fun ι _ _ A B => ⟨OMA.P448509.part1 A, OMA.P448509.part2 A, OMA.P448509.part3 A B,
    fun hf => ⟨OMA.P448509.part4a hf, fun p hp =>
      ⟨OMA.P448509.part4c hf hp, OMA.P448509.part4b hf hp⟩⟩⟩,
    fun n m A B hA _ => ⟨⟨OMA.P448509.part5a A B (fun i => (hA i i).trans (by decide)), OMA.P448509.part5a' A B⟩,
      OMA.P448509.part5b A m, fun h => OMA.P448509.part5c A h⟩⟩
