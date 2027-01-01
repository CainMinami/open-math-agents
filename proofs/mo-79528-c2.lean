import OMAStatements.S_mo_79528_c2

open OMA.S_mo_79528_c2 Filter
namespace Compression
variable {F : Type} [Group F] {x : ℕ → F}

private theorem gen (x : ℕ → F) {i n : ℕ} (h : i < n) :
    x i ∈ rankGroup x ↑n :=
  Subgroup.subset_closure ⟨i, WithTop.coe_lt_coe.mpr h, rfl⟩

private theorem onTwo {a b : F →* F} (h : ∀ i : ℕ, i < 2 → a (x i) = b (x i))
    {z : F} (hz : z ∈ rankGroup x 2) : a z = b z := by
  apply MonoidHom.eqOn_closure (s := x '' {i | (i : WithTop ℕ) < 2}) _ hz
  rintro _ ⟨i, hi, rfl⟩
  exact h i (WithTop.coe_lt_coe.mp (show (i : WithTop ℕ) < ↑(2 : ℕ) by simpa using hi))

/-- 将第 0、1、k 个生成元压入前两个生成元生成的子群，其余生成元不动。 -/
private theorem step (hx : RelFree x) (d : Detects x) (e : Embeds x 5 2)
    (k : ℕ) (_hk : 2 ≤ k) :
    ∃ t : F →* F, Function.Injective t ∧
      (∀ i, i < 2 ∨ i = k → t (x i) ∈ rankGroup x 2) ∧
      ∀ i, 2 ≤ i → i ≠ k → t (x i) = x i := by
  obtain ⟨u, hu⟩ := e
  let j (i : ℕ) := if i < 2 then i else 2
  let v (i : ℕ) : rankGroup x 5 :=
    ⟨x (j i), by
      have h : j i < 5 := by unfold j; split <;> omega
      simpa using gen x h⟩
  obtain ⟨t, ht⟩ := hx.2 (fun i => if i < 2 ∨ i = k then ↑(u (v i)) else x i)
  refine ⟨t, ?_, fun i hi => by rw [ht, if_pos hi]; exact (u (v i)).property,
    fun i hi hn => by rw [ht, if_neg (by omega)]⟩
  intro a b hab
  by_contra hne
  obtain ⟨f, hf⟩ := d (a / b) (div_ne_one.mpr hne)
  let B := rankGroup x 2
  let C := rankGroup x 5
  -- 第 3、4 个生成元独立存放其余变量的二元词，便于随后用 r 还原。
  obtain ⟨w, hw⟩ := hx.2 (fun i => x (i + 3))
  have wc : B ≤ C.comap w := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i, hi, rfl⟩
    have h : i < 2 := WithTop.coe_lt_coe.mp (show (i : WithTop ℕ) < ↑(2 : ℕ) by simpa using hi)
    change w (x i) ∈ rankGroup x 5
    rw [hw]
    simpa using gen x (show i + 3 < 5 by omega)
  let y (i : ℕ) : C := if i < 2 ∨ i = k then v i else
    ⟨w ↑(f (x i)), wc (f (x i)).property⟩
  obtain ⟨s, hs⟩ := hx.2 (fun i => ↑(y i))
  have sc : ∀ z, s z ∈ C := by
    have h : Subgroup.closure (Set.range x) ≤ C.comap s := by
      apply (Subgroup.closure_le _).2
      rintro _ ⟨i, rfl⟩
      change s (x i) ∈ C
      rw [hs]
      exact (y i).property
    rw [hx.1] at h
    exact fun z => h (show z ∈ (⊤ : Subgroup F) from trivial)
  let S := s.codRestrict C sc
  have sy (i) : S (x i) = y i := Subtype.ext (hs i)
  obtain ⟨g, hg⟩ := hx.2 (fun i => if i < 2 then x i else ↑(u (y i)))
  have fact : (B.subtype.comp u).comp S = g.comp t := by
    apply DFunLike.ext
    intro z
    have hz : z ∈ Subgroup.closure (Set.range x) := by rw [hx.1]; trivial
    apply MonoidHom.eqOn_closure (s := Set.range x) _ hz
    rintro _ ⟨i, rfl⟩
    change ↑(u (S (x i))) = g (t (x i))
    rw [sy, ht]
    split
    · rename_i hi
      rw [onTwo (x := x) (a := g) (b := MonoidHom.id F)
        (fun l hl => by rw [hg, if_pos hl]; rfl) (u (v i)).property]
      simp only [y, if_pos hi, MonoidHom.id_apply]
    · rename_i hi
      rw [hg, if_neg (by omega)]
  have sab : S a = S b := by
    apply hu
    apply Subtype.ext
    change ((B.subtype.comp u).comp S) a = ((B.subtype.comp u).comp S) b
    rw [fact]; simp [hab]
  let p := B.subtype.comp f
  obtain ⟨r, hr⟩ := hx.2 (fun i => if i < 2 then p (x i) else
    if i = 2 then p (x k) else x (i - 3))
  have rev : r.comp s = p := by
    apply DFunLike.ext
    intro z
    have hz : z ∈ Subgroup.closure (Set.range x) := by rw [hx.1]; trivial
    apply MonoidHom.eqOn_closure (s := Set.range x) _ hz
    rintro _ ⟨i, rfl⟩
    change r (s (x i)) = p (x i)
    rw [hs]
    unfold y
    split
    · rename_i hi
      change r (x (j i)) = _
      rw [hr]
      by_cases h : i < 2
      · simp only [j, if_pos h]
      · have hi' : i = k := hi.resolve_left h
        rw [show j i = 2 from if_neg h, hi']; norm_num
    · exact onTwo (x := x) (a := r.comp w) (b := MonoidHom.id F)
        (fun l _ => by simp [hw, hr]) (f (x i)).property
  have he : p a = p b := by
    have h : s a = s b := congrArg Subtype.val sab
    rw [← rev]; simp [h]
  apply hf
  rw [map_div, div_eq_one]
  exact Subtype.ext he

private theorem build (hx : RelFree x) (d : Detects x) (e : Embeds x 5 2) :
    ∃ f : F →* rankGroup x 2, Function.Injective f := by
  choose t inj into fixed using fun n : ℕ => step hx d e (n+2) (by omega)
  -- 新的代换先作用，已处理的尾部生成元的像因而保持不变。
  let E : ℕ → F →* F := Nat.rec (MonoidHom.id F) (fun n a => a.comp (t n))
  have ei (n) : Function.Injective (E n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih => exact ih.comp (inj n)
  let B := rankGroup x 2
  have preserve (n) : B ≤ B.comap (E n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      apply (Subgroup.closure_le _).2
      rintro _ ⟨i, hi, rfl⟩
      have h : i < 2 := WithTop.coe_lt_coe.mp (show (i : WithTop ℕ) < ↑(2 : ℕ) by simpa using hi)
      exact ih (into n i (Or.inl h))
  obtain ⟨l, hl⟩ := hx.2 (fun i => E (i+1) (x (i+2)))
  have stable (i n : ℕ) (h : i+1 ≤ n) : E n (x (i+2)) = l (x i) := by
    induction n, h using Nat.le_induction with
    | base => exact (hl i).symm
    | succ n hn ih =>
      change E n (t n (x (i+2))) = _
      rw [fixed n _ (by omega) (by omega), ih]
  have lb : ∀ z, l z ∈ B := by
    have h : Subgroup.closure (Set.range x) ≤ B.comap l := by
      apply (Subgroup.closure_le _).2
      rintro _ ⟨i, rfl⟩
      change l (x i) ∈ B
      rw [hl]
      exact preserve i (into i _ (Or.inr rfl))
    rw [hx.1] at h
    exact fun z => h (show z ∈ (⊤ : Subgroup F) from trivial)
  obtain ⟨w, hw⟩ := hx.2 (fun i => x (i+2))
  obtain ⟨r, hr⟩ := hx.2 (fun i => x (i-2))
  have left (z : F) : r (w z) = z := by
    have hz : z ∈ Subgroup.closure (Set.range x) := by rw [hx.1]; trivial
    apply MonoidHom.eqOn_closure (s := Set.range x) (f := r.comp w) (g := MonoidHom.id F) _ hz
    rintro _ ⟨i, rfl⟩
    simp [hw, hr]
  have ev (z : F) : ∀ᶠ n in atTop, E n (w z) = l z := by
    have hz : z ∈ Subgroup.closure (Set.range x) := by rw [hx.1]; trivial
    induction hz using Subgroup.closure_induction with
    | mem z h =>
      obtain ⟨i, rfl⟩ := h
      rw [hw]
      exact eventually_atTop.2 ⟨i+1, stable i⟩
    | one => simp
    | mul a b _ _ ha hb =>
      filter_upwards [ha, hb] with n h k
      simp only [map_mul, h, k]
    | inv a _ ha =>
      filter_upwards [ha] with n h
      simp only [map_inv, h]
  refine ⟨l.codRestrict B lb, ?_⟩
  intro a b h
  have he : l a = l b := congrArg Subtype.val h
  obtain ⟨n, h₁, h₂⟩ := ((ev a).and (ev b)).exists
  exact (left a).symm.trans ((congrArg r (ei n (h₁.trans (he.trans h₂.symm)))).trans (left b))

end Compression

theorem OMA.solution : type_of% @OMA.S_mo_79528_c2.main := by
  intro F inst x hx
  constructor
  · intro all
    refine ⟨?_, all 5 2 le_rfl (by norm_num)⟩
    obtain ⟨u, hu⟩ := all ⊤ 2 le_rfl (by simpa using WithTop.coe_lt_top (2 : ℕ))
    have ht : rankGroup x ⊤ = ⊤ := by
      simpa [rankGroup, Set.image_univ] using hx.1
    let f := (MonoidHom.id F).codRestrict (rankGroup x ⊤) (by intro z; rw [ht]; trivial)
    intro z hz
    refine ⟨u.comp f, fun he => hz ?_⟩
    have h : f z = 1 := hu (he.trans (map_one u).symm)
    exact congrArg Subtype.val h
  · rintro ⟨d, e⟩ m n hn _
    obtain ⟨f, hf⟩ := Compression.build hx d e
    have h : rankGroup x 2 ≤ rankGroup x n :=
      Subgroup.closure_mono (Set.image_mono (fun _ hi => lt_of_lt_of_le hi hn))
    refine ⟨(Subgroup.inclusion h).comp (f.comp (rankGroup x m).subtype), ?_⟩
    intro a b hab
    exact Subtype.ext (hf (Subtype.ext (congrArg (fun z : rankGroup x n => (z : F)) hab)))
