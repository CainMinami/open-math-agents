import OMAStatements.S_mo_79528_c2

section
open OMA.S_mo_79528_c2 Filter

variable {F : Type} [Group F] {x : ℕ → F}

private theorem gen5 {i : ℕ} (h : i < 5) : x i ∈ rankGroup x 5 :=
  Subgroup.subset_closure ⟨i, by exact_mod_cast h, rfl⟩

private theorem le2 {C : Subgroup F} (h : ∀ i < 2, x i ∈ C) : rankGroup x 2 ≤ C :=
  (Subgroup.closure_le _).2 fun _ ⟨i, hi, e⟩ => e ▸ h i (WithTop.coe_lt_coe.1 hi)

private theorem gext (hx : RelFree x) (a b : F →* F) (h : ∀ i, a (x i) = b (x i)) (z : F) :
    a z = b z :=
  DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hx.1 (Set.forall_mem_range.2 h)) z

private theorem crFree (hx : RelFree x) {C : Subgroup F} (y : ℕ → C) :
    ∃ f : F →* C, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := hx.2 (fun i => y i)
  have : ⊤ ≤ C.comap f := by
    rw [← hx.1, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    simp [hf]
  exact ⟨f.codRestrict C fun _ => this trivial, fun i => Subtype.ext (hf i)⟩

/-- 将第 0、1、k 个生成元压入前两个生成元生成的子群，其余生成元不动。 -/
private theorem stepT (hx : RelFree x) (d : Detects x) (e : Embeds x 5 2) (k : ℕ) (hk : 2 ≤ k) :
    ∃ t : F →* F, Function.Injective t ∧
      (∀ i, i < 2 ∨ i = k → t (x i) ∈ rankGroup x 2) ∧
      ∀ i, 2 ≤ i → i ≠ k → t (x i) = x i := by
  obtain ⟨u, hu⟩ := e
  let v (i : ℕ) : rankGroup x 5 := ⟨x (min i 2), gen5 (by omega)⟩
  obtain ⟨t, ht⟩ := hx.2 (fun i => if i < 2 ∨ i = k then ↑(u (v i)) else x i)
  refine ⟨t, (injective_iff_map_eq_one t).2 fun a ha => by_contra fun hne => ?_,
    fun i hi => by rw [ht, if_pos hi]; exact (u _).2, fun i hi hn => by simp [ht, hn, hi.not_gt]⟩
  obtain ⟨f, hf⟩ := d a hne
  let B := rankGroup x 2
  let C := rankGroup x 5
  -- 第 3、4 个生成元独立存放其余变量的二元词，便于随后用 r 还原。
  obtain ⟨w, hw⟩ := hx.2 (fun i => x (i+3))
  have wc : B ≤ C.comap w := le2 fun i h =>
    show w (x i) ∈ C from hw i ▸ gen5 (by omega)
  let y (i : ℕ) : C := if i < 2 ∨ i = k then v i else
    ⟨w ↑(f (x i)), wc (f (x i)).2⟩
  obtain ⟨S, sy⟩ := crFree hx y
  obtain ⟨g, hg⟩ := hx.2 (fun i => if i < 2 then x i else ↑(u (y i)))
  have fact := gext hx ((B.subtype.comp u).comp S) (g.comp t) (fun i => by
    change ↑(u (S (x i))) = g (t (x i))
    rw [sy, ht]
    split
    next hi =>
      simp only [y, if_pos hi]
      exact (le2 (C := g.eqLocus (.id F)) (fun l h => (hg l).trans (if_pos h)) (u (v i)).2).symm
    · rw [hg, if_neg (by omega)]) a
  obtain ⟨r, hr⟩ := hx.2 (fun i => if i < 2 then ↑(f (x i)) else
    if i = 2 then ↑(f (x k)) else x (i-3))
  have rev := gext hx (B.subtype.comp f) ((r.comp C.subtype).comp S) (fun i => by
    change ↑(f (x i)) = r (S (x i))
    rw [sy]
    unfold y
    split
    next hi =>
      change _ = r (x (min i 2))
      rcases hi with h | rfl
      · simp [hr, h, h.le]
      · simp [hr, min_eq_right hk]
    · exact (gext hx (r.comp w) (.id F) (fun l => by simp [hw, hr]) _).symm) a
  have sa : S a = 1 := (map_eq_one_iff u hu).1 (Subtype.ext (by simpa [ha] using fact))
  exact hf (Subtype.ext (by simpa [sa] using rev))

private theorem buildF (hx : RelFree x) (d : Detects x) (e : Embeds x 5 2) :
    ∃ f : F →* rankGroup x 2, Function.Injective f := by
  choose t inj into fixed using fun n => stepT hx d e (n+2) (by omega)
  -- 新的代换先作用，已处理的尾部生成元的像因而保持不变。
  let E : ℕ → F →* F := Nat.rec (.id F) fun n a => a.comp (t n)
  have ei : ∀ n, Function.Injective (E n) :=
    Nat.rec Function.injective_id fun n ih => ih.comp (inj n)
  let B := rankGroup x 2
  have preserve : ∀ n, B ≤ B.comap (E n) :=
    Nat.rec le_rfl fun n ih => le2 fun i h => ih (into n i (.inl h))
  obtain ⟨l, hl⟩ := crFree hx fun i => (⟨_, preserve i (into i _ (.inr rfl))⟩ : B)
  have stable (i) : ∀ n, i+1 ≤ n → E n (x (i+2)) = l (x i) :=
    Nat.le_induction (by rw [hl]; rfl) fun n _ ih =>
      (congrArg (E n) (fixed n _ (by omega) (by omega))).trans ih
  obtain ⟨w, hw⟩ := hx.2 fun i => x (i+2)
  obtain ⟨r, hr⟩ := hx.2 fun i => x (i-2)
  have left : Function.LeftInverse r w := gext hx (r.comp w) (.id F) fun i => by simp [hw, hr]
  have ev (z) : ∀ᶠ n in atTop, E n (w z) = l z := by
    induction (hx.1 ▸ trivial : z ∈ Subgroup.closure (Set.range x))
      using Subgroup.closure_induction with
    | mem z h =>
      obtain ⟨i, rfl⟩ := h
      rw [hw]
      exact eventually_atTop.2 ⟨i+1, stable i⟩
    | one => simp
    | mul a b _ _ ha hb =>
      filter_upwards [ha, hb]
      simp +contextual
    | inv a _ ha => simpa using ha
  refine ⟨l, fun a b h => ?_⟩
  obtain ⟨n, h₁, h₂⟩ := ((ev a).and (ev b)).exists
  exact left.injective (ei n (by rw [h₁, h₂, h]))

theorem OMA.solution : type_of% @OMA.S_mo_79528_c2.main := by
  intro F _ x hx
  refine ⟨fun all => ⟨?_, all 5 2 le_rfl (by decide)⟩, fun ⟨d, e⟩ m n hn _ => ?_⟩
  · obtain ⟨u, hu⟩ := all ⊤ 2 le_rfl (by decide)
    let f := (MonoidHom.id F).codRestrict (rankGroup x ⊤) (by simp [rankGroup, hx.1])
    exact fun z hz => ⟨u.comp f, fun he =>
      hz (congrArg Subtype.val ((map_eq_one_iff u hu).1 he))⟩
  · obtain ⟨f, hf⟩ := buildF hx d e
    have h : rankGroup x 2 ≤ rankGroup x n :=
      Subgroup.closure_mono (Set.image_mono fun _ hi => hi.trans_le hn)
    exact ⟨(Subgroup.inclusion h).comp (f.comp (rankGroup x m).subtype),
      (Subgroup.inclusion_injective h).comp (hf.comp Subtype.val_injective)⟩

end
