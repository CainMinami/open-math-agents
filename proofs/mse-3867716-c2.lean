import OMAStatements.S_mse_3867716_c2
open FirstOrder Language OMA.S_mse_3867716_c2

private theorem semantics (b : ℕ) : (ℕ ⊨ feasible b) ↔ Fits b := by
  simp only [feasible, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_equal, pos, aux, presburger.realize_add,
    presburger.realize_natCast, presburger.realize_one, presburger.realize_zero,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Nat.cast_id]
  constructor
  · rintro ⟨x,d,⟨⟨hz,hb⟩,hd⟩,hn⟩
    refine ⟨x, ⟨hz, ?_, ?_⟩, by omega⟩
    · intro i j h
      have he : x j = x i + d (some ⟨(i,j),h⟩) + 1 := hd ⟨(i,j),h⟩
      omega
    · intro e f h
      by_contra hne
      specialize hn e f
      simp only [if_neg hne, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Sum.elim_inr] at hn
      change x e.val.2 - x e.val.1 = x f.val.2 - x f.val.1 at h
      have he := hd e
      have hf := hd f
      exact hn (by omega)
  · rintro ⟨x,⟨hz,hm,hi⟩,hb⟩
    let d : Option Edge → ℕ := fun o => match o with
      | none => b - x 29
      | some e => x e.val.2 - x e.val.1 - 1
    refine ⟨x,d,⟨⟨hz, Nat.add_sub_of_le hb⟩, ?_⟩, ?_⟩
    · intro e
      have h := hm e.property
      dsimp [d]
      omega
    · intro e f
      split
      · simp
      · rename_i hne
        simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
        intro he
        apply hne
        apply hi
        have h := hm e.property
        have g := hm f.property
        dsimp [d] at he
        dsimp
        omega

private def marks : Mark → ℕ := ![0, 12, 32, 39, 49, 82, 85, 100, 147, 166, 206, 207, 211, 286, 302, 310, 316, 344, 388, 399, 462, 475, 500, 529, 531, 552, 623, 645, 671, 680]

-- Ten bits at offset 10*d store the ordered pair code for distance d.
private def decode (d : ℕ) : ℕ :=
  (0x1d00000000000000000000070000003b000000000000000000000e80000000000000000000000000590000006c00000001dc001600000000000000e47625400000000000000000068940000000000000000000015c000e0000000000075000000000000000000b3000933440000000158002c800000d00007400000000ef000000000000092000003b8000000000000000002c400000cf000000000000000000190000000000000003b400000002c037000ce0000000000434000600005c00000000010c3b000000550d8000d4000012b1cc000000000000000004a80024400000161510b14c00000000007200071000340000000000000900008f4a4000010a0554959c00000af6145233400521660cc141c184000004a00000000000eb238322b8002b4cc000cb144000000051d650006f00183000003a8503a4000008d000001b80000000000ac5196432800231820000000000000004240000000000e804c0000000001a32ac00000c9000120c5276890800107000aa001c13203039c0000000001df7000013c00499fd494e67786d684000004e7f000418000008b1b0000014558c116fc0060400228006821b775240002f000007ed05868005116250d616f9800017f2a410410c77704d0000f48c007e8a81ac2e3180e864003942d0012222542582390002c5f8e40000d0004c8e00095c008604b1a8000002b002561a44a5055f2219f0017d1a0a721c00314008dd4057849219035f1bd0000019e55678e3675db4080000000215f98d8a648400310006f0a56ec0030e5400120768a476675308e27e19c7dc00030e19d21702c0aa4ca3000e0304000a9ba406920a4284fd5d001d866d7b858df855f69cd3e572b11211f5e99a11c466e466ac291400651900975e353fc849c9b87d48320a143f82794dd6b3d1ebb690021f4abd1d8d2ce8ceec3f53d56d1c098455e65284e5128b0b18cc0284a0ab8bf2f91bc2a12206cd112eb666323793c56862374dc5e13b56598940075dc806dd3a562ccc26ea5da71754258c5b60189f7cc052f53955dd4a3e4f5d630091f2c20239c0439bcdb278fc938bc184fb3e997ca68e8468d10aad1fc41013283686046a1017db54651800e6e0887ed1dd31f402ab196aadf108746a3195b2f27ba4203e49d101942edb49b4018bc5ed95b30fdd24e156272ca4dc00 >>> (10*d)) % 1024

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
private theorem table : ∀ i j : Mark, i < j →
    marks i < marks j ∧ decode (marks j - marks i) = 30*i.val + j.val := by
  decide +kernel

private theorem witness : Ruler marks ∧ marks 29 = 680 := by
  refine ⟨⟨rfl, fun i j h => (table i j h).1, ?_⟩, rfl⟩
  rintro ⟨⟨i,j⟩,h⟩ ⟨⟨k,l⟩,g⟩ he
  change marks j - marks i = marks l - marks k at he
  have hc := congrArg decode he
  rw [(table i j h).2, (table k l g).2] at hc
  have hi : i = k := by unfold Mark at *; omega
  have hj : j = l := by unfold Mark at *; omega
  subst k l
  rfl

open Finset

private theorem triangular (s : Finset ℕ) (hp : ∀ a ∈ s, 0 < a) :
    s.card * (s.card + 1) ≤ 2 * ∑ a ∈ s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun he => (lt_irrefl a) (h a he)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hp x (mem_insert_of_mem hx)
    specialize ih hs
    have hc := card_le_card (show s ⊆ Ico 1 a from
      fun x hx => mem_Ico.mpr ⟨hs x hx,h x hx⟩)
    rw [Nat.card_Ico] at hc
    have hpos := hp a (mem_insert_self _ _)
    rw [card_insert_of_notMem ha, sum_insert ha]
    have : s.card + 1 ≤ a := by omega
    nlinarith

-- Sum all intervals spanning one through five gaps, first by their
-- distinct lengths and then by telescoping for each fixed span.
private theorem lower (x : Mark → ℕ) (hx : Ruler x) : 612 ≤ x 29 := by
  let y (i : ℕ) := if hi : i < 30 then x ⟨i,hi⟩ else 0
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 1 5).sigma fun k => range (30-k)
  let D (p : Σ _ : ℕ, ℕ) := y (p.1+p.2) - y p.2
  have bounds : ∀ p ∈ S, p.2 < p.1+p.2 ∧ p.1+p.2 < 30 := by
    simp only [S, mem_sigma, mem_Icc, mem_range]
    intros
    omega
  have hinj : Set.InjOn D S := by
    rintro ⟨k,i⟩ hi ⟨l,j⟩ hj he
    have h := bounds _ hi
    have g := bounds _ hj
    dsimp at h g
    have eq := @hx.2.2 ⟨(⟨i,by omega⟩,⟨k+i,h.2⟩),h.1⟩
      ⟨(⟨j,by omega⟩,⟨l+j,g.2⟩),g.1⟩ (by
        simpa [D,y,h.2,g.2,show i < 30 by omega,show j < 30 by omega] using he)
    have hi' := congrArg (fun e : Edge => e.val.1.val) eq
    have hj' := congrArg (fun e : Edge => e.val.2.val) eq
    dsimp at hi' hj'
    obtain rfl : i = j := hi'
    obtain rfl : k = l := by omega
    rfl
  have hlow := triangular (S.image D) (by
    intro d hd
    obtain ⟨⟨k,i⟩,hi,rfl⟩ := mem_image.mp hd
    have h := bounds _ hi
    dsimp at h
    simp only [D,y,dif_pos h.2,dif_pos (show i < 30 by omega)]
    exact Nat.sub_pos_of_lt (hx.2.1 (show (⟨i,by omega⟩ : Mark) < ⟨k+i,h.2⟩ from h.1)))
  have hc : S.card = 135 := by
    simp only [S, card_sigma, card_range]
    decide +kernel
  rw [card_image_of_injOn hinj, hc, sum_image hinj] at hlow
  have hu : ∑ p ∈ S, D p ≤ 15 * x 29 := by
    unfold S
    rw [sum_sigma, ← show ∑ k ∈ Icc 1 5, k = (15 : ℕ) by decide +kernel, sum_mul]
    apply sum_le_sum
    intro k hk
    obtain ⟨hk1,hk5⟩ := mem_Icc.mp hk
    have he : (∑ i ∈ range (30-k), D ⟨k,i⟩) + (∑ i ∈ range (30-k), y i) =
        ∑ i ∈ range (30-k), y (k+i) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      apply Nat.sub_add_cancel
      simp only [y, dif_pos (show i < 30 by omega), dif_pos (show k+i < 30 by omega)]
      exact hx.2.1.monotone (show (⟨i,by omega⟩ : Mark) ≤ ⟨k+i,by omega⟩ from Nat.le_add_left _ _)
    have ha := sum_range_add y k (30-k)
    have hb := sum_range_add y (30-k) k
    rw [show k+(30-k)=30 by omega] at ha
    rw [show 30-k+k=30 by omega] at hb
    have ht : ∑ i ∈ range k, y (30-k+i) ≤ k * x 29 := by
      calc
        _ ≤ ∑ _i ∈ range k, x 29 := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          simp only [y, dif_pos (show 30-k+i < 30 by omega)]
          exact hx.2.1.monotone (show (⟨30-k+i,by omega⟩ : Mark) ≤ 29 from
            show 30-k+i ≤ 29 by omega)
        _ = _ := by simp
    omega
  omega

theorem OMA.solution : type_of% @OMA.S_mse_3867716_c2.main := by
  refine ⟨semantics, lower, ⟨marks, witness⟩, ?_⟩
  rw [Sentence.realize_not, semantics]
  constructor
  · intro hn
    refine ⟨⟨marks, witness.1, witness.2.le⟩, ?_⟩
    rintro b ⟨x,hx,hb⟩
    by_contra h
    exact hn ⟨x,hx,by omega⟩
  · intro h hf
    have := h.2 679 hf
    omega
