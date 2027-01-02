import OMAStatements.S_mo_349545_c2

/-- The 101 words of the constant weight code A(57,10,6) >= 101 from Brouwer's table
(the code file linked from the entry A(57,10,6), credited there to Eli Krenzke), as bit masks:
bit `i` set means point `i` is in the block. -/
private def masks : List ℕ := [
  0x121000004008400, 0x112000400002004, 0x108400010200020, 0x104800020100010,
  0x0A0800002040100, 0x090400008800200, 0x08A000100001002, 0x085000200080008,
  0x060400001020800, 0x050800080010040, 0x049000040400080, 0x046000800004001,
  0x1000101C8000000, 0x100002A03000000, 0x080008870000000, 0x080001485000000,
  0x040020628000000, 0x040004116000000, 0x100008000C44000, 0x1000010000B1000,
  0x080020000522000, 0x08000400021C000, 0x040010000909000, 0x0400020002C2000,
  0x100020000000982, 0x100004000000249, 0x080010000000C11, 0x0800020000000E4,
  0x040008000000704, 0x04000100000003A, 0x020101040002040, 0x020084020001020,
  0x020042008004008, 0x010201800008800, 0x010090002400002, 0x010060010080010,
  0x008204400040400, 0x008110200010200, 0x008048001100001, 0x004202100020100,
  0x004120004800004, 0x004088080200080, 0x030000300300000, 0x028000880880000,
  0x024000410410000, 0x018000024024000, 0x014000041041000, 0x00C00000A00A000,
  0x022238000000000, 0x01110E000000000, 0x0088A3000000000, 0x004455000000000,
  0x002100011008080, 0x002080204040010, 0x002040082020200, 0x0012000A0002001,
  0x001080009010100, 0x001040500800020, 0x000A00018001004, 0x000900900400008,
  0x000840044200800, 0x000600240004002, 0x000500022080400, 0x000480C00100040,
  0x002004040180100, 0x002002020810800, 0x002001008600400, 0x001020800201200,
  0x001010010060040, 0x001001002104004, 0x000810400084080, 0x000808200028020,
  0x000804001802002, 0x000420080048008, 0x000408100012010, 0x000402004401001,
  0x000200004110088, 0x000200002A00050, 0x000200001480220, 0x000100400220003,
  0x000100080005110, 0x000100008140820, 0x000080100088005, 0x000080040820408,
  0x000080010006A00, 0x000040800050006, 0x000040200003480, 0x000040020408140,
  0x000020101004440, 0x000020042010021, 0x000010804002120, 0x00001002120000C,
  0x000008402001808, 0x00000800C080042, 0x000004808020090, 0x000004280400804,
  0x000002440008210, 0x000002090100402, 0x000001210800101, 0x000001120040280,
  0x1C0380000000000]

private def F (a : ℕ) : Finset (Fin 57) :=
  Finset.univ.filter (fun x : Fin 57 => a.testBit x.val)

set_option maxRecDepth 100000 in
private theorem hcard : ∀ a ∈ masks, (F a).card = 6 := by decide

set_option maxRecDepth 100000 in
private theorem hpw : masks.Pairwise (fun a b => (F a ∩ F b).card ≤ 1) := by decide

set_option maxRecDepth 100000 in
private theorem hlen : masks.length = 101 := by decide

private theorem hpw2 : ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → (F a ∩ F b).card ≤ 1 := by
  have : Std.Symm (fun a b => (F a ∩ F b).card ≤ 1) :=
    ⟨fun a b h => by simpa [Finset.inter_comm] using h⟩
  intro a ha b hb hab
  exact hpw.forall ha hb hab

private theorem hne : ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → F a ≠ F b := by
  intro a ha b hb hab hF
  have h1 := hpw2 a ha b hb hab
  rw [hF, Finset.inter_self, hcard b hb] at h1
  omega

private theorem hnodup : (masks.map F).Nodup := by
  have hn : masks.Nodup := by decide
  rw [List.nodup_map_iff_inj_on hn]
  intro a ha b hb hF
  by_contra h
  exact hne a ha b hb h hF

private def B57 : Finset (Finset (Fin 57)) := (masks.map F).toFinset

private theorem pack57 : OMA.S_mo_349545_c2.IsPacking 57 6 B57 := by
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [B57, List.mem_toFinset, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hcard a ha
  · intro x y hxy b hb c hc hxb hyb hxc hyc
    simp only [B57, List.mem_toFinset, List.mem_map] at hb hc
    obtain ⟨a, ha, rfl⟩ := hb
    obtain ⟨a', ha', rfl⟩ := hc
    by_contra hbc
    have hab : a ≠ a' := by
      rintro rfl
      exact hbc rfl
    have h1 := hpw2 a ha a' ha' hab
    rw [Finset.card_le_one] at h1
    exact hxy (h1 x (Finset.mem_inter.mpr ⟨hxb, hxc⟩) y (Finset.mem_inter.mpr ⟨hyb, hyc⟩))

private theorem card57 : B57.card = 101 := by
  rw [B57, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]

private theorem extend (v : ℕ) (hv : 57 ≤ v) (B : Finset (Finset (Fin 57)))
    (hB : OMA.S_mo_349545_c2.IsPacking 57 6 B) :
    OMA.S_mo_349545_c2.IsPacking v 6 (B.map (Finset.mapEmbedding (Fin.castLEEmb hv)).toEmbedding) ∧
      (B.map (Finset.mapEmbedding (Fin.castLEEmb hv)).toEmbedding).card = B.card := by
  obtain ⟨hc, hp⟩ := hB
  refine ⟨⟨?_, ?_⟩, Finset.card_map _⟩
  · intro b hb
    rw [Finset.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    simp [Finset.mapEmbedding_apply, hc b0 hb0]
  · intro x y hxy b hb c hc' hxb hyb hxc hyc
    rw [Finset.mem_map] at hb hc'
    obtain ⟨b0, hb0, rfl⟩ := hb
    obtain ⟨c0, hc0, rfl⟩ := hc'
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map] at hxb hyb hxc hyc
    obtain ⟨x1, hx1, rfl⟩ := hxb
    obtain ⟨y1, hy1, rfl⟩ := hyb
    obtain ⟨x2, hx2, hx12⟩ := hxc
    obtain ⟨y2, hy2, hy12⟩ := hyc
    have ex : x2 = x1 := (Fin.castLEEmb hv).injective hx12
    have ey : y2 = y1 := (Fin.castLEEmb hv).injective hy12
    subst ex
    subst ey
    have hne' : x2 ≠ y2 := by
      rintro rfl
      exact hxy rfl
    rw [hp x2 y2 hne' b0 hb0 c0 hc0 hx1 hy1 hx2 hy2]

theorem OMA.solution : type_of% @OMA.S_mo_349545_c2.main := by
  refine ⟨⟨B57, pack57, card57⟩, ?_⟩
  intro v hv
  obtain ⟨h1, h2⟩ := extend v hv B57 pack57
  refine ⟨_, h1, ?_⟩
  rw [h2, card57]
  omega
