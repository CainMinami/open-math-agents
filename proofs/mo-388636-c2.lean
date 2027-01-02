import OMAStatements.S_mo_388636_c2

open OMA.S_mo_388636_c2

theorem OMA.solution : type_of% @OMA.S_mo_388636_c2.main := by
  let left (n : ℕ) := (Nat.unpair n.pred).1
  let right (n : ℕ) := (Nat.unpair n.pred).2
  let p (n : ℕ) := (Nat.unpair (left n)).1.succ
  let q (n : ℕ) := (Nat.unpair (left n)).2.succ
  let r (n : ℕ) := (Nat.unpair (right n)).1.succ
  let k (n : ℕ) := (Nat.unpair (right n)).2.succ
  let s (n : ℕ) := k n * 3
  have hl : Computable (fun n => Nat.unpair (left n)) :=
    Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp Computable.pred))
  have hr : Computable (fun n => Nat.unpair (right n)) :=
    Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp Computable.pred))
  have hk : Computable k := Computable.succ.comp (Computable.snd.comp hr)
  have cover : ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ∃ n : ℕ, 0 < n ∧ p n = a ∧ q n = b ∧ r n = c ∧ s n = d * 3 := by
    intro a b c d ha hb hc hd
    refine ⟨(Nat.pair (Nat.pair a.pred b.pred) (Nat.pair c.pred d.pred)).succ,
      Nat.succ_pos _, ?_⟩
    simp [p, q, r, s, k, left, right, Nat.unpair_pair]
    omega
  have equiv : Avoids p q r s ↔ FermatLastTheoremFor 3 := by
    constructor
    · intro h a b c ha hb hc
      obtain ⟨n, hn, hp, hq, hr', hs⟩ := cover a b c 1
        (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) (by decide)
      simpa only [hp, hq, hr', hs, one_mul] using h n hn
    · intro h n _
      change p n ^ (k n * 3) + q n ^ (k n * 3) ≠ r n ^ (k n * 3)
      rw [pow_mul, pow_mul, pow_mul]
      exact h _ _ _ (pow_ne_zero _ (Nat.succ_ne_zero _))
        (pow_ne_zero _ (Nat.succ_ne_zero _)) (pow_ne_zero _ (Nat.succ_ne_zero _))
  refine ⟨p, q, r, s, Computable.succ.comp (Computable.fst.comp hl),
    Computable.succ.comp (Computable.snd.comp hl),
    Computable.succ.comp (Computable.fst.comp hr), ?_, ?_, ?_, cover,
    equiv, equiv.mpr fermatLastTheoremThree⟩
  · exact (Primrec.nat_mul.comp Primrec.id (Primrec.const 3)).to_comp.comp hk
  · intro n _
    refine ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    have h : 0 < k n := Nat.succ_pos _
    unfold s
    omega
  · intro B
    obtain ⟨n, hn, _, _, _, hs⟩ := cover 1 1 1 (B+1)
      (by decide) (by decide) (by decide) (Nat.succ_pos _)
    exact ⟨n, hn, by omega⟩
