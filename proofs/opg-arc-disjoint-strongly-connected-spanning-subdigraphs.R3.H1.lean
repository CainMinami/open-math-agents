import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3

-- Credit: @Qwert-ly

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)
open Relation (ReflTransGen)

private lemma ofNatNext {N : ℕ} [NeZero N] (m : ℕ) :
    Fin.ofNat N m.succ = Fin.ofNat N m + 1 :=
  Fin.ext (Nat.add_mod m 1 N)

private lemma layerStrong {N : ℕ} [NeZero N] (d : Fin N)
    (E : Bool × Fin N → Bool × Fin N → Prop)
    (outward : ∀ x, E (false, x) (true, x + d))
    (back : ∀ y, E (true, y) (false, y - d + 1)) : IsStrong E := by
  have two (x : Fin N) : ReflTransGen E (false, x) (false, x + 1) := by
    have h := back (x + d)
    rw [add_sub_cancel_right] at h
    exact (ReflTransGen.single (outward x)).tail h
  have walk (x : Fin N) (m : ℕ) :
      ReflTransGen E (false, x) (false, x + Fin.ofNat N m) := by
    induction m with
    | zero =>
      rewrite [Fin.ofNat_zero, add_zero]
      exact ReflTransGen.refl
    | succ m ih =>
      rw [ofNatNext, ← add_assoc]
      exact ih.trans (two _)
  have left (x y : Fin N) : ReflTransGen E (false, x) (false, y) := by
    have h := walk x (y - x).val
    rw [Fin.ofNat_val_eq_self, add_comm x, sub_add_cancel] at h
    exact h
  have reach (x : Fin N) (b : Bool × Fin N) : ReflTransGen E (false, x) b := by
    obtain ⟨s, y⟩ := b
    cases s
    · exact left x y
    · have h := outward (y - d)
      rw [sub_add_cancel] at h
      exact (left x (y - d)).tail h
  rintro ⟨s, x⟩ b
  cases s
  · exact reach x b
  · exact ReflTransGen.head (back x) (reach (x - d + 1) b)

theorem OMA.solution : OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3.H1 := by
  intro k N inst _ hk jump
  let d (i : Fin k) := Fin.ofNat N (2 * i.val)
  have hd (i : Fin k) : (d i).val = 2 * i.val :=
    (Fin.val_ofNat N (2 * i.val)).trans (Nat.mod_eq_of_lt (by omega))
  have distinct : Function.Injective d := by
    intro i j h
    have he := congrArg Fin.val h
    rw [hd, hd] at he
    exact Fin.ext (by omega)
  -- Both the even offset and its successor are below N, even when N is odd.
  have odd (i j : Fin k) : d i + 1 ≠ d j := by
    intro h
    have bound : 2 * i.val + 1 < N := by omega
    have he : Fin.ofNat N (2 * i.val + 1) = d j :=
      (ofNatNext (N := N) (2 * i.val)).trans h
    have hv := congrArg Fin.val he
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt bound, hd] at hv
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact layerStrong (d i) (fun a b => jump i a = b) (fun _ => rfl) (fun _ => rfl)
  · rintro ⟨s, x⟩ i j h
    have he := congrArg Prod.snd h
    apply distinct
    cases s
    · change x + d i = x + d j at he
      exact add_left_cancel he
    · change x - d i + 1 = x - d j + 1 at he
      exact sub_right_inj.mp (add_right_cancel he)
  · have ne (i j : Fin k) (x : Fin N) : x + d i - d j + 1 ≠ x := by
      intro h
      rw [sub_add_eq_add_sub, add_assoc, sub_eq_iff_eq_add] at h
      exact odd i j (add_left_cancel h)
    rintro i j ⟨s, x⟩ h
    have he := congrArg Prod.snd h
    cases s
    · exact ne i j x he
    · change x - d i + 1 + d j = x at he
      rw [add_right_comm, sub_add_eq_add_sub] at he
      exact ne j i x he
