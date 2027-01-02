import OMAStatements.S_mo_440463_c2

open OMA.S_mo_440463_c2

private theorem count_eq_iff {m d n : ℕ} (hd : d ∣ m) :
    residueCount d n = residueCount m n ↔
      ∀ i < n, ∀ j < n, Nat.fib i % d = Nat.fib j % d →
        Nat.fib i % m = Nat.fib j % m := by
  let s := (Finset.range n).image (fun i => Nat.fib i % m)
  have he : residueCount d n = (s.image (fun x => x % d)).card := by
    simp [residueCount, s, Finset.image_image, Function.comp_def, Nat.mod_mod_of_dvd _ hd]
  rw [he]
  change _ = s.card ↔ _
  rw [Finset.card_image_iff]
  constructor
  · intro h i hi j hj hij
    apply h (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    simpa only [Nat.mod_mod_of_dvd _ hd] using hij
  · intro h x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    apply h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    simpa only [Nat.mod_mod_of_dvd _ hd] using hxy

private theorem combine {a b p q : ℕ} (hp : a ≡ b [MOD p]) (hq : a ≡ b [MOD q]) :
    a ≡ b [MOD Nat.lcm p q] := by
  rcases le_total a b with h | h
  · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' h).mp hp) ((Nat.modEq_iff_dvd' h).mp hq))
  · exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' h).mp hp.symm) ((Nat.modEq_iff_dvd' h).mp hq.symm)))

theorem OMA.solution : type_of% @OMA.S_mo_440463_c2.main := by
  intro p q _ _
  have dp := Nat.dvd_lcm_left p q
  have dq := Nat.dvd_lcm_right p q
  constructor
  · rintro ⟨n, hp, hq, h⟩
    refine ⟨n, hp, hq, (count_eq_iff dp).mpr ?_, (count_eq_iff dq).mpr ?_⟩
    · intro i hi j hj e
      exact combine e ((h i hi j hj).mp e)
    · intro i hi j hj e
      exact combine ((h i hi j hj).mpr e) e
  · rintro ⟨n, hp, hq, cp, cq⟩
    refine ⟨n, hp, hq, fun i hi j hj => ⟨?_, ?_⟩⟩
    · exact fun e => Nat.ModEq.of_dvd dq ((count_eq_iff dp).mp cp i hi j hj e)
    · exact fun e => Nat.ModEq.of_dvd dp ((count_eq_iff dq).mp cq i hi j hj e)

