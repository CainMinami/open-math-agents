import OMAStatements.S_oeis_a392059_c2

open OMA.S_oeis_a392059_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392059_c2.main) := by
  intro h
  have hd := (h 6 (by decide)).1.2 (2 : ℤ)
  have ha : a 6 = 12 := by decide +kernel
  rw [ha] at hd
  obtain ⟨w, hw⟩ := hd
  have hv : falling (((2 : ℤ) : GaussianInt) + ((12 : ℕ) : GaussianInt) * imaginaryUnit) 6 -
      falling ((2 : ℤ) : GaussianInt) 6 =
      (⟨-3090240, -772560⟩ : GaussianInt) := by decide +kernel
  have hm : (Nat.factorial 6 : GaussianInt) * (1 + imaginaryUnit) =
      (⟨720, 720⟩ : GaussianInt) := by decide +kernel
  rw [hv, hm] at hw
  have hr := congrArg (fun z : GaussianInt => z.re) hw
  have hi := congrArg (fun z : GaussianInt => z.im) hw
  simp at hr hi
  omega
