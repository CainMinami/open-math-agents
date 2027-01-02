import OMAReductions.R_OeisA250131_conjecture_2_R1_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA250131_conjecture_2_R1_H3_R1_H2_R1.H1 := by
  intro p hp hhi hprime
  have hdisj : ∀ i : Fin 601, 300 < i.val → i.val.Prime → i.val = 307 ∨ i.val = 311 ∨ i.val = 313 ∨ i.val = 317 ∨ i.val = 331 ∨ i.val = 337 ∨ i.val = 347 ∨ i.val = 349 ∨ i.val = 353 ∨ i.val = 359 ∨ i.val = 367 ∨ i.val = 373 ∨ i.val = 379 ∨ i.val = 383 ∨ i.val = 389 ∨ i.val = 397 ∨ i.val = 401 ∨ i.val = 409 ∨ i.val = 419 ∨ i.val = 421 ∨ i.val = 431 ∨ i.val = 433 ∨ i.val = 439 ∨ i.val = 443 ∨ i.val = 449 ∨ i.val = 457 ∨ i.val = 461 ∨ i.val = 463 ∨ i.val = 467 ∨ i.val = 479 ∨ i.val = 487 ∨ i.val = 491 ∨ i.val = 499 ∨ i.val = 503 ∨ i.val = 509 ∨ i.val = 521 ∨ i.val = 523 ∨ i.val = 541 ∨ i.val = 547 ∨ i.val = 557 ∨ i.val = 563 ∨ i.val = 569 ∨ i.val = 571 ∨ i.val = 577 ∨ i.val = 587 ∨ i.val = 593 ∨ i.val = 599 := by
    decide +kernel
  have hk := hdisj ⟨p, by omega⟩ hp hprime
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1260, by omega, by decide +kernel⟩
  · exact ⟨1243, by omega, by decide +kernel⟩
  · exact ⟨1317, by omega, by decide +kernel⟩
  · exact ⟨1290, by omega, by decide +kernel⟩
  · exact ⟨1354, by omega, by decide +kernel⟩
  · exact ⟨1364, by omega, by decide +kernel⟩
  · exact ⟨1447, by omega, by decide +kernel⟩
  · exact ⟨1407, by omega, by decide +kernel⟩
  · exact ⟨2912, by omega, by decide +kernel⟩
  · exact ⟨1440, by omega, by decide +kernel⟩
  · exact ⟨1541, by omega, by decide +kernel⟩
  · exact ⟨1527, by omega, by decide +kernel⟩
  · exact ⟨1603, by omega, by decide +kernel⟩
  · exact ⟨1581, by omega, by decide +kernel⟩
  · exact ⟨1631, by omega, by decide +kernel⟩
  · exact ⟨1599, by omega, by decide +kernel⟩
  · exact ⟨1578, by omega, by decide +kernel⟩
  · exact ⟨1679, by omega, by decide +kernel⟩
  · exact ⟨1673, by omega, by decide +kernel⟩
  · exact ⟨1671, by omega, by decide +kernel⟩
  · exact ⟨1775, by omega, by decide +kernel⟩
  · exact ⟨1802, by omega, by decide +kernel⟩
  · exact ⟨1834, by omega, by decide +kernel⟩
  · exact ⟨1853, by omega, by decide +kernel⟩
  · exact ⟨1836, by omega, by decide +kernel⟩
  · exact ⟨1872, by omega, by decide +kernel⟩
  · exact ⟨1921, by omega, by decide +kernel⟩
  · exact ⟨1852, by omega, by decide +kernel⟩
  · exact ⟨1909, by omega, by decide +kernel⟩
  · exact ⟨2021, by omega, by decide +kernel⟩
  · exact ⟨1989, by omega, by decide +kernel⟩
  · exact ⟨2032, by omega, by decide +kernel⟩
  · exact ⟨1988, by omega, by decide +kernel⟩
  · exact ⟨2126, by omega, by decide +kernel⟩
  · exact ⟨2044, by omega, by decide +kernel⟩
  · exact ⟨2148, by omega, by decide +kernel⟩
  · exact ⟨2136, by omega, by decide +kernel⟩
  · exact ⟨2224, by omega, by decide +kernel⟩
  · exact ⟨2317, by omega, by decide +kernel⟩
  · exact ⟨2358, by omega, by decide +kernel⟩
  · exact ⟨2342, by omega, by decide +kernel⟩
  · exact ⟨2355, by omega, by decide +kernel⟩
  · exact ⟨2479, by omega, by decide +kernel⟩
  · exact ⟨2382, by omega, by decide +kernel⟩
  · exact ⟨2394, by omega, by decide +kernel⟩
  · exact ⟨2453, by omega, by decide +kernel⟩
  · exact ⟨2431, by omega, by decide +kernel⟩
