import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i hip hin hmod
  have hm : i ≡ n [MOD p] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hip, hmod]
  exact hm.dvd'
