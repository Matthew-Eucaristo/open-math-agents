import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro n p i hin hdvd hle
  rcases eq_or_ne p 0 with rfl | hp0
  · omega
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : (n - i) / p = q := by
    rw [hq, Nat.mul_div_cancel_left q hp]
  rw [hdiv] at hle
  have hpq : p * p ≤ 2 * (p * q) := by nlinarith
  calc
    p ^ 2 = p * p := by ring
    _ ≤ 2 * (p * q) := hpq
    _ = 2 * (n - i) := by rw [← hq]
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.sub_le n i)
