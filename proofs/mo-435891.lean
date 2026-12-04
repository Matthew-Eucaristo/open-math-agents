import OMAStatements.S_mo_435891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    rcases n with _ | n
    · simp
    · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, sub_zero,
        Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
  · rw [show (2 : PowerSeries ℚ) * PowerSeries.X *
        PowerSeries.rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2)) =
        PowerSeries.X * ((2 : ℚ) • PowerSeries.rescale (4 : ℚ)
          (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2))) by rw [two_smul, ← two_mul]; ring]
    ext n
    rcases n with _ | n
    · simp
    · simp only [PowerSeries.coeff_succ_X_mul, map_smul, PowerSeries.coeff_rescale, map_sub,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, sub_zero,
        smul_eq_mul]
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_mul]
      norm_num
      ring
