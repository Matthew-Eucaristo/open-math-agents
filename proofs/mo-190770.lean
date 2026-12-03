import OMAStatements.S_mo_190770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have hc : ∀ g h : Equiv.Perm (Fin 3),
      (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 → g * h * g⁻¹ * h⁻¹ = 1 := by
    decide +kernel
  refine ⟨fun g h ho => ?_, ?_⟩
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff] at ho
    exact ho.2 (hc g h ho.1)
  · decide +kernel
