import OMAStatements.S_mo_434656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have ma : (Polynomial.X ^ n + Polynomial.C s : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_add_C s hn.ne'
  have mb : (Polynomial.X ^ n - Polynomial.C s : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C s hn.ne'
  have mab : (Polynomial.X ^ (2 * n) - Polynomial.C (s ^ 2) : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have da : Polynomial.X ^ n + Polynomial.C s ∣ P - Q :=
    (Polynomial.modByMonic_eq_zero_iff_dvd ma).1 (by rw [Polynomial.sub_modByMonic, h1, sub_self])
  have db : Polynomial.X ^ n - Polynomial.C s ∣ P - Q :=
    (Polynomial.modByMonic_eq_zero_iff_dvd mb).1 (by rw [Polynomial.sub_modByMonic, h2, sub_self])
  have h2s : (2 * s) ≠ 0 := mul_ne_zero two_ne_zero hs
  have hcop : IsCoprime (Polynomial.X ^ n + Polynomial.C s : Polynomial ℂ)
      (Polynomial.X ^ n - Polynomial.C s) := by
    refine ⟨Polynomial.C (1 / (2 * s)), -Polynomial.C (1 / (2 * s)), ?_⟩
    calc _ = Polynomial.C (1 / (2 * s)) * (2 * Polynomial.C s) := by ring
      _ = Polynomial.C (1 / (2 * s) * (2 * s)) := by
        rw [Polynomial.C_mul, Polynomial.C_mul]
        congr 2
      _ = 1 := by rw [one_div_mul_cancel h2s, Polynomial.C_1]
  have dab := hcop.mul_dvd da db
  rw [show (Polynomial.X ^ n + Polynomial.C s) * (Polynomial.X ^ n - Polynomial.C s) =
      (Polynomial.X ^ (2 * n) - Polynomial.C (s ^ 2) : Polynomial ℂ) by rw [map_pow]; ring] at dab
  exact Polynomial.modByMonic_eq_of_dvd_sub mab dab
