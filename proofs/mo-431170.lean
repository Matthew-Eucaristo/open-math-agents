import OMAStatements.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a:ℤ)*x + (b:ℤ)*y :=
      dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)) x)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) y)
    rw [h] at h1
    exact Int.natCast_dvd_natCast.mp h1
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    push_cast
    rw [Nat.gcd_eq_gcd_ab a b]
    ring
