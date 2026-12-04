import OMAStatements.S_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  have hpos : 0 < |a₁| := abs_pos.mpr ha
  constructor
  · rintro ⟨x, hx, hx0⟩
    have : a₀ = -(a₁*x) := by linarith
    rw [this, abs_neg, abs_mul]
    nlinarith [mul_lt_mul_of_pos_left hx hpos]
  · intro h
    refine ⟨-a₀/a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ hpos]
      exact h
    · field_simp
      ring
