import OMAStatements.S_mo_425189

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n hn t
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]
