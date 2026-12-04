import OMAStatements.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  constructor
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [show (2*k)^2+1 = 1 + 4*(k^2) by ring, Nat.add_mul_mod_self_left]
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
    rw [show (2*k+1)^2+1 = 2 + 4*(k^2+k) by ring, Nat.add_mul_mod_self_left]
