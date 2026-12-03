import OMAStatements.S_mo_264814

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  rw [show (Finset.range (n+1)).product (Finset.range (n+1)) =
    Finset.range (n+1) ×ˢ Finset.range (n+1) from rfl]
  have himg : (Finset.range (n+1) ×ˢ Finset.range (n+1)).image
      (fun ij => (a+d*ij.1)+(a+d*ij.2)) =
      (Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases h : k ≤ n
      · exact ⟨k, 0, ⟨by omega, by omega⟩, by push_cast; ring⟩
      · exact ⟨n, k - n, ⟨by omega, by omega⟩, by rw [Nat.cast_sub (by omega)]; ring⟩
  rw [himg, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro k l h
  have h' : (d:ℤ) * k = d * l := by
    have := h
    simp only at this
    linarith
  exact_mod_cast mul_left_cancel₀ hd.ne' h'
