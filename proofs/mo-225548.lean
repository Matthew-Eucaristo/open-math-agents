import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hc : (0:ℝ) < 1 + k^2 := by positivity
  have h1 : z^2 * ((1 + k^2 : ℝ) : ℂ) = 1 := by push_cast; linear_combination h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [Complex.re_mul_ofReal, sq, Complex.mul_re] at hre
  rw [Complex.im_mul_ofReal, sq, Complex.mul_im] at him
  simp only [Complex.one_re, Complex.one_im] at hre him
  by_contra hy
  have hx : z.re = 0 := by
    have h3 : z.re * z.im + z.im * z.re = 0 := by
      rcases mul_eq_zero.mp him with h4 | h4
      · exact h4
      · linarith
    have h5 : z.im * (2 * z.re) = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 hy
    · linarith
  rw [hx] at hre
  have hy2 : 0 < z.im * z.im := mul_self_pos.mpr hy
  nlinarith [mul_pos hc hy2]
