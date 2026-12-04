import OMAStatements.S_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have hre : ∑ i ∈ S, Real.cos (θ i) ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ := by
    have : (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re = ∑ i ∈ S, Real.cos (θ i) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_comm]
      exact Complex.exp_ofReal_mul_I_re _
    rw [← this]
    exact Complex.re_le_norm _
  have hcos : ∀ x : ℝ, 1 - |x| ≤ Real.cos x := by
    intro x
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    by_cases hx : |x| ≤ 2
    · have : x ^ 2 / 2 ≤ |x| := by
        have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        nlinarith [abs_nonneg x]
      linarith
    · push_neg at hx
      linarith [Real.neg_one_le_cos x]
  calc (S.card : ℝ) - ∑ i ∈ S, |θ i| = ∑ i ∈ S, (1 - |θ i|) := by
        simp [Finset.sum_sub_distrib]
  _ ≤ ∑ i ∈ S, Real.cos (θ i) := Finset.sum_le_sum (fun i _ => hcos _)
  _ ≤ _ := hre
