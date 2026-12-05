import OMAStatements.S_mo_373689

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hc : Continuous f := hf.continuous
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  let g : ℝ → ℝ := fun t => f t ^ 2 + deriv f t ^ 2
  have hg : Continuous g := (hc.pow 2).add (hd.pow 2)
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have hc2 : Continuous fun t => f t ^ 2 := hc.pow 2
  have hdper : ∀ t, deriv f (t + ℓ) = deriv f t := fun t => by
    rw [← deriv_comp_add_const, show (fun y => f (y + ℓ)) = f from funext hper]
  have hgper : Function.Periodic g ℓ := fun t => by simp only [g, hper t, hdper t]
  have hshift : ∀ s, ∫ t in s..s + ℓ, g t = ∫ t in (0 : ℝ)..ℓ, g t := fun s => by
    rw [hgper.intervalIntegral_add_eq s 0, zero_add]
  set I := ∫ t in (0 : ℝ)..ℓ, g t with hI
  have hI0 : 0 ≤ I := by
    rw [← hshift x]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => hg0 t
  have hJ : ∫ t in x..x + ℓ, f t ^ 2 ≤ I := by
    rw [← hshift x]
    exact intervalIntegral.integral_mono_on (by linarith) (hc2.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun t _ => by
        simp only [g]
        nlinarith [sq_nonneg (deriv f t)]
  have key : ∀ y ∈ Set.Icc x (x + ℓ), f x ^ 2 ≤ f y ^ 2 + I := by
    intro y hy
    have hderiv : ∀ t, HasDerivAt (fun t => f t * f t) (deriv f t * f t + f t * deriv f t) t :=
      fun t => (hdiff t).hasDerivAt.mul (hdiff t).hasDerivAt
    have hcd : Continuous fun t => deriv f t * f t + f t * deriv f t :=
      (hd.mul hc).add (hc.mul hd)
    have hftc : ∫ t in x..y, (deriv f t * f t + f t * deriv f t) = f y * f y - f x * f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcd.intervalIntegrable _ _)
    have hb1 : ∫ t in x..y, -(deriv f t * f t + f t * deriv f t) ≤ ∫ t in x..y, g t :=
      intervalIntegral.integral_mono_on hy.1 (hcd.neg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun t _ => by
          simp only [g]
          nlinarith [sq_nonneg (f t + deriv f t)]
    have hb2 : ∫ t in x..y, g t ≤ ∫ t in x..x + ℓ, g t :=
      intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (MeasureTheory.ae_of_all _ fun t => hg0 t) (hg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, hftc] at hb1
    rw [hshift x] at hb2
    nlinarith [hb1, hb2]
  have hint : ∫ y in x..x + ℓ, f x ^ 2 ≤ ∫ y in x..x + ℓ, (f y ^ 2 + I) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hc2.add continuous_const).intervalIntegrable _ _) key
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hc2.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    add_sub_cancel_left] at hint
  have h2 : f x ^ 2 ≤ (1 / ℓ + 1) * I := by
    rw [show (1 / ℓ + 1) * I = (I + ℓ * I) / ℓ by field_simp, le_div_iff₀ hℓ]
    linarith
  have h3 : 1 / ℓ + 1 ≤ ℓ / 2 + 2 / ℓ := by
    have : ℓ / 2 + 2 / ℓ - (1 / ℓ + 1) = ((ℓ - 1) ^ 2 + 1) / (2 * ℓ) := by
      field_simp
      ring
    have : 0 ≤ ((ℓ - 1) ^ 2 + 1) / (2 * ℓ) := by positivity
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right h3 hI0)
