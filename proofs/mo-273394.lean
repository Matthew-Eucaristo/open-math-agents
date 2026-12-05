import OMAStatements.S_mo_273394

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hint
  have hneg : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]
  have hint' : MeasureTheory.Integrable (fun x : ℝ => -x * φ (β * -x)) (ProbabilityTheory.gaussianReal 0 1) := by
    have h := hint
    rw [← hneg] at h
    exact h.comp_measurable measurable_neg
  have heq : ∫ x, -x * φ (β * -x) ∂ProbabilityTheory.gaussianReal 0 1 = ∫ x, x * φ (β * x) ∂ProbabilityTheory.gaussianReal 0 1 := by
    have h := MeasureTheory.integral_map (μ := ProbabilityTheory.gaussianReal 0 1) (φ := fun x : ℝ => -x) measurable_neg.aemeasurable
      (f := fun x : ℝ => x * φ (β * x)) (by rw [hneg]; exact hint.aestronglyMeasurable)
    rw [hneg] at h
    exact h.symm
  have hg : ∀ x : ℝ, 0 ≤ x * φ (β * x) + -x * φ (β * -x) ∧
      (0 < x → 0 < x * φ (β * x) + -x * φ (β * -x)) := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 := hφ (β * -x) (mul_pos hβ (neg_pos.mpr hx))
      have e1 : -(β * -x) = β * x := by ring
      rw [e1] at h1
      have := mul_pos (neg_pos.mpr hx) (sub_pos.mpr h1)
      exact ⟨by nlinarith, fun h => absurd h (not_lt.mpr hx.le)⟩
    · simp
    · have h1 := hφ (β * x) (mul_pos hβ hx)
      have e1 : -(β * x) = β * -x := by ring
      rw [e1] at h1
      have := mul_pos hx (sub_pos.mpr h1)
      exact ⟨by nlinarith, fun _ => by nlinarith⟩
  have hsum : 0 < ∫ x, (x * φ (β * x) + -x * φ (β * -x)) ∂ProbabilityTheory.gaussianReal 0 1 := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (MeasureTheory.ae_of_all _ fun x => (hg x).1) (hint.add hint')]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ => x * φ (β * x) + -x * φ (β * -x)) :=
      fun x hx => ((hg x).2 hx).ne'
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [pos_iff_ne_zero]
    intro h0
    have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h0
    simp [Real.volume_Ioi] at this
  rw [MeasureTheory.integral_add hint hint', heq] at hsum
  linarith
