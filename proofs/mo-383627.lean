import OMAStatements.S_mo_383627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hF
  have h2 : (2 : F) = 0 := by
    have h4 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
    rw [hF] at h4
    have : (2 : F) ^ 2 = 0 := by
      rw [← h4]
      norm_num
    exact (pow_eq_zero_iff (by norm_num)).1 this
  have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have hcube : ∀ x : F, x * x ^ 2 = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have h := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hF] at h
      norm_num at h
      rw [← h]
      ring
  let cnt : (Fin 4 → F) → ℕ := fun v => (Finset.univ.filter (fun i => v i ≠ 0)).card
  have hsum : ∀ v : Fin 4 → F, ∑ i, v i * v i ^ 2 = (cnt v : F) := by
    intro v
    simp only [hcube, cnt]
    rw [Finset.sum_ite]
    simp
  have hcard1 : Fintype.card {v : Fin 4 → F // v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0} =
      ((Finset.univ.filter (fun v : Fin 4 → F => Even (cnt v))).erase 0).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hsum,
      CharP.cast_eq_zero_iff F 2, ← even_iff_two_dvd]
  have h0mem : (0 : Fin 4 → F) ∈ Finset.univ.filter (fun v : Fin 4 → F => Even (cnt v)) := by
    simp [cnt]
  rw [hcard1, Finset.card_erase_of_mem h0mem]
  suffices hE : (Finset.univ.filter (fun v : Fin 4 → F => Even (cnt v))).card = 136 by
    rw [hE]
  have hsign : ∀ v : Fin 4 → F, (∏ i, (if v i = 0 then (1 : ℤ) else -1)) =
      if Even (cnt v) then 1 else -1 := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_even_iff_odd.1 h).neg_one_pow
  have hx : ∑ x : F, (if x = 0 then (1 : ℤ) else -1) = -2 := by
    have e : ∀ x : F, (if x = 0 then (1 : ℤ) else -1) = -1 + if x = 0 then 2 else 0 := by
      intro x
      split_ifs <;> norm_num
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hF,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  have htot : ∑ v : Fin 4 → F, (∏ i, (if v i = 0 then (1 : ℤ) else -1)) = 16 := by
    have := Finset.prod_univ_sum (fun (_ : Fin 4) => (Finset.univ : Finset F))
      (fun _ x => if x = 0 then (1 : ℤ) else -1)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp only [hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have key : ((Finset.univ.filter (fun v : Fin 4 → F => Even (cnt v))).card : ℤ) * 2 = 256 + 16 := by
    have e1 : ∑ v : Fin 4 → F, ((1 : ℤ) + ∏ i, (if v i = 0 then (1 : ℤ) else -1)) = 256 + 16 := by
      rw [Finset.sum_add_distrib, htot, Finset.sum_const, Finset.card_univ]
      simp [hF]
    rw [← e1]
    simp only [hsign]
    have e2 : ∀ v : Fin 4 → F, (1 : ℤ) + (if Even (cnt v) then 1 else -1) =
        if Even (cnt v) then 2 else 0 := by
      intro v
      split_ifs <;> norm_num
    simp only [e2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  omega
