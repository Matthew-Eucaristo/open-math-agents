import OMAStatements.S_arxiv_2610_07102

/-!
# Disproof of Problem 1.2 of arXiv:2610.07102

We prove that the carousel tournament `T_9` on `ZMod 9` admits no cyclic Hamilton cycle
decomposition, disproving the universal statement for all odd `n >= 3`.

Proof outline:
1. Suppose `F` is a cyclic Hamilton cycle decomposition of `T_9`. The map `σ ↦ σ 0` sends `F`
   injectively into `{1, 2, 3, 4} ⊆ ZMod 9`, so `F` has at most 4 elements.
2. Let `σ ∈ F` be the unique cycle with `σ 0 = 3` (since `IsArc 9 0 3`).
3. Conjugation `conj τ = t * τ * t⁻¹` by `t = Equiv.addRight (1 : ZMod 9)` preserves `F` and
   satisfies `conj^[9] τ = τ`. By pigeonhole on `{conj^[i] σ : i ∈ Fin 5} ⊆ F`, there exist
   `0 ≤ i < j ≤ 4` with `conj^[i] σ = conj^[j] σ`, hence `conj^[k] σ = σ` for some
   `k ∈ {1, 2, 3, 4}`. Combining with `conj^[9] σ = σ` gives `conj^[3] σ = σ` in every case.
4. Thus `σ (x + 3) = σ x + 3` for all `x : ZMod 9`. Starting from `σ 0 = 3`, we obtain
   `σ 3 = 6` and `σ 6 = 0`, so `(σ ^ m) 0 ∈ {0, 3, 6}` for all `m : ℕ`.
5. This contradicts `σ.IsCycle` and `∀ x, σ x ≠ x`, which require `σ.SameCycle 0 1`.
-/

namespace OMA_2610_07102

open OMA.S_arxiv_2610_07102

def t9 : Equiv.Perm (ZMod 9) := Equiv.addRight (1 : ZMod 9)

def conj9 (σ : Equiv.Perm (ZMod 9)) : Equiv.Perm (ZMod 9) :=
  t9 * σ * t9⁻¹

lemma conj9_iterate (k : ℕ) (σ : Equiv.Perm (ZMod 9)) :
    conj9^[k] σ = t9 ^ k * σ * (t9 ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, conj9, pow_succ', mul_inv_rev]
    group

lemma t9_pow_apply (k : ℕ) (x : ZMod 9) :
    (t9 ^ k) x = x + (k : ZMod 9) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [t9, add_assoc]

lemma t9_pow_inv_apply (k : ℕ) (x : ZMod 9) :
    (t9 ^ k)⁻¹ x = x - (k : ZMod 9) := by
  apply (t9 ^ k).injective
  have h1 : (t9 ^ k) ((t9 ^ k)⁻¹ x) = x := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [h1, t9_pow_apply, sub_add_cancel]

lemma conj9_iterate_apply (k : ℕ) (σ : Equiv.Perm (ZMod 9)) (x : ZMod 9) :
    (conj9^[k] σ) x = σ (x - (k : ZMod 9)) + (k : ZMod 9) := by
  rw [conj9_iterate, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, t9_pow_apply, t9_pow_inv_apply]

lemma conj9_nine (σ : Equiv.Perm (ZMod 9)) : conj9^[9] σ = σ := by
  ext x
  rw [conj9_iterate_apply]
  have h9 : (9 : ZMod 9) = 0 := by decide
  simp [h9]

lemma conj9_injective : Function.Injective conj9 := by
  intro σ₁ σ₂ h
  have h' : t9⁻¹ * (t9 * σ₁ * t9⁻¹) * t9 = t9⁻¹ * (t9 * σ₂ * t9⁻¹) * t9 := by
    rw [← conj9, ← conj9, h]
  simpa [mul_assoc] using h'

lemma conj9_mem {F : Set (Equiv.Perm (ZMod 9))}
    (hinv : ∀ σ ∈ F, conj9 σ ∈ F) (k : ℕ) {σ : Equiv.Perm (ZMod 9)} (hσ : σ ∈ F) :
    conj9^[k] σ ∈ F := by
  induction k with
  | zero => simpa using hσ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hinv _ ih

lemma conj9_period_three (σ : Equiv.Perm (ZMod 9))
    (h : ∃ i j : Fin 5, i < j ∧ conj9^[i.1] σ = conj9^[j.1] σ) :
    conj9^[3] σ = σ := by
  rcases h with ⟨i, j, hij, heq⟩
  have hdiff : conj9^[j.1 - i.1] σ = σ := by
    have hsplit : conj9^[i.1] (conj9^[j.1 - i.1] σ) = conj9^[i.1] σ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hij), ← heq]
    exact (conj9_injective.iterate i.1) hsplit
  have h1_to_3 : conj9^[1] σ = σ → conj9^[3] σ = σ := by
    intro h1
    have h2 : conj9^[2] σ = σ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, h1, h1]
    rw [show (3 : ℕ) = 1 + 2 from rfl, Function.iterate_add_apply, h2, h1]
  have hk_pos : 1 ≤ j.1 - i.1 := by omega
  have hk_le : j.1 - i.1 ≤ 4 := by omega
  interval_cases hval : j.1 - i.1
  · exact h1_to_3 hdiff
  · have h8 : conj9^[8] σ = σ := by
      have h4 : conj9^[4] σ = σ := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, Function.iterate_add_apply, hdiff, hdiff]
      rw [show (8 : ℕ) = 4 + 4 from rfl, Function.iterate_add_apply, h4, h4]
    have h1 : conj9^[1] σ = σ := by
      have h9 : conj9^[1 + 8] σ = σ := conj9_nine σ
      rw [Function.iterate_add_apply, h8] at h9
      exact h9
    exact h1_to_3 h1
  · exact hdiff
  · have h8 : conj9^[8] σ = σ := by
      rw [show (8 : ℕ) = 4 + 4 from rfl, Function.iterate_add_apply, hdiff, hdiff]
    have h1 : conj9^[1] σ = σ := by
      have h9 : conj9^[1 + 8] σ = σ := conj9_nine σ
      rw [Function.iterate_add_apply, h8] at h9
      exact h9
    exact h1_to_3 h1

end OMA_2610_07102

open OMA.S_arxiv_2610_07102 OMA_2610_07102 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_07102.main) := by
  intro hmain
  have hodd9 : Odd (9 : ℕ) := ⟨4, by norm_num⟩
  rcases hmain 9 hodd9 (by norm_num) with ⟨F, hham, hpart, hinv⟩
  have harc03 : IsArc 9 0 3 := by
    unfold IsArc
    decide
  rcases hpart 0 3 harc03 with ⟨σ, ⟨hσF, hσ0⟩, _⟩
  -- Map `i : Fin 5` to `(conj9^[i.1] σ 0).val - 1` inside `Fin 4` via pigeonhole.
  have hval_bounds : ∀ i : Fin 5, ((conj9^[i.1] σ) 0).val ∈ Finset.Icc 1 4 := by
    intro i
    have hmem : conj9^[i.1] σ ∈ F := conj9_mem hinv i.1 hσF
    have harc : IsArc 9 0 ((conj9^[i.1] σ) 0) := (hham _ hmem).2.2 0
    simpa [IsArc] using harc
  let g : Fin 5 → Fin 4 := fun i =>
    ⟨((conj9^[i.1] σ) 0).val - 1, by
      have hb := Finset.mem_Icc.mp (hval_bounds i)
      omega⟩
  have hnot_inj : ¬ Function.Injective g := by
    intro hinj
    have hle := Fintype.card_le_of_injective g hinj
    simp at hle
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨i, j, hgeq, hne⟩
  have heq0 : (conj9^[i.1] σ) 0 = (conj9^[j.1] σ) 0 := by
    have hbi := Finset.mem_Icc.mp (hval_bounds i)
    have hbj := Finset.mem_Icc.mp (hval_bounds j)
    have hveq : ((conj9^[i.1] σ) 0).val = ((conj9^[j.1] σ) 0).val := by
      have hv : ((conj9^[i.1] σ) 0).val - 1 = ((conj9^[j.1] σ) 0).val - 1 :=
        congrArg Fin.val hgeq
      omega
    exact (ZMod.val_injective 9) hveq
  have heq_perm : conj9^[i.1] σ = conj9^[j.1] σ := by
    have hiF : conj9^[i.1] σ ∈ F := conj9_mem hinv i.1 hσF
    have hjF : conj9^[j.1] σ ∈ F := conj9_mem hinv j.1 hσF
    have harc : IsArc 9 0 ((conj9^[i.1] σ) 0) := (hham _ hiF).2.2 0
    rcases hpart 0 ((conj9^[i.1] σ) 0) harc with ⟨τ, _, huniq⟩
    have h1 := huniq (conj9^[i.1] σ) ⟨hiF, rfl⟩
    have h2 := huniq (conj9^[j.1] σ) ⟨hjF, heq0.symm⟩
    exact h1.trans h2.symm
  have hpair : ∃ a b : Fin 5, a < b ∧ conj9^[a.1] σ = conj9^[b.1] σ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq_perm⟩
    · exact ⟨j, i, hgt, heq_perm.symm⟩
  have hper3 : conj9^[3] σ = σ := conj9_period_three σ hpair
  have hshift : ∀ x : ZMod 9, σ (x + 3) = σ x + 3 := by
    intro x
    have hx := Equiv.Perm.congr_fun hper3 (x + 3)
    rw [conj9_iterate_apply] at hx
    simpa [add_sub_cancel_right] using hx.symm
  have hσ3 : σ 3 = 6 := by
    have := hshift 0
    rw [zero_add, hσ0] at this
    simpa [show (3 : ZMod 9) + 3 = 6 by decide] using this
  have hσ6 : σ 6 = 0 := by
    have := hshift 3
    rw [show (3 : ZMod 9) + 3 = 6 by decide, hσ3] at this
    simpa [show (6 : ZMod 9) + 3 = 0 by decide] using this
  have hσ_inv0 : σ⁻¹ 0 = 6 := by
    apply σ.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hσ6]
  have hσ_inv3 : σ⁻¹ 3 = 0 := by
    apply σ.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hσ0]
  have hσ_inv6 : σ⁻¹ 6 = 3 := by
    apply σ.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hσ3]
  have hzpow_mem : ∀ m : ℤ, (σ ^ m) 0 = 0 ∨ (σ ^ m) 0 = 3 ∨ (σ ^ m) 0 = 6 := by
    intro m
    induction m using Int.induction_on with
    | zero => left; simp
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h0 | h3 | h6
      · right; left; rw [h0, hσ0]
      · right; right; rw [h3, hσ3]
      · left; rw [h6, hσ6]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rcases ih with h0 | h3 | h6
      · right; right; rw [h0, hσ_inv0]
      · left; rw [h3, hσ_inv3]
      · right; left; rw [h6, hσ_inv6]
  have hcyc : σ.IsCycle := (hham σ hσF).1
  have hmove : ∀ x : ZMod 9, σ x ≠ x := (hham σ hσF).2.1
  have hsame : σ.SameCycle 0 1 := hcyc.sameCycle (hmove 0) (hmove 1)
  rcases hsame with ⟨m, hm⟩
  rcases hzpow_mem m with h0 | h3 | h6
  · rw [h0] at hm; exact absurd hm (by decide)
  · rw [h3] at hm; exact absurd hm (by decide)
  · rw [h6] at hm; exact absurd hm (by decide)
