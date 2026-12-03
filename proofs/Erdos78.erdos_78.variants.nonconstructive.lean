import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős's Probabilistic Lower Bound for Diagonal Ramsey Numbers

We prove `Erdos78.erdos_78.variants.nonconstructive` (`∃ C > 1, ∀ᶠ k, C ^ k < R(k)`),
taking `C = 6 / 5` and `n = 2 ^ (k / 3)` for `k ≥ 9`.
1. By induction on `k + l`, every sufficiently large finite graph contains either `K_k` or an
   independent set of size `l`, ensuring the Ramsey set defining `SimpleGraph.diagonalRamsey k`
   is nonempty.
2. Representing graphs on `Fin n` as Boolean labellings of ordered pairs `u < v`, any fixed
   `k`-subset `s` is monochromatic in at most `2 * 2 ^ (E - k*(k-1)/2)` graphs. When
   `2 * n.choose k < 2 ^ (k*(k-1)/2)`, a union bound yields a graph avoiding both `K_k` and its
   complement, giving `n < diagonalRamsey k`.
3. For `k ≥ 9` and `n = 2 ^ (k / 3)`, elementary bounds give both
   `2 * n.choose k < 2 ^ (k*(k-1)/2)` and `(6 / 5) ^ k < n`.
-/

-- Problem: Erdős Problem 78 — nonconstructive
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/78.lean:106 (declaration Erdos78.erdos_78.variants.nonconstructive)
-- Credit: @TheWaler (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Erdos78NonconstructiveProof

open SimpleGraph

def z13 {α β γ : Type*} {G : SimpleGraph α} {H : SimpleGraph γ}
    (e : β ↪ γ) (f : Copy G (H.comap e)) : Copy G H where
  toHom :=
    { toFun := fun x => e (f x)
      map_rel' := fun h => f.toHom.map_rel' h }
  injective' := e.injective.comp f.injective

def z7 {α β γ : Type*} {G : SimpleGraph α} {H : SimpleGraph γ}
    (e : β ↪ γ) (f : Copy G (H.comap e)ᶜ) : Copy G Hᶜ where
  toHom :=
    { toFun := fun x => e (f x)
      map_rel' := fun h => by
        have h' := f.toHom.map_rel' h
        rw [SimpleGraph.compl_adj] at h' ⊢
        exact ⟨fun heq => h'.1 (e.injective heq), h'.2⟩ }
  injective' := e.injective.comp f.injective

def z3 {V : Type*} {C : SimpleGraph V} {k : ℕ}
    (v₀ : V) (S : Finset V) (hS : ∀ v ∈ S, v ≠ v₀ ∧ C.Adj v₀ v)
    (f : Copy (completeGraph (Fin k)) (C.comap (Function.Embedding.subtype (· ∈ S)))) :
    Copy (completeGraph (Fin (k + 1))) C where
  toHom :=
    { toFun := fun i => if h : i.1 < k then (f ⟨i.1, h⟩).1 else v₀
      map_rel' := by
        intro i j hij
        change i ≠ j at hij
        by_cases hi : i.1 < k
        · by_cases hj : j.1 < k
          · simp only [hi, hj, ↓reduceDIte]
            have hne : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ := by
              intro heq
              apply hij
              have hval : i.1 = j.1 := congrArg (fun x : Fin k => x.1) heq
              exact Fin.ext hval
            exact f.toHom.map_rel' hne
          · simp only [hi, hj, ↓reduceDIte]
            exact (C.adj_comm _ _).mp (hS (f ⟨i.1, hi⟩).1 (f ⟨i.1, hi⟩).2).2
        · by_cases hj : j.1 < k
          · simp only [hi, hj, ↓reduceDIte]
            exact (hS (f ⟨j.1, hj⟩).1 (f ⟨j.1, hj⟩).2).2
          · exfalso
            apply hij
            apply Fin.ext
            omega }
  injective' := by
    intro i j hij
    change (if h : i.1 < k then (f ⟨i.1, h⟩).1 else v₀) =
      (if h : j.1 < k then (f ⟨j.1, h⟩).1 else v₀) at hij
    by_cases hi : i.1 < k
    · by_cases hj : j.1 < k
      · simp only [hi, hj, ↓reduceDIte] at hij
        have heq : f ⟨i.1, hi⟩ = f ⟨j.1, hj⟩ := Subtype.ext hij
        have hval : i.1 = j.1 := congrArg (fun x : Fin k => x.1) (f.injective heq)
        exact Fin.ext hval
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij (hS (f ⟨i.1, hi⟩).1 (f ⟨i.1, hi⟩).2).1
    · by_cases hj : j.1 < k
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (hS (f ⟨j.1, hj⟩).1 (f ⟨j.1, hj⟩).2).1
      · apply Fin.ext
        omega

lemma z5 : ∀ s k l : ℕ, k + l = s →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
      ∀ C : SimpleGraph V,
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro k l hkl
    have hk : k = 0 := by omega
    subst hk
    refine ⟨0, fun V _ _ C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
  | succ s ih =>
    intro k l hkl
    cases k with
    | zero =>
      refine ⟨0, fun V _ _ C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
    | succ k' =>
      cases l with
      | zero =>
        refine ⟨0, fun V _ _ C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
      | succ l' =>
        obtain ⟨N₁, hN₁⟩ := ih k' (l' + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (k' + 1) l' (by omega)
        refine ⟨N₁ + N₂ + 1, ?_⟩
        intro V _ hcard C
        classical
        have hpos : 0 < Fintype.card V := by omega
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
        let S₁ : Finset V := Finset.univ.filter (fun v => v ≠ v₀ ∧ C.Adj v₀ v)
        let S₂ : Finset V := Finset.univ.filter (fun v => v ≠ v₀ ∧ ¬ C.Adj v₀ v)
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          exact hv2.2 hv1.2
        have hunion : S₁ ∪ S₂ = Finset.univ.erase v₀ := by
          ext v
          simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          tauto
        have hsum : S₁.card + S₂.card = Fintype.card V - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
        have hsplit : N₁ ≤ S₁.card ∨ N₂ ≤ S₂.card := by omega
        rcases hsplit with h1 | h2
        · let e₁ : {v : V // v ∈ S₁} ↪ V := Function.Embedding.subtype (· ∈ S₁)
          have hcard1 : N₁ ≤ Fintype.card {v : V // v ∈ S₁} := by
            simpa [Fintype.card_coe] using h1
          rcases hN₁ {v : V // v ∈ S₁} hcard1 (C.comap e₁) with hf | hf
          · rcases (hf : Nonempty _) with ⟨f⟩
            left
            refine ⟨z3 v₀ S₁ ?_ f⟩
            intro v hv
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨hv.1, hv.2⟩
          · rcases (hf : Nonempty _) with ⟨f⟩
            right
            exact ⟨z7 e₁ f⟩
        · let e₂ : {v : V // v ∈ S₂} ↪ V := Function.Embedding.subtype (· ∈ S₂)
          have hcard2 : N₂ ≤ Fintype.card {v : V // v ∈ S₂} := by
            simpa [Fintype.card_coe] using h2
          rcases hN₂ {v : V // v ∈ S₂} hcard2 (C.comap e₂) with hf | hf
          · rcases (hf : Nonempty _) with ⟨f⟩
            left
            exact ⟨z13 e₂ f⟩
          · rcases (hf : Nonempty _) with ⟨f⟩
            right
            have hcompl_eq : (C.comap e₂)ᶜ = Cᶜ.comap e₂ := by
              ext x y
              simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, e₂,
                Function.Embedding.coe_subtype, ne_eq, Subtype.ext_iff]
            rw [hcompl_eq] at f
            refine ⟨z3 v₀ S₂ ?_ f⟩
            intro v hv
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨hv.1, by rw [SimpleGraph.compl_adj]; exact ⟨hv.1.symm, hv.2⟩⟩

lemma z0 {n k : ℕ}
    (C : SimpleGraph (Fin n))
    (h1 : ¬ (completeGraph (Fin k)).IsContained C)
    (h2 : ¬ (completeGraph (Fin k)).IsContained Cᶜ) :
    n < SimpleGraph.diagonalRamsey k := by
  let S : Set ℕ :=
    { m : ℕ | ∀ (G : SimpleGraph (Fin m)),
      (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ }
  have hne : S.Nonempty := by
    obtain ⟨N, hN⟩ := z5 (k + k) k k rfl
    exact ⟨N, fun G => hN (Fin N) (by simp) G⟩
  have hmem : SimpleGraph.diagonalRamsey k ∈ S := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  let e : Fin (SimpleGraph.diagonalRamsey k) ↪ Fin n := Fin.castLEEmb hle
  rcases hmem (C.comap e) with hf | hf
  · rcases (hf : Nonempty _) with ⟨f⟩
    exact h1 ⟨z13 e f⟩
  · rcases (hf : Nonempty _) with ⟨f⟩
    exact h2 ⟨z7 e f⟩

abbrev z17 (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

def z15 {n : ℕ} (c : z17 n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    if h : u < v then c ⟨(u, v), h⟩ = true
    else if h' : v < u then c ⟨(v, u), h'⟩ = true
    else False
  symm := ⟨by
    intro u v huv
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt_of_gt h1
      simp only [h1, h2, ↓reduceDIte] at huv ⊢
      exact huv
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at huv ⊢
        exact huv
      · simp only [h1, h2, ↓reduceDIte] at huv⟩
  loopless := ⟨by
    intro u
    simp⟩

lemma z6 {n : ℕ} (c : z17 n → Bool) {u v : Fin n} (h : u < v) :
    (z15 c).Adj u v ↔ c ⟨(u, v), h⟩ = true := by
  simp [z15, h]

lemma z2 {n : ℕ} (c : z17 n → Bool) {u v : Fin n} (h : u < v) :
    (z15 c)ᶜ.Adj u v ↔ c ⟨(u, v), h⟩ = false := by
  simp [SimpleGraph.compl_adj, ne_of_lt h, z15, h]

def z16 {n : ℕ} (s : Finset (Fin n)) : Finset (z17 n) :=
  Finset.univ.filter (fun p => p.1.1 ∈ s ∧ p.1.2 ∈ s)

lemma z11 {n : ℕ} (s : Finset (Fin n)) :
    (z16 s).card = s.card * (s.card - 1) / 2 := by
  let L : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.1 < p.2)
  let G : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.2 < p.1)
  let D : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.1 = p.2)
  have hPL : (z16 s).card = L.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [z16, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [L, Finset.mem_filter, Finset.mem_product]
      exact ⟨hp, p.2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro q hq
      simp only [L, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨⟨q, hq.2⟩, by simp [z16, hq.1], rfl⟩
  have hLG : L.card = G.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [L, Finset.mem_filter, Finset.mem_product] at hp
      simp only [G, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [G, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [L, hq.1.1, hq.1.2, hq.2], by simp⟩
  have hDs : D.card = s.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · intro x hx
      exact ⟨(x, x), by simp [D, hx], rfl⟩
  have hdisj1 : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [L, G, Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hdisj2 : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with h1 | h1
    · exact ne_of_lt h1.2 hp2.2
    · exact ne_of_gt h1.2 hp2.2
  have hunion : (L ∪ G) ∪ D = s ×ˢ s := by
    ext ⟨u, v⟩
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have htotal : 2 * (z16 s).card + s.card = s.card * s.card := by
    have hc : ((L ∪ G) ∪ D).card = (s ×ˢ s).card := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_product, ← hLG, ← hPL, hDs] at hc
    omega
  cases hk : s.card with
  | zero =>
    rw [hk] at htotal
    omega
  | succ m =>
    rw [hk] at htotal
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [hmul] at htotal
    have h2 : 2 * (z16 s).card = (m + 1) * m := by omega
    simp only [Nat.add_sub_cancel]
    omega

def z14 {n : ℕ} (s : Finset (Fin n)) (b : Bool) : Finset (z17 n → Bool) :=
  Finset.univ.filter (fun c => ∀ p ∈ z16 s, c p = b)

lemma z4 {n : ℕ} (s : Finset (Fin n)) (b : Bool) :
    (z14 s b).card * 2 ^ (z16 s).card ≤ 2 ^ Fintype.card (z17 n) := by
  let res : (z17 n → Bool) → ({p : z17 n // p ∉ z16 s} → Bool) :=
    fun c p => c p.1
  have hinj : Set.InjOn res (z14 s b) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, z14, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext p
    by_cases hp : p ∈ z16 s
    · rw [hc₁ p hp, hc₂ p hp]
    · exact congrFun heq ⟨p, hp⟩
  have hle : (z14 s b).card ≤ Fintype.card ({p : z17 n // p ∉ z16 s} → Bool) := by
    have h := Finset.card_le_card_of_injOn res (fun _ _ => Finset.mem_univ _) hinj
    simpa [Finset.card_univ] using h
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe] at hle
  have hsub : (z16 s).card ≤ Fintype.card (z17 n) := Finset.card_le_univ (z16 s)
  have hmul := Nat.mul_le_mul_right (2 ^ (z16 s).card) hle
  rwa [← pow_add, Nat.sub_add_cancel hsub] at hmul

lemma z1 {n k : ℕ}
    (hlt : 2 * n.choose k < 2 ^ (k * (k - 1) / 2)) :
    ∃ C : SimpleGraph (Fin n),
      ¬ (completeGraph (Fin k)).IsContained C ∧ ¬ (completeGraph (Fin k)).IsContained Cᶜ := by
  let Bad : Finset (z17 n → Bool) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
      (fun s => z14 s true ∪ z14 s false)
  have hbad_mul : Bad.card * 2 ^ (k * (k - 1) / 2) ≤
      (2 * n.choose k) * 2 ^ Fintype.card (z17 n) := by
    have h1 : Bad.card ≤
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (z14 s true ∪ z14 s false).card :=
      Finset.card_biUnion_le
    calc Bad.card * 2 ^ (k * (k - 1) / 2)
        ≤ (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (z14 s true ∪ z14 s false).card) * 2 ^ (k * (k - 1) / 2) :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (z14 s true ∪ z14 s false).card * 2 ^ (k * (k - 1) / 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (2 * 2 ^ Fintype.card (z17 n)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
          have hpcard : (z16 s).card = k * (k - 1) / 2 := by
            rw [z11, hscard]
          rw [← hpcard]
          have hu := Finset.card_union_le (z14 s true) (z14 s false)
          calc (z14 s true ∪ z14 s false).card * 2 ^ (z16 s).card
              ≤ ((z14 s true).card + (z14 s false).card) * 2 ^ (z16 s).card :=
                Nat.mul_le_mul_right _ hu
            _ = (z14 s true).card * 2 ^ (z16 s).card +
                (z14 s false).card * 2 ^ (z16 s).card :=
                Nat.add_mul _ _ _
            _ ≤ 2 ^ Fintype.card (z17 n) + 2 ^ Fintype.card (z17 n) :=
                Nat.add_le_add (z4 s true) (z4 s false)
            _ = 2 * 2 ^ Fintype.card (z17 n) := by ring
      _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card *
            (2 * 2 ^ Fintype.card (z17 n)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * n.choose k) * 2 ^ Fintype.card (z17 n) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  have hbad_lt_mul : Bad.card * 2 ^ (k * (k - 1) / 2) <
      2 ^ (k * (k - 1) / 2) * 2 ^ Fintype.card (z17 n) :=
    lt_of_le_of_lt hbad_mul (Nat.mul_lt_mul_of_pos_right hlt (by positivity))
  have hbad_lt : Bad.card < (Finset.univ : Finset (z17 n → Bool)).card := by
    have hlt' : Bad.card < 2 ^ Fintype.card (z17 n) := by
      rw [mul_comm (2 ^ (k * (k - 1) / 2))] at hbad_lt_mul
      exact Nat.lt_of_mul_lt_mul_right hbad_lt_mul
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using hlt'
  have hex : ∃ c : z17 n → Bool, c ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (z17 n → Bool)) ⊆ Bad := fun c _ => hall c
    exact not_le_of_gt hbad_lt (Finset.card_le_card hsub)
  obtain ⟨c, hc⟩ := hex
  refine ⟨z15 c, ?_, ?_⟩
  · intro hf
    rcases (hf : Nonempty _) with ⟨f⟩
    let s : Finset (Fin n) := Finset.univ.image f
    have hscard : s.card = k := by
      dsimp only [s]
      rw [← SimpleGraph.Copy.coe_toHom, Finset.card_image_of_injective _ f.injective,
        Finset.card_univ, Fintype.card_fin]
    have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩
    have hc_mono : c ∈ z14 s true := by
      simp only [z14, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      simp only [z16, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp.1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp.2
      have hij : i ≠ j := by
        intro h
        subst h
        exact ne_of_lt p.2 (hi.symm.trans hj)
      have hadj : (z15 c).Adj p.1.1 p.1.2 := by
        rw [← hi, ← hj]
        exact f.toHom.map_rel' hij
      exact (z6 c p.2).mp hadj
    exact hc (Finset.mem_biUnion.mpr ⟨s, hs_mem, Finset.mem_union_left _ hc_mono⟩)
  · intro hf
    rcases (hf : Nonempty _) with ⟨f⟩
    let s : Finset (Fin n) := Finset.univ.image f
    have hscard : s.card = k := by
      dsimp only [s]
      rw [← SimpleGraph.Copy.coe_toHom, Finset.card_image_of_injective _ f.injective,
        Finset.card_univ, Fintype.card_fin]
    have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩
    have hc_mono : c ∈ z14 s false := by
      simp only [z14, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      simp only [z16, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp.1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp.2
      have hij : i ≠ j := by
        intro h
        subst h
        exact ne_of_lt p.2 (hi.symm.trans hj)
      have hadj : (z15 c)ᶜ.Adj p.1.1 p.1.2 := by
        rw [← hi, ← hj]
        exact f.toHom.map_rel' hij
      exact (z2 c p.2).mp hadj
    exact hc (Finset.mem_biUnion.mpr ⟨s, hs_mem, Finset.mem_union_right _ hc_mono⟩)

lemma z10 (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k
      ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

lemma z12 {k : ℕ} (hk : 9 ≤ k) :
    2 * (2 ^ (k / 3)).choose k < 2 ^ (k * (k - 1) / 2) := by
  have hexp : 1 + (k / 3) * k < k * (k - 1) / 2 := by
    have h3 : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
    have h6 : 6 * (1 + (k / 3) * k + 1) ≤ 3 * (k * (k - 1)) := by
      have hmul : 3 * ((k / 3) * k) ≤ k * k := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right k h3
      have hkm : k * (k - 1) + k = k * k := by
        cases k with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
      nlinarith
    omega
  calc 2 * (2 ^ (k / 3)).choose k
      ≤ 2 * (2 ^ (k / 3)) ^ k := Nat.mul_le_mul_left 2 (z10 _ _)
    _ = 2 ^ (1 + (k / 3) * k) := by rw [← pow_mul, pow_add, pow_one]
    _ < 2 ^ (k * (k - 1) / 2) := Nat.pow_lt_pow_right (by norm_num) hexp

lemma z9 : ∀ q : ℕ, 3 ≤ q → (216 : ℝ) ^ q * 36 < (250 : ℝ) ^ q * 25 := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    have hpos : (0 : ℝ) < 216 ^ m := by positivity
    nlinarith

lemma z8 {k : ℕ} (hk : 9 ≤ k) :
    ((6 : ℝ) / 5) ^ k < ((2 ^ (k / 3) : ℕ) : ℝ) := by
  let q : ℕ := k / 3
  let r : ℕ := k % 3
  have hq : 3 ≤ q := by omega
  have hr : r ≤ 2 := by omega
  have hdiv : k = 3 * q + r := by
    dsimp only [q, r]
    exact (Nat.div_add_mod k 3).symm
  have hr_pow : ((6 : ℝ) / 5) ^ r ≤ ((6 : ℝ) / 5) ^ 2 :=
    pow_le_pow_right₀ (by norm_num) hr
  have h1 : ((6 : ℝ) / 5) ^ k ≤ ((216 : ℝ) / 125) ^ q * ((36 : ℝ) / 25) := by
    rw [hdiv, pow_add, pow_mul]
    have h3 : ((6 : ℝ) / 5) ^ 3 = (216 : ℝ) / 125 := by norm_num
    have h2 : ((6 : ℝ) / 5) ^ 2 = (36 : ℝ) / 25 := by norm_num
    rw [h3]
    have hnn : (0 : ℝ) ≤ ((216 : ℝ) / 125) ^ q := by positivity
    nlinarith
  have h2 : ((216 : ℝ) / 125) ^ q * ((36 : ℝ) / 25) < (2 : ℝ) ^ q := by
    have hlt := z9 q hq
    have hden : (0 : ℝ) < (125 : ℝ) ^ q * 25 := by positivity
    rw [div_pow, div_mul_div_comm]
    rw [div_lt_iff₀ hden]
    have h250 : (2 : ℝ) ^ q * ((125 : ℝ) ^ q * 25) = (250 : ℝ) ^ q * 25 := by
      have : (2 : ℝ) ^ q * (125 : ℝ) ^ q = (250 : ℝ) ^ q := by
        rw [← mul_pow]
        norm_num
      linarith
    rw [h250]
    exact hlt
  have hcast : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by norm_cast
  rw [hcast]
  exact lt_of_le_of_lt h1 h2

end Erdos78NonconstructiveProof

theorem OMA.solution : type_of% @Erdos78.erdos_78.variants.nonconstructive := by
  refine ⟨(6 : ℝ) / 5, by norm_num, Filter.eventually_atTop.mpr ⟨9, fun k hk => ?_⟩⟩
  obtain ⟨C, hC1, hC2⟩ :=
    Erdos78NonconstructiveProof.z1
      (Erdos78NonconstructiveProof.z12 hk)
  have hgt : 2 ^ (k / 3) < SimpleGraph.diagonalRamsey k :=
    Erdos78NonconstructiveProof.z0 C hC1 hC2
  have hgt_real : ((2 ^ (k / 3) : ℕ) : ℝ) < (SimpleGraph.diagonalRamsey k : ℝ) :=
    Nat.cast_lt.mpr hgt
  exact lt_trans (Erdos78NonconstructiveProof.z8 hk) hgt_real
