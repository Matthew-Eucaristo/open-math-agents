import OMAStatements.S_arxiv_2409_20478

open OMA.S_arxiv_2409_20478
open scoped BigOperators Classical

namespace OMA.P_arxiv_2409_20478

/-! ### Section 1: Backward direction, vertex count recovery, and small cases -/

lemma kneserChromatic_of_iso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) : kneserChromatic G = kneserChromatic H := by
  ext x
  change {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = x}.ncard =
    {g : H →g kneser | (∑ w : Fin m, Finsupp.single (g w) 1) = x}.ncard
  let φ : (G →g kneser) ≃ (H →g kneser) :=
    { toFun := fun f => f.comp e.symm.toHom
      invFun := fun g => g.comp e.toHom
      left_inv := fun f => by ext v; simp
      right_inv := fun g => by ext w; simp }
  have hmem : ∀ f : G →g kneser,
      (∑ v : Fin n, Finsupp.single (f v) 1) = x ↔
      (∑ w : Fin m, Finsupp.single (φ f w) 1) = x := by
    intro f
    have hsum : (∑ w : Fin m, Finsupp.single (φ f w) 1) =
        ∑ v : Fin n, Finsupp.single (f v) 1 := by
      refine Fintype.sum_equiv e.symm _ _ ?_
      intro w; rfl
    rw [hsum]
  have hbij : Set.BijOn φ {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = x}
      {g : H →g kneser | (∑ w : Fin m, Finsupp.single (g w) 1) = x} := by
    refine ⟨?_, φ.injective.injOn, ?_⟩
    · intro f hf; exact (hmem f).mp hf
    · intro g hg
      refine ⟨φ.symm g, ?_, φ.apply_symm_apply g⟩
      exact (hmem (φ.symm g)).mpr (by simpa using hg)
  exact Set.ncard_congr (fun f _ => φ f)
    (fun f hf => hbij.mapsTo hf)
    (fun f₁ _ f₂ _ h => φ.injective h)
    (fun g hg => by
      obtain ⟨f, hf, hfg⟩ := hbij.surjOn hg
      exact ⟨f, hf, hfg⟩)

lemma pairColor_disjoint_hom {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nonempty (G →g kneser) := by
  let f₀ : Fin n → PairColor := fun v =>
    ⟨{2 * v.val, 2 * v.val + 1}, Finset.card_pair (by omega)⟩
  refine ⟨⟨f₀, ?_⟩⟩
  intro u v huv
  have hne : u.val ≠ v.val := fun h => huv.ne (Fin.ext h)
  change Disjoint ({2 * u.val, 2 * u.val + 1} : Finset ℕ) {2 * v.val, 2 * v.val + 1}
  rw [Finset.disjoint_left]
  intro x hxu hxv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
  omega

lemma weight_sum_eq_card {n : ℕ} (f : Fin n → PairColor) :
    (∑ v : Fin n, Finsupp.single (f v) (1 : ℕ)).sum (fun _ k => k) = n := by
  have h : ∀ s : Finset (Fin n),
      (∑ v ∈ s, Finsupp.single (f v) (1 : ℕ)).sum (fun _ k => k) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]
      omega
  simpa using h Finset.univ

lemma finite_fn_fiber {n : ℕ} (x : PairColor →₀ ℕ) :
    {f : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (f v) 1) = x}.Finite := by
  let S : Set (Fin n → PairColor) := Set.pi Set.univ (fun _ => (x.support : Set PairColor))
  have hS : S.Finite := Set.Finite.pi (fun _ => x.support.finite_toSet)
  refine hS.subset ?_
  intro f hf v _
  have hpos : 0 < x (f v) := by
    rw [← hf]
    rw [Finsupp.finsetSum_apply]
    have hmem : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
    calc 0 < (Finsupp.single (f v) (1 : ℕ)) (f v) := by simp
      _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)), (Finsupp.single (f u) (1 : ℕ)) (f v) :=
          Finset.single_le_sum (f := fun u => (Finsupp.single (f u) (1 : ℕ)) (f v))
            (fun _ _ => Nat.zero_le _) hmem
  exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos)

lemma finite_hom_fiber {n : ℕ} (G : SimpleGraph (Fin n)) (x : PairColor →₀ ℕ) :
    {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = x}.Finite := by
  have hsub : DFunLike.coe '' {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = x} ⊆
      {f : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (f v) 1) = x} := by
    rintro _ ⟨f, hf, rfl⟩; exact hf
  exact ((finite_fn_fiber x).subset hsub).of_finite_image DFunLike.coe_injective.injOn

lemma card_eq_of_kneserChromatic_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (hEq : kneserChromatic G = kneserChromatic H) : n = m := by
  obtain ⟨f₀⟩ := pairColor_disjoint_hom G
  let x := ∑ v : Fin n, Finsupp.single (f₀ v) (1 : ℕ)
  have hposG : 0 < kneserChromatic G x := by
    change 0 < {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = x}.ncard
    exact (Set.ncard_pos (finite_hom_fiber G x)).mpr ⟨f₀, rfl⟩
  have hposH : 0 < kneserChromatic H x := by rwa [← hEq]
  change 0 < {g : H →g kneser | (∑ w : Fin m, Finsupp.single (g w) 1) = x}.ncard at hposH
  obtain ⟨g₀, hg₀⟩ := (Set.ncard_pos (finite_hom_fiber H x)).mp hposH
  have h1 := weight_sum_eq_card f₀
  have h2 := weight_sum_eq_card g₀
  change (∑ w : Fin m, Finsupp.single (g₀ w) (1 : ℕ)) = x at hg₀
  rw [hg₀] at h2
  exact h1.symm.trans h2

lemma iso_of_isTree_le_two {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hH : H.IsTree) (hn : n ≤ 2) : Nonempty (G ≃g H) := by
  have hEq : G = H := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hconnG : G.Adj u v := by
        obtain ⟨p⟩ := hG.connected u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hadj _ =>
          have hwu : w ≠ u := hadj.ne'
          have hwv : w = v := by omega
          rwa [← hwv]
      have hconnH : H.Adj u v := by
        obtain ⟨p⟩ := hH.connected u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hadj _ =>
          have hwu : w ≠ u := hadj.ne'
          have hwv : w = v := by omega
          rwa [← hwv]
      exact iff_of_true hconnG hconnH
  subst hEq
  exact ⟨SimpleGraph.Iso.refl⟩

/-! ### Section 2: Inclusion-Exclusion, Power Sum Expansion, and Linear Independence -/

def IsAdm {V : Type*} (G : SimpleGraph V) (f : V → PairColor) : Prop :=
  ∀ u v, G.Adj u v → ¬ Disjoint (f u).val (f v).val

noncomputable def admSeries {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MvPowerSeries PairColor ℤ :=
  fun e => ({f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e ∧ IsAdm G f}.ncard : ℤ)

noncomputable def kneserChromaticℤ {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPowerSeries PairColor ℤ :=
  fun e => (kneserChromatic G e : ℤ)

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro S₁ hS₁ S₂ hS₂ h
        have ha₁ : a ∉ S₁ := fun hm => ha (Finset.mem_powerset.mp hS₁ hm)
        have ha₂ : a ∉ S₂ := fun hm => ha (Finset.mem_powerset.mp hS₂ hm)
        have := congrArg (fun t => t.erase a) h
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this)]
      have hsum : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hax : a ∉ x := fun hm => ha (Finset.mem_powerset.mp hx hm)
        rw [Finset.card_insert_of_notMem hax, pow_succ]
        ring
      rw [hsum, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rw [Finset.mem_image] at hS₂
      obtain ⟨T, _, rfl⟩ := hS₂
      exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))

lemma kneserChromaticℤ_eq_altSum {n : ℕ} (G : SimpleGraph (Fin n)) :
    kneserChromaticℤ G =
      ∑ S ∈ G.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) := by
  ext e
  have hfin : {f : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (f v) 1) = e}.Finite :=
    finite_fn_fiber e
  let F : Finset (Fin n → PairColor) := hfin.toFinset
  have hLHS : kneserChromaticℤ G e =
      ∑ f ∈ F, if (∀ u v, G.Adj u v → Disjoint (f u).val (f v).val) then (1 : ℤ) else 0 := by
    change ({f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e}.ncard : ℤ) = _
    rw [Finset.sum_boole, Nat.cast_inj]
    have hbij : {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e}.ncard =
        (F.filter (fun f => ∀ u v, G.Adj u v → Disjoint (f u).val (f v).val)).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun f _ => (f : Fin n → PairColor)) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, F, Set.Finite.mem_toFinset]
        exact ⟨hf, fun u v huv => f.map_rel huv⟩
      · intro f₁ _ f₂ _ h; exact DFunLike.coe_injective h
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, F, Set.Finite.mem_toFinset] at hf
        exact ⟨⟨f, fun huv => hf.2 _ _ huv⟩, hf.1, rfl⟩
    exact hbij
  have hRHS_term : ∀ S ∈ G.edgeFinset.powerset,
      admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) e =
        ∑ f ∈ F, if IsAdm (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) f then (1 : ℤ) else 0 := by
    intro S _
    change ({f : Fin n → PairColor |
      (∑ v : Fin n, Finsupp.single (f v) 1) = e ∧
      IsAdm (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) f}.ncard : ℤ) = _
    rw [Finset.sum_boole, Nat.cast_inj, ← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [F]
  simp only [map_sum]
  change kneserChromaticℤ G e =
    ∑ S ∈ G.edgeFinset.powerset,
      (-1 : ℤ) ^ S.card * admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) e
  rw [hLHS]
  calc ∑ f ∈ F, (if ∀ u v, G.Adj u v → Disjoint (f u).val (f v).val then (1 : ℤ) else 0)
      = ∑ f ∈ F, ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card *
            (if IsAdm (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) f then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro f _
        let bad : Finset (Sym2 (Fin n)) :=
          G.edgeFinset.filter (fun p => p.lift ⟨fun u v => ¬ Disjoint (f u).val (f v).val,
            fun u v => by simp [disjoint_comm]⟩)
        have hbad_eq : ∀ S ∈ G.edgeFinset.powerset,
            IsAdm (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) f ↔ S ⊆ bad := by
          intro S hS
          constructor
          · intro hadm p hp
            have hpG : p ∈ G.edgeFinset := Finset.mem_powerset.mp hS hp
            refine Finset.mem_filter.mpr ⟨hpG, ?_⟩
            induction p using Sym2.ind with
            | _ u v =>
              have hne : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hpG)
              exact hadm u v ⟨hp, hne⟩
          · intro hsub u v huv
            have hp : s(u, v) ∈ bad := hsub huv.1
            exact (Finset.mem_filter.mp hp).2
        have hsplit : ∑ S ∈ G.edgeFinset.powerset,
            (-1 : ℤ) ^ S.card *
              (if IsAdm (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) f then (1 : ℤ) else 0) =
            ∑ S ∈ bad.powerset, (-1 : ℤ) ^ S.card := by
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hSG, hadm⟩
            exact (hbad_eq S (Finset.mem_powerset.mpr hSG)).mp hadm
          · intro hSb
            have hSG : S ⊆ G.edgeFinset := hSb.trans (Finset.filter_subset _ _)
            exact ⟨hSG, (hbad_eq S (Finset.mem_powerset.mpr hSG)).mpr hSb⟩
        rw [hsplit, sum_powerset_neg_one_pow]
        congr 1
        refine propext ?_
        constructor
        · intro hdisj
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpG, hnd⟩ := Finset.mem_filter.mp hp
          induction p using Sym2.ind with
          | _ u v => exact hnd (hdisj u v (SimpleGraph.mem_edgeFinset.mp hpG))
        · intro hempty u v huv
          by_contra hnd
          have hp : s(u, v) ∈ bad := Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, hnd⟩
          rw [hempty] at hp
          exact Finset.notMem_empty _ hp
    _ = ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card *
            ∑ f ∈ F, (if IsAdm (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) f then (1 : ℤ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro S _
        rw [Finset.mul_sum]
    _ = ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card * admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) e := by
        refine Finset.sum_congr rfl ?_
        intro S hS
        rw [hRHS_term S hS]

/-! #### Connected weight types and linear independence of `p M` -/

def mapPair (σ : Equiv.Perm ℕ) (c : PairColor) : PairColor :=
  ⟨c.val.map σ.toEmbedding, by simp [c.property]⟩

def mapPairEquiv (σ : Equiv.Perm ℕ) : PairColor ≃ PairColor where
  toFun := mapPair σ
  invFun := mapPair σ⁻¹
  left_inv c := by
    apply Subtype.ext
    ext x
    simp [mapPair, Equiv.Perm.inv_def]
  right_inv c := by
    apply Subtype.ext
    ext x
    simp [mapPair, Equiv.Perm.inv_def]

lemma mapPair_one (c : PairColor) : mapPair 1 c = c := by
  apply Subtype.ext; ext x; simp [mapPair]
  rfl

lemma mapPair_mul (σ τ : Equiv.Perm ℕ) (c : PairColor) :
    mapPair (σ * τ) c = mapPair σ (mapPair τ c) := by
  apply Subtype.ext; ext x
  simp [mapPair]
  rfl

lemma mapPair_disjoint_iff (σ : Equiv.Perm ℕ) (a b : PairColor) :
    Disjoint (mapPair σ a).val (mapPair σ b).val ↔ Disjoint a.val b.val := by
  simp only [mapPair, Finset.disjoint_left, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h x hxa hxb
    exact h ⟨x, hxa, rfl⟩ ⟨x, hxb, rfl⟩
  · rintro h _ ⟨x, hxa, rfl⟩ ⟨y, hyb, hxy⟩
    exact h hxa ((σ.injective hxy) ▸ hyb)

noncomputable def mapWeight (σ : Equiv.Perm ℕ) (e : PairColor →₀ ℕ) : PairColor →₀ ℕ :=
  e.mapDomain (mapPair σ)

lemma mapWeight_one (e : PairColor →₀ ℕ) : mapWeight 1 e = e := by
  ext c
  have h1 : mapPair 1 = id := funext mapPair_one
  simp [mapWeight, h1]

lemma mapWeight_mul (σ τ : Equiv.Perm ℕ) (e : PairColor →₀ ℕ) :
    mapWeight (σ * τ) e = mapWeight σ (mapWeight τ e) := by
  have h : mapPair (σ * τ) = mapPair σ ∘ mapPair τ := funext (mapPair_mul σ τ)
  rw [mapWeight, h, Finsupp.mapDomain_comp]
  rfl

lemma mapWeight_apply_mapPair (σ : Equiv.Perm ℕ) (e : PairColor →₀ ℕ) (c : PairColor) :
    mapWeight σ e (mapPair σ c) = e c :=
  Finsupp.mapDomain_apply (mapPairEquiv σ).injective e c

lemma mem_support_mapWeight_iff (σ : Equiv.Perm ℕ) (e : PairColor →₀ ℕ) (c : PairColor) :
    c ∈ (mapWeight σ e).support ↔ mapPair σ⁻¹ c ∈ e.support := by
  have hc : c = mapPair σ (mapPair σ⁻¹ c) := ((mapPairEquiv σ).apply_symm_apply c).symm
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  conv_lhs => rw [hc]
  rw [mapWeight_apply_mapPair]

lemma mapWeight_single (σ : Equiv.Perm ℕ) (c : PairColor) (k : ℕ) :
    mapWeight σ (Finsupp.single c k) = Finsupp.single (mapPair σ c) k :=
  Finsupp.mapDomain_single

lemma mapWeight_sum {ι : Type*} (s : Finset ι) (σ : Equiv.Perm ℕ) (f : ι → PairColor →₀ ℕ) :
    mapWeight σ (∑ i ∈ s, f i) = ∑ i ∈ s, mapWeight σ (f i) := by
  unfold mapWeight
  exact Finsupp.mapDomain_finsetSum

def verts (e : PairColor →₀ ℕ) : Finset ℕ :=
  e.support.biUnion fun c => c.val

lemma verts_mapWeight (σ : Equiv.Perm ℕ) (e : PairColor →₀ ℕ) :
    verts (mapWeight σ e) = (verts e).map σ.toEmbedding := by
  ext x
  simp only [verts, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨c, hc, hxc⟩
    rw [mem_support_mapWeight_iff] at hc
    refine ⟨σ⁻¹ x, ⟨mapPair σ⁻¹ c, hc, ?_⟩, σ.apply_symm_apply x⟩
    exact Finset.mem_map.mpr ⟨x, hxc, rfl⟩
  · rintro ⟨y, ⟨c, hc, hyc⟩, rfl⟩
    refine ⟨mapPair σ c, ?_, ?_⟩
    · rw [mem_support_mapWeight_iff, ← mapPair_mul, inv_mul_cancel, mapPair_one]
      exact hc
    · exact Finset.mem_map.mpr ⟨y, hyc, rfl⟩

def weightGraph (e : PairColor →₀ ℕ) : SimpleGraph {x : ℕ // x ∈ verts e} where
  Adj x y := x ≠ y ∧ ∃ c ∈ e.support, x.val ∈ c.val ∧ y.val ∈ c.val
  symm := ⟨fun _ _ ⟨hne, c, hc, hx, hy⟩ => ⟨hne.symm, c, hc, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

def IsConnWeight (e : PairColor →₀ ℕ) : Prop :=
  e ≠ 0 ∧ (weightGraph e).Connected

lemma isConnWeight_mapWeight {σ : Equiv.Perm ℕ} {e : PairColor →₀ ℕ} (h : IsConnWeight e) :
    IsConnWeight (mapWeight σ e) := by
  refine ⟨?_, ?_⟩
  · intro h0
    apply h.1
    have := congrArg (mapWeight σ⁻¹) h0
    rw [← mapWeight_mul, inv_mul_cancel, mapWeight_one] at this
    simpa [mapWeight] using this
  · let iso : weightGraph e ≃g weightGraph (mapWeight σ e) :=
      { toFun := fun x => ⟨σ x.val, by rw [verts_mapWeight]; exact Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y => ⟨σ⁻¹ y.val, by
          have hy : y.val ∈ (verts e).map σ.toEmbedding := (verts_mapWeight σ e) ▸ y.property
          obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
          simpa [← hzy] using hz⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        map_rel_iff' := by
          intro x y
          constructor
          · rintro ⟨hne, c, hc, hx, hy⟩
            refine ⟨fun hxy => hne (by ext; exact congrArg (fun a => σ a.val) hxy), mapPair σ⁻¹ c, ?_, ?_, ?_⟩
            · exact (mem_support_mapWeight_iff σ e c).mp hc
            · exact Finset.mem_map.mpr ⟨σ x.val, hx, by simp⟩
            · exact Finset.mem_map.mpr ⟨σ y.val, hy, by simp⟩
          · rintro ⟨hne, c, hc, hx, hy⟩
            refine ⟨fun hxy => hne (by ext; exact σ.injective (congrArg Subtype.val hxy)), mapPair σ c, ?_, ?_, ?_⟩
            · rw [mem_support_mapWeight_iff, ← mapPair_mul, inv_mul_cancel, mapPair_one]
              exact hc
            · exact Finset.mem_map.mpr ⟨x.val, hx, rfl⟩
            · exact Finset.mem_map.mpr ⟨y.val, hy, rfl⟩ }
    exact iso.connected_iff.mp h.2

def connSetoid : Setoid {e : PairColor →₀ ℕ // IsConnWeight e} where
  r a b := ∃ σ : Equiv.Perm ℕ, mapWeight σ a.val = b.val
  iseqv :=
    { refl := fun a => ⟨1, mapWeight_one a.val⟩
      symm := fun ⟨σ, h⟩ => ⟨σ⁻¹, by rw [← h, ← mapWeight_mul, inv_mul_cancel, mapWeight_one]⟩
      trans := fun ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨τ * σ, by rw [mapWeight_mul, h₁, h₂]⟩ }

abbrev ConnType := Quotient connSetoid

noncomputable def qSeries (t : ConnType) : MvPowerSeries PairColor ℤ :=
  fun e => if h : IsConnWeight e then (if (⟦⟨e, h⟩⟧ : ConnType) = t then 1 else 0) else 0

noncomputable def pSeries (M : Multiset ConnType) : MvPowerSeries PairColor ℤ :=
  (M.map qSeries).prod

def IsConnDecomp (L : List ConnType) (e : PairColor →₀ ℕ) : Prop :=
  ∃ a : Fin L.length → (PairColor →₀ ℕ),
    (∑ i : Fin L.length, a i) = e ∧
    ∀ i : Fin L.length, ∃ h : IsConnWeight (a i), (⟦⟨a i, h⟩⟧ : ConnType) = L[i]

lemma coeff_qSeries_nonneg (t : ConnType) (e : PairColor →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff e (qSeries t) := by
  change 0 ≤ qSeries t e
  unfold qSeries
  split_ifs <;> omega

lemma coeff_qSeries_pos_iff (t : ConnType) (e : PairColor →₀ ℕ) :
    0 < MvPowerSeries.coeff e (qSeries t) ↔
      ∃ h : IsConnWeight e, (⟦⟨e, h⟩⟧ : ConnType) = t := by
  change 0 < qSeries t e ↔ _
  unfold qSeries
  by_cases h : IsConnWeight e
  · simp only [dif_pos h]
    by_cases ht : (⟦⟨e, h⟩⟧ : ConnType) = t
    · simp only [if_pos ht]; exact iff_of_true (by norm_num) ⟨h, ht⟩
    · simp only [if_neg ht]; exact iff_of_false (by norm_num) (fun ⟨_, h'⟩ => ht h')
  · simp [h]

lemma coeff_pSeries_nonneg (L : List ConnType) (e : PairColor →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff e (pSeries (L : Multiset ConnType)) := by
  induction L generalizing e with
  | nil =>
    change 0 ≤ MvPowerSeries.coeff e (1 : MvPowerSeries PairColor ℤ)
    rw [MvPowerSeries.coeff_one]
    split_ifs <;> omega
  | cons t L ih =>
    have hmul : pSeries ((t :: L : List ConnType) : Multiset ConnType) =
        qSeries t * pSeries (L : Multiset ConnType) := by
      simp [pSeries]
    rw [hmul, MvPowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (coeff_qSeries_nonneg t p.1) (ih p.2)

lemma coeff_pSeries_pos_iff (L : List ConnType) (e : PairColor →₀ ℕ) :
    0 < MvPowerSeries.coeff e (pSeries (L : Multiset ConnType)) ↔ IsConnDecomp L e := by
  induction L generalizing e with
  | nil =>
    have h1 : pSeries (([] : List ConnType) : Multiset ConnType) = 1 := by simp [pSeries]
    rw [h1, MvPowerSeries.coeff_one]
    constructor
    · intro hpos
      have he0 : e = 0 := by by_contra hne; simp [hne] at hpos
      exact ⟨fun i => Fin.elim0 i, by simp [he0], fun i => Fin.elim0 i⟩
    · rintro ⟨a, hsum, _⟩
      have he0 : e = 0 := by simpa using hsum.symm
      simp [he0]
  | cons t L ih =>
    have hmul : pSeries ((t :: L : List ConnType) : Multiset ConnType) =
        qSeries t * pSeries (L : Multiset ConnType) := by
      simp [pSeries]
    rw [hmul, MvPowerSeries.coeff_mul]
    have hnonneg : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal e,
        0 ≤ MvPowerSeries.coeff x.1 (qSeries t) *
          MvPowerSeries.coeff x.2 (pSeries (L : Multiset ConnType)) :=
      fun x _ => mul_nonneg (coeff_qSeries_nonneg t x.1) (coeff_pSeries_nonneg L x.2)
    constructor
    · intro hpos
      have hex : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal e,
          0 < MvPowerSeries.coeff x.1 (qSeries t) *
            MvPowerSeries.coeff x.2 (pSeries (L : Multiset ConnType)) := by
        by_contra hall
        push Not at hall
        have hle : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
            MvPowerSeries.coeff x.1 (qSeries t) *
              MvPowerSeries.coeff x.2 (pSeries (L : Multiset ConnType)) ≤ 0 :=
          Finset.sum_nonpos hall
        omega
      obtain ⟨⟨e₁, e₂⟩, hmem, hterm⟩ := hex
      have he12 : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      have hqpos : 0 < MvPowerSeries.coeff e₁ (qSeries t) := by
        by_contra hle
        have hq0 : MvPowerSeries.coeff e₁ (qSeries t) = 0 :=
          le_antisymm (not_lt.mp hle) (coeff_qSeries_nonneg t e₁)
        rw [hq0, zero_mul] at hterm; omega
      have hppos : 0 < MvPowerSeries.coeff e₂ (pSeries (L : Multiset ConnType)) := by
        by_contra hle
        have hp0 : MvPowerSeries.coeff e₂ (pSeries (L : Multiset ConnType)) = 0 :=
          le_antisymm (not_lt.mp hle) (coeff_pSeries_nonneg L e₂)
        rw [hp0, mul_zero] at hterm; omega
      obtain ⟨hc₁, ht₁⟩ := (coeff_qSeries_pos_iff t e₁).mp hqpos
      obtain ⟨a, ha_sum, ha_type⟩ := (ih e₂).mp hppos
      refine ⟨Fin.cons e₁ a, ?_, ?_⟩
      · change ∑ i : Fin (L.length + 1), Fin.cons e₁ a i = e
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [ha_sum, he12]
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hc₁, ht₁⟩
        · intro j; exact ha_type j
    · rintro ⟨a, ha_sum, ha_type⟩
      let e₁ := a 0
      let e₂ := ∑ j : Fin L.length, a j.succ
      have he12 : e₁ + e₂ = e := by
        rw [← ha_sum]
        exact (Fin.sum_univ_succ a).symm
      have hmem : (e₁, e₂) ∈ Finset.HasAntidiagonal.antidiagonal e :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr he12
      have hqpos : 0 < MvPowerSeries.coeff e₁ (qSeries t) :=
        (coeff_qSeries_pos_iff t e₁).mpr (ha_type 0)
      have hppos : 0 < MvPowerSeries.coeff e₂ (pSeries (L : Multiset ConnType)) :=
        (ih e₂).mpr ⟨fun j => a j.succ, rfl, fun j => ha_type j.succ⟩
      have hterm : 0 < MvPowerSeries.coeff e₁ (qSeries t) *
          MvPowerSeries.coeff e₂ (pSeries (L : Multiset ConnType)) := mul_pos hqpos hppos
      exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hmem)

def blockSwap (B off : ℕ) (h : B ≤ off) : Equiv.Perm ℕ where
  toFun x := if x < B then x + off else if off ≤ x ∧ x < off + B then x - off else x
  invFun x := if x < B then x + off else if off ≤ x ∧ x < off + B then x - off else x
  left_inv x := by dsimp only; split_ifs <;> omega
  right_inv x := by dsimp only; split_ifs <;> omega

lemma blockSwap_apply_lt {B off : ℕ} (h : B ≤ off) {x : ℕ} (hx : x < B) :
    blockSwap B off h x = x + off := by
  simp [blockSwap, hx]

lemma support_finset_sum_subset {ι : Type*} (s : Finset ι) (f : ι → PairColor →₀ ℕ) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  intro c hc
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hc
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩

lemma support_le_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PairColor →₀ ℕ) {i : ι} (hi : i ∈ s) :
    (f i).support ⊆ (∑ j ∈ s, f j).support := by
  intro c hc
  rw [Finsupp.mem_support_iff] at hc ⊢
  rw [Finsupp.finsetSum_apply]
  have hle : f i c ≤ ∑ j ∈ s, f j c :=
    Finset.single_le_sum (f := fun j => f j c) (fun _ _ => Nat.zero_le _) hi
  omega

lemma pSeries_linearIndependent (F : Finset (Multiset ConnType)) (c : Multiset ConnType → ℤ)
    (hsum : ∑ M ∈ F, c M • pSeries M = 0) : ∀ M ∈ F, c M = 0 := by
  by_contra hne
  push Not at hne
  let F' := F.filter (fun M => c M ≠ 0)
  have hF'ne : F'.Nonempty := by
    obtain ⟨M, hMF, hcM⟩ := hne
    exact ⟨M, Finset.mem_filter.mpr ⟨hMF, hcM⟩⟩
  obtain ⟨M, hMF', hMmax⟩ := Finset.exists_max_image F' Multiset.card hF'ne
  have hMF : M ∈ F := (Finset.mem_filter.mp hMF').1
  have hcM : c M ≠ 0 := (Finset.mem_filter.mp hMF').2
  -- Build a representative e* of M with pairwise disjoint vertex blocks
  let L : List ConnType := M.toList
  have hL : (L : Multiset ConnType) = M := Multiset.coe_toList M
  let k : ℕ := L.length
  have hrep : ∀ i : Fin k, ∃ e : PairColor →₀ ℕ, ∃ h : IsConnWeight e, (⟦⟨e, h⟩⟧ : ConnType) = L[i] := by
    intro i
    obtain ⟨⟨e, h⟩, he⟩ := Quotient.exists_rep L[i]
    exact ⟨e, h, he⟩
  choose r hr_conn hr_eq using hrep
  let B : ℕ := 1 + (Finset.univ.biUnion (fun i : Fin k => verts (r i))).sup id
  have hB_gt : ∀ (i : Fin k) (x : ℕ), x ∈ verts (r i) → x < B := by
    intro i x hx
    have hmem : x ∈ Finset.univ.biUnion (fun i : Fin k => verts (r i)) :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    have hle : x ≤ (Finset.univ.biUnion (fun i : Fin k => verts (r i))).sup id :=
      Finset.le_sup (f := id) hmem
    omega
  let σ : Fin k → Equiv.Perm ℕ := fun i =>
    blockSwap B ((i.val + 1) * B) (by nlinarith)
  let eBlock : Fin k → (PairColor →₀ ℕ) := fun i => mapWeight (σ i) (r i)
  have heBlock_conn : ∀ i : Fin k, IsConnWeight (eBlock i) :=
    fun i => isConnWeight_mapWeight (hr_conn i)
  have heBlock_eq : ∀ i : Fin k, (⟦⟨eBlock i, heBlock_conn i⟩⟧ : ConnType) = L[i] := by
    intro i
    rw [← hr_eq i]
    exact Quotient.sound ⟨(σ i)⁻¹, by simp [eBlock, ← mapWeight_mul, mapWeight_one]⟩
  have heBlock_range : ∀ (i : Fin k) (x : ℕ), x ∈ verts (eBlock i) →
      (i.val + 1) * B ≤ x ∧ x < (i.val + 2) * B := by
    intro i x hx
    rw [verts_mapWeight, Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyB : y < B := hB_gt i y hy
    have hσy : σ i y = y + (i.val + 1) * B := blockSwap_apply_lt _ hyB
    simp only [Equiv.coe_toEmbedding]
    rw [hσy]
    constructor <;> nlinarith
  have heBlock_disj : ∀ i j : Fin k, i ≠ j → Disjoint (verts (eBlock i)) (verts (eBlock j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi := heBlock_range i x hxi
    have hj := heBlock_range j x hxj
    have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (i.val + 2) * B ≤ (j.val + 1) * B := Nat.mul_le_mul_right B (by omega)
      omega
    · have : (j.val + 2) * B ≤ (i.val + 1) * B := Nat.mul_le_mul_right B (by omega)
      omega
  let eStar : PairColor →₀ ℕ := ∑ i : Fin k, eBlock i
  -- Key claim: any IsConnDecomp L' eStar with L'.length ≤ k has (L' : Multiset ConnType) = M
  have hdecomp : ∀ (L' : List ConnType), L'.length ≤ k → IsConnDecomp L' eStar →
      (L' : Multiset ConnType) = M := by
    intro L' hlen ⟨a, ha_sum, ha_type⟩
    -- Every vertex of a j belongs to some unique block i
    have hva_sub : ∀ j : Fin L'.length, ∃ i : Fin k, verts (a j) ⊆ verts (eBlock i) := by
      intro j
      obtain ⟨ha_conn, _⟩ := ha_type j
      have hne_supp : (a j).support.Nonempty := Finsupp.support_nonempty_iff.mpr ha_conn.1
      obtain ⟨c₀, hc₀⟩ := hne_supp
      have hc₀_ne : c₀.val.Nonempty := Finset.card_pos.mp (by omega : 0 < c₀.val.card)
      obtain ⟨x₀, hx₀c⟩ := hc₀_ne
      have hx₀ : x₀ ∈ verts (a j) := Finset.mem_biUnion.mpr ⟨c₀, hc₀, hx₀c⟩
      have hc₀_star : c₀ ∈ eStar.support := by
        rw [← ha_sum]
        exact support_le_finset_sum Finset.univ a (Finset.mem_univ j) hc₀
      have hc₀_blk := support_finset_sum_subset Finset.univ eBlock hc₀_star
      rw [Finset.mem_biUnion] at hc₀_blk
      obtain ⟨i, _, hc₀_i⟩ := hc₀_blk
      refine ⟨i, ?_⟩
      intro y hy
      obtain ⟨w⟩ := ha_conn.2 ⟨x₀, hx₀⟩ ⟨y, hy⟩
      -- Walk induction: every step stays inside verts (eBlock i)
      have hx₀_i : x₀ ∈ verts (eBlock i) := Finset.mem_biUnion.mpr ⟨c₀, hc₀_i, hx₀c⟩
      have hwalk : ∀ {u v : {z : ℕ // z ∈ verts (a j)}},
          (weightGraph (a j)).Walk u v → u.val ∈ verts (eBlock i) → v.val ∈ verts (eBlock i) := by
        intro u v p
        induction p with
        | nil => exact id
        | @cons u₁ u₂ u₃ hadj _ ih =>
          intro hu₁
          apply ih
          obtain ⟨_, c, hc_aj, hu₁c, hu₂c⟩ := hadj
          have hc_star : c ∈ eStar.support := by
            rw [← ha_sum]
            exact support_le_finset_sum Finset.univ a (Finset.mem_univ j) hc_aj
          obtain ⟨i', _, hc_i'⟩ := Finset.mem_biUnion.mp (support_finset_sum_subset Finset.univ eBlock hc_star)
          have hu₁_i' : u₁.val ∈ verts (eBlock i') := Finset.mem_biUnion.mpr ⟨c, hc_i', hu₁c⟩
          have hii' : i = i' := by
            by_contra hne_i
            exact Finset.disjoint_left.mp (heBlock_disj i i' hne_i) hu₁ hu₁_i'
          subst hii'
          exact Finset.mem_biUnion.mpr ⟨c, hc_i', hu₂c⟩
      exact hwalk w hx₀_i
    choose idx hidx using hva_sub
    have hidx_surj : Function.Surjective idx := by
      intro i
      obtain ⟨c, hc_i⟩ := Finsupp.support_nonempty_iff.mpr (heBlock_conn i).1
      have hc_star : c ∈ eStar.support :=
        support_le_finset_sum Finset.univ eBlock (Finset.mem_univ i) hc_i
      rw [← ha_sum] at hc_star
      obtain ⟨j, _, hc_aj⟩ := Finset.mem_biUnion.mp (support_finset_sum_subset Finset.univ a hc_star)
      obtain ⟨x, hxc⟩ := Finset.card_pos.mp (by omega : 0 < c.val.card)
      have hx_i : x ∈ verts (eBlock i) := Finset.mem_biUnion.mpr ⟨c, hc_i, hxc⟩
      have hx_j : x ∈ verts (eBlock (idx j)) := hidx j (Finset.mem_biUnion.mpr ⟨c, hc_aj, hxc⟩)
      refine ⟨j, ?_⟩
      by_contra hne_i
      exact Finset.disjoint_left.mp (heBlock_disj (idx j) i hne_i) hx_j hx_i
    have hcard_ge : k ≤ L'.length := by
      have := Fintype.card_le_of_surjective idx hidx_surj
      simpa using this
    have hlen_eq : L'.length = k := le_antisymm hlen hcard_ge
    have hidx_bij : Function.Bijective idx := by
      refine ⟨?_, hidx_surj⟩
      have hcard : Fintype.card (Fin L'.length) = Fintype.card (Fin k) := by simp [hlen_eq]
      exact (Fintype.bijective_iff_surjective_and_card idx).mpr ⟨hidx_surj, hcard⟩ |>.1
    let eIdx : Fin L'.length ≃ Fin k := Equiv.ofBijective idx hidx_bij
    -- Now show a j = eBlock (idx j) for all j
    have ha_eq_block : ∀ j : Fin L'.length, a j = eBlock (idx j) := by
      intro j
      ext c
      by_cases hc : c.val ⊆ verts (eBlock (idx j))
      · have hsum_a : ∑ j' : Fin L'.length, a j' c = a j c := by
          refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
          intro j' _ hj'
          by_contra hne0
          have hc_aj' : c ∈ (a j').support := Finsupp.mem_support_iff.mpr hne0
          obtain ⟨x, hxc⟩ := Finset.card_pos.mp (by omega : 0 < c.val.card)
          have hx1 : x ∈ verts (eBlock (idx j)) := hc hxc
          have hx2 : x ∈ verts (eBlock (idx j')) := hidx j' (Finset.mem_biUnion.mpr ⟨c, hc_aj', hxc⟩)
          exact Finset.disjoint_left.mp (heBlock_disj (idx j) (idx j') (fun h => hj' (eIdx.injective h.symm))) hx1 hx2
        have hsum_e : ∑ i : Fin k, eBlock i c = eBlock (idx j) c := by
          refine Finset.sum_eq_single (idx j) ?_ (fun h => absurd (Finset.mem_univ _) h)
          intro i _ hi
          by_contra hne0
          have hc_i : c ∈ (eBlock i).support := Finsupp.mem_support_iff.mpr hne0
          obtain ⟨x, hxc⟩ := Finset.card_pos.mp (by omega : 0 < c.val.card)
          have hx1 : x ∈ verts (eBlock (idx j)) := hc hxc
          have hx2 : x ∈ verts (eBlock i) := Finset.mem_biUnion.mpr ⟨c, hc_i, hxc⟩
          exact Finset.disjoint_left.mp (heBlock_disj (idx j) i hi.symm) hx1 hx2
        have hce : (∑ j' : Fin L'.length, a j') c = (∑ i : Fin k, eBlock i) c := congrArg (fun f => f c) ha_sum
        rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, hsum_a, hsum_e] at hce
        exact hce
      · have haj0 : a j c = 0 := by
          by_contra hne0
          apply hc
          intro x hxc
          exact hidx j (Finset.mem_biUnion.mpr ⟨c, Finsupp.mem_support_iff.mpr hne0, hxc⟩)
        have hej0 : eBlock (idx j) c = 0 := by
          by_contra hne0
          apply hc
          intro x hxc
          exact Finset.mem_biUnion.mpr ⟨c, Finsupp.mem_support_iff.mpr hne0, hxc⟩
        rw [haj0, hej0]
    -- Therefore L' and L have the same multiset of elements
    rw [← hL]
    have hmatch : ∀ j : Fin L'.length, L'[j] = L[eIdx j] := by
      intro j
      obtain ⟨hcj, htj⟩ := ha_type j
      change L'[j] = L[idx j]
      rw [← htj, ← heBlock_eq (idx j)]
      congr 1
      exact Subtype.ext (ha_eq_block j)
    have hcount : ∀ (l : List ConnType) (t : ConnType),
        Multiset.count t (l : Multiset ConnType) =
          (Finset.univ.filter (fun i : Fin l.length => l[i] = t)).card := by
      intro l t
      rw [Multiset.coe_count]
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.count_cons, ih]
        have hbij : (Finset.univ.filter (fun i : Fin (a :: l).length => (a :: l)[i] = t)).card =
            (Finset.univ.filter (fun i : Fin l.length => l[i] = t)).card + if a == t then 1 else 0 := by
          have hsplit : Finset.univ.filter (fun i : Fin (l.length + 1) => (a :: l)[i] = t) =
              (if a = t then {0} else ∅) ∪
              (Finset.univ.filter (fun i : Fin l.length => l[i] = t)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext i
            refine Fin.cases ?_ ?_ i
            · split_ifs with h <;> simp [h]
            · intro j; split_ifs with h <;> simp [h]
          change (Finset.univ.filter (fun i : Fin (l.length + 1) => (a :: l)[i] = t)).card = _
          rw [hsplit, Finset.card_union_of_disjoint]
          · rw [Finset.card_map]
            split_ifs <;> simp_all [add_comm]
          · rw [Finset.disjoint_left]
            intro i hi₁ hi₂
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hi₂
            obtain ⟨j, _, rfl⟩ := hi₂
            split_ifs at hi₁
            · exact Fin.succ_ne_zero j (Finset.mem_singleton.mp hi₁)
            · exact Finset.notMem_empty _ hi₁
        exact hbij.symm
    ext t
    rw [hcount L' t, hcount L t]
    refine Finset.card_bij (fun j _ => eIdx j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← hmatch j, hj]
    · intro j₁ _ j₂ _ h; exact eIdx.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨eIdx.symm i, ?_, eIdx.apply_symm_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmatch (eIdx.symm i)]
      simp [hi]
  -- Now evaluate hsum at eStar
  have heval := congrArg (MvPowerSeries.coeff eStar) hsum
  simp only [map_sum, map_zero] at heval
  have hsingle : ∑ N ∈ F, MvPowerSeries.coeff eStar (c N • pSeries N) =
      c M * MvPowerSeries.coeff eStar (pSeries M) := by
    rw [Finset.sum_eq_single M]
    · rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    · intro N hNF hNM
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
      by_cases hcN : c N = 0
      · simp [hcN]
      · have hNF' : N ∈ F' := Finset.mem_filter.mpr ⟨hNF, hcN⟩
        have hle : N.card ≤ M.card := hMmax N hNF'
        have hp0 : MvPowerSeries.coeff eStar (pSeries N) = 0 := by
          let LN := N.toList
          have hLN : (LN : Multiset ConnType) = N := Multiset.coe_toList N
          rw [← hLN]
          have hnn := coeff_pSeries_nonneg LN eStar
          by_contra hne0
          have hpos : 0 < MvPowerSeries.coeff eStar (pSeries (LN : Multiset ConnType)) :=
            lt_of_le_of_ne hnn (Ne.symm hne0)
          have hd := (coeff_pSeries_pos_iff LN eStar).mp hpos
          have hlenN : LN.length ≤ k := by
            have : LN.length = N.card := Multiset.length_toList N
            have : k = M.card := Multiset.length_toList M
            omega
          exact hNM (hLN ▸ hdecomp LN hlenN hd)
        simp [hp0]
    · intro h; exact absurd hMF h
  rw [hsingle] at heval
  have hposM : 0 < MvPowerSeries.coeff eStar (pSeries M) := by
    rw [← hL, coeff_pSeries_pos_iff]
    exact ⟨eBlock, rfl, fun i => ⟨heBlock_conn i, heBlock_eq i⟩⟩
  have hne0 : MvPowerSeries.coeff eStar (pSeries M) ≠ 0 := ne_of_gt hposM
  exact hcM ((mul_eq_zero.mp heval).resolve_right hne0)

/-! #### Component factorization of `admSeries` and admissibility invariance -/

lemma finite_fn_fiber_gen {V : Type*} [Fintype V] (e : PairColor →₀ ℕ) :
    {f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e}.Finite := by
  let S : Set (V → PairColor) := Set.pi Set.univ (fun _ => (e.support : Set PairColor))
  have hSfin : S.Finite := Set.Finite.pi (fun _ => Finset.finite_toSet _)
  refine hSfin.subset ?_
  intro f hf v _
  rw [Finset.mem_coe, Finsupp.mem_support_iff, ← hf, Finsupp.finsetSum_apply]
  have hpos : 0 < ∑ u : V, (Finsupp.single (f u) (1 : ℕ)) (f v) := by
    have hle : (Finsupp.single (f v) (1 : ℕ)) (f v) ≤
        ∑ u : V, (Finsupp.single (f u) (1 : ℕ)) (f v) :=
      Finset.single_le_sum (f := fun u => (Finsupp.single (f u) (1 : ℕ)) (f v))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have hone : (Finsupp.single (f v) (1 : ℕ)) (f v) = 1 := Finsupp.single_eq_same
    omega
  omega

lemma admSeries_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    admSeries G = admSeries H := by
  ext x
  change ({f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = x ∧ IsAdm G f}.ncard : ℤ) =
    ({g : W → PairColor | (∑ w : W, Finsupp.single (g w) 1) = x ∧ IsAdm H g}.ncard : ℤ)
  congr 1
  let φ : (V → PairColor) ≃ (W → PairColor) :=
    { toFun := fun f => f ∘ e.symm
      invFun := fun g => g ∘ e
      left_inv := fun f => by ext v; simp
      right_inv := fun g => by ext w; simp }
  refine Set.ncard_congr (fun f _ => φ f) ?_ ?_ ?_
  · rintro f ⟨hf_sum, hf_adm⟩
    refine ⟨?_, ?_⟩
    · rw [← hf_sum]
      exact Fintype.sum_equiv e.symm _ _ (fun w => rfl)
    · intro w₁ w₂ hw
      exact hf_adm (e.symm w₁) (e.symm w₂) (e.symm.map_rel_iff.mpr hw)
  · intro f₁ _ f₂ _ h; exact φ.injective h
  · rintro g ⟨hg_sum, hg_adm⟩
    refine ⟨φ.symm g, ⟨?_, ?_⟩, φ.apply_symm_apply g⟩
    · rw [← hg_sum]
      exact Fintype.sum_equiv e _ _ (fun v => rfl)
    · intro v₁ v₂ hv
      exact hg_adm (e v₁) (e v₂) (e.map_rel_iff.mpr hv)

lemma admSeries_mapWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Equiv.Perm ℕ)
    (e : PairColor →₀ ℕ) :
    admSeries G (mapWeight σ e) = admSeries G e := by
  change ({f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = mapWeight σ e ∧ IsAdm G f}.ncard : ℤ) =
    ({f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e ∧ IsAdm G f}.ncard : ℤ)
  congr 1
  let φ : (V → PairColor) ≃ (V → PairColor) :=
    { toFun := fun f => mapPair σ⁻¹ ∘ f
      invFun := fun f => mapPair σ ∘ f
      left_inv := fun f => funext fun v => (mapPairEquiv σ).apply_symm_apply (f v)
      right_inv := fun f => funext fun v => (mapPairEquiv σ).symm_apply_apply (f v) }
  refine Set.ncard_congr (fun f _ => φ f) ?_ ?_ ?_
  · rintro f ⟨hf_sum, hf_adm⟩
    refine ⟨?_, ?_⟩
    · calc ∑ v : V, Finsupp.single (mapPair σ⁻¹ (f v)) 1
          = mapWeight σ⁻¹ (∑ v : V, Finsupp.single (f v) 1) := by
            rw [mapWeight_sum]; refine Finset.sum_congr rfl fun v _ => (mapWeight_single σ⁻¹ (f v) 1).symm
        _ = mapWeight σ⁻¹ (mapWeight σ e) := by rw [hf_sum]
        _ = e := by rw [← mapWeight_mul, inv_mul_cancel, mapWeight_one]
    · intro u v huv
      change ¬ Disjoint (mapPair σ⁻¹ (f u)).val (mapPair σ⁻¹ (f v)).val
      rw [mapPair_disjoint_iff]
      exact hf_adm u v huv
  · intro f₁ _ f₂ _ h; exact φ.injective h
  · rintro g ⟨hg_sum, hg_adm⟩
    refine ⟨φ.symm g, ⟨?_, ?_⟩, φ.apply_symm_apply g⟩
    · calc ∑ v : V, Finsupp.single (mapPair σ (g v)) 1
          = mapWeight σ (∑ v : V, Finsupp.single (g v) 1) := by
            rw [mapWeight_sum]; refine Finset.sum_congr rfl fun v _ => (mapWeight_single σ (g v) 1).symm
        _ = mapWeight σ e := by rw [hg_sum]
    · intro u v huv
      change ¬ Disjoint (mapPair σ (g u)).val (mapPair σ (g v)).val
      rw [mapPair_disjoint_iff]
      exact hg_adm u v huv

lemma isConnWeight_of_isAdm_connected {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) {f : V → PairColor} (hadm : IsAdm G f) :
    IsConnWeight (∑ v : V, Finsupp.single (f v) 1) := by
  set e := ∑ v : V, Finsupp.single (f v) (1 : ℕ)
  have hf_supp : ∀ v : V, f v ∈ e.support := by
    intro v
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
    have hle : (Finsupp.single (f v) (1 : ℕ)) (f v) ≤
        ∑ u : V, (Finsupp.single (f u) (1 : ℕ)) (f v) :=
      Finset.single_le_sum (f := fun u => (Finsupp.single (f u) (1 : ℕ)) (f v))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have hone : (Finsupp.single (f v) (1 : ℕ)) (f v) = 1 := Finsupp.single_eq_same
    omega
  refine ⟨?_, ?_⟩
  · intro h0
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have := hf_supp v₀
    rw [h0] at this
    simp at this
  · have hne : Nonempty {x : ℕ // x ∈ verts e} := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hcard2 : (f v₀).val.card = 2 := (f v₀).property
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (f v₀).val.card)
      exact ⟨⟨x₀, Finset.mem_biUnion.mpr ⟨f v₀, hf_supp v₀, hx₀⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx_ex : ∃ u : V, x.val ∈ (f u).val := by
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp x.property
      have hc' := support_finset_sum_subset Finset.univ (fun v : V => Finsupp.single (f v) 1) hc
      obtain ⟨u, _, hcu⟩ := Finset.mem_biUnion.mp hc'
      have hce : c = f u := Finset.mem_singleton.mp (Finsupp.support_single_subset hcu)
      exact ⟨u, hce ▸ hxc⟩
    have hy_ex : ∃ v : V, y.val ∈ (f v).val := by
      obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp y.property
      have hc' := support_finset_sum_subset Finset.univ (fun v : V => Finsupp.single (f v) 1) hc
      obtain ⟨v, _, hcv⟩ := Finset.mem_biUnion.mp hc'
      have hce : c = f v := Finset.mem_singleton.mp (Finsupp.support_single_subset hcv)
      exact ⟨v, hce ▸ hyc⟩
    obtain ⟨u, hxu⟩ := hx_ex
    obtain ⟨v, hyv⟩ := hy_ex
    obtain ⟨w⟩ := hconn u v
    have hreach_same : ∀ (a : V) (p q : {z : ℕ // z ∈ verts e}),
        p.val ∈ (f a).val → q.val ∈ (f a).val → (weightGraph e).Reachable p q := by
      intro a p q hp hq
      by_cases hpq : p = q
      · subst hpq; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hpq, f a, hf_supp a, hp, hq⟩
    have hwalk : ∀ {a b : V}, G.Walk a b →
        ∀ (p q : {z : ℕ // z ∈ verts e}),
          p.val ∈ (f a).val → q.val ∈ (f b).val → (weightGraph e).Reachable p q := by
      intro a b p_walk
      induction p_walk with
      | nil => exact fun p q hp hq => hreach_same _ p q hp hq
      | @cons a₁ a₂ a₃ hadj _ ih =>
        intro p q hp hq
        have hnd := hadm a₁ a₂ hadj
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨z, hz₁, hz₂⟩ := hnd
        let pz : {w : ℕ // w ∈ verts e} := ⟨z, Finset.mem_biUnion.mpr ⟨f a₁, hf_supp a₁, hz₁⟩⟩
        exact (hreach_same a₁ p pz hp hz₁).trans (ih pz q hz₂ hq)
    exact hwalk w x y hxu hyv

lemma exists_perm_range (s : Finset ℕ) :
    ∃ σ : Equiv.Perm ℕ, ∀ x ∈ s, σ x < s.card := by
  let A := s \ Finset.range s.card
  let B := Finset.range s.card \ s
  have hcard : A.card = B.card := by
    have h1 : A.card + (s ∩ Finset.range s.card).card = s.card :=
      Finset.card_sdiff_add_card_inter s (Finset.range s.card)
    have h2 : B.card + (Finset.range s.card ∩ s).card = (Finset.range s.card).card :=
      Finset.card_sdiff_add_card_inter (Finset.range s.card) s
    rw [Finset.inter_comm] at h2
    rw [Finset.card_range] at h2
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_sdiff.mp hxA).1
  obtain ⟨φ⟩ := Fintype.card_eq.mp (by simp [hcard] : Fintype.card A = Fintype.card B)
  let σ : Equiv.Perm ℕ :=
    { toFun := fun x =>
        if hA : x ∈ A then (φ ⟨x, hA⟩).val
        else if hB : x ∈ B then (φ.symm ⟨x, hB⟩).val
        else x
      invFun := fun x =>
        if hA : x ∈ A then (φ ⟨x, hA⟩).val
        else if hB : x ∈ B then (φ.symm ⟨x, hB⟩).val
        else x
      left_inv := fun x => by
        dsimp only
        by_cases hA : x ∈ A
        · rw [dif_pos hA]
          have hB : (φ ⟨x, hA⟩).val ∈ B := (φ ⟨x, hA⟩).property
          have hnA : (φ ⟨x, hA⟩).val ∉ A := fun h => Finset.disjoint_left.mp hdisj h hB
          rw [dif_neg hnA, dif_pos hB]
          simp
        · rw [dif_neg hA]
          by_cases hB : x ∈ B
          · rw [dif_pos hB]
            have hA' : (φ.symm ⟨x, hB⟩).val ∈ A := (φ.symm ⟨x, hB⟩).property
            rw [dif_pos hA']
            simp
          · rw [dif_neg hB, dif_neg hA, dif_neg hB]
      right_inv := fun x => by
        dsimp only
        by_cases hA : x ∈ A
        · rw [dif_pos hA]
          have hB : (φ ⟨x, hA⟩).val ∈ B := (φ ⟨x, hA⟩).property
          have hnA : (φ ⟨x, hA⟩).val ∉ A := fun h => Finset.disjoint_left.mp hdisj h hB
          rw [dif_neg hnA, dif_pos hB]
          simp
        · rw [dif_neg hA]
          by_cases hB : x ∈ B
          · rw [dif_pos hB]
            have hA' : (φ.symm ⟨x, hB⟩).val ∈ A := (φ.symm ⟨x, hB⟩).property
            rw [dif_pos hA']
            simp
          · rw [dif_neg hB, dif_neg hA, dif_neg hB] }
  refine ⟨σ, ?_⟩
  intro x hxs
  by_cases hlt : x < s.card
  · have hnA : x ∉ A := by simp [A, hlt]
    have hnB : x ∉ B := by simp [B, hxs]
    have hfix : σ x = x := by simp [σ, hnA, hnB]
    rw [hfix]; exact hlt
  · have hA : x ∈ A := Finset.mem_sdiff.mpr ⟨hxs, by simp [hlt]⟩
    have hval : σ x = (φ ⟨x, hA⟩).val := by simp [σ, hA]
    rw [hval]
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp (φ ⟨x, hA⟩).property).1

noncomputable def admCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ConnType) : ℤ :=
  admSeries G (Quotient.out t).val

lemma admSeries_eq_admCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : PairColor →₀ ℕ} (h : IsConnWeight e) :
    admSeries G e = admCoeff G (⟦⟨e, h⟩⟧ : ConnType) := by
  unfold admCoeff
  have hrel : connSetoid.r (Quotient.out (⟦⟨e, h⟩⟧ : ConnType)) ⟨e, h⟩ :=
    Quotient.exact (Quotient.out_eq (⟦⟨e, h⟩⟧ : ConnType))
  obtain ⟨σ, hσ⟩ := hrel
  have hσ' : mapWeight σ (Quotient.out (⟦⟨e, h⟩⟧ : ConnType)).val = e := hσ
  have hmw := admSeries_mapWeight G σ (Quotient.out (⟦⟨e, h⟩⟧ : ConnType)).val
  rw [hσ'] at hmw
  exact hmw

def pairsInRange (m : ℕ) : Finset PairColor :=
  ((Finset.range m).powersetCard 2).attach.image
    (fun s => ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩)

lemma mem_pairsInRange_iff {m : ℕ} {c : PairColor} :
    c ∈ pairsInRange m ↔ ∀ x ∈ c.val, x < m := by
  simp only [pairsInRange, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨s, hs, hsc⟩ x hxc
    have hs' := (Finset.mem_powersetCard.mp hs).1
    have : c.val = s := congrArg Subtype.val hsc.symm
    rw [this] at hxc
    exact Finset.mem_range.mp (hs' hxc)
  · intro h
    refine ⟨c.val, Finset.mem_powersetCard.mpr ⟨?_, c.property⟩, by ext; rfl⟩
    intro x hxc
    exact Finset.mem_range.mpr (h x hxc)

lemma admSeries_connected_eq_sum_qSeries {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ T : Finset ConnType,
      admSeries G = ∑ t ∈ T, admCoeff G t • qSeries t := by
  let P := pairsInRange (2 * Fintype.card V)
  let goodF : Finset (V → P) :=
    Finset.univ.filter (fun f : V → P => IsAdm G (fun v => (f v).val))
  let T : Finset ConnType :=
    goodF.attach.image fun (f : {g : V → P // g ∈ goodF}) =>
      let hfadm : IsAdm G (fun v => (f.val v).val) := (Finset.mem_filter.mp f.property).2
      (⟦⟨∑ v : V, Finsupp.single (f.val v).val 1,
        isConnWeight_of_isAdm_connected hconn hfadm⟩⟧ : ConnType)
  refine ⟨T, ?_⟩
  ext e
  simp only [map_sum]
  change admSeries G e = ∑ t ∈ T, MvPowerSeries.coeff e (admCoeff G t • qSeries t)
  simp_rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  by_cases hconn_e : IsConnWeight e
  · let t₀ : ConnType := ⟦⟨e, hconn_e⟩⟧
    have hsum_single : ∑ t ∈ T, admCoeff G t * MvPowerSeries.coeff e (qSeries t) =
        if t₀ ∈ T then admCoeff G t₀ else 0 := by
      by_cases ht₀ : t₀ ∈ T
      · rw [if_pos ht₀, Finset.sum_eq_single t₀]
        · change admCoeff G t₀ * qSeries t₀ e = admCoeff G t₀
          simp [qSeries, hconn_e, t₀]
        · intro t _ hne
          change admCoeff G t * qSeries t e = 0
          simp [qSeries, hconn_e, t₀, Ne.symm hne]
        · intro h; exact absurd ht₀ h
      · rw [if_neg ht₀]
        refine Finset.sum_eq_zero fun t ht => ?_
        change admCoeff G t * qSeries t e = 0
        have hne : t₀ ≠ t := fun h => ht₀ (h ▸ ht)
        simp [qSeries, hconn_e, t₀, hne]
    rw [hsum_single]
    by_cases ht₀ : t₀ ∈ T
    · rw [if_pos ht₀]
      exact admSeries_eq_admCoeff G hconn_e
    · rw [if_neg ht₀]
      by_contra hne0
      have hcard_pos : 0 < {f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e ∧ IsAdm G f}.ncard := by
        change ({f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e ∧ IsAdm G f}.ncard : ℤ) ≠ 0 at hne0
        omega
      obtain ⟨f, hf_sum, hf_adm⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hcard_pos)
      have hverts_le : (verts e).card ≤ 2 * Fintype.card V := by
        have hsub : verts e ⊆ Finset.univ.biUnion (fun v : V => (f v).val) := by
          intro x hx
          obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
          rw [← hf_sum] at hc
          obtain ⟨v, _, hcv⟩ := Finset.mem_biUnion.mp
            (support_finset_sum_subset Finset.univ (fun v : V => Finsupp.single (f v) 1) hc)
          have hce : c = f v := Finset.mem_singleton.mp (Finsupp.support_single_subset hcv)
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hce ▸ hxc⟩
        calc (verts e).card
            ≤ (Finset.univ.biUnion (fun v : V => (f v).val)).card := Finset.card_le_card hsub
          _ ≤ ∑ v : V, (f v).val.card := Finset.card_biUnion_le
          _ = ∑ _v : V, 2 := Finset.sum_congr rfl fun v _ => (f v).property
          _ = 2 * Fintype.card V := by simp [mul_comm]
      obtain ⟨σ, hσ⟩ := exists_perm_range (verts e)
      have hfσ_mem : ∀ v : V, mapPair σ (f v) ∈ P := by
        intro v
        rw [mem_pairsInRange_iff]
        intro y hy
        obtain ⟨x, hxv, rfl⟩ := Finset.mem_map.mp hy
        have hx_verts : x ∈ verts e := by
          refine Finset.mem_biUnion.mpr ⟨f v, ?_, hxv⟩
          rw [← hf_sum]
          exact support_le_finset_sum Finset.univ (fun u : V => Finsupp.single (f u) 1)
            (Finset.mem_univ v) (by simp)
        exact lt_of_lt_of_le (hσ x hx_verts) hverts_le
      let g : V → P := fun v => ⟨mapPair σ (f v), hfσ_mem v⟩
      have hg_good : g ∈ goodF := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
        intro u v huv
        change ¬ Disjoint (mapPair σ (f u)).val (mapPair σ (f v)).val
        rw [mapPair_disjoint_iff]
        exact hf_adm u v huv
      apply ht₀
      refine Finset.mem_image.mpr ⟨⟨g, hg_good⟩, Finset.mem_attach goodF ⟨g, hg_good⟩, ?_⟩
      apply Quotient.sound
      refine ⟨σ⁻¹, ?_⟩
      change mapWeight σ⁻¹ (∑ v : V, Finsupp.single (mapPair σ (f v)) 1) = e
      rw [mapWeight_sum]
      calc ∑ v : V, mapWeight σ⁻¹ (Finsupp.single (mapPair σ (f v)) 1)
          = ∑ v : V, Finsupp.single (f v) 1 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [mapWeight_single, ← mapPair_mul, inv_mul_cancel, mapPair_one]
        _ = e := hf_sum
  · have hq0 : ∀ t ∈ T, MvPowerSeries.coeff e (qSeries t) = 0 := by
      intro t _
      change qSeries t e = 0
      simp [qSeries, hconn_e]
    rw [Finset.sum_eq_zero (fun t ht => by simp [hq0 t ht])]
    by_contra hne0
    have hcard_pos : 0 < {f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e ∧ IsAdm G f}.ncard := by
      change ({f : V → PairColor | (∑ v : V, Finsupp.single (f v) 1) = e ∧ IsAdm G f}.ncard : ℤ) ≠ 0 at hne0
      omega
    obtain ⟨f, hf_sum, hf_adm⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hcard_pos)
    exact hconn_e (hf_sum ▸ isConnWeight_of_isAdm_connected hconn hf_adm)

lemma admSeries_disjoint_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ v, ¬ (P v ∧ Q v))
    (hno_edge : ∀ u v, P u → Q v → ¬ G.Adj u v) :
    admSeries (G.induce {v : V | P v ∨ Q v}) =
      admSeries (G.induce {v : V | P v}) * admSeries (G.induce {v : V | Q v}) := by
  ext e
  rw [MvPowerSeries.coeff_mul]
  change ({f : {v : V // P v ∨ Q v} → PairColor |
      (∑ v, Finsupp.single (f v) 1) = e ∧ IsAdm (G.induce {v : V | P v ∨ Q v}) f}.ncard : ℤ) =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
      ({f₁ : {v : V // P v} → PairColor |
          (∑ v, Finsupp.single (f₁ v) 1) = x.1 ∧ IsAdm (G.induce {v : V | P v}) f₁}.ncard : ℤ) *
      ({f₂ : {v : V // Q v} → PairColor |
          (∑ v, Finsupp.single (f₂ v) 1) = x.2 ∧ IsAdm (G.induce {v : V | Q v}) f₂}.ncard : ℤ)
  norm_cast
  let eSplit : {v : V // P v ∨ Q v} ≃ {v : V // P v} ⊕ {v : V // Q v} :=
    { toFun := fun v => if hP : P v.val then Sum.inl ⟨v.val, hP⟩ else Sum.inr ⟨v.val, v.property.resolve_left hP⟩
      invFun := fun s => match s with | Sum.inl u => ⟨u.val, Or.inl u.property⟩ | Sum.inr w => ⟨w.val, Or.inr w.property⟩
      left_inv := fun v => by
        dsimp only
        by_cases hP : P v.val
        · simp [hP]
        · simp [hP]
      right_inv := fun s => by
        cases s with
        | inl u => simp [u.property]
        | inr w =>
          have hnP : ¬ P w.val := fun hP => hdisj w.val ⟨hP, w.property⟩
          simp [hnP] }
  let A_LHS := (finite_fn_fiber_gen (V := {v : V // P v ∨ Q v}) e).toFinset.filter
    (fun f => IsAdm (G.induce {v : V | P v ∨ Q v}) f)
  have hLHS : {f : {v : V // P v ∨ Q v} → PairColor |
      (∑ v, Finsupp.single (f v) 1) = e ∧ IsAdm (G.induce {v : V | P v ∨ Q v}) f}.ncard = A_LHS.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext f; simp only [A_LHS, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
  let A_P (e₁ : PairColor →₀ ℕ) := (finite_fn_fiber_gen (V := {v : V // P v}) e₁).toFinset.filter
    (fun f₁ => IsAdm (G.induce {v : V | P v}) f₁)
  let A_Q (e₂ : PairColor →₀ ℕ) := (finite_fn_fiber_gen (V := {v : V // Q v}) e₂).toFinset.filter
    (fun f₂ => IsAdm (G.induce {v : V | Q v}) f₂)
  have hRHS : ∀ x : (PairColor →₀ ℕ) × (PairColor →₀ ℕ),
      {f₁ : {v : V // P v} → PairColor |
          (∑ v, Finsupp.single (f₁ v) 1) = x.1 ∧ IsAdm (G.induce {v : V | P v}) f₁}.ncard *
      {f₂ : {v : V // Q v} → PairColor |
          (∑ v, Finsupp.single (f₂ v) 1) = x.2 ∧ IsAdm (G.induce {v : V | Q v}) f₂}.ncard =
      (A_P x.1 ×ˢ A_Q x.2).card := by
    intro x
    rw [Finset.card_product, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    congr 1
    · congr 1; ext f₁; simp only [A_P, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
    · congr 1; ext f₂; simp only [A_Q, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
  rw [hLHS]
  simp_rw [hRHS]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun f _ => ⟨(∑ u : {v : V // P v}, Finsupp.single (f ⟨u.val, Or.inl u.property⟩) 1,
                  ∑ w : {v : V // Q v}, Finsupp.single (f ⟨w.val, Or.inr w.property⟩) 1),
                 (fun u => f ⟨u.val, Or.inl u.property⟩,
                  fun w => f ⟨w.val, Or.inr w.property⟩)⟩) ?_ ?_ ?_
  · intro f hf
    simp only [A_LHS, Finset.mem_filter, Set.Finite.mem_toFinset] at hf
    obtain ⟨hf_sum, hf_adm⟩ := hf
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      rw [← hf_sum]
      calc (∑ u : {v : V // P v}, Finsupp.single (f ⟨u.val, Or.inl u.property⟩) 1) +
            (∑ w : {v : V // Q v}, Finsupp.single (f ⟨w.val, Or.inr w.property⟩) 1)
          = ∑ s : {v : V // P v} ⊕ {v : V // Q v},
              Finsupp.single (f (eSplit.symm s)) 1 := by
            rw [Fintype.sum_sum_type]; rfl
        _ = ∑ v : {v : V // P v ∨ Q v}, Finsupp.single (f v) 1 := by
            exact Fintype.sum_equiv eSplit.symm _ _ (fun s => rfl)
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [A_P, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨rfl, fun u₁ u₂ hu => hf_adm ⟨u₁.val, Or.inl u₁.property⟩ ⟨u₂.val, Or.inl u₂.property⟩ hu⟩
      · simp only [A_Q, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨rfl, fun w₁ w₂ hw => hf_adm ⟨w₁.val, Or.inr w₁.property⟩ ⟨w₂.val, Or.inr w₂.property⟩ hw⟩
  · intro f₁ _ f₂ _ h
    have hpair : (fun u : {v : V // P v} => f₁ ⟨u.val, Or.inl u.property⟩) =
        (fun u : {v : V // P v} => f₂ ⟨u.val, Or.inl u.property⟩) ∧
        (fun w : {v : V // Q v} => f₁ ⟨w.val, Or.inr w.property⟩) =
        (fun w : {v : V // Q v} => f₂ ⟨w.val, Or.inr w.property⟩) := by
      have := (Sigma.mk.inj_iff.mp h).2
      rw [heq_eq_eq] at this
      exact Prod.mk.inj this
    funext v
    rcases v.property with hP | hQ
    · exact congrFun hpair.1 ⟨v.val, hP⟩
    · exact congrFun hpair.2 ⟨v.val, hQ⟩
  · rintro ⟨⟨e₁, e₂⟩, ⟨f₁, f₂⟩⟩ hmem
    obtain ⟨he12, hprod⟩ := Finset.mem_sigma.mp hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he12
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_product.mp hprod
    simp only [A_P, Finset.mem_filter, Set.Finite.mem_toFinset] at hf₁
    simp only [A_Q, Finset.mem_filter, Set.Finite.mem_toFinset] at hf₂
    have hf₁_sum : (∑ u : {v : V // P v}, Finsupp.single (f₁ u) 1) = e₁ := hf₁.1
    have hf₂_sum : (∑ w : {v : V // Q v}, Finsupp.single (f₂ w) 1) = e₂ := hf₂.1
    let f : {v : V // P v ∨ Q v} → PairColor := fun v =>
      match eSplit v with | Sum.inl u => f₁ u | Sum.inr w => f₂ w
    have hf_inl : ∀ u : {v : V // P v}, f ⟨u.val, Or.inl u.property⟩ = f₁ u := by
      intro u; simp [f, eSplit, u.property]
    have hf_inr : ∀ w : {v : V // Q v}, f ⟨w.val, Or.inr w.property⟩ = f₂ w := by
      intro w
      have hnP : ¬ P w.val := fun hP => hdisj w.val ⟨hP, w.property⟩
      simp [f, eSplit, hnP]
    refine ⟨f, ?_, ?_⟩
    · simp only [A_LHS, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · calc ∑ v : {v : V // P v ∨ Q v}, Finsupp.single (f v) 1
            = ∑ s : {v : V // P v} ⊕ {v : V // Q v}, Finsupp.single (f (eSplit.symm s)) 1 := by
              exact (Fintype.sum_equiv eSplit.symm _ _ (fun s => rfl)).symm
          _ = (∑ u : {v : V // P v}, Finsupp.single (f₁ u) 1) +
              (∑ w : {v : V // Q v}, Finsupp.single (f₂ w) 1) := by
              rw [Fintype.sum_sum_type]
              congr 1
              · exact Finset.sum_congr rfl fun u _ => by rw [← hf_inl u]; rfl
              · exact Finset.sum_congr rfl fun w _ => by rw [← hf_inr w]; rfl
          _ = e₁ + e₂ := by rw [hf₁_sum, hf₂_sum]
          _ = e := he12
      · intro v₁ v₂ hv
        rcases v₁.property with hP₁ | hQ₁ <;> rcases v₂.property with hP₂ | hQ₂
        · have := hf₁.2 ⟨v₁.val, hP₁⟩ ⟨v₂.val, hP₂⟩ hv
          rwa [← hf_inl ⟨v₁.val, hP₁⟩, ← hf_inl ⟨v₂.val, hP₂⟩] at this
        · exact absurd hv (hno_edge v₁.val v₂.val hP₁ hQ₂)
        · exact absurd hv.symm (hno_edge v₂.val v₁.val hP₂ hQ₁)
        · have := hf₂.2 ⟨v₁.val, hQ₁⟩ ⟨v₂.val, hQ₂⟩ hv
          rwa [← hf_inr ⟨v₁.val, hQ₁⟩, ← hf_inr ⟨v₂.val, hQ₂⟩] at this
    · refine Sigma.ext ?_ (heq_of_eq ?_)
      · exact Prod.ext (by simpa [hf_inl] using hf₁_sum) (by simpa [hf_inr] using hf₂_sum)
      · exact Prod.ext (funext hf_inl) (funext hf_inr)

lemma admSeries_eq_prod_components {V : Type*} [Fintype V] (G : SimpleGraph V) :
    admSeries G = ∏ C : G.ConnectedComponent, admSeries (G.induce C.supp) := by
  have hsub : ∀ s : Finset G.ConnectedComponent,
      admSeries (G.induce {v : V | G.connectedComponentMk v ∈ s}) =
        ∏ C ∈ s, admSeries (G.induce C.supp) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      ext e
      rw [MvPowerSeries.coeff_one]
      let EType := ↑{v : V | G.connectedComponentMk v ∈ (∅ : Finset G.ConnectedComponent)}
      have hEmpty : IsEmpty EType := ⟨fun v => Finset.notMem_empty _ v.property⟩
      change ({f : EType → PairColor |
          (∑ v, Finsupp.single (f v) 1) = e ∧
          IsAdm (G.induce {v : V | G.connectedComponentMk v ∈ (∅ : Finset G.ConnectedComponent)}) f}.ncard : ℤ) =
        if e = 0 then 1 else 0
      by_cases he : e = 0
      · subst he
        rw [if_pos rfl]
        have huniv : {f : EType → PairColor |
            (∑ v, Finsupp.single (f v) 1) = 0 ∧
            IsAdm (G.induce {v : V | G.connectedComponentMk v ∈ (∅ : Finset G.ConnectedComponent)}) f} =
            {@isEmptyElim EType hEmpty _} := by
          ext f
          constructor
          · intro _; funext v; exact hEmpty.elim v
          · rintro rfl; exact ⟨by simp, fun u => hEmpty.elim u⟩
        rw [huniv, Set.ncard_singleton]; norm_cast
      · rw [if_neg he]
        have hempty : {f : EType → PairColor |
            (∑ v, Finsupp.single (f v) 1) = e ∧
            IsAdm (G.induce {v : V | G.connectedComponentMk v ∈ (∅ : Finset G.ConnectedComponent)}) f} = ∅ := by
          ext f; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨hsum, _⟩; simp at hsum; exact he hsum.symm
        rw [hempty, Set.ncard_empty]; norm_cast
    | @insert C s hCs ih =>
      rw [Finset.prod_insert hCs, ← ih]
      let iso1 : G.induce {v : V | G.connectedComponentMk v ∈ insert C s} ≃g
          G.induce {v : V | G.connectedComponentMk v = C ∨ G.connectedComponentMk v ∈ s} :=
        { toFun := fun v => ⟨v.val, Finset.mem_insert.mp v.property⟩
          invFun := fun v => ⟨v.val, Finset.mem_insert.mpr v.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      let isoC : G.induce C.supp ≃g G.induce {v : V | G.connectedComponentMk v = C} :=
        { toFun := fun v => ⟨v.val, v.property⟩
          invFun := fun v => ⟨v.val, v.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      rw [admSeries_of_iso iso1, admSeries_of_iso isoC]
      exact admSeries_disjoint_split G
        (fun v => G.connectedComponentMk v = C)
        (fun v => G.connectedComponentMk v ∈ s)
        (fun v ⟨h1, h2⟩ => hCs (h1 ▸ h2))
        (fun u v hu hv huv => hCs (hu ▸ (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm ▸ hv))
  have hall := hsub Finset.univ
  let iso : G ≃g G.induce {v : V | G.connectedComponentMk v ∈ (Finset.univ : Finset G.ConnectedComponent)} :=
    { toFun := fun v => ⟨v, Finset.mem_univ _⟩
      invFun := fun v => v.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [admSeries_of_iso iso, hall]

lemma connected_induce_supp {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have hne : Nonempty C.supp := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun u v => ?_⟩
  have hr : G.Reachable u.val v.val :=
    SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)
  obtain ⟨w⟩ := hr
  have hlift : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      (G.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a₁ a₂ a₃ hadj _ ih =>
      intro ha₁ ha₃
      have ha₂ : a₂ ∈ C.supp := by
        change G.connectedComponentMk a₂ = C
        rw [← ha₁]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
      have hadj' : (G.induce C.supp).Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ := hadj
      exact hadj'.reachable.trans (ih ha₂ ha₃)
  exact hlift w u.property v.property

lemma finset_prod_zsmul {ι : Type*} {R : Type*} [CommRing R] (s : Finset ι)
    (a : ι → ℤ) (b : ι → R) :
    ∏ i ∈ s, (a i • b i) = (∏ i ∈ s, a i) • (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.prod_insert his, ih]
    simp only [zsmul_eq_mul, Int.cast_mul]
    ring

lemma admSeries_eq_sum_pSeries_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (F : Finset (Multiset ConnType)) (c : Multiset ConnType → ℤ),
      admSeries G = ∑ M ∈ F, c M • pSeries M ∧
      ∀ M ∈ F, M.card = Nat.card G.ConnectedComponent := by
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ T : Finset ConnType,
        admSeries (G.induce C.supp) = ∑ t ∈ T, admCoeff (G.induce C.supp) t • qSeries t := by
    intro C
    have : Nonempty C.supp := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      exact ⟨⟨v, hv⟩⟩
    exact admSeries_connected_eq_sum_qSeries (G.induce C.supp) (connected_induce_supp G C)
  choose T hT using hcomp
  rw [admSeries_eq_prod_components G]
  have hprod : ∏ C : G.ConnectedComponent, admSeries (G.induce C.supp) =
      ∏ C : G.ConnectedComponent, ∑ t ∈ T C, admCoeff (G.induce C.supp) t • qSeries t :=
    Finset.prod_congr rfl fun C _ => hT C
  rw [hprod, Finset.prod_univ_sum]
  let piSet : Finset ((C : G.ConnectedComponent) → ConnType) := Fintype.piFinset T
  let toM (g : G.ConnectedComponent → ConnType) : Multiset ConnType := Finset.univ.val.map g
  let F : Finset (Multiset ConnType) := piSet.image toM
  let c (M : Multiset ConnType) : ℤ :=
    ∑ g ∈ piSet.filter (fun g => toM g = M), ∏ C : G.ConnectedComponent, admCoeff (G.induce C.supp) (g C)
  refine ⟨F, c, ?_, ?_⟩
  · have hterm : ∀ g : G.ConnectedComponent → ConnType,
        (∏ C : G.ConnectedComponent, admCoeff (G.induce C.supp) (g C) • qSeries (g C)) =
        (∏ C : G.ConnectedComponent, admCoeff (G.induce C.supp) (g C)) • pSeries (toM g) := by
      intro g
      rw [finset_prod_zsmul]
      congr 1
      change (Finset.univ.val.map (fun C => qSeries (g C))).prod =
        ((Finset.univ.val.map g).map qSeries).prod
      rw [Multiset.map_map]
      rfl
    simp_rw [hterm]
    change ∑ g ∈ piSet, (∏ C : G.ConnectedComponent, admCoeff (G.induce C.supp) (g C)) • pSeries (toM g) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := toM) (t := F) (fun g hg => Finset.mem_image_of_mem toM hg)]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [(Finset.mem_filter.mp hg).2]
  · intro M hMF
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hMF
    simp [toM, Nat.card_eq_fintype_card]

lemma card_components_ge_two_of_ssubset_tree {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {S : Finset (Sym2 (Fin n))} (hS : S ⊂ G.edgeFinset) :
    2 ≤ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).ConnectedComponent := by
  obtain ⟨e, heG, heS⟩ := Finset.exists_of_ssubset hS
  induction e using Sym2.ind with
  | _ u v =>
    let K := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    have hK_le : K ≤ G := by
      intro a b hab
      exact SimpleGraph.mem_edgeFinset.mp (hS.subset hab.1)
    have hnot_reach : ¬ K.Reachable u v := by
      intro hr
      obtain ⟨p, hp⟩ := hr.exists_isPath
      have hpG : (p.mapLe hK_le).IsPath := hp.mapLe hK_le
      have hnot_mem : s(v, u) ∉ (p.mapLe hK_le).edges := by
        intro hmem
        have hmemK : s(v, u) ∈ p.edges := by simpa [SimpleGraph.Walk.edges_map] using hmem
        have hadjK : K.Adj v u := SimpleGraph.Walk.adj_of_mem_edges p hmemK
        exact heS (Sym2.eq_swap ▸ hadjK.1)
      have hcyc : (SimpleGraph.Walk.cons huv.symm (p.mapLe hK_le)).IsCycle :=
        ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hnot_mem, hpG.edges_nodup⟩⟩,
          fun h => by cases h⟩,
         by simpa [SimpleGraph.Walk.support_cons] using hpG.support_nodup⟩
      exact hG.isAcyclic _ hcyc
    have hne : K.connectedComponentMk u ≠ K.connectedComponentMk v :=
      fun h => hnot_reach (SimpleGraph.ConnectedComponent.exact h)
    rw [Nat.card_eq_fintype_card]
    have h2 : ({K.connectedComponentMk u, K.connectedComponentMk v} : Finset K.ConnectedComponent).card ≤
        Fintype.card K.ConnectedComponent := Finset.card_le_univ _
    rw [Finset.card_pair hne] at h2
    exact h2

lemma admSeries_eq_of_kneserChromatic_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hH : H.IsTree) (hEq : kneserChromatic G = kneserChromatic H) :
    admSeries G = admSeries H := by
  by_cases hn : n = 0
  · subst hn
    have hGH : G = H := by ext u; exact Fin.elim0 u
    rw [hGH]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- Compare the inclusion-exclusion expansions of kneserChromaticℤ G and H
  have hZ : kneserChromaticℤ G = kneserChromaticℤ H := by
    ext e; change (kneserChromatic G e : ℤ) = (kneserChromatic H e : ℤ); rw [hEq]
  rw [kneserChromaticℤ_eq_altSum G, kneserChromaticℤ_eq_altSum H] at hZ
  -- Expand admSeries G and admSeries H into singletons {t}
  obtain ⟨TG, hTG⟩ := admSeries_connected_eq_sum_qSeries G hG.connected
  obtain ⟨TH, hTH⟩ := admSeries_connected_eq_sum_qSeries H hH.connected
  have hfromG : SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin n))) = G := by
    ext u v; simp
  have hfromH : SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 (Fin n))) = H := by
    ext u v; simp
  -- Split off S = G.edgeFinset and S = H.edgeFinset
  have hG_split : ∑ S ∈ G.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) =
      ((-1 : ℤ) ^ G.edgeFinset.card) • admSeries G +
      ∑ S ∈ G.edgeFinset.powerset.erase G.edgeFinset,
        ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl _)), hfromG]
  have hH_split : ∑ S ∈ H.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) =
      ((-1 : ℤ) ^ H.edgeFinset.card) • admSeries H +
      ∑ S ∈ H.edgeFinset.powerset.erase H.edgeFinset,
        ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl _)), hfromH]
  -- Each proper subset S contributes only pSeries M with M.card ≥ 2
  have hProper : ∀ (K : SimpleGraph (Fin n)), K.IsTree →
      ∃ (F : Finset (Multiset ConnType)) (c : Multiset ConnType → ℤ),
        (∑ S ∈ K.edgeFinset.powerset.erase K.edgeFinset,
          ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))) =
        ∑ M ∈ F, c M • pSeries M ∧ ∀ M ∈ F, 2 ≤ M.card := by
    intro K hK
    choose FS cS hS_eq hS_card using fun S : Finset (Sym2 (Fin n)) =>
      admSeries_eq_sum_pSeries_card (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))
    let P := K.edgeFinset.powerset.erase K.edgeFinset
    let F := P.biUnion FS
    let c (M : Multiset ConnType) : ℤ :=
      ∑ S ∈ P, if M ∈ FS S then (-1 : ℤ) ^ S.card * cS S M else 0
    refine ⟨F, c, ?_, ?_⟩
    · calc ∑ S ∈ P, ((-1 : ℤ) ^ S.card) • admSeries (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))
          = ∑ S ∈ P, ((-1 : ℤ) ^ S.card) • ∑ M ∈ FS S, cS S M • pSeries M := by
            refine Finset.sum_congr rfl fun S _ => by rw [hS_eq S]
        _ = ∑ S ∈ P, ∑ M ∈ F, (if M ∈ FS S then (-1 : ℤ) ^ S.card * cS S M else 0) • pSeries M := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.smul_sum]
            have hsub : FS S ⊆ F := Finset.subset_biUnion_of_mem FS hS
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun M hM => by rw [if_pos hM, mul_smul]
            · intro M _ hM; rw [if_neg hM, zero_smul]
        _ = ∑ M ∈ F, c M • pSeries M := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun M _ => by rw [Finset.sum_smul]
    · intro M hMF
      obtain ⟨S, hSP, hMS⟩ := Finset.mem_biUnion.mp hMF
      rw [hS_card S M hMS]
      have hssub : S ⊂ K.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hSP), Finset.ne_of_mem_erase hSP⟩
      exact card_components_ge_two_of_ssubset_tree hK hssub
  obtain ⟨FG, cG, hFG_eq, hFG_card⟩ := hProper G hG
  obtain ⟨FH, cH, hFH_eq, hFH_card⟩ := hProper H hH
  -- Combine into a single finite linear combination = 0
  let T := TG ∪ TH
  let F1 : Finset (Multiset ConnType) := T.image (fun t => ({t} : Multiset ConnType))
  let Fall : Finset (Multiset ConnType) := F1 ∪ FG ∪ FH
  let coeff1 (M : Multiset ConnType) : ℤ :=
    if h : ∃ t ∈ T, ({t} : Multiset ConnType) = M then
      let t := h.choose
      (-1 : ℤ) ^ G.edgeFinset.card * (if t ∈ TG then admCoeff G t else 0) -
      (-1 : ℤ) ^ H.edgeFinset.card * (if t ∈ TH then admCoeff H t else 0)
    else 0
  let coeff (M : Multiset ConnType) : ℤ :=
    coeff1 M + (if M ∈ FG then cG M else 0) - (if M ∈ FH then cH M else 0)
  have hsingle_p : ∀ t : ConnType, qSeries t = pSeries ({t} : Multiset ConnType) := by
    intro t; simp [pSeries]
  have hG1 : ((-1 : ℤ) ^ G.edgeFinset.card) • admSeries G =
      ∑ M ∈ F1, (if h : ∃ t ∈ T, ({t} : Multiset ConnType) = M then
        (-1 : ℤ) ^ G.edgeFinset.card * (if h.choose ∈ TG then admCoeff G h.choose else 0) else 0) • pSeries M := by
    rw [hTG, Finset.smul_sum]
    calc ∑ t ∈ TG, ((-1 : ℤ) ^ G.edgeFinset.card) • (admCoeff G t • qSeries t)
        = ∑ t ∈ T, ((-1 : ℤ) ^ G.edgeFinset.card * (if t ∈ TG then admCoeff G t else 0)) • pSeries ({t} : Multiset ConnType) := by
          rw [← Finset.sum_subset (Finset.subset_union_left : TG ⊆ T)]
          · refine Finset.sum_congr rfl fun t ht => by rw [if_pos ht, mul_smul, hsingle_p]
          · intro t _ ht; rw [if_neg ht, mul_zero, zero_smul]
      _ = _ := by
          rw [Finset.sum_image (fun a _ b _ h => Multiset.singleton_inj.mp h)]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hex : ∃ t' ∈ T, ({t'} : Multiset ConnType) = {t} := ⟨t, ht, rfl⟩
          rw [dif_pos hex]
          have hch : hex.choose = t := Multiset.singleton_inj.mp hex.choose_spec.2
          rw [hch]
  have hH1 : ((-1 : ℤ) ^ H.edgeFinset.card) • admSeries H =
      ∑ M ∈ F1, (if h : ∃ t ∈ T, ({t} : Multiset ConnType) = M then
        (-1 : ℤ) ^ H.edgeFinset.card * (if h.choose ∈ TH then admCoeff H h.choose else 0) else 0) • pSeries M := by
    rw [hTH, Finset.smul_sum]
    calc ∑ t ∈ TH, ((-1 : ℤ) ^ H.edgeFinset.card) • (admCoeff H t • qSeries t)
        = ∑ t ∈ T, ((-1 : ℤ) ^ H.edgeFinset.card * (if t ∈ TH then admCoeff H t else 0)) • pSeries ({t} : Multiset ConnType) := by
          rw [← Finset.sum_subset (Finset.subset_union_right : TH ⊆ T)]
          · refine Finset.sum_congr rfl fun t ht => by rw [if_pos ht, mul_smul, hsingle_p]
          · intro t _ ht; rw [if_neg ht, mul_zero, zero_smul]
      _ = _ := by
          rw [Finset.sum_image (fun a _ b _ h => Multiset.singleton_inj.mp h)]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hex : ∃ t' ∈ T, ({t'} : Multiset ConnType) = {t} := ⟨t, ht, rfl⟩
          rw [dif_pos hex]
          have hch : hex.choose = t := Multiset.singleton_inj.mp hex.choose_spec.2
          rw [hch]
  have hcomb : ∑ M ∈ Fall, coeff M • pSeries M = 0 := by
    have hdiff : (((-1 : ℤ) ^ G.edgeFinset.card) • admSeries G + ∑ M ∈ FG, cG M • pSeries M) -
        (((-1 : ℤ) ^ H.edgeFinset.card) • admSeries H + ∑ M ∈ FH, cH M • pSeries M) = 0 := by
      rw [← hFG_eq, ← hFH_eq, ← hG_split, ← hH_split, hZ, sub_self]
    rw [← hdiff]
    have h1 : ∑ M ∈ Fall, coeff1 M • pSeries M =
        ((-1 : ℤ) ^ G.edgeFinset.card) • admSeries G - ((-1 : ℤ) ^ H.edgeFinset.card) • admSeries H := by
      rw [hG1, hH1, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left : F1 ⊆ Fall)]
      · refine Finset.sum_congr rfl fun M hM => ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM
        have hex : ∃ t' ∈ T, ({t'} : Multiset ConnType) = {t} := ⟨t, ht, rfl⟩
        simp only [coeff1, dif_pos hex, sub_smul]
      · intro M _ hM
        have hnex : ¬ ∃ t ∈ T, ({t} : Multiset ConnType) = M := by
          rintro ⟨t, ht, rfl⟩; exact hM (Finset.mem_image_of_mem _ ht)
        simp [coeff1, dif_neg hnex]
    have h2 : ∑ M ∈ Fall, (if M ∈ FG then cG M else 0) • pSeries M = ∑ M ∈ FG, cG M • pSeries M := by
      rw [← Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left : FG ⊆ Fall)]
      · refine Finset.sum_congr rfl fun M hM => by rw [if_pos hM]
      · intro M _ hM; rw [if_neg hM, zero_smul]
    have h3 : ∑ M ∈ Fall, (if M ∈ FH then cH M else 0) • pSeries M = ∑ M ∈ FH, cH M • pSeries M := by
      rw [← Finset.sum_subset (Finset.subset_union_right : FH ⊆ Fall)]
      · refine Finset.sum_congr rfl fun M hM => by rw [if_pos hM]
      · intro M _ hM; rw [if_neg hM, zero_smul]
    have hsplit : ∑ M ∈ Fall, coeff M • pSeries M =
        (∑ M ∈ Fall, coeff1 M • pSeries M) +
        (∑ M ∈ Fall, (if M ∈ FG then cG M else 0) • pSeries M) -
        (∑ M ∈ Fall, (if M ∈ FH then cH M else 0) • pSeries M) := by
      simp only [coeff, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]
    abel
  have hall0 := pSeries_linearIndependent Fall coeff hcomb
  -- Now extract that for every t ∈ T, admCoeff G t = admCoeff H t
  have hcards_eq : G.edgeFinset.card = H.edgeFinset.card := by
    have h1 := hG.card_edgeFinset
    have h2 := hH.card_edgeFinset
    omega
  have ht_eq : ∀ t ∈ T, (if t ∈ TG then admCoeff G t else 0) = (if t ∈ TH then admCoeff H t else 0) := by
    intro t ht
    have hmem : ({t} : Multiset ConnType) ∈ Fall :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
    have h0 := hall0 {t} hmem
    have hnFG : ({t} : Multiset ConnType) ∉ FG := fun h => by
      have := hFG_card {t} h; simp at this
    have hnFH : ({t} : Multiset ConnType) ∉ FH := fun h => by
      have := hFH_card {t} h; simp at this
    have hex : ∃ t' ∈ T, ({t'} : Multiset ConnType) = {t} := ⟨t, ht, rfl⟩
    have hch : hex.choose = t := Multiset.singleton_inj.mp hex.choose_spec.2
    simp only [coeff, coeff1, dif_pos hex, hch, if_neg hnFG, if_neg hnFH, add_zero, sub_zero] at h0
    rw [hcards_eq, ← mul_sub] at h0
    have hsign : (-1 : ℤ) ^ H.edgeFinset.card ≠ 0 := by
      rcases neg_one_pow_eq_or ℤ H.edgeFinset.card with h | h <;> simp [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hsign)
  rw [hTG, hTH]
  calc ∑ t ∈ TG, admCoeff G t • qSeries t
      = ∑ t ∈ T, (if t ∈ TG then admCoeff G t else 0) • qSeries t := by
        rw [← Finset.sum_subset (Finset.subset_union_left : TG ⊆ T)]
        · refine Finset.sum_congr rfl fun t ht => by rw [if_pos ht]
        · intro t _ ht; rw [if_neg ht, zero_smul]
    _ = ∑ t ∈ T, (if t ∈ TH then admCoeff H t else 0) • qSeries t :=
        Finset.sum_congr rfl fun t ht => by rw [ht_eq t ht]
    _ = ∑ t ∈ TH, admCoeff H t • qSeries t := by
        rw [← Finset.sum_subset (Finset.subset_union_right : TH ⊆ T)]
        · refine Finset.sum_congr rfl fun t ht => by rw [if_pos ht]
        · intro t _ ht; rw [if_neg ht, zero_smul]

/-! ### Section 3: Rooted vertex sequences, minimum degree sequences, and tree reconstruction -/

def IsRootedOrder {k : ℕ} [NeZero k] (T : SimpleGraph (Fin k)) (a : Fin k ≃ Fin k) : Prop :=
  ∀ i j : Fin k, i ≤ j → T.dist (a 0) (a i) ≤ T.dist (a 0) (a j)

noncomputable def degSeq {k : ℕ} (T : SimpleGraph (Fin k)) (a : Fin k ≃ Fin k) : List ℕ :=
  List.ofFn (fun i : Fin k => T.degree (a i))

lemma degSeq_length {k : ℕ} (T : SimpleGraph (Fin k)) (a : Fin k ≃ Fin k) :
    (degSeq T a).length = k := by
  simp [degSeq]

lemma degSeq_getElem {k : ℕ} (T : SimpleGraph (Fin k)) (a : Fin k ≃ Fin k) (i : ℕ) (hi : i < k) :
    (degSeq T a)[i]'(by rw [degSeq_length]; exact hi) = T.degree (a ⟨i, hi⟩) := by
  simp [degSeq]

lemma exists_rootedOrder {k : ℕ} [NeZero k] (T : SimpleGraph (Fin k)) (hT : T.IsTree) (r : Fin k) :
    ∃ a : Fin k ≃ Fin k, a 0 = r ∧ IsRootedOrder T a := by
  -- Sort Fin k by (T.dist r v) using Tuple.sort
  let f : Fin k → ℕ := fun v => T.dist r v
  let σ : Equiv.Perm (Fin k) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have h0_val : f (σ 0) = 0 := by
    have hle : f (σ 0) ≤ f (σ (σ.symm r)) := hmono (Fin.zero_le _)
    have hr : f (σ (σ.symm r)) = 0 := by simp [f]
    omega
  have hσ0 : σ 0 = r := by
    have hconn := hT.connected r (σ 0)
    exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0_val).resolve_right
      (not_not.mpr hconn)).symm
  refine ⟨σ, hσ0, ?_⟩
  intro i j hij
  rw [hσ0]
  exact hmono hij

noncomputable def rootedOrders {k : ℕ} [NeZero k] (T : SimpleGraph (Fin k)) : Finset (Fin k ≃ Fin k) :=
  Finset.univ.filter (IsRootedOrder T)

lemma rootedOrders_nonempty {k : ℕ} [NeZero k] {T : SimpleGraph (Fin k)} (hT : T.IsTree) :
    (rootedOrders T).Nonempty := by
  obtain ⟨a, _, ha⟩ := exists_rootedOrder T hT 0
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

noncomputable def minDegSeq {k : ℕ} [NeZero k] (T : SimpleGraph (Fin k)) (hT : T.IsTree) : List ℕ :=
  ((rootedOrders T).image (degSeq T)).min' ((rootedOrders_nonempty hT).image _)

lemma minDegSeq_le {k : ℕ} [NeZero k] {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {a : Fin k ≃ Fin k} (ha : IsRootedOrder T a) :
    minDegSeq T hT ≤ degSeq T a :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))

lemma exists_min_rootedOrder {k : ℕ} [NeZero k] {T : SimpleGraph (Fin k)} (hT : T.IsTree) :
    ∃ a : Fin k ≃ Fin k, IsRootedOrder T a ∧ degSeq T a = minDegSeq T hT := by
  have hmem := Finset.min'_mem ((rootedOrders T).image (degSeq T)) ((rootedOrders_nonempty hT).image _)
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨a, (Finset.mem_filter.mp ha).2, heq⟩

lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : H.Reachable (e u) (e v) := by
      obtain ⟨w⟩ := hr; exact ⟨w.map e.toHom⟩
    apply le_antisymm
    · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
      exact (SimpleGraph.dist_le (w.map e.toHom)).trans (by simp [hw])
    · obtain ⟨w, hw⟩ := hr'.exists_walk_length_eq_dist
      have hmap : G.dist u v ≤ (w.map e.symm.toHom).length := by
        simpa using SimpleGraph.dist_le (w.map e.symm.toHom)
      exact hmap.trans (by simp [hw])
  · have hr' : ¬ H.Reachable (e u) (e v) := by
      intro h; obtain ⟨w⟩ := h
      exact hr ⟨by simpa using w.map e.symm.toHom⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr, SimpleGraph.dist_eq_zero_of_not_reachable hr']

lemma minDegSeq_of_iso {k : ℕ} [NeZero k] {G H : SimpleGraph (Fin k)}
    (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) :
    minDegSeq G hG = minDegSeq H hH := by
  have himg : (rootedOrders G).image (degSeq G) = (rootedOrders H).image (degSeq H) := by
    ext l
    simp only [Finset.mem_image, rootedOrders, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a.trans e.toEquiv, ?_, ?_⟩
      · intro i j hij
        change H.dist (e (a 0)) (e (a i)) ≤ H.dist (e (a 0)) (e (a j))
        rw [iso_dist_eq, iso_dist_eq]
        exact ha i j hij
      · simp only [degSeq]
        congr 1; funext i
        exact e.degree_eq (a i)
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.trans e.symm.toEquiv, ?_, ?_⟩
      · intro i j hij
        change G.dist (e.symm (b 0)) (e.symm (b i)) ≤ G.dist (e.symm (b 0)) (e.symm (b j))
        rw [iso_dist_eq, iso_dist_eq]
        exact hb i j hij
      · simp only [degSeq]
        congr 1; funext i
        exact e.symm.degree_eq (b i)
  unfold minDegSeq
  simp_rw [himg]

lemma exists_leaf_of_isTree {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree) (hk : 2 ≤ k) :
    ∃ u : Fin k, T.degree u = 1 := by
  have hsum : ∑ v : Fin k, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = k := by simpa using hT.card_edgeFinset
  have hpos : ∀ v : Fin k, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : Fin k, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv1 := congrArg Fin.val h; dsimp at hv1; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv0 := congrArg Fin.val h; dsimp at hv0; omega⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ =>
      have : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr hadj
      exact Finset.card_pos.mpr ⟨u, this⟩
  by_contra hno
  push Not at hno
  have hge2 : ∀ v : Fin k, 2 ≤ T.degree v := fun v => by have := hpos v; have := hno v; omega
  have hsum_ge : 2 * k ≤ ∑ v : Fin k, T.degree v := by
    calc 2 * k = ∑ _v : Fin k, 2 := by simp [mul_comm]
      _ ≤ ∑ v : Fin k, T.degree v := Finset.sum_le_sum fun v _ => hge2 v
  omega

lemma minDegSeq_head_eq_one {k : ℕ} [NeZero k] {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (hk : 2 ≤ k) :
    (minDegSeq T hT)[0]'(by
      obtain ⟨a, _, ha⟩ := exists_min_rootedOrder hT
      rw [← ha, degSeq_length]; omega) = 1 := by
  obtain ⟨u, hu⟩ := exists_leaf_of_isTree hT hk
  obtain ⟨a, ha0, ha_ord⟩ := exists_rootedOrder T hT u
  obtain ⟨b, hb_ord, hb_eq⟩ := exists_min_rootedOrder hT
  have hle : degSeq T b ≤ degSeq T a := by rw [hb_eq]; exact minDegSeq_le hT ha_ord
  have hb0_le : T.degree (b 0) ≤ T.degree (a 0) := by
    by_contra hgt
    push Not at hgt
    have hlt : degSeq T a < degSeq T b := by
      have ha_cons : degSeq T a = T.degree (a 0) :: (degSeq T a).tail := by
        cases h : degSeq T a with
        | nil => have := congrArg List.length h; simp [degSeq_length] at this; exact absurd this (NeZero.ne k)
        | cons x xs =>
          have hx : x = T.degree (a 0) := by
            have h0 := degSeq_getElem T a 0 (by omega)
            have hfin0 : (⟨0, by omega⟩ : Fin k) = 0 := rfl
            rw [hfin0] at h0
            simpa [h] using h0
          simp [hx]
      have hb_cons : degSeq T b = T.degree (b 0) :: (degSeq T b).tail := by
        cases h : degSeq T b with
        | nil => have := congrArg List.length h; simp [degSeq_length] at this; exact absurd this (NeZero.ne k)
        | cons x xs =>
          have hx : x = T.degree (b 0) := by
            have h0 := degSeq_getElem T b 0 (by omega)
            have hfin0 : (⟨0, by omega⟩ : Fin k) = 0 := rfl
            rw [hfin0] at h0
            simpa [h] using h0
          simp [hx]
      rw [ha_cons, hb_cons]
      exact List.Lex.rel hgt
    exact not_lt_of_ge hle hlt
  have hb0_pos : 1 ≤ T.degree (b 0) := by
    have hne : ∃ w : Fin k, w ≠ b 0 := by
      by_cases hv : (b 0).val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv1 := congrArg Fin.val h; dsimp at hv1; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv0 := congrArg Fin.val h; dsimp at hv0; omega⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := hT.connected (b 0) w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ v _ hadj _ => exact Finset.card_pos.mpr ⟨v, (T.mem_neighborFinset (b 0) v).mpr hadj⟩
  have hb0_eq : T.degree (b 0) = 1 := by rw [ha0, hu] at hb0_le; omega
  have hget := degSeq_getElem T b 0 (by omega)
  have hfin0 : (⟨0, by omega⟩ : Fin k) = 0 := rfl
  rw [hfin0, hb0_eq] at hget
  simpa [hb_eq] using hget

lemma path_length_eq_dist_of_isTree {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {u v : Fin k} (p : T.Path u v) : p.val.length = T.dist u v := by
  obtain ⟨w, hw⟩ := (hT.connected u v).exists_walk_length_eq_dist
  have hsub : Subsingleton (T.Path u v) := hT.isAcyclic.subsingleton_path u v
  have hp : p = ⟨w.bypass, w.bypass_isPath⟩ := Subsingleton.elim p ⟨w.bypass, w.bypass_isPath⟩
  have hle1 : p.val.length ≤ T.dist u v := by
    rw [hp, ← hw]
    exact SimpleGraph.Walk.length_bypass_le_length w
  exact le_antisymm hle1 (SimpleGraph.dist_le p.val)

lemma isPath_concat_of_not_mem {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hvw : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat hvw).IsPath := by
  have hrev : (SimpleGraph.Walk.cons hvw.symm p.reverse).IsPath :=
    SimpleGraph.Walk.IsPath.cons hp.reverse (by simpa using hw)
  have hrev2 := hrev.reverse
  rw [SimpleGraph.Walk.concat_eq_append]
  simpa [SimpleGraph.Walk.reverse_cons] using hrev2

lemma walk_exists_penultimate {V : Type*} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (w : G.Walk x y) :
    ∃ u : V, G.Adj u y ∧ ∃ r : G.Walk x u, r.length + 1 = w.length := by
  cases h : w.reverse with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj rest =>
    refine ⟨u, hadj.symm, rest.reverse, ?_⟩
    have hlen := congrArg SimpleGraph.Walk.length h
    simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen ⊢
    omega

lemma dist_adj_ne_of_isTree {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (r u v : Fin k) (huv : T.Adj u v) :
    T.dist r u + 1 = T.dist r v ∨ T.dist r v + 1 = T.dist r u := by
  obtain ⟨pu, hpu⟩ := (hT.connected r u).exists_isPath
  obtain ⟨pv, hpv⟩ := (hT.connected r v).exists_isPath
  have hpu_len : pu.length = T.dist r u := path_length_eq_dist_of_isTree hT ⟨pu, hpu⟩
  have hpv_len : pv.length = T.dist r v := path_length_eq_dist_of_isTree hT ⟨pv, hpv⟩
  by_cases hv : v ∈ pu.support
  · right
    have htake_path : (pu.takeUntil v hv).IsPath := hpu.takeUntil hv
    have hsub : Subsingleton (T.Path r v) := hT.isAcyclic.subsingleton_path r v
    have heq : (⟨pu.takeUntil v hv, htake_path⟩ : T.Path r v) = ⟨pv, hpv⟩ := Subsingleton.elim _ _
    have htake_eq : pu.takeUntil v hv = pv := congrArg Subtype.val heq
    have hu_not_pv : u ∉ pv.support := by
      intro hu_mem
      have hlen1 : T.dist r u ≤ (pv.takeUntil u hu_mem).length := SimpleGraph.dist_le _
      have hlen2 : (pv.takeUntil u hu_mem).length ≤ pv.length := SimpleGraph.Walk.length_takeUntil_le_length _ _
      have hlen3 : pv.length < pu.length := by
        rw [← htake_eq]
        have hspec := SimpleGraph.Walk.take_spec pu hv
        have hsum : (pu.takeUntil v hv).length + (pu.dropUntil v hv).length = pu.length := by
          rw [← SimpleGraph.Walk.length_append, hspec]
        have hdrop_pos : 0 < (pu.dropUntil v hv).length := by
          generalize hdrop : pu.dropUntil v hv = w
          cases w with
          | nil => exact absurd rfl huv.ne.symm
          | cons _ _ => simp
        omega
      omega
    have hcat : (pv.concat huv.symm).IsPath := isPath_concat_of_not_mem hpv huv.symm hu_not_pv
    have hsub2 : Subsingleton (T.Path r u) := hT.isAcyclic.subsingleton_path r u
    have heq2 : (⟨pv.concat huv.symm, hcat⟩ : T.Path r u) = ⟨pu, hpu⟩ := Subsingleton.elim _ _
    have hlen_eq := congrArg (fun p : T.Path r u => p.val.length) heq2
    simp [hpu_len, hpv_len] at hlen_eq
    exact hlen_eq
  · left
    have hcat : (pu.concat huv).IsPath := isPath_concat_of_not_mem hpu huv hv
    have hsub : Subsingleton (T.Path r v) := hT.isAcyclic.subsingleton_path r v
    have heq : (⟨pu.concat huv, hcat⟩ : T.Path r v) = ⟨pv, hpv⟩ := Subsingleton.elim _ _
    have hlen_eq := congrArg (fun p : T.Path r v => p.val.length) heq
    simp [hpu_len, hpv_len] at hlen_eq
    exact hlen_eq

lemma exists_unique_parent_of_rootedOrder {k : ℕ} [NeZero k] {T : SimpleGraph (Fin k)}
    (hT : T.IsTree) {a : Fin k ≃ Fin k} (ha : IsRootedOrder T a)
    {i : Fin k} (hi : 0 < i.val) :
    ∃! p : Fin k, p < i ∧ T.Adj (a p) (a i) := by
  have hne : a i ≠ a 0 := fun h => by
    have h0 := congrArg Fin.val (a.injective h)
    dsimp at h0
    omega
  obtain ⟨w, hw_path⟩ := (hT.connected (a 0) (a i)).exists_isPath
  have hw_len : w.length = T.dist (a 0) (a i) := path_length_eq_dist_of_isTree hT ⟨w, hw_path⟩
  obtain ⟨u, hadj', rest, hlen_rev⟩ := walk_exists_penultimate hne.symm w
  have hadj : T.Adj (a i) u := hadj'.symm
  · let p : Fin k := a.symm u
    have hap : a p = u := a.apply_symm_apply u
    have hdist_u : T.dist (a 0) u + 1 = T.dist (a 0) (a i) := by
      have h1 : T.dist (a 0) u ≤ rest.length := SimpleGraph.dist_le rest
      rcases dist_adj_ne_of_isTree hT (a 0) u (a i) hadj.symm with h | h <;> omega
    have hp_lt : p < i := by
      by_contra hge
      push Not at hge
      have := ha i p hge
      rw [hap] at this
      omega
    refine ⟨p, ⟨hp_lt, hap ▸ hadj.symm⟩, ?_⟩
    rintro q ⟨hq_lt, hq_adj⟩
    by_contra hqp
    have hdist_q : T.dist (a 0) (a q) + 1 = T.dist (a 0) (a i) := by
      have hle : T.dist (a 0) (a q) ≤ T.dist (a 0) (a i) := ha q i (le_of_lt hq_lt)
      rcases dist_adj_ne_of_isTree hT (a 0) (a q) (a i) hq_adj with h | h <;> omega
    obtain ⟨pp, hpp_path⟩ := (hT.connected (a 0) (a p)).exists_isPath
    obtain ⟨pq, hpq_path⟩ := (hT.connected (a 0) (a q)).exists_isPath
    have hpp_len : pp.length = T.dist (a 0) (a p) := path_length_eq_dist_of_isTree hT ⟨pp, hpp_path⟩
    have hpq_len : pq.length = T.dist (a 0) (a q) := path_length_eq_dist_of_isTree hT ⟨pq, hpq_path⟩
    have hai_not_pp : a i ∉ pp.support := by
      intro hmem
      have hle : T.dist (a 0) (a i) ≤ (pp.takeUntil (a i) hmem).length := SimpleGraph.dist_le _
      have hle2 : (pp.takeUntil (a i) hmem).length ≤ pp.length := SimpleGraph.Walk.length_takeUntil_le_length _ _
      have hdist_p : T.dist (a 0) (a p) + 1 = T.dist (a 0) (a i) := by rw [hap]; exact hdist_u
      omega
    have hai_not_pq : a i ∉ pq.support := by
      intro hmem
      have hle : T.dist (a 0) (a i) ≤ (pq.takeUntil (a i) hmem).length := SimpleGraph.dist_le _
      have hle2 : (pq.takeUntil (a i) hmem).length ≤ pq.length := SimpleGraph.Walk.length_takeUntil_le_length _ _
      rw [hpq_len] at hle2
      omega
    have h1 : (pp.concat (hap ▸ hadj.symm)).IsPath :=
      isPath_concat_of_not_mem hpp_path (hap ▸ hadj.symm) hai_not_pp
    have h2 : (pq.concat hq_adj).IsPath :=
      isPath_concat_of_not_mem hpq_path hq_adj hai_not_pq
    have hsub : Subsingleton (T.Path (a 0) (a i)) := hT.isAcyclic.subsingleton_path (a 0) (a i)
    have heq : pp.concat (hap ▸ hadj.symm) = pq.concat hq_adj :=
      congrArg Subtype.val (Subsingleton.elim (⟨_, h1⟩ : T.Path (a 0) (a i)) ⟨_, h2⟩)
    have hpen : (pp.concat (hap ▸ hadj.symm)).penultimate = (pq.concat hq_adj).penultimate :=
      congrArg SimpleGraph.Walk.penultimate heq
    have hpen1 : (pp.concat (hap ▸ hadj.symm)).penultimate = a p := by simp
    have hpen2 : (pq.concat hq_adj).penultimate = a q := by simp
    rw [hpen1, hpen2] at hpen
    exact hqp (a.injective hpen.symm)

/-! ## Tree weights and Lemma 3.3 -/

def pairOfFin {k : ℕ} (u v : Fin k) (hne : u ≠ v) : PairColor :=
  ⟨{u.val, v.val}, Finset.card_pair (fun h => hne (Fin.ext h))⟩

lemma pairOfFin_comm {k : ℕ} (u v : Fin k) (hne : u ≠ v) :
    pairOfFin u v hne = pairOfFin v u hne.symm := by
  apply Subtype.ext
  exact Finset.pair_comm u.val v.val

noncomputable def sym2ToPair {k : ℕ} (p : Sym2 (Fin k)) : PairColor :=
  p.lift ⟨fun u v => if h : u ≠ v then pairOfFin u v h else ⟨{0, 1}, by decide⟩,
    fun u v => by
      by_cases h : u ≠ v
      · dsimp only
        rw [dif_pos h, dif_pos h.symm]
        exact pairOfFin_comm u v h
      · have h' : ¬ v ≠ u := fun hv => h hv.symm
        simp [h, h']⟩

lemma sym2ToPair_mk {k : ℕ} {u v : Fin k} (hne : u ≠ v) :
    sym2ToPair s(u, v) = pairOfFin u v hne := by
  simp [sym2ToPair, hne]

lemma sym2ToPair_inj_of_not_diag {k : ℕ} {p q : Sym2 (Fin k)}
    (hp : ¬ p.IsDiag) (hq : ¬ q.IsDiag) (heq : sym2ToPair p = sym2ToPair q) : p = q := by
  induction p using Sym2.ind with
  | _ u v =>
    induction q using Sym2.ind with
    | _ x y =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hp
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hq
      rw [sym2ToPair_mk huv, sym2ToPair_mk hxy] at heq
      have hval : ({u.val, v.val} : Finset ℕ) = {x.val, y.val} := congrArg Subtype.val heq
      have hu_mem : u.val ∈ ({x.val, y.val} : Finset ℕ) := by rw [← hval]; simp
      have hv_mem : v.val ∈ ({x.val, y.val} : Finset ℕ) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
      rcases hu_mem with hux | huy
      · rcases hv_mem with hvx | hvy
        · exact absurd (Fin.ext (hux.trans hvx.symm)) huv
        · rw [Fin.ext hux, Fin.ext hvy]
      · rcases hv_mem with hvx | hvy
        · rw [Fin.ext huy, Fin.ext hvx, Sym2.eq_swap]
        · exact absurd (Fin.ext (huy.trans hvy.symm)) huv

noncomputable def treeWeight {k : ℕ} (T : SimpleGraph (Fin k)) : PairColor →₀ ℕ :=
  ∑ e ∈ T.edgeFinset, Finsupp.single (sym2ToPair e) 1

lemma treeWeight_apply {k : ℕ} (T : SimpleGraph (Fin k)) (c : PairColor) :
    treeWeight T c = if ∃ e ∈ T.edgeFinset, sym2ToPair e = c then 1 else 0 := by
  unfold treeWeight
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ e ∈ T.edgeFinset, sym2ToPair e = c
  · rw [if_pos h]
    obtain ⟨e0, he0, rfl⟩ := h
    rw [Finset.sum_eq_single e0]
    · simp
    · intro e he hne
      have hne' : sym2ToPair e ≠ sym2ToPair e0 := fun heq =>
        hne (sym2ToPair_inj_of_not_diag (T.not_isDiag_of_mem_edgeFinset he)
          (T.not_isDiag_of_mem_edgeFinset he0) heq)
      simp [hne']
    · intro hnot; exact absurd he0 hnot
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    have hne : sym2ToPair e ≠ c := fun heq => h ⟨e, he, heq⟩
    simp [hne]

lemma treeWeight_iso {k : ℕ} {T₁ T₂ : SimpleGraph (Fin k)} (e : T₁ ≃g T₂) :
    ∃ σ : Equiv.Perm ℕ, mapWeight σ (treeWeight T₁) = treeWeight T₂ := by
  -- Extend e : Fin k ≃ Fin k to a permutation of ℕ fixing ≥ k
  let σ : Equiv.Perm ℕ :=
    { toFun := fun x => if h : x < k then (e ⟨x, h⟩).val else x
      invFun := fun x => if h : x < k then (e.symm ⟨x, h⟩).val else x
      left_inv := fun x => by
        by_cases h : x < k
        · simp [h, (e ⟨x, h⟩).isLt]
        · simp [h]
      right_inv := fun x => by
        by_cases h : x < k
        · simp [h, (e.symm ⟨x, h⟩).isLt]
        · simp [h] }
  refine ⟨σ, ?_⟩
  unfold mapWeight treeWeight
  rw [Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  refine Finset.sum_bij (fun p _ => Sym2.map e p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_edgeFinset] at hp ⊢
    induction p using Sym2.ind with
    | _ u v =>
      simpa using e.map_rel_iff.mpr hp
  · intro p₁ _ p₂ _ h
    exact Sym2.map.injective e.injective h
  · intro q hq
    refine ⟨Sym2.map e.symm q, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at hq ⊢
      induction q using Sym2.ind with
      | _ u v => simpa using e.symm.map_rel_iff.mpr hq
    · induction q using Sym2.ind with
      | _ u v => simp
  · intro p hp
    congr 1
    induction p using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := T₁.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hp)
      have heuv : e u ≠ e v := fun h => huv (e.injective h)
      simp only [Sym2.map_mk, sym2ToPair_mk huv, sym2ToPair_mk heuv]
      apply Subtype.ext
      change ({u.val, v.val} : Finset ℕ).map σ.toEmbedding = {(e u).val, (e v).val}
      ext x
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · left; simp [σ, u.isLt]
        · right; simp [σ, v.isLt]
      · rintro (rfl | rfl)
        · exact ⟨u.val, Or.inl rfl, by simp [σ, u.isLt]⟩
        · exact ⟨v.val, Or.inr rfl, by simp [σ, v.isLt]⟩

lemma admSeries_treeWeight_of_iso {n k : ℕ} (G : SimpleGraph (Fin n))
    {T₁ T₂ : SimpleGraph (Fin k)} (e : T₁ ≃g T₂) :
    admSeries G (treeWeight T₁) = admSeries G (treeWeight T₂) := by
  obtain ⟨σ, hσ⟩ := treeWeight_iso e
  rw [← hσ, admSeries_mapWeight]

def IsAdmTree {n : ℕ} (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin (n + 1))) : Prop :=
  T.IsTree ∧ admSeries G (treeWeight T) ≠ 0

lemma isAdmTree_of_iso {n : ℕ} {G : SimpleGraph (Fin n)} {T₁ T₂ : SimpleGraph (Fin (n + 1))}
    (e : T₁ ≃g T₂) (h : IsAdmTree G T₁) : IsAdmTree G T₂ := by
  refine ⟨?_, ?_⟩
  · refine ⟨SimpleGraph.Connected.mk fun u v => ?_,
      fun v c hc => h.1.isAcyclic (c.map e.symm.toHom) (hc.map e.symm.injective)⟩
    obtain ⟨w⟩ := h.1.connected (e.symm u) (e.symm v)
    exact ⟨by simpa using w.map e.toHom⟩
  · rw [← admSeries_treeWeight_of_iso G e]; exact h.2

/-- Lemma 3.3 of arXiv:2409.20478: For any tree G on n ≥ 2 vertices, there exists an
    admissible tree T on n + 1 vertices whose minimum degree sequence is at most
    `1 :: 2 :: (minDegSeq G).tail`. -/
lemma exists_admTree_le {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hn : 2 ≤ n) :
    ∃ (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree),
      IsAdmTree G T ∧
      minDegSeq T hT ≤ 1 :: 2 :: (minDegSeq G hG).tail := by
  obtain ⟨a, ha_ord, ha_min⟩ := exists_min_rootedOrder hG
  -- Construct T on Fin (n + 1): vertex 0 is adjacent only to vertex 1 = (0 : Fin n).succ;
  -- vertices i.succ and j.succ are adjacent iff G.Adj (a i) (a j).
  let T : SimpleGraph (Fin (n + 1)) :=
    { Adj := fun x y =>
        (x = 0 ∧ y = (0 : Fin n).succ) ∨
        (x = (0 : Fin n).succ ∧ y = 0) ∨
        ∃ i j : Fin n, x = i.succ ∧ y = j.succ ∧ G.Adj (a i) (a j)
      symm := by
        constructor
        intro x y h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨j, i, rfl, rfl, hij.symm⟩)
      loopless := by
        constructor
        intro x h
        rcases h with ⟨rfl, h01⟩ | ⟨h01, rfl⟩ | ⟨i, j, rfl, hij, hadj⟩
        · exact absurd h01 (Fin.succ_ne_zero _).symm
        · exact absurd h01 (Fin.succ_ne_zero _).symm
        · cases Fin.succ_injective _ hij
          exact G.loopless.irrefl _ hadj }
  have hT_adj_succ : ∀ i j : Fin n, T.Adj i.succ j.succ ↔ G.Adj (a i) (a j) := by
    intro i j
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, h0⟩ | ⟨i', j', hi, hj, hadj⟩)
      · exact absurd h0 (Fin.succ_ne_zero _)
      · exact absurd h0 (Fin.succ_ne_zero _)
      · cases Fin.succ_injective _ hi; cases Fin.succ_injective _ hj; exact hadj
    · intro hadj
      exact Or.inr (Or.inr ⟨i, j, rfl, rfl, hadj⟩)
  have hT_adj_zero : ∀ x : Fin (n + 1), T.Adj 0 x ↔ x = (0 : Fin n).succ := by
    intro x
    constructor
    · rintro (⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨i, _, hi, _, _⟩)
      · rfl
      · exact absurd h0 (Fin.succ_ne_zero _).symm
      · exact absurd hi.symm (Fin.succ_ne_zero _)
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  -- Embedding G into T via v ↦ (a.symm v).succ
  let emb : G →g T :=
    { toFun := fun v => (a.symm v).succ
      map_rel' := by
        intro u v huv
        rw [hT_adj_succ]
        simpa using huv }
  -- T is connected
  have hT_conn : T.Connected := by
    refine SimpleGraph.Connected.mk ?_
    have hreach0 : ∀ x : Fin (n + 1), T.Reachable 0 x := by
      intro x
      refine Fin.cases ?_ ?_ x
      · exact SimpleGraph.Reachable.refl 0
      · intro i
        have h01 : T.Reachable 0 (0 : Fin n).succ :=
          SimpleGraph.Adj.reachable ((hT_adj_zero _).mpr rfl)
        obtain ⟨w⟩ := hG.connected (a 0) (a i)
        have h1i : T.Reachable (0 : Fin n).succ i.succ := by
          have := w.map emb
          simpa [emb] using this.reachable
        exact h01.trans h1i
    intro x y
    exact (hreach0 x).symm.trans (hreach0 y)
  -- T is acyclic: T has n edges and n + 1 vertices? Even simpler: prove T.IsAcyclic directly!
  -- Wait: T.edgeFinset.card = G.edgeFinset.card + 1 = n, and a connected graph on n + 1 vertices
  -- with n edges is a tree! Let's check if T.IsAcyclic is even easier directly:
  -- In fact, any cycle in T cannot visit 0 (since 0 has only 1 neighbor: 1), so it stays in succ!
  have hT_acyc : T.IsAcyclic := by
    intro v c hc
    -- No cycle can contain 0 because 0 has degree 1
    have h0_not_mem : (0 : Fin (n + 1)) ∉ c.support := by
      intro hmem
      -- Rotate c to start at 0
      let c0 := c.rotate (0 : Fin (n + 1)) hmem
      have hc0 : c0.IsCycle := hc.rotate hmem
      cases h : c0 with
      | nil => exact hc0.ne_nil h
      | @cons _ x _ hadj1 rest =>
        have hx : x = (0 : Fin n).succ := (hT_adj_zero x).mp hadj1
        subst hx
        have hpen_adj : T.Adj c0.penultimate 0 := by
          have hnnil : ¬ c0.Nil := by rw [h]; exact SimpleGraph.Walk.not_nil_cons
          exact SimpleGraph.Walk.adj_penultimate hnnil
        have hpen_eq : c0.penultimate = (0 : Fin n).succ := (hT_adj_zero _).mp hpen_adj.symm
        have hlen3 : 3 ≤ c0.length := hc0.three_le_length
        have hnodup : c0.support.tail.Nodup := hc0.support_nodup
        have hlen_tail : c0.support.tail.length = c0.length := by
          simp [SimpleGraph.Walk.length_support]
        have hget1 : c0.support.tail[0]'(by omega) = (0 : Fin n).succ := by
          simp [h]
        have hget_last : c0.support.tail[c0.length - 2]'(by omega) = c0.penultimate := by
          rw [SimpleGraph.Walk.penultimate, SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega), List.getElem_tail]
          congr 1; omega
        have heq_idx : (0 : ℕ) = c0.length - 2 := by
          have hinj := List.nodup_iff_injective_getElem.mp hnodup
          have hfin := @hinj ⟨0, by omega⟩ ⟨c0.length - 2, by omega⟩ (by
            change c0.support.tail[0]'(by omega) = c0.support.tail[c0.length - 2]'(by omega)
            rw [hget1, hget_last, hpen_eq])
          exact congrArg Fin.val hfin
        omega
    -- Every vertex of c is nonzero, so lift c to a cycle in G!
    have hlift : ∀ {u w : Fin (n + 1)} (p : T.Walk u w),
        (∀ x ∈ p.support, x ≠ 0) →
        ∃ (hu : u ≠ 0) (hw : w ≠ 0) (q : G.Walk (a (u.pred hu)) (a (w.pred hw))),
          q.length = p.length ∧
          q.support.map (fun z => (a.symm z).succ) = p.support ∧
          q.edges.map (Sym2.map emb) = p.edges := by
      intro u w p hp
      induction p with
      | @nil u =>
        have hu : u ≠ 0 := hp u (by simp)
        refine ⟨hu, hu, .nil, rfl, ?_, rfl⟩
        simp [Fin.succ_pred]
      | @cons u x w hadj rest ih =>
        have hu : u ≠ 0 := hp u (by simp)
        have hrest : ∀ z ∈ rest.support, z ≠ 0 := fun z hz => hp z (by simp [hz])
        obtain ⟨hx, hw, q, hq_len, hq_supp, hq_edges⟩ := ih hrest
        have hadjG : G.Adj (a (u.pred hu)) (a (x.pred hx)) := by
          rw [← hT_adj_succ, Fin.succ_pred, Fin.succ_pred]
          exact hadj
        refine ⟨hu, hw, .cons hadjG q, by simp [hq_len], ?_, ?_⟩
        · simp [hq_supp, Fin.succ_pred]
        · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hq_edges]
          congr 1
          simp [emb, Fin.succ_pred]
    obtain ⟨hv, _, q, hq_len, hq_supp, hq_edges⟩ := hlift c (fun x hx h0 => h0_not_mem (h0 ▸ hx))
    have hq_cyc : q.IsCycle :=
      { isCircuit :=
          { edges_nodup := by
              have hcnodup : c.edges.Nodup := hc.edges_nodup
              rw [← hq_edges] at hcnodup
              exact List.Nodup.of_map _ hcnodup
            ne_nil := fun hnil => by
              have hlen0 : q.length = 0 := by rw [hnil]; rfl
              have := hc.three_le_length
              omega }
        support_nodup := by
          have hmap : (q.support.tail).map (fun z => (a.symm z).succ) = c.support.tail := by
            rw [← hq_supp, List.map_tail]
          have hcnodup : c.support.tail.Nodup := hc.support_nodup
          rw [← hmap] at hcnodup
          exact List.Nodup.of_map _ hcnodup }
    exact hG.isAcyclic q hq_cyc
  have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
  refine ⟨T, hT, ⟨hT, ?_⟩, ?_⟩
  · -- Part 1: admSeries G (treeWeight T) ≠ 0
    -- Define parent map par : Fin n → Fin (n + 1)
    let par : Fin n → Fin (n + 1) := fun i =>
      if h : 0 < i.val then
        (Classical.choose (exists_unique_parent_of_rootedOrder hG ha_ord h)).succ
      else 0
    have hpar_spec : ∀ i : Fin n, par i < i.succ ∧ T.Adj (par i) i.succ := by
      intro i
      by_cases h : 0 < i.val
      · simp only [par, dif_pos h]
        have hspec := (Classical.choose_spec (exists_unique_parent_of_rootedOrder hG ha_ord h)).1
        exact ⟨Fin.succ_lt_succ_iff.mpr hspec.1, (hT_adj_succ _ _).mpr hspec.2⟩
      · have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
        subst hi0
        simp only [par, dif_neg h]
        exact ⟨Fin.succ_pos _, (hT_adj_zero _).mpr rfl⟩
    have hpar_uniq : ∀ (i : Fin n) (x : Fin (n + 1)), x < i.succ → T.Adj x i.succ → x = par i := by
      intro i x hx hadj
      by_cases h : 0 < i.val
      · simp only [par, dif_pos h]
        revert hx hadj
        refine Fin.cases ?_ ?_ x
        · intro _ hx0
          have := (hT_adj_zero i.succ).mp hx0
          have := Fin.succ_injective _ this
          have := congrArg Fin.val this
          dsimp at this; omega
        · intro j hx hj
          have hji : j < i := Fin.succ_lt_succ_iff.mp hx
          have hadjG : G.Adj (a j) (a i) := (hT_adj_succ j i).mp hj
          congr 1
          exact (Classical.choose_spec (exists_unique_parent_of_rootedOrder hG ha_ord h)).2 j ⟨hji, hadjG⟩
      · have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
        subst hi0
        simp only [par, dif_neg h]
        have hlt : x.val < 1 := by
          have : x.val < ((0 : Fin n).succ).val := hx
          rwa [Fin.val_succ, Fin.val_zero] at this
        exact Fin.ext (by change x.val = 0; omega)
    -- Define f : Fin n → PairColor
    let f : Fin n → PairColor := fun v =>
      pairOfFin (par (a.symm v)) (a.symm v).succ (ne_of_lt (hpar_spec (a.symm v)).1)
    have hf_adm : IsAdm G f := by
      intro u v huv
      have hne : a.symm u ≠ a.symm v := fun h => G.ne_of_adj huv (a.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpar_eq : par (a.symm v) = (a.symm u).succ :=
          (hpar_uniq (a.symm v) (a.symm u).succ (Fin.succ_lt_succ_iff.mpr hlt)
            ((hT_adj_succ _ _).mpr (by simpa using huv))).symm
        rw [Finset.not_disjoint_iff]
        refine ⟨((a.symm u).succ).val, ?_, ?_⟩
        · simp [f, pairOfFin]
        · simp [f, pairOfFin, hpar_eq]
      · have hpar_eq : par (a.symm u) = (a.symm v).succ :=
          (hpar_uniq (a.symm u) (a.symm v).succ (Fin.succ_lt_succ_iff.mpr hgt)
            ((hT_adj_succ _ _).mpr (by simpa using huv.symm))).symm
        rw [Finset.not_disjoint_iff]
        refine ⟨((a.symm v).succ).val, ?_, ?_⟩
        · simp [f, pairOfFin, hpar_eq]
        · simp [f, pairOfFin]
    have hf_wt : (∑ v : Fin n, Finsupp.single (f v) 1) = treeWeight T := by
      unfold treeWeight
      refine Finset.sum_bij (fun v _ => s(par (a.symm v), (a.symm v).succ)) ?_ ?_ ?_ ?_
      · intro v _
        have hmem : s(par (a.symm v), (a.symm v).succ) ∈ T.edgeSet := (hpar_spec (a.symm v)).2
        convert SimpleGraph.mem_edgeFinset.mpr hmem
      · intro u _ v _ heq
        -- Compare the larger endpoint of each pair: max (par i) i.succ = i.succ
        have hu := (hpar_spec (a.symm u)).1
        have hv := (hpar_spec (a.symm v)).1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact a.symm.injective (Fin.succ_injective _ h2)
        · omega
      · intro e he
        have hadj_e : e ∈ T.edgeSet := by
          rw [← SimpleGraph.mem_edgeFinset]
          convert he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : T.Adj x y := hadj_e
          have hne : x ≠ y := T.ne_of_adj hadj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hy0 : y ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le x) hlt)
            let i : Fin n := y.pred hy0
            have hyi : i.succ = y := Fin.succ_pred y hy0
            have hx_eq : x = par i := hpar_uniq i x (hyi ▸ hlt) (hyi ▸ hadj)
            refine ⟨a i, Finset.mem_univ _, ?_⟩
            simp [hx_eq, hyi]
          · have hx0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le y) hgt)
            let i : Fin n := x.pred hx0
            have hxi : i.succ = x := Fin.succ_pred x hx0
            have hy_eq : y = par i := hpar_uniq i y (hxi ▸ hgt) (hxi ▸ hadj.symm)
            refine ⟨a i, Finset.mem_univ _, ?_⟩
            simp [hy_eq, hxi, Sym2.eq_swap]
      · intro v _
        congr 1
        exact (sym2ToPair_mk (ne_of_lt (hpar_spec (a.symm v)).1)).symm
    have hpos : 0 < ({g : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (g v) 1) = treeWeight T ∧ IsAdm G g}).ncard := by
      rw [Set.ncard_pos ((finite_fn_fiber_gen (V := Fin n) (treeWeight T)).subset (fun g hg => hg.1))]
      exact ⟨f, hf_wt, hf_adm⟩
    change ({g : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (g v) 1) = treeWeight T ∧ IsAdm G g}.ncard : ℤ) ≠ 0
    omega
  · -- Part 2: minDegSeq T hT ≤ 1 :: 2 :: (minDegSeq G hG).tail
    -- Show Equiv.refl (Fin (n + 1)) is a rooted order of T!
    have hdist_succ : ∀ i : Fin n, T.dist 0 i.succ = G.dist (a 0) (a i) + 1 := by
      intro i
      obtain ⟨p, hp⟩ := (hG.connected (a 0) (a i)).exists_isPath
      have hp_len : p.length = G.dist (a 0) (a i) := path_length_eq_dist_of_isTree hG ⟨p, hp⟩
      have hemb_inj : Function.Injective emb := fun u v h => a.symm.injective (Fin.succ_injective _ h)
      have hpT_path : (p.map emb).IsPath := hp.map hemb_inj
      have h0_not_pT : (0 : Fin (n + 1)) ∉ (p.map emb).support := by
        rw [SimpleGraph.Walk.support_map]
        simp [emb, Fin.succ_ne_zero]
      have h01 : T.Adj 0 (emb (a 0)) := by
        rw [hT_adj_zero]; simp [emb]
      have hfull_path : (SimpleGraph.Walk.cons h01 (p.map emb)).IsPath :=
        SimpleGraph.Walk.IsPath.cons hpT_path h0_not_pT
      have hlen := path_length_eq_dist_of_isTree hT ⟨_, hfull_path⟩
      have hlen' : (SimpleGraph.Walk.cons h01 (p.map emb)).length = G.dist (a 0) (a i) + 1 := by
        simp [hp_len]
      have heq_end : emb (a i) = i.succ := by simp [emb]
      rw [← heq_end, ← hlen, hlen']
    have hrefl_ord : IsRootedOrder T (Equiv.refl (Fin (n + 1))) := by
      intro x y hxy
      change T.dist 0 x ≤ T.dist 0 y
      revert hxy
      refine Fin.cases ?_ ?_ x
      · intro _; simp
      · intro i
        refine Fin.cases ?_ ?_ y
        · intro hxy; exact absurd hxy (not_le_of_gt (Fin.succ_pos i))
        · intro j hxy
          rw [hdist_succ i, hdist_succ j]
          have hij : i ≤ j := Fin.succ_le_succ_iff.mp hxy
          have := ha_ord i j hij
          omega
    -- Compute degSeq T (Equiv.refl _) = 1 :: 2 :: (minDegSeq G hG).tail
    have hdeg0 : T.degree 0 = 1 := by
      have hnf : T.neighborFinset 0 = {(0 : Fin n).succ} := by
        ext x; simp [SimpleGraph.mem_neighborFinset, hT_adj_zero]
      simp [SimpleGraph.degree, hnf]
    have hdeg_succ_pos : ∀ i : Fin n, 0 < i.val → T.degree i.succ = G.degree (a i) := by
      intro i hi
      have hcard : (T.neighborFinset i.succ).card = (G.neighborFinset (a i)).card := by
        refine Finset.card_bij (fun x hx => a (x.pred (by
          intro hx0; subst hx0
          have := (hT_adj_zero i.succ).mp ((T.mem_neighborFinset i.succ 0).mp hx).symm
          have := congrArg Fin.val (Fin.succ_injective _ this); dsimp at this; omega))) ?_ ?_ ?_
        · intro x hx
          have hadj : T.Adj i.succ x := (T.mem_neighborFinset i.succ x).mp hx
          have hx0 : x ≠ 0 := by
            intro h0; subst h0
            have := (hT_adj_zero i.succ).mp hadj.symm
            have := congrArg Fin.val (Fin.succ_injective _ this); dsimp at this; omega
          rw [G.mem_neighborFinset, ← hT_adj_succ, Fin.succ_pred]
          exact hadj
        · intro x₁ hx₁ x₂ hx₂ heq
          have hpred := a.injective heq
          have := congrArg Fin.succ hpred
          rwa [Fin.succ_pred, Fin.succ_pred] at this
        · intro v hv
          refine ⟨(a.symm v).succ, ?_, by simp⟩
          rw [T.mem_neighborFinset, hT_adj_succ]
          simpa using (G.mem_neighborFinset (a i) v).mp hv
      exact hcard
    have hdeg1 : T.degree (0 : Fin n).succ = 2 := by
      have ha0_deg : G.degree (a 0) = 1 := by
        have h0 := minDegSeq_head_eq_one hG hn
        have hget := degSeq_getElem G a 0 (by omega)
        have hfin0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
        rw [hfin0] at hget
        have hget' : (minDegSeq G hG)[0]'(by rw [← ha_min, degSeq_length]; omega) = G.degree (a 0) := by
          simpa [ha_min] using hget
        omega
      have hnf : T.neighborFinset (0 : Fin n).succ =
          insert 0 ((G.neighborFinset (a 0)).image (fun v => (a.symm v).succ)) := by
        ext x
        simp only [T.mem_neighborFinset, Finset.mem_insert, Finset.mem_image, G.mem_neighborFinset]
        refine Fin.cases ?_ ?_ x
        · simp only [true_or, iff_true]
          exact ((hT_adj_zero _).mpr rfl).symm
        · intro j
          simp only [Fin.succ_ne_zero, false_or, hT_adj_succ]
          constructor
          · intro hadj; exact ⟨a j, hadj, by simp⟩
          · rintro ⟨v, hv, hjeq⟩
            have := Fin.succ_injective _ hjeq
            subst this; simpa using hv
      rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
      · rw [SimpleGraph.degree] at ha0_deg; omega
      · intro u v h; exact a.symm.injective (Fin.succ_injective _ h)
      · simp [Fin.succ_ne_zero]
    have hseq_eq : degSeq T (Equiv.refl (Fin (n + 1))) = 1 :: 2 :: (minDegSeq G hG).tail := by
      rw [← ha_min]
      apply List.ext_getElem
      · simp [degSeq_length]; omega
      · intro idx h1 h2
        have h1' : idx < n + 1 := by simpa [degSeq_length] using h1
        rw [degSeq_getElem T (Equiv.refl (Fin (n + 1))) idx h1']
        have hdeg_congr : ∀ (v : Fin (n + 1)) (i₁ i₂ : Fintype (T.neighborSet v)),
            @SimpleGraph.degree _ T v i₁ = @SimpleGraph.degree _ T v i₂ := fun _ i₁ i₂ => by
          rw [Subsingleton.elim i₁ i₂]
        cases idx with
        | zero =>
          simp only [Equiv.refl_apply, List.getElem_cons_zero]
          have hfin0 : (⟨0, h1'⟩ : Fin (n + 1)) = 0 := rfl
          rw [hfin0]
          exact (hdeg_congr 0 _ _).trans hdeg0
        | succ idx' =>
          cases idx' with
          | zero =>
            simp only [Equiv.refl_apply, List.getElem_cons_succ, List.getElem_cons_zero]
            have hfin1 : (⟨0 + 1, h1'⟩ : Fin (n + 1)) = (0 : Fin n).succ := rfl
            rw [hfin1]
            exact (hdeg_congr (0 : Fin n).succ _ _).trans hdeg1
          | succ j =>
            simp only [List.getElem_cons_succ, List.getElem_tail, Equiv.refl_apply]
            have hj1 : j + 1 < n := by omega
            rw [degSeq_getElem G a (j + 1) hj1]
            have hfin_eq : (⟨j + 1 + 1, h1'⟩ : Fin (n + 1)) = (⟨j + 1, hj1⟩ : Fin n).succ := rfl
            rw [hfin_eq]
            exact (hdeg_congr (⟨j + 1, hj1⟩ : Fin n).succ _ _).trans
              (hdeg_succ_pos ⟨j + 1, hj1⟩ (by simp))
    rw [← hseq_eq]
    exact minDegSeq_le hT hrefl_ord

/-! ## Theorem 1.7, Theorem 1.5, and Main Solution -/

lemma list_tail_le_of_le_of_head_eq {l₁ l₂ : List ℕ} (hle : l₁ ≤ l₂)
    (h1 : 0 < l₁.length) (h2 : 0 < l₂.length)
    (hhead : l₁[0] = l₂[0]) : l₁.tail ≤ l₂.tail := by
  cases l₁ with
  | nil => simp at h1
  | cons x xs =>
    cases l₂ with
    | nil => simp at h2
    | cons y ys =>
      simp only [List.getElem_cons_zero] at hhead
      subst hhead
      simp only [List.tail_cons]
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hle (List.Lex.cons hgt)

lemma list_cons_le_cons {x : ℕ} {l₁ l₂ : List ℕ} (hle : l₁ ≤ l₂) : x :: l₁ ≤ x :: l₂ := by
  by_contra hgt
  push Not at hgt
  cases hgt with
  | rel h => exact lt_irrefl x h
  | cons h => exact not_lt_of_ge hle h

lemma list_lt_of_prefix_eq_lt :
    ∀ (i : ℕ) (l₁ l₂ : List ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
      (∀ j (hj1 : j < i), l₁[j]'(by omega) = l₂[j]'(by omega)) →
      l₁[i] < l₂[i] → l₁ < l₂
  | 0, x :: xs, y :: ys, _, _, _, hlt => List.Lex.rel hlt
  | i + 1, x :: xs, y :: ys, h1, h2, hpre, hlt => by
    have hxy : x = y := hpre 0 (Nat.zero_lt_succ i)
    subst hxy
    apply List.Lex.cons
    refine list_lt_of_prefix_eq_lt i xs ys (by simpa using h1) (by simpa using h2) ?_ hlt
    intro j hj
    exact hpre (j + 1) (Nat.succ_lt_succ hj)

lemma exists_rootedOrder_extending {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (ψ : Fin n ≃ Fin n) (i : Fin n)
    (hpre : ∀ x y : Fin n, x ≤ i → y ≤ i → x ≤ y → G.dist (ψ 0) (ψ x) ≤ G.dist (ψ 0) (ψ y))
    (htail : ∀ m : Fin n, i < m → G.dist (ψ 0) (ψ i) ≤ G.dist (ψ 0) (ψ m)) :
    ∃ a : Fin n ≃ Fin n, IsRootedOrder G a ∧ ∀ j : Fin n, j ≤ i → a j = ψ j := by
  let headList : List (Fin n) := List.ofFn (fun j : Fin (i.val + 1) => (⟨j.val, by omega⟩ : Fin n))
  let tailList : List (Fin n) :=
    ((List.finRange n).filter (fun m => decide (i < m))).mergeSort
      (fun u v => decide (G.dist (ψ 0) (ψ u) ≤ G.dist (ψ 0) (ψ v)))
  have hhead_len : headList.length = i.val + 1 := List.length_ofFn
  have hhead_mem : ∀ m : Fin n, m ∈ headList ↔ m ≤ i := by
    intro m
    simp only [headList, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩; exact Nat.le_of_lt_succ j.isLt
    · intro hm; exact ⟨⟨m.val, Nat.lt_succ_of_le hm⟩, Fin.ext rfl⟩
  have htail_mem_iff : ∀ m : Fin n, m ∈ tailList ↔ i < m := by
    intro m
    rw [(List.mergeSort_perm _ _).mem_iff]
    simp
  have hhead_nodup : headList.Nodup := by
    rw [List.nodup_ofFn]
    intro x y h
    exact Fin.ext (Fin.mk.inj h)
  have htail_nodup : tailList.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)
  let fullList : List (Fin n) := headList ++ tailList
  have hnodup_full : fullList.Nodup := by
    rw [List.nodup_append]
    refine ⟨hhead_nodup, htail_nodup, fun x hx y hy hxy => ?_⟩
    subst hxy
    have h1 : x ≤ i := (hhead_mem x).mp hx
    have h2 : i < x := (htail_mem_iff x).mp hy
    exact not_lt_of_ge h1 h2
  have hperm : fullList.Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup hnodup_full (List.nodup_finRange n)]
    intro m
    simp only [fullList, List.mem_append, hhead_mem, htail_mem_iff, List.mem_finRange, iff_true]
    exact le_or_gt m i
  have hlen_full : fullList.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hlen_tail : headList.length + tailList.length = n := by
    simpa [fullList, List.length_append] using hlen_full
  let b : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun k : Fin n => fullList[k.val]'(by omega))
      ((Finite.injective_iff_bijective).mp fun j k hjk => by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup_full
        have hfin : (⟨j.val, by omega⟩ : Fin fullList.length) = ⟨k.val, by omega⟩ := hinj hjk
        exact Fin.ext (Fin.mk.inj hfin))
  let a : Fin n ≃ Fin n := b.trans ψ
  have ha_head : ∀ j : Fin n, j ≤ i → b j = j := by
    intro j hj
    have hj_lt : j.val < headList.length := by rw [hhead_len]; exact Nat.lt_succ_of_le hj
    change fullList[j.val]'(by omega) = j
    rw [List.getElem_append_left hj_lt]
    simp only [headList, List.getElem_ofFn]
  have ha0 : a 0 = ψ 0 := by
    change ψ (b 0) = ψ 0
    rw [ha_head 0 (Fin.zero_le i)]
  have htail_mem : ∀ k : Fin n, i < k → i < b k := by
    intro k hk
    have hk_ge : headList.length ≤ k.val := by rw [hhead_len]; exact hk
    have hmem : b k ∈ tailList := by
      change fullList[k.val]'(by omega) ∈ tailList
      rw [List.getElem_append_right hk_ge]
      exact List.getElem_mem _
    exact (htail_mem_iff (b k)).mp hmem
  have htail_sorted : tailList.Pairwise (fun u v => G.dist (ψ 0) (ψ u) ≤ G.dist (ψ 0) (ψ v)) := by
    have hs := List.pairwise_mergeSort
      (le := fun u v : Fin n => decide (G.dist (ψ 0) (ψ u) ≤ G.dist (ψ 0) (ψ v)))
      (by intro u v w h1 h2; simp at h1 h2 ⊢; omega)
      (by intro u v; simp; exact le_total _ _)
      ((List.finRange n).filter (fun m => decide (i < m)))
    exact hs.imp (by intro u v h; simpa using h)
  refine ⟨a, ?_, fun j hj => by change ψ (b j) = ψ j; rw [ha_head j hj]⟩
  intro x y hxy
  rw [ha0]
  change G.dist (ψ 0) (ψ (b x)) ≤ G.dist (ψ 0) (ψ (b y))
  by_cases hx : x ≤ i
  · by_cases hy : y ≤ i
    · rw [ha_head x hx, ha_head y hy]
      exact hpre x y hx hy hxy
    · rw [ha_head x hx]
      exact (hpre x i hx le_rfl hx).trans (htail (b y) (htail_mem y (lt_of_not_ge hy)))
  · have hy : i < y := lt_of_lt_of_le (lt_of_not_ge hx) hxy
    have hx' : headList.length ≤ x.val := by rw [hhead_len]; exact lt_of_not_ge hx
    have hy' : headList.length ≤ y.val := by rw [hhead_len]; exact hy
    by_cases heq : x = y
    · subst heq; exact le_rfl
    · have hlt : x.val - headList.length < y.val - headList.length := by
        have : x.val < y.val := lt_of_le_of_ne hxy (fun h => heq (Fin.ext h))
        omega
      have hpw := List.pairwise_iff_getElem.mp htail_sorted
        (x.val - headList.length) (y.val - headList.length) (by omega) (by omega) hlt
      have hbx : b x = tailList[x.val - headList.length]'(by omega) := by
        change fullList[x.val]'(by omega) = _
        exact List.getElem_append_right hx'
      have hby : b y = tailList[y.val - headList.length]'(by omega) := by
        change fullList[y.val]'(by omega) = _
        exact List.getElem_append_right hy'
      rwa [hbx, hby]

lemma walk_exists_first_step {V : Type*} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (p : G.Walk x y) :
    ∃ (u : V) (h : G.Adj x u) (r : G.Walk u y), p = SimpleGraph.Walk.cons h r := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ h r => exact ⟨u, h, r, rfl⟩

lemma fin_strong_ind {n : ℕ} {P : Fin n → Prop}
    (h : ∀ i : Fin n, (∀ j : Fin n, j < i → P j) → P i) : ∀ i : Fin n, P i := by
  intro ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    exact h ⟨k, hk⟩ (fun ⟨j, hj⟩ hlt => ih j hlt hj)

/-- Theorem 1.7 of arXiv:2409.20478: If `T` is an admissible tree for `G` (on `n ≥ 2` vertices)
    with `minDegSeq T ≤ 1 :: 2 :: (minDegSeq G).tail`, then deleting the minimum leaf `b 0`
    from `T` yields a tree isomorphic to `G`. -/
lemma iso_of_min_admTree {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hn : 2 ≤ n) {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (b : Fin (n + 1) ≃ Fin (n + 1)) (hb_ord : IsRootedOrder T b)
    (hb_min : degSeq T b = minDegSeq T hT)
    (hadm : IsAdmTree G T)
    (hle : minDegSeq T hT ≤ 1 :: 2 :: (minDegSeq G hG).tail) :
    Nonempty (G ≃g ({
      Adj := fun i j => T.Adj (b i.succ) (b j.succ)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => T.loopless.irrefl _ h⟩
    } : SimpleGraph (Fin n))) := by
  let Tdel : SimpleGraph (Fin n) :=
    { Adj := fun i j => T.Adj (b i.succ) (b j.succ)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => T.loopless.irrefl _ h⟩ }
  -- Step 1: Extract admissible coloring f : Fin n → PairColor with weight = treeWeight T
  have hne0 : ({g : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (g v) 1) = treeWeight T ∧ IsAdm G g}).ncard ≠ 0 := by
    intro h0
    apply hadm.2
    change ({g : Fin n → PairColor | (∑ v : Fin n, Finsupp.single (g v) 1) = treeWeight T ∧ IsAdm G g}.ncard : ℤ) = 0
    exact_mod_cast h0
  obtain ⟨f, hf_wt, hf_adm⟩ := Set.nonempty_of_ncard_ne_zero hne0
  -- f is injective and maps Fin n bijectively to sym2ToPair '' T.edgeFinset
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hge2 : 2 ≤ (∑ w : Fin n, Finsupp.single (f w) (1 : ℕ)) (f u) := by
      rw [Finsupp.finsetSum_apply]
      have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      calc 2 = ∑ w ∈ ({u, v} : Finset (Fin n)), (Finsupp.single (f w) (1 : ℕ)) (f u) := by
              rw [Finset.sum_pair hne]; simp [huv]
        _ ≤ ∑ w : Fin n, (Finsupp.single (f w) (1 : ℕ)) (f u) :=
              Finset.sum_le_sum_of_subset hsub
    rw [hf_wt, treeWeight_apply] at hge2
    split_ifs at hge2 <;> omega
  have hf_mem : ∀ v : Fin n, ∃ e ∈ T.edgeFinset, sym2ToPair e = f v := by
    intro v
    have hpos : 1 ≤ (∑ w : Fin n, Finsupp.single (f w) (1 : ℕ)) (f v) := by
      rw [Finsupp.finsetSum_apply]
      have hle1 := Finset.single_le_sum
        (f := fun w => (Finsupp.single (f w) (1 : ℕ)) (f v))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      simpa using hle1
    rw [hf_wt, treeWeight_apply] at hpos
    by_contra hno
    rw [if_neg hno] at hpos
    omega
  -- Parent map parT : Fin n → Fin (n + 1) in (T, b)
  let parT : Fin n → Fin (n + 1) := fun i =>
    Classical.choose (exists_unique_parent_of_rootedOrder hT hb_ord (i := i.succ) (Nat.succ_pos i.val))
  have hparT_spec : ∀ i : Fin n, parT i < i.succ ∧ T.Adj (b (parT i)) (b i.succ) := fun i =>
    (Classical.choose_spec (exists_unique_parent_of_rootedOrder hT hb_ord (i := i.succ) (Nat.succ_pos i.val))).1
  have hparT_uniq : ∀ (i : Fin n) (x : Fin (n + 1)), x < i.succ → T.Adj (b x) (b i.succ) → x = parT i :=
    fun i x hx hadj =>
      (Classical.choose_spec (exists_unique_parent_of_rootedOrder hT hb_ord (i := i.succ) (Nat.succ_pos i.val))).2 x ⟨hx, hadj⟩
  -- Bijection edgeOf : Fin n → T.edgeFinset given by i ↦ s(b (parT i), b i.succ)
  let edgeOf : Fin n → Sym2 (Fin (n + 1)) := fun i => s(b (parT i), b i.succ)
  have hedgeOf_mem : ∀ i : Fin n, edgeOf i ∈ T.edgeFinset := fun i =>
    (SimpleGraph.mem_edgeFinset (G := T)).mpr (hparT_spec i).2
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro i j hij
    have hi := (hparT_spec i).1
    have hj := (hparT_spec j).1
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Fin.succ_injective _ (b.injective h2)
    · have h1' := b.injective h1
      have h2' := b.injective h2
      omega
  have hedgeOf_surj : ∀ e ∈ T.edgeFinset, ∃ i : Fin n, edgeOf i = e := by
    intro e he
    have hadj : e ∈ T.edgeSet := (SimpleGraph.mem_edgeFinset (G := T)).mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := hadj
      have hne : b.symm u ≠ b.symm v := fun h => T.ne_of_adj huv (b.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hv0 : b.symm v ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt)
        let i : Fin n := (b.symm v).pred hv0
        have hi : i.succ = b.symm v := Fin.succ_pred _ hv0
        have hbi : b i.succ = v := by rw [hi, b.apply_symm_apply]
        have hu_eq : b.symm u = parT i := hparT_uniq i (b.symm u) (hi ▸ hlt) (by rw [b.apply_symm_apply, hbi]; exact huv)
        exact ⟨i, by simp [edgeOf, ← hu_eq, hbi]⟩
      · have hu0 : b.symm u ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hgt)
        let i : Fin n := (b.symm u).pred hu0
        have hi : i.succ = b.symm u := Fin.succ_pred _ hu0
        have hbi : b i.succ = u := by rw [hi, b.apply_symm_apply]
        have hv_eq : b.symm v = parT i := hparT_uniq i (b.symm v) (hi ▸ hgt) (by rw [b.apply_symm_apply, hbi]; exact huv.symm)
        exact ⟨i, by simp [edgeOf, ← hv_eq, hbi, Sym2.eq_swap]⟩
  -- Build ψ : Fin n ≃ Fin n such that f (ψ i) = sym2ToPair (edgeOf i)
  have hex_psi : ∀ i : Fin n, ∃ v : Fin n, f v = sym2ToPair (edgeOf i) := by
    intro i
    have hpos : 1 ≤ (∑ w : Fin n, Finsupp.single (f w) (1 : ℕ)) (sym2ToPair (edgeOf i)) := by
      rw [hf_wt, treeWeight_apply, if_pos ⟨edgeOf i, hedgeOf_mem i, rfl⟩]
    rw [Finsupp.finsetSum_apply] at hpos
    by_contra hno
    push Not at hno
    have hzero : (∑ w : Fin n, (Finsupp.single (f w) (1 : ℕ)) (sym2ToPair (edgeOf i))) = 0 :=
      Finset.sum_eq_zero fun w _ => by simp [hno w]
    omega
  let ψ : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i => Classical.choose (hex_psi i))
      ((Finite.injective_iff_bijective).mp fun i j hij => by
        have h1 : f (Classical.choose (hex_psi i)) = sym2ToPair (edgeOf i) := Classical.choose_spec (hex_psi i)
        have h2 : f (Classical.choose (hex_psi j)) = sym2ToPair (edgeOf j) := Classical.choose_spec (hex_psi j)
        rw [hij] at h1
        exact hedgeOf_inj (sym2ToPair_inj_of_not_diag
          (T.not_isDiag_of_mem_edgeFinset (hedgeOf_mem i))
          (T.not_isDiag_of_mem_edgeFinset (hedgeOf_mem j)) (h1.symm.trans h2)))
  have hpsi_val : ∀ i : Fin n, (f (ψ i)).val = {(b (parT i)).val, (b i.succ).val} := by
    intro i
    have hspec : f (ψ i) = sym2ToPair (edgeOf i) := Classical.choose_spec (hex_psi i)
    have hne : b (parT i) ≠ b i.succ := T.ne_of_adj (hparT_spec i).2
    rw [hspec, show edgeOf i = s(b (parT i), b i.succ) from rfl, sym2ToPair_mk hne]
    rfl
  -- Step 2: b 0 has degree 1, unique neighbor is b 1, and b 1 has degree 2!
  have hdeg_b0 : T.degree (b 0) = 1 := by
    have h0 := minDegSeq_head_eq_one hT (by omega)
    have hget := degSeq_getElem T b 0 (by omega)
    have hfin0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    rw [hfin0] at hget
    have hget' : (minDegSeq T hT)[0]'(by rw [← hb_min, degSeq_length]; omega) = T.degree (b 0) := by
      simpa [hb_min] using hget
    omega
  have hparT_zero : parT 0 = 0 := by
    have hlt : (parT 0).val < ((0 : Fin n).succ).val := (hparT_spec 0).1
    have h1 : ((0 : Fin n).succ).val = 1 := rfl
    exact Fin.ext (by change (parT 0).val = 0; omega)
  have hT_adj_b0 : ∀ x : Fin (n + 1), T.Adj (b 0) (b x) ↔ x = (0 : Fin n).succ := by
    intro x
    constructor
    · intro hadj
      have h1 : b (0 : Fin n).succ ∈ T.neighborFinset (b 0) :=
        (T.mem_neighborFinset _ _).mpr (by rw [← hparT_zero]; exact (hparT_spec 0).2)
      have h2 : b x ∈ T.neighborFinset (b 0) := (T.mem_neighborFinset _ _).mpr hadj
      have hcard : (T.neighborFinset (b 0)).card = 1 := hdeg_b0
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      rw [hw, Finset.mem_singleton] at h1 h2
      exact b.injective (h2.trans h1.symm)
    · rintro rfl
      rw [← hparT_zero]; exact (hparT_spec 0).2
  have hparT_pos_ne_zero : ∀ i : Fin n, 0 < i.val → parT i ≠ 0 := by
    intro i hi h0
    have hadj := (hparT_spec i).2
    rw [h0] at hadj
    have := (hT_adj_b0 i.succ).mp hadj
    have := congrArg Fin.val (Fin.succ_injective _ this)
    dsimp at this; omega
  have hdeg_b1_ge : 2 ≤ T.degree (b (0 : Fin n).succ) := by
    have h2_lt : 2 < n + 1 := by omega
    let x2 : Fin (n + 1) := ⟨2, h2_lt⟩
    have hne02 : b 0 ≠ b x2 := fun h => by
      have := congrArg Fin.val (b.injective h); simp [x2] at this
    have hne12 : b (0 : Fin n).succ ≠ b x2 := fun h => by
      have h1 : ((0 : Fin n).succ).val = x2.val := congrArg Fin.val (b.injective h)
      have h1' : ((0 : Fin n).succ).val = 1 := rfl
      have h2' : x2.val = 2 := rfl
      omega
    obtain ⟨p, hp⟩ := (hT.connected (b 0) (b x2)).exists_isPath
    obtain ⟨u, hadj1, rest, hp_eq⟩ := walk_exists_first_step hne02 p
    have hu : u = b (0 : Fin n).succ := by
      have := (hT_adj_b0 (b.symm u)).mp (by simpa using hadj1)
      rw [← this, b.apply_symm_apply]
    subst hu
    obtain ⟨w, hadj2, rest2, hrest_eq⟩ := walk_exists_first_step hne12 rest
    have hw0 : w ≠ b 0 := by
      intro hw; subst hw
      have hnodup := hp.support_nodup
      rw [hp_eq, hrest_eq] at hnodup
      simp at hnodup
    have hsub : ({b 0, w} : Finset (Fin (n + 1))) ⊆ T.neighborFinset (b (0 : Fin n).succ) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [T.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hadj1.symm
      · exact hadj2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hw0.symm] at hcard
    exact hcard
  have hdeg_b1_le : T.degree (b (0 : Fin n).succ) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hlt : 1 :: 2 :: (minDegSeq G hG).tail < degSeq T b := by
      have hlen1 : 1 < (1 :: 2 :: (minDegSeq G hG).tail).length := by simp
      have hlen2 : 1 < (degSeq T b).length := by rw [degSeq_length]; omega
      refine list_lt_of_prefix_eq_lt 1 _ _ hlen1 hlen2 ?_ ?_
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [List.getElem_cons_zero]
        rw [degSeq_getElem T b 0 (by omega)]
        exact hdeg_b0.symm
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        rw [degSeq_getElem T b 1 (by omega)]
        exact hgt
    rw [hb_min] at hlt
    exact not_lt_of_ge hle hlt
  have hdeg_b1 : T.degree (b (0 : Fin n).succ) = 2 := le_antisymm hdeg_b1_le hdeg_b1_ge
  -- Step 3: Tdel is a tree, and Tdel.dist 0 i = T.dist (b 0) (b i.succ) - 1, and degrees match!
  have hTdel_dist : ∀ i : Fin n, Tdel.dist 0 i + 1 = T.dist (b 0) (b i.succ) := by
    intro i
    obtain ⟨p, hp⟩ := (hT.connected (b 0) (b i.succ)).exists_isPath
    have hp_len : p.length = T.dist (b 0) (b i.succ) := path_length_eq_dist_of_isTree hT ⟨p, hp⟩
    have hne0i : b 0 ≠ b i.succ := fun h => Fin.succ_ne_zero i (b.injective h).symm
    obtain ⟨u, hadj1, rest, hp_eq⟩ := walk_exists_first_step hne0i p
    have hu : u = b (0 : Fin n).succ := by
      have := (hT_adj_b0 (b.symm u)).mp (by simpa using hadj1)
      rw [← this, b.apply_symm_apply]
    subst hu
    have h0_not_rest : b 0 ∉ rest.support := by
      have hnodup := hp.support_nodup
      rw [hp_eq] at hnodup
      simp at hnodup
      exact hnodup.1
    -- Lift rest to a walk in Tdel from 0 to i
    have hlift_rest : ∀ {x y : Fin (n + 1)} (w : T.Walk x y),
        (∀ z ∈ w.support, z ≠ b 0) →
        ∃ (hx : b.symm x ≠ 0) (hy : b.symm y ≠ 0)
          (q : Tdel.Walk ((b.symm x).pred hx) ((b.symm y).pred hy)),
          q.length = w.length := by
      intro x y w hw
      induction w with
      | @nil x =>
        have hx : b.symm x ≠ 0 := fun h0 => hw x (by simp) (by rw [← h0, b.apply_symm_apply])
        exact ⟨hx, hx, .nil, rfl⟩
      | @cons x z y hadj r ih =>
        have hx : b.symm x ≠ 0 := fun h0 => hw x (by simp) (by rw [← h0, b.apply_symm_apply])
        obtain ⟨hz, hy, q, hq_len⟩ := ih (fun t ht => hw t (by simp [ht]))
        have hadjD : Tdel.Adj ((b.symm x).pred hx) ((b.symm z).pred hz) := by
          change T.Adj (b (((b.symm x).pred hx).succ)) (b (((b.symm z).pred hz).succ))
          rw [Fin.succ_pred, Fin.succ_pred, b.apply_symm_apply, b.apply_symm_apply]
          exact hadj
        exact ⟨hx, hy, .cons hadjD q, by simp [hq_len]⟩
    obtain ⟨h1ne, hine, q, hq_len⟩ := hlift_rest rest (fun z hz h0 => h0_not_rest (h0 ▸ hz))
    have hpred1 : (b.symm (b (0 : Fin n).succ)).pred h1ne = 0 := by
      apply Fin.succ_injective; rw [Fin.succ_pred, b.symm_apply_apply]
    have hpredi : (b.symm (b i.succ)).pred hine = i := by
      apply Fin.succ_injective; rw [Fin.succ_pred, b.symm_apply_apply]
    have hle1 : Tdel.dist 0 i ≤ rest.length := by
      have hdist_q := SimpleGraph.dist_le q
      rw [hq_len] at hdist_q
      rwa [hpred1, hpredi] at hdist_q
    have hle2 : T.dist (b 0) (b i.succ) ≤ Tdel.dist 0 i + 1 := by
      have hreachD : Tdel.Reachable 0 i := by
        rw [← hpred1, ← hpredi]; exact ⟨q⟩
      obtain ⟨q', hq'⟩ := hreachD.exists_walk_length_eq_dist
      let embD : Tdel →g T := ⟨fun k => b k.succ, fun h => h⟩
      let hwalkT : T.Walk (b 0) (b i.succ) :=
        SimpleGraph.Walk.cons hadj1 (q'.map embD)
      have hlen_w : hwalkT.length = Tdel.dist 0 i + 1 := by simp [hwalkT, hq']
      exact (SimpleGraph.dist_le hwalkT).trans_eq hlen_w
    rw [hp_eq] at hp_len
    simp at hp_len
    omega
  have hTdel_deg_zero : Tdel.degree 0 = 1 := by
    have hnf : T.neighborFinset (b (0 : Fin n).succ) =
        insert (b 0) ((Tdel.neighborFinset 0).image (fun k => b k.succ)) := by
      ext z
      simp only [T.mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Tdel.mem_neighborFinset]
      by_cases hz : b.symm z = 0
      · have hz0 : z = b 0 := by rw [← hz, b.apply_symm_apply]
        subst hz0
        simp only [true_or, iff_true]
        exact ((hT_adj_b0 _).mpr rfl).symm
      · let j : Fin n := (b.symm z).pred hz
        have hzj : z = b j.succ := by rw [Fin.succ_pred, b.apply_symm_apply]
        rw [hzj]
        simp only [b.injective.eq_iff, Fin.succ_ne_zero, false_or]
        constructor
        · intro hadj; exact ⟨j, hadj, rfl⟩
        · rintro ⟨k, hk, heq⟩
          cases Fin.succ_injective _ heq
          exact hk
    have hnotmem : b 0 ∉ (Tdel.neighborFinset 0).image (fun k => b k.succ) := by
      simp [b.injective.eq_iff, Fin.succ_ne_zero]
    have hcard : T.degree (b (0 : Fin n).succ) = 1 + Tdel.degree 0 := by
      rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem hnotmem,
          Finset.card_image_of_injective _ (fun x y h => Fin.succ_injective _ (b.injective h)),
          SimpleGraph.degree, Nat.add_comm]
    omega
  have hTdel_deg_pos : ∀ i : Fin n, 0 < i.val → Tdel.degree i = T.degree (b i.succ) := by
    intro i hi
    have hnf : T.neighborFinset (b i.succ) = (Tdel.neighborFinset i).image (fun k => b k.succ) := by
      ext z
      simp only [T.mem_neighborFinset, Finset.mem_image, Tdel.mem_neighborFinset]
      constructor
      · intro hadj
        have hz0 : b.symm z ≠ 0 := by
          intro h0
          have hz : z = b 0 := by rw [← h0, b.apply_symm_apply]
          subst hz
          have := (hT_adj_b0 i.succ).mp hadj.symm
          have := congrArg Fin.val (Fin.succ_injective _ this)
          dsimp at this; omega
        refine ⟨(b.symm z).pred hz0, ?_, by rw [Fin.succ_pred, b.apply_symm_apply]⟩
        change T.Adj (b i.succ) (b ((b.symm z).pred hz0).succ)
        rwa [Fin.succ_pred, b.apply_symm_apply]
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [SimpleGraph.degree, SimpleGraph.degree, hnf,
        Finset.card_image_of_injective _ (fun x y h => Fin.succ_injective _ (b.injective h))]
  -- Step 4: Strong induction on i : Fin n proving ∀ k, G.Adj (ψ i) (ψ k) ↔ Tdel.Adj i k!
  have hind : ∀ i : Fin n, ∀ k : Fin n, G.Adj (ψ i) (ψ k) ↔ Tdel.Adj i k := by
    refine fin_strong_ind fun i ih => ?_
    · -- Substep 4a: G.neighborFinset (ψ i) ⊆ (Tdel.neighborFinset i).image ψ
      have hsub : G.neighborFinset (ψ i) ⊆ (Tdel.neighborFinset i).image ψ := by
        intro v hv
        have hadjG : G.Adj (ψ i) v := (G.mem_neighborFinset _ _).mp hv
        let k : Fin n := ψ.symm v
        have hvk : ψ k = v := ψ.apply_symm_apply v
        rw [← hvk] at hadjG ⊢
        refine Finset.mem_image.mpr ⟨k, (Tdel.mem_neighborFinset i k).mpr ?_, rfl⟩
        -- Since G.Adj (ψ i) (ψ k), f (ψ i) and f (ψ k) share a vertex in T!
        have hnd := hf_adm (ψ i) (ψ k) hadjG
        rw [hpsi_val i, hpsi_val k, Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hx1, hx2⟩ := hnd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        have hki : k ≠ i := fun h => G.loopless.irrefl _ (h ▸ hadjG)
        rcases hx1 with rfl | rfl
        · -- b (parT i) ∈ {b (parT k), b k.succ}
          rcases hx2 with hpar_eq | hsucc_eq
          · -- parT i = parT k (siblings!)
            have hpar_eq' : parT i = parT k := b.injective (Fin.ext hpar_eq)
            by_cases hi0 : i.val = 0
            · have hi_eq : i = 0 := Fin.ext hi0
              subst hi_eq
              rw [hparT_zero] at hpar_eq'
              have hk0 : k.val = 0 := by
                by_contra hpos
                exact hparT_pos_ne_zero k (by omega) hpar_eq'.symm
              exact absurd (Fin.ext hk0) hki
            · have hne0 : parT i ≠ 0 := hparT_pos_ne_zero i (by omega)
              let p : Fin n := (parT i).pred hne0
              have hp_succ : p.succ = parT i := Fin.succ_pred _ hne0
              have hp_lt : p < i := Fin.succ_lt_succ_iff.mp (hp_succ.symm ▸ (hparT_spec i).1)
              have hTpi : Tdel.Adj p i := by
                change T.Adj (b p.succ) (b i.succ)
                rw [hp_succ]; exact (hparT_spec i).2
              have hTpk : Tdel.Adj p k := by
                change T.Adj (b p.succ) (b k.succ)
                rw [hp_succ, hpar_eq']; exact (hparT_spec k).2
              have hGpi : G.Adj (ψ p) (ψ i) := (ih p hp_lt i).mpr hTpi
              have hGpk : G.Adj (ψ p) (ψ k) := (ih p hp_lt k).mpr hTpk
              -- Triangle ψ p — ψ i — ψ k — ψ p in the tree G: contradiction!
              have hcyc : (SimpleGraph.Walk.cons hGpi
                (SimpleGraph.Walk.cons hadjG
                  (SimpleGraph.Walk.cons hGpk.symm SimpleGraph.Walk.nil))).IsCycle :=
                { isCircuit :=
                    { edges_nodup := by
                        simp [G.ne_of_adj hGpi, G.ne_of_adj hadjG, G.ne_of_adj hGpk,
                              (G.ne_of_adj hGpi).symm, (G.ne_of_adj hGpk).symm]
                      ne_nil := by simp }
                  support_nodup := by
                    simp [G.ne_of_adj hadjG, (G.ne_of_adj hGpi).symm, (G.ne_of_adj hGpk).symm] }
              exact absurd hcyc (hG.isAcyclic _)
          · -- b (parT i) = b k.succ, so T.Adj (b k.succ) (b i.succ)
            have heq : parT i = k.succ := b.injective (Fin.ext hsucc_eq)
            change T.Adj (b i.succ) (b k.succ)
            rw [← heq]; exact (hparT_spec i).2.symm
        · -- b i.succ ∈ {b (parT k), b k.succ}
          rcases hx2 with hpar_eq | hsucc_eq
          · have heq : i.succ = parT k := b.injective (Fin.ext hpar_eq)
            change T.Adj (b i.succ) (b k.succ)
            rw [heq]; exact (hparT_spec k).2
          · exact absurd (Fin.succ_injective _ (b.injective (Fin.ext hsucc_eq.symm))) hki
      have hdeg_le : G.degree (ψ i) ≤ Tdel.degree i := by
        calc G.degree (ψ i) = (G.neighborFinset (ψ i)).card := rfl
          _ ≤ ((Tdel.neighborFinset i).image ψ).card := Finset.card_le_card hsub
          _ = Tdel.degree i := Finset.card_image_of_injective _ ψ.injective
      -- Substep 4b: Prove G.degree (ψ i) = Tdel.degree i!
      have hdeg_eq : G.degree (ψ i) = Tdel.degree i := by
        by_cases hi0 : i.val = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          subst hi_eq
          have hpos : 1 ≤ G.degree (ψ 0) := by
            have hne : ∃ w : Fin n, w ≠ ψ 0 := by
              by_cases hv : (ψ 0).val = 0
              · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
              · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            obtain ⟨w, hw⟩ := hne
            obtain ⟨p⟩ := hG.connected (ψ 0) w
            cases p with
            | nil => exact absurd rfl hw
            | @cons _ u _ hadj _ => exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hadj⟩
          omega
        · -- i ≥ 1: if G.degree (ψ i) < Tdel.degree i, build a rooted order of G beating minDegSeq T!
          by_contra hne_deg
          have hdeg_lt : G.degree (ψ i) < Tdel.degree i := lt_of_le_of_ne hdeg_le hne_deg
          -- First: G.dist (ψ 0) (ψ j) = Tdel.dist 0 j for all j ≤ i!
          have hdist_pre : ∀ j : Fin n, j ≤ i → G.dist (ψ 0) (ψ j) = Tdel.dist 0 j := by
            refine fin_strong_ind fun j ihj hji => ?_
            · by_cases hj0 : j.val = 0
              · have : j = 0 := Fin.ext hj0; subst this; simp
              · have hne0 : parT j ≠ 0 := hparT_pos_ne_zero j (by omega)
                let p : Fin n := (parT j).pred hne0
                have hp_succ : p.succ = parT j := Fin.succ_pred _ hne0
                have hp_lt_j : p < j := Fin.succ_lt_succ_iff.mp (hp_succ.symm ▸ (hparT_spec j).1)
                have hp_lt_i : p < i := lt_of_lt_of_le hp_lt_j hji
                have hTpj : Tdel.Adj p j := by
                  change T.Adj (b p.succ) (b j.succ); rw [hp_succ]; exact (hparT_spec j).2
                have hGpj : G.Adj (ψ p) (ψ j) := (ih p hp_lt_i j).mpr hTpj
                have hdist_p := ihj p hp_lt_j (le_of_lt hp_lt_i)
                have hTdist : Tdel.dist 0 p + 1 = Tdel.dist 0 j := by
                  have h1 := hTdel_dist p
                  have h2 := hTdel_dist j
                  have hle_b : T.dist (b 0) (b p.succ) ≤ T.dist (b 0) (b j.succ) :=
                    hb_ord p.succ j.succ (Fin.succ_le_succ_iff.mpr (le_of_lt hp_lt_j))
                  rcases dist_adj_ne_of_isTree hT (b 0) (b p.succ) (b j.succ) hTpj with h | h <;> omega
                -- Could G.dist (ψ 0) (ψ j) + 1 = G.dist (ψ 0) (ψ p)?
                -- NO! Because then the predecessor of ψ p on the path from ψ 0 would be ψ j,
                -- Wait: simpler — look at the path from ψ 0 to ψ j in G!
                -- Since ψ j is adjacent to ψ p and G.dist (ψ 0) (ψ j) = G.dist (ψ 0) (ψ p) ± 1:
                -- if G.dist (ψ 0) (ψ j) + 1 = G.dist (ψ 0) (ψ p), then ψ j is on the path from ψ 0 to ψ p;
                -- by strong induction, the path from ψ 0 to ψ p ONLY visits vertices < p (wait: every vertex on it has strictly smaller distance, hence < p? NO, just take the unique path in Tdel from 0 to p — ALL its vertices are ≤ p < j, so by ih it maps to a path in G from ψ 0 to ψ p of length Tdel.dist 0 p NOT containing ψ j!!).
                have hpath_G_p : ∃ q : G.Walk (ψ 0) (ψ p), q.IsPath ∧ q.length = Tdel.dist 0 p ∧ ψ j ∉ q.support := by
                  -- Construct path from 0 to p in Tdel by walking up parT (all vertices ≤ p < j!)
                  have hup : ∀ x : Fin n, x ≤ p →
                      ∃ q : G.Walk (ψ 0) (ψ x), q.IsPath ∧ q.length = Tdel.dist 0 x ∧
                        ∀ z ∈ q.support, (ψ.symm z) ≤ x := by
                    refine fin_strong_ind fun x ihx hxp => ?_
                    · by_cases hx0 : x.val = 0
                      · have : x = 0 := Fin.ext hx0; subst this
                        refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, fun z hz => by simp at hz; subst hz; simp⟩
                      · have hxne0 : parT x ≠ 0 := hparT_pos_ne_zero x (by omega)
                        let px : Fin n := (parT x).pred hxne0
                        have hpx_succ : px.succ = parT x := Fin.succ_pred _ hxne0
                        have hpx_lt : px < x := Fin.succ_lt_succ_iff.mp (hpx_succ.symm ▸ (hparT_spec x).1)
                        have hpx_lt_i : px < i := lt_of_lt_of_le (lt_of_lt_of_le hpx_lt hxp) (le_of_lt hp_lt_i)
                        obtain ⟨q0, hq0_path, hq0_len, hq0_le⟩ := ihx px hpx_lt (le_of_lt (lt_of_lt_of_le hpx_lt hxp))
                        have hTpx : Tdel.Adj px x := by
                          change T.Adj (b px.succ) (b x.succ); rw [hpx_succ]; exact (hparT_spec x).2
                        have hGpx : G.Adj (ψ px) (ψ x) := (ih px hpx_lt_i x).mpr hTpx
                        have hnotmem : ψ x ∉ q0.support := fun hmem => by
                          have := hq0_le (ψ x) hmem
                          rw [ψ.symm_apply_apply] at this
                          exact not_le_of_gt hpx_lt this
                        have hTd : Tdel.dist 0 px + 1 = Tdel.dist 0 x := by
                          have h1 := hTdel_dist px; have h2 := hTdel_dist x
                          have hle_b := hb_ord px.succ x.succ (Fin.succ_le_succ_iff.mpr (le_of_lt hpx_lt))
                          rcases dist_adj_ne_of_isTree hT (b 0) (b px.succ) (b x.succ) hTpx with h | h <;> omega
                        refine ⟨q0.concat hGpx, isPath_concat_of_not_mem hq0_path hGpx hnotmem,
                          by simp [hq0_len, hTd], fun z hz => ?_⟩
                        rw [SimpleGraph.Walk.support_concat, List.mem_append] at hz
                        rcases hz with hz | hz
                        · exact le_of_lt (lt_of_le_of_lt (hq0_le z hz) hpx_lt)
                        · simp only [List.mem_singleton] at hz; subst hz; rw [ψ.symm_apply_apply]
                  obtain ⟨q, hqp, hql, hqle⟩ := hup p le_rfl
                  refine ⟨q, hqp, hql, fun hmem => ?_⟩
                  have := hqle (ψ j) hmem
                  rw [ψ.symm_apply_apply] at this
                  exact not_le_of_gt hp_lt_j this
                obtain ⟨qp, hqp_path, hqp_len, hj_not_qp⟩ := hpath_G_p
                have hcat : (qp.concat hGpj).IsPath := isPath_concat_of_not_mem hqp_path hGpj hj_not_qp
                have hlen_j := path_length_eq_dist_of_isTree hG ⟨_, hcat⟩
                simp [hqp_len, hTdist] at hlen_j
                exact hlen_j.symm
          -- Second: For every m > i, Tdel.dist 0 i ≤ G.dist (ψ 0) (ψ m)!
          have hdist_tail : ∀ m : Fin n, i < m → G.dist (ψ 0) (ψ i) ≤ G.dist (ψ 0) (ψ m) := by
            intro m hm
            obtain ⟨w, hw⟩ := (hG.connected (ψ 0) (ψ m)).exists_isPath
            have hw_len : w.length = G.dist (ψ 0) (ψ m) := path_length_eq_dist_of_isTree hG ⟨w, hw⟩
            -- Find the first vertex on w with ψ.symm z ≥ i!
            have hfirst : ∀ {u v : Fin n} (p : G.Walk u v),
                ψ.symm u < i → i ≤ ψ.symm v →
                ∃ (y x : Fin n), y < i ∧ i ≤ x ∧ G.Adj (ψ y) (ψ x) ∧
                  ψ x ∈ p.support := by
              intro u v p
              induction p with
              | nil => intro hu hv; exact absurd hv (not_le_of_gt hu)
              | @cons u z v hadj rest ihp =>
                intro hu hv
                by_cases hz : i ≤ ψ.symm z
                · refine ⟨ψ.symm u, ψ.symm z, hu, hz, ?_, by simp⟩
                  simpa using hadj
                · obtain ⟨y, x, hy, hx, hxy, hmem⟩ := ihp (lt_of_not_ge hz) hv
                  exact ⟨y, x, hy, hx, hxy, by simp [hmem]⟩
            obtain ⟨y, x, hy, hx, hGyx, hx_mem⟩ :=
              hfirst w (by rw [ψ.symm_apply_apply]; exact Fin.pos_iff_ne_zero.mpr (fun h => hi0 (congrArg Fin.val h)))
                (by rw [ψ.symm_apply_apply]; exact le_of_lt hm)
            have hTyx : Tdel.Adj y x := (ih y hy x).mp hGyx
            have hTdist_yx : Tdel.dist 0 y + 1 = Tdel.dist 0 x := by
              have h1 := hTdel_dist y; have h2 := hTdel_dist x
              have hle_b := hb_ord y.succ x.succ (Fin.succ_le_succ_iff.mpr (le_of_lt (lt_of_lt_of_le hy hx)))
              rcases dist_adj_ne_of_isTree hT (b 0) (b y.succ) (b x.succ) hTyx with h | h <;> omega
            have hGdist_x : G.dist (ψ 0) (ψ x) ≤ G.dist (ψ 0) (ψ m) := by
              have h1 : G.dist (ψ 0) (ψ x) ≤ (w.takeUntil (ψ x) hx_mem).length := SimpleGraph.dist_le _
              have h2 : (w.takeUntil (ψ x) hx_mem).length ≤ w.length := SimpleGraph.Walk.length_takeUntil_le_length _ _
              omega
            -- What is G.dist (ψ 0) (ψ x)? Since G.Adj (ψ y) (ψ x) and G.dist (ψ 0) (ψ y) = Tdel.dist 0 y,
            -- G.dist (ψ 0) (ψ x) = Tdel.dist 0 y + 1 = Tdel.dist 0 x (same path-avoidance argument as above,
            -- or even simpler: G.dist (ψ 0) (ψ x) ≥ G.dist (ψ 0) (ψ y) - 1 isn't enough; we need + 1!).
            -- Wait: all vertices on the unique path from ψ 0 to ψ y have index ≤ y < i ≤ x, so ψ x is NOT on it!
            have hnot_on_y : ∃ qy : G.Walk (ψ 0) (ψ y), qy.IsPath ∧ qy.length = Tdel.dist 0 y ∧ ψ x ∉ qy.support := by
              have hup : ∀ z : Fin n, z ≤ y →
                  ∃ q : G.Walk (ψ 0) (ψ z), q.IsPath ∧ q.length = Tdel.dist 0 z ∧
                    ∀ t ∈ q.support, (ψ.symm t) ≤ z := by
                refine fin_strong_ind fun z ihz hzy => ?_
                · by_cases hz0 : z.val = 0
                  · have : z = 0 := Fin.ext hz0; subst this
                    exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, fun t ht => by simp at ht; subst ht; simp⟩
                  · have hzne0 : parT z ≠ 0 := hparT_pos_ne_zero z (by omega)
                    let pz : Fin n := (parT z).pred hzne0
                    have hpz_succ : pz.succ = parT z := Fin.succ_pred _ hzne0
                    have hpz_lt : pz < z := Fin.succ_lt_succ_iff.mp (hpz_succ.symm ▸ (hparT_spec z).1)
                    have hpz_lt_i : pz < i := lt_of_lt_of_le (lt_of_lt_of_le hpz_lt hzy) (le_of_lt hy)
                    obtain ⟨q0, hq0_path, hq0_len, hq0_le⟩ := ihz pz hpz_lt (le_of_lt (lt_of_lt_of_le hpz_lt hzy))
                    have hTpz : Tdel.Adj pz z := by
                      change T.Adj (b pz.succ) (b z.succ); rw [hpz_succ]; exact (hparT_spec z).2
                    have hGpz : G.Adj (ψ pz) (ψ z) := (ih pz hpz_lt_i z).mpr hTpz
                    have hnotmem : ψ z ∉ q0.support := fun hmem => by
                      have := hq0_le (ψ z) hmem; rw [ψ.symm_apply_apply] at this
                      exact not_le_of_gt hpz_lt this
                    have hTd : Tdel.dist 0 pz + 1 = Tdel.dist 0 z := by
                      have h1 := hTdel_dist pz; have h2 := hTdel_dist z
                      have hle_b := hb_ord pz.succ z.succ (Fin.succ_le_succ_iff.mpr (le_of_lt hpz_lt))
                      rcases dist_adj_ne_of_isTree hT (b 0) (b pz.succ) (b z.succ) hTpz with h | h <;> omega
                    refine ⟨q0.concat hGpz, isPath_concat_of_not_mem hq0_path hGpz hnotmem,
                      by simp [hq0_len, hTd], fun t ht => ?_⟩
                    rw [SimpleGraph.Walk.support_concat, List.mem_append] at ht
                    rcases ht with ht | ht
                    · exact le_of_lt (lt_of_le_of_lt (hq0_le t ht) hpz_lt)
                    · simp only [List.mem_singleton] at ht; subst ht; rw [ψ.symm_apply_apply]
              obtain ⟨qy, hqyp, hqyl, hqyle⟩ := hup y le_rfl
              refine ⟨qy, hqyp, hqyl, fun hmem => ?_⟩
              have := hqyle (ψ x) hmem; rw [ψ.symm_apply_apply] at this
              exact not_le_of_gt (lt_of_lt_of_le hy hx) this
            obtain ⟨qy, hqyp, hqyl, hx_not_qy⟩ := hnot_on_y
            have hcat : (qy.concat hGyx).IsPath := isPath_concat_of_not_mem hqyp hGyx hx_not_qy
            have hlen_x := path_length_eq_dist_of_isTree hG ⟨_, hcat⟩
            have hGdist_x_eq : G.dist (ψ 0) (ψ x) = Tdel.dist 0 x := by
              simp [hqyl, hTdist_yx] at hlen_x; exact hlen_x.symm
            have hTdist_ix : Tdel.dist 0 i ≤ Tdel.dist 0 x := by
              have h1 := hTdel_dist i; have h2 := hTdel_dist x
              have hle_b := hb_ord i.succ x.succ (Fin.succ_le_succ_iff.mpr hx)
              omega
            rw [hdist_pre i le_rfl]
            omega
          -- Third: Build rooted order a of G agreeing with ψ on 0..i!
          obtain ⟨a, ha_ord, ha_pre⟩ := exists_rootedOrder_extending G ψ i
            (fun x y hx hy hxy => by
              rw [hdist_pre x hx, hdist_pre y hy]
              have h1 := hTdel_dist x; have h2 := hTdel_dist y
              have hle_b := hb_ord x.succ y.succ (Fin.succ_le_succ_iff.mpr hxy)
              omega)
            hdist_tail
          -- Compare 1 :: 2 :: (degSeq G a).tail with degSeq T b = minDegSeq T hT!
          have ha_deg_zero : G.degree (a 0) = 1 := by
            rw [ha_pre 0 (Fin.zero_le i)]
            have h0_adj : ∀ k : Fin n, G.Adj (ψ 0) (ψ k) ↔ Tdel.Adj 0 k :=
              ih 0 (Fin.pos_iff_ne_zero.mpr (fun h => hi0 (congrArg Fin.val h)))
            have hcard : (G.neighborFinset (ψ 0)).card = (Tdel.neighborFinset 0).card := by
              refine Finset.card_bij (fun v _ => ψ.symm v)
                (fun v hv => (Tdel.mem_neighborFinset 0 _).mpr ((h0_adj _).mp (by simpa using (G.mem_neighborFinset _ _).mp hv)))
                (fun v₁ _ v₂ _ h => ψ.symm.injective h)
                (fun k hk => ⟨ψ k, (G.mem_neighborFinset _ _).mpr ((h0_adj k).mpr ((Tdel.mem_neighborFinset 0 k).mp hk)), ψ.symm_apply_apply k⟩)
            change (G.neighborFinset (ψ 0)).card = 1
            rw [hcard]; exact hTdel_deg_zero
          have hle_G : minDegSeq G hG ≤ degSeq G a := minDegSeq_le hG ha_ord
          have hhead_G : (minDegSeq G hG)[0]'(by obtain ⟨c, _, hc⟩ := exists_min_rootedOrder hG; rw [← hc, degSeq_length]; omega) =
              (degSeq G a)[0]'(by rw [degSeq_length]; omega) := by
            rw [minDegSeq_head_eq_one hG hn, degSeq_getElem G a 0 (by omega)]
            exact ha_deg_zero.symm
          have htail_le : 1 :: 2 :: (minDegSeq G hG).tail ≤ 1 :: 2 :: (degSeq G a).tail :=
            list_cons_le_cons (list_cons_le_cons (list_tail_le_of_le_of_head_eq hle_G
              (by obtain ⟨c, _, hc⟩ := exists_min_rootedOrder hG; rw [← hc, degSeq_length]; omega)
              (by rw [degSeq_length]; omega) hhead_G))
          have hlt_T : 1 :: 2 :: (degSeq G a).tail < degSeq T b := by
            refine list_lt_of_prefix_eq_lt (i.val + 1) _ _
              (by simp [degSeq_length]; omega) (by rw [degSeq_length]; omega) ?_ ?_
            · intro j hj
              rw [degSeq_getElem T b j (by omega)]
              cases j with
              | zero => exact hdeg_b0.symm
              | succ j' =>
                cases j' with
                | zero => exact hdeg_b1.symm
                | succ r =>
                  simp only [List.getElem_cons_succ, List.getElem_tail]
                  rw [degSeq_getElem G a (r + 1) (by omega)]
                  have hr_lt_i : (⟨r + 1, by omega⟩ : Fin n) < i := by
                    change r + 1 < i.val; omega
                  rw [ha_pre ⟨r + 1, by omega⟩ (le_of_lt hr_lt_i)]
                  have hdeg_r : G.degree (ψ ⟨r + 1, by omega⟩) = Tdel.degree ⟨r + 1, by omega⟩ := by
                    have hradj := ih ⟨r + 1, by omega⟩ hr_lt_i
                    refine Finset.card_bij (fun v _ => ψ.symm v)
                      (fun v hv => (Tdel.mem_neighborFinset _ _).mpr ((hradj _).mp (by simpa using (G.mem_neighborFinset _ _).mp hv)))
                      (fun v₁ _ v₂ _ h => ψ.symm.injective h)
                      (fun k hk => ⟨ψ k, (G.mem_neighborFinset _ _).mpr ((hradj k).mpr ((Tdel.mem_neighborFinset _ k).mp hk)), ψ.symm_apply_apply k⟩)
                  rw [hdeg_r, hTdel_deg_pos ⟨r + 1, by omega⟩ (by simp)]
                  rfl
            · rw [degSeq_getElem T b (i.val + 1) (by omega)]
              have hi_ge1 : 1 ≤ i.val := by omega
              obtain ⟨r, hr⟩ : ∃ r, i.val = r + 1 := ⟨i.val - 1, by omega⟩
              simp only [hr, List.getElem_cons_succ, List.getElem_tail]
              rw [degSeq_getElem G a (r + 1) (by omega)]
              have hi_fin : (⟨r + 1, by omega⟩ : Fin n) = i := Fin.ext hr.symm
              rw [hi_fin, ha_pre i le_rfl]
              have hfin_succ : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
              rw [hfin_succ, ← hTdel_deg_pos i (by omega)]
              exact hdeg_lt
          rw [hb_min] at hlt_T
          exact not_lt_of_ge (hle.trans htail_le) hlt_T
      -- Substep 4c: Equality of card + subset gives equality of neighbor sets!
      have heq_nf : G.neighborFinset (ψ i) = (Tdel.neighborFinset i).image ψ := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_image_of_injective _ ψ.injective]
        exact le_of_eq hdeg_eq.symm
      intro k
      have := Finset.ext_iff.mp heq_nf (ψ k)
      simp only [G.mem_neighborFinset, Finset.mem_image, Tdel.mem_neighborFinset, ψ.injective.eq_iff, exists_eq_right] at this
      exact this
  exact ⟨{ toEquiv := ψ.symm
           map_rel_iff' := by
             intro u v
             have := (hind (ψ.symm u) (ψ.symm v)).symm
             simpa using this }⟩

lemma iso_of_admSeries_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hH : H.IsTree) (hadm : admSeries G = admSeries H) :
    Nonempty (G ≃g H) := by
  by_cases hn : n ≤ 2
  · exact iso_of_isTree_le_two hG hH hn
  · push Not at hn
    have : NeZero n := ⟨by omega⟩
    have hn2 : 2 ≤ n := le_of_lt hn
    -- All admissible trees for G and H are identical!
    have hadm_iff : ∀ T : SimpleGraph (Fin (n + 1)), IsAdmTree G T ↔ IsAdmTree H T := fun T => by
      simp [IsAdmTree, hadm]
    -- Choose T₀ ∈ admTrees G minimizing minDegSeq
    let admSet : Finset (SimpleGraph (Fin (n + 1))) := Finset.univ.filter (IsAdmTree G)
    obtain ⟨T_G, hT_G, hAdm_G, hle_G⟩ := exists_admTree_le hG hn2
    have hadm_ne : admSet.Nonempty := ⟨T_G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdm_G⟩⟩
    let seqs : Finset (List ℕ) :=
      admSet.attach.image (fun T => minDegSeq T.val (Finset.mem_filter.mp T.property).2.1)
    let minVal : List ℕ := seqs.min' (hadm_ne.attach.image _)
    have hmem_min : minVal ∈ seqs := Finset.min'_mem seqs (hadm_ne.attach.image _)
    obtain ⟨⟨T₀, hT₀_mem⟩, _, hT₀_min⟩ := Finset.mem_image.mp hmem_min
    have hAdm₀_G : IsAdmTree G T₀ := (Finset.mem_filter.mp hT₀_mem).2
    have hAdm₀_H : IsAdmTree H T₀ := (hadm_iff T₀).mp hAdm₀_G
    have hT₀ : T₀.IsTree := hAdm₀_G.1
    have hT₀_le_G : minDegSeq T₀ hT₀ ≤ 1 :: 2 :: (minDegSeq G hG).tail := by
      have hle1 : minVal ≤ minDegSeq T_G hT_G :=
        Finset.min'_le seqs _ (Finset.mem_image.mpr
          ⟨⟨T_G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdm_G⟩⟩, Finset.mem_attach _ _, rfl⟩)
      rw [← hT₀_min] at hle1
      exact hle1.trans hle_G
    obtain ⟨T_H, hT_H, hAdm_H, hle_H⟩ := exists_admTree_le hH hn2
    have hT₀_le_H : minDegSeq T₀ hT₀ ≤ 1 :: 2 :: (minDegSeq H hH).tail := by
      have hle1 : minVal ≤ minDegSeq T_H hT_H :=
        Finset.min'_le seqs _ (Finset.mem_image.mpr
          ⟨⟨T_H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadm_iff T_H).mpr hAdm_H⟩⟩, Finset.mem_attach _ _, rfl⟩)
      rw [← hT₀_min] at hle1
      exact hle1.trans hle_H
    obtain ⟨b, hb_ord, hb_min⟩ := exists_min_rootedOrder hT₀
    obtain ⟨eG⟩ := iso_of_min_admTree hG hn2 hT₀ b hb_ord hb_min hAdm₀_G hT₀_le_G
    obtain ⟨eH⟩ := iso_of_min_admTree hH hn2 hT₀ b hb_ord hb_min hAdm₀_H hT₀_le_H
    exact ⟨eG.trans eH.symm⟩

end OMA.P_arxiv_2409_20478

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_20478.main := by
  intro n m G H hG hH
  constructor
  · intro heq
    have hnm : n = m := OMA.P_arxiv_2409_20478.card_eq_of_kneserChromatic_eq heq
    subst hnm
    have hadm := OMA.P_arxiv_2409_20478.admSeries_eq_of_kneserChromatic_eq hG hH heq
    exact OMA.P_arxiv_2409_20478.iso_of_admSeries_eq hG hH hadm
  · rintro ⟨e⟩
    exact OMA.P_arxiv_2409_20478.kneserChromatic_of_iso e
