module

public import CoreLean.LABoxTermBg
public import CoreLean.WilsonLoop.Core.StepRegions
public import CoreLean.WilsonLoop.Core.DomainTerms
public import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm
public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Core.ShortBox

@[expose] public section

/-!
# The old terms of a step — `def:old-terms`

The regular terms and the counterterms of the action of a density (`TermAction.regularPart`, Core `def:density`(ii)) are the old terms of a step in the
sense of `def:old-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), whose geometry and potentials Section 11 treats.

## Main definitions

* `Label.oldTermData`: the data of the old terms of a step from a label `ℓ` of the order `n`: the sets `Λ_j` of the label, the points of `T^{(j)}` in
  `Λ_j^{∼-1}`, and the cut-off functions `φ_j`, for the sequence of domains of the label of the step.

## Main statements

* `RetainedSmallField.old_sum`: the sum of the old terms is `Σ_j (Σ_{z ∈ 𝒵_j} 𝐄^{(j)}(Λ_j, U, z) - β_j A(φ_j, U))`.
* `Label.regularPart_eq_oldTerms`: the regular part of the action of a term is the sum of the old terms at `U` minus the sum at `1`, for the two families.
* `Label.step_Ω_succ_subset_innerΛ`: `Ω_{j+1} ⊂ Λ_j^{∼-1}` for the label of a step from a nested label.

## References

* Core, `def:old-terms`, `def:density`(ii), `eq:regular-sum`.
-/

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {n : ℕ}

open Classical in
/-- `A(φ, U) = Σ_{z ∈ T^{(j)}} A(φ h^{(j)}_z, U)`, since `Σ_z h^{(j)}_z = 1`. -/
theorem actionW_eq_sum_mul_hBase {j : ℕ} (hj : j ≤ S.k) (φ : Site (SequenceAverages.N0 S) → ℝ) (U : Config N (SequenceAverages.N0 S)) :
    actionW φ U = ∑ z ∈ Finset.univ.filter fun z : Site (SequenceAverages.N0 S) ↦ Blocks.InLat S.L j z, actionW (fun x ↦ φ x * hBase S.L j z x) U := by
  have hN0 : SequenceAverages.N0 S = 2 * S.L ^ (S.mT + S.k) := SequenceAverages.N0_eq S
  have hone : ∀ x : Site (SequenceAverages.N0 S),
      ∑ z ∈ Finset.univ.filter fun z : Site (SequenceAverages.N0 S) ↦ Blocks.InLat S.L j z, hBase S.L j z x = 1 := fun x ↦
    hBase_sum_one S.Lpos (by rw [hN0]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) 2)
      (by rw [hN0]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right S.Lpos (by omega))) x
  have e : ∀ φ' : Site (SequenceAverages.N0 S) → ℝ, actionW φ' U =
      ∑ x, ((φ' x : ℝ) : ℂ) * (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then actionTerm U μ ν x else 0) := by
    intro φ'
    unfold actionW
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [e φ, Finset.sum_congr rfl fun z _ ↦ e _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, hone x, mul_one]

/-- The triples of the scale `j` about the point `z`. -/
private def tripΛ {n : ℕ} (D : OldTermData S n) (j : ℕ) (z : Tor (ellT S.L S.mT)) : Set (OldTerm S) :=
  (fun X ↦ OldTerm.triple j X z) '' {X | IsLocDomain S j X ∧ z ∈ X ∧ X ⊆ D.Λ j}

/-- The pairs of the scale `j`. -/
private def pairsΛ {n : ℕ} (D : OldTermData S n) (j : ℕ) : Set (OldTerm S) :=
  (fun z : Site (SequenceAverages.N0 S) ↦ OldTerm.pair (S := S) j z) '' {z | Blocks.InLat S.L j z ∧ ∃ x, D.φ j x * hBase S.L j z x ≠ 0}

/-- **The sum of the old terms** (Core, `def:old-terms`): `Σ_τ 𝐄_τ(U) = Σ_{j=1}^n (Σ_{z ∈ 𝒵_j} 𝐄^{(j)}(Λ_j, U, z) - β_j A(φ_j, U))`, with the sums
`eq:regular-sum` over the domains in `Λ_j`. On the torus this is `old_sum_torus`. -/
theorem old_sum (hG : G.LieInput) (hn : n ≤ S.k) (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (U : Config N (SequenceAverages.N0 S)) :
    ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), τ.value hG D E β U =
      ∑ j ∈ Finset.Icc 1 n, (∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ D.Zs j), regularSum hG j (E j) (D.Λ j) U z - (β j : ℂ) * actionW (D.φ j) U) := by
  classical
  have hset : {τ : OldTerm S | τ.Mem D} = ⋃ j ∈ (Finset.Icc 1 n : Set ℕ), ((⋃ z ∈ D.Zs j, tripΛ D j z) ∪ pairsΛ D j) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
    constructor
    · intro hτ
      rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
        exact ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩), Or.inl ⟨z, h3, X, ⟨h4, h5, h6⟩, rfl⟩⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hτ
        exact ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩), Or.inr ⟨z, ⟨h3, h4⟩, rfl⟩⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
      rcases h with ⟨z, hz, X, ⟨h4, h5, h6⟩, rfl⟩ | ⟨z, ⟨h3, h4⟩, rfl⟩
      · exact ⟨h1, h2, hz, h4, h5, h6⟩
      · exact ⟨h1, h2, h3, h4⟩
  have hft : ∀ j ∈ (Finset.Icc 1 n : Set ℕ), ∀ z, (tripΛ D j z).Finite := fun j hj z ↦
    ((locDomains_finite S ((Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).2.trans hn)).subset
      (fun X (hX : X ∈ {X | IsLocDomain S j X ∧ z ∈ X ∧ X ⊆ D.Λ j}) ↦ hX.1)).image _
  have hfT : ∀ j ∈ (Finset.Icc 1 n : Set ℕ), (D.Zs j).Finite := fun j hj ↦
    (S.finite_TL ((Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).2.trans hn)).subset fun z hz ↦ (D.Zs_sub j hz).1
  have hfp : ∀ j, (pairsΛ D j).Finite := fun j ↦ (Set.toFinite _).image _
  have hfU : ∀ j ∈ (Finset.Icc 1 n : Set ℕ), (⋃ z ∈ D.Zs j, tripΛ D j z).Finite := fun j hj ↦
    (hfT j hj).biUnion fun z _ ↦ hft j hj z
  have hscale : ∀ j, ∀ τ ∈ (⋃ z ∈ D.Zs j, tripΛ D j z) ∪ pairsΛ D j, τ.scale = j := by
    intro j τ hτ
    simp only [Set.mem_iUnion, Set.mem_union] at hτ
    rcases hτ with ⟨z, -, X, -, rfl⟩ | ⟨z, -, rfl⟩ <;> rfl
  have h0 : ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), τ.value hG D E β U = ∑ᶠ τ ∈ {τ : OldTerm S | τ.Mem D}, τ.value hG D E β U := rfl
  rw [h0, hset, finsum_mem_biUnion (fun i _ j _ hij ↦ Set.disjoint_left.2 fun τ h1 h2 ↦
    hij ((hscale i τ h1).symm.trans (hscale j τ h2))) (Finset.finite_toSet _) fun j hj ↦ (hfU j hj).union (hfp j)]
  refine (finsum_mem_coe_finset _ _).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjc : j ∈ (Finset.Icc 1 n : Set ℕ) := Finset.mem_coe.2 hj
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
  rw [finsum_mem_union (Set.disjoint_left.2 fun τ h1 h2 ↦ ?_) (hfU j hjc) (hfp j), sub_eq_add_neg]
  · refine congrArg₂ (· + ·) ?_ ?_
    · rw [finsum_mem_biUnion (fun z _ z' _ hz ↦ Set.disjoint_left.2 fun τ h1 h2 ↦ ?_) (hfT j hjc) fun z _ ↦ hft j hjc z]
      · refine finsum_congr fun z ↦ finsum_congr fun _ ↦ ?_
        unfold tripΛ
        rw [finsum_mem_image fun X _ X' _ h ↦ (OldTerm.triple.inj h).2.1]
        rfl
      · obtain ⟨X, -, rfl⟩ := h1
        obtain ⟨X', -, h⟩ := h2
        exact hz (OldTerm.triple.inj h).2.2.symm
    · unfold pairsΛ
      rw [finsum_mem_image fun z _ z' _ h ↦ (OldTerm.pair.inj h).2]
      have hzero : ∀ z : Site (SequenceAverages.N0 S), (OldTerm.pair (S := S) j z).value hG D E β U ≠ 0 → ∃ x, D.φ j x * hBase S.L j z x ≠ 0 := by
        intro z hz
        by_contra h
        push Not at h
        refine hz ?_
        change -(β j : ℂ) * actionW (fun x ↦ D.φ j x * hBase S.L j z x) U = 0
        simp only [actionW, h, Complex.ofReal_zero, zero_mul, ite_self, Finset.sum_const_zero, mul_zero]
      have hS := finsum_mem_inter_support_eq' (fun z : Site (SequenceAverages.N0 S) ↦ (OldTerm.pair (S := S) j z).value hG D E β U)
        {z | Blocks.InLat S.L j z ∧ ∃ x, D.φ j x * hBase S.L j z x ≠ 0} {z | Blocks.InLat S.L j z} fun z hz ↦ by
          rw [Set.mem_ofPred, Set.mem_ofPred]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hzero z hz⟩⟩
      rw [hS,
        show {z : Site (SequenceAverages.N0 S) | Blocks.InLat S.L j z} =
          ((Finset.univ.filter fun z : Site (SequenceAverages.N0 S) ↦ Blocks.InLat S.L j z : Finset _) : Set _) from Set.ext fun z ↦ by simp,
        finsum_mem_coe_finset, actionW_eq_sum_mul_hBase (hjn.trans hn), Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ neg_mul _ _
  · simp only [Set.mem_iUnion] at h1
    obtain ⟨z, -, X, -, rfl⟩ := h1
    obtain ⟨z', -, h⟩ := h2
    change OldTerm.pair j z' = OldTerm.triple j X z at h
    cases h

end RetainedSmallField

namespace WilsonLoop

open Lattices RetainedSmallField CubeGrid Finset SupportCont

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- A label is *nested* if `Ω_{j+1} ⊂ Λ_j^{∼-1}` for `j < n`, with the operation of `𝗋_j` (Core, `def:density`(i), `def:old-terms`: the set of the points of
`T^{(j)}` in `Λ_j^{∼-1}` contains those of `Ω_{j+1}`). The labels which the steps and the operations form are nested (`Label.Formation.isNested`). They need not
be separated: an operation leaves the distance `M R_n a_n` between a treated component and the rest of `Z_n`. -/
def IsNested (ℓ : Label C n) : Prop :=
  ∀ j (hj : j < n), ℓ.Ω (j + 1) ⊆ ℓ.innerΛ j (hj.le.trans ℓ.ord_le)

/-- **`Ω_{j+1} ⊂ Λ_j^{∼-1}` for the label of a step** (Core, `def:density`(i), `def:old-terms`): for `j < n` by the old label, and for `j = n` because the points
of `Ω_{n+1}` are at a distance of at least `8 M R_{n+1} a_{n+1}` from the complement of `Λ_n`, and the cubes of `𝗋_n` have a side of at most
`M R_{n+1} a_{n+1}`. -/
theorem step_Ω_succ_subset_innerΛ (h : ℓ.IsNested) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {j : ℕ} (hj : j ≤ n) :
    (ℓ.step σ hLR).Ω (j + 1) ⊆ ℓ.innerΛ j (hj.trans ℓ.ord_le) := by
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [ℓ.step_Ω_of_ne σ hLR (by omega)]
    exact h j hjn
  obtain rfl : j = n := le_antisymm hj hjn
  refine subset_shrinkSites_of_distGE (r := 1) ?_
  have hside : (1 + 1) * (C.r j (hj.trans ℓ.ord_le)).side ≤ 8 * C.M * C.R (j + 1) * C.L ^ (j + 1) := by
    have h2 := C.M_mul_R_mul_pow_le (Nat.le_succ j) (show j + 1 ≤ C.k by omega)
    rw [C.r_side]
    calc (1 + 1) * (C.M * C.R j * C.L ^ j) ≤ 8 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) := Nat.mul_le_mul (by norm_num) h2
      _ = 8 * C.M * C.R (j + 1) * C.L ^ (j + 1) := by ring
  rw [ℓ.step_Ω_succ σ hLR]
  exact (ℓ.distGE_Z_of_mem_newRegions σ.region.2).mono hside Subset.rfl Subset.rfl

open Classical in
/-- **The data of the old terms of a step** (Core, `def:old-terms`), for the sequence of domains of the label of the step: the sets `Λ_j` of the old
label, the points of `T^{(j)}` in `Λ_j^{∼-1}`, over which the sums of `def:density`(ii) run, and the cut-off functions `φ_j` of the term. At the scales
which carry no old term, `j = 0` and `j > n`, the function is the indicator function of `Λ_j`. -/
def oldTermData (h : ℓ.IsNested) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (φ j)) (Nt : ℕ) : OldTermData (ℓ.step σ hLR).toDomainSeq.toSeqDom n where
  Λ j := C.toTorus (ℓ.Λ j)
  Λ_sub j _ hj := ⟨Scales.toTorus_mono ((step_Ω_succ_subset_innerΛ h σ hLR hj).trans (shrinkSites_subset _ _)),
    Scales.toTorus_mono (by
      change ℓ.Λ j ⊆ (ℓ.step σ hLR).Ω j
      rw [ℓ.step_Ω_of_ne σ hLR (by omega)]
      exact ℓ.Λ_subset_Ω j)⟩
  Zs j := {z | z ∈ (ℓ.step σ hLR).toDomainSeq.toSeqDom.TL j ∧ ∃ hj : j ≤ n, z ∈ C.toTorus (ℓ.innerΛ j (hj.trans ℓ.ord_le))}
  Zs_sub j := by
    rintro z ⟨hz, hj, hzΛ⟩
    exact ⟨hz, Scales.toTorus_mono (shrinkSites_subset _ _) hzΛ⟩
  Zs_contains j := by
    rintro z ⟨hz, hzΩ⟩
    rcases Nat.lt_or_ge n j with hj | hj
    · have h0 : (ℓ.step σ hLR).toDomainSeq.Ω (j + 1) = ∅ := (ℓ.step σ hLR).Ω_of_lt _ (by omega)
      have h2 : z ∈ C.toTorus ((ℓ.step σ hLR).toDomainSeq.Ω (j + 1)) := hzΩ
      rw [h0, Scales.toTorus_empty] at h2
      exact absurd h2 (Set.notMem_empty z)
    · exact ⟨hz, hj, Scales.toTorus_mono (step_Ω_succ_subset_innerΛ h σ hLR hj) hzΩ⟩
  φ j x := if 1 ≤ j ∧ j ≤ n then φ j (x.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0.symm) else
    if x.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0.symm ∈ ℓ.Λ j then 1 else 0
  φ_mem j x := by
    split_ifs with h1
    · exact ⟨(hφ j (h1.2.trans ℓ.ord_le) h1.1 h1.2).nonneg _, (hφ j (h1.2.trans ℓ.ord_le) h1.1 h1.2).le_one _⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  φ_out j x hx := by
    have hx' : x.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0.symm ∉ ℓ.Λ j := fun h2 ↦ hx (by
      rw [DomainSeq.ef_eq_emb]
      exact Scales.emb_mem_toTorus.2 h2)
    split_ifs with h1
    · exact (hφ j (h1.2.trans ℓ.ord_le) h1.1 h1.2).eq_zero _ hx'
    · rfl
  φ_one j x hx := by
    replace hx := (DomainSeq.ef_mem_toSeqDom_Ω _).1 hx
    split_ifs with h1 h2
    · exact (hφ j (h1.2.trans ℓ.ord_le) h1.1 h1.2).eq_one _ (step_Ω_succ_subset_innerΛ h σ hLR h1.2 hx)
    · rfl
    · refine absurd ?_ h2
      rcases Nat.lt_or_ge n j with hj | hj
      · rw [show (ℓ.step σ hLR).toDomainSeq.Ω (j + 1) = ∅ from (ℓ.step σ hLR).Ω_of_lt _ (by omega)] at hx
        exact absurd hx (notMem_empty _)
      · exact shrinkSites_subset _ _ (step_Ω_succ_subset_innerΛ h σ hLR hj hx)
  Nt := Nt

end Label

/-! ### The families of the regular terms -/

section Families

variable {N : ℕ} [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R)

/-- The pair of a configuration and its current on a set of the torus, read on the bonds of the sites, is the pair of the configuration there. -/
theorem pairOnEquiv_symm_currentPair {G : GaugeGroup N} (hG : G.LieInput) {X : Finset (Site C.size)} {X' : Set (Tor (ellT C.L C.mT))}
    (hX : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' (X : Set (Site C.size))) (U : Config N C.size) :
    (pairOnEquiv hX).symm (currentPair D.toSeqDom hG X' (U.cast D.size_eq_N0)) = PairOn.ofCurrent (PairConcrete.aC D.toSeqDom) hG X U := by
  refine PairOn.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
  · exact Config.cast_apply_cast D.size_eq_N0 U b.1.1 b.1.2
  · exact current_cast D.size_eq_N0 _ hG U b.1.1 b.1.2

/-- **The families of regular terms of a density on the sets of the torus** (Core, `def:old-terms`): at a scale `1 ≤ j ≤ k` the term of a domain of
`𝐃_j` is the term of its cubes (`CubeSystem.domainTerm`), at a point `z` of `T^{(j)}` that of the cell with the centre `z`; the other terms are `0`. -/
def regularTermFamily (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) : ℕ → TermFamily (N := N) D.toSeqDom
  | 0 => fun _ _ _ ↦ 0
  | j + 1 => if hj : j + 1 ≤ C.k then
      C.domainTerm D hj fun F q z ↦ Function.extend (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) (E (j + 1) hj F q) 0 z
    else fun _ _ _ ↦ 0

/-- **The sums `eq:regular-sum` agree**: at the point of a cell of the scale `j` the sum of the family on the torus over the domains in the closed union
of the cells of `Λ` is the sum of the family of the density over the domains in `Λ`. -/
theorem regularSum_regularTermFamily {G : GaugeGroup N} (hG : G.LieInput)
    (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) {j : ℕ} (hj : j + 1 ≤ C.k) (Λ : Finset (Site C.size))
    (U : Config N C.size) (z : (C.cells (j + 1) hj).Idx) :
    regularSum (S := D.toSeqDom) hG (j + 1) (regularTermFamily D E (j + 1)) (C.toTorus Λ) (U.cast D.size_eq_N0) (C.emb ((C.cells (j + 1) hj).centre z)) =
      (E (j + 1) hj).sumIn (PairConcrete.aC D.toSeqDom) hG Λ U z := by
  classical
  have hinj : Function.Injective fun c ↦ C.emb ((C.cells (j + 1) hj).centre c) := Scales.emb_injective.comp centre_injective
  have hset : {X : Set (Tor (ellT C.L C.mT)) | IsLocDomain D.toSeqDom (j + 1) X ∧ C.emb ((C.cells (j + 1) hj).centre z) ∈ X ∧ X ⊆ C.toTorus Λ} =
      (fun F : Finset (C.pi (j + 1) hj).Idx ↦ C.toTorus ((C.pi (j + 1) hj).unionSites F)) ''
        (((Cubes.domains (C.pi (j + 1) hj).num).filter fun X ↦
          z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X) ∧ (C.pi (j + 1) hj).unionSites X ⊆ Λ : Finset _) : Set _) := by
    ext X
    rw [Set.mem_ofPred, Set.mem_image]
    constructor
    · rintro ⟨hX, hz, hΛ⟩
      obtain ⟨F, hF, rfl⟩ := (D.isLocDomain_iff hj).1 hX
      have hzF := Scales.emb_mem_toTorus.1 hz
      have hF0 : F ≠ ∅ := by
        rintro rfl
        rw [unionSites_empty] at hzF
        exact absurd hzF (notMem_empty _)
      exact ⟨F, mem_coe.2 (mem_filter.2 ⟨Cubes.mem_domains.2 (hF.resolve_left hF0), mem_pointsIn.2 hzF, Scales.toTorus_subset_toTorus_iff.1 hΛ⟩), rfl⟩
    · rintro ⟨F, hF, rfl⟩
      rw [mem_coe, mem_filter, Cubes.mem_domains, mem_pointsIn] at hF
      exact ⟨(D.isLocDomain_iff hj).2 ⟨F, Or.inr hF.1, rfl⟩, Scales.emb_mem_toTorus.2 hF.2.1, Scales.toTorus_mono hF.2.2⟩
  have h0 : regularSum (S := D.toSeqDom) hG (j + 1) (regularTermFamily D E (j + 1)) (C.toTorus Λ) (U.cast D.size_eq_N0)
        (C.emb ((C.cells (j + 1) hj).centre z)) =
      ∑ᶠ X ∈ {X : Set (Tor (ellT C.L C.mT)) | IsLocDomain D.toSeqDom (j + 1) X ∧ C.emb ((C.cells (j + 1) hj).centre z) ∈ X ∧ X ⊆ C.toTorus Λ},
        regularTermFamily D E (j + 1) X (currentPair D.toSeqDom hG X (U.cast D.size_eq_N0)) (C.emb ((C.cells (j + 1) hj).centre z)) := rfl
  have hinjF : Function.Injective fun F : Finset (C.pi (j + 1) hj).Idx ↦ C.toTorus ((C.pi (j + 1) hj).unionSites F) := fun F F' h ↦
    (D.domainCubes_toTorus_unionSites hj F).symm.trans ((congrArg (D.domainCubes hj) h).trans (D.domainCubes_toTorus_unionSites hj F'))
  rw [h0, hset, finsum_mem_image hinjF.injOn, finsum_mem_coe_finset, RegularFamily.sumIn]
  refine sum_congr rfl fun F hF ↦ ?_
  have hF' := Cubes.mem_domains.1 (mem_filter.1 hF).1
  have h1 : regularTermFamily D E (j + 1) = C.domainTerm D hj fun F q z ↦
      Function.extend (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) (E (j + 1) hj F q) 0 z := dite_eq_left hj
  rw [h1, CubeSystem.domainTerm_toTorus_unionSites (Or.inr hF'), hinj.extend_apply, pairOnEquiv_symm_currentPair]

omit [NeZero N] in
/-- The action weighted by a function of the sites, on the torus of the sequence of domains. -/
theorem actionW_cast (w : Site C.size → ℝ) (U : Config N C.size) :
    actionW (fun x ↦ w (x.cast D.size_eq_N0.symm)) (U.cast D.size_eq_N0) = weightedAction w U := by
  have h : ∀ (m : ℕ) [NeZero m] (e : C.size = m), actionW (fun x : Site m ↦ w (x.cast e.symm)) (U.cast e) = weightedAction w U := by
    rintro m _ rfl
    rfl
  exact h _ D.size_eq_N0

/-- The weighted action of the trivial configuration vanishes. -/
theorem weightedAction_config_one (w : Site C.size → ℝ) : weightedAction w (1 : Config N C.size) = 0 := by
  refine sum_eq_zero fun x _ ↦ sum_eq_zero fun μ _ ↦ sum_eq_zero fun ν _ ↦ ?_
  split_ifs
  · have h : plaq (1 : Config N C.size) μ ν x = 1 := by
      rw [plaq_eq]
      simp
    have h2 : actionTerm (1 : Config N C.size) μ ν x = 0 := by
      rw [actionTerm, h]
      norm_num [reW, ← two_smul ℂ (1 : Matrix (Fin N) (Fin N) ℂ), smul_smul, ntr_one]
    exact (congrArg _ h2).trans (mul_zero _)
  · rfl

end Families

namespace Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {P : Type*}

/-- **The sum of the old terms of a step** (Core, `def:old-terms`) for a family of regular terms `𝐄^{(j)}` and numbers `β_j` of a density: it is
`Σ_{j=1}^n (Σ_{z ∈ T^{(j)} ∩ Λ_j^{∼-1}} 𝐄^{(j)}(Λ_j, V, z) - β_j A(φ_j, V))`. -/
theorem sum_oldTerms (h : ℓ.IsNested) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (φ j)) (Nt : ℕ) {G : GaugeGroup N} (hG : G.LieInput)
    (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) (β : ℕ → ℝ) (V : Config N C.size) :
    ∑ᶠ (τ : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : τ.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
      τ.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq E) β
        (V.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0) =
      ∑ j : Fin n, ((∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
          (E (j + 1) (ℓ.succ_le_k j)).sumIn (PairConcrete.aC (ℓ.step σ hLR).toDomainSeq.toSeqDom) hG (ℓ.Λ (j + 1)) V z) -
        (β (j + 1) : ℂ) * weightedAction (φ (j + 1)) V) := by
  classical
  set D := (ℓ.step σ hLR).toDomainSeq with hD
  rw [old_sum hG ℓ.ord_le]
  refine (sum_bij (fun (j : Fin n) _ ↦ (j : ℕ) + 1) (fun j _ ↦ mem_Icc.2 ⟨by omega, by omega⟩) (fun i _ j _ hij ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by have := mem_Icc.1 hj; omega⟩, mem_univ _, by have := mem_Icc.1 hj; simp only; omega⟩) fun j _ ↦ ?_).symm
  have hj : (j : ℕ) + 1 ≤ C.k := ℓ.succ_le_k j
  have hZ : (ℓ.oldTermData h σ hLR hφ Nt).Zs (j + 1) =
      (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) '' ((C.cells (j + 1) hj).pointsIn (ℓ.innerΛ (j + 1) hj) : Set _) := by
    ext z
    constructor
    · rintro ⟨hz, _, hzΛ⟩
      obtain ⟨c, hc⟩ := (Scales.mem_lat_iff_exists_centre C.toScales (by have := C.eM_le_mT; omega)).1 hz
      exact ⟨c, mem_coe.2 (mem_pointsIn.2 (Scales.emb_mem_toTorus.1 (hc.symm ▸ hzΛ))), hc⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Scales.emb_mem_T_iff.2 (inLat_centre rfl c), j.2, Scales.emb_mem_toTorus.2 (mem_pointsIn.1 (mem_coe.1 hc))⟩
  have hcut : (ℓ.oldTermData h σ hLR hφ Nt).φ (j + 1) = fun x ↦ φ (j + 1) (x.cast D.size_eq_N0.symm) :=
    funext fun x ↦ ite_eq_left ⟨by omega, j.2⟩
  have hinj : Function.Injective fun c ↦ C.emb ((C.cells (j + 1) hj).centre c) := Scales.emb_injective.comp centre_injective
  have hf : ∀ g : Tor (ellT C.L C.mT) → ℂ,
      ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) ''
        ((C.cells (j + 1) hj).pointsIn (ℓ.innerΛ (j + 1) hj) : Set _)), g z =
      ∑ c ∈ (C.cells (j + 1) hj).pointsIn (ℓ.innerΛ (j + 1) hj), g (C.emb ((C.cells (j + 1) hj).centre c)) := fun g ↦ by
    rw [finsum_mem_image hinj.injOn, finsum_mem_coe_finset]
  rw [hZ, hcut, actionW_cast]
  refine congrArg₂ (· - ·) (Eq.trans (sum_congr rfl fun z _ ↦ ?_) (hf _).symm) rfl
  refine Eq.trans ?_ (regularSum_regularTermFamily D hG _ hj (ℓ.Λ (j + 1)) V z).symm
  rfl

/-- **The regular part of the action of a term is a sum of old terms** (Core, `def:density`(ii), `def:old-terms`; the proof of `prop:inner-exponent`): the
differences of the sums of the old terms at `U` and at the trivial configuration, for the family `𝐄^{(j)}` with the numbers `β_j` and for the family
`𝐄^{(j)}_c` with the numbers `β^c_j`. -/
theorem regularPart_eq_oldTerms (h : ℓ.IsNested) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (T : TermAction N C P)
    (Dc : DensityCouplings N C) {G : GaugeGroup N} (hG : G.LieInput) (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (T.cutoff j)) (Nt : ℕ)
    (U : Config N C.size) {S₁ S₂ : Config N C.size → ℂ}
    (h₁ : S₁ = fun V ↦ ∑ᶠ (τ : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : τ.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
      τ.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq Dc.E) Dc.β
        (V.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0))
    (h₂ : S₂ = fun V ↦ ∑ᶠ (τ : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : τ.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
      τ.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq Dc.Ec) Dc.βc
        (V.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0)) :
    T.regularPart Dc ℓ (PairConcrete.aC (ℓ.step σ hLR).toDomainSeq.toSeqDom) hG U = (S₁ U - S₁ 1) + (S₂ U - S₂ 1) := by
  simp only [h₁, h₂, sum_oldTerms, TermAction.regularPart, weightedAction_config_one, mul_zero, sub_zero]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, Complex.ofReal_add]
  ring

end Label

end WilsonLoop

end CoreLean
