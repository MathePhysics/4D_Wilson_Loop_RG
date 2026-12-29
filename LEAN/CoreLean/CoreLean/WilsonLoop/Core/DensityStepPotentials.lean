module

public import CoreLean.WilsonLoop.Core.ArgDensityRTerms
public import CoreLean.WilsonLoop.Core.ArgRangedWeight
public import CoreLean.WilsonLoop.Core.WeightLink
public import CoreLean.WilsonLoop.Core.StepExponentLink
public import CoreLean.WilsonLoop.Core.OldTermInside

@[expose] public section

/-!
# The ranged potentials of a step from the density

Core, `eq:step-potentials`: the potentials of the old `𝐑`-terms, of the coupling weight, and of the old boundary and relic terms of a density in a step, with a domain `Y'` which is contained in
the domain `X` of a new boundary term, as functions of the arguments of the new term. The sites are those of `X^♮ ∩ W`, and the bounds of the arguments are those on the zones of the new term.

* `HistoryTests.BoundaryChangeStep.site_mem_termSet`: the sites near a cube of `Y'` and near `Ω₁` lie in `X^♮ ∩ W`.
* `HistoryTests.BoundaryChangeStep.isArgPotential_rTerms`, `HistoryTests.BoundaryChangeStep.isArgPotential_couplingWeight`,
  `HistoryTests.BoundaryChangeStep.isArgPotential_oldBoundary`: the three potentials.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

/-- The corners of the plaquettes at `x` lie in every set which contains the sites within the distance `2` of `x`. -/
theorem corners_mem_of_dinf_le {m : ℕ} [NeZero m] {A : Set (Site m)} {x : Site m} (h : ∀ z, dinf z x ≤ 2 → z ∈ A) :
    x ∈ A ∧ (∀ μ, x + unit _ μ ∈ A) ∧ ∀ μ ν, x + unit _ μ + unit _ ν ∈ A :=
  ⟨h x ((dinf_self x).trans_le (Nat.zero_le _)), fun μ => h _ ((dinf_add_unit x μ).trans (by norm_num)),
    fun μ ν => h _ ((dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (dinf_add_unit _ ν) (dinf_add_unit _ μ)))⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

/-- **The sites near a cube of `Y'` and near `Ω₁` lie in `X^♮ ∩ W`**, if the domain `Y'` is contained in `X`. -/
theorem site_mem_termSet (hL : 11 ≤ C.L) {Y' : Finset (scaleGrid S.seqDom n).Idx} {X : Finset (C.pi (n + 1) hk).Idx} (hY : coarseSet S.seqDom hj Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (k : ℕ)
    {x y z : Site C.size} (hx : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx))
    (hzx : dinf z x ≤ 2) (hy : y ∈ (t.label.step σ S.hLR).Ω 1) (hxy : dinf x y ≤ 2) : z ∈ S.termSet k X := by
  refine Finset.mem_inter.2 ⟨((t.label.step σ S.hLR).mem_boundarySupport).2 (.inl ?_), (t.label.step σ S.hLR).mem_support_of_dinf_le (Nat.succ_pos n) hy ?_⟩
  · have h1 : S.seqDom.ef (z.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ gset S.seqDom n (Cubes.enlargeIter 3 Y') := by
      refine (ef_mem_gset_iff (Nat.le_of_succ_le hj)).2 (Cubes.mem_enlargeIter.2 ⟨_, hx, (CubeGrid.near_of_dinf_le (r := 2) ?_).mono (by norm_num)⟩)
      rw [dinf_cast, dinf_comm]
      exact hzx.trans (Nat.le_mul_of_pos_right _ (CubeGrid.side_pos _))
    have h2 := (gset_subset_iff hj).2 hY (gset_enlarge_subset hj _ h1)
    rw [DomainSeq.ef_cast_eq_emb, gset_eq_toTorus (t.label.step σ S.hLR).toDomainSeq hk] at h2
    exact Scales.emb_mem_toTorus.1 h2
  · exact (dinf_triangle z x y).trans ((Nat.add_le_add hzx hxy).trans ((by omega : 2 + 2 ≤ C.L).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos))))

variable {j : ℕ} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {Q : PairSetting hG S.seqDom}
  {U : Config N (SequenceAverages.N0 S.seqDom)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)]
  {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {X : Finset (C.pi (n + 1) hk).Idx} {k : ℕ}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {An : Finset (Site (SequenceAverages.N0 S.seqDom))}
  {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S.seqDom) j)} {a : RepArgs N (SequenceAverages.N0 S.seqDom) j → Fd N S.seqDom n}
  {R : Set (Bd S.seqDom n)} {s s' g Bb βd t₀ n' γ₀ : ℝ} {Y' : Finset (scaleGrid S.seqDom n).Idx}

/-- **The potential of the coupling weight** in a new boundary term. -/
theorem isArgPotential_couplingWeight (h : t.IsDensityTerm c Dc Sp)
    (hr : RangedArgs hG O (S.termSites k X) (S.termSites k X ∩ S.labelSites) Rb An fl 𝒟 a R s s' g Bb (S.fieldZone k X) (S.formZone k X) βd t₀ n' γ₀ Y')
    (hY : coarseSet S.seqDom hj Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (hL : 11 ≤ C.L) (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw)
        (hR : IsRowsMap O g s') (hLω : (C.L : ℝ) ^ 4 * layerOmega S.seqDom F ≤ 1 / 2)
    (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ n') (hs : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512) {βw cζ : ℝ} (hβw : 0 ≤ βw)
    (hg : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw)
    (hsm : (2 + cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) {κ' b : ℝ} (hκ' : 0 ≤ κ')
    (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1)
    (hb : 2 ^ 50 * PolymerGrid.D7 * ((C.L : ℝ) ^ C.eM) ^ 4 * (C.L : ℝ) ^ 8 * βw * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
      (Real.sqrt N * (t₀ + 10 * n') + 10 * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) * Real.exp (-((κ' - 1) * linearSize S.seqDom n (gset S.seqDom n Y'))) ≤ b) :
    IsArgPotential hG (S.termSites k X) (S.termSites k X ∩ S.labelSites) Rb An fl 𝒟 R s
      (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x) g (B + a x)
        (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) Y') b := by
  refine hr.weight hle hκ hmM hR hLω ht₀ hn' hs hβw (fun i hi hiY x hx hwx => ?_) (fun i hi hiY x hx => ?_) hsm hcζ hζ hκ' hκκ hb
  · obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq x
    rw [Site.cast_symm_cast] at hwx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ (t.label.step σ S.hLR).toDomainSeq.Ω 1, dinf x y ≤ 2 := by
      by_contra h'
      exact hwx (ite_eq_right h')
    have hxY : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx) := by
      refine hiY (CubeGrid.mem_cover.2 ⟨_, (Finset.mem_filter.1 hx).2.2, ?_⟩)
      exact CubeGrid.parent_cubeOf (side_dvd (S := S.seqDom) (hn := Nat.le_of_succ_le hj) i.1) _
    have key : ∀ z : Site C.size, dinf z x ≤ 2 → z ∈ S.termSet k X := fun z hz => site_mem_termSet hL hY k hxY hz hy hxy
    have k1 : ∀ z : Site (SequenceAverages.N0 S.seqDom), dinf z (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ≤ 2 →
        z ∈ RetainedSmallField.fineSet S.seqDom (S.formZone k X) ∧ z ∈ S.termSites k X ∩ S.labelSites := fun z hz => by
      obtain ⟨z, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq z
      rw [dinf_cast] at hz
      have k2 := key z hz
      refine ⟨?_, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.1 k2).1, Finset.mem_image_of_mem _ (Finset.mem_inter.1 k2).2⟩⟩
      change S.seqDom.ef _ ∈ S.formZone k X
      rw [DomainSeq.ef_cast_eq_emb]
      exact toTorus_termSet_subset (Scales.emb_mem_toTorus.2 k2)
    obtain ⟨a1, a2, a3⟩ := corners_mem_of_dinf_le (A := RetainedSmallField.fineSet S.seqDom (S.formZone k X)) fun z hz => (k1 z hz).1
    obtain ⟨b1, b2, b3⟩ := corners_mem_of_dinf_le (A := {z | z ∈ S.termSites k X ∩ S.labelSites}) fun z hz => (k1 z hz).2
    refine ⟨a1, fun μ ν _ => ?_, b1, b2, b3⟩
    have hp : PlaqIn (RetainedSmallField.fineSet S.seqDom (S.formZone k X)) μ ν (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) := ⟨a1, a2 μ, a2 ν, a3 μ ν⟩
    exact ⟨hp, RetainedSmallField.plaqIn_mono S.seqDom (preimage_mono formZone_subset_fieldZone) hp⟩
  · obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq x
    exact (abs_nearWeight_le _ _ _).trans (Label.weight_le_of_mem_weightSites t.formation.isNested σ S.hLR h.cutoff hg hβw hmw' hC i _ hx)

/-- **The potential of the old `𝐑`-terms** in a new boundary term. -/
theorem isArgPotential_rTerms (h : t.IsDensityTerm c Dc Sp)
    (hr : RangedArgs hG O (S.termSites k X) (S.termSites k X ∩ S.labelSites) Rb An fl 𝒟 a R s s' g Bb (S.fieldZone k X) (S.formZone k X) βd t₀ n' γ₀ Y')
    (hY : coarseSet S.seqDom hj Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hRj : ∀ i ≤ n, 24 ≤ C.R i)
    (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g s')
        (hL : 11 ≤ C.L) (hβ : F.β ≤ 1) (hLω : (C.L : ℝ) ^ 3 * layerOmega S.seqDom F ≤ 1)
    (hn' : 0 ≤ n') (hn1 : 6 * (C.L : ℝ) ^ 3 * n' ≤ 1) (hϱ : ∀ i : Fin (n + 1), 0 ≤ c.ϱ i) {ts η cζ : ℝ}
    (hread : ∀ x ∈ 𝒟, ∀ i ∈ S.rIn hj X, x ∈ moveRead hG i.dom n F.β ts ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).pairSet i.2))
    (hκ₂ : 5 * (kappaC + 6) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) {b : ℝ}
    (hb : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).image Sigma.fst,
      (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^
          (n - CoreTerm.rLayer c n j - 1) * c.ϱ j) *
        Real.exp (-(4 / 5 * c.κ * linearSize S.seqDom n (gset S.seqDom n Y'))) ≤ b) :
    IsArgPotential hG (S.termSites k X) (S.termSites k X ∩ S.labelSites) Rb An fl 𝒟 R s
      (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x) g (B + a x) (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
        (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x)) ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2))
        (fun i hi => ⟨(h.rIdx_reads i hi).1, (h.rIdx_reads i hi).2.formReads_pairFn hG _⟩) Y') b := by
  have hin : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj), i.hat ⊆ Y' → i ∈ S.rIn hj X := fun i hi hiY =>
    Finset.mem_filter.2 ⟨hi, (CubeGrid.activityCentre_mono hiY).trans ((coarseSet_eq_activityCentre hj Y').symm.trans_subset hY)⟩
  have hsub : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj), i.hat ⊆ Y' →
      CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ⊆ S.termSet k X := fun i hi hiY => rSites_subset_termSet (hin i hi hiY) (hRj _ (Nat.lt_succ_iff.1 i.1.2)) k
  refine h.isArgPotential_rPart (D := (t.label.step σ S.hLR).toDomainSeq) (hj := hj) hr hle hκ hmM hR hL hβ hLω hn' hn1
    (fun l hl => Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl))) hϱ (fun i hi hiY z hz => ?_) (fun i hi hiY => ?_) (fun x hx i hi hiY => hread x hx i (hin i hi hiY))
    hκ₂ hκp hη0 hη hη₀ hcζ hζ hb
  · obtain ⟨k1, k2⟩ := Finset.mem_inter.1 (hsub i hi hiY hz)
    exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ k1, Finset.mem_image_of_mem _ k2⟩
  · rw [CoreTerm.dom_eq_toTorus]
    exact (Scales.toTorus_mono (hsub i hi hiY)).trans toTorus_termSet_subset

/-- **The potential of the old boundary and relic terms** in a new boundary term, at the arguments of `oldDomain`. -/
theorem isArgPotential_oldBoundary {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    {a : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1) → Fd N S.seqDom n} (h : t.IsDensityTerm c Dc Sp) (hc : t.HasCountableBoundaryTerms)
    (hr : RangedArgs hG O (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An fl 𝒟 a R s s' g Bb (S.fieldZone (C.R (n + 1) / 8 + 1) X)
      (S.formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ Y')
    (hY : coarseSet S.seqDom hj Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M)
    {h₀ : ℕ} {c₀ C₀ αm r : ℝ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq S.seqDom n)) (hlog : G.IsLogRadius r) (hc₀ : c₀ ≤ 1 / 2) (hcr : 2 * c₀ ≤ r)
    (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g s')
        (hβ : F.β ≤ 1) (hLω : (C.L : ℝ) ^ 3 * layerOmega S.seqDom F ≤ 1)
    (hn' : 0 ≤ n') (hn1 : 6 * (C.L : ℝ) ^ 3 * n' ≤ 1)
    {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1) (hB₀ : 0 ≤ c.B₀) {Kb : ℕ → ℝ} (hW0 : ∀ m, 0 ≤ Kb m)
    {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))} {p : t.Pending}
    (hlam : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj),
      (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).X Ωb
        ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).geo
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).ad
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).An)
    (hRb : ∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) →
        (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Rb l)
    (hAn : ∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support →
      y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An) {ts η cζ : ℝ}
    (h𝒟 : 𝒟 ⊆ S.oldDomain (hj := hj) hG h hL hRn hΩ lam Ωb fl p X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb)
    (hκ₂ : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) {b : ℝ}
    (hb : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S.seqDom n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^ (n - (i : ℕ) - 1) * (c.B₀ * (2 * PolymerGrid.D7) +
          (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) + PolymerGrid.D7 * c.B₀) *
        Real.exp (-(4 / 5 * c.κ * linearSize S.seqDom n (gset S.seqDom n Y'))) ≤ b) :
    IsArgPotential hG (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An fl 𝒟 R s
      (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x) g (B + a x) (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
        (fun i => (h.bdTerm hj hL hRn hΩ i).withΦ
          ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).fn hG (oldTerm_scale_le (hj := hj) i) fl p (h.bdTerm hj hL hRn hΩ i).dom x)
          ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).formReads x)) Y') b := by
  have hY₂ := (coarseSet_eq_activityCentre hj Y').symm.trans_subset hY
  refine h.isArgPotential (D := (t.label.step σ S.hLR).toDomainSeq) (hj := hj) hc hr K hSq hlog hc₀ hcr hle hκ hmM hR hβ hLω hn' hn1 hR11 hRR
    (fun l hl => Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl))) hB₀ hW0 (fun i => oldTerm_scale_le (hj := hj) i) (fun i hi hiY => ⟨OldTerm.isShaped_of_hasShapeAt (hlam i hi), ?_⟩) (fun i hi hiY => ?_)
    (fun x hx i hi hiY => (h𝒟 hx).1 i (Finset.mem_filter.2 ⟨hi, (CubeGrid.activityCentre_mono hiY).trans hY₂⟩))
    (fun x hx r hi hiY => (h𝒟 hx).2 r (Finset.mem_filter.2 ⟨hi, (CubeGrid.activityCentre_mono hiY).trans hY₂⟩)) hκ₂ hκp hη0 hη hη₀ hcζ hζ hb
  · refine oldTerm_isInside h hL33 hM8 S.oldSeq_seqDom_eq hi (hlam i hi).anchors_subset hiY hY₂ (fun x h1 h2 => ?_) hRb hAn
    have h3 := Finset.mem_image_of_mem (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) h1
    refine ⟨h3, Finset.mem_inter.2 ⟨h3, Finset.mem_image_of_mem _ ?_⟩⟩
    rw [Label.step_support σ S.hLR (CoreTerm.one_le_of_mem_bdSet hi)]
    exact h2
  · exact (h.bdTerm_dom_subset (hn1 := hj) (lam := lam i) (Ωb := Ωb) hi (Xn := S.termSet (C.R (n + 1) / 8 + 1) X) (fun x hx => oldTerm_site_mem_termSet h hi hiY hY₂ hL33 hM8 hx)).trans toTorus_termSet_subset

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
