module

public import CoreLean.WilsonLoop.Core.StepAction
public import CoreLean.WilsonLoop.Core.StepBoundaryVanishing
public import CoreLean.WilsonLoop.Core.StepExponentLink
public import CoreLean.WilsonLoop.Core.StepFamilies
public import CoreLean.WilsonLoop.Core.StepWordExpansion

@[expose] public section

/-!
# The polymers of a step in the inner region are terms of the new families

Core, the proof of `thm:step-density`: for a polymer `X ⊂ Λ_{n+1}^{∼-1}` the number `P(X)` is the sum over the points of `X` of the terms of the families
`𝐄^{(n+1)}` and `𝐄_g^{(n+1)}` of the step on the torus, at the restriction of the background, and the new `𝐑`-term.

* `HistoryTests.BoundaryChangeStep.ofCurrent_supportBackground`: the background and the background on the support have the same pairs on the sets in the new region.
* `HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_families`: the identity.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.BoundaryChangeStep

/-- **The two backgrounds have the same pairs** on the sets in `Ω₁`. -/
theorem ofCurrent_supportBackground {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep eM₁ R₂ σ) (hnear : ∀ x y, y ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω 1 → dinf x y ≤ C.L ^ C.eM * C.L → x ∈ S.W.sites) (a : ℂ)
    (hG : G.LieInput) {X : Finset (Site C.size)} (hX : X ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω 1) :
    PairOn.ofCurrent a hG X S.supportBackground.toConfig = PairOn.ofCurrent a hG X S.background.toConfig := by
  refine PairOn.ofCurrent_congr a hG fun b hb => ?_
  obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
  have h3 : ∀ x ∈ siteNbhd X 1, x ∈ S.W.sites := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    exact hnear x y (hX hy) (hxy.trans (Nat.mul_pos (pow_pos C.L_pos _) C.L_pos))
  exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (S.supportBackground_apply (h3 _ h1) (h3 _ h2))

/-- **The polymers in the inner region** (Core, the proof of `thm:step-density`): `P(X)` is the sum over the points of `X` of the terms of the two families of the
torus and the difference of the functions `𝖤^ã(X)` with and without the terms of the operation, the new `𝐑`-term. -/
theorem exists_stepPolymer_eq_families [ConnectedSpace G.carrier] (hG : G.LieInput) {rG : ℝ} (hrG : G.IsLogRadius rG) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG G.isClosed_mats G.isConnected_carrier (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
      {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx} (_ : H.cubeTest.r = rG)
      (_ : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
      {ΩDs : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
      (hst : S.W.IsStepSupport H.cubeTest.hr hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
        ΩDs) (hL : C.L = R₀.L) (Q : PairSetting hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n)
      (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
      -- the step on the torus
      {R' : ℕ} [NeZero R'] {D' : DomainSeq C.toScales C.eM C.eM_le_mT R'} {heM₁ : eM₁ ≤ C.mT + C.k} {W' : D'.Support eM₁ heM₁ R₂} {V' : Data G C.toScales}
      {ε₁' : ℝ} {ΩD' : Set (Tor (ellT C.L C.mT))}
      (hst' : W'.IsStepSupport H.cubeTest.hr hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc V' ε₁' n ν.mc ν.mw ν.RW ΩD') (Q' : PairSetting hG D'.toSeqDom)
      (hQ' : Q'.HasNumbers P₀ ν κ) (OD' : OldTermData D'.toSeqDom n) (hNt' : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD'.Nt)
      {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
      (hin : IsInner S.seqDom n (gset S.seqDom (n + 1) Λ'))
      {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
      (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) 𝒞)
      {𝒞₀ 𝒞₁ : StepCouplings ρ (hst'.toStepGeometry hL Q' hQ' OD' hNt') α₀ α₁ E₀} (X₀ : FluctStep 𝔫 (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞₀)
      (X₁ : FluctStep 𝔫 (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞₁)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → 𝔫.rM = avgHoloRadius rG C.L → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ C.eM →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      (∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) →
      -- the coordinate setting of the bonds
      ∀ {τ : CoordSetting G (r0 (hS S.seqDom) (avgHoloRadius rG S.seqDom.L)) (hS S.seqDom) S.seqDom.mT S.seqDom.k n}, τ.Vref = X.avg →
      (∀ c, c ∈ τ.cset ↔ c ∈ cO S.seqDom n) →
      IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
        (ℓ.stepCoordinateSets S.hLR σ.region) S.stepReference.toConfig →
      -- the same couplings and old terms on the torus
      Q'.Br = Q.Br → 𝒞₁.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞₁.β j = 𝒞.β j) → (∀ b b', X₁.cut.χ b' = X.cut.χ b) →
      ∀ (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)),
      (∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily (ℓ.step σ S.hLR).toDomainSeq E j) →
      (∀ j, 1 ≤ j → j ≤ n → (𝒞₁.T j).E = regularTermFamily D' E j) → BgArgs OD 𝒞.T (hst.toStepGeometry hL Q hQ OD hNt).D.U →
      D'.toSeqDom.Ω (n + 1) = Set.univ →
      Λ ⊆ Cubes.shrink 1 (σ.region : Finset _) → Λ ⊆ C.cascadeStart hk σ.region σ.R →
      ∀ {X' : Finset (C.pi (n + 1) hk).Idx}, IsConn X' → (C.pi (n + 1) hk).unionSites X' ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ) →
      PairArgs OD' 𝒞₁.T (gset S.seqDom (n + 1) X') (currentPair D'.toSeqDom hG (gset S.seqDom (n + 1) X') (hst.toStepGeometry hL Q hQ OD hNt).D.U)
        (restrictSupport D'.toSeqDom (RetainedSmallField.fineSet D'.toSeqDom (gset S.seqDom (n + 1) X')) (hst.toStepGeometry hL Q hQ OD hNt).D.U) →
      -- the potentials of the polymers
      ∀ {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
        {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)
        (Ea : Finset (C.pi (n + 1) hk).Idx → ℂ) {Λ₀ : Finset (scaleGrid S.seqDom (n + 1)).Idx} (b V : Finset (scaleGrid S.seqDom n).Idx → ℂ)
        {T vR vW : Finset A.cubes.Idx → ℂ} (Aout : σ.outerBonds Λ → LieSpace S.P.hG),
      (∀ Y, IsConn Y → activityCentre A.cubes (stepGrid S.seqDom hj) Y = X' →
        (∀ (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (c : LBond (walkSeq S.seqDom n mw hmw hC)), cm c ∈ cubeSet A.cubes Y →
          A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0) → T Y = 0 ∧ vR Y = 0 ∧ vW Y = 0) →
      S.stepPolymer Λ A Ea (fun W => X.detPolymer hBr W) Λ₀ Λ' b V T vR vW Aout X' =
        ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X'),
          ((regularFamilyOf D' hk (X₀.newE 𝒱 Br hBr)) + (regularFamilyOf D' hk (gain (𝒢 :=
              hst'.toStepGeometry hL Q' hQ' OD' hNt') X₀ X₁ 𝒱 Br hBr))) X'
            (PairOn.ofCurrent (C.spacing 0) hG _ S.background.toConfig) z + (Ea X' - X.E 𝒱 X') := by
  obtain ⟨c₁, hc₁, γ₁, hγ₁, H₁⟩ := exists_stepPolymer_eq_regular hG hrG R₀ hR₀
  obtain ⟨c₂, hc₂, γ₂, hγ₂, H₂⟩ := exists_newE_eq hG R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro C H n hk eM₁ R₂ ℓ σ S Λ hr h𝔱 ν κ mm B₃ εBF cloc ε₁ ΩDs hst hL Q hQ OD hNt R' _ D' heM₁ W' V' ε₁' ΩD' hst' Q' hQ' OD' hNt' ρ α₀ α₁ E₀ 𝔫 Λ' hin 𝒞 X 𝒞₀ 𝒞₁
    X₀ X₁ 𝒱 hc hγ hrr hϱ hM Br hBr hQB a₀ a₁ hR hmm hset τ hτ hcs hlink hQB' hg hβ hχ E hT hT' hargs hΩ' hΛ hΛR X' hX'c hX' hargs' rM F hj mw hmw hC γ CD ΩD _
    A Ea Λ₀ b V T vR vW Aout hv
  rw [H₁ S hr hst hL Q hQ OD hNt hin X 𝒱 (hc.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) hrr hBr hQB hR hmm hset hτ hcs hlink hΛ hΛR hX'c hX' A Ea b V Aout
    hv]
  refine congrArg (· + (Ea X' - X.E 𝒱 X')) ?_
  have hX'Λ : (C.pi (n + 1) hk).unionSites X' ⊆ (C.r (n + 1) hk).unionSites Λ := fun x hx =>
    mem_unionSites_of_mem_shrink (hX' hx) (by rw [dinf_self]; exact Nat.zero_le _)
  have hne : (gset S.seqDom (n + 1) X').Nonempty := by
    obtain ⟨c, hc⟩ := hX'c.nonempty
    exact ⟨_, Set.mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell S.seqDom (n + 1) c⟩⟩
  -- the terms on the torus at the background
  have h1 := H₂ hst hst' hL Q hQ Q' hQ' OD hNt OD' hNt' hin X X₁ 𝒱 (hc.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) hϱ hM hQB' hg hβ hχ E hT hT' hargs hBr
    hQB hR hmm (Z := gset S.seqDom (n + 1) X') (isLocDomain_gset hj hX'c) hne (gset_subset_of_unionSites_subset hj hset hX'Λ) (hΩ' ▸ Set.subset_univ _) hargs'
  -- the background as a configuration of the lattice of the density
  have hU : (hst.toStepGeometry hL Q hQ OD hNt).D.U = S.supportBackground.toConfig.cast D'.size_eq_N0 := S.toStepGeometry_U h𝔱 hst hL Q hQ OD hNt
  have hX1 : (C.pi (n + 1) hk).unionSites X' ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω 1 := by
    refine (hX'Λ.trans (unionSites_mono (hΛ.trans (shrink_subset 1 _)))).trans ?_
    rw [← ℓ.step_Ω_succ σ S.hLR]
    exact (ℓ.step σ S.hLR).toDomainSeq.Ω_anti (Nat.succ_le_succ (Nat.zero_le n))
  rw [← S.ofCurrent_supportBackground hst.near _ hG hX1]
  refine (sum_regularFamilyOf_eq (ℓ.step σ S.hLR).toDomainSeq hk D' hG (E := X₁.newE 𝒱 Br hBr) (F := X') (U := S.supportBackground.toConfig)
    fun z z' => (congrArg (fun U => X₁.newE 𝒱 Br hBr (gset S.seqDom (n + 1) X') (currentPair D'.toSeqDom hG (gset S.seqDom (n + 1) X') U) z') hU.symm).trans
      (h1 z z')).symm.trans (sum_congr rfl fun z _ => ?_)
  exact (add_sub_cancel _ _).symm

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
