module

public import CoreLean.WilsonLoop.Core.FreeOuterField
public import CoreLean.WilsonLoop.Core.DensityStepPotentials
public import CoreLean.WilsonLoop.Core.DensityTermLink
public import CoreLean.WilsonLoop.Core.StepPotentialBounded
public import CoreLean.WilsonLoop.Core.StepLayerSets
public import CoreLean.WilsonLoop.Core.StepReadSets

@[expose] public section

/-!
# The potentials of a step from the density

Core, `eq:step-potentials` with `prop:inner-pairs`: the potentials of a step in a term `P(X)`, with the old terms and the coupling weight of a density, have the properties which `P(X)` uses
(`StepParts`), at the arguments with the bounds of the step at which the old terms of `X` are defined.

* `HistoryTests.BoundaryChangeStep.oldTermsDomain`: the set of the arguments at which the old terms of `X` are defined.
* `HistoryTests.BoundaryChangeStep.oldBoundaryTerm`: the old boundary and relic terms as functions of the arguments.
* `HistoryTests.BoundaryChangeStep.exists_rangedPotentials`: the three ranged potentials with the sum of their bounds.
* `HistoryTests.BoundaryChangeStep.stepParts`: the theorem.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

section Def

variable {hj : n + 1 ≤ S.seqDom.k} (hG : G.LieInput) (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom)))

/-- **The set of the arguments at which the old terms of `X` are defined**, and which lie in a set `𝒜r`: the set at which the second family of the regular terms is defined. -/
def oldTermsDomain (X : Finset (C.pi (n + 1) hk).Idx) (c₀ αm β ts E : ℝ) (Kb : ℕ → ℝ) (𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)))
    (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) :
    Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) :=
  S.oldDomain (hj := hj) hG h hL hRn hΩ lam Ωb fl p X c₀ αm β ts E Kb ∩ S.rDomain (hj := hj) hG X β ts ∩ 𝒜r

/-- **The old boundary and relic terms** as functions of the arguments. -/
def oldBoundaryTerm (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) (x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))
    (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) : BoundaryTerm N S.seqDom n (Nat.le_of_succ_le hj) :=
  (h.bdTerm hj hL hRn hΩ i).withΦ
    ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).fn hG (oldTerm_scale_le (hj := hj) i) fl p (h.bdTerm hj hL hRn hΩ i).dom x)
    ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).formReads x)

end Def

/-- **The three ranged potentials of a step from the density**, with the sum of their bounds: the potentials of the old `𝐑`-terms, of the coupling weight, and of the old boundary and relic
terms, with a domain `Y` contained in `X`, at arguments in the set `oldTermsDomain` under the hypotheses `RangedArgs`. -/
theorem exists_rangedPotentials {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {Q : PairSetting hG S.seqDom} {U : Config N (SequenceAverages.N0 S.seqDom)} {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)]
    {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {X : Finset (C.pi (n + 1) hk).Idx} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    {An : Finset (Site (SequenceAverages.N0 S.seqDom))} {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)} {p : t.Pending} {𝒟 𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    {a : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1) → Fd N S.seqDom n} {R : Set (Bd S.seqDom n)} {s s' g Bb βd t₀ n' γ₀ κ : ℝ} {Y : Finset (scaleGrid S.seqDom n).Idx}
    (h : t.IsDensityTerm c Dc Sp) (hc : t.HasCountableBoundaryTerms) {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    (hlam : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj),
      (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).X Ωb
        ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).geo
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).ad
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).An)
    (hRb : ∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) →
        (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Rb l)
    (hAn : ∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support →
      y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An)
    (hr : RangedArgs hG O (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An fl 𝒟 a R s s' g Bb (S.fieldZone (C.R (n + 1) / 8 + 1) X)
      (S.formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ Y)
    (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M) (hRj : ∀ i ≤ n + 1, 24 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1)
    {h₀ : ℕ} {c₀ C₀ αm r : ℝ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq S.seqDom n)) (hlog : G.IsLogRadius r) (hc₀ : c₀ ≤ 1 / 2) (hcr : 2 * c₀ ≤ r)
    (hle : G.carrier ≤ G.complexified) (hκ0 : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g s') (hβ1 : F.β ≤ 1)
    (hLω : (C.L : ℝ) ^ 4 * layerOmega S.seqDom F ≤ 1 / 2) (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ n') (hn1 : 6 *
        (C.L : ℝ) ^ 3 * n' ≤ 1) (hs : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512)
    (hϱ : ∀ i : Fin (n + 1), 0 ≤ c.ϱ i) (hB₀ : 0 ≤ c.B₀) {Kb : ℕ → ℝ} (hW0 : ∀ m, 0 ≤ Kb m) {βw : ℝ} (hβw : 0 ≤ βw)
    (hg : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw) (hκc : κ ≤ c.κ) (hκ₂ : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp)
    {ts η cζ : ℝ} (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hsm : (2 + cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k))
    {ε₃ ε₄ ε₅ : ℝ}
    (hε₃ : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).image Sigma.fst,
      (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^
          (n - CoreTerm.rLayer c n j - 1) * c.ϱ j) ≤ ε₃)
    (hε₄ : 2 ^ 50 * PolymerGrid.D7 * ((C.L : ℝ) ^ C.eM) ^ 4 * (C.L : ℝ) ^ 8 * βw * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
      (Real.sqrt N * (t₀ + 10 * n') + 10 * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) ≤ ε₄)
    (hε₅ : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S.seqDom n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^ (n - (i : ℕ) - 1) * (c.B₀ * (2 * PolymerGrid.D7) +
          (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) + PolymerGrid.D7 * c.B₀) ≤ ε₅)
    (h0ε : 0 ≤ ε₃ + ε₄ + ε₅)
    (h𝒟 : 𝒟 ⊆ S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r fl p) :
    ∃ b₃ b₄ b₅ : ℝ,
      IsArgPotential hG (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An fl 𝒟 R s
        (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x) g (B + a x) (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
          (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x)) ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2))
          (fun i hi => ⟨(h.rIdx_reads i hi).1, (h.rIdx_reads i hi).2.formReads_pairFn hG _⟩) Y) b₃ ∧
      IsArgPotential hG (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An fl 𝒟 R s
        (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x) g (B + a x)
          (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) Y) b₄ ∧
      IsArgPotential hG (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An fl 𝒟 R s
        (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x) g (B + a x) (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
          (S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x) Y) b₅ ∧
      b₃ + b₄ + b₅ ≤ (ε₃ + ε₄ + ε₅) * Real.exp (-(4 / 5) * κ * dn Y) := by
  have hLω3 : (C.L : ℝ) ^ 3 * layerOmega S.seqDom F ≤ 1 := by
    have h1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 4)) (Real.exp_pos _).le).trans (hLω.trans (by norm_num))
  have hL11 : 11 ≤ C.L := (by norm_num : 11 ≤ 33).trans hL33
  have hk0 := kappaC_pos
  have hd := linearSize_nonneg' S.seqDom n (gset S.seqDom n Y)
  have he : Real.exp (-(4 / 5 * c.κ * linearSize S.seqDom n (gset S.seqDom n Y))) ≤ Real.exp (-(4 / 5) * κ * dn Y) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hκc hd
    have h2 : linearSize S.seqDom n (gset S.seqDom n Y) = dn Y := linearSize_gset (Nat.le_of_succ_le hj) Y
    rw [← h2]
    linarith only [h1]
  have he' : Real.exp (-((4 / 5 * c.κ + 1 - 1) * linearSize S.seqDom n (gset S.seqDom n Y))) = Real.exp (-(4 / 5 * c.κ * linearSize S.seqDom n (gset S.seqDom n Y))) := by
    rw [add_sub_cancel_right]
  refine ⟨_, _, _, isArgPotential_rTerms h hr hY (fun i hi => hRj i (hi.trans (Nat.le_succ n))) hle hκ0 hmM hR hL11 hβ1 hLω3 hn' hn1 hϱ
      (fun x hx => (h𝒟 hx).1.2) (by linarith only [hκ₂]) hκp hη0 hη hη₀ hcζ hζ (mul_le_mul_of_nonneg_right hε₃ (Real.exp_pos _).le),
    isArgPotential_couplingWeight h hr hY hL11 hle hκ0 hmM hR hLω ht₀ hn' hs hβw hg hsm hcζ hζ (κ' := 4 / 5 * c.κ + 1) (by linarith only [hκ₂, hk0]) (by linarith only [hκ₂, hκp, hk0])
      (mul_le_mul_of_nonneg_right hε₄ (Real.exp_pos _).le),
    isArgPotential_oldBoundary h hc hr hY hL33 hM8 K hSq hlog hc₀ hcr hle hκ0 hmM hR hβ1 hLω3 hn' hn1 (fun i hi => (by norm_num : 11 ≤ 24).trans (hRj i hi)) hRR hB₀ hW0 hlam hRb hAn
      (fun x hx => (h𝒟 hx).1.1) hκ₂ hκp hη0 hη hη₀ hcζ hζ (mul_le_mul_of_nonneg_right hε₅ (Real.exp_pos _).le), ?_⟩
  rw [he', ← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_left he h0ε

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    S.seqDom.collarDomain) (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)

/-- **The potentials of a step with the old terms and the coupling weight of a density have the properties which a term `P(X)` uses.** -/
theorem stepParts (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
    {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀}
    {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
      (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ : Finset (scaleGrid (hst.toStepGeometry hLR Q hQ OD hNt).S (n + 1)).Idx}
    {Sb Tc Bw : Set (Bd (hst.toStepGeometry hLR Q hQ OD hNt).S n)} {Bo Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {An : Finset (Site (SequenceAverages.N0 S.seqDom))}
    {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {δ : Fin (n + 1) → ℝ} {t₀ n' γ₀ θ φ₁ φ₂ ϑ t₁ ε₂ : ℝ} {X : Finset (C.pi (n + 1) hk).Idx}
    -- the classes of the second family
    {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (hAr : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → ReadsClass (hst.toStepGeometry hLR Q hQ OD hNt) 𝒞.T (gset S.seqDom n Y) 𝒜r)
    -- the density
    (h : t.IsDensityTerm c Dc Sp) (hc : t.HasCountableBoundaryTerms) {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    (hlam : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj),
      (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).X Ωb
        ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).geo
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).ad
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).An)
    (hRb : ∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) →
        (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Rb l)
    (hAn : ∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support →
      y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An)
    -- the sets
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hnew : σ.newΛ = Λ) {Sbb : ℕ → Set (Fin 4 × Site C.size)} (hSbb : Sbb (n + 1) = (t.label.step σ S.hLR).boundaryBonds (n + 1))
    (hRbn : S.readRecs Sbb (C.R (n + 1) / 8 + 1) X (Fin.last n) ⊆ Rb (Fin.last n)) (hMw : (24 + 2 * F.RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM)
    (hSb : Sb ⊆ bStarO S.seqDom n) (hBw : ∀ b ∈ Bw, fineRec hmw' hC b ∈ Bo (Fin.last n))
    -- the numbers of the step
    (hδ : δ (Fin.last n) ≤ 1 / 32) (hδ0 : 0 ≤ δ (Fin.last n)) (hφ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hβ : 0 ≤ Q.βd) (ht₁ : 0 < t₁)
    (hεf : 𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) ≤ 𝔫.εf)
    (hadm : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, Cubes.IsConn Y → coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → ∀ {x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)}, x.IsBase G → x.LieForms G →
      IsStepArg S.P.hG S.seqDom (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q.βd t₀ n' γ₀ x.U x.A x.K x.ψ x.p →
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) (S.seqDom.ef ⁻¹' gset S.seqDom n Y)
        (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x))
    {Cb rs : ℝ} (hCb : 0 ≤ Cb)
    (hnums : ∀ (U₁ : Config N (SequenceAverages.N0 S.seqDom))
      (v : Form1 N (SequenceAverages.N0 S.seqDom) × Form2 N (SequenceAverages.N0 S.seqDom) × Form0 N (SequenceAverages.N0 S.seqDom) × Form1 N (SequenceAverages.N0 S.seqDom))
      (A : Fd N S.seqDom n), ‖(𝒞.g : ℂ) • A‖ ≤ rs → FieldNums O (Quad.move U₁ v) 𝒞.g A (Cb * ‖(𝒞.g : ℂ) • A‖))
    (hrs : 𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) ≤ rs)
    {Bb : ℝ} (hBb : Bb = Cb * (𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))))) (hrows : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂)
    -- the numbers of the old terms
    (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M) (hRj : ∀ i ≤ n + 1, 24 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1)
    {h₀ : ℕ} {c₀ C₀ αm r : ℝ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq S.seqDom n)) (hlog : G.IsLogRadius r) (hc₀ : c₀ ≤ 1 / 2) (hcr : 2 * c₀ ≤ r)
    (hle : G.carrier ≤ G.complexified) (hκ0 : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O 𝒞.g (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n))))) (hβ1 : F.β ≤ 1)
    (hLω : (C.L : ℝ) ^ 4 * layerOmega S.seqDom F ≤ 1 / 2) (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ n') (hn1 : 6 *
        (C.L : ℝ) ^ 3 * n' ≤ 1) (hs : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512)
    (hϱ : ∀ i : Fin (n + 1), 0 ≤ c.ϱ i) (hB₀ : 0 ≤ c.B₀) {Kb : ℕ → ℝ} (hW0 : ∀ m, 0 ≤ Kb m) {βw : ℝ} (hβw : 0 ≤ βw)
    (hg : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw) (hκc : κ ≤ c.κ) (hκ₂ : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp)
    {ts η cζ : ℝ} (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hsm : (2 + cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k))
    {ε₃ ε₄ ε₅ : ℝ}
    (hε₃ : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).image Sigma.fst,
      (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^
          (n - CoreTerm.rLayer c n j - 1) * c.ϱ j) ≤ ε₃)
    (hε₄ : 2 ^ 50 * PolymerGrid.D7 * ((C.L : ℝ) ^ C.eM) ^ 4 * (C.L : ℝ) ^ 8 * βw * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
      (Real.sqrt N * (t₀ + 10 * n') + 10 * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) ≤ ε₄)
    (hε₅ : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S.seqDom n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^ (n - (i : ℕ) - 1) * (c.B₀ * (2 * PolymerGrid.D7) +
          (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) + PolymerGrid.D7 * c.B₀) ≤ ε₅)
    (hε : ε₃ + ε₄ + ε₅ ≤ ε₂) (h0ε : 0 ≤ ε₃ + ε₄ + ε₅) :
    StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
      (fun Fl Y x => x.cutOuterFd S.P.hG hmw' hC 𝒞.g ϑ {b | b ∈ S.castBonds S.boundaryBonds} Tc Bw (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n) Fl)
      (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
      (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
      (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) Sb
      (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An
      (boundedArgs S.P.hG S.seqDom (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q.βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb
        (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r))
      t₀ n' γ₀ t₁ ((1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) ε₂ := by
  subst hBb
  have hL2 : 2 ≤ C.M * C.L := (by norm_num : 2 ≤ 8 * 1).trans (Nat.mul_le_mul hM8 C.L_pos)
  have hsets : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → _ := fun Y hY =>
    layerSets (S := S) (hj := hj) (hmw := hmw') (hC := hC) hΛ hnew (Nat.le_add_left 1 (C.R (n + 1) / 8)) hL2 hSbb hY
  refine StepParts.of_boundedArgs (𝒢 := hst.toStepGeometry hLR Q hQ OD hNt) (𝒞 := 𝒞) (O := O) (Λ₀ := Λ₀) (Q := fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hT := h.rIdx_reads)
    (τ := S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) (Sc := {b | b ∈ S.castBonds S.boundaryBonds}) (Tc := Tc) (Bw := Bw) (ϑ := ϑ) (i := Fin.last n) (δ := δ) (Bo := Bo)
    (Yt := S.fieldZone (C.R (n + 1) / 8 + 1) X) (Ys := S.formZone (C.R (n + 1) / 8 + 1) X)
    (𝒟 := S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r) hδ hδ0 hφ hθ hβ ht₁ rfl hSb hBw (fun Fl p Y _ hQY => (hAr Y hQY).mono fun _ hx => hx.2)
    (fun Y _ hQY => (hsets Y hQY).zone_t) (fun Y _ hQY => (hsets Y hQY).zone_s) (fun Y _ hQY => (hsets Y hQY).sites) (fun Y _ hQY z hz hz' => ?_)
    (fun Y _ hQY => (hsets Y hQY).start) (fun Y _ hQY b hb hbS => hRbn ((hsets Y hQY).bonds b hb hbS)) hεf hadm hCb hnums hrs hrows (fun Fl p Y hY hQY hr => ?_)
  · have h1 := gset_enlarge_subset hj Y (gset_mono (Cubes.subset_enlargeIter 3 Y) hz)
    obtain ⟨k1, k2⟩ := gset_inter_walkZone_spec (hj := hj) (k := C.R (n + 1) / 8 + 1) hMw (by omega) ((gset_subset_iff hj).2 hQY h1) hz'
    exact Finset.mem_inter.2 ⟨mem_termSites.2 k1, mem_labelSites.2 k2⟩
  · have hw : Fact (S.seqDom.IsWide (hst.toStepGeometry hLR Q hQ OD hNt).ΩD) := inferInstanceAs (Fact ((hst.toStepGeometry hLR Q hQ OD hNt).S.IsWide (hst.toStepGeometry hLR Q hQ OD hNt).ΩD))
    obtain ⟨b₃, b₄, b₅, k1, k2, k3, k4⟩ := exists_rangedPotentials (κ := κ) (p := p) h hc hlam hRb hAn hr hQY hL33 hM8 hRj hRR K hSq hlog hc₀ hcr hle hκ0 hmM hR hβ1 hLω ht₀ hn' hn1 hs hϱ hB₀ hW0
      hβw hg hκc hκ₂ hκp hη0 hη hη₀ hsm hcζ hζ hε₃ hε₄ hε₅ h0ε (fun x hx => hx.2.1)
    exact ⟨b₃, b₄, b₅, k1, k2, k3, k4.trans (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le)⟩

/-- **The parts of the potentials of a step at a free outer field** (`RepArgs.freeOuterFd`) of a size of at most `T`: the statement of `stepParts` for an arbitrary outer field with values in `𝔤^c` in the
place of the field `σ(r, h)`, with the same numbers. -/
theorem stepParts_free (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
    {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀}
    {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
      (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ : Finset (scaleGrid (hst.toStepGeometry hLR Q hQ OD hNt).S (n + 1)).Idx}
    {Sb Bw : Set (Bd (hst.toStepGeometry hLR Q hQ OD hNt).S n)} {An : Finset (Site (SequenceAverages.N0 S.seqDom))}
    {t₀ n' γ₀ Tm t₁ ε₂ : ℝ} {X : Finset (C.pi (n + 1) hk).Idx}
    -- the classes of the second family
    {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (hAr : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → ReadsClass (hst.toStepGeometry hLR Q hQ OD hNt) 𝒞.T (gset S.seqDom n Y) 𝒜r)
    -- the density
    (h : t.IsDensityTerm c Dc Sp) (hc : t.HasCountableBoundaryTerms) {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    (hlam : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj),
      (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).X Ωb
        ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).geo
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).ad
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).An)
    (hAn : ∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support →
      y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An)
    -- the sets
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hnew : σ.newΛ = Λ) {Sbb : ℕ → Set (Fin 4 × Site C.size)} (hSbb : Sbb (n + 1) = (t.label.step σ S.hLR).boundaryBonds (n + 1))
    (hMw : (24 + 2 * F.RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM)
    (hSb : Sb ⊆ bStarO S.seqDom n)
    -- the numbers of the step
    (hTm : 0 ≤ Tm) (hβ : 0 ≤ Q.βd) (ht₁ : 0 < t₁)
    (hεf : 𝒞.g * (t₁ + Tm) ≤ 𝔫.εf)
    (hadm : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, Cubes.IsConn Y → coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → ∀ {x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)}, x.IsBase G → x.LieForms G →
      IsStepArg S.P.hG S.seqDom (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q.βd t₀ n' γ₀ x.U x.A x.K x.ψ x.p →
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) (S.seqDom.ef ⁻¹' gset S.seqDom n Y)
        (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw' hC) x))
    {Cb rs : ℝ} (hCb : 0 ≤ Cb)
    (hnums : ∀ (U₁ : Config N (SequenceAverages.N0 S.seqDom))
      (v : Form1 N (SequenceAverages.N0 S.seqDom) × Form2 N (SequenceAverages.N0 S.seqDom) × Form0 N (SequenceAverages.N0 S.seqDom) × Form1 N (SequenceAverages.N0 S.seqDom))
      (A : Fd N S.seqDom n), ‖(𝒞.g : ℂ) • A‖ ≤ rs → FieldNums O (Quad.move U₁ v) 𝒞.g A (Cb * ‖(𝒞.g : ℂ) • A‖))
    (hrs : 𝒞.g * (t₁ + Tm) ≤ rs)
    {Bb : ℝ} (hBb : Bb = Cb * (𝒞.g * (t₁ + Tm))) (hrows : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂)
    -- the numbers of the old terms
    (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M) (hRj : ∀ i ≤ n + 1, 24 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1)
    {h₀ : ℕ} {c₀ C₀ αm r : ℝ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq S.seqDom n)) (hlog : G.IsLogRadius r) (hc₀ : c₀ ≤ 1 / 2) (hcr : 2 * c₀ ≤ r)
    (hle : G.carrier ≤ G.complexified) (hκ0 : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O 𝒞.g (t₁ + Tm)) (hβ1 : F.β ≤ 1)
    (hLω : (C.L : ℝ) ^ 4 * layerOmega S.seqDom F ≤ 1 / 2) (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ n') (hn1 : 6 *
        (C.L : ℝ) ^ 3 * n' ≤ 1) (hs : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512)
    (hϱ : ∀ i : Fin (n + 1), 0 ≤ c.ϱ i) (hB₀ : 0 ≤ c.B₀) {Kb : ℕ → ℝ} (hW0 : ∀ m, 0 ≤ Kb m) {βw : ℝ} (hβw : 0 ≤ βw)
    (hg : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw) (hκc : κ ≤ c.κ) (hκ₂ : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp)
    {ts η cζ : ℝ} (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hsm : (2 + cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k))
    {ε₃ ε₄ ε₅ : ℝ}
    (hε₃ : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).image Sigma.fst,
      (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^
          (n - CoreTerm.rLayer c n j - 1) * c.ϱ j) ≤ ε₃)
    (hε₄ : 2 ^ 50 * PolymerGrid.D7 * ((C.L : ℝ) ^ C.eM) ^ 4 * (C.L : ℝ) ^ 8 * βw * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
      (Real.sqrt N * (t₀ + 10 * n') + 10 * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) ≤ ε₄)
    (hε₅ : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S.seqDom n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^ (n - (i : ℕ) - 1) * (c.B₀ * (2 * PolymerGrid.D7) +
          (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) + PolymerGrid.D7 * c.B₀) ≤ ε₅)
    (hε : ε₃ + ε₄ + ε₅ ≤ ε₂) (h0ε : 0 ≤ ε₃ + ε₄ + ε₅) :
    StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
      (fun _ Y x => x.freeOuterFd hmw' hC Bw (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n))
      (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
      (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
      (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) Sb
      (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) (fun _ => Set.univ) An
      (fun Fl p => freeArgs S.P.hG S.seqDom hmw' hC (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q.βd t₀ n' γ₀ Tm Bw (Fin.last n)
        (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r Fl p))
      t₀ n' γ₀ t₁ Tm ε₂ := by
  subst hBb
  have hL2 : 2 ≤ C.M * C.L := (by norm_num : 2 ≤ 8 * 1).trans (Nat.mul_le_mul hM8 C.L_pos)
  have hsets : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → _ := fun Y hY =>
    layerSets (S := S) (hj := hj) (hmw := hmw') (hC := hC) hΛ hnew (Nat.le_add_left 1 (C.R (n + 1) / 8)) hL2 hSbb hY
  refine StepParts.of_freeArgs (𝒢 := hst.toStepGeometry hLR Q hQ OD hNt) (𝒞 := 𝒞) (O := O) (Λ₀ := Λ₀) (Q := fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hT := h.rIdx_reads)
    (τ := S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) (Bw := Bw) (i := Fin.last n) (Rb := fun _ => Set.univ)
    (Yt := S.fieldZone (C.R (n + 1) / 8 + 1) X) (Ys := S.formZone (C.R (n + 1) / 8 + 1) X)
    (𝒟 := S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r) hTm hβ ht₁ rfl hSb (fun Fl p Y _ hQY => (hAr Y hQY).mono fun _ hx => hx.2)
    (fun Y _ hQY => (hsets Y hQY).zone_t) (fun Y _ hQY => (hsets Y hQY).zone_s) (fun Y _ hQY => (hsets Y hQY).sites) (fun Y _ hQY z hz hz' => ?_)
    (fun Y _ hQY => (hsets Y hQY).start) (fun _ _ _ _ _ => Set.mem_univ _) hεf hadm hCb hnums hrs hrows (fun Fl p Y hY hQY hr => ?_)
  · have h1 := gset_enlarge_subset hj Y (gset_mono (Cubes.subset_enlargeIter 3 Y) hz)
    obtain ⟨k1, k2⟩ := gset_inter_walkZone_spec (hj := hj) (k := C.R (n + 1) / 8 + 1) hMw (by omega) ((gset_subset_iff hj).2 hQY h1) hz'
    exact Finset.mem_inter.2 ⟨mem_termSites.2 k1, mem_labelSites.2 k2⟩
  · have hw : Fact (S.seqDom.IsWide (hst.toStepGeometry hLR Q hQ OD hNt).ΩD) := inferInstanceAs (Fact ((hst.toStepGeometry hLR Q hQ OD hNt).S.IsWide (hst.toStepGeometry hLR Q hQ OD hNt).ΩD))
    obtain ⟨b₃, b₄, b₅, k1, k2, k3, k4⟩ := exists_rangedPotentials (κ := κ) (p := p) h hc hlam (fun _ _ _ _ _ => Set.mem_univ _) hAn hr hQY hL33 hM8 hRj hRR K hSq hlog hc₀ hcr hle hκ0 hmM hR hβ1 hLω ht₀ hn' hn1 hs hϱ hB₀ hW0
      hβw hg hκc hκ₂ hκp hη0 hη hη₀ hsm hcζ hζ hε₃ hε₄ hε₅ h0ε (fun x hx => hx.1)
    exact ⟨b₃, b₄, b₅, k1, k2, k3, k4.trans (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le)⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
