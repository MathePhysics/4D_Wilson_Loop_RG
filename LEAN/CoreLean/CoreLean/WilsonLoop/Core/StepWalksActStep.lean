module

public import CoreLean.PairTerms13
public import CoreLean.StepActExists
public import CoreLean.StepActSecond
public import CoreLean.StepNewTermsGrid
public import CoreLean.WilsonLoop.Core.StepWalksOperators
public import CoreLean.WilsonLoop.Core.StepWalksTransfer
public import CoreLean.WilsonLoop.Core.WalkFamilySecondEntry

/-!
# Upstream's walk families of a step in the form of `lem:square-root-walks`, `lem:logarithm-walks`

Upstream proves the walk families of the unit form `Γ_S(𝐔, 𝐉)` on a step as one structure
(`WalkFamilies.ActStep`, with the numbers `WalkFamilies.ActNums`; its fields are
`WalkFamilies.UnitPieces` and `WalkFamilies.UnitRoot`), which exists at every step with a large
block (`WalkFamilies.exists_actStep`), and proves `lem:walk-locality` for the family of
`log(Γ_S/γ_r)` (`WalkFamilies.famL_grid`).  Its walks and terms are given by formulas, so that the
families of two steps can be compared.  This file reads them in the form of `Core/StepWalks.lean`.

**The order of the constants.**  Upstream chooses all numbers of `ActNums`, the rate `δ_I` included,
after the Hölder exponent `β` of the local domains, whereas the Core chooses the rate from `L` and
`G` (`lem:unit-second-entry`).  Hence these families do not prove
`exists_walkNumbers_isSecondEntryWalks` and `exists_walkNumbers_isResolventWalks` of
`Core/StepWalksExistence.lean`, which keep the order of the Core.  They serve the users who fix `β`
before the rate.

**The size of the torus.**  The existence statements of this file (`exists_actStep_of_isWalkStep`,
`exists_isLogWalks_walkLocality`) and `lem:walk-locality` assume `10 · L^{m_M} < L^{m_𝕋}` on every
step.  This is upstream's condition and is absent from the Core, whose `def:sequence` asks only
`M ≤ L^{m_𝕋}` (ledger entry 2693).  The statements of `Core/StepWalksExistence.lean` do not have it.

## Main statements

* `WalkFamilies.ActStep.exists_isSecondEntryWalks` (`lem:unit-second-entry`(ii)),
  `WalkFamilies.ActStep.exists_isResolventWalks` (`lem:unit-second-entry`(iii)),
  `WalkFamilies.ActStep.exists_isInvSqrtWalks` (`lem:square-root-walks`),
  `WalkFamilies.ActStep.exists_isLogWalks` (`lem:logarithm-walks`): the families of a step, with
  `lem:second-entry`(i).
* `WalkFamilies.ActStep.walkLocalityConcl`: `lem:walk-locality` for the families of
  `log(Γ_S/γ_r)` of two steps, under every grid map in the region of the steps.
* `exists_actStep_of_isWalkStep`: upstream's structure `ActStep` exists at the steps of the Core
  (`IsWalkStep`), with upstream's order of the numbers.
* `exists_isLogWalks_walkLocality`: numbers, and with them families of `log(Γ_S/γ_r)` of all steps
  at once, which are families of `lem:logarithm-walks` and correspond under the grid maps.
* `GridMaps.WGrid.WalkLocalityConcl.pairTerms`: the correspondence of two families in the form of
  the hypothesis of `lem:pair-terms`(iii) (upstream's `PairTerms.pair_terms_iii`).

The family of `Γ_S(𝐔, 0)` is not given in the form `IsUnitFormWalks`: upstream's walks have the
radii at most `2` or `R_X`, the Core's `0` or `R_X` (`exists_walkNumbers_isUnitFormWalks`).

## References

* Core, `lem:unit-second-entry`, `lem:square-root-walks`, `lem:logarithm-walks`,
  `lem:second-entry`, `def:grid-maps`, `lem:walk-locality`, `lem:pair-terms`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap ConcretePairing GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ}

/-! ### The numbers -/

/-- The numbers `c_cube`, `c_E`, `c_Γ`, `c'_Γ`, `a_w` among upstream's numbers of the families of a
step. -/
@[simps]
def _root_.CoreLean.WalkFamilies.ActNums.walkNumbers (F : ActNums) : WalkNumbers where
  ccube := F.ccube
  cE := F.cE
  cGam := F.cGam
  cGam' := F.cGam'
  aw := F.aw

/-- **The local domains of numbers below those of a step lie in the local domains of the step**
(`𝔔_{ΓX}` of `lem:unit-second-entry`), for a smaller `γ` and the radii `R_X = 50L`, `R_W = 200L`. -/
theorem _root_.CoreLean.WalkFamilies.ActNums.qGamX_subset_dom {F : ActNums} (G : GaugeGroup N)
    {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (hRW : F.RW = 200 * T.L)
    (hRX : F.RX = 50 * T.L) {c a : ℝ} (hF : F.walkNumbers.IsSmall c a) {d : WalkNumbers}
    (hd : d.IsSmall F.cGam' a) {γ γ' : ℝ} (hγ : γ ≤ γ') (n : ℕ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX (N := N) G hM hR n γ F.β q r ⊆ F.dom G γ' (T := T) n (hM := hM) (hR := hR) q r := by
  rw [ActNums.dom, hRW, hRX]
  exact hF.qGamX_subset_of_isSmall G hd hγ n F.β q r

/-- **The local domains `𝔔_{ΓX}` of two settings correspond** under the grid maps (upstream's
`QGamXT_corr`). -/
theorem WalkNumbers.qGamX_corr (d : WalkNumbers) (G : GaugeGroup N) {T T' : SeqDom}
    (hL : T'.L = T.L) (hk : T'.k = T.k) {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {hM' : 12 ≤ T'.L ^ T'.mM} {hR' : 12 * T'.L ≤ T'.R} (n : ℕ) (γ β : ℝ) :
    DomCorr (d.qGamX G hM hR n γ β) (d.qGamX G hM' hR' n γ β) := by
  have h : d.qGamX G hM' hR' n γ β =
      QGamXT G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' γ β :=
    congrArg (fun L ↦ QGamXT G d.ccube d.cE (50 * L) d.cGam (200 * L) n d.cGam' γ β) hL
  rw [h]
  exact QGamXT_corr hL hk G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' γ β

/-! ### The families of a step -/

end CoreLean.WilsonLoop

namespace CoreLean.WalkFamilies.ActStep

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal RetainedUnit
  MultiscaleAverages ContinuousLinearMap ConcretePairing GridMaps WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums}
  {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {γ CD : ℝ} (A : ActStep hG rM F hj hmw hC ΩD γ CD)
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

include A in
/-- **The coordinate settings of the step exist** at the quadruples of the expansions. -/
theorem exists_isStepCoord {Φ : Quad (walkSeq S n mw hmw hC) N}
    (hΦ : IsWalkQuad G A.hD F.RW (F.dom G γ n (hM := A.hM) (hR := A.hR)) F.aw Φ) :
    ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, IsStepCoord S n rM Φ.U σ :=
  ((A.fam ∅ (Set.empty_subset _)).1.expF Φ (isWalkQuad_iff.1 hΦ)).1

/-- **`lem:unit-second-entry`(ii)**: upstream's family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` of a step, with
the constants `(C_D, 0, δ_I)`.  The constant of the Core is `C_I γ`, with `C_I` independent of `γ`;
upstream's `exists_actStep` takes `C_D = C_I γ` in its proof, and states only that `C_D` is chosen
after `γ`. -/
theorem exists_isSecondEntryWalks (hRX : 32 * S.L ≤ F.RX + 9) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsSecondEntryWalks hG Sb (F.dom G γ n (hM := A.hM) (hR := A.hR)) F.aw rM CD F.δI
      (⟨_, (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).ω, b,
        (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K⟩ :
          DataFamily A.hD F.RW N) := by
  have P := (A.fam Sb hSb).1
  obtain ⟨b, hb⟩ := P.famD
  exact ⟨b, .of_isWalkFamily hG hb P.restrD (fun ι Φ _ ↦ P.lieD ι Φ)
    (WalkTermFamily.isPairFunction_iff_seProper.2
      (seProper_stFU A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.γbU))
    fun Φ hΦ ↦ P.expD Φ (isWalkQuad_iff.1 hΦ)⟩

/-- **`lem:unit-second-entry`(iii), `thm:unit-lattice`(v)**: upstream's family of
`(x + Γ_S(𝐔, 𝐉))^{-1}`, `x ∈ [0, γ_r]`, of a step, with the constants `(2C^U_inv, 0, δ_I)`. -/
theorem exists_isResolventWalks (hRX : 32 * S.L ≤ F.RX + 9) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsResolventWalks hG Sb (F.dom G γ n (hM := A.hM) (hR := A.hR)) F.aw rM F.γr
      (2 * F.CinvU) F.δI
      (⟨_, stω₁ hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb, fun _ ↦ b,
        stK₁ hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU
          Sb⟩ : DataParamFamily A.hD F.RW N) := by
  have P := (A.fam Sb hSb).1
  obtain ⟨b, hb⟩ := P.famK
  -- the terms are compressed by `1_S`
  let D := stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb
  have hD' : (⟨_, D.ω, 0, D.K⟩ :
      DataFamily A.hD F.RW N).IsCompressedBy (restrS S n Sb) (restrS S n Sb) := P.restrD
  have h₀ (x : ℝ) : (⟨_, stω₀ A.hD F.RW F.RX F.hRW F.hRXW, 0, stK₀ hG A.hD F.hme A.heM F.RW F.RX
      F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF Sb x⟩ :
      DataFamily A.hD F.RW N).IsCompressedBy (restrS S n Sb) (restrS S n Sb) := by
    rw [restrS_eq]
    exact isCompressedBy_uipKR hG _ _ _ _ _ _
  refine ⟨b, .of_isWalkFamily hG hb P.contK
    (fun x _ ↦ WalkTermFamily.IsCompressedBy.resolvent hD' (h₀ x) b)
    (fun x hx ι Φ _ ↦ P.lieK x hx ι Φ) (fun x _ ↦ WalkTermFamily.isPairFunction_iff_seProper.2
      (seProper_stK₁ A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam
        F.cGam'U F.γbF F.γbU x)) fun x hx Φ hΦ ↦ P.expK x hx Φ (isWalkQuad_iff.1 hΦ)⟩

/-- **`lem:square-root-walks`**: upstream's family of `Γ_S(𝐔, 𝐉)^{-1/2}` of a step, with the
constants `(C_{1/2}, 0, δ_I/8)`. -/
theorem exists_isInvSqrtWalks (hRX : 32 * S.L ≤ F.RX + 9) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsInvSqrtWalks hG Sb (F.dom G γ n (hM := A.hM) (hR := A.hR)) F.aw rM F.CT (F.δI / 8)
      (⟨_, A.ωT₀ Sb, b, A.KT₀ Sb⟩ : DataFamily A.hD F.RW N) := by
  have P := (A.fam Sb hSb).2
  obtain ⟨b, hb⟩ := P.famT
  refine ⟨b, .of_mapsTo hG hb P.restrT fun ι Φ _ ↦ P.lieT ι Φ,
    WalkTermFamily.isPairFunction_iff_seProper.2
      (seProper_stKT A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam
        F.cGam'U F.γbF F.γbU F.γr), fun Φ hΦ σ hσ hA ↦ ?_⟩
  obtain ⟨hlie, hsymm, hpos⟩ := real_of_isSymmPosDefOn hG hA
  obtain ⟨X, hXR, hXe, hX⟩ := P.expT Φ (isWalkQuad_iff.1 hΦ) σ hσ hlie hsymm hpos
  exact ⟨X, isInvSqrtOn_restrS hG hXR fun μ hμ ↦
    ⟨(hX μ hμ).1, (hX μ hμ).2.1, (hX μ hμ).2.2.2.1, (hX μ hμ).2.2.2.2⟩, hXe⟩

/-- **`lem:logarithm-walks`**: upstream's family of `log(Γ_S(𝐔, 𝐉)/γ_r)` of a step, with the
constants `(C_log, 0, δ_I/8)`. -/
theorem exists_isLogWalks (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 < F.γr) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsLogWalks hG Sb (F.dom G γ n (hM := A.hM) (hR := A.hR)) F.aw rM F.γr F.CL (F.δI / 8)
      (⟨A.IL Sb, A.ωL Sb, b, A.KL Sb⟩ : DataFamily A.hD F.RW N) := by
  have P := (A.fam Sb hSb).2
  obtain ⟨b, hb⟩ := P.famL
  refine ⟨b, .of_mapsTo hG hb P.restrL fun ι Φ _ ↦ P.lieL ι Φ,
    WalkTermFamily.isPairFunction_iff_seProper.2
      (seProper_stKL A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam
        F.cGam'U F.γbF F.γbU F.γr), fun Φ hΦ σ hσ hA ↦ ?_⟩
  obtain ⟨hlie, hsymm, hpos⟩ := real_of_isSymmPosDefOn hG hA
  obtain ⟨X, hXR, hXe, -, hX⟩ := P.expL Φ (isWalkQuad_iff.1 hΦ) σ hσ hlie hsymm hpos
  exact ⟨X, isLogOn_restrS hG hγr hA hXR hX, hXe⟩

end CoreLean.WalkFamilies.ActStep

/-! ### The locality between two steps -/

namespace CoreLean.GridMaps.WGrid

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

variable {N : ℕ}

/-- **A grid setting with other radii `e`, `m'` of the local sequences of its cubes**: the
sequences, the set and the grid map of `H`, with the radii of upstream's `WGrid.ofSetting`.  The
conclusion of `lem:walk-locality` (`WGrid.WalkLocalityConcl`) does not depend on these radii. -/
def withRadii (H : WGrid) (hO : H.InRegion) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ H.T.mM) (heM' : e + 1 ≤ H.T'.mM) {RW : ℕ} (hRW : 30 ≤ RW)
    (hsz : (20 + 2 * RW) * H.S.L * H.S.L ^ H.mw ≤ H.S.L ^ H.S.mM)
    (hsz' : (20 + 2 * RW) * H.S'.L * H.S'.L ^ H.mw ≤ H.S'.L ^ H.S'.mM)
    (hT : 10 * H.S.L ^ H.S.mM < H.S.L ^ H.S.mT) (hT' : 10 * H.S'.L ^ H.S'.mM < H.S'.L ^ H.S'.mT)
    (hL : 5 ≤ H.S.L) : WGrid :=
  let B := ofSetting H.S H.S' H.n H.hn H.hk H.hL H.mw H.hmw H.hmw' H.hC H.hC' H.hR4 H.hR4' H.hM H.hR
    H.hM' H.hR' H.hWd H.hWd' H.hD H.hD' H.X H.τ hO (fun x hx ↦ (H.hOcorr x hx).2 (hO x hx)) e m'
    hme heM heM' RW hRW hsz hT hsz' hT' hL H.hmw4
  { H with
    e := e
    m' := m'
    hme := hme
    heM := heM
    heM' := heM'
    ρB := B.ρB
    Rd := B.Rd
    R := B.R
    hρB := B.hρB
    hρB3 := B.hρB3
    hρB9 := B.hρB9
    hρB10 := B.hρB10
    hNB := B.hNB
    hNB' := B.hNB'
    hRR := B.hRR
    hsmall := B.hsmall
    hsmall' := B.hsmall'
    hRd := B.hRd
    hpu := B.hpu }

/-- **The conclusion of `lem:walk-locality` does not depend on the radii of the local sequences**
(`WGrid.withRadii`). -/
theorem walkLocalityConcl_withRadii_iff {H : WGrid} {hO : H.InRegion} {e m' : ℕ} {hme : m' + 1 ≤ e}
    {heM : e + 1 ≤ H.T.mM} {heM' : e + 1 ≤ H.T'.mM} {RW₀ : ℕ} {hRW : 30 ≤ RW₀}
    {hsz : (20 + 2 * RW₀) * H.S.L * H.S.L ^ H.mw ≤ H.S.L ^ H.S.mM}
    {hsz' : (20 + 2 * RW₀) * H.S'.L * H.S'.L ^ H.mw ≤ H.S'.L ^ H.S'.mM}
    {hT : 10 * H.S.L ^ H.S.mM < H.S.L ^ H.S.mT} {hT' : 10 * H.S'.L ^ H.S'.mM < H.S'.L ^ H.S'.mT}
    {hL : 5 ≤ H.S.L} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁']
    [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
    {RW : ℕ} {𝔔 : DomFamily (S := H.T) (hM := H.hM) (hR := H.hR) (N := N)}
    {𝔔' : DomFamily (S := H.T') (hM := H.hM') (hR := H.hR') (N := N)} {I I' : Type*}
    {ω : I → RWalk H.hD RW} {K : I → Quad H.T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk H.hD' RW}
    {K' : I' → Quad H.T' N → E₁' →L[ℂ] E₂'} :
    (H.withRadii hO hme heM heM' hRW hsz hsz' hT hT' hL).WalkLocalityConcl T₁ T₂ 𝔔 𝔔' ω K ω' K' ↔
      H.WalkLocalityConcl T₁ T₂ 𝔔 𝔔' ω K ω' K' :=
  Iff.rfl

/-- **The conclusion of `lem:walk-locality` depends on the terms at the admissible quadruples
only.** -/
theorem WalkLocalityConcl.congr {H : WGrid} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁']
    [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
    {RW : ℕ} {𝔔 : DomFamily (S := H.T) (hM := H.hM) (hR := H.hR) (N := N)}
    {𝔔' : DomFamily (S := H.T') (hM := H.hM') (hR := H.hR') (N := N)} {I I' : Type*}
    {ω : I → RWalk H.hD RW} {K K₁ : I → Quad H.T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk H.hD' RW}
    {K' K₁' : I' → Quad H.T' N → E₁' →L[ℂ] E₂'} (h : H.WalkLocalityConcl T₁ T₂ 𝔔 𝔔' ω K ω' K')
    (hK : ∀ ι Φ, WalkFamilies.Admissible H.hD RW 𝔔 (ω ι).X Φ → K₁ ι Φ = K ι Φ)
    (hK' : ∀ ι Φ, WalkFamilies.Admissible H.hD' RW 𝔔' (ω' ι).X Φ → K₁' ι Φ = K' ι Φ) :
    H.WalkLocalityConcl T₁ T₂ 𝔔 𝔔' ω K₁ ω' K₁' := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι ↦ ⟨(he ι).1, fun Φ Φ' hΦ ↦ ⟨((he ι).2 Φ Φ' hΦ).1, fun hadm f ↦ ?_⟩⟩⟩
  rw [hK _ _ hadm, hK' _ _ (((he ι).2 Φ Φ' hΦ).1.1 hadm)]
  exact ((he ι).2 Φ Φ' hΦ).2 hadm f

end CoreLean.GridMaps.WGrid

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ}

/-- **`lem:walk-locality` for the families of `log(Γ_S/γ_r)` of two steps** with the same numbers:
they correspond under every grid map of a set `X ⊆ 𝒪` of fine sites, for sets of bonds which
correspond at the bonds with both ends in `X`, on all corresponding local domains inside those of
the steps.  Upstream's `famL_grid` with the radii of the steps in the grid setting
(`WGrid.withRadii`). -/
theorem _root_.CoreLean.WalkFamilies.ActStep.walkLocalityConcl [NeZero N] {G : GaugeGroup N}
    {hG : G.LieInput} {rM : ℝ} {F : ActNums} {γ CD CD' : ℝ} (H : WGrid) {hj : H.n + 1 ≤ H.S.k}
    {hj' : H.n + 1 ≤ H.S'.k} (A : ActStep hG rM F hj H.hmw H.hC H.ΩD γ CD)
    (A' : ActStep hG rM F hj' H.hmw' H.hC' H.ΩD' γ CD') (hO : H.InRegion) (hΩ : H.S.Ω (H.n + 2) = ∅)
    (hΩ' : H.S'.Ω (H.n + 2) = ∅) (hRX : 32 * H.S.L ≤ F.RX) (hRW : 30 ≤ F.RW) (hRWX : F.RW ≠ F.RX)
    (hγ : 0 < γ) (hγr : 0 < F.γr) (hT : 10 * H.S.L ^ H.S.mM < H.S.L ^ H.S.mT)
    (hT' : 10 * H.S'.L ^ H.S'.mM < H.S'.L ^ H.S'.mT)
    {Sb : Set (Fin 4 × Site (nn (hS H.S) H.S.mT H.S.k H.n))} (hSb : Sb ⊆ bStarO H.S H.n)
    {Sb' : Set (Fin 4 × Site (nn (hS H.S') H.S'.mT H.S'.k H.n))} (hSb' : Sb' ⊆ bStarO H.S' H.n)
    (hSS : ∀ (c : LBond H.T) (hc : initialFine H.T c ∈ H.X), WGrid.bondEnd H.T c ∈ H.X →
      (H.lbMap c hc ∈ sBondSet H.S' H.n Sb' ↔ c ∈ sBondSet H.S H.n Sb))
    {𝔔 : DomFamily (S := H.T) (hM := H.hM) (hR := H.hR) (N := N)}
    {𝔔' : DomFamily (S := H.T') (hM := H.hM') (hR := H.hR') (N := N)}
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ F.dom G γ (T := H.T) H.n (hM := H.hM) (hR := H.hR) q r)
    (hc : DomCorr 𝔔 𝔔') (hc' : DomCorr 𝔔' 𝔔) :
    H.WalkLocalityConcl H.inn.transportD H.inn.transportD 𝔔 𝔔' (A.ωL Sb) (A.KL Sb) (A'.ωL Sb')
      (A'.KL Sb') := by
  have h28 := A.h28
  let W := H.withRadii hO F.hme A.heM A'.heM hRW A.size A'.size hT hT' (by omega)
  have hW : W.inn.InRegion := fun x hx ↦ hO x (H.inner_sub hx)
  have hF := famL_grid W.inn A A' hSb hSb' (fun c hc ↦ (H.lbS_iff hSS c hc).symm) hW
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ hΩ hΩ' hRX hRWX hγ hγr hT rfl rfl hT'
  exact WGrid.walkLocalityConcl_withRadii_iff.1 <|
    W.walkLocality_of (H.hsm_of A.size hT) (H.hsm_of' A'.size hT') hc hc'
      (FamTransport.mono_dom h𝔔 hF)

/-! ### The existence theorem -/

section Existence

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} (hL : 28 ≤ L)

include hL in
/-- **Upstream's structure `ActStep` exists at the steps of the Core** (`IsWalkStep`): upstream's
`exists_actStep` with the same order of the numbers.  There is `r_max > 0`, which depends on `L`
and `G` only, such that for every `β ∈ (0, 1)`, every radius `r_M ∈ (0, r_max]` and every `c_J > 0`
there are numbers `F` with `c_Γ ≤ c_J` and `m_{w,0} ≥ 4`; for every `m_w ≥ m_{w,0}` there are `ϱ`
and `γ_U`, and for every `γ ∈ (0, γ_U]` a constant `C_D`, such that every step with block size
`M ≥ ϱ` and `10 M < L^{m_𝕋}` has the structure on every wide Dirichlet domain.  The last condition
is upstream's; it is absent from the Core, whose `def:sequence` asks only `M ≤ L^{m_𝕋}` (ledger
entry 2693). -/
theorem exists_actStep_of_isWalkStep (R₀ : SeqDom) (hR₀ : R₀.L = L) :
    ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
      ∀ cJ : ℝ, 0 < cJ → ∃ (F : ActNums) (mw₀ : ℕ) (ϱ γU : ℕ → ℝ) (CD : ℕ → ℝ → ℝ),
        F.RW = 200 * L ∧ F.RX = 50 * L ∧ F.β = β ∧ F.walkNumbers.IsSmall (1 / 256) F.aw ∧
        1 ≤ F.γr ∧ F.cGam ≤ cJ ∧ 4 ≤ mw₀ ∧ (∀ mw, 0 < γU mw) ∧
        ∀ {mw : ℕ} {S : SeqDom} {n : ℕ}, mw₀ ≤ mw → ∀ h : IsWalkStep L mw (ϱ mw) 0 S n,
          10 * S.L ^ S.mM < S.L ^ S.mT → ∀ γ : ℝ, 0 < γ → γ ≤ γU mw →
          ∀ (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
            {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {hM hR},
            GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD →
            ActStep hG rM F (S := S) (n := n) h.lt_k hmw hC ΩD γ (CD mw γ) := by
  subst hR₀
  obtain ⟨rMax, hrMax, E⟩ := exists_actStep hG (GaugeGroup.isClosed_mats G)
    (isConnected_iff_connectedSpace.2 inferInstance) R₀ hL
  refine ⟨rMax, hrMax, fun β hβ hβ1 rM hrM hrM' cJ hcJ ↦ ?_⟩
  obtain ⟨F, mw₀, hRW, hRX, hβF, hc', hcG, hcE, hcc, hc, haw, hγr, hcΓ, E⟩ :=
    E β hβ hβ1 rM hrM hrM' cJ hcJ
  have E' (mw : ℕ) : ∃ (γU ϱ : ℝ) (CD : ℝ → ℝ), 0 < γU ∧ ∀ γ, 0 < γ → γ ≤ γU → mw₀ ≤ mw →
      ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
      ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
      ϱ ≤ (S.L : ℝ) ^ S.mM → ∀ (hmw : mw ≤ (oldSeq S n).mM)
        (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT S.L S.mT)))
        [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) →
        ActStep hG rM F hj hmw hC ΩD γ (CD γ) := by
    by_cases h : mw₀ ≤ mw
    · obtain ⟨γU, ϱ, hγU, H⟩ := E mw h
      choose! CD H using H
      exact ⟨γU, ϱ, CD, hγU, fun γ hγ hγ' _ S n hSL hj hT hR hΩ ↦
        H γ hγ hγ' S n hSL hj hT hR hΩ⟩
    · exact ⟨1, 0, 0, one_pos, fun _ _ _ h' ↦ (h h').elim⟩
  choose γU ϱ CD hγU E' using E'
  refine ⟨F, max mw₀ 4, ϱ, γU, CD, hRW, hRX, hβF, ⟨hc', hcG, hcE, hcc, hc, haw, le_rfl⟩, hγr, hcΓ,
    le_max_right _ _, hγU, fun {mw S n} hmw₀ h hT γ hγ hγ' hmw hC ΩD _ hM hR hD ↦ E' mw γ hγ hγ'
      ((le_max_left _ _).trans hmw₀) S n h.L_eq h.lt_k hT h.le_R h.Ω_eq_empty ?_ hmw hC ΩD
      fun _ _ ↦ hD⟩
  have := h.le_blockSize
  rw [← h.L_eq] at this
  exact_mod_cast this

include hG hL

/-- **Walk families of the logarithm which satisfy `lem:walk-locality`** (Core
`lem:logarithm-walks`, `lem:walk-locality`): for every `β ∈ (0, 1)` there are

* numbers `γ_r ≥ 1`, a rate `δ > 0`, a constant `C_log`, the thresholds `c`, `a` of the numbers of
  the local domains and of `thm:walks` (`WalkNumbers.IsSmall`) and `m_{w,0} ≥ 4`, which depend on
  `L`, `G` and `β` only, and for every `m_w` a lower bound `ϱ(m_w)` of the block size and a number
  `γ_U(m_w)`;
* families `W` of all steps with `10 M < L^{m_𝕋}`, one for each step, wide Dirichlet domain and set
  `S` of bonds, chosen
  before the numbers `d` of the local domains and `γ`,

such that for all numbers `d` below the thresholds, `γ ∈ (0, γ_U]` and every radius `r_M` of the
coordinate settings:

* the family of every step and every `S ⊆ 𝖻^*(𝒪)` has the properties of `lem:logarithm-walks`
  (`IsLogWalks`) on the local domains `𝔔_{ΓX}` of `d` and `γ`, with the constants
  `(C_log, 0, δ)`;
* the families of two steps correspond under every grid map of a set `X ⊆ 𝒪` of fine sites
  (`WGrid`, `WGrid.WalkLocalityConcl`: upstream's `lem:walk-locality`), for sets of bonds which
  correspond at the bonds with both ends in `X`.

The condition `10 M < L^{m_𝕋}` on the steps is upstream's; it is absent from the Core, whose
`def:sequence` asks only `M ≤ L^{m_𝕋}` (ledger entry 2693).  The rate is chosen after `β`, whereas
the Core chooses it from `L` and `G` (see the module docstring).  The radius `R_W` is a variable
with `R_W = 200L`, since the families of two steps are compared at one radius, whereas the block
sizes `S.L`, `S'.L` of the two sequences are equal to `L`, but not by definition. -/
theorem exists_isLogWalks_walkLocality :
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (γr δ c a Clog : ℝ) (mw₀ : ℕ) (ϱ γU : ℕ → ℝ), 1 ≤ γr ∧ 0 < δ ∧ 0 < c ∧ c ≤ 1 / 256 ∧
        0 < a ∧ 4 ≤ mw₀ ∧ 0 ≤ Clog ∧ (∀ mw, 0 < γU mw) ∧
      ∃ W : ∀ {mw : ℕ} {S : SeqDom} {n : ℕ}, mw₀ ≤ mw → IsWalkStep L mw (ϱ mw) 0 S n →
          10 * S.L ^ S.mM < S.L ^ S.mT → ∀ {RW : ℕ}, RW = 200 * L → ∀ {hmw hC hM hR}
          {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
          (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD),
          Set (Fin 4 × Site (nn (hS S) S.mT S.k n)) → DataFamily hD RW N,
        (∀ {mw S n} (hmw₀ : mw₀ ≤ mw) (h : IsWalkStep L mw (ϱ mw) 0 S n)
          (hT : 10 * S.L ^ S.mM < S.L ^ S.mT) {RW} (hRW : RW = 200 * L)
          {hmw hC hM hR} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
          (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD), ∀ Sb ⊆ bStarO S n,
          ∀ d : WalkNumbers, d.IsSmall c a →
          ∀ γ, 0 < γ → γ ≤ γU mw → ∀ rM, IsLogWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Clog δ
            (W hmw₀ h hT hRW hD Sb)) ∧
        ∀ (H : WGrid) (hmw₀ : mw₀ ≤ H.mw) (h : IsWalkStep L H.mw (ϱ H.mw) 0 H.S H.n)
          (h' : IsWalkStep L H.mw (ϱ H.mw) 0 H.S' H.n) (hT : 10 * H.S.L ^ H.S.mM < H.S.L ^ H.S.mT)
          (hT' : 10 * H.S'.L ^ H.S'.mM < H.S'.L ^ H.S'.mT), H.InRegion →
          ∀ {RW} (hRW : RW = 200 * L), ∀ Sb ⊆ bStarO H.S H.n, ∀ Sb' ⊆ bStarO H.S' H.n,
          (∀ (c : LBond H.T) (hc : initialFine H.T c ∈ H.X), WGrid.bondEnd H.T c ∈ H.X →
            (H.lbMap c hc ∈ sBondSet H.S' H.n Sb' ↔ c ∈ sBondSet H.S H.n Sb)) →
          ∀ d : WalkNumbers, d.IsSmall c a → ∀ γ, 0 < γ → γ ≤ γU H.mw →
          H.WalkLocalityConcl H.inn.transportD H.inn.transportD (d.qGamX G H.hM H.hR H.n γ β)
            (d.qGamX G H.hM' H.hR' H.n γ β) (W hmw₀ h hT hRW H.hD Sb).walk
            (W hmw₀ h hT hRW H.hD Sb).term (W hmw₀ h' hT' hRW H.hD' Sb').walk
            (W hmw₀ h' hT' hRW H.hD' Sb').term := by
  intro β hβ hβ1
  by_cases hL' : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · -- there is no step with this block size
    exact ⟨1, 1, 1 / 256, 1, 0, 4, 0, fun _ ↦ 1, le_rfl, one_pos, by norm_num, le_rfl, one_pos,
      le_rfl, le_rfl, fun _ ↦ one_pos, fun _ h ↦ (hL' ⟨_, h.L_eq⟩).elim,
      fun _ h ↦ (hL' ⟨_, h.L_eq⟩).elim, fun _ _ h ↦ (hL' ⟨_, h.L_eq⟩).elim⟩
  obtain ⟨R₀, hR₀⟩ := hL'
  obtain ⟨r, hr, E⟩ := exists_actStep_of_isWalkStep hG hL R₀ hR₀
  obtain ⟨F, mw₀, ϱ, γU, CD, hRWF, hRXF, rfl, hF, hγr, -, hmw₀4, hγU, E⟩ :=
    E β hβ hβ1 r hr le_rfl 1 one_pos
  -- the structure at `γ = γ_U`, whose local domains contain those of every smaller `γ`
  replace E {mw : ℕ} {S : SeqDom} {n : ℕ} (hmw₀ : mw₀ ≤ mw) (h : IsWalkStep L mw (ϱ mw) 0 S n)
      (hT : 10 * S.L ^ S.mM < S.L ^ S.mT) := E hmw₀ h hT (γU mw) (hγU mw) le_rfl
  have hγr0 : 0 < F.γr := one_pos.trans_le hγr
  have hRX {S : SeqDom} (hS : S.L = L) : 32 * S.L ≤ F.RX := by omega
  classical
  refine ⟨F.γr, F.δI / 8, F.cGam', F.aw, F.CL, mw₀, ϱ, γU, hγr, by linarith [F.δI_pos],
    hF.cGam'_pos, hF.cGam'_le.trans hF.cGam_le_of_le, hF.aw_pos, hmw₀4, F.CL_nonneg, hγU,
    fun {mw S n} hmw₀ h hT {RW} hRW {hmw hC hM hR} {ΩD} _ hD Sb ↦ by
      obtain rfl : F.RW = RW := hRWF.trans hRW.symm
      exact ⟨_, (E hmw₀ h hT hmw hC hD).ωL Sb, if hSb : Sb ⊆ bStarO S n then
        ((E hmw₀ h hT hmw hC hD).exists_isLogWalks (by have := hRX h.L_eq; omega) hγr0 hSb).choose
        else 0, (E hmw₀ h hT hmw hC hD).KL Sb⟩, ?_, ?_⟩
  · intro mw S n hmw₀ h hT RW hRW hmw hC hM hR ΩD _ hD Sb hSb d hd γ _ hγ rM
    obtain rfl : F.RW = RW := hRWF.trans hRW.symm
    have A := E hmw₀ h hT hmw hC hD
    have hsub := ActNums.qGamX_subset_dom G (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR)
      (hRWF.trans (congrArg (200 * ·) h.L_eq.symm)) (hRXF.trans (congrArg (50 * ·) h.L_eq.symm)) hF
      hd hγ n
    have hlog := (A.exists_isLogWalks (by have := hRX h.L_eq; omega) hγr0 hSb).choose_spec
    refine IsLogWalks.changeRadius hG (r := r) ?_ (fun Φ hΦ ↦
      A.exists_isStepCoord (hΦ.mono hsub hd.aw_le)) rM
    simp only [dite_eq_left hSb]
    exact hlog.mono hG hsub hd.aw_le le_rfl
  · intro H hmw₀ h h' hT hT' hO RW hRW Sb hSb Sb' hSb' hSS d hd γ _ hγ
    obtain rfl : F.RW = RW := hRWF.trans hRW.symm
    exact ActStep.walkLocalityConcl H (E hmw₀ h hT H.hmw H.hC H.hD)
      (E hmw₀ h' hT' H.hmw' H.hC' H.hD') hO
      h.Ω_eq_empty h'.Ω_eq_empty (hRX h.L_eq) (by omega) (by omega) (hγU H.mw) hγr0 hT hT' hSb hSb'
      hSS (ActNums.qGamX_subset_dom G (T := H.T) (hRWF.trans (congrArg (200 * ·) h.L_eq.symm))
        (hRXF.trans (congrArg (50 * ·) h.L_eq.symm)) hF hd hγ H.n)
      (d.qGamX_corr G (T := H.T) (T' := H.T') H.hL H.hk H.n γ F.β)
      (d.qGamX_corr G (T := H.T') (T' := H.T) H.hL.symm H.hk.symm H.n γ F.β)

end Existence

/-! ### The grid maps of `lem:pair-terms` -/

/-- **The hypothesis of `lem:pair-terms`(iii) on the families of `log(Γ_S/γ_r)`** (upstream's
`PairTerms.pair_terms_iii`) from the correspondence of the families of the two steps
(`exists_isLogWalks_walkLocality`), when the numbers of the setting of the pairs are those of the
step.  The terms `K`, `K'` need to be those of the families at the admissible quadruples only. -/
theorem _root_.CoreLean.GridMaps.WGrid.WalkLocalityConcl.pairTerms {G : GaugeGroup N}
    {P : PairTerms.Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} (Γd : PairTerms.PTGrid P X)
    {d : WalkNumbers} (hccube : P.ccube = d.ccube) (hcE : P.cE = d.cE) (hcGam : P.cGam = d.cGam)
    (hcGam' : P.cGam' = d.cGam') (hRX : P.RX = 50 * P.S.L) (hRW : P.RW = 200 * P.S.L)
    {F : DataFamily P.hD P.RW N} {F' : DataFamily Γd.P'.hD P.RW N}
    (h : Γd.grid.WalkLocalityConcl Γd.grid.inn.transportD Γd.grid.inn.transportD
      (d.qGamX G P.hM P.hR P.n P.γ P.β) (d.qGamX G Γd.hM' Γd.hR' P.n P.γ P.β) F.walk F.term
      F'.walk F'.term)
    {K : F.Idx → Quad P.T N → (LBond P.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond P.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : F'.Idx → Quad Γd.P'.T N → (LBond Γd.P'.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond Γd.P'.T → Matrix (Fin N) (Fin N) ℂ)}
    (hK : ∀ ι Φ, WalkFamilies.Admissible P.hD P.RW (P.Q G) (F.walk ι).X Φ → K ι Φ = F.term ι Φ)
    (hK' : ∀ ι Φ, WalkFamilies.Admissible Γd.P'.hD P.RW (Γd.P'.Q G) (F'.walk ι).X Φ →
      K' ι Φ = F'.term ι Φ) :
    Γd.grid.WalkLocalityConcl Γd.grid.inn.transportD Γd.grid.inn.transportD (P.Q G) (Γd.P'.Q G)
      F.walk K F'.walk K' := by
  have hQ : d.qGamX G P.hM P.hR P.n P.γ P.β = P.Q G := by
    rw [PairTerms.Setting.Q, hccube, hcE, hcGam, hcGam', hRX, hRW]
    rfl
  have hQ' : d.qGamX G Γd.hM' Γd.hR' P.n P.γ P.β = Γd.P'.Q G := by
    change _ = QGamXT G P.ccube P.cE P.RX P.cGam P.RW P.n P.cGam' P.γ P.β
    rw [hccube, hcE, hcGam, hcGam', hRX, hRW]
    exact congrArg (fun L ↦ QGamXT G d.ccube d.cE (50 * L) d.cGam (200 * L) P.n d.cGam' P.γ P.β)
      Γd.hLL
  rw [hQ, hQ'] at h
  exact h.congr hK hK'

end CoreLean.WilsonLoop
