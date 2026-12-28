module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.FiberIntegral
public import CoreLean.LAPairRepInst
public import CoreLean.LAConsGoodBg
public import CoreLean.LACritDefs
public import CoreLean.LAPairKf3
public import CoreLean.LAChartDefs

@[expose] public section

/-! # The potential of a domain at a pair of the space

BALABAN_CORE.tex, `prop:localised-action`(ii) and its proof, "(ii): the function of the pair": for `Y^∼ ⊂ Z`, the
potential `𝐕(Y; (𝐔, 𝐉), A)` at a pair `q` of `𝔘^c_{n+1}(Z; α'₀, α'₁)` is `eq:potential-pair` formed with a
representative of `q` (a real part `U`, the form `A'` with `𝐔 = e^{ia₀A'}U`, and forms `(K, ψ, p)` of
`def:local-divergence-form` for its second entry), the quadruple `q₁` of `lem:space-admissible`, and the critical pair
`q^Y` of `def:domain-pair` with its transports. `SpaceChoice` bundles these data: the representative (`PairSpaceRep` at
the order `n + 1`, the third radius `α'₀` of `𝔘^c_{n+1}(Z; α'₀, α'₁)`, with the gauges of the boxes in `BoxGaugeG` form,
FINDINGS 9 Dec 2026, 15:58), the forms with `K` a `2`-form (antisymmetric: `Form2` is an arbitrary function of two directions, the
core's `K` is a `2`-form, FINDINGS 9 Dec 2026, 02:46), and a chart of `lem:layer-pair` of the restrictions of `U` and of
the configuration of `q` to the bonds of `Y` in the sequence of `S` localised to `Y` (for `Y ⊂ Ω_{n+1}` the minimal
sequence of `Y` of `def:domain-pair`, `localisedSeq_of_subset`). `VspaceDef` is `VpairQ` at a chosen such datum (`0`
if there is none), with the functions `Kf₁` of the constituents of the first two kinds at the restrictions of `q`
(`consKfP`), those of the third kind at the critical pair (`critKf`, with the gauges `gg` of the cubes), and the
transported function `A^T` (`transA`). By `VpairQ_space_indep` the value does not depend on the choice.
* `SpaceChoice`, `VspaceDef`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A representative of a pair of the space with its forms and a chart of its restriction to `Y`** (see the module
documentation). -/
structure SpaceChoice (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Q : RetainedSmallField.PairSetting hG S) (hn : n < S.k)
    (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) (Yt : Set (Tor (ellT S.L S.mT))) {Z : Set (Tor (ellT S.L S.mT))}
    (q : RetainedSmallField.PairOn (N := N) S Z) (α₀ α₁ : ℝ) where
  /-- The real part. -/
  Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N
  /-- The form `A'` of `𝐔 = e^{ia₀A'}U`. -/
  A'X : RetainedSmallField.XBonds S Z → Mat
  /-- A representative of `𝔘^c_{n+1}(Z; α₀, α₁) = 𝔘^c_{n+1}(Z; α₀, α₁, α₀)`. -/
  rep : RetainedSmallField.PairSpaceRep Q (n + 1) Z α₀ α₁ α₀ q Ux A'X
  /-- The gauges of the condition (i) of `def:pair-space` with the form in `𝔤` on the bonds of the box (`BoxGaugeG`;
  the core writes `U^v = e^{ia₀A}` for a gauge field with a `𝔤`-valued `A`). -/
  boxesG : ∀ B : CoverGridBox, RetainedSmallField.PairBox S Z (n + 1) B →
    WalkFamilies.BoxGaugeG G S (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (n + 1) B
      (RetainedSmallField.boxSide S (n + 1) B / sp S.L S.k (n + 1) * Q.Br * α₀)
  /-- The forms of the second entry. -/
  K : Form2 N (SequenceAverages.N0 S)
  ψ : Form0 N (SequenceAverages.N0 S)
  p : Form1 N (SequenceAverages.N0 S)
  div : RetainedSmallField.DivergenceFormsOn S hG Q.βd Z
    (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (n + 1) α₀ (RetainedSmallField.formValue S Z q.2) K ψ p
  skew : ∀ μ ν x, K ν μ x = -K μ ν x
  /-- The chart of the restriction to `Y`. -/
  chart : RetainedSmallField.SupportChart hG (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
    Q.P Q.m₁_le Yt
    (restrictSupport (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
          Q.m₁_le)) ⁻¹' Yt)
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux))
    (restrictSupport (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
          Q.m₁_le)) ⁻¹' Yt)
      (RetainedSmallField.pairConfig S q))

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The potential of `Y` at a pair of the space** (see the module documentation). -/
def VspaceDef {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Q : RetainedSmallField.PairSetting hG S) (hn : n < S.k) (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {αg₀ αg₁ : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 αg₀ αg₁
        (RetainedSmallField.baseSite S m k.1))
    (K₁₂ : Finset (RetainedSmallField.ConsIdx S n)) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z) (α₀ α₁ : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  if h : Nonempty (SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) q α₀ α₁) then
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (repQuad S n mw hmw' hC q h.some.Ux h.some.K h.some.ψ h.some.p)
      (Quad.move (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart)
        ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))),
          (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y))
            (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart))))
      K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn)
      (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X q)
        (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1))
      (RetainedSmallField.critKf hn Q OD E βo cZ gg
        (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart)
        (chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart)
        (chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart))
      Y A (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart) A)
  else 0

end RetainedUnit
end CoreLean
