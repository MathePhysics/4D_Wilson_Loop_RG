module

public import CoreLean.LAPairRepInst
public import CoreLean.LAConsGoodBg
public import CoreLean.LACritDefs
public import CoreLean.LAPairKf3
public import CoreLean.LAChartDefs
public import CoreLean.PairTerms3
public import CoreLean.AA3c

@[expose] public section

/-! # The potential of a domain at a pair in the layers

BALABAN_CORE.tex, `prop:localised-action`(vi): "Let `t`, `n'`, and `γ'₀` be positive numbers with
`t + n' + γ'₀ ⩽ c_ly`, let `Y ∈ 𝐃_n` be a domain which meets `𝒪`, and let `(𝐔, 𝐉)`, `𝐔 = e^{ia₀A'}U`, be a pair on the
bonds of `Y^∼` [...] such that [(a)–(c)]. Then a function `𝐕(Y; (𝐔, 𝐉), A)` [...] is defined by `eq:potential-pair`,
with the cubes of all the sets `𝒢_l`, `2 ⩽ l ⩽ n + 1`, in its fourth term and with the critical pair of `Y` in the
layers and its transports (Definition `def:layer-pair`, for the new sequence) in the place of those of
Definition `def:domain-pair`. Its value depends on the restriction of the pair to `Y` only, not on the gauge field `U` or
on the forms."

The pair `q` is given on the bonds of `Y^♯` (the set `Y` of the core, `centreYc`), the quadruple of the potential being
`repQuad` of this restriction (SECTION11_PLAN, decision of 22 Dec: `p''` of `lem:argument-admissible`(ii) lives on the
interior bonds of `Y^♯`). `LayerChoice` bundles what the core quantifies over: the numbers `t`, `n'`, `γ'₀` with
`t + n' + γ'₀ ⩽ c`, the gauge field `U`, the forms `A'`, `𝐉`, `K`, `ψ`, `p` on the whole lattice with (a)–(c) in the form
of `vi_terms_data`, the identification of `q` with `(e^{ia₀A'}U, 𝐉)` on the bonds of `Y^♯`, and a chart of
`lem:layer-pair` of the restrictions of `U` and of the configuration of `q` to the bonds of `Y^♯` in the sequence
localised to `Y^♯` (the critical pair of `Y` in the layers, `def:layer-pair`). `VlayerDef` is `VpairQ` at a chosen such
datum (`0` if there is none) with `K₃ = consK3`, the cubes of all the levels.
* `LayerChoice`, `VlayerDef`. -/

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

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open RetainedSmallField SequenceOperators in
/-- **(a) and (b) give the hypotheses of `lem:layer-pair`** with `α₀ = t`, `α₁ = n'` on the restriction to `Y` (see
the module documentation): the plaquettes of `U` on `Y` in `Ω_i` are at most `t(a₀/a_i)²` by (a), and
`a_i‖A'(b)‖ ⩽ n'` at the bonds of `Y` in `Ω_i` by (b), the units being at least `a_i` on `Ω_i`. -/
theorem layer_hyps_vi {hG : G.LieInput} (Q : PairSetting hG S) (hn : n < S.k) (hmc : Q.mc ≤ S.mM)
    (h27 : 27 ≤ S.R) {Y Ys Yt : Set (Tor (ellT S.L S.mT))} (hYt : Ys ⊆ Yt) {U : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {t n' : ℝ} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (ha : RetainedBaseFieldBounds (S := S) hG (fineSet S Yt) U t) (hA'l : ∀ μ x, A' μ x ∈ G.lieC)
    (hb : WalkFamilies.FormBoundOn S (fineSet S Ys) U A' n') :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    (∀ b, restrictSupport TY Yf U b ∈ G.carrier) ∧ (∀ b : supportBondSet TY Yf, A' b.val.1 b.val.2 ∈ G.lieC) ∧
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf (restrictSupport TY Yf U)) μ ν x : Mat) - 1) ≤
        t * (a0 S / sp S.L S.k i) ^ 2) ∧
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b.val.1 b.val.2‖ ≤ n') := by
  intro SY TY Yf
  refine ⟨fun b => hU _ _, fun b => hA'l _ _, fun i hi μ ν x hμν hP => ?_, fun i hi b hb' => ?_⟩
  · -- the plaquettes, by (a) at the index `i`
    have hPY : PlaqIn Yf μ ν x := ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩
    rw [plaq_restrict_eq' TY Yf U hPY]
    have hP' : PlaqIn (fineSet S Yt ∩ S.toDomSeq.Ω i) μ ν x :=
      ⟨⟨hYt hP.1.1, hP.1.2⟩, ⟨hYt hP.2.1.1, hP.2.1.2⟩, ⟨hYt hP.2.2.1.1, hP.2.2.1.2⟩,
        ⟨hYt hP.2.2.2.1, hP.2.2.2.2⟩⟩
    exact (ha i (by omega)).1 μ ν x hP'
  · -- the form, by (b) at the first end of the bond, whose unit is at least `a_i`
    have hx := hb'.1
    have h1 := (hb b.val.2 hx.1).1
    have h2 : sp S.L S.k i ≤ vectorBlockSpacing S b.val.2 := sp_le_vectorBlockSpacing S hx.2
    have h3 : ‖A' b.val.1 b.val.2‖ ≤ ‖fun μ => A' μ b.val.2‖ := norm_le_pi_norm (fun μ => A' μ b.val.2) b.val.1
    have h4 := mul_le_mul h2 h3 (norm_nonneg _) (vectorBlockSpacing_pos S _).le
    exact h4.trans h1

open RetainedSmallField SequenceOperators in
/-- **A gauge field with forms satisfying (a)–(c) for a pair on `Y^♯`, with a chart of its restriction** (see the
module documentation). -/
structure LayerChoice (hG : G.LieInput) (Q : PairSetting hG S) (hn : n < S.k) (hmc : Q.mc ≤ S.mM)
    (hRS : 27 ≤ S.R) (W : Set (Site (SequenceAverages.N0 S))) (c : ℝ) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) where
  /-- The numbers of (a)–(c). -/
  t : ℝ
  n' : ℝ
  γ₀ : ℝ
  ht : 0 < t
  hn' : 0 < n'
  hγ₀ : 0 < γ₀
  hsum : t + n' + γ₀ ≤ c
  /-- The gauge field and the forms. -/
  U : Config N (SequenceAverages.N0 S)
  A' : Form1 N (SequenceAverages.N0 S)
  J : Form1 N (SequenceAverages.N0 S)
  K : Form2 N (SequenceAverages.N0 S)
  ψ : Form0 N (SequenceAverages.N0 S)
  p : Form1 N (SequenceAverages.N0 S)
  /-- (a) -/
  hU : ∀ μ x, U μ x ∈ G.carrier
  ha : RetainedBaseFieldBounds (S := S) hG
    (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)) U t
  /-- (b) -/
  hA'l : ∀ μ x, A' μ x ∈ G.lieC
  hb : WalkFamilies.FormBoundOn S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U A' n'
  /-- (c), with `K` a `2`-form. -/
  hKl : ∀ μ ν x, K μ ν x ∈ G.lieC
  hψl : ∀ x, ψ x ∈ G.lieC
  hpl : ∀ μ x, p μ x ∈ G.lieC
  skew : ∀ μ ν x, K ν μ x = -K μ ν x
  hJ : ∀ μ x, IsInteriorBond S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x →
    J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x
  hc : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W) U Q.βd γ₀ K ψ p
  /-- The pair is `(e^{ia₀A'}U, 𝐉)` on the bonds of `Y^♯`. -/
  hq1 : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b.val.1 b.val.2) * U b.val.1 b.val.2
  hq2 : ∀ b, q.2 b = J b.val.1 b.val.2
  /-- The chart of `lem:layer-pair` of the restrictions to `Y^♯`. -/
  chart : SupportChart hG (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
    Q.P Q.m₁_le (centreYc S n mw hmw' hC Y ∩ latSupport S W)
    (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
        (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U)
    (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
        (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (pairConfig S q))

/-- **The potential of `Y` at a pair in the layers** (see the module documentation). -/
def VlayerDef {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (W : Set (Site (SequenceAverages.N0 S)))
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {αg₀ αg₁ : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 αg₀ αg₁
        (RetainedSmallField.baseSite S m k.1))
    (K₁₂ : Finset (RetainedSmallField.ConsIdx S n)) (c : ℝ) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  if h : Nonempty (LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q) then
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (repQuad S n mw hmw' hC q
        (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) h.some.U)
        h.some.K h.some.ψ h.some.p)
      (Quad.move (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart)
        ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))),
          (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W))
            (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart))))
      K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
      (RetainedSmallField.consKfP hG Q OD E βo cZ
        (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q)
        (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1))
      (RetainedSmallField.critKf hn Q OD E βo cZ gg
        (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart)
        (chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart)
        (chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart))
      Y A (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) h.some.chart) A)
  else 0

end RetainedUnit
end CoreLean
