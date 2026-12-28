module

public import CoreLean.LAConsKfCongr
public import CoreLean.LAPairPot
public import CoreLean.LAVIl

@[expose] public section

/-! # The potential of a pair in the layers of the step

BALABAN_CORE.tex, `prop:localised-action`(vi): the potential of `Y` at a pair `r` on `Y` in the layers is the one of a gauge
field with forms satisfying (a)–(c), chosen with the pair.
* `LayerNums` : the conditions on the size `c = c_ly` of the numbers of (a)–(c), against the radii `α_{p,0}`, `α_{p,1}` of the
  pairs of the step and the rates of the walks.
* `layerValue` : the potential as a function of data which contain no background; `StepObjs.LV` is this function.
* `StepObjs.LV`, `layerPotAt`, `layerPot` (`layerPot_V`) : the potential, the form of `𝐕_g`, and `𝐕'' = 𝐕 − 𝐕_g`.
* `layerChoice_of_rep` : a pair on `Y^∼` with (a)–(c) (`LayerRep`) gives a datum of its restriction to `Y`. The gauge field is
  continued by `1` and the form `A'` by `0` off the bonds of `Y^∼`; (b) reads `A'` at the bonds `x + a₀e_ν, x + a₀e_ν + a₀e_μ`
  with `x ∈ Y`, which lie in `Y^∼`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The conditions on the size `c` of the pairs in the layers** (see the module documentation): `Mc ≤ c_s𝗆`, `c` is at
most the radii of the pairs of the step, and the conditions of `crit_pair_admissible` and `layer_hall_named`. -/
structure LayerNums (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (mw RW : ℕ)
    (cs mm γ cΓ α₀ α₁ c : ℝ) : Prop where
  pos : 0 < c
  sm : (S.L : ℝ) ^ S.mM * c ≤ cs * mm
  le₀ : c ≤ α₀
  le₁ : c ≤ α₁
  lct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀
  c5 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
    ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀
  cG : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
    2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cΓ
  cγ : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ
  m1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw
  ϱs : LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ (S.L : ℝ) ^ mw
  dl : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀
  z1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ *
    (α₀ + α₁) ≤ LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀
  z2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ * (α₀ + α₁) < γ
  z3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ *
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ *
      (α₀ + α₁) + (S.L : ℝ) ^ (2 : ℕ) * LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ * α₁ < cΓ
  Jγ : LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ * (S.L : ℝ) ^ 3 * (α₀ + α₁) < γ

section Value

variable (hG : G.LieInput) (rM : ℝ)

/-- **The potential of a pair of (vi) as a function of data without a background**: the sequence, the walks, the pair setting, the support, the old terms, the sets of
bonds of the coordinates, the charts of the boxes, and the gauges of the cubes. -/
def layerValue {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} (hj : n < S.k) (F : WalkNums)
    {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).L ^ (WalkFamilies.walkSeq S n mw hmw' hC).mM} {hR : 12 * (WalkFamilies.walkSeq S n mw hmw' hC).L ≤ (WalkFamilies.walkSeq S n mw hmw' hC).R} (heM : F.e + 1 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).mM) {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} [Fact (S.IsWide ΩD)]
    (hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw' hC) hM hR ΩD) (a₃ a₅ : ℝ) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (Q : PairSetting hG S) (W : Set (Site (SequenceAverages.N0 S))) (OD : OldTermData S n) (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    {αg₀ αg₁ : ℝ} (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite S m k.1))
    (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) (hmn : S.mM + n ≤ (WalkFamilies.walkSeq S n mw hmw' hC).mT + (WalkFamilies.walkSeq S n mw hmw' hC).k) (g : ℝ) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (c : ℝ)
    (C : Finset (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))) (q : PairOn (N := N) S (centreYc S n mw hmw' hC C)) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VlayerDef S n mw hmw' hC hD (trip3W (tωP hD F.RW F.hRW) (walkZ hD F.RW) (tωM hD F.hRW F.hRXW)) (tKH F.hme heM hD G hG F.hRW F.hRXW F.γb)
    (trip3W (tωG hD F.hRW) (walkZ hD F.RW) (tωY hD F.hRW F.hRXW)) (tKH0 F.hme heM hD G hG F.hRW F.hRXW F.γb) (tωGt hD F.hRW F.hRXW)
    (tKGt F.hme heM hD G hG F.hRW F.hRXW F.γb) a₃ a₅ hG hmn cset bset rM g Q hj hmc hRS W OD E β cZ gp
    (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset) c C q A

end Value

section Pot

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

variable {rM γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM}
  {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}

/-- **The potential of the cells `C` at a pair `q` in the layers**, for the objects `O` and gauges `gp` of the cubes. -/
def StepObjs.LV {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (c : ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (q : PairOn (N := N) 𝒢.S (centreYc 𝒢.S n mw hmw' hC C)) (A : 𝒢.Fld) : ℂ :=
  layerValue hG rM hj F O.heM O.hD a₃ a₅ O.σ.cset O.σ.bset 𝒢.Q 𝒢.Wp 𝒢.OD O.cZ gp hmc hRS hmn g E β c C q A

/-- **The potential at a datum `d` of the pair `q`**: `𝐕`, the form of `𝐕_g`, and `𝐕'' = 𝐕 − 𝐕_g`. -/
def layerPotAt {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (c : ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (q : PairOn (N := N) 𝒢.S (centreYc 𝒢.S n mw hmw' hC C))
    (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c C q) : Potential 𝒢 where
  V A := O.LV gp hmc hRS hmn g E β c C q A
  Qf A := bondForm (O.PVgF hmn g C (repQuad 𝒢.S n mw hmw' hC q
    (restrictSupport 𝒢.S (fineSet 𝒢.S (centreYc 𝒢.S n mw hmw' hC C)) d.U) d.K d.ψ d.p) A)
  V'' A := O.LV gp hmc hRS hmn g E β c C q A - O.PVg hmn g C (repQuad 𝒢.S n mw hmw' hC q
    (restrictSupport 𝒢.S (fineSet 𝒢.S (centreYc 𝒢.S n mw hmw' hC C)) d.U) d.K d.ψ d.p) A

/-- The restrictions of the pair `r` on `Y` with the real part `U` to the domains in `Y` are arguments of the classes of the old terms. -/
def StepCouplings.largs {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (Y : Set 𝒢.Tr)
    (r : PairOn (N := N) 𝒢.S Y) (U : Config N (SequenceAverages.N0 𝒢.S)) : Prop :=
  PairArgs 𝒢.OD 𝒞.T Y r (restrictSupport 𝒢.S (fineSet 𝒢.S Y) U)

/-- **The potential of `Y` at the pair `r` on `Y` in the layers** (see the module documentation), at a datum whose gauge
field has the property `PA`; if `r` has no such datum, the function `LV` without a decomposition. -/
def layerPot {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (c : ℝ) (PA : Config N (SequenceAverages.N0 𝒢.S) → Prop)
    (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) : Potential 𝒢 :=
  if h : ∃ d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) r), PA d.U then
    layerPotAt O gp hmc hRS hmn g E β c (cellsOf 𝒢.S n hmn Y) _ h.choose
  else ⟨O.LV gp hmc hRS hmn g E β c (cellsOf 𝒢.S n hmn Y)
    (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) r), 0, 0⟩

/-- The potential at the pair `r` is the function `LV` at its restriction, whether `r` has a datum or not. -/
theorem layerPot_V {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (c : ℝ) (PA : Config N (SequenceAverages.N0 𝒢.S) → Prop)
    (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) (A : 𝒢.Fld) :
    (layerPot O gp hmc hRS hmn g E β c PA Y r).V A = O.LV gp hmc hRS hmn g E β c (cellsOf 𝒢.S n hmn Y)
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) r) A := by
  by_cases h : ∃ d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) r), PA d.U
  · exact congrArg (fun P : Potential 𝒢 => P.V A) (dite_eq_left h)
  · exact congrArg (fun P : Potential 𝒢 => P.V A) (dite_eq_right h)

/-- The form `A'` on the bonds of the set `Z`, and `0` at the other bonds. -/
def cutForm (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (A' : Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) := formValue S Z (restrictForm S Z A')

/-- **A pair on `Y^∼` with (a)–(c) gives a datum of its restriction to `Y`** (see the module documentation). -/
theorem layerChoice_of_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cs' : ℝ, 0 < cs' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (mw : ℕ) (hmw' : mw ≤ (oldSeq 𝒢.S n).mM)
      (hC : RetainedBaseCells (oldSeq 𝒢.S n) mw) (hj : n < 𝒢.S.k), 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb →
      2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM → 1 ≤ 𝒢.S.mM →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (c : ℝ),
      (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (c + c) ≤ cs' →
    ∀ (Y : Set 𝒢.Tr), IsLocDomain 𝒢.S n Y → ∀ {t n' γ₀' : ℝ}, 0 < t → 0 < n' → 0 < γ₀' → t + n' + γ₀' ≤ c →
    ∀ {q' : PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)} {U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N}
      {A' : Form1 N (SequenceAverages.N0 𝒢.S)} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
      {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)},
      𝒢.LayerRep Y t n' γ₀' q' U A' K ψ p →
    ∃ d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
        (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y))
          (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')),
      d.U = supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U ∧
      d.A' = cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A' ∧ d.K = K ∧ d.ψ = ψ ∧ d.p = p := by
  obtain ⟨cdl, hcdl, HL⟩ := layerChoice_nonempty G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 mw hmw' hC hj hϱ hMQ hmM hmc hRS hmn c hc Y hY t n' γ₀' ht hn' hγ₀ hsum q' U A' K
    ψ p H
  have hU : centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y) = Y := cubesOf_cellsOf hmn hY.isCubeUnion
  have hYt : Y ⊆ tilde 𝒢.S 𝒢.side Y := Set.subset_union_left
  have hs : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
  have hMz : 0 < 2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) := by have := 𝒢.S.Lpos; positivity
  -- the bonds of (b) lie in `Y^∼`
  have h3 : 3 * a0 𝒢.S ≤ 𝒢.side := by
    have h1 : (3 : ℝ) ≤ ((𝒢.S.L ^ 𝒢.S.mM : ℕ) : ℝ) := by
      exact_mod_cast 𝒢.S.three_le_L.trans (Nat.le_self_pow (by omega) _)
    have h2 : a0 𝒢.S = sp 𝒢.S.L 𝒢.S.k 0 := by unfold SequenceAverages.a0 sp; simp
    rw [h2]
    exact mul_le_mul h1 (SeqDom.sp_mono 𝒢.S (Nat.zero_le n)) (Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos 0).le (Nat.cast_nonneg _)
  have ha0 : 0 < a0 𝒢.S := SequenceAverages.a0_pos 𝒢.S
  have hnear : ∀ x ∈ fineSet 𝒢.S Y, ∀ y, dist (𝒢.S.ef y) (𝒢.S.ef x) ≤ 2 * a0 𝒢.S → y ∈ fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y) :=
    fun x hx y hy => mem_tilde_of_near 𝒢.S hs hMz (ellT_eq_gridSide 𝒢.S hmn) hY.isCubeUnion hx
      (by linarith only [hy, h3, ha0])
  have hcut : ∀ x ∈ fineSet 𝒢.S Y, ∀ μ, cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A' μ x = A' μ x := fun x hx μ =>
    dite_eq_left (show (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) from
      ⟨hYt hx, hnear x hx _ (by linarith only [WalkFamilies.dist_ef_add_unit (S := 𝒢.S) x μ, ha0])⟩)
  have hcut2 : ∀ x ∈ fineSet 𝒢.S Y, ∀ μ κ', cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A' μ (x + unit _ κ') = A' μ (x + unit _ κ') :=
    fun x hx μ κ' => dite_eq_left (show (μ, x + unit _ κ') ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) from
      ⟨hnear x hx _ (by linarith only [WalkFamilies.dist_ef_add_unit (S := 𝒢.S) x κ', ha0]),
        hnear x hx _ ((dist_triangle _ (𝒢.S.ef (x + unit _ κ')) _).trans
          (by linarith only [WalkFamilies.dist_ef_add_unit (S := 𝒢.S) x κ', WalkFamilies.dist_ef_add_unit (S := 𝒢.S) (x + unit _ κ') μ]))⟩)
  -- the values of the pair on `Y`
  have hbd : ∀ b : XBonds 𝒢.S (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)),
      ∃ hb : b.val ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)),
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y))
        (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).1 b = q'.1 ⟨b.val, hb⟩ ∧
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y))
        (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).2 b = q'.2 ⟨b.val, hb⟩ := fun b => by
    have hb : b.val ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) :=
      bond_mem_of_subset (S := 𝒢.S) (hU.le.trans hYt) b
    have e := restrictPairTo_trans (S := 𝒢.S) hU.le hYt q'
    exact ⟨hb, (congrArg (fun r => r.1 b) e).symm.trans (dite_eq_left hb),
      (congrArg (fun r => r.2 b) e).symm.trans (dite_eq_left hb)⟩
  have hY1 : fineSet 𝒢.S (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) = fineSet 𝒢.S Y := by rw [hU]
  have hval : ∀ b : XBonds 𝒢.S (tilde 𝒢.S 𝒢.side Y),
      supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U b.val.1 b.val.2 = U b := fun b => dite_eq_left b.2
  have hgrad : ∀ x ∈ fineSet 𝒢.S Y, (fun q : Fin 4 × Fin 4 => Transports.gradU (aC 𝒢.S)
      (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A') q x) =
      fun q => Transports.gradU (aC 𝒢.S) (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) A' q x :=
    fun x hx => funext fun q => by
      show Dfw _ _ q.1 (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A' q.2) x = Dfw _ _ q.1 (A' q.2) x
      unfold Dfw
      rw [hcut x hx, hcut2 x hx]
  obtain ⟨d, -, e1, e2, -, e3, e4, e5⟩ := HL 𝒢.S n mw hmw' hC 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq hϱ hj
    (𝒢.step.empty (n + 2) (by omega)) hRS hmc hMQ hmn (cellsOf 𝒢.S n hmn Y) 𝒢.nearP
    (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) c hc
    (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q'))
    t n' γ₀' ht hn' hγ₀ hsum (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U)
    (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A') (formValue 𝒢.S (tilde 𝒢.S 𝒢.side Y) q'.2) K ψ p
    (fun μ x => by
      unfold supportedConfigValue
      split_ifs with h
      · exact H.real_mem _
      · exact G.carrier.one_mem)
    (by rw [hU]; exact H.a)
    (fun μ x => by
      unfold cutForm formValue
      split_ifs with h
      · exact H.form_mem ⟨(μ, x), h⟩
      · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
    (fun x hx => by
      have hx' : x ∈ fineSet 𝒢.S Y := hY1.le hx.1
      rw [show (fun μ => cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A' μ x) = fun μ => A' μ x from funext fun μ => hcut x hx' μ]
      refine ⟨(H.b x ⟨hx', hx.2⟩).1, fun μ ν hP => ?_⟩
      rw [congrFun (hgrad x hx') (μ, ν)]
      exact (H.b x ⟨hx', hx.2⟩).2 μ ν ⟨⟨hY1.le hP.1.1, hP.1.2⟩, ⟨hY1.le hP.2.1.1, hP.2.1.2⟩, ⟨hY1.le hP.2.2.1.1, hP.2.2.1.2⟩, ⟨hY1.le hP.2.2.2.1, hP.2.2.2.2⟩⟩)
    H.K_mem H.ψ_mem H.p_mem H.skew
    (fun μ x hx => by
      rw [hU] at hx
      have hb : (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) := ⟨hYt hx.1.1.1, hYt hx.1.2.1⟩
      exact (dite_eq_left hb).trans (H.c_eq ⟨(μ, x), hb⟩ hx))
    (by rw [hU]; exact H.c_size)
    (fun b => by
      obtain ⟨hb, h1, -⟩ := hbd b
      have e1 : cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) A' b.val.1 b.val.2 = A' b.val.1 b.val.2 := dite_eq_left hb
      rw [h1, e1, hval ⟨b.val, hb⟩]
      exact H.rep ⟨b.val, hb⟩)
    (fun b => by
      obtain ⟨hb, -, h2⟩ := hbd b
      rw [h2]
      exact (show formValue 𝒢.S (tilde 𝒢.S 𝒢.side Y) q'.2 b.val.1 b.val.2 = q'.2 ⟨b.val, hb⟩ from dite_eq_left hb).symm)
  exact ⟨d, e1, e2, e3, e4, e5⟩

end Pot

end RetainedUnit
end CoreLean

end
