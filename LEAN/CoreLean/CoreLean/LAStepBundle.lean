module

public import CoreLean.LAPairStep
public import CoreLean.LALayerPot

@[expose] public section

/-! # The potentials of the step, and the order of the choice of their constants

BALABAN_CORE.tex, `prop:localised-action`: "the numbers in the order in which they are chosen". The proofs of the parts of
the proposition ask for finitely many upper bounds of the numbers of the step, in this order.
* `StepNums`: the numbers of the step which do not depend on `κ`, `𝗆`, `M`.
* `StepPot`: the objects of the step at a setting `𝒢`: the operators, the gauges of the cubes, and the conditions which all
  the proofs use.
* `StepPot.Vb`, `StepPot.Vp`, `StepPot.Vl`: the potentials of the background, of the pairs of (ii), of the pairs of (vi).
* `StepClause`, `StepClaim`: a clause of the proposition holds for the potentials when the numbers are chosen in the order
  of the core; `StepClaim.and`: two clauses hold together. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

/-- **The numbers of the step which do not depend on `κ`, `𝗆`, `M`.** -/
structure StepNums where
  F : WalkNums
  mw : ℕ
  B : ℝ
  c₁₂ : ℝ
  C₁₉ : ℝ
  C₁₇ : ℝ
  CS : ℝ
  cQ : ℝ
  crl : ℝ
  c₁₁ : ℝ
  cdp : ℝ
  am : ℝ
  cs : ℝ
  cα : ℝ

/-- **The objects of the step at the setting `𝒢`** (see the module documentation), for the radii `αp₀`, `αp₁` of the pairs of
(ii) and the size `c` of the pairs of (vi). -/
structure StepPot (m₁ R₁ : ℕ) (K : StepNums) {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁ : ℝ) where
  hj : n < 𝒢.S.k
  hmw' : K.mw ≤ (oldSeq 𝒢.S n).mM
  hC : RetainedBaseCells (oldSeq 𝒢.S n) K.mw
  O : StepObjs hG rM K.F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ K.B (2 ^ (10 : ℕ) * κ + 1 / 2) K.c₁₂ K.C₁₉ a₃ a₅ cloc K.C₁₇
  gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
    CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
      (baseSite 𝒢.S m k.1)
  step : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ K.CS P₀.δ K.cQ K.crl cΓ K.c₁₁ K.cdp K.am α₀ α₁
  layer : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q K.mw K.F.RW K.cs mm γ cΓ αp₀ αp₁ c
  hmc : 𝒢.Q.mc ≤ 𝒢.S.mM
  hRS : 27 ≤ 𝒢.S.R
  hmn : 𝒢.S.mM + n ≤ (walkSeq 𝒢.S n K.mw hmw' hC).mT + (walkSeq 𝒢.S n K.mw hmw' hC).k
  collar : SupportCollar 𝒢.S 𝒢.W
  support : IsWalkSupport 𝒢.S n K.mw K.F.RW 𝒢.ΩD 𝒢.W
  reg0 : RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U 𝒢.Q.P.aV0
  reg : RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U cloc
  crit : CriticalField 𝒢.S hG 𝒢.D.U
  cloc_pos : 0 < cloc
  cloc_le : cloc ≤ P₀.aV0
  bg_sm : (R₀.L : ℝ) ^ mM * cloc ≤ K.cα * mm
  gJ : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k})
    (q q' : PairOn (N := N) 𝒢.S (cube0 𝒢.S m k.1)) U A', q.1 = q'.1 →
    (gp m k).h q U A' = (gp m k).h q' U A' ∧ (gp m k).w q U A' = (gp m k).w q' U A'
  gb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}) q U A',
    (gp m k).h q U A' = (O.gg m k).h q U A' ∧ (gp m k).w q U A' = (O.gg m k).w q U A'

variable {G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM}

namespace StepPot

variable {m₁ R₁ : ℕ} {K : StepNums} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁ : ℝ}
  (D : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM m₁ R₁ K 𝒢 a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁)
  {ρ : RefNumbers} {E₀ : ℝ}

/-- **The potential of the background**, `0` for `Y = ∅`. -/
def Vb (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Y : Set 𝒢.Tr) : Potential 𝒢 :=
  if Y.Nonempty then bgPot D.O D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ Y else ⟨0, 0, 0⟩

/-- **The potential of a pair of (ii)**, `0` for `Y = ∅`. -/
def Vp (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) : Potential 𝒢 :=
  if Y.Nonempty then pairPot D.O D.gp D.hmc D.hRS D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y r
  else ⟨0, 0, 0⟩

/-- **The potential of a pair of (vi).** -/
def Vl (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) : Potential 𝒢 :=
  layerPot D.O D.gp D.hmc D.hRS D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (𝒞.largs Y r) Y r

theorem Vb_eq (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) {Y : Set 𝒢.Tr} (hY : Y.Nonempty) :
    D.Vb 𝒞 hE₀ Y = bgPot D.O D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ Y := ite_eq_left hY

theorem Vb_empty (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) {Y : Set 𝒢.Tr} (hY : ¬ Y.Nonempty) :
    D.Vb 𝒞 hE₀ Y = ⟨0, 0, 0⟩ := ite_eq_right hY

theorem Vp_eq (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) {Y : Set 𝒢.Tr} (hY : Y.Nonempty)
    (r : PairOn (N := N) 𝒢.S Y) :
    D.Vp 𝒞 hE₀ Y r = pairPot D.O D.gp D.hmc D.hRS D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y r :=
  ite_eq_left hY

theorem Vp_empty (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) {Y : Set 𝒢.Tr} (hY : ¬ Y.Nonempty)
    (r : PairOn (N := N) 𝒢.S Y) : D.Vp 𝒞 hE₀ Y r = ⟨0, 0, 0⟩ := ite_eq_right hY

/-- The quadratic form of the potential of the background does not depend on the old terms. -/
theorem Vb_Qf {𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀} (hE₀ : 0 ≤ E₀) (hg : 𝒞'.g = 𝒞.g) (Y : Set 𝒢.Tr) :
    (D.Vb 𝒞' hE₀ Y).Qf = (D.Vb 𝒞 hE₀ Y).Qf := by
  by_cases hY : Y.Nonempty
  · rw [D.Vb_eq 𝒞' hE₀ hY, D.Vb_eq 𝒞 hE₀ hY, hg]
    rfl
  · rw [D.Vb_empty 𝒞' hE₀ hY, D.Vb_empty 𝒞 hE₀ hY]

/-- **The potential of a pair of (vi) does not depend on the background**, for objects with the same gauges of the cubes and the same charts of the boxes. -/
theorem Vl_withBg (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (D₁ : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (hD₁ : B₃ * D₁.ε₁ ≤ cloc)
    (D' : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM m₁ R₁ K (𝒢.withBg D₁ hD₁) a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁) (hgp : D'.gp = D.gp) (hcZ : D'.O.cZ = D.O.cZ)
    (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) (A : 𝒢.Fld) : (D'.Vl (𝒞.withBg D₁ hD₁) hE₀ Y r).V A = (D.Vl 𝒞 hE₀ Y r).V A := by
  have hc : D'.O.σ.cset = D.O.σ.cset := Finset.ext fun c => (D'.O.σ_c c).trans (D.O.σ_c c).symm
  have hb : D'.O.σ.bset = D.O.σ.bset := Finset.ext fun b => (D'.O.σ_b b).trans (D.O.σ_b b).symm
  refine (layerPot_V D'.O D'.gp D'.hmc D'.hRS D'.hmn _ _ _ _ _ Y r A).trans (Eq.trans ?_ (layerPot_V D.O D.gp D.hmc D.hRS D.hmn _ _ _ _ _ Y r A).symm)
  unfold StepObjs.LV
  have key : ∀ {cs cs' : Finset (Fin 4 × CoarseL (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)} {bs bs' : Finset (Fin 4 × FineL (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)}
      {cZ cZ' : ∀ (τ : OldTerm 𝒢.S) (hj : τ.scale ≤ 𝒢.S.k), ZoneChart 𝒢.S 𝒢.Q (box 𝒢.S n τ) τ.scale hj}
      {gp gp' : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt D.hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁) (baseSite 𝒢.S m k.1)},
      cs' = cs → bs' = bs → cZ' = cZ → gp' = gp → ∀ q,
      layerValue hG rM D.hj K.F D.O.heM D.O.hD a₃ a₅ cs' bs' 𝒢.Q 𝒢.Wp 𝒢.OD cZ' gp' D.hmc D.hRS D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (cellsOf 𝒢.S n D.hmn Y) q A =
        layerValue hG rM D.hj K.F D.O.heM D.O.hD a₃ a₅ cs bs 𝒢.Q 𝒢.Wp 𝒢.OD cZ gp D.hmc D.hRS D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (cellsOf 𝒢.S n D.hmn Y) q A := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl q
    rfl
  exact key hc hb hcZ hgp _

/-- The quadratic form of the potential of a pair of (vi) depends on the old terms through their classes only, with which the datum is chosen. -/
theorem Vl_Qf {𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀} (hE₀ : 0 ≤ E₀) (hg : 𝒞'.g = 𝒞.g) (hdom : ∀ j, (𝒞'.T j).dom = (𝒞.T j).dom)
    (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) : (D.Vl 𝒞' hE₀ Y r).Qf = (D.Vl 𝒞 hE₀ Y r).Qf := by
  have hPA : 𝒞'.largs Y r = 𝒞.largs Y r := by
    funext U
    simp only [StepCouplings.largs, PairArgs, hdom]
  unfold Vl
  rw [hPA, hg]
  by_cases h : ∃ d : LayerChoice 𝒢.S n K.mw D.hmw' D.hC hG 𝒢.Q D.hj D.hmc D.hRS 𝒢.Wp c (cellsOf 𝒢.S n D.hmn Y)
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n K.mw D.hmw' D.hC (cellsOf 𝒢.S n D.hmn Y)) r), 𝒞.largs Y r d.U
  · unfold layerPot
    rw [dite_eq_left h, dite_eq_left h]
    rfl
  · unfold layerPot
    rw [dite_eq_right h, dite_eq_right h]

/-- The quadratic form and the part `𝐕 − 𝐕''` of the potential of a pair of (ii) depend on the old terms through their classes only. -/
theorem Vp_Qf {𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀} (hE₀ : 0 ≤ E₀) (hg : 𝒞'.g = 𝒞.g) (hdom : ∀ j, (𝒞'.T j).dom = (𝒞.T j).dom)
    (Y : Set 𝒢.Tr) (r : PairOn (N := N) 𝒢.S Y) : (D.Vp 𝒞' hE₀ Y r).Qf = (D.Vp 𝒞 hE₀ Y r).Qf ∧
      ∀ A, (D.Vp 𝒞' hE₀ Y r).V A - (D.Vp 𝒞' hE₀ Y r).V'' A = (D.Vp 𝒞 hE₀ Y r).V A - (D.Vp 𝒞 hE₀ Y r).V'' A := by
  have hPA : 𝒞'.args Y = 𝒞.args Y := by
    funext Z q U
    simp only [StepCouplings.args, PairArgs, hdom]
  by_cases hY : Y.Nonempty
  swap
  · rw [D.Vp_empty 𝒞' hE₀ hY, D.Vp_empty 𝒞 hE₀ hY]
    exact ⟨rfl, fun _ => rfl⟩
  rw [D.Vp_eq 𝒞' hE₀ hY, D.Vp_eq 𝒞 hE₀ hY, hPA, hg]
  by_cases h : Nonempty (PairData hG 𝒢.S n 𝒢.Q D.hj D.hmc D.hRS K.mw D.hmw' D.hC (fun Z => 𝒢.ZCond Z ∧ 𝒢.YIn Y Z) (𝒞.args Y)
      (cellsOf 𝒢.S n D.hmn Y) Y r αp₀ αp₁)
  · unfold pairPot
    rw [dite_eq_left h, dite_eq_left h]
    exact ⟨rfl, fun A => (sub_sub_cancel _ _).trans (sub_sub_cancel _ _).symm⟩
  · unfold pairPot
    rw [dite_eq_right h, dite_eq_right h]
    exact ⟨rfl, fun _ => rfl⟩

include D in
theorem mm_pos : 0 < mm := D.step.min_eq ▸ lt_min D.step.α₀_pos D.step.α₁_pos

/-- The size `M`, written with `R₀`. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.pow_eq
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by
  rw [𝒢.L_eq, 𝒢.mM_eq]

/-- The sizes of `exists_stepSizes` at the setting. -/
theorem sizes_of {θ X CS : ℝ} {m R : ℕ}
    (h : ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT → X ≤ (S.L : ℝ) ^ S.mM →
      ∀ (hmw' : K.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) K.mw), StepSizes S n K.mw hmw' hC θ m R CS P₀.δ)
    (hX : X ≤ (R₀.L : ℝ) ^ mM) : StepSizes 𝒢.S n K.mw D.hmw' D.hC θ m R CS P₀.δ :=
  h 𝒢.S n 𝒢.L_eq D.hj D.hRS 𝒢.wide 𝒢.torus (hX.trans_eq 𝒢.pow_eq.symm) D.hmw' D.hC

end StepPot

variable (G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM)

/-- **A clause of the proposition**, for the objects `D` of the step at `𝒢` and the constants `C₁₀`, `q`, `ε^f`, `E₀`. -/
def StepClause (m₁ R₁ : ℕ) (aV0 aV1 B₃ εBF : ℝ) : Type :=
  ∀ (K : StepNums) (q : ℕ) (C₁₀ εf E₀ : ℝ) {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ}
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) {a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁ : ℝ}
    (_ : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM m₁ R₁ K 𝒢 a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁), Prop

/-- **The clause `P` holds for the numbers chosen in the order of the core** (see the module documentation). -/
def StepClaim (βd : ℝ) (m₁ R₁ : ℕ) (aV0 aV1 B₃ εBF : ℝ)
    (P : StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM m₁ R₁ aV0 aV1 B₃ εBF) : Prop :=
  ∃ (a₀ CE δE : ℝ) (q₀ RW₀ : ℕ), 0 < a₀ ∧ 0 < CE ∧ 0 < δE ∧ ∀ RW : ℕ, RW₀ ≤ RW →
  ∃ (cu : ℝ) (mlow : ℕ), 0 < cu ∧
  ∀ F : WalkNums, F.RW = RW → F.β = βd → F.e = F.m' + 2 → mlow ≤ F.m' → 32 * R₀.L ≤ F.RX → F.RW ≠ F.RX → F.ccube ≤ cu →
  ∃ mwY : ℕ, ∀ mw : ℕ, mwY ≤ mw → ∀ c₁₂ C₁₉ C₁₇ : ℝ, 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ →
  ∃ CS₀ crl₀ c₁₁₀ cdp₀ cs₀ cα₀ X : ℝ, 0 < crl₀ ∧ 0 < c₁₁₀ ∧ 0 < cdp₀ ∧ 0 < cs₀ ∧ 0 < cα₀ ∧
  ∀ K : StepNums, K.F = F → K.mw = mw → K.c₁₂ = c₁₂ → K.C₁₉ = C₁₉ → K.C₁₇ = C₁₇ → K.cQ ≤ cu → 0 < K.am → K.am ≤ a₀ →
    CS₀ ≤ K.CS → 0 < K.crl → K.crl ≤ crl₀ → K.c₁₁ ≤ c₁₁₀ → K.cdp ≤ cdp₀ → K.cs ≤ cs₀ → K.cα ≤ cα₀ →
  ∀ κ : ℝ, kappaL ≤ κ → ∀ mm : ℝ, 0 < mm → mm ≤ K.am → ∃ C₀ : ℝ, ∀ q : ℕ, q₀ ≤ q → ∀ C₁₀ : ℝ, C₀ ≤ C₁₀ →
  ∀ mM : ℕ, CE * Real.exp (-(δE * (R₀.L : ℝ) ^ mM)) ≤ mm → X ≤ (R₀.L : ℝ) ^ mM →
  ∀ a₃ a₅ γ : ℝ, 0 < a₃ → 0 < a₅ → 0 < γ → γ ≤ K.crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) →
  ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ → ∀ E₀ : ℝ, 1 ≤ E₀ →
  ∀ (ν : SettingNumbers) (cloc : ℝ) (k n : ℕ) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (cΓ c αp₀ αp₁ α₀ α₁ : ℝ)
    (D : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM m₁ R₁ K 𝒢 a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁),
    P K q C₁₀ εf E₀ 𝒢 D

variable {G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM}

/-- **Two clauses hold together.** -/
theorem StepClaim.and {βd : ℝ} {m₁ R₁ : ℕ} {aV0 aV1 B₃ εBF : ℝ}
    {P P' : StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM m₁ R₁ aV0 aV1 B₃ εBF}
    (h : StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd m₁ R₁ aV0 aV1 B₃ εBF P)
    (h' : StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd m₁ R₁ aV0 aV1 B₃ εBF P') :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd m₁ R₁ aV0 aV1 B₃ εBF
      fun K q C₁₀ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ _ _ _ _ _ D => P K q C₁₀ εf E₀ 𝒢 D ∧ P' K q C₁₀ εf E₀ 𝒢 D := by
  obtain ⟨a, CE, δE, q₀, RW₀, ha, hCE, hδE, h⟩ := h
  obtain ⟨a', CE', δE', q₀', RW₀', ha', hCE', hδE', h'⟩ := h'
  refine ⟨min a a', max CE CE', min δE δE', max q₀ q₀', max RW₀ RW₀', lt_min ha ha', lt_max_of_lt_left hCE,
    lt_min hδE hδE', fun RW hRW => ?_⟩
  obtain ⟨cu, ml, hcu, h⟩ := h RW ((le_max_left _ _).trans hRW)
  obtain ⟨cu', ml', hcu', h'⟩ := h' RW ((le_max_right _ _).trans hRW)
  refine ⟨min cu cu', max ml ml', lt_min hcu hcu', fun F f1 f2 f3 f4 f5 f6 f7 => ?_⟩
  obtain ⟨mwY, h⟩ := h F f1 f2 f3 ((le_max_left _ _).trans f4) f5 f6 (f7.trans (min_le_left _ _))
  obtain ⟨mwY', h'⟩ := h' F f1 f2 f3 ((le_max_right _ _).trans f4) f5 f6 (f7.trans (min_le_right _ _))
  refine ⟨max mwY mwY', fun mw hmw c₁₂ C₁₉ C₁₇ g1 g2 g3 => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, X, p2, p3, p4, p5, p6, h⟩ := h mw ((le_max_left _ _).trans hmw) c₁₂ C₁₉ C₁₇ g1 g2 g3
  obtain ⟨c1', c2', c3', c4', c5', c6', X', p2', p3', p4', p5', p6', h'⟩ :=
    h' mw ((le_max_right _ _).trans hmw) c₁₂ C₁₉ C₁₇ g1 g2 g3
  refine ⟨max c1 c1', min c2 c2', min c3 c3', min c4 c4', min c5 c5', min c6 c6', max X X', lt_min p2 p2', lt_min p3 p3',
    lt_min p4 p4', lt_min p5 p5', lt_min p6 p6', fun K k1 k2 k3 k4 k5 k6 k7 k8 k9 k0 l1 l2 l3 l4 l5 κ hκ mm hmm hmma => ?_⟩
  obtain ⟨C₀, h⟩ := h K k1 k2 k3 k4 k5 (k6.trans (min_le_left _ _)) k7 (k8.trans (min_le_left _ _))
    ((le_max_left _ _).trans k9) k0 (l1.trans (min_le_left _ _)) (l2.trans (min_le_left _ _)) (l3.trans (min_le_left _ _))
    (l4.trans (min_le_left _ _)) (l5.trans (min_le_left _ _)) κ hκ mm hmm hmma
  obtain ⟨C₀', h'⟩ := h' K k1 k2 k3 k4 k5 (k6.trans (min_le_right _ _)) k7 (k8.trans (min_le_right _ _))
    ((le_max_right _ _).trans k9) k0 (l1.trans (min_le_right _ _)) (l2.trans (min_le_right _ _)) (l3.trans (min_le_right _ _))
    (l4.trans (min_le_right _ _)) (l5.trans (min_le_right _ _)) κ hκ mm hmm hmma
  refine ⟨max C₀ C₀', fun q hq C₁₀ hC mM hE hX a₃ a₅ γ r1 r2 r3 r4 => ?_⟩
  have hM : (0 : ℝ) ≤ (R₀.L : ℝ) ^ mM := by positivity
  have e1 : CE * Real.exp (-(δE * (R₀.L : ℝ) ^ mM)) ≤ mm :=
    (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hM)))
      (Real.exp_pos _).le (hCE.le.trans (le_max_left _ _))).trans hE
  have e2 : CE' * Real.exp (-(δE' * (R₀.L : ℝ) ^ mM)) ≤ mm :=
    (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hM)))
      (Real.exp_pos _).le (hCE.le.trans (le_max_left _ _))).trans hE
  obtain ⟨ε, hε, h⟩ := h q ((le_max_left _ _).trans hq) C₁₀ ((le_max_left _ _).trans hC) mM e1 ((le_max_left _ _).trans hX)
    a₃ a₅ γ r1 r2 r3 r4
  obtain ⟨ε', hε', h'⟩ := h' q ((le_max_right _ _).trans hq) C₁₀ ((le_max_right _ _).trans hC) mM e2
    ((le_max_right _ _).trans hX) a₃ a₅ γ r1 r2 r3 r4
  exact ⟨min ε ε', lt_min hε hε', fun εf t1 t2 E₀ t3 ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D =>
    ⟨h εf t1 (t2.trans (min_le_left _ _)) E₀ t3 ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D,
      h' εf t1 (t2.trans (min_le_right _ _)) E₀ t3 ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D⟩⟩

end RetainedUnit
end CoreLean

end
