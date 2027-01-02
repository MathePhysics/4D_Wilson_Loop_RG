module

public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.StepFrameOperation

@[expose] public section

/-!
# The Setting of an Operation on a Term of a Frame

The clauses of `OperationSetting` which concern the frame follow from the numbers of the frame of a step (`StepFrame.IsFor`, `StepFrame.HasOperationRadii`).

* `OperationSetting.ofFrame`: the setting for a frame, a term, and a chain of its pieces.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- `lem:support-moved-minimiser` holds at the same numbers. -/
theorem MinimiserConstants.IsSame.hasSupportMovedMinimiser {r r' : ℝ} {L L' : ℕ} {K' : MinimiserConstants G r' L'} {K : MinimiserConstants G r L} (h : K'.IsSame K) {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
    (hK : HasSupportMovedMinimiser K hr hG Kd) : HasSupportMovedMinimiser K' hr' hG Kd := by
  cases h
  exact hK

/-- **The setting of an operation on a term of a frame** (Core, `def:r-operation`, `def:term-pieces`): the clauses on the frame are those of the step, and the term, the labels of the operation, and the chain of the pieces are given. -/
def OperationSetting.ofFrame {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {s : StepNumbers} {C : CubeSystem} {n : ℕ} (Φ : StepFrame C G) {κ κ₀ E₀c : ℝ}
    (hrad : Φ.HasOperationRadii f c ϖ K.CJ K.Cα K.Kreg) (hfor : Φ.IsFor s κ κ₀ E₀c c c) (hmin : Φ.c.HasMinimiser B.Kₘ K.eMc) (hnb : Φ.nb = K.nb) (hβ : B.βd = 1 / 2)
    (hCe : C.eM = K.e) (heMc : K.eMc ≤ C.eM₂) (hϖ : K.ϖ₀ ≤ ϖ) (hκs : 0 < s.κs ∧ s.κs ≤ 1 / 4) (hk : 1 ≤ C.k)
    (op : ℕ → ROperationParams) (β M₀ : ℝ) (hM₀ : 0 ≤ M₀ ∧ M₀ ≤ K.M₀) (aStar : ℝ) (hop : Φ.IsOperationNumbers op T β M₀ aStar)
    (hn : n ≤ Φ.D₀.toSeqDom.k) (t : FormedTerm C G n) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (Dc : DensityCouplings N C) (ht : Φ.IsStepTerm hn Rf Dc t.1) (averaged : t.1.HasAveragedData Φ.c.hr)
    (ξ : t.1.label.RChoice) (isolated : t.1.label.IsolatedRelics) (μs : LumpedNumbers) (A : t.1.label.TermPieceChain G (op n) ξ.treated) (one_le : 1 ≤ (op n).oldOrder n) (lt : (op n).oldOrder n < n)
    (h𝔫 : A.𝔫 = Φ.c.stageNumbers Φ.s.g) (hsize : A.size = μs.smallness ∧ A.size = K.c₉ * (C.M : ℝ)⁻¹ ^ 10) (hκ : A.κ = K.κ₁) (hE : A.E.IsSupplied K.Wc K.γw)
    (hY₁ : A.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le t.1.label.ord_le)).enlargeSites 1 ((C.pi n t.1.label.ord_le).unionSites (pieceBase (fun X : ξ.treated ↦ X.val) A.D))) :
    OperationSetting G K T f c ϖ s C n where
  hCL := hmin.isSame.L_eq
  hCe := hCe
  heMc := heMc
  Φ := Φ
  hΦ := hrad.hasClass
  hnum := Classical.choice (hrad.pairNums hk)
  hs := hfor.s_eq
  hρ := hfor.s_eq ▸ hrad.radii_eq
  hmin := hmin
  hmean := hrad.mean
  hnb := hnb
  moved := by
    rw [hnb, K.hKd]
    exact hmin.isSame.hasSupportMovedMinimiser (hr := B.hr) (hr' := Φ.c.hr) (hG := B.hG) (Kd := B.Kd) B.moved
  hβd := (K.hν.2.2.2.2.trans hβ).trans hrad.exponent.symm
  hturn := fun i ↦ ⟨hfor.rotation_eq i, hfor.field_eq i⟩
  hanchor := fun i hi ↦ by
    rw [hrad.anchor i hi, hfor.s_eq]
  hαr := fun l _ ↦ hrad.critical l
  hϖ := hϖ
  hlay := fun l hl ↦ by
    rw [← hmin.isSame.L_eq]
    exact hrad.layers n t.1.label.ord_le l hl
  hδd := fun j _ ↦ by
    have h₁ : 0 ≤ Φ.c.κs := hfor.κs_eq ▸ hκs.1.le
    have h₂ : 0 ≤ 2 * (C.L : ℝ) ^ 2 * (1 + Φ.c.historyTests.κs) := mul_nonneg (by positivity) (add_nonneg zero_le_one h₁)
    rw [hrad.data_eq j, hfor.s_eq]
    exact mul_le_mul_of_nonneg_left (le_max_left (s.ε j) (T.admissibleConstants.cascadeThreshold C.L s.ĝ j)) h₂
  hε := hfor.ε_eq
  hκs := hfor.κs_eq ▸ hκs
  op := op
  β := β
  M₀ := M₀
  hM₀ := hM₀
  aStar := aStar
  hop := hop
  hn := hn
  t := t
  Rf := Rf
  Dc := Dc
  ht := ht
  averaged := averaged
  ξ := ξ
  isolated := isolated
  μs := μs
  A := A
  one_le := one_le
  lt := lt
  h𝔫 := h𝔫
  hsize := hsize
  hκ := hκ
  hE := hE
  hY₁ := hY₁

end CoreLean.WilsonLoop

end
