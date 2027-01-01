module

public import CoreLean.WilsonLoop.Core.LiftCovariance
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeComplex
public import CoreLean.WilsonLoop.Core.MoveCharts
public import CoreLean.WilsonLoop.Core.MoveOperators

/-!
# The derivative of a minimiser in the frame of a base

Let `c = (e^{ia₀A}U)^w` be the gauged minimiser at a complex row, and let `V₁` be a configuration
which equals `c^g` on the bonds of the Dirichlet domain, with a complex gauge transformation `g`.
The derivative of `c` along its data is `ia₀(H₁𝔡 - D_cκ)c` in the frame of `c`.  Conjugation with `g`
gives `ia₀(H₁Ad_g𝔡 - D_{V₁}Ad_gκ)V₁`, with the lift `H₁` at the pair of `V₁`, by the covariance of the
operators (Core, `lem:complex-minimisers`, `eq:flow-derivative`).

## Main statements

* `CoreLean.RetainedVariational.gauge_configDeriv`: the formula in the frame of the base.
* `CoreLean.RetainedVariational.norm_frameKappa_le`: the bound of `Ad_gκ`.

## References

* Core `lem:complex-minimisers`, `eq:flow-derivative`, `lem:gauged-covariance`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U V₁ : Config N (SequenceAverages.N0 S)}
  {X J₁ : Form1 N (SequenceAverages.N0 S)}
  {g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The gauge function of the derivative in the frame of the base**: `Ad_gκ`. -/
def frameKappa (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (d : LBond S → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Ad (g x) (gaugedKappa hG Ω U X d x)

/-- **The lift in the frame of the base** (Core, `lem:gauged-covariance`): `H₁` at the pair of `V₁`,
applied to `Ad_g𝔡`, is `Ad_{gw}` of the lift at the configuration before the gauge transformation. -/
theorem dirichletH1_frame (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcov : LiftCovHyp hG (AverageHolo.moveC U X) (fun x ↦ g x * gaugedTransform S U X x) Ω)
    (hchart : SFCov.ChartBoth S (AverageHolo.moveC U X) fun x ↦ g x * gaugedTransform S U X x)
    (hpair : RetainedContinuationPairData hG Ω (AverageHolo.moveC U X)
      (domainCurrent hG Ω (AverageHolo.moveC U X)))
    (hpair₁ : RetainedContinuationPairData hG Ω V₁ J₁)
    (hV₁ : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → V₁ i x = ((gaugedConfig S U X).gauge g) i x)
    (hJ₁ : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → (i, x) ∉ retainedContinuationBoundary Ω →
      J₁ i x = Ad (g x * gaugedTransform S U X x) (current (aC S) hG (AverageHolo.moveC U X) i x))
    (d : LBond S → Mat) :
    dirichletH1 hG Ω V₁ J₁ (fun c ↦ Ad (SFCov.uC S g c) (d c)) =
      AdF1 (fun x ↦ g x * gaugedTransform S U X x) (movedLift hG Ω U X d) := by
  have h := hcov.dirichletH1_eq hchart hΩ hm hRM (J := domainCurrent hG Ω (AverageHolo.moveC U X))
    (J₁ := J₁) (V₁ := V₁) (fun i x hx ↦ by
      rw [hV₁ i x hx]
      simp only [gaugedConfig, Config.gauge, mul_inv_rev, mul_assoc]) (fun i x hx hx' ↦ by
      rw [hJ₁ i x hx hx']
      simp only [AdF1, domainCurrent, ite_eq_left hx]) hpair hpair₁
    (fun c ↦ Ad (SFCov.uC S (gaugedTransform S U X) c)⁻¹ (d c))
  refine Eq.trans (congrArg (dirichletH1 hG Ω V₁ J₁) (funext fun c ↦ ?_)) h
  have hu : SFCov.uC S (fun x ↦ g x * gaugedTransform S U X x) c =
      SFCov.uC S g c * SFCov.uC S (gaugedTransform S U X) c := rfl
  rw [hu, Ad_mul, ← Ad_mul (SFCov.uC S (gaugedTransform S U X) c), mul_inv_cancel, Ad_one]

/-- **The derivative of a minimiser in the frame of the base** (Core, `eq:flow-derivative`): on the
bonds of the Dirichlet domain `g(x)ċg(x+e_μ)⁻¹ = ia₀(H₁Ad_g𝔡 - D_{V₁}Ad_gκ)V₁`. -/
theorem gauge_configDeriv
    (hV₁ : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → V₁ i x = ((gaugedConfig S U X).gauge g) i x)
    {d d₁ : LBond S → Mat}
    (hlift : dirichletH1 hG Ω V₁ J₁ d₁ =
      AdF1 (fun x ↦ g x * gaugedTransform S U X x) (movedLift hG Ω U X d))
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ) :
    (g x : Mat) * configDeriv hG Ω U X d μ x * ((g (x + unit _ μ))⁻¹ : (Mat)ˣ) =
      (Complex.I * aC S) • (dirichletH1 hG Ω V₁ J₁ d₁ μ x -
        D0 (aC S) V₁ (frameKappa hG Ω U X g d) μ x) * (V₁ μ x : Mat) := by
  have h₁ : dirichletH1 hG Ω V₁ J₁ d₁ μ x = Ad (g x) (gaugedLift hG Ω U X d μ x) := by
    rw [hlift]
    simp only [AdF1, gaugedLift, Ad_mul]
  have h₂ : D0 (aC S) V₁ (frameKappa hG Ω U X g d) μ x =
      Ad (g x) (D0 (aC S) (gaugedConfig S U X) (gaugedKappa hG Ω U X d) μ x) := by
    have h := congrFun (congrFun (D0_gauge (aC S) (gaugedConfig S U X) g
      (gaugedKappa hG Ω U X d)) μ) x
    simp only [D0, Dfw, hV₁ μ x hx]
    exact h
  rw [h₁, h₂, hV₁ μ x hx, ← Ad_sub, ← Ad_smul]
  simp only [configDeriv, Ad, Config.gauge, Units.val_mul]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- **The bound of `Ad_gκ` on a block** (Core, `eq:flow-derivative`): at most `C b(y)` times the
supremum of the lift on the bonds of the block. -/
theorem norm_frameKappa_le {A : Form1 N (SequenceAverages.N0 S)} {C K : ℝ} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hcharts : HasMoveCharts G S U A C)
    (hg : ∀ x (Y : Mat), ‖Ad (g x) Y‖ ≤ K * ‖Y‖ ∧ ‖Ad (g x)⁻¹ Y‖ ≤ K * ‖Y‖) {d d₁ : LBond S → Mat}
    (hlift : dirichletH1 hG Ω V₁ J₁ d₁ =
      AdF1 (fun x ↦ g x * gaugedTransform S U (aC S • A) x) (movedLift hG Ω U (aC S • A) d))
    (p : BPt S) {m : ℝ} (hm : 0 ≤ m)
    (hH : ∀ μ y, S.ef y ∈ S.Δy p.val → S.ef (y + unit _ μ) ∈ S.Δy p.val →
      ‖dirichletH1 hG Ω V₁ J₁ d₁ μ y‖ ≤ m)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val) :
    ‖frameKappa hG Ω U (aC S • A) g d x‖ ≤ 4 * K ^ 2 * C * (sp S.L S.k p.val.1 * m) := by
  have hsp : 0 ≤ sp S.L S.k p.val.1 := (Lattices.sp_pos (k := S.k) S.Lpos _).le
  -- the lift before the gauge transformation
  have hL (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
      ‖movedLift hG Ω U (aC S • A) d μ y‖ ≤ 2 * (K * ‖dirichletH1 hG Ω V₁ J₁ d₁ μ y‖) := by
    have h₁ : movedLift hG Ω U (aC S • A) d μ y =
        Ad (gaugedTransform S U (aC S • A) y)⁻¹ (Ad (g y)⁻¹ (dirichletH1 hG Ω V₁ J₁ d₁ μ y)) := by
      rw [hlift]
      simp only [AdF1, Ad_mul, Ad_inv_Ad]
    rw [h₁]
    exact ((hcharts.norm_Ad_le y _).2).trans (mul_le_mul_of_nonneg_left (hg y _).2 zero_le_two)
  have h₂ := hcharts.norm_deriv_le p (movedLift hG Ω U (aC S • A) d) (2 * (K * m)) (by positivity)
    (fun μ y hy hy' ↦ (hL μ y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hH μ y hy hy') hK) zero_le_two)) x hx
  calc ‖frameKappa hG Ω U (aC S • A) g d x‖ ≤ K * ‖gaugedKappa hG Ω U (aC S • A) d x‖ := (hg x _).1
    _ ≤ K * (2 * (C * (sp S.L S.k p.val.1 * (2 * (K * m))))) :=
        mul_le_mul_of_nonneg_left (((hcharts.norm_Ad_le x _).1).trans
          (mul_le_mul_of_nonneg_left h₂ zero_le_two)) hK
    _ = 4 * K ^ 2 * C * (sp S.L S.k p.val.1 * m) := by ring

/-- `Ad_gκ` vanishes at the points of the layer `0`. -/
theorem frameKappa_eq_zero {A : Form1 N (SequenceAverages.N0 S)} {C : ℝ}
    (hcharts : HasMoveCharts G S U A C) {d : LBond S → Mat} (p : BPt S) (hp : p.val.1 = 0)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val) :
    frameKappa hG Ω U (aC S • A) g d x = 0 := by
  unfold frameKappa gaugedKappa
  rw [hcharts.deriv_eq_zero p hp _ x hx]
  simp only [Ad, mul_zero, zero_mul]

end CoreLean.RetainedVariational
