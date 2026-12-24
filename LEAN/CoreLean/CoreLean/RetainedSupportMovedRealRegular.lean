module

public import CoreLean.RetainedSupportMovedAssembly
public import CoreLean.RetainedSupportExteriorBounds
public import CoreLean.RetainedSupportExteriorRegular
public import CoreLean.RetainedSupportAscent
public import CoreLean.RetainedCriticalSupportedCharts

@[expose] public section

/-! The regularity of the real axial representative after adjoining the exterior move. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete LatticeKappa RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The inner axial chart is unchanged by adjoining the real exterior
increment. The full regularity bound has the inner constant and the
fine-current contribution of the exterior plaquettes. -/
theorem retained_support_moved_real_regular (hG : G.LieInput)
    (W : Set Fine) (Ω : Set Torus) (hΩ : S.IsWide Ω)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg)
    (B : LBond S → Mat) (hB : ∀ c, B c ∈ G.lie) (H : Forms)
    (hH : ∀ i x, x ∉ bondsOf (S.ef ⁻¹' Ω) i → H i x = 0)
    {α : ℝ} (hα : 0 ≤ α) (hαSmall : Real.sqrt N * α ≤ 1 / 512)
    (hBSmall : (S.L : ℝ)^2 * (2 * ‖B‖) ≤ 1 / 512) :
    let Z := AverageHolo.moveC U (aC S • H)
    let C := Z.gauge (principalAdmissibleTransformation S .mean U Z)
    let Y := AverageHolo.moveC U (aC S • (H + retainedSupportExteriorForm W Ω hΩ B))
    IsGField G C →
    SupportedRegularField S hG W (restrictSupport S W C) α →
    SupportedRegularField S hG W
      (restrictSupport S W (Y.gauge (principalAdmissibleTransformation S .mean U Y)))
      (α + 6 * (N : ℝ) * (Real.sqrt N * α + 10 * ((S.L : ℝ)^2 * (2 * ‖B‖)))) := by
  intro Z C Y hC hReg
  let A := retainedSupportExteriorForm W Ω hΩ B
  have hBase := retained_support_bounds_of_restriction hG S W C hReg
  have hP : ∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS C (S.toDomSeq.Ω j ∩ W)
      (α * (a0 S / sp S.L S.k j)^2) := by
    intro j hj i k x hx
    have hAt (y : Fine) (hy : y ∈ S.toDomSeq.Ω j ∩ W) : y ∈ W ∩ S.toDomSeq.Ω j :=
      ⟨hy.2, hy.1⟩
    exact (hBase j hj).1 i k x ⟨hAt _ hx.1, hAt _ hx.2.1, hAt _ hx.2.2.1, hAt _ hx.2.2.2⟩
  have hNorm := retained_support_exterior_first_bounds W Ω hΩ C hC B
  have hPlaq := retained_critical_supported_moved_plaquettes S G W C hC A hα
    (mul_nonneg (by norm_num) (norm_nonneg B)) hP hαSmall hBSmall hNorm
  have hβ : 0 ≤ Real.sqrt N * α + 10 * ((S.L : ℝ)^2 * (2 * ‖B‖)) := by positivity
  have hExterior := retained_support_exterior_restrict_regular hG W Ω hΩ C hC B hB hα hβ hBase hPlaq
  have hEq : Y.gauge (principalAdmissibleTransformation S .mean U Y) =
      AverageHolo.moveC C (aC S • A) := retained_support_moved_field_eq W Ω hΩ hRM U B H hH
  rw [hEq]
  exact hExterior

end

end CoreLean.RetainedVariational
