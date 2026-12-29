module

public import CoreLean.WilsonLoop.Core.StepReferenceFamily
public import CoreLean.WilsonLoop.Core.SupportReferenceFamily

/-!
# The constant of the reference field of a step (Core, `lem:step-reference`)
-/


@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}


namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {V : Data G C.toScales}

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput}

variable (K hr hG) in
/-- **`c` is a number of the case of a step of `thm:fluctuation-coordinates`** for the numbers `K`
of `thm:minimiser` (Core, the last paragraph of the theorem): in the setting of `thm:minimiser`
(`MinimiserSetting`) with the mean transports (`UsesMeanTransports`), for every step of an order
`n` to a region `Ω_{n+1}`, every support `W` of the new sequence, the data `V` of the label, every
`ε̂` with `ε' = 2 L² (1 + κ_s) ε̂ ≤ c` and every field `V^{out}_n`, the family of the reference
fields `V^{ref}_W` (`stepReference`) on the set `𝒲` is a reference family
(`IsStepReferenceFamily`).  Numbers `c > 0` with this property exist
(`exists_isStepReferenceFamily`). -/
def _root_.CoreLean.WilsonLoop.MinimiserConstants.IsStepReferenceConstant (c : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G),
    H.MinimiserSetting K hr hG eMc → H.UsesMeanTransports →
    ∀ {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
      (Ω : ℓ.newRegions hk) {heM₁ : K.eM₁ ≤ C.mT + C.k}
      (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) (V : Data G C.toScales) {ε : ℝ}
      (Vo : GField G (C.cellNum n)), H.newDataConstant ε ≤ c →
      H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε Vo

/-- A smaller number is a number of the case of a step as well. -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.IsStepReferenceConstant.mono {c c' : ℝ}
    (h : K.IsStepReferenceConstant hr hG c) (hc : c' ≤ c) : K.IsStepReferenceConstant hr hG c' :=
  fun H hS hm _ ℓ _ hLR Ω _ W V _ Vo hε ↦ h H hS hm ℓ hLR Ω W V Vo (hε.trans hc)

end HistoryTests

end WilsonLoop

end CoreLean
