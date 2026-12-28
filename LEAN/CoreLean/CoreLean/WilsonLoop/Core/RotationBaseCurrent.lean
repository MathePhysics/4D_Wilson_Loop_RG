module

public import CoreLean.WilsonLoop.Core.BaseCurrent
public import CoreLean.WilsonLoop.Core.RotatedPair

/-!
# Rotations of pairs of the small set

## Main statements

`IsRotationSetting.isConstructionPair_of_scaled` and
`IsRotationSetting.gauge_mem_scaledConstructionPairs_of_scaled` give the twisted formation
and membership of the rotated pair in Core `prop:lumped-rotations`(ii).

## Implementation notes

Use the witnesses of `mem_scaledConstructionPairs` for the parent so that the gauge field
and field of the move are those of the formation to which `lem:base-current`(ii) applies.

## References

Core `lem:base-current`(ii), `prop:lumped-rotations`(ii).
-/

@[expose] public section

open Complex

noncomputable section

namespace CoreLean.WilsonLoop.IsRotationSetting

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
  {P : PairSpaceParams N C G} {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)} {n : ℕ}
  {hn : n ≤ C.k} {Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y}
  {A' : Form1 N C.size} {F : SecondEntryForms N C.size} {𝒜 : Finset (Site C.size)}
  {v : Site C.size → Site C.size → G.carrier} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {r ν : ℝ} {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
  {κ : ConstructionKind} {𝔄 𝔄' : Form1 N C.size}
  (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
  (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1)
  (hp : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hs : HasScaledConditions P Ω R κ n q U 𝔄)
  (hc : 𝓚.HasRootCurrents P) (hβ : P.β ≤ 1 / 4) (hL₀ : 11 ≤ C.L) (hR : RadiusGrowth R.ρ₀)
  (hκ : κ ≠ .twisted) (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U)
  (h𝔄 : IsMoveFieldProduct (C.spacing 0) Y
    (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄 𝔄')

include h hL hρ₁ hρ₂ hp hs hc hβ hL₀ hR hκ h𝓚 h𝔄

/-- **The rotated formation in the small set** (Core `prop:lumped-rotations`(ii)).
The parent formation supplies the base current by `lem:base-current`(ii). -/
theorem isConstructionPair_of_scaled :
    IsConstructionPair P D R 𝓚 o .twisted Ω n Y
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U 𝔄' ∧
      HasScaledConditions P Ω R .twisted n
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U 𝔄' :=
  h.isConstructionPair hL hρ₁ hρ₂ hp hκ
    (hp.hasBaseCurrentConditions_scaled hs hc hβ hL₀ hR) h𝓚 h𝔄

/-- **The rotated pair belongs to the small set** (Core `prop:lumped-rotations`(ii)),
using `lem:base-current`(ii) on its parent. -/
theorem gauge_mem_scaledConstructionPairs_of_scaled :
    q.gauge (fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) ∈
      scaledConstructionPairs P D R 𝓚 Ω n Y :=
  ⟨o, .twisted, U, 𝔄', h.isConstructionPair_of_scaled hL hρ₁ hρ₂ hp hs hc hβ hL₀ hR hκ h𝓚 h𝔄⟩

end CoreLean.WilsonLoop.IsRotationSetting
