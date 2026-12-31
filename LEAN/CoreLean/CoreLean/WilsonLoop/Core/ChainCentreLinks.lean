module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ChainCentreExists

/-!
# The links of the centre at the new background

Core, the last sentence of `def:chain-pair`, `prop:chain-real`: the centre of each of the three links of the chain at the new background is the minimal configuration of its data, with the radius `C_dε` and the bound `B₆`
(`DomainSeq.IsCentreAt`).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Two

variable {P : OperationParams} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {Kd : BackgroundFieldNumbers} {ε : ℝ} {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
  {Y₂ Y₃ : Finset (Site C.size)} {Z : ℓ.ChainCentre G}

/-- The centre of the first link. -/
theorem IsNewBackgroundCentre.isCentreAt_firstLink (H : ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z) :
    (hρ.newSeqOn 𝔟 hL Y₃).IsCentreAt 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v Kd ε (hρ.firstLink 𝔟 hL Z).data (hρ.firstLink 𝔟 hL Z) where
  data_eq := rfl
  restrict_field := (congrArg (restrict (Y₃ ∩ ℓ.chainNewSupport ρ.treated)) H.field₃_eq).trans (restrict_extend _ _)
  radius_eq := H.radius_eq
  bound_eq := H.bound_eq

/-- The centre of the second link. -/
theorem IsNewBackgroundCentre.isCentreAt_secondLink (H : ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z) :
    (hρ.outerSeqOn 𝔟 hL Y₂).IsCentreAt 𝔟.hr 𝔟.hG (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.a₀v 𝔟.a₁v Kd ε (hρ.secondLink 𝔟 hL Z).data (hρ.secondLink 𝔟 hL Z) where
  data_eq := rfl
  restrict_field := (congrArg (restrict (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))) H.field₂_eq).trans (restrict_extend _ _)
  radius_eq := H.radius_eq
  bound_eq := H.bound_eq

end Two

/-- The centre of the third link. -/
theorem IsNewBackgroundChainCentre.isCentreAt_thirdLink {P : ROperationParams} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} {Kd : BackgroundFieldNumbers} {ε : ℝ}
    {V W₀ V₀ F : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Y₁ Y₂ Y₃ : Finset (Site C.size)} {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G} (H : ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε V W₀ V₀ F VΛ Vn U R s z Y₁ Y₂ Y₃ ZX Z) :
    (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data
      (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z) where
  data_eq := rfl
  restrict_field := (congrArg (restrict (Y₁ ∩ ℓ.supportPlus)) H.field₁_eq).trans (restrict_extend _ _)
  radius_eq := H.radius_eq
  bound_eq := H.bound_eq

end CoreLean.WilsonLoop.Label.RChoice

end
