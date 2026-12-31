module

public import CoreLean.WilsonLoop.Core.ThirdBase
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.LabelBackground
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# The third base on the common sequence

Core, `def:chain-base`(iii), `prop:third-configuration` and `lem:frame-base`.
The second link supplies its form and current by `lem:collar-flow`.
The common sequence fixes the largest units of the new base.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The base outside the second zone** (`def:chain-base`(iii)).
The first hypothesis on the base is supplied by the minimiser on the common
sequence. The collar flow is that of the second configuration. -/
theorem Label.AreSmallOld.isFormedBase_of_thirdComparison
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (hMc : 1 ≤ 𝔟.eMc) {Y₁ Y₂ X : Finset (Site C.size)} (hY : Y₁ ⊆ Y₂)
    (hX : X ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))
    {j : ℕ} {Λ : ℕ → Finset (Site C.size)}
    (hΛ : ∀ l ≤ j, Λ l ⊆ (h𝒳.commonSeqOn 𝔟 hL Y₁).Ω l)
    {nb : BaseNumbers} {U : GField G C.size} {W c₁ : Config N C.size}
    {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hmin : K.IsMinimiserBase hr hG nb.Kd C.toScales nb.ϱ nb.ε nb.η j Λ X U.toConfig W)
    (he : EqOnBondsIn X c₁ (W.gauge w))
    {ν : FlowNumbers} {Cfl cg t τ₀ s m d : ℝ} {Cβ : ℝ → ℝ}
    {Z : MinimiserCentre G C.toScales} {I : FlowArgument N C.toScales}
    {y : Form1 N C.size} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} :
    let 𝔖₂ := h𝒳.secondSetting 𝔟 hL Y₂
    let V := SupportField.restrict 𝔖₂.X U
    let τ := max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s))
    let β := (1 + nb.βd) / 2
    let q := 320 * relativeCost C.toScales β m + (C.L : ℝ) ^ 2 * τ
    𝔖₂.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I y g →
    IsBaseRep 𝔖₂ hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config →
    𝔖₂.IsFlowSource ν.rate s V I.move I.exponent →
    (h𝒳.commonSeqOn 𝔟 hL Y₁).IsThirdComparison hG X
      (expMul (C.spacing 0 : ℂ) y I.config) c₁ w m d →
    nb.βd = ν.βd → 0 ≤ τ → 0 ≤ m → d ≤ 1 / 32 → 0 < β → β < 1 →
    q ≤ 1 / 4194304 → 2 * q ≤ nb.τ → 8 * d + τ ≤ nb.τ →
    K.IsFormedBase hr hG nb C.toScales j Λ X U.toConfig W := by
  intro 𝔖₂ V τ β q hfl hbase hsrc hcomp hβd hτ hm hd hβ hβ₁ hq hq' hj
  have hB : IsBaseRep 𝔖₂ hG nb.βd τ U.toConfig hfl.chainBaseForm
      (expMul (C.spacing 0 : ℂ) y I.config) := by
    rw [hβd]
    exact (hfl.isBaseRep_chainBaseForm hbase hsrc).congr
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ U 1) (.refl _ _)
  have hsub : X ⊆ 𝔖₂.Y := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_inter.1 (hX hx)
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨hY hx₁, mem_compl.1 (mem_inter.1 hx₂).1⟩, (mem_inter.1 hx₂).2⟩
  have hP : C.L ≤ 27 * C.L ^ C.eM := by have := C.two_mul_L_le_mul_pow_eM; omega
  have hM : 4 * C.L ≤ 27 * C.L ^ 𝔟.eMc := C.mul_L_le_mul_pow (by norm_num) hMc
  obtain ⟨A, hA⟩ := hcomp.exists_thirdBaseRep he U.isGField_toConfig hB hsub hP hM
    hτ hm hd hβ hβ₁ hq hq' hj
  refine ⟨hmin, A, ?_⟩
  intro i i' R R' hi hi' 𝔖 h𝔖 hsc
  have hΩ (x) (hx : x ∈ 𝔖.Y) :
      x ∈ (h𝒳.commonSeqOn 𝔟 hL Y₁).Ω (𝔖.D.toDomSeq.sc x) :=
    hΛ _ (hsc x hx).1 (hsc x hx).2
  have hle (x) (hx : x ∈ 𝔖.Y) : 𝔖.D.toDomSeq.sc x ≤ 𝔖₂.D'.toDomSeq.sc x :=
    (𝔖₂.D'.toDomSeq.mem_iff x _).1 (h𝒳.commonSeqOn_Ω_subset_outerSeqOn 𝔟 hL hY _ (hΩ x hx))
  exact hA 𝔖 h𝔖
    (fun x hx ↦ ((h𝒳.commonSeqOn 𝔟 hL Y₁).toDomSeq.mem_iff x _).1 (hΩ x hx))
    (fun x hx ↦ (𝔖.sc_le x).trans (hle x hx)) (fun x hx ↦ (hle x hx).trans (𝔖₂.sc_le x))

end CoreLean.WilsonLoop

end
