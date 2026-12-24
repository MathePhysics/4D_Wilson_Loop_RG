module

public import CoreLean.WalkExpansionParameters
public import CoreLean.SecondEntry25

@[expose] public section

/-! # `lem:second-entry`, SE26: `lem:second-entry`(iii) for the operators with parameters

The operator with parameters of a family at a pair `(𝐔, 𝐉)` is the series `Σ_ι s_ι K_ι(𝐔, 𝐉)` of the values of the
terms at the pair (`pairParam`). For parameters `s` which vanish on the cells of `σ₀` outside `σ`, at a quadruple of
the core admissible on `Y(σ)` it is the operator with parameters at the quadruple (`pairParam_eq`): every term with
`s_ι ≠ 0` has `X(ω(ι)) ⊆ Y(σ)`, so the quadruple is admissible on `X(ω(ι))` and the term is its value at the pair.
Along the section `Ψ` of SE25 it is therefore the series of `lem:walk-expansion-parameters`(ii), which converges
uniformly near the base point and is holomorphic in the parameters and the quadruple (`param_holo`); composed with the
holomorphic section, the operator with parameters at the pair `(e^{ia₀A'}U₀, 𝐉)` is holomorphic in
`((s(Δ))_{Δ ∈ σ}, A', 𝐉)` (`pairParam_analyticAt`). This is the last sentence of the proof of the lemma.
-/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity GridMaps LatticePaths SequenceOperators
  ParamWalks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
  {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {I : Type*} {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The operator with parameters at a pair**: `Σ_ι s_ι K_ι(𝐔, 𝐉)`. -/
def pairParam (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Ok : Quad S N → Prop) (m n : ℕ)
    (Yc : Set Torus) (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂) (s : Torus → ℂ)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) (f : E₁) : E₂ :=
  ∑' ι, walkParam (S := S) m n Yc s (ω ι) • pairTerm 𝔔 Ok ω K ι U J f

omit [NeZero N] in
/-- **At a quadruple of the core admissible on `Y(σ)`, the operator with parameters is its value at the pair.** -/
theorem pairParam_eq {Ok : Quad S N → Prop} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (hK : SEProper 𝔔 Ok ω K) (hmn : m + n ≤ S.mT + S.k) (hpos : 0 < piSide (S := S) m n) (σ : Finset Torus)
    (t : σ → ℂ) {Φ : Quad S N} (hO : Ok Φ) (hΦ : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ) (f : E₁) :
    pairParam 𝔔 Ok m n Yc ω K (extendParam σ t) Φ.U Φ.J f = opParam (S := S) m n Yc ω K (extendParam σ t) Φ f := by
  unfold pairParam opParam
  refine tsum_congr fun ι => ?_
  by_cases h : walkParam (S := S) m n Yc (extendParam σ t) (ω ι) = 0
  · rw [h, zero_smul, zero_smul]
  · have hX := X_sub_YSigma_of_ne hmn hpos (extendParam_vanish σ t) (ω ι) h
    rw [pairTerm_eq hK ι hO (seAdm_mono hX hΦ)]

/-- **`lem:second-entry`(iii) for the operators with parameters.** At a fixed gauge field `U₀`, with `Ψ` the section of
SE25 through `(K₀, ψ₀)` and a base point `z₀` at which `Ψ(z₀)` is admissible on `Y(σ)`: near `z₀` the quadruples
`Ψ(z)` stay admissible on `Y(σ)`, and the operator with parameters at the pair `(e^{ia₀A'}U₀, 𝐉)`, with the parameters
`t + u` on `σ` (`|t(Δ)| < e^{κ₁}`) and `0` on the other cells, is holomorphic in `(u, A', 𝐉)` at `(0, z₀)`. -/
theorem pairParam_analyticAt [FiniteDimensional ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁}
    {κ₂ : ObjKind (N := N) (S := S) E₂} {B : ℝ} {p : ℤ} {δ κp : ℝ} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (hmn : m + n ≤ S.mT + S.k) (hpos : 0 < piSide (S := S) m n)
    (hfam : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hK : SEProper 𝔔 (VOk G) ω K) (hκ₁ : κ₁.IsBlockNorm)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ)
    (hloc : IsLocalDomains G 𝔔)
    (hpwG : ∀ s : Torus → ℂ, (∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp) → ∀ ι y y',
      ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    (σ : Finset Torus) (t : σ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (f : E₁)
    (U₀ : Config N (SequenceAverages.N0 S)) (K₀ : Form2 N (SequenceAverages.N0 S))
    (ψ₀ : Form0 N (SequenceAverages.N0 S)) (hU₀ : ∀ μ x, U₀ μ x ∈ G.complexified)
    (hK₀ : ∀ μ ν x, K₀ μ ν x ∈ G.lieC) (hK₀a : ∀ μ ν x, K₀ ν μ x = -K₀ μ ν x) (hψ₀ : ∀ x, ψ₀ x ∈ G.lieC)
    (z₀ : PairCoord hG (S := S))
    (hadm : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z₀))) :
    (∀ᶠ z in 𝓝 z₀, Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z))) ∧
      AnalyticAt ℂ (fun uz : (σ → ℂ) × PairCoord hG (S := S) =>
        pairParam 𝔔 (VOk G) m n Yc ω K (extendParam σ (t + uz.1)) (cfgOf hG U₀ uz.2) (lift1 hG uz.2.2) f)
        (0, z₀) := by
  have hev := eventually_admissible_psi hG U₀ K₀ ψ₀ hloc hU₀ hK₀ hψ₀ z₀ hadm
  refine ⟨hev, ?_⟩
  set v₀ := quadPsi hG U₀ K₀ ψ₀ z₀ with hv₀
  have hlie₀ := lieCQuad_psi hG U₀ K₀ ψ₀ hU₀ hK₀ hψ₀ z₀
  -- the series of `lem:walk-expansion-parameters` along the parameters and the `𝔤^c`-valued coordinates
  let τ : ((σ → ℂ) × QuadCoord hG (S := S)) →L[ℂ] (σ → ℂ) := ContinuousLinearMap.fst ℂ _ _
  let φ : ((σ → ℂ) × QuadCoord hG (S := S)) →L[ℂ] (Form1 N (SequenceAverages.N0 S) ×
      Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
    (liftQ hG).comp (ContinuousLinearMap.snd ℂ _ _)
  have hF := param_holo hmn hpos hfam hκ₁ hκ₂ hκ₁s hκ₂s hδ hloc hpwG σ U₀ t v₀ f τ φ ht
    (fun w => lieCQuad_add hG hlie₀ (lieCQuad_liftQ hG w.2)) hadm
  -- the holomorphic change of coordinates `(u, z) ↦ (u, Ψ(z) - Ψ(z₀))`
  let g : (σ → ℂ) × PairCoord hG (S := S) → (σ → ℂ) × QuadCoord hG (S := S) := fun uz =>
    (uz.1, projQC hG (quadPsi hG U₀ K₀ ψ₀ uz.2 - v₀))
  have hg : AnalyticAt ℂ g (0, z₀) := by
    have h2 : AnalyticAt ℂ (fun uz : (σ → ℂ) × PairCoord hG (S := S) => quadPsi hG U₀ K₀ ψ₀ uz.2) (0, z₀) :=
      (psi_analyticAt hG U₀ K₀ ψ₀ z₀).comp (analyticAt_snd (p := ((0 : σ → ℂ), z₀)))
    exact analyticAt_fst.prod (((projQC hG).analyticAt _).comp (h2.sub analyticAt_const))
  have hg0 : g (0, z₀) = 0 := by
    show ((0 : σ → ℂ), projQC hG (quadPsi hG U₀ K₀ ψ₀ z₀ - v₀)) = 0
    rw [hv₀, sub_self, map_zero]
    rfl
  have hFg := hF.comp_of_eq hg hg0
  have hev2 : ∀ᶠ uz in 𝓝 ((0 : σ → ℂ), z₀),
      Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ uz.2)) :=
    (continuous_snd.tendsto ((0 : σ → ℂ), z₀)).eventually hev
  refine hFg.congr (hev2.mono fun uz hz => ?_)
  show opParam (S := S) m n Yc ω K (extendParam σ (t + uz.1))
      (Quad.move U₀ (v₀ + liftQ hG (projQC hG (quadPsi hG U₀ K₀ ψ₀ uz.2 - v₀)))) f = _
  rw [liftQ_projQ hG (lieCQuad_sub hG (lieCQuad_psi hG U₀ K₀ ψ₀ hU₀ hK₀ hψ₀ uz.2) hlie₀), add_sub_cancel,
    ← pairParam_eq hK hmn hpos σ (t + uz.1) ⟨cfgOf_mem hG U₀ hU₀ uz.2, hK₀a⟩ hz f, quadPsi_U, quadPsi_J]

end WalkFamilies
end CoreLean
