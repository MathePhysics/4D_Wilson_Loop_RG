module

public import CoreLean.ParamFieldG
public import CoreLean.ParamLocE
public import CoreLean.ParamFinalA

@[expose] public section

/-!
# `prop:parameter-field`: the statement at a quadruple

`PFConclusions`: the parts (ii)–(viii) of `prop:parameter-field` (with (ix) the conclusions of `prop:triple-set`, (x)
the balls of the canonical functions at the quadruple, and (xi) the block norms of `ℋ_n(s; 0)`, which the core reads off
(vii) and (viii) with the source `𝐉` of the quadruple, in the proof of `lem:remainder-local`) for given families of walk terms, at the parameter
`κ₁`, with the function `ℋ_n` of `def:parameter-operators`(ii) formed with the radii `a₃`, `a₅` of the canonical
functions, the constants `c₁₂` and `C₁₉`, and the rate `δ₅ = θ/2` of the decay. The norms are those of the core:
`‖·‖_{∞,*}` (`landauFieldNorm` with the weight `1`), `‖·‖_{∞,(-1)}` of data (`retainedTripleSetLayerNorm` with the weight
`1`), and `‖·‖_{y,β}` (`yNorm`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A


/-- **The conclusions (ii)–(viii) of `prop:parameter-field`** for the families `(ωH, KH)`, `(ω0, K0)`, `(ωT, KT)` of
`H`, `H₀`, `G̃` with the constant `B` and the rate `δ`, at the parameter `κ₁ = κp`, with the function `ℋ_n` formed with
the radii `a₃`, `a₅` (`paramField`, `paramFieldSrc`), the constants `c₁₂`, `C₁₉`, and `δ₅ = θ/2`. -/
def PFConclusions {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (κp β B δ θ ccube cE γ : ℝ)
    (RX : ℕ) {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (c₁₂ C₁₉ a₃ a₅ : ℝ) : Prop :=
  ∀ (σ : Finset Torus), (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc →
  ∀ (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4), LieCQuad G v →
    (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v) → (∀ c, ‖t c‖ < Real.exp κp) →
  let Zs := ZSigma hD m n Yc σ
  let s := extendParam σ t
  let Φ := Quad.move U v
  let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ
  let ℋ := fun 𝔟 => paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟
  let ℋs := fun 𝔟 𝔣 => paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟 𝔣
  let E := Real.exp (112 * κp)
  let nb := fun 𝔟 : retainedTripleSetRows Zs → Mat => retainedTripleSetLayerNorm Zs (fun _ => 1) 𝔟
  -- (ii) the operators with parameters
  ((∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
    (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
    (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) ∧
    HasBlockBound (dataKind S) (fieldKind1 β) Φ.U (opParam m n Yc ωH KH s Φ) (YSigma (S := S) m n Yc σ)
      (Real.exp (16 * κp) * countND RW * B) (-1) (δ / 2) ∧
    HasBlockBound (dataKind S) (fieldKind1 β) Φ.U (opParam m n Yc ω0 K0 s Φ) (YSigma (S := S) m n Yc σ)
      (Real.exp (16 * κp) * countND RW * B) (-1) (δ / 2) ∧
    HasBlockBound (divKind β) (fieldKind1 β) Φ.U (opParam m n Yc ωT KT s Φ) (YSigma (S := S) m n Yc σ)
      (Real.exp (16 * κp) * countND RW * B) 1 (δ / 2) ∧
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ)) (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (v + φ w)) →
      let opw := fun w => paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ (t + τ w))
        (Quad.move U (v + φ w))
      (∀ ν, AnalyticAt ℂ (fun w => (opw w).H ν) 0) ∧ (∀ ν, AnalyticAt ℂ (fun w => (opw w).H₀ ν) 0) ∧
        ∀ g, AnalyticAt ℂ (fun w => (opw w).green g) 0) ∧
  -- (iii) the function: support and bound
  (∀ 𝔟, (∀ c, 𝔟 c ∈ G.lieC) → E * nb 𝔟 ≤ c₁₂ →
    (∀ μ x, S.ef x ∉ Zs → (ℋ 𝔟).val μ x = 0) ∧
    landauFieldNorm Φ.U (fun _ => 1) ((ℋ 𝔟).val - (ℋ 0).val) ≤ C₁₉ * E * nb 𝔟) ∧
  -- (iii) the holomorphy
  (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (τ : W →L[ℂ] (σ → ℂ))
    (φ : W →L[ℂ] Q4) (χ : W →L[ℂ] (retainedTripleSetRows Zs → Mat)), (∀ w, LieCQuad G (v + φ w)) →
    (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) → ∀ 𝔟, (∀ c, 𝔟 c ∈ G.lieC) → E * nb 𝔟 ≤ c₁₂ →
    AnalyticAt ℂ (fun w => paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (t + τ w))
      (Quad.move U (v + φ w)) (𝔟 + χ w)) 0) ∧
  -- (iv) the locality
  (∀ (C : Set Torus) (U' : Config N (SequenceAverages.N0 S)) (t' : σ → ℂ) (v' : Q4), LieCQuad G v' →
    (∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x) →
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U' v') → (∀ c, ‖t' c‖ < Real.exp κp) →
    SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C) →
    Φ.EqOn (Quad.move U' v') (S.ef ⁻¹' C) →
    (∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → extendParam σ t c = extendParam σ t' c) →
    ∀ 𝔟 𝔟', (∀ c, 𝔟 c ∈ G.lieC) → (∀ c, 𝔟' c ∈ G.lieC) → E * nb 𝔟 ≤ c₁₂ → E * nb 𝔟' ≤ c₁₂ →
    rowP Zs C 𝔟 = rowP Zs C 𝔟' →
    formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t') (Quad.move U' v') 𝔟').val =
      formP C (ℋ 𝔟).val) ∧
  -- (v) the decay
  (∀ 𝔟 𝔟', (∀ c, 𝔟 c ∈ G.lieC) → (∀ c, 𝔟' c ∈ G.lieC) → E * nb 𝔟 ≤ c₁₂ → E * nb 𝔟' ≤ c₁₂ → ∀ y : Bp S,
    yNorm Φ.U β ((ℋ 𝔟).val - (ℋ 𝔟').val) y ≤ C₁₉ * E *
      ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 𝔟' c),
        Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c - 𝔟' c‖) ∧
  -- (vi) the covariance
  (∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) → (∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) →
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) (Φ.gauge u) →
    ∀ 𝔟, (∀ c, 𝔟 c ∈ G.lieC) → 16 * E * nb 𝔟 ≤ c₁₂ →
    (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s (Φ.gauge u) (rowAd Zs u 𝔟)).val = AdF1 u (ℋ 𝔟).val) ∧
  -- (vii) an arbitrary source
  (ℋs 0 0 = 0 ∧
    (∀ 𝔟 (𝔣 : retainedTripleFineSpace hG Zs), (∀ c, 𝔟 c ∈ G.lieC) →
      E * (nb 𝔟 + landauFieldNorm Φ.U (fun _ => 1) 𝔣.val) ≤ c₁₂ → ∀ (y : Bp S) (M : ℝ),
      (∀ y' : Bp S, Real.exp (-(θ / 2 * dB S y' y)) * yNorm Φ.U β 𝔣.val y' ≤ M) →
      yNorm Φ.U β (ℋs 𝔟 𝔣).val y ≤ C₁₉ * E *
        ((∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
          Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖) + M)) ∧
    (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (τ : W →L[ℂ] (σ → ℂ))
      (φ : W →L[ℂ] Q4) (χ : W →L[ℂ] (retainedTripleSetRows Zs → Mat))
      (ψf : W →L[ℂ] retainedTripleFineSpace hG Zs), (∀ w, LieCQuad G (v + φ w)) →
      (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) → ∀ 𝔟 (𝔣 : retainedTripleFineSpace hG Zs),
      (∀ c, 𝔟 c ∈ G.lieC) → E * (nb 𝔟 + landauFieldNorm Φ.U (fun _ => 1) 𝔣.val) ≤ c₁₂ →
      AnalyticAt ℂ (fun w => paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (t + τ w))
        (Quad.move U (v + φ w)) (𝔟 + χ w) (𝔣 + ψf w)) 0) ∧
    (∀ (C : Set Torus) (U' : Config N (SequenceAverages.N0 S)) (t' : σ → ℂ) (v' : Q4), LieCQuad G v' →
      (∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
        (Quad.move U' v') → (∀ c, ‖t' c‖ < Real.exp κp) →
      SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C) →
      Φ.EqOn (Quad.move U' v') (S.ef ⁻¹' C) →
      (∀ c ∈ paramCubes (S := S) m n Yc,
        (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → extendParam σ t c = extendParam σ t' c) →
      ∀ 𝔟 𝔟' (𝔣 𝔣' : retainedTripleFineSpace hG Zs), (∀ c, 𝔟 c ∈ G.lieC) → (∀ c, 𝔟' c ∈ G.lieC) →
      E * (nb 𝔟 + landauFieldNorm Φ.U (fun _ => 1) 𝔣.val) ≤ c₁₂ →
      E * (nb 𝔟' + landauFieldNorm (Quad.move U' v').U (fun _ => 1) 𝔣'.val) ≤ c₁₂ →
      rowP Zs C 𝔟 = rowP Zs C 𝔟' → formP C 𝔣.val = formP C 𝔣'.val →
      formP C (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t') (Quad.move U' v') 𝔟' 𝔣').val =
        formP C (ℋs 𝔟 𝔣).val) ∧
    (∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) →
      (∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
        (Φ.gauge u) →
      ∀ 𝔟 (𝔣 𝔣' : retainedTripleFineSpace hG Zs), (∀ c, 𝔟 c ∈ G.lieC) →
      16 * E * (nb 𝔟 + landauFieldNorm Φ.U (fun _ => 1) 𝔣.val) ≤ c₁₂ → 𝔣'.val = AdF1 u 𝔣.val →
      (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s (Φ.gauge u) (rowAd Zs u 𝔟) 𝔣').val =
        AdF1 u (ℋs 𝔟 𝔣).val)) ∧
  -- (viii) two sources
  ((∀ (s' : Src) (Ss : Set Fine) (γ' : ℝ), 0 ≤ γ' →
      (∀ x ∉ Ss, (∀ i j, s'.1 i j x = 0) ∧ s'.2.1 x = 0 ∧ ∀ i, s'.2.2 i x = 0) →
      (∀ y' : Bp S, (SequenceAverages.a0 S * aB S y') ^ 3 * (divKind (N := N) (S := S) β).blk Φ.U s' y' ≤ γ') →
      ∀ (y : Bp S) (d : ℝ), 0 ≤ d → (∀ x ∈ Ss, d ≤ S.dF y.1 x) →
      yNorm Φ.U β (opParam m n Yc ωT KT s Φ s') y ≤ C₁₉ * Real.exp (16 * κp) * γ' * Real.exp (-(θ / 2 * d))) ∧
    (∀ (s' : Src), (∀ i j x, s'.1 i j x = -s'.1 j i x) → ∀ (γ' : ℝ), 0 ≤ γ' →
      (∀ y' : Bp S, (SequenceAverages.a0 S * aB S y') ^ 3 * (divKind (N := N) (S := S) β).blk Φ.U s' y' ≤ γ') →
      ∀ c : retainedTripleSetRows Zs,
        c.val.ac ^ 3 * ‖tripleSetLift0T hG Zs op (landauDivergenceCurrent Φ.U s'.1 s'.2.1 s'.2.2) c‖ ≤
          C₁₉ * Real.exp (16 * κp) * γ') ∧
    ∀ (ν : SequenceIndex.LBond S → Mat),
      (∀ c' : SequenceIndex.LBond S, ν c' ≠ 0 → S.ef (layerInitialCenter c').1 ∈ Zs) →
      ∀ (i : Fin 4) (x : Fine) (M : ℝ), 0 ≤ M →
      (∀ c' : SequenceIndex.LBond S,
        (x, i) ∈ SFBounds.Bq S c'.scale (BlockFormDirichlet.LayerBump.initialFine S c') c'.1.2.2 →
        c'.ac ^ 3 * ‖ν c'‖ ≤ M) →
      vectorBlockSpacing S x ^ 3 *
          ‖SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ν i x‖ ≤ C₁₉ * M) ∧
  -- (ix) the conclusions of `prop:triple-set` at the quadruple, with the sizes of the constants
  (∃ (B' c₄ κ κ' C₇ : ℝ), a₃ = retainedLinearisingRadius S.L c₄ κ κ' B' ∧ 0 < a₅ ∧ 4 * a₅ ≤ a₃ ∧ 1 ≤ C₇ ∧
    0 < B' ∧ B' ≤ C₁₉ * Real.exp (16 * κp) ∧ C₇ ≤ C₁₉ * E ∧
    (∀ 𝔟 : retainedTripleSetRows Zs → Mat, (∀ c, 𝔟 c ∈ G.lieC) →
      landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ B' * nb 𝔟) ∧
    RetainedTripleSetFixedPointsAt hG Zs (0 : ℂ) (fun _ => Φ.U) (fun _ => v.2) (fun _ => op) β B' θ
      (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) c₄ κ κ' a₅ C₇) ∧
  -- (x) the balls of the canonical functions: `‖H₀𝔟‖ ≤ a₅` and `‖G̃(source)‖ ≤ a₅/4`
  (∀ 𝔟 : retainedTripleSetRows Zs → Mat, (∀ c, 𝔟 c ∈ G.lieC) → E * nb 𝔟 ≤ c₁₂ →
    landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ a₅ ∧
    landauFieldNorm Φ.U (fun _ => 1) (op.green (retainedTripleCompress hG Zs
      (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤ a₅ / 4) ∧
  -- (xi) the field at the data `0`: `‖ℋ_n(s; 0)‖_y ≤ C₁₉e^{112κ₁}·6C₁₉e^{16κ₁}γ''`, `γ'' = 5L⁴L^{2β}γ`
  (∀ y : Bp S, yNorm Φ.U β (ℋ 0).val y ≤
    C₁₉ * E * (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)))

end WalkFamilies
end CoreLean
