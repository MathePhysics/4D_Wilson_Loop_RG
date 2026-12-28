module

public import CoreLean.ParamFinalC
public import CoreLean.RemCubeDiff

@[expose] public section

/-! # `eq:parameter-localisation` as a property of the function with parameters

The core derives `eq:parameter-localisation` after `prop:parameter-field` from `lem:parameter-expansion` and the
locality (iv): at the parameters supported in `σ`, the restriction `ℋ_n(s; 𝔟)|_C` to a set `C ⊂ Y_c` does not depend on
the variable of a cube of `σ` outside the reach of `σ` (`PFLocalisation`). It holds at the constants of
`pf_conclusions` (`pf_localisation`, from `cube_dead` with the identity for `Φ` and the balls of `PFConclusions`(x)),
where `5L⁴L^{2β}γ ≤ min{1, 1/C₇}` follows from the conditions on the constants (`pf_gammaC`, `pf_consts` at `𝔟 = 0`).
* `pf_gammaC`, `PFLocalisation`, `pf_localisation`, `PFMono`, `pf_mono` (F597: the field of `σ₀` at the parameters
  supported in `σ` is that of `σ`, `paramField_mono` with the balls of `PFConclusions`(x)). -/

open scoped Classical Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology ParamExp

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {G : GaugeGroup N} (hG : G.LieInput) (h4L : 4 < S.L) (hM3 : 3 ≤ S.mM)
  (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
  (hmn : m + n ≤ S.mT + S.k) {Yc : Set (Tor (ellT S.L S.mT))} {κp : ℝ} (hκp : 0 ≤ κp) {β : ℝ} (hβ : 0 ≤ β)
  {B δ θ : ℝ} (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
  (hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hr : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ)
  (hθ : θ ≤ δ / 2 / 2) {ccube cE γ : ℝ} {RX : ℕ}
  (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) (hc0 : 0 ≤ ccube)
  {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ωH bH KH)
  (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
  (hHr : ∀ i, (ωH i).first.2 = 0)
  {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ω0 b0 K0)
  (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
  (h0r : ∀ i, (ω0 i).first.2 = 0)
  {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B 1 δ ωT bT KT)
  (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
  (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
  (hTfac : ∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S), (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)
  (hHread : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f')
  (h0read : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) → K0 j Φ f = K0 j Φ f')




/-- **`5L⁴L^{2β}γ ≤ min{1, 1/C₇}`** from the conditions on the constants of `pf_conclusions` (`pf_consts` at the
data `0`). -/
theorem pf_gammaC {Lr β γ κp k c₁₂ B' C₇ CTr BT cTr a₅ rJ : ℝ} (hL0 : 0 < Lr) (hγ0 : 0 ≤ γ) (hBT1 : 1 ≤ BT)
    (hBB : BT ≤ B') (hB'k : B' ≤ k * Real.exp (16 * κp)) (hcTr : 0 < cTr) (ha5 : cTr / B' ^ 3 ≤ a₅) (hCTr : 0 < CTr)
    (hC7 : C₇ ≤ CTr * B' ^ 7) (hC71 : 1 ≤ C₇) (hc₁₂ : 0 ≤ c₁₂)
    (g1 : 5 * Lr ^ 4 * Lr ^ (2 * β) * CTr * (k ^ 7 * c₁₂) ≤ 1)
    (g1' : 5 * Lr ^ 4 * Lr ^ (2 * β) * (k ^ 7 * c₁₂) ≤ 1)
    (g2 : 192 * (5 * Lr ^ 4 * Lr ^ (2 * β) + 1) * (k ^ 7 * c₁₂) ≤ cTr)
    (g3 : 64 * CTr * (k ^ 7 * c₁₂) ^ 2 ≤ cTr)
    (g5 : 64 * Lr * (6 * (5 * Lr ^ 4 * Lr ^ (2 * β)) * (k ^ 7 * c₁₂) + 2 * (k ^ 7 * c₁₂) +
      CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (g6 : 64 * Lr * (4 * (k ^ 7 * c₁₂) + CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (hγE : γ * Real.exp (112 * κp) ≤ c₁₂) :
    5 * Lr ^ 4 * Lr ^ (2 * β) * γ ≤ min 1 (1 / C₇) := by
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (hBT1.trans hBB)
  have hk0 : 0 ≤ k := by
    by_contra hk
    have : k * Real.exp (16 * κp) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hk) (Real.exp_pos _)
    linarith only [this, hB'k, hB'0]
  have hE7 : Real.exp (112 * κp) = Real.exp (16 * κp) ^ 7 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hγD : γ * B' ^ 7 ≤ k ^ 7 * c₁₂ := by
    have h1 : B' ^ 7 ≤ (k * Real.exp (16 * κp)) ^ 7 := pow_le_pow_left₀ hB'0.le hB'k 7
    calc γ * B' ^ 7 ≤ γ * (k * Real.exp (16 * κp)) ^ 7 := mul_le_mul_of_nonneg_left h1 hγ0
      _ = k ^ 7 * (γ * Real.exp (112 * κp)) := by rw [hE7]; ring
      _ ≤ k ^ 7 * c₁₂ := mul_le_mul_of_nonneg_left hγE (pow_nonneg hk0 7)
  have hD0 : 0 ≤ k ^ 7 * c₁₂ := mul_nonneg (pow_nonneg hk0 7) hc₁₂
  have hΓ : 0 ≤ 5 * Lr ^ 4 * Lr ^ (2 * β) := by positivity
  exact (pf_consts (nb := 0) (nA := 0) (nf := 0) (L := Lr) hBT1 hBB hcTr ha5 hCTr hC7 hC71 hγ0 hγD le_rfl
    (by rw [zero_mul]; exact hD0) le_rfl (le_of_eq (mul_zero _).symm) le_rfl
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hBT1)) (mul_nonneg hΓ hγ0)) hΓ hL0 hD0
    g1 g1' g2 g3 g5 g6).1

/-- **The localisation of the function with parameters** (the step of `eq:parameter-localisation` which uses the
field): for the cubes `Y_c = ⋃_{c ∈ Ycells}` of `π_n`, a quadruple admissible on `Y(σ₀)`, data `𝔟` small on every
`Z(σ)`, `C ⊂ Y_c`, and parameters supported in `σ`, the restriction `ℋ_n(s; 𝔟)|_C` does not change when the parameter
of a cube of `σ` outside the reach of `σ` is set to `0`. -/
def PFLocalisation {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (κp β ccube cE γ : ℝ)
    (RX : ℕ) {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (c₁₂ a₃ a₅ : ℝ) : Prop :=
  ∀ (Ycells : Set Torus), Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n) →
    Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c →
  ∀ (σ₀ : Finset Torus), (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc →
  ∀ (U : Config N (SequenceAverages.N0 S)) (v : Q4), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v) →
  ∀ (𝔟 : LBond S → Mat), (∀ c, 𝔟 c ∈ G.lieC) →
    (∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂) →
  ∀ (CS : Set Torus), CS ⊆ Yc →
  ∀ (σ : Finset σ₀) (p : σ₀ → ℂ), (∀ i, ‖p i‖ < Real.exp κp) → (∀ i ∉ σ, p i = 0) →
  ∀ Δ ∈ σ, Δ.val ∉ reachCells (S := S) m n Ycells (finT σ : Set Torus) →
    formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val =
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ (Function.update p Δ 0))
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val

/-- **The function with parameters of `σ₀` at the parameters supported in `σ ⊆ σ₀` is that of `σ`** (F597): at a
quadruple admissible on `Y(σ₀)`, with data small on every `Z(σ)`. -/
def PFMono {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (κp β ccube cE γ : ℝ)
    (RX : ℕ) {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (c₁₂ a₃ a₅ : ℝ) : Prop :=
  ∀ (σ₀ : Finset Torus), (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc →
  ∀ (U : Config N (SequenceAverages.N0 S)) (v : Q4), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v) →
  ∀ (𝔟 : LBond S → Mat), (∀ c, 𝔟 c ∈ G.lieC) →
    (∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂) →
  ∀ (σ : Finset σ₀) (q : σ₀ → ℂ), (∀ i, ‖q i‖ < Real.exp κp) → (∀ i ∉ σ, q i = 0) →
    (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ q) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val =
      (paramField hG m n Yc (finT σ) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT σ) (fun c => q ⟨c.val, finT_sub σ c.prop⟩))
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟)).val


include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac hHread h0read

/-- **`PFLocalisation` at the constants of `pf_conclusions`.** -/
theorem pf_localisation (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    {k cTr CTr c₁₂ C₁₉ θ' : ℝ} (hBT1 : 1 ≤ BT) (hBB : BT ≤ B') (hB'k : B' ≤ k * Real.exp (16 * κp))
    (hcTr : 0 < cTr) (ha5 : cTr / B' ^ 3 ≤ a₅) (hCTr : 0 < CTr) (hC7 : C₇ ≤ CTr * B' ^ 7) (hC71 : 1 ≤ C₇)
    (hc₁₂ : 0 ≤ c₁₂)
    (g1 : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * CTr * (k ^ 7 * c₁₂) ≤ 1)
    (g1' : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * (k ^ 7 * c₁₂) ≤ 1)
    (g2 : 192 * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) + 1) * (k ^ 7 * c₁₂) ≤ cTr)
    (g3 : 64 * CTr * (k ^ 7 * c₁₂) ^ 2 ≤ cTr)
    (g5 : 64 * (S.L : ℝ) * (6 * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β)) * (k ^ 7 * c₁₂) + 2 * (k ^ 7 * c₁₂) +
      CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (g6 : 64 * (S.L : ℝ) * (4 * (k ^ 7 * c₁₂) + CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (hγE : γ * Real.exp (112 * κp) ≤ c₁₂)
    (hPF : PFConclusions hG m n Yc κp β B δ θ' ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅) :
    PFLocalisation hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ := by
  intro Ycells hYL hYc σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s CS hCS σ p hp hp0 Δ hΔ hΔr
  have hγC := pf_gammaC (Lr := S.L) (by exact_mod_cast S.Lpos) hγ0 hBT1 hBB hB'k hcTr ha5 hCTr hC7 hC71 hc₁₂
    g1 g1' g2 g3 g5 g6 hγE
  exact cube_dead hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr
    h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
    hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hYL hYc hσ₀ hv hskew hadm 𝔟 hCS
    (E := F1) id (hball_of_PF hG hPF σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s) σ p hp hp0 Δ hΔ hΔr


/-- **`PFMono` at the constants of `pf_conclusions`.** -/
theorem pf_mono (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    {k cTr CTr c₁₂ C₁₉ θ' : ℝ} (hBT1 : 1 ≤ BT) (hBB : BT ≤ B') (hB'k : B' ≤ k * Real.exp (16 * κp))
    (hcTr : 0 < cTr) (ha5 : cTr / B' ^ 3 ≤ a₅) (hCTr : 0 < CTr) (hC7 : C₇ ≤ CTr * B' ^ 7) (hC71 : 1 ≤ C₇)
    (hc₁₂ : 0 ≤ c₁₂)
    (g1 : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * CTr * (k ^ 7 * c₁₂) ≤ 1)
    (g1' : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * (k ^ 7 * c₁₂) ≤ 1)
    (g2 : 192 * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) + 1) * (k ^ 7 * c₁₂) ≤ cTr)
    (g3 : 64 * CTr * (k ^ 7 * c₁₂) ^ 2 ≤ cTr)
    (g5 : 64 * (S.L : ℝ) * (6 * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β)) * (k ^ 7 * c₁₂) + 2 * (k ^ 7 * c₁₂) +
      CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (g6 : 64 * (S.L : ℝ) * (4 * (k ^ 7 * c₁₂) + CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (hγE : γ * Real.exp (112 * κp) ≤ c₁₂)
    (hPF : PFConclusions hG m n Yc κp β B δ θ' ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅) :
    PFMono hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ := by
  intro σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s σ q hq hq0
  have hγC := pf_gammaC (Lr := S.L) (by exact_mod_cast S.Lpos) hγ0 hBT1 hBB hB'k hcTr ha5 hCTr hC7 hC71 hc₁₂
    g1 g1' g2 g3 g5 g6 hγE
  obtain ⟨hB, hf₀⟩ := hball_of_PF hG hPF σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s σ₀ subset_rfl q hq
  exact paramField_mono hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512
    hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 (finT_sub σ) hσ₀ hv hskew hadm hq
    (fun c hc => hq0 c (fun h => hc ((mem_finT σ c).2 h))) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) hB hf₀

end WalkFamilies
end CoreLean
