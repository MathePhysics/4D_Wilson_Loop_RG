module

public import CoreLean.SF2
public import CoreLean.LAA2FieldReal

@[expose] public section

/-! # The bounds of the field of a lift with the decay `ω_M^{n−i_X−1}`, with respect to the real part

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds": "By Lemma
`lem:step-field`(ii) and (iii), with `i = j`, `S = X ⊂ X̂ ⊂ Y(σ)`, and `α = α'₁` or `0`, the field `𝓗` satisfies the
first three bounds of `eq:direct-field` with `h ≔ 2η₀ω_M^{max{0, n − i_X − 1}}`". `fieldBounds_decay_real` is
`fieldBounds_uniform_real` with the factor kept: on a set `X` whose sites have the scales between `i` and `i_X`, the
`y`-norm of the field at the block of a site `x` is at most `(1/5)η₀ω_M^{n − sc(x) − 1} ⩽ (1/5)η₀ω_M^{n − i_X − 1}`
(`eq:step-field-block`, `ω_M ⩽ 1`, `n − sc(x) − 1 ⩾ n − i_X − 1`), and `FieldBounds.of_yNorm_real` gives the bounds at
`2η₀ω_M^{n−i_X−1}` (the exponent being the truncated difference, `max{0, n − i_X − 1}` of the core).
* `fieldBounds_decay_real`. -/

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
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **The bounds of the field of a lift with the decay `ω_M^{n−i_X−1}`** (see the module documentation). -/
theorem fieldBounds_decay_real {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hC : 0 ≤ C₁₉) (hL : 2 ≤ S.L) (hθ : 0 < θ)
    (hr : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4) (hv : LieCQuad G v)
    (hanti : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (𝔟 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) (h𝔟l : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂)
    (hlayer : ∀ c, 𝔟 c ≠ 0 → c.val.scale = n ∧ (S.toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hBb : ∀ c, c.val.ac * ‖𝔟 c‖ ≤ Bb)
    (hc1 : 0 ≤ S.toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ S.L) (hβ : 0 ≤ β) {X : Set Torus} {i : ℕ}
    (hj : ∀ x ∈ RetainedSmallField.fineSet S X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet S X ∧ b.plus ∈ RetainedSmallField.fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hU : U.IsGaugeField) (hβ1 : β ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hN2 : 4 * (S.L ^ i + 2) < SequenceAverages.N0 S)
    (hA1 : ∀ μ y, y ∈ RetainedSmallField.fineSet S X → y + unit _ μ ∈ RetainedSmallField.fineSet S X →
      sp S.L S.k i * ‖v.1 μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ RetainedSmallField.fineSet S X → y + unit _ κ ∈ RetainedSmallField.fineSet S X →
      y + unit _ μ ∈ RetainedSmallField.fineSet S X → y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet S X →
      sp S.L S.k i ^ 2 * ‖Dfw ((a0 S : ℝ) : ℂ) U κ (v.1 μ) y‖ ≤ α)
    (iX : ℕ) (hiX : ∀ x ∈ RetainedSmallField.fineSet S X, S.toDomSeq.sc x ≤ iX) :
    RetainedSmallField.FieldBounds S X i U β
      (2 * (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb *
        Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) ^ (n - iX - 1)))
      ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) := by
  have hblk := (step_field_i hG hPF hC hL hθ hr σ hσ U t v hv hanti hadm ht 𝔟 h𝔟l h𝔟s hlayer hBb0 hBb).2.2.2
  set η₀ := 20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb with hη₀d
  set ω := Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) with hωd
  have hω0 : 0 ≤ ω := (Real.exp_pos _).le
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ (S.L ^ S.mM : ℕ) := Nat.cast_nonneg _
    have : 0 ≤ 1 / 2 * (θ / 2) * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by positivity
    linarith)
  have hη₀ : 0 ≤ η₀ := by rw [hη₀d]; positivity
  have hηω : 0 ≤ η₀ * ω ^ (n - iX - 1) := mul_nonneg hη₀ (pow_nonneg hω0 _)
  refine RetainedSmallField.FieldBounds.of_yNorm_real hL9 hU hβ hβ1 hηω hα0 hα hN2
    (fun x hx => ⟨(hj x hx).1, (hj x hx).2⟩) (fun x hx => ?_) hAd hA1 hA2
  have hy := hblk (blkPt x)
  rw [sc_bcB] at hy
  have hsc := hj x hx
  -- `n − sc(x) − 1 ⩾ n − i_X − 1`, so `ω^{n−sc(x)−1} ⩽ ω^{n−i_X−1}`
  have hω' : ω ^ (n - S.toDomSeq.sc x - 1) ≤ ω ^ (n - iX - 1) :=
    pow_le_pow_of_le_one hω0 hω1 (by have := hiX x hx; omega)
  have hratio : 0 ≤ sp S.L S.k i / vectorBlockSpacing S x ∧ sp S.L S.k i / vectorBlockSpacing S x ≤ 1 := by
    rw [vectorBlockSpacing_eq_sp, RetainedSmallField.sp_ratio S.L S.k _ _ S.Lpos]
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact ⟨by positivity, (div_le_one (by positivity)).2 (pow_le_pow_right₀ hL1 hsc.1)⟩
  have hyn := yNorm_nonneg (Quad.move U v).U β ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
    (Quad.move U v) 𝔟).val - (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val)
    (blkPt x)
  calc sp S.L S.k i / vectorBlockSpacing S x * yNorm (Quad.move U v).U β
        ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
          (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) (blkPt x)
      ≤ 1 * (1 / 5 * η₀ * ω ^ (n - S.toDomSeq.sc x - 1)) := mul_le_mul hratio.2 hy hyn zero_le_one
    _ ≤ η₀ * ω ^ (n - iX - 1) / 5 := by
      have := mul_le_mul_of_nonneg_left hω' hη₀
      linarith only [this]

end WalkFamilies
end CoreLean
