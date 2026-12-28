module

public import CoreLean.SF2
public import CoreLean.LAFieldBounds

@[expose] public section

/-! # The uniform bounds of the field with parameters on a set

BALABAN_CORE.tex, proof of `prop:localised-action`, "(i)": "The step on the constituents of the third kind applies to
this cube with `η₀` in the place of `η_□'`". `fieldBounds_uniform`: `fieldBounds_cube` without the factor `ω_M^{n−i−3}`,
for a set `X` whose sites lie in blocks of scales at least `i` (and at least `1`), with no upper bound on the scales:
`ω_M ⩽ 1`. This is the form used for the constituents of the first kind (`X` the domain of a term treated directly,
`i = j`) and for the holomorphy of all constituents.
* `fieldBounds_uniform`. -/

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

/-- **The uniform bounds of the field with parameters** (see the module documentation). -/
theorem fieldBounds_uniform {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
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
    (hN : 4 * S.L ^ i < SequenceAverages.N0 S)
    (hj : ∀ x ∈ RetainedSmallField.fineSet S X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet S X ∧ b.plus ∈ RetainedSmallField.fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖) :
    RetainedSmallField.FieldBounds S X i (Quad.move U v).U β
      (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb)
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
  refine RetainedSmallField.FieldBounds.of_yNorm hL9 hβ hη₀ hN
    (fun x hx => ⟨(hj x hx).1, (hj x hx).2⟩) (fun x hx => ?_) hAd
  have hy := hblk (blkPt x)
  rw [sc_bcB] at hy
  have hsc := hj x hx
  have hω' : ω ^ (n - S.toDomSeq.sc x - 1) ≤ 1 := pow_le_one₀ hω0 hω1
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
    _ ≤ η₀ / 5 := by
      have := mul_le_mul_of_nonneg_left hω' hη₀
      rw [mul_one] at this
      linarith

end WalkFamilies
end CoreLean
