module

public import CoreLean.SF2
public import CoreLean.SF4

@[expose] public section

/-! # The pointwise bounds of the field with parameters at a site with the decay `ω_M^{n−i_X−1}`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds", the action terms: "By
`eq:step-field-block` and `eq:scaled-norms`, `a_j‖𝓗‖_∞` and `a_j²‖∇_𝐔𝓗‖_∞` are at most
`h' ≔ L²η₀ω_M^{max{0, n − i_{X'} − 1}}` on `X'`." `fieldSites_decay` is this step at one site `x` of a scale between `i`
and `i_X`: the value and the gradient at `x` are bounded through the `y`-norm of the block of `x` (`site_le_yNorm`),
which is at most `(1/5)η₀ω_M^{n−sc(x)−1} ⩽ (1/5)η₀ω_M^{n−i_X−1}` (`eq:step-field-block`), with the ratio
`a_i/a_{sc(x)} ⩽ 1`. It asks no bound of the transports and no scale `sc(x) ⩾ 1` (the sites of `X'` may lie in the layer
`0` when `j = 1`); the Hölder part of `lem:step-field`(ii) is not used for the action terms.
* `fieldSites_decay`. -/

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

/-- **The pointwise bounds of the field with parameters at a site with the decay `ω_M^{n−i_X−1}`** (see the module
documentation). -/
theorem fieldSites_decay {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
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
    (hc1 : 0 ≤ S.toContSeq.c1 (1 / 2) (θ / 2)) {i : ℕ}
    (iX : ℕ) (x : Site (SequenceAverages.N0 S)) (hix : i ≤ S.toDomSeq.sc x) (hxX : S.toDomSeq.sc x ≤ iX) :
    sp S.L S.k i * ‖fun μ => ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) μ x‖ ≤
      (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb) *
        Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) ^ (n - iX - 1) / 5 ∧
    sp S.L S.k i ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) (Quad.move U v).U ι.1
        (((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
          (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) ι.2) x‖ ≤
      (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb) *
        Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) ^ (n - iX - 1) / 5 := by
  have hblk := (step_field_i hG hPF hC hL hθ hr σ hσ U t v hv hanti hadm ht 𝔟 h𝔟l h𝔟s hlayer hBb0 hBb).2.2.2
  set η₀ := 20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb with hη₀d
  set ω := Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) with hωd
  set H := (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
    (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val with hHd
  have hω0 : 0 ≤ ω := (Real.exp_pos _).le
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ (S.L ^ S.mM : ℕ) := Nat.cast_nonneg _
    have : 0 ≤ 1 / 2 * (θ / 2) * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by positivity
    linarith)
  have hη₀ : 0 ≤ η₀ := by rw [hη₀d]; positivity
  -- the `y`-norm of the block of `x`
  have hy := hblk (blkPt x)
  rw [sc_bcB] at hy
  have hω' : ω ^ (n - S.toDomSeq.sc x - 1) ≤ ω ^ (n - iX - 1) := pow_le_pow_of_le_one hω0 hω1 (by omega)
  have hY : yNorm (Quad.move U v).U β H (blkPt x) ≤ η₀ * ω ^ (n - iX - 1) / 5 := by
    have := mul_le_mul_of_nonneg_left hω' hη₀
    linarith only [hy, this]
  -- the ratio `a_i/a(x) ⩽ 1`
  have hLpos := S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast hLpos
  have hv := vectorBlockSpacing_pos S x
  have hr0 : 0 < sp S.L S.k i / vectorBlockSpacing S x := div_pos (Lattices.sp_pos (k := S.k) hLpos i) hv
  have hr1 : sp S.L S.k i / vectorBlockSpacing S x ≤ 1 := by
    rw [vectorBlockSpacing_eq_sp, RetainedSmallField.sp_ratio S.L S.k _ _ hLpos]
    exact (div_le_one (by positivity)).2 (pow_le_pow_right₀ hL1 hix)
  obtain ⟨h1, h2⟩ := site_le_yNorm (Quad.move U v).U β H x
  have hYn := yNorm_nonneg (Quad.move U v).U β H (blkPt x)
  have e : sp S.L S.k i = sp S.L S.k i / vectorBlockSpacing S x * vectorBlockSpacing S x := by
    rw [div_mul_cancel₀ _ hv.ne']
  constructor
  · calc sp S.L S.k i * ‖fun μ => H μ x‖ = sp S.L S.k i / vectorBlockSpacing S x *
          (vectorBlockSpacing S x * ‖fun μ => H μ x‖) := by rw [← mul_assoc, ← e]
      _ ≤ 1 * yNorm (Quad.move U v).U β H (blkPt x) := mul_le_mul hr1 h1 (by positivity) zero_le_one
      _ ≤ η₀ * ω ^ (n - iX - 1) / 5 := by rw [one_mul]; exact hY
  · calc sp S.L S.k i ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) (Quad.move U v).U ι.1 (H ι.2) x‖
        = (sp S.L S.k i / vectorBlockSpacing S x) ^ 2 *
          (vectorBlockSpacing S x ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) (Quad.move U v).U ι.1
            (H ι.2) x‖) := by
          rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ 1 * yNorm (Quad.move U v).U β H (blkPt x) :=
          mul_le_mul (pow_le_one₀ hr0.le hr1) h2 (by positivity) zero_le_one
      _ ≤ η₀ * ω ^ (n - iX - 1) / 5 := by rw [one_mul]; exact hY

end WalkFamilies
end CoreLean
