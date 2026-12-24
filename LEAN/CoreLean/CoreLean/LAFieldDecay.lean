module

public import CoreLean.ParamFinalG
public import CoreLean.SF2
public import CoreLean.SF4
public import CoreLean.BGA2
public import CoreLean.LAFieldBounds

@[expose] public section

/-! # The bounds of the field with parameters on a set

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "by Lemma `lem:step-field`(ii),
with `i = l − 1` and `S = □^{∼4}`, the field `𝓗` satisfies `eq:cube-field` for the cubes at scale `l − 1`".

`fieldBounds_of_PF`: by `prop:parameter-field`(v) at `𝔟' = 0` (`PFConclusions`), the `y`-norm of `ℋ_n(s; 𝔟) − ℋ_n(s; 0)`
at a block `y` is at most `C₁₉E Σ_{c : 𝔟(c) ≠ 0} e^{−(θ/2)d_B(c, y)}a_c‖𝔟(c)‖`; so a number `η` which bounds `5(a_i/a(x))`
times this sum at the blocks of the sites `x` of a set `X` (of scales at least `i`) bounds the field on `X` in the sense
of `eq:cube-field` (`FieldBounds.of_yNorm`). -/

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

/-- **The field with parameters on a set** (see the module documentation). -/
theorem fieldBounds_of_PF {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (t : σ → ℂ) (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂)
    (hL9 : 9 ≤ S.L) (hβ : 0 ≤ β) {X : Set Torus} {i : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hN : 4 * S.L ^ i < SequenceAverages.N0 S)
    (hj : ∀ x ∈ RetainedSmallField.fineSet S X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)), (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet S X ∧ b.plus ∈ RetainedSmallField.fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hdec : ∀ x ∈ RetainedSmallField.fineSet S X, sp S.L S.k i / vectorBlockSpacing S x *
      (C₁₉ * Real.exp (112 * κp) * ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
        Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) (blkPt x))) * c.val.ac * ‖𝔟 c‖) ≤ η / 5) :
    RetainedSmallField.FieldBounds S X i (Quad.move U v).U β η
      ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) := by
  obtain ⟨-, -, -, -, hdecay, -⟩ := hPF σ hσ U t v hv hskew hadm ht
  have h0 : ∀ c : retainedTripleSetRows (ZSigma hD m n Yc σ), (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) c ∈
      G.lieC := fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
      (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) ≤ c₁₂ := by
    have hn : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        show _ * ‖(0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) c‖ ≤ 0
        rw [Pi.zero_apply, norm_zero, mul_zero]
    have hc : 0 ≤ c₁₂ := by
      have := retainedTripleSetLayerNorm_nonneg (S := S) (ZSigma hD m n Yc σ) (fun _ => 1) (fun _ => zero_le_one) 𝔟
      exact (mul_nonneg (Real.exp_pos _).le this).trans h𝔟s
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc)
  refine RetainedSmallField.FieldBounds.of_yNorm hL9 hβ hη hN hj (fun x hx => ?_) hAd
  have hy := hdecay 𝔟 0 h𝔟 h0 h𝔟s h0s (blkPt x)
  simp only [Pi.zero_apply, sub_zero] at hy
  have hr : 0 ≤ sp S.L S.k i / vectorBlockSpacing S x :=
    div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos i).le (vectorBlockSpacing_pos S x).le
  exact (mul_le_mul_of_nonneg_left hy hr).trans (hdec x hx)

/-- **`eq:cube-field` for the field with parameters on a set of scales `m, …, m + 2`** (`lem:step-field`(i), (ii)): with
`η₀ = 20C₁₉c₁e^{112κ_p}B_𝔟` and `ω_M = e^{−(27/2)(θ/2)M}`, the field satisfies the bounds on `X` at the scale `m` with
`η_□ = η₀ω_M^{n−m−3}` once the sites of `X` lie in blocks of scales `m ≤ j ≤ m + 2`. -/
theorem fieldBounds_cube {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hC : 0 ≤ C₁₉) (hL : 2 ≤ S.L) (h27 : 27 ≤ S.R) (hθ : 0 < θ)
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
    (hj : ∀ x ∈ RetainedSmallField.fineSet S X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x ∧ S.toDomSeq.sc x ≤ i + 2)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet S X ∧ b.plus ∈ RetainedSmallField.fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖) :
    RetainedSmallField.FieldBounds S X i (Quad.move U v).U β
      ((20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb) *
        Real.exp (-(27 / 2 * (θ / 2) * (S.L ^ S.mM : ℕ))) ^ (n - i - 3))
      ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) := by
  have hblk := (step_field_i hG hPF hC hL h27 hθ hr σ hσ U t v hv hanti hadm ht 𝔟 h𝔟l h𝔟s hlayer hBb0 hBb).2.2.2
  set η₀ := 20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb with hη₀d
  set ω := Real.exp (-(27 / 2 * (θ / 2) * (S.L ^ S.mM : ℕ))) with hωd
  have hω0 : 0 ≤ ω := (Real.exp_pos _).le
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ (S.L ^ S.mM : ℕ) := Nat.cast_nonneg _
    have : 0 ≤ 27 / 2 * (θ / 2) * ((S.L ^ S.mM : ℕ) : ℝ) := by positivity
    linarith)
  have hη₀ : 0 ≤ η₀ := by rw [hη₀d]; positivity
  have hpow : 0 ≤ ω ^ (n - i - 3) := pow_nonneg hω0 _
  refine RetainedSmallField.FieldBounds.of_yNorm hL9 hβ (mul_nonneg hη₀ hpow) hN
    (fun x hx => ⟨(hj x hx).1, (hj x hx).2.1⟩) (fun x hx => ?_) hAd
  have hy := hblk (blkPt x)
  rw [sc_bcB] at hy
  have hsc := hj x hx
  have hω' : ω ^ (n - S.toDomSeq.sc x - 1) ≤ ω ^ (n - i - 3) := pow_le_pow_of_le_one hω0 hω1 (by omega)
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
    _ ≤ η₀ * ω ^ (n - i - 3) / 5 := by
      have := mul_le_mul_of_nonneg_left hω' hη₀
      linarith

end WalkFamilies
end CoreLean
