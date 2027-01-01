module

public import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
public import CoreLean.WilsonLoop.Core.TwoRunMovedField
public import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
import CoreLean.WilsonLoop.Core.SourceNormSite
import CoreLean.WilsonLoop.Core.TrivialCoordinates
import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The data of the gradient of run A

For a small form `A'` of run B with values in `𝔤`, at real parameters, the data which enter the
gradient of run A at the shifted argument `A''` are small in `Y(σ)`.  The field `T^A(A'')` is the
moved field of `T^B(A')`, and `A''` differs from it by `H^A(s)ν`, which is small with its curl.

## Main statements

* `TwoRunStep.IsParameter.spacing_sq_mul_norm_curl_H_le`: the curl of `H^A(s)η`.
* `TwoRunStep.IsSmallMovedField.curv_moved_le`: the curvature of `e^{ia₀Y(X)}Ũ`.
* `TwoRunStep.IsSmallMovedField.isSmallArgumentAt`: the data of run A from the bounds of the moved
  field, of `A''`, of `H^A(s)ν` and of the sources.
* `TwoRunStep.exists_isSmallArgumentAt_A`: the data of the gradient of run A are small.

## References

* Supplement `prop:two-run-gradients`, `lem:two-run-linearising`, `lem:moved-average`,
  `eq:shifted-argument`.
* Core `def:operator-triple`, `eq:divergence-source-norm`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths RetainedSmallField RelativeAverage
open SequenceOperators (bondsOf)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The curl of `H^A(s)η`** (Core `def:operator-triple`, (T1), at the exponent `β`): for data `η`
with values in `𝔤ᶜ`, `a_n²‖D_Ũ H^A(s)η‖ ≤ 2 B_s ‖η‖_{∞,(-1)}`. -/
theorem IsParameter.spacing_sq_mul_norm_curl_H_le (hs : T.IsParameter Yc σ s)
    {η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat} (hη : ∀ c, η c ∈ G.lieC)
    (μ μ' : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    T.spacing ^ 2 * ‖D1 (aC T.A) T.quadA.U ((T.opsA Yc σ s).H η).val μ μ' x‖ ≤
      2 * (ν.Bs * retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η) := by
  have h (i j) : T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U j (((T.opsA Yc σ s).H η).val i) x‖ ≤
      ν.Bs * retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η :=
    (le_add_of_nonneg_left (mul_nonneg T.spacing_pos.le (norm_nonneg _))).trans
      ((T.sample_le_normA _ i j x x).trans ((T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.lift _
        (retainedLinearisingWeight_one _ ν.θ_pos.le) _ hη).1)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  linarith [h μ' μ, h μ μ']

/-- **The curvature of `e^{ia₀Y(X)}Ũ` in `Y(σ)`** (Supplement `lem:moved-curvature`), from the
bounds of the moved field. -/
theorem IsSmallMovedField.curv_moved_le {X : Form1 N (SequenceAverages.N0 T.shift.fine)} {e : ℝ}
    (h : T.IsSmallMovedField Yc σ X e) {μ μ' : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hx : PlaqIn (T.sitesA Yc σ) μ μ' x) :
    T.spacing ^ 2 * ‖curv (aC T.A) hG (expMul (aC T.A) (firstMovedField (h := hS T.A) (m := T.A.mT)
      (k := T.A.k) T.quadB.U (a0 T.shift.fine) X) T.quadA.U) μ μ' x‖ ≤ Real.sqrt N * e :=
  sq_mul_norm_curv_le_of_plaqBoundHS hG (a0_pos T.A) T.spacing_pos
    (fun μ x hx ↦ expMul_apply_mem_carrier (a0 T.A) (h.field_mem μ x hx) (h.config_mem μ x hx))
    h.plaq_moved_le hx

/-- **The data of run A from the bounds of the moved field** (Supplement `prop:two-run-gradients`):
the data of run A at `A''` are at most `e` in `Y(σ)` if `e` bounds the moved field `Y(T^B(A'))`, the
form `A''`, the sum of the curls of the moved field and of `H^A(s)ν`, and the sources near `Z(σ)`.
The bounds of `ν` and `A''` and the identity `T^A(A'') = Y(T^B(A'))` are hypotheses; they are proved
for small `A'` in `exists_hasShiftedBounds` and `exists_linearise_unshift_shiftedArgument`
(`lem:two-run-linearising`). -/
theorem IsSmallMovedField.isSmallArgumentAt {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}
    {C e₁ e : ℝ} (hY : T.IsSmallMovedField Yc σ (T.famB.unshift Yc σ s T.quadB A') e₁)
    (hs : T.IsParameter Yc σ s) (h : T.HasShiftedBounds Yc σ s A' C) (hC : 0 ≤ C)
    (heq : T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
      firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
        (T.famB.unshift Yc σ s T.quadB A'))
    (he₁ : e₁ ≤ e) (he₂ : Real.sqrt N * e₁ ≤ e)
    (he₃ : C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ e)
    (he₄ : e₁ + 2 * (|ν.Bs| *
      (C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ^ 2)) ≤ e)
    (he₅ : retainedTripleSetSourceNorm (S := T.A) (retainedTripleSetEnlargement (S := T.A)
      (T.zA Yc σ)) T.quadA.U (fun _ ↦ 1) ν.β (T.quadA.K, T.quadA.ψ, T.quadA.p) ≤ e) :
    T.famA.IsSmallArgumentAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A') T.spacing e := by
  obtain ⟨X₀, hX₀, hX₀A, hX₀n⟩ := T.exists_mem_lieC_eqOn_bondsOf Yc σ h.argument_mem
    (mul_nonneg hC (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _)) h.norm_argument_le
  have hsite {x : Site (SequenceAverages.N0 T.A)}
      (hx : T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ)) :=
    WalkLocal.norm_le_sourceNorm (β := ν.β) T.vectorBlockSpacing_A _ T.quadA.U T.quadA.K T.quadA.ψ
      T.quadA.p hx
  refine
    { config_mem := hY.config_mem
      exists_argument := ⟨X₀, hX₀, hX₀n.trans he₃, hX₀A⟩
      unshift_mem := fun μ x hx ↦ heq ▸ hY.field_mem μ x hx
      unshift_le := fun μ x hx ↦ heq ▸ (hY.field_le μ x hx).trans he₁
      plaq_le := hY.plaq_le.mono subset_rfl (mul_le_mul_of_nonneg_right he₁ (sq_nonneg _))
      curv_moved_le := fun μ μ' x hx ↦ ?_
      curl_le := fun μ μ' x hx ↦ ?_
      tensor_le := fun μ μ' x hx ↦ ((hsite hx).1 μ μ').trans he₅
      scalar_le := fun x hx ↦ (hsite hx).2.1.trans he₅
      form_le := fun μ x hx ↦ ((hsite hx).2.2 μ).trans he₅ }
  · rw [ParameterFamilies.movedConfig, heq]
    exact (hY.curv_moved_le hx).trans he₂
  · have hν₀ := retainedTripleSetLayerNorm_nonneg (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (T.shiftedLinearise Yc σ s A')
    have h₁ := mul_le_mul (le_abs_self ν.Bs) h.norm_linearise_le hν₀ (abs_nonneg _)
    have h₂ := hs.spacing_sq_mul_norm_curl_H_le h.linearise_mem μ μ' x
    rw [shiftedArgument_eq_add_H, D1_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
    linarith [hY.curl_le μ μ' x hx]

variable (hG ν) in
/-- **The data of the gradient of run A are small** (Supplement `prop:two-run-gradients`): for
`α + γ ≤ c`, at real parameters, and for a form `A'` of run B with values in `𝔤` and `‖A'‖^B ≤ c`,
the data of run A at the shifted argument `A''` are at most `C (α + γ + ‖A'‖^B)` in `Y(σ)`, in units
of `a_n`. -/
theorem exists_isSmallArgumentAt_A (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c → T.famA.IsSmallArgumentAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A')
          T.spacing (C * (T.α + T.γ + T.normB A')) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_isSmallMovedField hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_hasShiftedBounds hG hGc hν
  obtain ⟨c₄, hc₄, H₄⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  obtain ⟨c₅, hc₅, C₅, hC₅, H₅⟩ := exists_sourceNorm_sourceMap_le hG ν
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ (c₂ / 3)) (min (min c₃ c₄) (min c₅ (min 1 (averageThreshold G hGc ν.L)))),
    by positivity,
    2 * C₂ + 2 * (Real.sqrt N * C₂) + C₃ + 2 * (|ν.Bs| * C₃) + C₅, by positivity,
    fun T hT Yc σ s hs him A' hA' hle ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, ⟨-, hT₄⟩, hT₅, -, hT₆⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, -, hle₆, -⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hu := T.landauValueNorm_le_normB A'
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hA'c (μ x) : A' μ x ∈ G.lieC := G.lie_subset_lieC (hA' μ x)
  obtain ⟨hmem, hn⟩ := H₁ T (by linarith) Yc σ s hs him A' hA' hle₁
  have hsrc := (H₅ T hT₅ (T.quadB.K, T.quadB.ψ, T.quadB.p) Yc σ s hs).trans
    (mul_le_mul_of_nonneg_left hs.sourceNorm_region_le hC₅)
  set H := T.famB.unshift Yc σ s T.quadB A'
  set u := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A'
  set δ := T.α + T.γ + T.normB A' with hδ'
  have huδ : u ≤ δ := by linarith
  have hδ : 0 ≤ δ := hu₀.trans huδ
  have hN : 0 ≤ Real.sqrt N * C₂ * δ := by positivity
  have hB : 0 ≤ |ν.Bs| * C₃ * δ := by positivity
  have p₂ : 0 ≤ C₂ * δ := by positivity
  have p₃ : 0 ≤ C₃ * δ := by positivity
  have p₅ : 0 ≤ C₅ * δ := by positivity
  -- each datum is at most its own part of `C δ`
  have q₁ : C₂ * (T.α + T.normB H) ≤ 2 * (C₂ * δ) := by
    have := mul_le_mul_of_nonneg_left (by linarith : T.α + T.normB H ≤ 2 * δ) hC₂
    linarith
  have q₂ := mul_le_mul_of_nonneg_left q₁ (Real.sqrt_nonneg N)
  have q₃ := mul_le_mul_of_nonneg_left huδ hC₃
  have q₄ : |ν.Bs| * (C₃ * u ^ 2) ≤ |ν.Bs| * C₃ * δ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ huδ) (by positivity)
    rw [sq]
    exact mul_le_of_le_one_left hu₀ (hu.trans hle₆)
  have q₅ := mul_le_mul_of_nonneg_left (by linarith : T.γ ≤ δ) hC₅
  exact (H₂ T Yc σ s hs H hmem (by linarith)).isSmallArgumentAt hs
    (H₃ T (T.hasSmallPlaquettes_of_α_le (by linarith)) Yc σ s hs A' hA'c (hu.trans hle₃)) hC₃
    (H₄ T (T.hasSmallPlaquettes_of_α_le (by linarith)) Yc σ s hs A' hA'c (hu.trans hle₄)).2
    (by linarith) (by linarith) (by linarith) (by linarith) (hsrc.trans (by linarith))

end CoreLean.WilsonLoop.TwoRunStep
