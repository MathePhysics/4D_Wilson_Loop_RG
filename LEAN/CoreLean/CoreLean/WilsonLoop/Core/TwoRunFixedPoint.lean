module

public import CoreLean.RetainedTripleFixedPointStatement
import CoreLean.ParamCanonical2
import CoreLean.ParamFieldA
import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The residual and the shifted source of two parameter fields

## Main statements

* `parameterResidual_eq` separates the operator defects from the transported gradient.
* `fixedPoint_sub_source` identifies a trial point for a perturbed contraction.
* `RetainedTripleFixedPointsForAtD.response_le_of_residual` uses the uniqueness and
  derivative clauses of the retained triple on the closed source ball.

## Implementation notes

The field norm controlling contraction and the weighted response norm need not agree.
The derivative estimate is integrated after reconstructing the solution, with zero
variation in the layer data.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`.
* Core `def:operator-triple`, `eq:triple-map`, `prop:triple-fixed-points`(ii),(iv),
  `eq:triple-solution-decay`.
-/

public section

open Metric Set

namespace CoreLean.WilsonLoop

/-- Supplement `eq:parameter-residual` in the proof of `prop:two-run-parameter-fields`.
The common layer datum is `𝔟 : 𝔹`. For each run X (B or A), `FX` is the field space,
`TX` the space of source triples `(K, ψ, p)` and `VX` the space of source 1-forms.
The map `fX` sends a triple to `D* K + D ψ + p`, and `pX` inserts a 1-form in the
last component (`hfB`, `hfA`). The maps `H₀X`, `GX`, `ΔX` and `NX` are the lift
`H₀ˣ(s)`, Green operator `G̃ˣ(s)`, quadratic operator `Δ⁽²⁾ˣ` and gradient `𝖭ˣ`.

`Q₁` averages fields, `P` is the transport `Π` on triples and `Lt` is `𝓛ᵀ`.
Their compatibility on the last component is `hPp` (`lem:two-run-parameter-operators`).
The current triple `𝔰` represents `𝐉ᴮ` and `P 𝔰` represents `𝐉ᴬ`. The field `A'B` is
`A'_B = 𝒜ᴮ + 𝔄ᴮ`, where `𝔄ᴮ = H₀B 𝔟`. The hypothesis `hB` is the fixed-point equation
of run B rewritten as `A'_B = 𝔄ᴮ − 𝔣ᴮ + G̃ᴮ Δ⁽²⁾ᴮ 𝔄ᴮ − G̃ᴮ 𝖭ᴮ(A'_B)`.
Here `𝔣ᴮ = GB (fB 𝔰)`. With `eT = e_T(A'B)` the shifted field is
`A'' = Q₁ A'B + eT` (`eq:shifted-argument`).
The triples `𝔰N` and `𝔰N'` represent the gradients at `A'B` and `A''` by `hNB` and `hNA`
(`eq:gradient-representation`). The left side is the residual
`R = (A'' − 𝔄ᴬ) − Φᴬ(A'' − 𝔄ᴬ)`, where `𝔄ᴬ = H₀A 𝔟`. -/
theorem parameterResidual_eq {𝔹 FB FA TB TA VB VA : Type*}
    [AddCommGroup 𝔹] [Module ℂ 𝔹] [AddCommGroup FB] [Module ℂ FB] [AddCommGroup FA] [Module ℂ FA]
    [AddCommGroup TB] [Module ℂ TB] [AddCommGroup TA] [Module ℂ TA]
    [AddCommGroup VB] [Module ℂ VB] [AddCommGroup VA] [Module ℂ VA]
    (Q₁ : FB →ₗ[ℂ] FA) (P : TB →ₗ[ℂ] TA) (fB : TB →ₗ[ℂ] VB) (fA : TA →ₗ[ℂ] VA)
    (GB : VB →ₗ[ℂ] FB) (GA : VA →ₗ[ℂ] FA) (H₀B : 𝔹 →ₗ[ℂ] FB) (H₀A : 𝔹 →ₗ[ℂ] FA)
    (ΔB : FB →ₗ[ℂ] VB) (ΔA : FA →ₗ[ℂ] VA) (pB : VB →ₗ[ℂ] TB) (pA : VA →ₗ[ℂ] TA)
    (Lt : VB →ₗ[ℂ] VA) (hPp : P ∘ₗ pB = pA ∘ₗ Lt) (hfA : fA ∘ₗ pA = .id) (hfB : fB ∘ₗ pB = .id)
    (NB : FB → VB) (NA : FA → VA) (𝔟 : 𝔹) (𝔰 𝔰N : TB) (𝔰N' : TA) (A'B : FB) (eT : FA)
    (hB : A'B = H₀B 𝔟 - GB (fB 𝔰) + GB (ΔB (H₀B 𝔟)) - GB (NB A'B))
    (hNB : NB A'B = fB 𝔰N) (hNA : NA (Q₁ A'B + eT) = fA 𝔰N') :
    (Q₁ A'B + eT - H₀A 𝔟) - (-GA (fA (P 𝔰)) + GA (ΔA (H₀A 𝔟)) - GA (NA (Q₁ A'B + eT))) =
      (Q₁ (H₀B 𝔟) - H₀A 𝔟) + eT - (Q₁ (GB (fB 𝔰)) - GA (fA (P 𝔰))) +
        (Q₁ (GB (fB (pB (ΔB (H₀B 𝔟))))) - GA (fA (P (pB (ΔB (H₀B 𝔟)))))) +
        GA (Lt (ΔB (H₀B 𝔟)) - ΔA (H₀A 𝔟)) - (Q₁ (GB (fB 𝔰N)) - GA (fA (P 𝔰N))) -
        GA (fA (P 𝔰N - 𝔰N')) := by
  have hP (v : VB) : P (pB v) = pA (Lt v) := LinearMap.congr_fun hPp v
  have hA (v : VA) : fA (pA v) = v := LinearMap.congr_fun hfA v
  have hB' (v : VB) : fB (pB v) = v := LinearMap.congr_fun hfB v
  rw [hNA, hB, hNB, hP, hA, hB']
  simp only [map_add, map_sub]
  abel

/-- Supplement `prop:two-run-parameter-fields`, the fixed point of run A. Contraction on
the invariant set `S` identifies `y` with `x (f - R)`. The second conclusion restates
the assumed endpoint estimate `hlip` using this identity and `‖(f - R) - f‖ = ‖R‖`. -/
theorem fixedPoint_sub_source {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
    {S : Set X} {Φ : E → S → S} {x : E → S} {f R : E} {y : S} {K : NNReal} {C : ℝ}
    (hc : ContractingWith K (Φ (f - R))) (hx : Φ (f - R) (x (f - R)) = x (f - R))
    (hlip : ‖(x (f - R) : X) - x f‖ ≤ C * ‖(f - R) - f‖) (hy : Φ (f - R) y = y) :
    y = x (f - R) ∧ ‖(y : X) - x f‖ ≤ C * ‖R‖ := by
  have he : y = x (f - R) := hc.fixedPoint_unique' hy hx
  exact ⟨he, by simpa [he, sub_right_comm f R f] using hlip⟩

end CoreLean.WilsonLoop

namespace CoreLean.WalkLocal

open AffineMap Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
  {E Row : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype Row]
  {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} {q₀ : E}
  {V : E → Config N (SequenceAverages.N0 S)}

local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Space" => retainedTripleFineSpace (S := S) hG Z

variable {H H₀ : E → (Row → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] retainedTripleFineSpace hG Z}
  {green : E → Module.End ℂ (retainedTripleFineSpace hG Z)}
  {C : E → Form1 N (SequenceAverages.N0 S) → Row → Matrix (Fin N) (Fin N) ℂ}
  {quad : E → Form1 N (SequenceAverages.N0 S) → retainedTripleFineSpace hG Z}
  {grad : E → (Form1 N (SequenceAverages.N0 S) → Row → Matrix (Fin N) (Fin N) ℂ) →
    retainedTripleFineSpace hG Z → retainedTripleFineSpace hG Z}
  {nb : (Bp S → ℝ) → (Row → Matrix (Fin N) (Fin N) ℂ) → ℝ}
  {ns : (Bp S → ℝ) → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S) → ℝ}
  {sourceOK : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S) → Prop}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → Row → Matrix (Fin N) (Fin N) ℂ}
  {w : Bp S → ℝ} {ν : Row → Matrix (Fin N) (Fin N) ℂ}

local notation "n₀" => landauFieldNorm (S := S) (V q₀) (fun _ ↦ 1)
local notation "nβ" => retainedTripleResponseNorm (S := S) (V q₀) w β
local notation "liftν" => H₀ q₀ ν
local notation "D₀" => fun A : Forms ↦ D (q₀, retainedTripleCompress (S := S) hG Z A)
local notation "Rows" => Row → Matrix (Fin N) (Fin N) ℂ

/-- The source segment stays in the closed ball of Core `prop:triple-fixed-points`(ii). -/
private theorem landauFieldNorm_lineMap_le {U : Config N (SequenceAverages.N0 S)}
    {f g : Space} {a t : ℝ} (hf : landauFieldNorm U (fun _ ↦ 1) f.val ≤ a)
    (hg : landauFieldNorm U (fun _ ↦ 1) g.val ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) :
    landauFieldNorm U (fun _ ↦ 1) (lineMap f g t).val ≤ a := by
  rw [lineMap_apply_module, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, ← Complex.coe_smul, ← Complex.coe_smul]
  refine (landauFieldNorm_add_le _ _ (fun _ ↦ zero_le_one) _ _).trans ?_
  refine (add_le_add (landauFieldNorm_smul_le _ _ _ _)
    (landauFieldNorm_smul_le _ _ _ _)).trans ?_
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.2 ht.2))
    (mul_le_mul_of_nonneg_left hg ht.1)).trans_eq (by ring)

/-- Supplement `prop:two-run-parameter-fields`, the fixed point of run A, in the common
conclusion of Core `prop:triple-fixed-points` and `prop:triple-set`. For fixed layer data
`ν`, a trial point with residual `R` is the fixed point for source `f - R`. Its reconstructed
field differs from that for `f` by at most `C₇` times the weighted response norm of `R`.
Here `Φ` is the triple map and `T y` includes adding the lift before reconstruction. -/
theorem RetainedTripleFixedPointsForAtD.response_le_of_residual
    (hfp : RetainedTripleFixedPointsForAtD hG Z q₀ V H H₀ green C quad grad nb ns sourceOK
      β B θ γ c₄ κ κ' a₅ C₇ D)
    (hw : landauWeightOfRate (θ / 2) w) (hzero : nb w 0 = 0)
    (hν : ∀ c, ν c ∈ G.lieC) (hb : B * nb (fun _ ↦ 1) ν ≤ a₅) (hlift : n₀ (liftν).val ≤ a₅)
    {Φ : Space → Space → Space} {T : Space → Space}
    (hΦ : ∀ f y, Φ f y = -f + green q₀ (quad q₀ (liftν).val) -
      green q₀ (grad q₀ D₀ (y + liftν)))
    (hT : ∀ y, T y = y + liftν - H q₀ (D₀ (y + liftν).val)) :
    ∃ x : Space → Space, (∀ f : Space, n₀ f.val ≤ a₅ / 4 →
      n₀ (x f).val ≤ a₅ ∧ Φ f (x f) = x f) ∧
      ∀ f R y : Space, n₀ f.val ≤ a₅ / 4 → n₀ (f - R).val ≤ a₅ / 4 → n₀ y.val ≤ a₅ →
        y - Φ f y = R → y = x (f - R) ∧ nβ (T y - T (x f)).val ≤ C₇ * nβ R.val := by
  obtain ⟨-, -, -, F, hF, -, hsol⟩ := hfp
  let x : Space → Space := fun f ↦ F (q₀, liftν, f)
  refine ⟨x, fun f hf ↦ ?_, fun f R y hf hR hy hres ↦ ?_⟩
  · obtain ⟨-, -, hmem, hfix, -⟩ := hF liftν f hlift hf
    exact ⟨hmem, (hΦ _ _).trans hfix⟩
  -- The source enters Φ with a minus sign.
  have he : y = x (f - R) := by
    obtain ⟨-, -, -, -, huniq, -⟩ := hF liftν (f - R) hlift hR
    apply huniq y hy
    rw [hΦ] at hres
    change -(f - R) + green q₀ (quad q₀ (liftν).val) - green q₀ (grad q₀ D₀ (y + liftν)) = y
    rw [← hres]
    abel
  refine ⟨he, ?_⟩
  -- Follow the reconstructed field along the source segment.
  let sol : (Rows) × Space → Space := fun z ↦
    F (q₀, H₀ q₀ z.1, z.2) + H₀ q₀ z.1 -
      H q₀ (D₀ (F (q₀, H₀ q₀ z.1, z.2) + H₀ q₀ z.1).val)
  let φ : ℝ → Space := lineMap f (f - R)
  have hφ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : n₀ (φ t).val ≤ a₅ / 4 :=
    landauFieldNorm_lineMap_le hf hR ht
  let d (t : ℝ) := fderiv ℂ sol (ν, φ t) (0, -R)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ sol (ν, φ t)) (d t) t := by
    have ha : AnalyticAt ℂ sol (ν, φ t) :=
      (hsol ν _ hν hb (hφ t ht)).1.comp (analyticAt_const.prod analyticAt_id)
    have ht' : HasDerivAt φ (-R) t := hasDerivAt_lineMap.congr_deriv (by abel)
    exact (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      ((hasDerivAt_const t ν).prodMk ht')
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : nβ (d t).val ≤ C₇ * nβ R.val := by
    have hL : ∀ c, (0 : Rows) c ∈ G.lieC := fun c ↦
      (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
    have h := (hsol ν _ hν hb (hφ t ht)).2.2 w hw 0 (-R) hL
    change nβ (d t).val ≤ C₇ * (nb w 0 + nβ (-R).val) at h
    rwa [hzero, zero_add, Submodule.coe_neg, retainedTripleResponseNorm_neg] at h
  -- Apply the mean value estimate in the response norm.
  have hnonneg : 0 ≤ C₇ * nβ R.val :=
    (landauFieldNorm_nonneg _ w (fun i ↦ (hw.1 i).le) _).trans
      ((retainedTripleResponseNorm_field_le _ w hw.1 β _).trans
        (hbound 0 (left_mem_Icc.2 zero_le_one)))
  have hmv := WalkFamilies.sublinear_image_sub_le (fun A : Space ↦ nβ A.val)
    (fun c hc A ↦ by
      rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul]
      exact retainedTripleResponseNorm_real_smul _ w β hc _)
    (fun A A' ↦ retainedTripleResponseNorm_add_le _ w hw.1 β A.val A'.val)
    hd hnonneg (fun t ht ↦ hbound t (Ioo_subset_Icc_self ht))
  rw [he, hT, hT]
  simpa only [φ, lineMap_apply_one, lineMap_apply_zero] using hmv

end CoreLean.WalkLocal
