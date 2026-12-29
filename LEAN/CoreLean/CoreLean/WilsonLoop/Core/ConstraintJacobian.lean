module

public import CoreLean.WilsonLoop.Core.GaugeFixedParametrisation
public import CoreLean.WilsonLoop.Core.OneLoopFactorComparison
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.GramDeterminant

/-!
# The Jacobian of a solved constraint against the one-loop factor

Supplement `S-prop:current-terms`, step (b) of its proof, in the general setting
`S-eq:linear-setting`.  The source computes the normalisation of the form of a step at the
current `0` in the *plain* setting of §2.1 of the Supplement: the constraint `M = L Q^{pl}` of the
step, the restriction `P'` to the coarse sites, whose residual gauge directions are the axial ones,
and the parametrisation `𝒫` of `ker M` by the star bonds, a graph over the star bonds which solves
the constraint for the central bonds through the maps `L q_c` (Core `def:unit-average`(iii)).  The
one-loop factor of the step is that of the *relative* setting `(D, h, Q, P, D̄)` of
`S-sec:symbols`, whose average `Q` differs from `M` by coarse gauge directions (`S-sec:symbols`,
(ii)).  This file puts the three facts together:

* the graph Jacobian, `det(M Mᵀ) = det(M k)² det(𝒫ᵀ 𝒫)` for the inclusion `k` of the solved
  coordinates (`LinearMap.det_comp_adjoint_eq_mul_det_adjoint_comp_self`), with the one-loop
  factor from the gauge-fixed parametrisation
  (`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`):
  `log det((M k)(M k)ᵀ) + log det Γ + 2 log Z[h](M) = log det((A D_0)ᵀ (A D_0))`
  (`IsLinearGaugeSetting.log_det_add_log_det_add_two_mul_log_oneLoopFactor`);
* a gauge fixing of constant norm, `|A D ω| = a |ω|` on the residual gauge parameters, has the
  Faddeev–Popov operator `a²` (`faddeevPopovOperator_eq_smul_one_of_norm_eq_mul`): "the axial slice
  has the Faddeev–Popov determinant one", up to the constant `a`;
* the one-loop factors of the two settings differ by the normalisations of their coarse gauge
  actions (`IsLinearGaugeSetting.log_oneLoopFactor_sub_log_oneLoopFactor`).

The result (`IsLinearGaugeSetting.two_mul_log_abs_det_add_log_det_add_two_mul_log_oneLoopFactor`)
is that `2 log |det ℓ| + log det Γ + 2 log Z[h]` is a constant fixed by the dimensions and by the
normalisations, for the map `ℓ` of the solved coordinates (`L q`) and the operator `Γ` of the form
in the parameters: the open step (b) of the Supplement, "the integral … which carries the same
Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a constant", in the linear algebra.

## Main statements

All in the namespace `CoreLean.WilsonLoop`.

* `faddeevPopovOperator_eq_smul_one_of_norm_eq_mul`, `det_faddeevPopovOperator_of_norm_eq_mul`:
  the Faddeev–Popov operator of a gauge fixing of constant norm.
* `IsLinearGaugeSetting.log_det_add_log_det_add_two_mul_log_oneLoopFactor`: the graph Jacobian
  against the one-loop factor.
* `IsLinearGaugeSetting.two_mul_log_abs_det_add_log_det_add_two_mul_log_oneLoopFactor`: the same
  through a plain setting, as an explicit constant.
* `IsLinearGaugeSetting.det_pos_of_isGaugeFixedParametrisation`,
  `IsLinearGaugeSetting.det_comp_comp_adjoint_pos`: the determinants which the identities take
  logarithms of are positive.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:linear-setting`, `S-sec:symbols` (ii),
  `S-cor:one-step`.
* Core `def:unit-average`(iii), `eq:unit-gauge-fixing`, `prop:relative-average`(iii), (iv).
-/

@[expose] public section

open Function LinearMap Module Submodule

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Z Ybar S V F : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### The Faddeev–Popov operator of a gauge fixing of constant norm -/

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Ybar] in
/-- **The Faddeev–Popov operator of a gauge fixing of constant norm** (Supplement
`S-prop:current-terms`(b): "the axial slice has the Faddeev–Popov determinant one", up to a
constant): if `‖A (D ω)‖ = a ‖ω‖` for the residual gauge parameters `ω ∈ ker P`, then
`(A D_0)ᵀ (A D_0) = a² · 1` (`LinearMap.adjoint_comp_self_eq_of_norm_eq`). -/
theorem faddeevPopovOperator_eq_smul_one_of_norm_eq_mul (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar)
    {A : X →ₗ[ℝ] V} {a : ℝ} (h : ∀ ω ∈ ker P, ‖A (D ω)‖ = a * ‖ω‖) :
    faddeevPopovOperator D P A = a ^ 2 • 1 := by
  have hT (ω : ker P) :
      ‖(A ∘ₗ residualGauge D P) ω‖ = ‖(|a| • LinearMap.id : ker P →ₗ[ℝ] ker P) ω‖ := by
    have h0 := h ω ω.2
    have ha : 0 ≤ a * ‖(ω : Y)‖ := h0 ▸ norm_nonneg _
    rw [LinearMap.comp_apply, residualGauge_apply, h0, LinearMap.smul_apply, id_apply, norm_smul,
      Real.norm_eq_abs, abs_abs, ← abs_of_nonneg ha, abs_mul, abs_norm, Submodule.norm_coe]
  rw [faddeevPopovOperator, adjoint_comp_self_eq_of_norm_eq hT]
  ext ω
  simp [smul_smul, ← sq, sq_abs]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Ybar] in
/-- **The Faddeev–Popov determinant of a gauge fixing of constant norm**: `a^{2 dim Y_0}`
(`faddeevPopovOperator_eq_smul_one_of_norm_eq_mul`). -/
theorem det_faddeevPopovOperator_of_norm_eq_mul (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar)
    {A : X →ₗ[ℝ] V} {a : ℝ} (h : ∀ ω ∈ ker P, ‖A (D ω)‖ = a * ‖ω‖) :
    LinearMap.det (faddeevPopovOperator D P A) = (a ^ 2) ^ finrank ℝ (ker P) := by
  rw [faddeevPopovOperator_eq_smul_one_of_norm_eq_mul D P h, det_smul, map_one, mul_one]

/-! ### The Jacobian of a graph parametrisation against the one-loop factor -/

namespace IsLinearGaugeSetting

variable {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z} {C : S →ₗ[ℝ] X} {A : X →ₗ[ℝ] V} {Γ : S →ₗ[ℝ] S}
  {ι : S →ₗ[ℝ] X} {k : F →ₗ[ℝ] X}

omit [FiniteDimensional ℝ Z] in
/-- **The operator of a gauge-fixed parametrisation has positive determinant**: by
`det_mul_det_of_isGaugeFixedParametrisation`, `det Γ · det(D_0ᵀ D_0)` is a product of positive
determinants. -/
theorem det_pos_of_isGaugeFixedParametrisation (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hC : IsGaugeFixedParametrisation D h Q P C A Γ) : 0 < LinearMap.det Γ := by
  -- the three positive factors, which `positivity` below finds among the hypotheses
  have hc := det_adjoint_comp_self_pos hC.injective_C
  have hf := det_adjoint_comp_self_pos hC.bijective_comp_residualGauge.1
  have hw := hS.det_compress_ker_inf_orthogonal_pos
  exact (pos_iff_pos_of_mul_pos (hS.det_mul_det_of_isGaugeFixedParametrisation hC ▸
    by positivity)).2 hS.det_compress_adjoint_comp_self_ker_pos

-- TODO(api): the hypotheses `ι†ι = 1`, `k†k = 1`, `ιι† + kk† = 1` (and the graph condition
-- `ι†C = 1`), written out here, in `GramDeterminant` and in `HasBlochPlainParametrisation`, say
-- that `(ι, k)` is an orthogonal splitting of `X`; package them as one linear isometry
-- `WithLp 2 (S × F) ≃ₗᵢ[ℝ] X` (or a predicate `IsOrthogonalSplitting ι k`) and state the Gram
-- Jacobian lemmas on it.
/-- **The solved block of a graph parametrisation is invertible**: for a gauge-fixed
parametrisation `C` of `ker Q` which is a graph over the first factor of an orthogonal splitting
`X = ι(S) ⊕ k(F)`, `dim F = dim Z`, `det((Q k)(Q k)ᵀ) > 0`, since
`det(Q Qᵀ) = det((Q k)(Q k)ᵀ) det(Cᵀ C)` (`LinearMap.det_comp_adjoint_eq_mul_det_adjoint_comp_self`)
with `Q` onto and `C` injective. -/
theorem det_comp_comp_adjoint_pos (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hC : IsGaugeFixedParametrisation D h Q P C A Γ) (hι : ι.adjoint ∘ₗ ι = 1)
    (hk : k.adjoint ∘ₗ k = 1) (hιk : ι ∘ₗ ι.adjoint + k ∘ₗ k.adjoint = 1)
    (hF : finrank ℝ F = finrank ℝ Z) (hιC : ι.adjoint ∘ₗ C = 1) :
    0 < LinearMap.det ((Q ∘ₗ k) ∘ₗ (Q ∘ₗ k).adjoint) := by
  have hQC : Q ∘ₗ C = 0 := LinearMap.ext fun s ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← mem_ker, ← hC.range_C]
    exact mem_range_self C s
  have hJ := det_comp_adjoint_eq_mul_det_adjoint_comp_self hι hk hιk hF hQC hιC
  exact (pos_iff_pos_of_mul_pos (hJ ▸ det_self_comp_adjoint_pos hS.surjective_Q)).2
    (det_adjoint_comp_self_pos hC.injective_C)

/-- **The Jacobian of a graph parametrisation against the one-loop factor** (Supplement
`S-prop:current-terms`(b): "the constraint `δ(L Q̃ B')` is solved by the parametrisation
`B' = 𝒫 B''` … the integral … which carries the same Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a
constant"): for a gauge-fixed parametrisation `C` of `ker Q` which is a graph over the first
factor of an orthogonal splitting `X = ι(S) ⊕ k(F)`, `dim F = dim Z`,
`log det((Q k)(Q k)ᵀ) + log det Γ + 2 log Z_k[h] = log det((A D_0)ᵀ (A D_0))`: the Jacobian of the
solved coordinates and the Gaussian integral of `Γ` give the one-loop factor up to the
Faddeev–Popov determinant of the gauge fixing.  The graph Jacobian
`det(Q Qᵀ) = det((Q k)(Q k)ᵀ) det(Cᵀ C)` (`LinearMap.det_comp_adjoint_eq_mul_det_adjoint_comp_self`)
cancels the Jacobian of the parametrisation in
`log_oneLoopFactor_of_isGaugeFixedParametrisation`. -/
theorem log_det_add_log_det_add_two_mul_log_oneLoopFactor
    (hS : IsLinearGaugeSetting D h Q P Dbar) (hC : IsGaugeFixedParametrisation D h Q P C A Γ)
    (hι : ι.adjoint ∘ₗ ι = 1) (hk : k.adjoint ∘ₗ k = 1)
    (hιk : ι ∘ₗ ι.adjoint + k ∘ₗ k.adjoint = 1) (hF : finrank ℝ F = finrank ℝ Z)
    (hιC : ι.adjoint ∘ₗ C = 1) :
    Real.log (LinearMap.det ((Q ∘ₗ k) ∘ₗ (Q ∘ₗ k).adjoint)) + Real.log (LinearMap.det Γ) +
        2 * Real.log (oneLoopFactor D h Q P) =
      Real.log (LinearMap.det (faddeevPopovOperator D P A)) := by
  have hQC : Q ∘ₗ C = 0 := LinearMap.ext fun s ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← mem_ker, ← hC.range_C]
    exact mem_range_self C s
  rw [hS.log_oneLoopFactor_of_isGaugeFixedParametrisation hC,
    det_comp_adjoint_eq_mul_det_adjoint_comp_self hι hk hιk hF hQC hιC,
    Real.log_mul (hS.det_comp_comp_adjoint_pos hC hι hk hιk hF hιC).ne'
      (det_adjoint_comp_self_pos hC.injective_C).ne']
  ring

/-- **The Jacobian of the solved constraint against the one-loop factor, through a plain setting**
(Supplement `S-prop:current-terms`(b), with `S-sec:symbols` (ii)).  Let `(D, h, Q, P, D̄)` be a
setting, the relative one of `S-sec:symbols`, and `(D, h, M, P', c' D̄)` a second setting with the
same `D` and `h`, the plain one of §2.1, whose average differs from `Q` by coarse gauge directions,
`Q - M ∈ ran D̄`.  Let `C` be a gauge-fixed parametrisation of `ker M` of the operator `s Γ`,
`s > 0`, which is a graph over the first factor of an orthogonal splitting `X = ι(S) ⊕ k(F)`, with
the solved block `M k = c e ℓ` for a linear isometry `e : F ≃ Z`, and let the gauge fixing have the
constant norm `|A D ω| = a |ω|` on `ker P'`, the axial slice.  Then
`2 log |det ℓ| + log det Γ + 2 log Z_k[h] =
dim(ker P') log a² - dim Z log c² - dim S log s + dim Ȳ log c'²`,
a number fixed by the dimensions and the normalisations: the Jacobian `|det ℓ|`, the operator `Γ`
and the one-loop factor of the relative setting vary together.

The proof is `log_det_add_log_det_add_two_mul_log_oneLoopFactor` in the plain setting, the
Faddeev–Popov determinant of a gauge fixing of constant norm
(`det_faddeevPopovOperator_of_norm_eq_mul`), and the comparison of the one-loop factors of the
two settings (`log_oneLoopFactor_sub_log_oneLoopFactor`). -/
theorem two_mul_log_abs_det_add_log_det_add_two_mul_log_oneLoopFactor
    (hS : IsLinearGaugeSetting D h Q P Dbar) {M : X →ₗ[ℝ] Z} {P' : Y →ₗ[ℝ] Ybar} {c' : ℝ}
    (hM : IsLinearGaugeSetting D h M P' (c' • Dbar)) (hc' : c' ≠ 0)
    (hQM : ∀ x, Q x - M x ∈ range Dbar) {s : ℝ} (hs : 0 < s)
    (hC : IsGaugeFixedParametrisation D h M P' C A (s • Γ)) (hι : ι.adjoint ∘ₗ ι = 1)
    (hk : k.adjoint ∘ₗ k = 1) (hιk : ι ∘ₗ ι.adjoint + k ∘ₗ k.adjoint = 1)
    (hιC : ι.adjoint ∘ₗ C = 1) {e : F ≃ₗᵢ[ℝ] Z} {ℓ : F →ₗ[ℝ] F} {c : ℝ}
    (hMk : M ∘ₗ k = c • (e.toLinearMap ∘ₗ ℓ)) {a : ℝ}
    (hA : ∀ ω ∈ ker P', ‖A (D ω)‖ = a * ‖ω‖) :
    2 * Real.log |LinearMap.det ℓ| + Real.log (LinearMap.det Γ) +
        2 * Real.log (oneLoopFactor D h Q P) =
      finrank ℝ (ker P') * Real.log (a ^ 2) - finrank ℝ Z * Real.log (c ^ 2) -
        finrank ℝ S * Real.log s + finrank ℝ Ybar * Real.log (c' ^ 2) := by
  have hF := e.toLinearEquiv.finrank_eq
  have hG := hM.log_det_add_log_det_add_two_mul_log_oneLoopFactor hC hι hk hιk hF hιC
  -- the solved block: `det((M k)(M k)ᵀ) = c^{2 dim Z} (det ℓ)²`
  have hMk' : (M ∘ₗ k) ∘ₗ (M ∘ₗ k).adjoint =
      (c ^ 2) • e.toLinearEquiv.conj (ℓ ∘ₗ ℓ.adjoint) := by
    rw [hMk]
    ext z
    simp [LinearEquiv.conj_apply, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, smul_smul, sq]
  have hdet : LinearMap.det ((M ∘ₗ k) ∘ₗ (M ∘ₗ k).adjoint) =
      (c ^ 2) ^ finrank ℝ Z * LinearMap.det ℓ ^ 2 := by
    rw [hMk', det_smul, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      det_comp, det_adjoint, starRingEnd_apply, star_trivial, sq (LinearMap.det ℓ)]
  have hpos := hM.det_comp_comp_adjoint_pos hC hι hk hιk hF hιC
  rw [hdet] at hpos
  have hc0 := left_ne_zero_of_mul hpos.ne'
  have hℓ0 := right_ne_zero_of_mul hpos.ne'
  -- the Gaussian integral of `s Γ`
  have hsΓ := hM.det_pos_of_isGaugeFixedParametrisation hC
  rw [det_smul] at hsΓ
  have hΓ0 := right_ne_zero_of_mul hsΓ.ne'
  -- the coarse gauge actions of the two settings
  have hcmp := hS.log_oneLoopFactor_sub_log_oneLoopFactor hM (range_smul Dbar c' hc').symm hQM
  have hDD : (c' • Dbar).adjoint ∘ₗ (c' • Dbar) = (c' ^ 2) • (Dbar.adjoint ∘ₗ Dbar) := by
    ext y
    simp [smul_smul, sq]
  rw [hDD, det_smul, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 hc'))
    (det_adjoint_comp_self_pos hS.injective_Dbar).ne', Real.log_pow] at hcmp
  rw [hdet, det_smul, det_faddeevPopovOperator_of_norm_eq_mul D P' hA, Real.log_mul hc0 hℓ0,
    Real.log_mul (pow_ne_zero _ hs.ne') hΓ0, Real.log_pow (c ^ 2),
    Real.log_pow (LinearMap.det ℓ), Real.log_pow s, Real.log_pow (a ^ 2),
    ← Real.log_abs (LinearMap.det ℓ)] at hG
  linear_combination hG + 2 * hcmp

end IsLinearGaugeSetting

end CoreLean.WilsonLoop
