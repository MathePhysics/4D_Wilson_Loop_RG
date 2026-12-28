module

public import CoreLean.UnitLatticeIVLandau

/-!
# The Hessian under the isometries, at configurations in the stabiliser of `𝔤^c`

Let `r : x ↦ P x + t` be an isometry of the torus in upstream's sense (`SignedPerm`, the map of
Core `def:grid-maps`(iii)), `rU` the transported configuration (`SignedPerm.config`) and `r_*` the
transport of the `1`-forms at `U` (`RetainedUnit.isoForm`).  The Hessian `Δ(U)` of Core
`def:hessian` is transported: `π_D Δ(rU) r_*B = r_* π_D Δ(U) B` for every `B` with values in
`𝔤^c`, when `r` preserves `Ω_D` and `U` has its values in the stabiliser `G.lieCStabilizer` of
`𝔤^c`.  The stabiliser contains `G` (`GaugeGroup.carrier_le_lieCStabilizer`) and `G^c`
(`GaugeGroup.complexified_le_lieCStabilizer`); `G` lies in `G^c` only for a connected `G`, so the
case of a configuration with values in a possibly disconnected `G` needs the stabiliser.

Upstream proves the case of the values in `G^c` (`SignedPerm.hessOp_compress_config`, through
`hessQuad_config`, `hessBF_config`, `isoForm_lieC`, `isoForm_preimage_lieC`, `piF1_isoForm` and
`action_expansion_hessOp`).  The proof here is upstream's, with the hypothesis weakened where it is
used, and each upstream statement is the case `U ∈ G^c` of the statement here.

## Main statements

* `CoreLean.action_expMul_expansion`: the expansion of `s ↦ A(e^{isaA}U)` to the second order, at
  every configuration and every form, with the first-order coefficient as a sum over the
  plaquettes.  Upstream's `action_expansion` is the case `U ∈ G^c`, `A ∈ 𝔤^c`, with the
  first-order coefficient identified as `⟨A, J(U)⟩` (`sum_first_order`), the only step which uses
  `U ∈ G^c`.
* `CoreLean.pair1_hessOp_self`: `⟨A, Δ(U)A⟩ = ⟨A, D^*_U D_U A⟩ + β(A, A)` for `A` with values in
  `𝔤^c`, at every configuration.
* `CoreLean.piF1_eq_zero_of_forall_pair1_eq_zero`: a `1`-form orthogonal to the forms with values
  in `𝔤^c` is killed by the compressions.
* `CoreLean.RetainedSmallField.SignedPerm.hessBF_map_of_hessQuad`: polarisation for the Hessian, for
  any linear map of the forms which preserves the forms with values in `𝔤^c`.
* `CoreLean.RetainedSmallField.SignedPerm.isoForm_lieC_of_mem_lieCStabilizer`,
  `isoForm_preimage_lieC_of_mem_lieCStabilizer`, `piF1_isoForm_of_mem_lieCStabilizer`: the
  transport preserves the forms with values in `𝔤^c`, onto, and commutes with the compressions.
* `CoreLean.RetainedSmallField.SignedPerm.hessQuad_config_of_mem_lieCStabilizer`,
  `hessBF_config_of_mem_lieCStabilizer`, `pair1_hessOp_config_isoForm_of_mem_lieCStabilizer`,
  `hessOp_compress_config_of_mem_lieCStabilizer`: the quadratic form, the bilinear form, the
  Hessian against the forms with values in `𝔤^c` and the compression of the Hessian are
  transported.

## Implementation notes

The quadratic form `⟨A, Δ(U)A⟩` is the coefficient of `s²/2` in the expansion of
`s ↦ A(e^{isaA}U) - A(U)`.  The two coefficients of an expansion are determined separately
(`SignedPerm.taylor2_unique`), so the transport of the second-order coefficient does not need the
first-order coefficient to be `⟨A, J(U)⟩`; it needs only that the action is invariant
(`SignedPerm.action_config`) and that `r(e^{isaA}U) = e^{isa r_*A}(rU)`
(`SignedPerm.config_expMul`),
which hold at every configuration.  The values of `U` enter only through `Ad_{U(b)}⁻¹`, which must
preserve `𝔤^c` for the transport to preserve the forms with values in `𝔤^c`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:hessian`, `eq:action-expansion`,
  `def:grid-maps`(iii), the proof of `lem:permuted-grid-maps`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### The expansion of the action at every configuration -/

/-- **`eq:action-expansion` along a ray, at every configuration** (Core `def:hessian`): there is
`K` with `|A(e^{isaA}U) - A(U) - s c₁ - (s²/2)(⟨A, D^*_U D_U A⟩ + β(A, A))| ≤ K|s|³` for
`|s| ≤ 1`, where `c₁ = Σ_p a² tr(Im U(∂p) (D_U A)(p))` is the sum over the positive plaquettes `p`,
for every configuration `U` and every `1`-form `A`.  For `U` with values in `G^c` and `A` with
values in `𝔤^c`, `c₁ = ⟨A, J(U)⟩` (`sum_first_order`), which gives upstream's `action_expansion`. -/
theorem action_expMul_expansion [NeZero N] {n : ℕ} [NeZero n] (a : ℂ) (ha : a ≠ 0) (U : Config N n)
    (A : Form1 N n) :
    ∃ K : ℝ, ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖action (expMul a (s • A) U) - action U -
        s * (∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then a ^ 2 * ntr (imW (plaq U μ ν x) * D1 a U A μ ν x) else 0) -
        s ^ 2 / 2 * (pair1 a A (Ds2 a U (D1 a U A)) + hessForm a A U)‖ ≤ K * ‖s‖ ^ 3 := by
  choose K hK using fun (p : Site n × Fin 4 × Fin 4) =>
    actionTerm_expansion a ha A U p.2.1 p.2.2 p.1
  refine ⟨∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, |K (x, μ, ν)|, fun s hs => ?_⟩
  set E : Site n → Fin 4 → Fin 4 → ℂ := fun x μ ν =>
    actionTerm (expMul a (s • A) U) μ ν x - actionTerm U μ ν x -
      s * (a ^ 2 * ntr (imW (plaq U μ ν x) * D1 a U A μ ν x)) -
      s ^ 2 / 2 * (a ^ 4 * ntr (D1 a U A μ ν x ^ 2) + hessTerm a A U μ ν x)
  have key : action (expMul a (s • A) U) - action U -
      s * (∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then a ^ 2 * ntr (imW (plaq U μ ν x) * D1 a U A μ ν x) else 0) -
      s ^ 2 / 2 * (pair1 a A (Ds2 a U (D1 a U A)) + hessForm a A U) =
      ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then E x μ ν else 0 := by
    rw [← sum_second_order, action, action, hessForm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · simp only [E]
    · ring
  rw [key]
  have hs3 : 0 ≤ ‖s‖ ^ 3 := by positivity
  calc _ ≤ ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, ‖if μ < ν then E x μ ν else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => norm_sum_le _ _))
    _ ≤ ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, |K (x, μ, ν)| * ‖s‖ ^ 3 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
          Finset.sum_le_sum fun ν _ => ?_
        split_ifs
        · exact (hK (x, μ, ν) s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs3)
        · simp only [norm_zero]; positivity
    _ = (∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, |K (x, μ, ν)|) * ‖s‖ ^ 3 := by
        simp only [Finset.sum_mul]

section Compression

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The quadratic form of the Hessian** (Core `def:hessian`, `eq:hessian-form`):
`⟨A, Δ(U)A⟩ = ⟨A, D^*_U D_U A⟩ + β(A, A)` for `A` with values in `𝔤^c`, at every configuration
(`pair1_hessOp'`, `hessBil_self`). -/
theorem pair1_hessOp_self {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (U : Config N n) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    pair1 a A (hessOp a hG U A) = pair1 a A (Ds2 a U (D1 a U A)) + hessForm a A U := by
  rw [hessOp, CoreLean.pair1_add_right, pair1_hessOp' a hG ha U A hA,
    hessBil_self]

/-- **A `1`-form orthogonal to the forms with values in `𝔤^c` has no component in `𝔤^c`**: if
`⟨C, X⟩ = 0` for every `C` with values in `𝔤^c`, then `π X(b) = 0` at every bond `b`
(`SignedPerm.proj_zero_of_orth` at the forms `δ_b Z`). -/
theorem piProj_eq_zero_of_forall_pair1_eq_zero {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    {X : Form1 N n} (h : ∀ C : Form1 N n, (∀ μ x, C μ x ∈ G.lieC) → pair1 a C X = 0) (μ : Fin 4)
    (x : Site n) : piProj hG (X μ x) = 0 :=
  RetainedSmallField.SignedPerm.proj_zero_of_orth hG _ fun Z hZ => by
    have h := h (single1 μ x Z) (RetainedSmallField.SignedPerm.single1_mem hG μ x hZ)
    rw [CoreLean.pair1_single1] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 4 ha)

/-- **The compressions kill a `1`-form orthogonal to the forms with values in `𝔤^c`**:
`π_D X = 0` if `⟨C, X⟩ = 0` for every `C` with values in `𝔤^c`. -/
theorem piF1_eq_zero_of_forall_pair1_eq_zero {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    {X : Form1 N n} (h : ∀ C : Form1 N n, (∀ μ x, C μ x ∈ G.lieC) → pair1 a C X = 0)
    (D : Set (Site n)) : SequenceOperators.piF1 hG D X = 0 := by
  funext μ x
  simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk,
    piProj_eq_zero_of_forall_pair1_eq_zero hG ha h]
  exact congrFun (Set.indicator_zero _ _) x

end Compression

namespace RetainedSmallField.SignedPerm

variable (P : SignedPerm) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### Polarisation -/

/-- **Polarisation for the Hessian**: a linear map `T` of the `1`-forms which preserves the forms
with values in `𝔤^c`, and carries on them the quadratic form of `Δ(U)` to that of `Δ(U')`, carries
the bilinear form: `⟨TC, Δ(U')TB⟩ = ⟨C, Δ(U)B⟩` for `B`, `C` with values in `𝔤^c`, the bilinear
forms being symmetric there (`hessBF_symm`).  Upstream's `hessBF_config` is the case of the
transport `T = r_*` at a configuration with values in `G^c`. -/
theorem hessBF_map_of_hessQuad {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) {U U' : Config N n}
    (T : Form1 N n →ₗ[ℂ] Form1 N n)
    (hT : ∀ A : Form1 N n, (∀ μ x, A μ x ∈ G.lieC) → ∀ μ x, T A μ x ∈ G.lieC)
    (hq : ∀ A : Form1 N n, (∀ μ x, A μ x ∈ G.lieC) →
      hessBF hG a U' (T A) (T A) = hessBF hG a U A A)
    {B C : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lieC) (hC : ∀ μ x, C μ x ∈ G.lieC) :
    hessBF hG a U' (T B) (T C) = hessBF hG a U B C := by
  have hBC : ∀ μ x, (B + C) μ x ∈ G.lieC := fun μ x =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (add_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hB μ x))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hC μ x)))
  have e := hq _ hBC
  rw [map_add, hessBF_add_left hG ha, hessBF_add_right, hessBF_add_right, hessBF_add_left hG ha,
    hessBF_add_right, hessBF_add_right, hq B hB, hq C hC,
    hessBF_symm hG ha U' (T C) (T B) (hT C hC) (hT B hB), hessBF_symm hG ha U C B hC hB] at e
  have h2 : 2 * hessBF hG a U' (T B) (T C) = 2 * hessBF hG a U B C := by linear_combination e
  exact mul_left_cancel₀ two_ne_zero h2

/-! ### The transport of the forms with values in `𝔤^c` -/

omit [NeZero N] in
include hG in
/-- **The transport of a form with values in `𝔤^c` has values in `𝔤^c`**, at a configuration with
values in the stabiliser of `𝔤^c`.  Upstream's `isoForm_lieC` is the case of the values in
`G^c`. -/
theorem isoForm_lieC_of_mem_lieCStabilizer {n : ℕ} [NeZero n] (t : Site n) (U : Config N n)
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    ∀ μ x, RetainedUnit.isoForm P t U A μ x ∈ G.lieC := by
  intro μ x
  simp only [RetainedUnit.isoForm, form]
  split_ifs
  · exact (GaugeGroup.mem_lieCSubmodule hG).1 (neg_mem ((GaugeGroup.mem_lieCSubmodule hG).2
      (GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hU _ _)) (hA _ _))))
  · exact hA _ _

omit [NeZero N] in
include hG in
/-- **Every form with values in `𝔤^c` is the transport of a form with values in `𝔤^c`**, at a
configuration with values in the stabiliser of `𝔤^c`.  Upstream's `isoForm_preimage_lieC` is the
case of the values in `G^c`. -/
theorem isoForm_preimage_lieC_of_mem_lieCStabilizer {n : ℕ} [NeZero n] (t : Site n)
    (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (C' : Form1 N n)
    (hC' : ∀ μ x, C' μ x ∈ G.lieC) :
    ∃ C, RetainedUnit.isoForm P t U C = C' ∧ ∀ μ x, C μ x ∈ G.lieC := by
  have hCC : RetainedUnit.isoForm P t U ((P.isoFormCLE t U).symm C') = C' := by
    rw [← isoFormCLE_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨(P.isoFormCLE t U).symm C', hCC, fun μ x => ?_⟩
  have e := P.isoForm_at_bondImg t U ((P.isoFormCLE t U).symm C') (μ, x)
  rw [hCC] at e
  simp only at e
  split_ifs at e
  · have h : (P.isoFormCLE t U).symm C' μ x =
        Ad (U μ x)⁻¹⁻¹ (-C' (P.bondImg t (μ, x)).1 (P.bondImg t (μ, x)).2) := by
      rw [e, neg_neg, Ad_inv_Ad]
    rw [h]
    exact GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (inv_mem (hU _ _)))
      ((GaugeGroup.mem_lieCSubmodule hG).1
        (neg_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hC' _ _))))
  · rw [← e]
    exact hC' _ _

/-- **The compression of the `1`-forms commutes with the transport** when `Ω_D` is preserved and
the values of `W` lie in the stabiliser of `𝔤^c`.  Upstream's `piF1_isoForm` is the case of the
values in `G^c` (`GaugeGroup.complexified_le_lieCStabilizer`). -/
theorem piF1_isoForm_of_mem_lieCStabilizer {n : ℕ} [NeZero n] (t : Site n) (W : Config N n)
    (hW : ∀ μ x, W μ x ∈ G.lieCStabilizer) (D : Set (Site n))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (A : Form1 N n) :
    SequenceOperators.piF1 hG D (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG D A) := by
  funext ν y
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (ν, y)
  obtain ⟨rfl, rfl⟩ : ν = (P.bondImg t b).1 ∧ y = (P.bondImg t b).2 := by
    rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
    exact ⟨rfl, rfl⟩
  rw [P.isoForm_at_bondImg]
  simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hbD : b.2 ∈ SequenceOperators.bondsOf D b.1
  · rw [Set.indicator_of_mem ((P.bondsOf_iso t D hD b).2 hbD), Set.indicator_of_mem hbD,
      P.isoForm_at_bondImg]
    split_ifs
    · rw [proj_neg' hG, proj_Ad_of_mem_lieCStabilizer hG (inv_mem (hW _ _))]
    · rfl
  · rw [Set.indicator_of_notMem (fun h ↦ hbD ((P.bondsOf_iso t D hD b).1 h)),
      Set.indicator_of_notMem hbD]
    split_ifs
    · simp [Ad]
    · rfl

/-! ### The transport of the Hessian -/

/-- **The quadratic form of the Hessian is transported** (Core `def:hessian`, `def:grid-maps`(iii),
the proof of `lem:permuted-grid-maps`): `⟨r_*A, Δ(rU) r_*A⟩ = ⟨A, Δ(U)A⟩` for `A` with values in
`𝔤^c`, at a configuration with values in the stabiliser of `𝔤^c`.  Both sides are the coefficient
of `s²/2` in the expansion of `s ↦ A(e^{isaA}U) - A(U)` (`action_expMul_expansion`,
`pair1_hessOp_self`, `config_expMul`, `action_config`, `taylor2_unique`).  Upstream's
`hessQuad_config` is the case of the values in `G^c`. -/
theorem hessQuad_config_of_mem_lieCStabilizer {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (A : Form1 N n)
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    pair1 a (RetainedUnit.isoForm P t U A)
        (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U A)) =
      pair1 a A (hessOp a hG U A) := by
  obtain ⟨K, hK⟩ := action_expMul_expansion a ha U A
  obtain ⟨K', hK'⟩ := action_expMul_expansion a ha (P.config t U) (RetainedUnit.isoForm P t U A)
  rw [pair1_hessOp_self hG ha _ (P.isoForm_lieC_of_mem_lieCStabilizer hG t U hU A hA),
    pair1_hessOp_self hG ha U hA]
  simp only [← P.config_expMul, P.action_config] at hK'
  exact (taylor2_unique (g := fun s => action (expMul a (s • A) U) - action U) hK' hK).2

/-- **The bilinear form of the Hessian is transported** on the forms with values in `𝔤^c`, at a
configuration with values in the stabiliser of `𝔤^c` (`hessQuad_config_of_mem_lieCStabilizer`,
by polarisation, `hessBF_map_of_hessQuad`).  Upstream's `hessBF_config` is the case of the values in
`G^c`. -/
theorem hessBF_config_of_mem_lieCStabilizer {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (t : Site n)
    (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (B C : Form1 N n)
    (hB : ∀ μ x, B μ x ∈ G.lieC) (hC : ∀ μ x, C μ x ∈ G.lieC) :
    hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B) (RetainedUnit.isoForm P t U C) =
      hessBF hG a U B C :=
  hessBF_map_of_hessQuad hG ha (P.isoFormL t U).toLinearMap
    (P.isoForm_lieC_of_mem_lieCStabilizer hG t U hU)
    (P.hessQuad_config_of_mem_lieCStabilizer hG ha t U hU) hB hC

/-- **The Hessian is transported against the forms with values in `𝔤^c`** (Core `def:hessian`,
`def:grid-maps`(iii), the proof of `lem:permuted-grid-maps`): `⟨C, Δ(rU) r_*B⟩ = ⟨C, r_* Δ(U) B⟩`
for `B`, `C` with values in `𝔤^c`, at a configuration with values in the stabiliser of `𝔤^c`.
The form `C` is a transport `r_*C₀` (`isoForm_preimage_lieC_of_mem_lieCStabilizer`), and both
sides are `⟨C₀, Δ(U) B⟩` (`hessBF_config_of_mem_lieCStabilizer`, `pairForm1_isoForm`). -/
theorem pair1_hessOp_config_isoForm_of_mem_lieCStabilizer {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) {B C : Form1 N n}
    (hB : ∀ μ x, B μ x ∈ G.lieC) (hC : ∀ μ x, C μ x ∈ G.lieC) :
    pair1 a C (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U B)) =
      pair1 a C (RetainedUnit.isoForm P t U (hessOp a hG U B)) := by
  obtain ⟨C₀, rfl, hC₀⟩ := P.isoForm_preimage_lieC_of_mem_lieCStabilizer hG t U hU C hC
  have e1 : pair1 a (RetainedUnit.isoForm P t U C₀)
      (RetainedUnit.isoForm P t U (hessOp a hG U B)) = pair1 a C₀ (hessOp a hG U B) := by
    rw [← ConcretePairing.pairForm1_apply, ← ConcretePairing.pairForm1_apply, P.pairForm1_isoForm]
  have e2 := P.hessBF_config_of_mem_lieCStabilizer hG ha t U hU B C₀ hB hC₀
  unfold hessBF at e2
  rw [e2, e1]

/-- **The compressed Hessian is transported** (Core `def:hessian`, `def:grid-maps`(iii), the proof
of `lem:permuted-grid-maps`): `π_D Δ(rU) r_*B = r_* π_D Δ(U) B` for `B` with values in `𝔤^c`, when
`Ω_D` is preserved, at a configuration with values in the stabiliser of `𝔤^c`.  The difference
`Δ(rU) r_*B - r_* Δ(U) B` is orthogonal to every form with values in `𝔤^c`
(`pair1_hessOp_config_isoForm_of_mem_lieCStabilizer`), so that its compression vanishes
(`piF1_eq_zero_of_forall_pair1_eq_zero`).  Upstream's `hessOp_compress_config` is the case of the
values in `G^c`. -/
theorem hessOp_compress_config_of_mem_lieCStabilizer {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (D : Set (Site n))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (B : Form1 N n) (hB : ∀ μ x, B μ x ∈ G.lieC) :
    SequenceOperators.piF1 hG D (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U B)) =
      RetainedUnit.isoForm P t U (SequenceOperators.piF1 hG D (hessOp a hG U B)) := by
  rw [← P.piF1_isoForm_of_mem_lieCStabilizer hG t U hU D hD, ← sub_eq_zero, ← map_sub]
  refine piF1_eq_zero_of_forall_pair1_eq_zero hG ha (fun C hC => ?_) D
  rw [pair1_sub_right, P.pair1_hessOp_config_isoForm_of_mem_lieCStabilizer hG ha t U hU hB hC,
    sub_self]

end RetainedSmallField.SignedPerm

end CoreLean
