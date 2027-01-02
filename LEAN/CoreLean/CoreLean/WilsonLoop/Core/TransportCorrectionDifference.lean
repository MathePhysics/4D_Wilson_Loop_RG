module

public import CoreLean.WilsonLoop.Core.FormDefectCurl
public import CoreLean.WilsonLoop.Core.GradientProducts
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
import CoreLean.GridOps
import CoreLean.JacF
import CoreLean.LAGridExtend
import CoreLean.LAIVReal
import CoreLean.VW3e1
import CoreLean.WilsonLoop.Core.AverageOrderMoved
import CoreLean.WilsonLoop.Core.ChangeOfBaseCoarseMove
import CoreLean.WilsonLoop.Core.IncrementFormTransport
import CoreLean.WilsonLoop.Core.MovedAverageCurvature
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TwoLatticeLiftTranspose

/-!
# The transport corrections of the divergence on two lattices

For a configuration `U` and a form `A` the divergence of the curvature of `W = e^{iaA}U` with the
transports of `W` differs from the one with the transports of `U` by `(D^*_W - D^*_U)F(W)`. In the
proof of Supplement `lem:moved-image` ("The local products") this form of run B, mapped by the
transpose of the lift, is compared with the one of run A, formed at the average `M(U)` and the moved
field `Y_U(A)`. Near the trivial field the difference is the divergence of a small tensor up to a
small form.

## Main definitions

* `transportCorrection`: the form `(D^*_W - D^*_U)F(W)`, `W = e^{iaA}U`.
* `transportCoeff`: its coefficient at the bond from `z` to `z + e_ν`.
* `TransverseIndex`: the twelve triples `(μ, (ν, μ), -e_ν)`, `ν ≠ μ`, and `productCoeff`, the
  coefficient `transportCoeff` of the triple.
* `IsNearTrivialOn`: the links, the plaquettes and the form are near the trivial field on a set.
* `IsAverageNearTrivialAt`: the consequence for the average and the moved field at a coarse bond.
* `liftWindow`: the sites within `6L` of the centres of the blocks of the sites of a set.

## Main statements

* `transportCorrection_eq_localFormProduct`: the correction is a local product over these triples.
* `norm_transportCoeff_sub_transportCoeff_le`: the coefficients at two bonds of two lattices.
* `exists_isAverageNearTrivialAt`: near the trivial field on a box, the average and the moved field
  satisfy `IsAverageNearTrivialAt`.
* `exists_tensor_sub_transportCorrection_five` compares the corrections for one form `ξ` using
  bounds within `5L + 1` fine steps. The difference of two forms follows by subtraction.
* `exists_tensor_sub_transportCorrection` gives the comparison with the original `6L` bounds.

## Implementation notes

Both coefficients are `-i [A_ν(z), ·]` up to a second-order error, so that the comparison of
`lem:two-lattice-products` only needs the two values of the fields. The hypotheses are read within
`5L + 1` of the block centres of a set `S`. The furthest plaquette begins within `9h + 4` fine
steps, so all four corners lie in this window. Replacing the coefficients and curvature of
run B by zero outside the window preserves the transposed lift on `S`.

## References

Supplement `lem:moved-image`, `eq:moved-image-curvature`, `eq:moved-image-two-form`,
`eq:moved-image-coefficients`, `lem:two-lattice-products`, `eq:local-form-product`,
`lem:change-of-base`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset BakerCampbellHausdorff

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LatticePaths LatticeKappa RelativeAverage BlockHolonomies RegularAverages
  Blocks RetainedUnit

variable {N n m : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Op" => (Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)

/-! ### The correction as a local product -/

/-- The form `(D^*_W - D^*_U)F(W)` with `W = e^{iaA}U`, called `q^B_k` and `q^A_k` in the proof of
Supplement `lem:moved-image`. -/
def transportCorrection [NeZero N] (a : ℂ) (hG : G.LieInput) (U : Config N n) (A : Form1 N n) :
    Form1 N n :=
  Ds2 a (expMul a A U) (curv a hG (expMul a A U)) - Ds2 a U (curv a hG (expMul a A U))

/-- Both transports in the correction are covariant in the patch gauge of Supplement
`lem:moved-image` by Core `eq:current-covariance`. -/
theorem transportCorrection_gauge [NeZero N] [NeZero n] (a : ℂ) (hG : G.LieInput)
    (U : Config N n) (A : Form1 N n) {u : Site n → GLN} (hu : ∀ z, u z ∈ G.carrier) :
    transportCorrection a hG (U.gauge u) (AdF1 u A) = AdF1 u (transportCorrection a hG U A) := by
  unfold transportCorrection
  rw [DirectAction.expMul_gauge', curv_gauge_of_mem_carrier _ hG _ hu, Ds2_gauge, Ds2_gauge]
  funext μ x
  simp only [Pi.sub_apply, AdF1, Ad_sub]

/-- The coefficient `c_ν` in the proof of Supplement `lem:moved-image`, "The local products", at
the bond from `z` to `z + e_ν`: `a⁻¹ (Ad_{W_ν(z)}⁻¹ - Ad_{U_ν(z)}⁻¹)` with `W = e^{iaA}U`. -/
def transportCoeff (a : ℂ) (U : Config N n) (A : Form1 N n) (ν : Fin 4) (z : Site n) : Op :=
  a⁻¹ • (AdL (expMul a A U ν z)⁻¹ - AdL (U ν z)⁻¹)

/-- The index set of the twelve triples of Supplement `lem:moved-image`: a direction and a
direction transverse to it. -/
abbrev TransverseIndex := Σ μ : Fin 4, {ν : Fin 4 // ν ≠ μ}

/-- The triple `(μ, (ν, μ), -e_ν)` of Supplement `eq:local-form-product`. -/
def TransverseIndex.shift (i : TransverseIndex) : ProductShift where
  μ := i.1
  ν := i.2.1
  κ := i.1
  ne := i.2.2
  d := Pi.single i.2.1 (-1)
  bound ρ := GridMaps.abs_single_le_one _ ρ (by norm_num)

/-- There are twelve triples. -/
theorem card_transverseIndex : Fintype.card TransverseIndex = 12 := by
  simp [TransverseIndex, Fintype.card_sigma, Fintype.card_subtype_compl]

/-- The offset of a triple is one step back in the transverse direction. -/
theorem TransverseIndex.ofs_shift [NeZero n] (i : TransverseIndex) (x : Site n) :
    ofs x i.shift.d = x - unit n i.2.1 :=
  (GridMaps.sub_unit_eq_ofs x i.2.1).symm

/-- The coefficients `c_ν(b)` of the local product at the bond `b` with the first end `x`, as real
linear maps (Supplement `lem:moved-image`, "The local products"). -/
def productCoeff (a : ℂ) (U : Config N n) (A : Form1 N n) (i : TransverseIndex) (x : Site n) :
    Mat →ₗ[ℝ] Mat :=
  (transportCoeff a U A i.2.1 (ofs x i.shift.d)).toLinearMap.restrictScalars ℝ

/-- **The correction is a local product** over the twelve triples (Supplement `lem:moved-image`,
`eq:local-form-product`). -/
theorem transportCorrection_eq_localFormProduct [NeZero N] [NeZero n] (a : ℂ) (hG : G.LieInput)
    (U : Config N n) (A : Form1 N n) :
    transportCorrection a hG U A = localFormProduct TransverseIndex.shift
      (productCoeff a U A) (curv a hG (expMul a A U)) := by
  funext μ x
  rw [transportCorrection, Pi.sub_apply, Pi.sub_apply, Ds2, Ds2, ← sum_filter, ← sum_filter,
    ← sum_sub_distrib, localFormProduct]
  simp only [productCoeff, TransverseIndex.ofs_shift]
  symm
  refine sum_nbij (fun i ↦ i.2.1) (fun i hi ↦ ?_) (fun i hi i' hi' e ↦ ?_) (fun ν hν ↦ ?_)
    fun i hi ↦ ?_
  · obtain rfl : i.1 = μ := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, i.2.2⟩
  · obtain ⟨κ, ν, hν⟩ := i
    obtain ⟨κ', ν', hν'⟩ := i'
    obtain rfl : κ = μ := (mem_filter.1 hi).2
    obtain rfl : κ' = κ := (mem_filter.1 hi').2
    obtain rfl : ν = ν' := e
    rfl
  · exact ⟨⟨μ, ν, (mem_filter.1 hν).2⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl⟩), rfl⟩
  · obtain rfl : i.1 = μ := (mem_filter.1 hi).2
    simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, transportCoeff]
    rw [← smul_sub, sub_sub_sub_cancel_right]
    rfl

/-- A local product does not change at the bonds whose plaquettes lie in `X`, if the coefficients
and the `2`-form are replaced by zero outside `X` (Supplement `lem:moved-image`, "The local
products"). -/
theorem localFormProduct_indicator {ι : Type*} [Fintype ι] {s : ι → ProductShift}
    {X : Set (Site n)} {c : ι → Site n → Mat →ₗ[ℝ] Mat} {R : Form2 N n} {μ : Fin 4} {x : Site n}
    (hx : ∀ i, (s i).μ = μ → PlaqIn X (s i).ν (s i).κ (ofs x (s i).d)) :
    localFormProduct s (fun i ↦ {x | ofs x (s i).d ∈ X}.indicator (c i)) (interiorPlaq X R) μ x =
      localFormProduct s c R μ x := by
  refine sum_congr rfl fun i hi ↦ ?_
  have h := hx i (mem_filter.1 hi).2
  beta_reduce
  rw [Set.indicator_of_mem (s := {x | ofs x (s i).d ∈ X}) h.1, interiorPlaq_apply_of_plaqIn R h]

/-! ### The coefficients -/

section Coefficients

variable {U : Config N n} {V : Config N m} {A : Form1 N n} {B : Form1 N m}
  {a b M ε δ : ℝ} {ν : Fin 4} {z : Site n} {w : Site m}

/-- Real data give a coefficient which maps `𝔤` into itself (Supplement `lem:moved-image`). -/
theorem transportCoeff_mem_lie (hG : G.LieInput) (a : ℝ) (hU : U ν z ∈ G.carrier)
    (hA : A ν z ∈ G.lie) {Z : Mat} (hZ : Z ∈ G.lie) : transportCoeff a U A ν z Z ∈ G.lie := by
  rw [transportCoeff, smul_apply, ← Complex.ofReal_inv]
  exact G.smul_mem_lie (hG.sub_mem
    (G.Ad_mem_lie (G.carrier.inv_mem (G.carrier.mul_mem (hA.2 a) hU)) hZ)
    (G.Ad_mem_lie (G.carrier.inv_mem hU) hZ)) _

private theorem smul_transportCoeff (ha : 0 < a) :
    (a : ℂ) • transportCoeff a U A ν z =
      AdL (U ν z)⁻¹ * (AdL (expU (-((Complex.I * a) • A ν z))) - 1) := by
  rw [transportCoeff, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 ha.ne'), mul_sub, mul_one,
    JacZ.AdL_mul, expMul, mul_inv_rev, expU_inv]

/-- The size of a coefficient (Supplement `lem:moved-image`, `a_j ‖c_ν‖ ≤ α₁`). -/
theorem norm_transportCoeff_le (ha : 0 < a) (hU : IsU (U ν z)) (hA : IsSelfAdjoint (A ν z))
    (hM : ‖A ν z‖ ≤ M) : ‖transportCoeff a U A ν z‖ ≤ 2 * M := by
  refine le_of_mul_le_mul_left ?_ ha
  rw [← Complex.norm_of_nonneg ha.le, ← norm_smul, Complex.norm_of_nonneg ha.le,
    smul_transportCoeff ha]
  exact (norm_mul_le_of_le (norm_AdL_le_one hU.inv) (norm_AdL_move_sub_one_le ha hA hM)).trans_eq
    (by ring)

/-- **A coefficient is a commutator up to the second order** (Supplement `lem:moved-image`, from
`eq:change-of-base-commutator`): `c_ν = -i [A_ν(z), ·]` up to `2 (a M² + ε M)`, if the link is
within `ε` of `1` in the adjoint action. -/
theorem norm_transportCoeff_add_ad_le (ha : 0 < a) (hU : IsU (U ν z))
    (hA : IsSelfAdjoint (A ν z)) (hM : ‖A ν z‖ ≤ M) (hε : ‖AdL (U ν z) - 1‖ ≤ ε) :
    ‖transportCoeff a U A ν z + Complex.I • ad ℂ (A ν z)‖ ≤ 2 * (a * M ^ 2 + ε * M) := by
  refine le_of_mul_le_mul_left ?_ ha
  rw [← Complex.norm_of_nonneg ha.le, ← norm_smul, Complex.norm_of_nonneg ha.le, smul_add,
    smul_transportCoeff ha]
  have e (T D X : Op) : T * D + X = (T - 1) * D + (D + X) := by rw [sub_mul, one_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_mul_le_of_le ((norm_AdL_inv_sub_one_le hU).trans hε) (norm_AdL_move_sub_one_le ha hA hM))
    (norm_AdL_move_linearisation_le ha hA hM)).trans_eq (by ring))

/-- **The coefficients of two runs** (Supplement `lem:moved-image`, the last hypothesis of
`lem:two-lattice-products`): at two bonds of two lattices with the spacings `a` and `b`, whose
fields are at most `M` and differ by at most `δ`. -/
theorem norm_transportCoeff_sub_transportCoeff_le (ha : 0 < a) (hb : 0 < b)
    (hU : IsU (U ν z)) (hV : IsU (V ν w)) (hA : IsSelfAdjoint (A ν z))
    (hB : IsSelfAdjoint (B ν w)) (mA : ‖A ν z‖ ≤ M) (mB : ‖B ν w‖ ≤ M)
    (hu : ‖AdL (U ν z) - 1‖ ≤ ε) (hv : ‖AdL (V ν w) - 1‖ ≤ ε) (hδ : ‖B ν w - A ν z‖ ≤ δ) :
    ‖transportCoeff a U A ν z - transportCoeff b V B ν w‖ ≤
      2 * (a * M ^ 2 + ε * M) + 2 * (b * M ^ 2 + ε * M) + 2 * δ := by
  have e : transportCoeff a U A ν z - transportCoeff b V B ν w =
      (transportCoeff a U A ν z + Complex.I • ad ℂ (A ν z)) -
        (transportCoeff b V B ν w + Complex.I • ad ℂ (B ν w)) +
        Complex.I • ad ℂ (B ν w - A ν z) := by
    have h : ad ℂ (B ν w - A ν z) = ad ℂ (B ν w) - ad ℂ (A ν z) := by
      ext1 Z
      rw [sub_apply, ad_apply, ad_apply, ad_apply, sub_mul, mul_sub, sub_sub_sub_comm]
    rw [h, smul_sub]
    abel
  rw [e]
  refine norm_add_le_of_le (norm_sub_le_of_le (norm_transportCoeff_add_ad_le ha hU hA mA hu)
    (norm_transportCoeff_add_ad_le hb hV hB mB hv)) ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  exact (norm_ad_le (𝕂 := ℂ) _).trans (by gcongr)

end Coefficients

/-! ### Gauge fields near `1` and small forms on a set -/

/-- The adjoint action of a unitary matrix within `b` of `1` is within `2 b` of the identity. -/
theorem norm_AdL_sub_one_le {u : GLN} (hu : IsU u) {b : ℝ} (hb : ‖(u : Mat) - 1‖ ≤ b) :
    ‖AdL u - 1‖ ≤ 2 * b := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two ((norm_nonneg _).trans hb)) fun Z ↦ ?_
  have h := norm_Ad_sub_Ad_le hu IsU.one Z
  rw [Ad_one, Units.val_one] at h
  exact h.trans (by gcongr)

/-- The hypotheses of the local products in Supplement `lem:moved-image` on a set `X` of sites: the
links of `U` are within `ϱ a/t` of `1`, its plaquettes are at most `ϱ (a/t)²`, and
`t ‖ξ‖ + t² ‖∇_U ξ‖ ≤ ϱ`. -/
structure IsNearTrivialOn (U : Config N n) (ξ : Form1 N n) (a t ρ : ℝ) (X : Set (Site n)) :
    Prop where
  link_le (κ z) (hz : z ∈ X) : ‖(U κ z : Mat) - 1‖ ≤ ρ * (a / t)
  plaq_le (κ κ' z) (hz : z ∈ X) : hs (((plaq U κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2
  field_le (κ κ' z) (hz : z ∈ X) : t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) U κ' (ξ κ) z‖ ≤ ρ

namespace IsNearTrivialOn

variable {U : Config N n} {ξ : Form1 N n} {a t ρ : ℝ} {X Y : Set (Site n)}

/-- The hypotheses on a set hold on its subsets. -/
theorem mono (H : IsNearTrivialOn U ξ a t ρ X) (hYX : Y ⊆ X) : IsNearTrivialOn U ξ a t ρ Y :=
  ⟨fun κ z hz ↦ H.link_le κ z (hYX hz), fun κ κ' z hz ↦ H.plaq_le κ κ' z (hYX hz),
    fun κ κ' z hz ↦ H.field_le κ κ' z (hYX hz)⟩

/-- The size of the form alone. -/
theorem mul_norm_le (H : IsNearTrivialOn U ξ a t ρ X) (κ : Fin 4) {z : Site n} (hz : z ∈ X) :
    t * ‖ξ κ z‖ ≤ ρ :=
  le_of_add_le_of_nonneg_left (H.field_le κ 0 z hz) (by positivity)

/-- **The curvature of the moved field** near a set (Supplement `lem:moved-image`, "The
curvature"): at most `5 √N ϱ t⁻²` at the plaquettes of `X`. -/
theorem norm_curv_expMul_le [NeZero N] [NeZero n] (H : IsNearTrivialOn U ξ a t ρ X)
    (hG : G.LieInput) (hU : IsGField G U) (hξ : ∀ κ z, ξ κ z ∈ G.lie) (ha : 0 < a) (ht : 0 < t)
    (hρ : ρ ≤ 1) {μ ν : Fin 4} {z : Site n} (hz : PlaqIn X μ ν z) :
    ‖curv (a : ℂ) hG (expMul (a : ℂ) ξ U) μ ν z‖ ≤ 5 * Real.sqrt N * ρ / t ^ 2 := by
  have hW : IsGField G (expMul (a : ℂ) ξ U) := fun κ z ↦ G.carrier.mul_mem ((hξ κ z).2 a) (hU κ z)
  refine (norm_curv_le_hs _ hG hW.gauge μ ν z).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc _ ≤ a⁻¹ ^ 2 * (Real.sqrt N * (5 * ρ * (a / t) ^ 2)) := by
        gcongr
        exact plaqBoundHS_expMul hU hξ ha ht hρ H.plaq_le H.field_le μ ν z hz
    _ = _ := by field_simp

/-- The coefficients of run B, replaced by zero outside `X`, preserve `𝔤` and have the size of the
form (Supplement `lem:moved-image`, `a_j ‖c^B_ν‖ ≤ α₁`). -/
theorem indicator_productCoeff_bounds (H : IsNearTrivialOn U ξ a t ρ X) (hG : G.LieInput)
    (hU : IsGField G U) (hξ : ∀ κ z, ξ κ z ∈ G.lie) (ha : 0 < a) (ht : 0 < t) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ρ / t ≤ M) (i : TransverseIndex) (x : Site n) {Z : Mat} (hZ : Z ∈ G.lie) :
    {x | ofs x i.shift.d ∈ X}.indicator (productCoeff a U ξ i) x Z ∈ G.lie ∧
      ‖{x | ofs x i.shift.d ∈ X}.indicator (productCoeff a U ξ i) x Z‖ ≤ 2 * M * ‖Z‖ := by
  by_cases hx : ofs x i.shift.d ∈ X
  · rw [Set.indicator_of_mem (s := {x | ofs x i.shift.d ∈ X}) hx]
    exact ⟨transportCoeff_mem_lie hG a (hU _ _) (hξ _ _) hZ, ContinuousLinearMap.le_of_opNorm_le _
      (norm_transportCoeff_le ha (G.unitary _ (hU _ _)) (hξ _ _).1
        (((le_div_iff₀' ht).2 (H.mul_norm_le _ hx)).trans hM)) Z⟩
  · rw [Set.indicator_of_notMem (s := {x | ofs x i.shift.d ∈ X}) hx, LinearMap.zero_apply,
      norm_zero]
    exact ⟨G.zero_mem_lie, by positivity⟩

end IsNearTrivialOn

/-- The curvature at one plaquette has its values in `𝔤`, if the four links are unitary (Core,
the remark after `def:current`). -/
theorem curv_mem_lie_of_plaqBond [NeZero n] (hG : G.LieInput) (a : ℝ) {U : Config N n}
    {μ ν : Fin 4} {z : Site n} (hU : ∀ κ x, PlaqBond μ ν z κ x → IsU (U κ x)) :
    curv (a : ℂ) hG U μ ν z ∈ G.lie := by
  have hp : IsU (plaq U μ ν z) := by
    rw [plaq_eq]
    exact (((hU _ _ (plaqBond_1 μ ν z)).mul (hU _ _ (plaqBond_2 μ ν z))).mul
      (hU _ _ (plaqBond_3 μ ν z)).inv).mul (hU _ _ (plaqBond_4 μ ν z)).inv
  rw [curv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  exact G.smul_mem_lie (proj_mem_lie hG (imW_herm hp)) _

section Coarse

variable {h m k : ℕ}

local notation "toRunA" => Site.cast (nn_succ_succ _ _ _ 0)
local notation "M₁" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- **The average and the moved field near the trivial field** (Supplement `lem:moved-image`,
`eq:moved-image-coefficients` and the second of the four facts before it), at the bond from `z` to
`z + e_ν` and the plaquette `p_{νμ}(z)` of `T^{(0)}`, with `a₀ = L a`: `M(U)` and `Y_U(ξ)` have
their values in `G` and `𝔤` on the plaquette, the link of `M(U)` is within `C ϱ a₀/t` of `1`, and
`Y_U(ξ)_ν(z)` is at most `C ϱ/t` and within `C ϱ a₀/t²` of the value of `ξ_ν` at every site of the
box of the plaquette. -/
structure IsAverageNearTrivialAt (G : GaugeGroup N) (U : Config N (nn h m (k + 1) 0))
    (ξ : Form1 N (nn h m (k + 1) 0)) (a t ρ C : ℝ) (z : Site (nn h m (k + 1) 1)) (ν μ : Fin 4) :
    Prop where
  mem (κ x) (hx : PlaqBond ν μ z κ x) :
    M₁ U κ (toRunA x) ∈ G.carrier ∧ firstMovedField U a ξ κ (toRunA x) ∈ G.lie
  link_le : ‖(M₁ U ν (toRunA z) : Mat) - 1‖ ≤ C * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t)
  field_le : t * ‖firstMovedField U a ξ ν (toRunA z)‖ ≤ C * ρ
  field_sub_le (x) (hx : x ∈ boxR (up h m (k + 1) 0 z) (loD h) (hiD h ν μ)) :
    t * ‖firstMovedField U a ξ ν (toRunA z) - ξ ν x‖ ≤ C * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t)

private theorem dinf_le_of_mem_box (hn : 4 * h + 4 ≤ nn h m (k + 1) 0)
    {z : Site (nn h m (k + 1) 1)} {ν μ : Fin 4} {x : Site (nn h m (k + 1) 0)}
    (hx : x ∈ boxR (up h m (k + 1) 0 z) (loD h) (hiD h ν μ)) :
    dinf x (up h m (k + 1) 0 z) ≤ 3 * h + 1 :=
  dinf_le_of_rep_le (by omega) (rep_le_of_mem_boxR_hiD (by omega) hx)

/-- **The average and the moved field of data near the trivial field** (Supplement
`lem:moved-image`, `eq:moved-image-coefficients`, from the step "The form `p_Δ`" of the proof of
`lem:change-of-base`). The data of run B are read within `3h + 1` of the centre of the block of
`z`. -/
theorem exists_isAverageNearTrivialAt [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 0 ≤ ρ → ρ ≤ c →
      ∀ (z : Site (nn h m (k + 1) 1)) {ν μ : Fin 4}, ν ≠ μ →
      IsNearTrivialOn U ξ a t ρ {x | dinf x (up h m (k + 1) 0 z) ≤ 3 * h + 1} →
        IsAverageNearTrivialAt G U ξ a t ρ C z ν μ := by
  have := compactSpace_carrier G hGc
  obtain ⟨c₁, _, C₂, C₃, hc₁, _, H⟩ := exists_firstAverage_coarse_bounds (h := h) hG hh
  obtain ⟨c₂, C, hc₂, hC, HY⟩ := exists_mul_norm_firstMovedField_sub_Ad_uG_le (N := N) h hh
  have hL₀ : (0 : ℝ) < Lr h := Lr_pos h
  refine ⟨min (min c₁ c₂) (min 1 (1 / (1024 * Lr h))), 40 + (1 + (C + 12)), by positivity,
    by positivity, ?_⟩
  intro m k hmk U hU ξ hξ a t ρ ha hat hρ hρc z ν μ hνμ hX
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃, hρ₄⟩ : (ρ ≤ c₁ ∧ ρ ≤ c₂) ∧ ρ ≤ 1 ∧ ρ ≤ 1 / (1024 * Lr h) := by
    simpa only [le_min_iff] using hρc
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hat' := (le_mul_of_one_le_left ha.le hL).trans hat
  have ht := ha.trans_le hat'
  have hq₁ : a / t ≤ 1 := (div_le_one ht).2 hat'
  set q := ((2 * h + 1 : ℕ) : ℝ) * a / t with hq
  have hq₀ : 0 ≤ q := by positivity
  have hq₂ : q ≤ 1 := (div_le_one ht).2 hat
  set y₀ := up h m (k + 1) 0 z
  have hbox {x} (hx : x ∈ boxR y₀ (loD h) (hiD h ν μ)) : dinf x y₀ ≤ 3 * h + 1 :=
    dinf_le_of_mem_box hn hx
  have hreal := (H hmk U hU ξ ha hat hρ hρ₁ z ν μ hνμ (fun i j x hx ↦ hX.plaq_le i j x hx.1)
    fun κ _ hx ↦ hX.mul_norm_le κ hx).1
  -- the link of the average
  have hlink : ‖(M₁ U ν (toRunA z) : Mat) - 1‖ ≤ 40 * ρ * q := by
    obtain ⟨hR₀, hR₁, -, -⟩ := regB_corners_subset_boxR (Nat.succ_pos k) hνμ z
    have hS : boxR y₀ (loD h) (hiD h ν μ) ⊆ siteBox y₀ (3 * h + 1) := fun x hx ↦
      mem_coe.2 (mem_siteBox.2 (hbox hx))
    have e : U.gauge (fun _ ↦ 1) = U := by
      funext κ x
      simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
    have key := norm_gauge_avgM_sub_one_le (u := fun _ ↦ 1) (κ := ν) (by omega)
      (by positivity : 0 ≤ ρ * (a / t)) ?_ hU (fun _ ↦ G.carrier.one_mem)
      (fun b hb ↦ by rw [e]; exact hX.link_le _ _ (mem_siteBox.1 (mem_bondsIn.1 hb).1))
      (hR₀.trans hS) ((cPlus_up (Nat.succ_pos k) z ν ▸ hR₁).trans hS)
    · rw [one_mul, _root_.inv_one, mul_one, ← Mcfg_LogM] at key
      rw [firstAverage, Config.cast_apply_cast]
      exact key.trans_eq (by rw [hq, Lr]; push_cast; ring)
    · exact (le_div_iff₀' (by positivity)).1 ((mul_le_of_le_one_right hρ hq₁).trans hρ₄)
  -- the field against its values on the box
  have hfield (x) (hx : x ∈ boxR y₀ (loD h) (hiD h ν μ)) :
      t * ‖firstMovedField U a ξ ν (toRunA z) - ξ ν x‖ ≤ (C + 12) * ρ * q := by
    have h₁ := HY hmk U hU.gauge ξ ha hat hρ hρ₂ z hνμ hX.plaq_le hX.field_le ν (.inl rfl) x hx
    have h₂ : ‖Ad (uG U y₀ h x) (ξ ν x) - ξ ν x‖ ≤
        6 * (2 * h + 1) * (2 * (ρ * (a / t)) * ‖ξ ν x‖) := by
      refine norm_Ad_uG_sub_le hU.gauge (fun _ ↦ ξ ν x)
        (rep_le_of_mem_boxR_hiD (by omega) hx) fun κ w hw _ ↦ ?_
      have h₃ := norm_Ad_sub_Ad_le (hU.gauge κ w) IsU.one (ξ ν x)
      rw [Ad_one, Units.val_one] at h₃
      exact h₃.trans (by gcongr; exact hX.link_le κ w hw)
    calc _ ≤ t * (‖firstMovedField U a ξ ν (toRunA z) - Ad (uG U y₀ h x) (ξ ν x)‖ +
            ‖Ad (uG U y₀ h x) (ξ ν x) - ξ ν x‖) := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * ρ * q + 12 * ρ * q * (t * ‖ξ ν x‖) := by
          rw [mul_add]
          refine add_le_add h₁ ((mul_le_mul_of_nonneg_left h₂ ht.le).trans_eq ?_)
          rw [hq]
          push_cast
          ring
      _ ≤ C * ρ * q + 12 * ρ * q * 1 := by
          gcongr
          exact (hX.mul_norm_le ν (hbox hx)).trans hρ₃
      _ = _ := by ring
  have hρq : 0 ≤ ρ * q := by positivity
  have hy₀ : y₀ ∈ boxR y₀ (loD h) (hiD h ν μ) :=
    ⟨0, fun σ ↦ by simp only [loD, hiD, Pi.zero_apply]; split <;> omega, (ofs_zero _).symm⟩
  refine ⟨fun κ x hx ↦ ⟨(hreal κ x hx).2, ((hreal κ x hx).1.real hξ).1⟩, hlink.trans ?_, ?_,
    fun x hx ↦ (hfield x hx).trans ?_⟩
  · nlinarith
  · calc _ ≤ t * (‖firstMovedField U a ξ ν (toRunA z) - ξ ν y₀‖ + ‖ξ ν y₀‖) := by
          gcongr
          exact norm_le_norm_sub_add _ _
      _ ≤ (C + 12) * ρ * 1 + ρ := by
          rw [mul_add]
          exact add_le_add ((hfield y₀ hy₀).trans (by gcongr)) (hX.mul_norm_le ν (hbox hy₀))
      _ ≤ _ := by nlinarith
  · nlinarith

/-- The numbers in the comparison of the coefficients (Supplement `lem:moved-image`): with
`M = B ϱ/t`, `ε = 2 B ϱ q` and `δ ≤ B ϱ q/t`, `q = a₀/t`, the bound of
`norm_transportCoeff_sub_transportCoeff_le` is at most `(6 B + 1) q · 2 B ϱ/t`. -/
private theorem coeff_bound_le {a a₀ t ρ B C₃ δ : ℝ} (ha : a ≤ a₀) (ha₀ : 0 ≤ a₀) (ht : 0 < t)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hB : 1 ≤ B) (hC₃ : 6 * B + 1 ≤ C₃)
    (hδ : δ ≤ B * ρ * (a₀ / t) / t) :
    2 * (a * (B * ρ / t) ^ 2 + 2 * B * ρ * (a₀ / t) * (B * ρ / t)) +
        2 * (a₀ * (B * ρ / t) ^ 2 + 2 * B * ρ * (a₀ / t) * (B * ρ / t)) + 2 * δ ≤
      C₃ * (a₀ / t) * (2 * (B * ρ / t)) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  calc _ ≤ 2 * (a₀ * (B * ρ / t) ^ 2 + 2 * B * ρ * (a₀ / t) * (B * ρ / t)) +
        2 * (a₀ * (B * ρ / t) ^ 2 + 2 * B * ρ * (a₀ / t) * (B * ρ / t)) +
        2 * (B * ρ * (a₀ / t) / t) := by gcongr
    _ = (6 * B * ρ + 1) * (a₀ / t) * (2 * (B * ρ / t)) := by field_simp; ring
    _ ≤ (6 * B * 1 + 1) * (a₀ / t) * (2 * (B * ρ / t)) := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr

/-- **The coefficients of the two runs** (Supplement `lem:moved-image`, the last hypothesis of
`lem:two-lattice-products`, with `η = C₃ a₀/t` and the bound `2 (1 + C) ϱ/t` of the
coefficients), at a coarse bond and a site of the box of its plaquette. -/
theorem IsAverageNearTrivialAt.norm_transportCoeff_sub_le {U : Config N (nn h m (k + 1) 0)}
    {ξ : Form1 N (nn h m (k + 1) 0)} {a t ρ C C₃ : ℝ} {z : Site (nn h m (k + 1) 1)} {ν μ : Fin 4}
    (H : IsAverageNearTrivialAt G U ξ a t ρ C z ν μ) {X : Set (Site (nn h m (k + 1) 0))}
    (hX : IsNearTrivialOn U ξ a t ρ X) (hU : IsGField G U) (hξ : ∀ κ z, ξ κ z ∈ G.lie) (ha : 0 < a)
    (ht : 0 < t) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hC : 0 ≤ C) (hC₃ : 6 * (1 + C) + 1 ≤ C₃)
    {x : Site (nn h m (k + 1) 0)} (hx : x ∈ boxR (up h m (k + 1) 0 z) (loD h) (hiD h ν μ))
    (hxX : x ∈ X) :
    ‖transportCoeff a U ξ ν x - transportCoeff ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (M₁ U)
        (firstMovedField U a ξ) ν (toRunA z)‖ ≤
      C₃ * (((2 * h + 1 : ℕ) : ℝ) * a / t) * (2 * ((1 + C) * ρ / t)) := by
  have haa₀ : a ≤ ((2 * h + 1 : ℕ) : ℝ) * a :=
    le_mul_of_one_le_left ha.le (by exact_mod_cast Nat.le_add_left 1 (2 * h))
  set a₀ := ((2 * h + 1 : ℕ) : ℝ) * a
  have ha₀ : 0 < a₀ := ha.trans_le haa₀
  obtain ⟨hM, hY⟩ := H.mem ν z (plaqBond_1 ν μ z)
  have hC₁ : C ≤ 1 + C := le_add_of_nonneg_left zero_le_one
  have h₁ : 1 ≤ 1 + C := le_add_of_nonneg_right hC
  refine (norm_transportCoeff_sub_transportCoeff_le (M := (1 + C) * ρ / t)
    (ε := 2 * (1 + C) * ρ * (a₀ / t)) ha ha₀ (G.unitary _ (hU ν x)) (G.unitary _ hM) (hξ _ _).1
    hY.1 ?_ ?_ ?_ ?_ ((le_div_iff₀' ht).2 (H.field_sub_le x hx))).trans
    (coeff_bound_le haa₀ ha₀.le ht hρ hρ₁ h₁ hC₃ (by gcongr))
  · exact (le_div_iff₀' ht).2 ((hX.mul_norm_le ν hxX).trans (le_mul_of_one_le_left hρ h₁))
  · exact (le_div_iff₀' ht).2 (H.field_le.trans (by gcongr))
  · refine (norm_AdL_sub_one_le (G.unitary _ (hU ν x)) (hX.link_le ν x hxX)).trans ?_
    calc 2 * (ρ * (a / t)) ≤ 2 * ((1 + C) * ρ * (a₀ / t)) := by
          gcongr
          exact le_mul_of_one_le_left hρ h₁
      _ = _ := by ring
  · refine (norm_AdL_sub_one_le (G.unitary _ hM) H.link_le).trans ?_
    calc 2 * (C * ρ * (a₀ / t)) ≤ 2 * ((1 + C) * ρ * (a₀ / t)) := by gcongr
      _ = _ := by ring

/-- The curvature of run A at a plaquette near which the average and the moved field are near the
trivial field has its values in `𝔤` (Supplement `lem:moved-image`). -/
theorem IsAverageNearTrivialAt.curv_mem_lie {U : Config N (nn h m (k + 1) 0)}
    {ξ : Form1 N (nn h m (k + 1) 0)} {a t ρ C : ℝ} {z : Site (nn h m (k + 1) 1)} {ν μ : Fin 4}
    (H : IsAverageNearTrivialAt G U ξ a t ρ C z ν μ) (hG : G.LieInput) (b : ℝ) :
    curv (b : ℂ) hG (expMul (b : ℂ) (firstMovedField U a ξ) (M₁ U)) ν μ (toRunA z) ∈ G.lie := by
  refine curv_mem_lie_of_plaqBond hG b fun κ x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) x
  obtain ⟨hM, hY⟩ := H.mem κ x (by
    simpa only [PlaqBond, ← Site.cast_add_unit, (Site.cast_injective _).eq_iff] using hx)
  exact IsU.mul (G.unitary _ (hY.2 b)) (G.unitary _ hM)

/-- The plaquettes read by the coarse product at `y` lie within `L` more of the centre of the block
of `y`. -/
private theorem dinf_up_le_of_shift (i : TransverseIndex) {y : Site (nn h m (k + 1) 1)}
    {x : Site (nn h m (k + 1) 0)} {d : ℕ}
    (hx : dinf x (up h m (k + 1) 0 (ofs y i.shift.d)) ≤ d) :
    dinf x (up h m (k + 1) 0 y) ≤ d + (2 * h + 1) := by
  refine (dinf_triangle _ _ _).trans (add_le_add hx
    ((dinf_up_le (Nat.succ_pos k) _ _).trans (mul_le_of_le_one_right (by omega) ?_)))
  rw [i.ofs_shift]
  exact dinf_sub_unit y i.2.1

/-- The sites within `6L` of the centres of the blocks of the sites of `S`, where the data of run B
are read in Supplement `lem:moved-image` (the set `N(q)^+` for `S = S_q`). -/
def liftWindow (S : Set (Site (nn h m (k + 1) 1))) : Set (Site (nn h m (k + 1) 0)) :=
  {z | ∃ y ∈ S, dinf z (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1)}

/-- The fine sites needed for the local products of Supplement `lem:moved-image`. -/
private def productWindow (S : Set (Site (nn h m (k + 1) 1))) : Set (Site (nn h m (k + 1) 0)) :=
  {z | ∃ y ∈ S, dinf z (up h m (k + 1) 0 y) ≤ 5 * (2 * h + 1) + 1}

section Window

variable {S : Set (Site (nn h m (k + 1) 1))} {y : Site (nn h m (k + 1) 1)}

private theorem mem_productWindow_of_shift (i : TransverseIndex) (hy : y ∈ S)
    {x : Site (nn h m (k + 1) 0)}
    (hx : dinf x (up h m (k + 1) 0 (ofs y i.shift.d)) ≤ 3 * h + 1) : x ∈ productWindow S :=
  ⟨y, hy, (dinf_up_le_of_shift i hx).trans (by omega)⟩

/-- All corners read by the transposed lift in Supplement `lem:moved-image` fit in the
smaller window since `9h + 6 ≤ 5L + 1`. -/
private theorem plaqIn_productWindow (hy : y ∈ S) (μ ν : Fin 4) {z : Site (nn h m (k + 1) 0)}
    (hz : dinf z (up h m (k + 1) 0 y) ≤ 9 * h + 4) : PlaqIn (productWindow S) μ ν z :=
  ⟨⟨y, hy, by omega⟩, ⟨y, hy, (WalkFamilies.dinf_add_succ hz).trans (by omega)⟩,
    ⟨y, hy, (WalkFamilies.dinf_add_succ hz).trans (by omega)⟩,
    ⟨y, hy, (WalkFamilies.dinf_add_succ (WalkFamilies.dinf_add_succ hz)).trans (by omega)⟩⟩

/-- The plaquettes used in Supplement `lem:two-lattice-products` also lie in the full
six-block window of `S`. -/
theorem plaqIn_liftWindow (hy : y ∈ S) (μ ν : Fin 4) {z : Site (nn h m (k + 1) 0)}
    (hz : dinf z (up h m (k + 1) 0 y) ≤ 9 * h + 4) : PlaqIn (liftWindow S) μ ν z :=
  (plaqIn_productWindow hy μ ν hz).mono fun _ ⟨w, hw, hd⟩ ↦ ⟨w, hw, hd.trans (by omega)⟩

end Window

/-- **The application of `lem:two-lattice-products`** in Supplement `lem:moved-image`, "The local
products", with the numbers of that lemma. The coarse data near the trivial field, the comparison of
the curvatures (`eq:moved-image-two-form`) and that of the transposed lift are hypotheses here;
`exists_isAverageNearTrivialAt`, `exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le` and
`exists_isNearTranspose_straightLiftT_of_plaqBoundHS_five` prove them. -/
private theorem exists_tensor_of_isAverageNearTrivialAt [NeZero N] (hG : G.LieInput)
    (hn : 4 * h + 4 ≤ nn h m (k + 1) 0) {U : Config N (nn h m (k + 1) 0)} (hU : IsGField G U)
    {ξ : Form1 N (nn h m (k + 1) 0)} (hξ : ∀ κ z, ξ κ z ∈ G.lie) {a a₀ t ρ C C₃ K η : ℝ}
    (ha : 0 < a) (ha₀ : a₀ = ((2 * h + 1 : ℕ) : ℝ) * a) (ht : 0 < t) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hC : 0 ≤ C) (hC₃ : 6 * (1 + C) + 1 ≤ C₃) (hη : η = C₃ * (a₀ / t))
    {S : Set (Site (nn h m (k + 1) 1))} (hX : IsNearTrivialOn U ξ a t ρ (productWindow S))
    (hA : ∀ (i : TransverseIndex), ∀ y ∈ S,
      IsAverageNearTrivialAt G U ξ a t ρ C (ofs y i.shift.d) i.shift.ν i.shift.κ)
    (hF : ∀ (i : TransverseIndex), ∀ y ∈ S,
      ‖curv (a₀ : ℂ) hG (expMul (a₀ : ℂ) (firstMovedField U a ξ) (M₁ U)) i.shift.ν i.shift.κ
          (toRunA (ofs y i.shift.d)) -
        Q2step h m (k + 1) 0 U (curv (a : ℂ) hG (expMul (a : ℂ) ξ U)) i.shift.ν i.shift.κ
          (ofs y i.shift.d)‖ ≤ η * (5 * Real.sqrt N * ρ / t ^ 2))
    (hT : IsNearTranspose (straightLiftWeight (Nat.succ_pos k))
      (straightLiftT U (Nat.succ_pos k) ⊤) (G.lieSubmodule hG) (fun _ ↦ S) K (ρ * (a₀ / t))) :
    ∃ (Υ : Form2 N (nn h m (k + 1) 1)) (p : Form1 N (nn h m (k + 1) 1)),
      (∀ σ μ y, Υ σ μ y ∈ G.lie ∧ ‖Υ σ μ y‖ ≤ 12 * (13 ^ 4 * (2 * ((2 * h + 1 : ℕ) : ℝ) + 1) *
        (2 * ((1 + C) * ρ / t) * (5 * Real.sqrt N * ρ / t ^ 2)) * a₀)) ∧
      ∀ y ∈ S, ∀ μ, p μ y ∈ G.lie ∧
        ‖p μ y‖ ≤ 12 * (2 * ((1 + C) * ρ / t) * (5 * Real.sqrt N * ρ / t ^ 2)) *
          (2 * η + (K + 8) * (ρ * (a₀ / t))) ∧
        straightLiftT U (Nat.succ_pos k) ⊤ (transportCorrection (a : ℂ) hG U ξ) μ y -
          transportCorrection (a₀ : ℂ) hG (M₁ U) (firstMovedField U a ξ) μ (toRunA y) =
        (∑ σ, Dbw (a₀ : ℂ) 1 σ (Υ σ μ) y) + p μ y := by
  subst hη ha₀
  set a₀ := ((2 * h + 1 : ℕ) : ℝ) * a with ha₀
  have ha₀' : 0 < a₀ := by positivity
  have hC₀ : 0 ≤ C₃ := (by positivity : 0 ≤ 6 * (1 + C) + 1).trans hC₃
  set W := curv (a : ℂ) hG (expMul (a : ℂ) ξ U)
  set M := (1 + C) * ρ / t
  have hWG : IsGField G (expMul (a : ℂ) ξ U) := fun κ z ↦
    G.carrier.mul_mem ((hξ κ z).2 a) (hU κ z)
  have hrq : ρ * (a / t) = ρ * (a₀ / t) / ((2 * h + 1 : ℕ) : ℝ) := by
    rw [ha₀]
    field_simp
  refine Exists.elim (exists_localFormProduct_tensor (N := N) (h := h) (m := m) (k := k + 1)
    (j := 0) (V := G.lieSubmodule hG) (C := 2 * M) (D := 5 * Real.sqrt N * ρ / t ^ 2)
    (η := C₃ * (a₀ / t)) (r := ρ * (a₀ / t)) (ε := a₀)
    (Nat.succ_pos k) (isUnitStencil_straightLiftWeight h m (Nat.succ_pos k)) ha₀' (by positivity)
    (by positivity) (by positivity) (by positivity) TransverseIndex.shift (fun _ ↦ S)
    (fun i y ↦ productCoeff a₀ (M₁ U) (firstMovedField U a ξ) i (toRunA y))
    (fun i ↦ {x | ofs x i.shift.d ∈ productWindow S}.indicator (productCoeff a U ξ i))
    (fun μ ν y ↦ curv (a₀ : ℂ) hG (expMul (a₀ : ℂ) (firstMovedField U a ξ) (M₁ U)) μ ν
      (toRunA y)) (interiorPlaq (productWindow S) W) hU.gauge ?_ ?_ ?_ ?_ ?_ ?_
    (straightLiftT U (Nat.succ_pos k) ⊤) K hT) ?_
  · -- the links of `U`
    intro i y hy κ z hz
    have hz' := mem_productWindow_of_shift i hy (dinf_le_of_mem_box hn hz.1)
    exact (hX.link_le κ z hz').trans_eq hrq
  · -- the curvature of run B
    intro i z
    by_cases hz : PlaqIn (productWindow S) i.shift.ν i.shift.κ z
    · rw [interiorPlaq_apply_of_plaqIn W hz]
      exact ⟨curv_mem_lie hG a hWG _ _ _, hX.norm_curv_expMul_le hG hU hξ ha ht hρ₁ hz⟩
    · rw [interiorPlaq, Set.indicator_of_notMem
        (s := {x | PlaqIn (productWindow S) i.shift.ν i.shift.κ x}) hz, norm_zero]
      exact ⟨G.zero_mem_lie, by positivity⟩
  · -- the curvatures of the two runs
    intro i y hy
    refine ⟨(hA i y hy).curv_mem_lie hG _, ?_⟩
    rw [Q2step_apply_congr U (F' := W) fun w hw ↦ interiorPlaq_apply_of_plaqIn W
      (plaqIn_productWindow hy _ _ ((dinf_up_le_of_shift i
        (GridMaps.dinf_ofs_self_le _ (by exact_mod_cast hw))).trans (by omega)))]
    exact hF i y hy
  · -- the coefficients of run A
    intro i y hy Z hZ
    obtain ⟨hM, hY⟩ := (hA i y hy).mem i.2.1 _ (plaqBond_1 _ i.1 _)
    rw [productCoeff, ← Site.cast_ofs]
    exact ⟨transportCoeff_mem_lie hG a₀ hM hY hZ, ContinuousLinearMap.le_of_opNorm_le _
      (norm_transportCoeff_le ha₀' (G.unitary _ hM) hY.1 ((le_div_iff₀' ht).2
        ((hA i y hy).field_le.trans (by gcongr; exact le_add_of_nonneg_left zero_le_one)))) Z⟩
  · -- the coefficients of run B
    intro i x Z hZ
    exact hX.indicator_productCoeff_bounds hG hU hξ ha ht (by positivity)
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hρ (le_add_of_nonneg_right hC)) ht.le)
      i x hZ
  · -- the coefficients of the two runs
    intro i y hy z hz Z _
    have e : ofs (ofs z (-i.shift.d)) i.shift.d = z := by
      rw [ofs_ofs, neg_add_cancel, ofs_zero]
    have hzX := mem_productWindow_of_shift i hy (dinf_le_of_mem_box hn hz.1)
    rw [Set.indicator_of_mem (s := {x | ofs x i.shift.d ∈ productWindow S})
      (by rwa [Set.mem_ofPred_eq, e]), productCoeff, productCoeff, e, ← Site.cast_ofs]
    exact ContinuousLinearMap.le_of_opNorm_le _ ((hA i y hy).norm_transportCoeff_sub_le hX hU hξ ha
      ht hρ hρ₁ hC hC₃ hz.1 hzX) Z
  · rintro Υ ⟨p, hΥ, hp⟩
    rw [card_transverseIndex] at hΥ hp
    refine ⟨Υ, p, hΥ, fun y hy μ ↦ ?_⟩
    obtain ⟨he, hpV, hpn⟩ := hp μ y hy
    refine ⟨hpV, hpn, (congrArg₂ (· - ·) ?_ ?_).trans he⟩
    · refine straightLiftT_congr_form (k := k + 1) (j := 0) (Nat.succ_pos k) U y
        (fun κ b hb ↦ ?_) μ
      rw [transportCorrection_eq_localFormProduct]
      refine (localFormProduct_indicator fun i _ ↦ plaqIn_productWindow hy _ _ ?_).symm
      rw [i.ofs_shift]
      exact WalkFamilies.dinf_sub_succ hb
    · rw [transportCorrection_eq_localFormProduct]
      simp only [localFormProduct, Site.cast_ofs]

/-- **The transport corrections of the divergence on two lattices, near the trivial field**
(Supplement `lem:moved-image`, "The local products", for one form `ξ`). There are numbers `c > 0`
and `C`, which depend on `G` and `L = 2h + 1` only, with the following property. Let `U` be a gauge
field with values in `G` on `T^{(-1)}`, of the spacing `a`, and `ξ` a `𝔤`-valued form,
`a₀ = L a ≤ t` and `ϱ ≤ c`. Within `5L + 1` of the centre of the block of each `y ∈ S`, suppose
that the links of `U` are within `ϱ a/t` of `1`, that its plaquettes are at most `ϱ (a/t)²`, and
that `t ‖ξ‖ + t² ‖∇_U ξ‖ ≤ ϱ`. Then `𝓛(U)ᵀ q^B - q^A`, with the correction `q^B` of `(U, ξ)` and the
correction `q^A` of `(M(U), Y_U(ξ))`, is at the bonds beginning in `S` the flat divergence of a
tensor of size `C ϱ² a₀ t⁻³` plus a form of size `C ϱ² (a₀/t) t⁻³`, both with values in `𝔤`.

The source has `t = a_j` and bounds `ξ`, the links and the plaquettes by `α₁` and `α_r`; here one
number `ϱ` bounds them all. -/
theorem exists_tensor_sub_transportCorrection_five [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 0 ≤ ρ → ρ ≤ c →
      ∀ S : Set (Site (nn h m (k + 1) 1)),
      (∀ y ∈ S, ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 5 * (2 * h + 1) + 1 →
        ‖(U κ z : Mat) - 1‖ ≤ ρ * (a / t)) →
      (∀ y ∈ S, ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 5 * (2 * h + 1) + 1 →
        hs (((plaq U κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ y ∈ S, ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 5 * (2 * h + 1) + 1 →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) U κ' (ξ κ) z‖ ≤ ρ) →
      ∃ (Υ : Form2 N (nn h m (k + 1) 1)) (p : Form1 N (nn h m (k + 1) 1)),
        (∀ σ μ y, Υ σ μ y ∈ G.lie ∧
          t ^ 3 * ‖Υ σ μ y‖ ≤ C * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a)) ∧
        ∀ y ∈ S, ∀ μ, p μ y ∈ G.lie ∧
          t ^ 3 * ‖p μ y‖ ≤ C * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a / t) ∧
          straightLiftT U (Nat.succ_pos k) ⊤ (transportCorrection (a : ℂ) hG U ξ) μ y -
            transportCorrection ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) hG (M₁ U)
              (firstMovedField U a ξ) μ (toRunA y) =
          (∑ σ, Dbw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) 1 σ (Υ σ μ) y) + p μ y := by
  obtain ⟨c₁, C₁, hc₁, hC₁, HF⟩ :=
    exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le hG hGc h hh
  obtain ⟨c₂, C₂, hc₂, hC₂, HB⟩ := exists_isAverageNearTrivialAt hG hGc h hh
  obtain ⟨c₃, K, hc₃, hK, HT⟩ := exists_isNearTranspose_straightLiftT_of_plaqBoundHS_five h G hGc
  set r₀ := Real.sqrt N
  have hr₀ : 1 ≤ r₀ := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  set B := 1 + C₂ with hB
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right hC₂
  set C₃ := C₁ + 6 * B + 1 with hC₃
  refine ⟨min (min c₁ c₂) (min c₃ 1),
    120 * r₀ * B * (13 ^ 4 * (2 * ((2 * h + 1 : ℕ) : ℝ) + 1) + 2 * C₃ + K + 8),
    by positivity, by positivity, ?_⟩
  intro m k hmk U hU ξ hξ a t ρ ha hat hρ hρc S hU₁ hP hX
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃, hρ₄⟩ : (ρ ≤ c₁ ∧ ρ ≤ c₂) ∧ ρ ≤ c₃ ∧ ρ ≤ 1 := by
    simpa only [le_min_iff] using hρc
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hat' := (le_mul_of_one_le_left ha.le hL).trans hat
  have ht := ha.trans_le hat'
  have hq₁ : a / t ≤ 1 := (div_le_one ht).2 hat'
  set a₀ := ((2 * h + 1 : ℕ) : ℝ) * a with ha₀
  have ha₀' : 0 < a₀ := by positivity
  set q := a₀ / t with hq
  have hq₀ : 0 ≤ q := by positivity
  have hXN : IsNearTrivialOn U ξ a t ρ (productWindow S) :=
    ⟨fun κ z ⟨y, hy, hz⟩ ↦ hU₁ y hy κ z hz, fun κ κ' z ⟨y, hy, hz⟩ ↦ hP y hy κ κ' z hz,
      fun κ κ' z ⟨y, hy, hz⟩ ↦ hX y hy κ κ' z hz⟩
  have hrq : ρ * (a / t) = ρ * q / ((2 * h + 1 : ℕ) : ℝ) := by
    rw [hq, ha₀]
    field_simp
  have hF' (i : TransverseIndex) (y) (hy : y ∈ S) :
      ‖curv (a₀ : ℂ) hG (expMul (a₀ : ℂ) (firstMovedField U a ξ) (M₁ U)) i.shift.ν i.shift.κ
          (toRunA (ofs y i.shift.d)) -
        Q2step h m (k + 1) 0 U (curv (a : ℂ) hG (expMul (a : ℂ) ξ U)) i.shift.ν i.shift.κ
          (ofs y i.shift.d)‖ ≤ C₃ * q * (5 * r₀ * ρ / t ^ 2) := by
    have hF := HF hmk U hU ξ hξ ha hat hρ hρ₁ (ofs y i.shift.d) i.shift.ν i.shift.κ
      (fun κ κ' x hx ↦ hXN.plaq_le κ κ' x (mem_productWindow_of_shift i hy hx))
      fun κ κ' x hx ↦ hXN.field_le κ κ' x (mem_productWindow_of_shift i hy hx)
    refine ((le_div_iff₀' (by positivity)).2 hF).trans ?_
    calc C₁ * ρ ^ 2 * q / t ^ 2 ≤ C₃ * (5 * r₀ * ρ) * q / t ^ 2 := by
          have h₁ : ρ ^ 2 ≤ 5 * r₀ * ρ := by nlinarith
          have h₂ : C₁ ≤ C₃ := by linarith
          gcongr
      _ = C₃ * q * (5 * r₀ * ρ / t ^ 2) := by ring
  obtain ⟨Υ, p, hΥ, hp⟩ := exists_tensor_of_isAverageNearTrivialAt hG hn hU hξ ha ha₀ ht hρ hρ₄ hC₂
    (by linarith : 6 * (1 + C₂) + 1 ≤ C₃) rfl hXN (fun i y hy ↦ HB hmk U hU ξ hξ ha hat hρ hρ₂
      (ofs y i.shift.d) i.2.2 (hXN.mono fun x hx ↦ mem_productWindow_of_shift i hy hx)) hF'
    (HT (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) hn U S (by positivity)
      (fun y hy ν z hz _ ↦
        ⟨hU ν z, (hU₁ y hy ν z (Nat.le_succ_of_le (mem_siteBox.1 hz))).trans_eq hrq⟩)
      (fun y hy κ ν z hz ↦
        (hP y hy κ ν z (Nat.le_succ_of_le (mem_siteBox.1 (mem_coe.1 hz.1)))).trans
          ((mul_le_of_le_one_right hρ (pow_le_one₀ (by positivity) hq₁)).trans hρ₃)) _ (.inl rfl))
  refine ⟨Υ, p, fun σ μ y ↦ ⟨(hΥ σ μ y).1, ?_⟩, fun y hy μ ↦ ⟨(hp y hy μ).1, ?_, (hp y hy μ).2.2⟩⟩
  · refine (mul_le_mul_of_nonneg_left (hΥ σ μ y).2 (by positivity)).trans ?_
    calc _ = 120 * r₀ * B * (13 ^ 4 * (2 * ((2 * h + 1 : ℕ) : ℝ) + 1)) * ρ ^ 2 * a₀ := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr 120 * r₀ * B * ?_ * ρ ^ 2 * a₀
          linarith
  · refine (mul_le_mul_of_nonneg_left (hp y hy μ).2.1 (by positivity)).trans ?_
    calc _ = 120 * r₀ * B * (2 * C₃ + (K + 8) * ρ) * ρ ^ 2 * q := by
          simp only [hB, hq]
          field_simp
          ring
      _ ≤ 120 * r₀ * B * (2 * C₃ + (K + 8) * 1) * ρ ^ 2 * q := by gcongr
      _ ≤ _ := by
          gcongr 120 * r₀ * B * ?_ * ρ ^ 2 * q
          have : 0 ≤ 13 ^ 4 * (2 * ((2 * h + 1 : ℕ) : ℝ) + 1) := by positivity
          linarith

/-- The transport correction estimate for the full `6L` neighbourhood in Supplement
`lem:two-lattice-products`, as used in `lem:moved-image`. -/
theorem exists_tensor_sub_transportCorrection [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 0 ≤ ρ → ρ ≤ c →
      ∀ S : Set (Site (nn h m (k + 1) 1)),
      (∀ y ∈ S, ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) →
        ‖(U κ z : Mat) - 1‖ ≤ ρ * (a / t)) →
      (∀ y ∈ S, ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) →
        hs (((plaq U κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ y ∈ S, ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) U κ' (ξ κ) z‖ ≤ ρ) →
      ∃ (Υ : Form2 N (nn h m (k + 1) 1)) (p : Form1 N (nn h m (k + 1) 1)),
        (∀ σ μ y, Υ σ μ y ∈ G.lie ∧
          t ^ 3 * ‖Υ σ μ y‖ ≤ C * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a)) ∧
        ∀ y ∈ S, ∀ μ, p μ y ∈ G.lie ∧
          t ^ 3 * ‖p μ y‖ ≤ C * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a / t) ∧
          straightLiftT U (Nat.succ_pos k) ⊤ (transportCorrection (a : ℂ) hG U ξ) μ y -
            transportCorrection ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) hG (M₁ U)
              (firstMovedField U a ξ) μ (toRunA y) =
          (∑ σ, Dbw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) 1 σ (Υ σ μ) y) + p μ y := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_tensor_sub_transportCorrection_five hG hGc h hh
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k hmk U hU ξ hξ a t ρ ha hat hρ hρc S hlink hplaq hfield
  have hle : 5 * (2 * h + 1) + 1 ≤ 6 * (2 * h + 1) := by omega
  exact H hmk U hU ξ hξ ha hat hρ hρc S
    (fun y hy κ z hz ↦ hlink y hy κ z (hz.trans hle))
    (fun y hy κ ν z hz ↦ hplaq y hy κ ν z (hz.trans hle))
    (fun y hy κ ν z hz ↦ hfield y hy κ ν z (hz.trans hle))

end Coarse

end CoreLean.WilsonLoop
