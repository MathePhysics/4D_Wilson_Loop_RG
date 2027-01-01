module

public import CoreLean.WilsonLoop.Core.GradientProducts
public import CoreLean.WilsonLoop.Core.MovedFamilies
public import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
import CoreLean.DA4
import CoreLean.RetainedHaarFormula
import CoreLean.VertexAlgebra
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds

/-!
# Gauge covariance of the local curvature products and of the transposed lift

The proof of Supplement `prop:two-run-gradients` works "in the gauge of the cube".  The products of
`eq:gradient-products` and the commutator part of the Hessian are covariant under every gauge
transformation with invertible values.  The transposed lift `𝓛ᵀ` is covariant at the sites where the
links it reads are near `1` in the new gauge, which holds inside a flat gauge.

## Main statements

* `WilsonLoop.bondProduct_gauge`: a product whose coefficients are covariant is covariant.
* `WilsonLoop.bondProduct_gradientCoeff_gauge`, `WilsonLoop.bondProduct_hessCommCoeff_gauge`: the
  two products of Supplement `prop:two-run-gradients`.
* `WilsonLoop.Q2step_gauge_apply`: the average of `2`-forms of Supplement `eq:two-form-average`.
* `WilsonLoop.firstFormLiftT_gauge_of_near`: the transposed lift at one site.
* `IsLocalShift.firstFormLiftT_eq` identifies the transpose in the source map with `torusLiftT`.
* `WilsonLoop.TwoRunStep.exists_firstFormLiftT_gauge_of_isFlatGauge` and
  `WilsonLoop.TwoRunStep.exists_torusLiftT_gauge_of_isFlatGauge` give covariance in a flat gauge.

## Implementation notes

A coefficient acts on the curvature at the first corner of its plaquette and has its value at the
bond, so its two sides carry the gauge at different sites (`gradientCoeff_gauge`).

## References

Supplement `prop:two-run-gradients`, `eq:gradient-products`, `eq:local-form-product`,
`lem:form-lift`(iv). Core `lem:cubic-gradient`, `eq:product-exponents`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Op" => (Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)

/-! ### The local products -/

/-- `E_{Ad_w Z} Ad_w = Ad_w E_Z` for the operator `E_Z = ∫₀¹ e^{t ad Z} dt` of Core
`lem:cubic-gradient`. -/
theorem Eop_Ad (w : GLN) (Z X : Mat) : Eop (Ad w Z) (Ad w X) = Ad w (Eop Z X) := by
  have h := RetainedUnit.expSubOneDiv_conj (AdL w) (AdL w⁻¹) (BakerCampbellHausdorff.ad ℂ Z)
    (by ext1 Y; simp [← Ad_mul]) (by ext1 Y; simp [← Ad_mul])
  have e : BakerCampbellHausdorff.ad ℂ (Ad w Z) =
      AdL w * BakerCampbellHausdorff.ad ℂ Z * AdL w⁻¹ := RetainedUnit.ad_Ad w Z
  rw [Eop, e, h]
  simp [Eop, Ad_inv_Ad]

section Gauge

variable {n : ℕ}

/-- The incoming transport `Ad_{U(b)⁻¹}` at `x`, for the bond `b` from `x - e_ν` to `x`, carries the
gauge at `x - e_ν` to the gauge at `x`. -/
theorem Ad_gauge_inv_sub_unit (U : Config N n) (u : Site n → GLN) (ν : Fin 4) (x : Site n)
    (X : Mat) :
    Ad (U.gauge u ν (x - unit n ν))⁻¹ (Ad (u (x - unit n ν)) X) =
      Ad (u x) (Ad (U ν (x - unit n ν))⁻¹ X) := by
  rw [Config.gauge, sub_add_cancel, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, Ad_gauge]

/-- **A product with covariant coefficients is covariant** (Supplement `eq:local-form-product`):
each coefficient carries the gauge at the first corner of its plaquette to the gauge at the
bond. -/
theorem bondProduct_gauge {c c' : Fin 4 → Fin 4 → Site n → Bool → Op} {u : Site n → GLN}
    (h : ∀ μ ν x b X, c' μ ν x b (Ad (u (if b then x - unit n ν else x)) X) =
      Ad (u x) (c μ ν x b X)) (R : Form2 N n) :
    bondProduct c' (AdF2 u R) = AdF1 u (bondProduct c R) := by
  funext μ x
  rw [AdF1, bondProduct, bondProduct, Ad_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [Ad_add, ← h, ← h]
    rfl
  · simp [Ad]

/-- The coefficients of Supplement `eq:gradient-products` are covariant. -/
theorem gradientCoeff_gauge (a : ℂ) (U : Config N n) (A : Form1 N n) (u : Site n → GLN)
    (μ ν : Fin 4) (x : Site n) (b : Bool) (X : Mat) :
    gradientCoeff a (U.gauge u) (AdF1 u A) μ ν x b (Ad (u (if b then x - unit n ν else x)) X) =
      Ad (u x) (gradientCoeff a U A μ ν x b X) := by
  have hE : -((Complex.I * a) • AdF1 u A μ x) = Ad (u x) (-((Complex.I * a) • A μ x)) := by
    rw [AdF1, Ad_neg, Ad_smul]
  cases b <;>
    simp only [gradientCoeff, hE, DirectAction.expMul_gauge', Bool.false_eq_true, ↓reduceIte,
      smul_apply, sub_apply, mul_apply_eq_comp, one_apply_eq_self, AdL_apply,
      Ad_gauge_inv_sub_unit, Eop_Ad, Ad_smul, Ad_sub]

/-- The signed sum of exponents of Core `eq:product-exponents` is carried to the first corner of
the plaquette. -/
theorem hessSignedSum_gauge (U : Config N n) (A : Form1 N n) (u : Site n → GLN) (μ ν : Fin 4)
    (y : Site n) (b : Bool) :
    hessSignedSum (U.gauge u) (AdF1 u A) μ ν y b = Ad (u y) (hessSignedSum U A μ ν y b) := by
  cases b <;>
    simp only [hessSignedSum, AdF1, Config.gauge, Ad_gauge, Bool.false_eq_true, ↓reduceIte, Ad_add,
      Ad_sub]

/-- The commutator coefficients of Supplement `prop:two-run-gradients` are covariant. -/
theorem hessCommCoeff_gauge (U : Config N n) (A : Form1 N n) (u : Site n → GLN)
    (μ ν : Fin 4) (x : Site n) (b : Bool) (X : Mat) :
    hessCommCoeff (U.gauge u) (AdF1 u A) μ ν x b (Ad (u (if b then x - unit n ν else x)) X) =
      Ad (u x) (hessCommCoeff U A μ ν x b X) := by
  have hb (w : GLN) (Z Y : Mat) : BakerCampbellHausdorff.ad ℂ (Ad w Z) (Ad w Y) =
      Ad w (BakerCampbellHausdorff.ad ℂ Z Y) := (Ad_brk w Z Y).symm
  cases b <;>
    simp only [hessCommCoeff, commAtCorner, hessSignedSum_gauge, Bool.false_eq_true, ↓reduceIte,
      smul_apply, mul_apply_eq_comp, one_apply_eq_self, AdL_apply, hb, Ad_gauge_inv_sub_unit,
      Ad_smul]

/-- **The products of Supplement `eq:gradient-products` are gauge covariant**, for every gauge
transformation with invertible values. -/
theorem bondProduct_gradientCoeff_gauge (a : ℂ) (U : Config N n) (A : Form1 N n) (R : Form2 N n)
    (u : Site n → GLN) :
    bondProduct (gradientCoeff a (U.gauge u) (AdF1 u A)) (AdF2 u R) =
      AdF1 u (bondProduct (gradientCoeff a U A) R) :=
  bondProduct_gauge (gradientCoeff_gauge a U A u) R

/-- **The commutator part of the Hessian is gauge covariant** (Supplement
`prop:two-run-gradients`), for every gauge transformation with invertible values. -/
theorem bondProduct_hessCommCoeff_gauge (U : Config N n) (A : Form1 N n) (R : Form2 N n)
    (u : Site n → GLN) :
    bondProduct (hessCommCoeff (U.gauge u) (AdF1 u A)) (AdF2 u R) =
      AdF1 u (bondProduct (hessCommCoeff U A) R) :=
  bondProduct_gauge (hessCommCoeff_gauge U A u) R

end Gauge

/-! ### The average of `2`-forms -/

open RegularAverages LatticePaths in
/-- The staircase transport of Supplement `eq:two-form-average` from `x` to `z` carries the gauge at
`x` to the gauge at `z`. -/
theorem uG_gauge {n : ℕ} [NeZero n] (U : Config N n) (u : Site n → GLN) (h : ℕ) (x z : Site n) :
    uG (U.gauge u) x h z = u x * uG U x h z * (u z)⁻¹ := by
  have hc := chain_endpt_stair x (AxialReference.rep x h z) [0, 1, 2, 3] 0
  rw [ofs_zero, zero_add, offs_perm _ (List.Perm.refl _), StraightExtension.ofs_rep] at hc
  rw [uG, uG, RegularAverages.hol_gauge U u _ x hc.1, hc.2]

open MultiscaleAverages in
/-- **The average of `2`-forms is gauge covariant** (Supplement `eq:two-form-average`), for every
gauge transformation with invertible values: the average at `y` carries the gauge at the centre of
the block of `y`. -/
theorem Q2step_gauge_apply {h m k j : ℕ} (U : Config N (nn h m k j))
    (u : Site (nn h m k j) → GLN) (F : Form2 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Q2step h m k j (U.gauge u) (AdF2 u F) μ ν y =
      Ad (u (up h m k j y)) (Q2step h m k j U F μ ν y) := by
  simp only [Q2step_apply, meanTransport, AdF2, uG_gauge, Ad_gauge, Ad_smul, Ad_sum]

/-! ### The transposed lift in a flat gauge -/

open Lattices SequenceAverages MultiscaleAverages in
/-- The third entry of the source map in Supplement `eq:divergence-source-map` uses the
transposed torus lift of `lem:form-lift`(iv), in the indices of the two sequences. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsLocalShift.firstFormLiftT_eq {A : SeqDom}
    (s : A.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))
    (p : Form1 N (SequenceAverages.N0 s.fine)) :
    firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U p = s.torusLiftT U p :=
  MultiscaleAverages.firstFormLiftT_eq (h := hS A) (m := A.mT) (k := A.k) U p

open MultiscaleAverages LatticePaths Transports in
/-- **The transposed lift between the finest lattices is covariant** at a site of run A when the
links of its box are near `1` in the new gauge (Supplement `lem:form-lift`(iv)). -/
theorem firstFormLiftT_gauge_of_near [NeZero N] {h m k : ℕ} (hn : 4 * h + 4 ≤ nn h m (k + 1) 0)
    {U : Config N (nn h m (k + 1) 0)} {u : Site (nn h m (k + 1) 0) → GLN} (hu : ∀ z, IsU (u z))
    (y : Site (nn h m (k + 1) 1)) {a : ℝ} (ha : 0 ≤ a)
    (hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * a) ≤ 1)
    (hU : ∀ b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))),
      IsU (U.gauge u b.1 b.2) ∧ ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ a)
    (g : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) :
    firstFormLiftT (U.gauge u) (AdF1 u g) μ (y.cast (nn_succ_succ h m k 0)) =
      Ad (u (up h m (k + 1) 0 y)) (firstFormLiftT U g μ (y.cast (nn_succ_succ h m k 0))) := by
  rw [firstFormLiftT_apply_cast, firstFormLiftT_apply_cast]
  exact straightLiftT_gauge_of_near (k := k + 1) (Nat.succ_pos k) hn hu y ha hs hU g μ

namespace TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths Transports

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

variable (hG ν) in
/-- **The transposed lift in a flat gauge** (Supplement `lem:form-lift`(iv), as it is used in
`prop:two-run-gradients`): in a flat gauge with constant `δ ≤ c`, the transpose `𝓛ᵀ` is covariant at
the sites whose distance to the boundary of the ball is at least `6a_0`. -/
theorem exists_firstFormLiftT_gauge_of_isFlatGauge :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A)) {R δ : ℝ} {u},
      T.IsFlatGauge x₀ R δ u → δ ≤ c → ∀ x, dist (T.A.ef x) (T.A.ef x₀) + 6 * a0 T.A ≤ R →
      ∀ (g : Form1 N (SequenceAverages.N0 T.shift.fine)) (μ : Fin 4),
        firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) (T.quadB.U.gauge u) (AdF1 u g) μ x =
          AdF1 (u ∘ T.fineBase) (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k)
            T.quadB.U g) μ x := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL₀ : (0 : ℝ) < 2 * ((ν.L - 1) / 2 : ℕ) + 1 := by positivity
  refine ⟨(4096 * Real.sqrt N * (2 * ((ν.L - 1) / 2 : ℕ) + 1) ^ 2 * 4)⁻¹, by positivity, ?_⟩
  intro T x₀ R δ u hflat hδ x hx g μ
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at hδ hL₀
  have ha₀ := a0_pos T.A
  have hδ₀ : 0 ≤ δ := hflat.nonneg (by linarith [dist_nonneg (x := T.A.ef x) (y := T.A.ef x₀)])
  have hq : a0 T.shift.fine / T.spacing ≤ 1 := (div_le_one T.spacing_pos).2 T.a0_fine_le_spacing
  have hq₀ : 0 ≤ a0 T.shift.fine / T.spacing := div_nonneg (a0_pos _).le T.spacing_pos.le
  have hL₁ : 2 * hS T.A + 1 = T.A.L := (L_eq T.A).symm
  have hnear {z} (hz : z ∈ siteBox (T.fineBase x) (5 * (2 * hS T.A + 1))) :
      dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ R := by
    refine (dist_triangle _ (T.A.ef x) _).trans ((add_comm _ _).trans_le (le_trans ?_ hx))
    rw [mem_siteBox, hL₁] at hz
    rw [T.dist_fine_ef_ef, ← IsLocalShift.L_mul_a0_fine (s := T.shift), ← mul_assoc]
    gcongr
    · exact (a0_pos _).le
    · exact_mod_cast hz.trans (Nat.mul_le_mul_right _ (by norm_num))
  have hs : 4096 * Real.sqrt N * (2 * hS T.A + 1) ^ 2 * (4 * (δ * (a0 T.shift.fine / T.spacing)))
      ≤ 1 := by
    rw [← mul_assoc, ← le_inv_mul_iff₀ (by positivity), mul_one]
    exact (mul_le_of_le_one_right hδ₀ hq).trans hδ
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hh : 1 ≤ hS T.A := by have := T.twelve_le_L; omega
  have hmem (κ z) : T.quadB.U.gauge u κ z ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (hflat.mem _) (T.gauge _ _))
      (G.carrier.inv_mem (hflat.mem _))
  rw [fineBase_cast] at hnear
  have key := firstFormLiftT_gauge_of_near (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    (four_mul_add_four_le_nn hh T.A.one_le_mT (Nat.succ_pos _)) (U := T.quadB.U) (u := u)
    (fun z ↦ G.unitary _ (hflat.mem z)) y (mul_nonneg hδ₀ hq₀) hs
    (fun b hb ↦ ⟨G.unitary _ (hmem _ _), hflat.fine _ _ (hnear (mem_bondsIn.1 hb).1)⟩) g μ
  rw [AdF1, Function.comp_apply, fineBase_cast]
  -- Match the gauge on `N0 T.shift.fine` with the one on `nn` before evaluating the lift.
  convert! key using 3

variable (hG ν) in
/-- Covariance in a flat gauge for the torus lift of Supplement `lem:form-lift`(iv), in the
indices of the two runs used for the local products in `prop:two-run-gradients`. -/
theorem exists_torusLiftT_gauge_of_isFlatGauge :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A)) {R δ : ℝ} {u},
      T.IsFlatGauge x₀ R δ u → δ ≤ c → ∀ x, dist (T.A.ef x) (T.A.ef x₀) + 6 * a0 T.A ≤ R →
      ∀ (g : Form1 N (SequenceAverages.N0 T.shift.fine)) (μ : Fin 4),
        T.shift.torusLiftT (T.quadB.U.gauge u) (AdF1 u g) μ x =
          AdF1 (u ∘ T.fineBase) (T.shift.torusLiftT T.quadB.U g) μ x := by
  obtain ⟨c, hc, H⟩ := exists_firstFormLiftT_gauge_of_isFlatGauge hG ν
  refine ⟨c, hc, fun T x₀ _ _ _ hflat hδ x hx g μ ↦ ?_⟩
  rw [← T.shift.firstFormLiftT_eq, ← T.shift.firstFormLiftT_eq]
  exact H T x₀ hflat hδ x hx g μ

end TwoRunStep

end CoreLean.WilsonLoop
