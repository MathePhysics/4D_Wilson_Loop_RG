module

public import CoreLean.RelativeAverageGaugeDir
public import CoreLean.RetainedUnitForm
public import CoreLean.RetainedUnitPairSum
public import CoreLean.SFCovariance
public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.SequenceMeanTransports
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpBlockSum

@[expose] public section

/-!
# The coarse gauge averages of the levels

Supplement `S-eq:linear-setting`: the exact decomposition of the one-loop factor asks, besides the
form `h`, the averages `Q` and the gauge actions `D`, `D̄`, for maps `P : Y → Ȳ` of the gauge
parameters with `P Pᵀ = 1` and `Q D = D̄ P` (`S-eq:covariance-of-average`).  With the linear parts
`Q(V)` of the relative averages, which the Supplement uses (`S-sec:symbols`, "The operators"), the
map `P` of one step is the average `Q'(V)` of the `0`-forms over the blocks
(`eq:block-average`, `(Q'(V)λ)(y) = L⁻⁴ Σ_{x ∈ B(y)} Ad_{V(Ly, x)} λ(x)`): Core
`prop:relative-average`(iv) gives `Q(V) D_V = L⁻¹ D_{M(V)} Q'(V)` in the units of the lattices
(`Supplement S-sec:symbols`, (i): `QD = D̄Q'`).  In the normalisation of the levels
(`Core/LevelOperators.lean`, "Units and normalisation") the coarse gauge average of the step `j` is
`P̃_j = L² Q'(M^j(U))`, and the hypotheses hold exactly:

* `P̃_j P̃_jᵀ = 1`, because the blocks partition `T^{(j)}` and the transports `Ad_{V(Ly, x)}` are
  isometries of `𝔤`, so that `Q'(V)` is `L⁻⁴` times a block sum of isometries over blocks of `L⁴`
  points (`PiLp.blockSum`), `Q'(V) Q'(V)ᵀ = L⁻⁸ · L⁴ = L⁻⁴` (`PiLp.blockSum_comp_adjoint`), and
  `P̃_j = L² Q'(V)`;
* `Q̃_j D̄_j = D̄_{j+1} P̃_j`, from `prop:relative-average`(iv) (upstream's
  `RelativeAverage.Qlin_D`).

Both need the averaged configuration `V = M^j(U)` to be regular at the step (`IsRegularStep`):
values in `G`, transports in `G`, and the conditions under which the relative average is
holomorphic and covariant (`GoodAt`, `LoopsGood`) and the average is upstream's `avgM`
(`LoopsIn`).  The composites over the steps follow (`seqComp_comp_of_comp_eq`,
`seqComp_comp_adjoint`).

## Main definitions

* `CoreLean.MultiscaleAverages.IsRegularStep G inN V`: the conditions near `1` at the coarse bonds
  of the step from a configuration `V` of the level `j`.
* `CoreLean.WilsonLoop.levelGaugeAverage hG h m k inN log U j`: **`P̃_j = L² Q'(M^j(U))`**, the
  coarse gauge average of the step `j`, from the `𝔤`-valued `0`-forms of `T^{(j)}` to those of
  `T^{(j+1)}`.

## Main statements

* `CoreLean.MultiscaleAverages.Qstep_D0L`: **`Q(V) D_V = D_{M(V)} Q'(V)`** at the spacings `a` and
  `a L` (Core `prop:relative-average`(iv)).
* `CoreLean.WilsonLoop.isIntertwiningMap_levelGaugeAverage`: `P̃_j` commutes with the translations
  which fix `M^j(U)`.
* `CoreLean.WilsonLoop.levelGaugeAverage_comp_adjoint`: **`P̃_j P̃_jᵀ = 1`**.
* `CoreLean.WilsonLoop.levelStep_comp_levelGaugeAction`: **`Q̃_j D̄_j = D̄_{j+1} P̃_j`**.
* `CoreLean.WilsonLoop.seqComp_levelGaugeAverage_comp_adjoint`,
  `CoreLean.WilsonLoop.seqComp_levelStep_comp_levelGaugeAction`: `P_j P_jᵀ = 1` and
  `Q_j D = D̄_j P_j` for the composites (`S-eq:covariance-of-average`).

## References

* Supplement `S-eq:linear-setting`, `S-eq:covariance-of-average`, `S-sec:symbols` ("The operators",
  (i)), `S-cor:one-step`.
* Core `prop:relative-average`(iv), `eq:block-average`, `def:relative-average-order`.
-/

open LinearMap
open CoreLean.MultiscaleAverages CoreLean.SequenceOperators CoreLean.RelativeAverage
  CoreLean.StraightExtension

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The regularity of a configuration of a level at its step** (Core `prop:relative-average`,
`def:average`): `V` has its values in `G`, and at every coarse bond `(L y, κ)` of the step from
`T^{(j)}` to `T^{(j+1)}` the transports `V(L y, x)` of the block lie in `G`, the relative average is
holomorphic and covariant (`GoodAt`, `LoopsGood`, the conditions of `RelativeAverage.Qlin_D`), and
the loops lie in the domain `inN` of the group mean, so that the average is upstream's `avgM`
(`LoopsIn`).  It holds at the averaged configurations of `U(B)` for `B` near `0`. -/
structure IsRegularStep (G : GaugeGroup N) (inN : GLN → Prop) (h : ℕ) {m k : ℕ} (j : ℕ)
    (V : Config N (nn h m k j)) : Prop where
  isGField : LatticeKappa.IsGField G V
  trans_mem (y : Site (nn h m k (j + 1))) (x : BlockPaths.Pts h) :
    trans V (up h m k j y) h x ∈ G.carrier
  goodAt (y : Site (nn h m k (j + 1))) : GoodAt V (up h m k j y) h
  loopsGood (y : Site (nn h m k (j + 1))) (κ : Fin 4) : LoopsGood V (up h m k j y) κ h
  loopsIn (y : Site (nn h m k (j + 1))) (κ : Fin 4) : LoopsIn inN V (up h m k j y) κ h

/-- **The covariant derivative as the scaled forward difference**: `D_V` at the spacing `a` is
`a⁻¹` times the difference `Dfine V` of spacing `1`. -/
theorem D0L_eq_smul_Dfine {n : ℕ} [NeZero n] (a : ℂ) (V : Config N n) (lam : Form0 N n) :
    D0L a V lam = a⁻¹ • Dfine V lam :=
  rfl

/-- **The linear part of the relative average after the covariant derivative** (Core
`prop:relative-average`(iv), `Q(V) D_V λ = D_{M(V)} Q'(V) λ`): at a configuration regular at the
step, `Q(V) D_V = D_{M(V)} Q'(V)` with the covariant derivative of `T^{(j)}` at the spacing `a` and
that of `T^{(j+1)}` at the spacing `a L` (`RelativeAverage.Qlin_D`), for every `0`-form. -/
theorem Qstep_D0L {inN : GLN → Prop} {log : GLN → Mat} {G : GaugeGroup N} (hj : j < k)
    {V : Config N (nn h m k j)} (hV : IsRegularStep G inN h j V)
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) (a : ℂ) (lam : Form0 N (nn h m k j)) :
    Qstep h m k j V (D0L a V lam) =
      D0L (a * (2 * h + 1 : ℕ)) (Mcfg h m k inN log j V) (QpStep h m k j V lam) := by
  funext κ y
  have hplus : cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) :=
    SFCov.ofs_up_single h m k j hj y κ
  rw [Qstep_apply, D0L_eq_smul_Dfine, ContinuousLinearMap.map_smul,
    Qlin_D (hV.goodAt y) (hplus ▸ hV.goodAt _) (hV.loopsGood y κ), D0L_eq_smul_Dfine, Pi.smul_apply,
    Pi.smul_apply, smul_smul, mul_inv]
  simp only [Dfine, QpStep_apply, Mcfg_apply_eq_avgM_of_loopsIn (hV.loopsIn y κ) hlog, hplus]

/-- **A block average of a `𝔤`-valued `0`-form with transports in `G` lies in `𝔤`** (Core
`eq:block-average`): `(2h + 1)⁻⁴ Σ_x Ad_{V(y, x)} λ(x)`, the `Ad_{V(y, x)}` preserving `𝔤`. -/
theorem _root_.CoreLean.RelativeAverage.blockAvg_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {r : ℕ}
    (hT : ∀ x, trans V y r x ∈ G.carrier) {lam : Form0 N n} (hlam : ∀ x, lam x ∈ G.lie) :
    blockAvg V lam y r ∈ G.lie := by
  rw [blockAvg, ← Nat.cast_pow]
  exact G.inv_natCast_smul_mem_lie (hG.sum_mem _ fun x _ ↦ G.Ad_mem_lie (hT x) (hlam _)) _

/-- **A block average of `𝔤`-valued `0`-forms with transports in `G` has values in `𝔤`.** -/
theorem QpStep_mem_lie {G : GaugeGroup N} (hG : G.LieInput) {V : Config N (nn h m k j)}
    (hT : ∀ y x, trans V (up h m k j y) h x ∈ G.carrier) {lam : Form0 N (nn h m k j)}
    (hlam : ∀ x, lam x ∈ G.lie) (y : Site (nn h m k (j + 1))) :
    QpStep h m k j V lam y ∈ G.lie := by
  rw [QpStep_apply]
  exact blockAvg_mem_lie hG (hT y) hlam

/-- **The operand `L² Q'(V)` of the coarse gauge average preserves `𝔤`** where the transports of
the blocks lie in `G` (`QpStep_mem_lie`): the condition under which its compression to `𝔤`
(`WilsonLoop.levelGaugeAverage`) is its restriction. -/
theorem smul_QpStep_valL2_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    {V : Config N (nn h m k j)} (hT : ∀ y x, trans V (up h m k j y) h x ∈ G.carrier)
    (f : GaugeGroup.LieSpace.L2 hG (Site (nn h m k j))) (y : Site (nn h m k (j + 1))) :
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • QpStep h m k j V).restrictScalars ℝ
      (GaugeGroup.LieSpace.valL2 hG _ f)) y ∈ G.lie := by
  rw [LinearMap.coe_restrictScalars, LinearMap.smul_apply, Pi.smul_apply, ← Nat.cast_pow]
  exact G.natCast_smul_mem_lie
    (QpStep_mem_lie hG hT (GaugeGroup.LieSpace.valL2_apply_mem f) y) _

/-- **The covariant derivative of a configuration with values in `G` maps the `𝔤`-valued
`0`-forms to `𝔤`-valued `1`-forms**, at a real spacing. -/
theorem D0L_mem_lie {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {V : Config N n}
    (hV : LatticeKappa.IsGField G V) (a : ℝ) {lam : Form0 N n} (hlam : ∀ x, lam x ∈ G.lie)
    (μ : Fin 4) (x : Site n) :
    D0L (a : ℂ) V lam μ x ∈ G.lie := by
  rw [D0L_eq_smul_Dfine, Pi.smul_apply, Pi.smul_apply, ← Complex.ofReal_inv]
  exact G.smul_mem_lie (hG.sub_mem (G.Ad_mem_lie (hV μ x) (hlam _)) (hlam x)) _

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup
open scoped LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) (h m k : ℕ)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))

/-- **The coarse gauge average `P̃_j` of the step `j`** (Supplement `S-eq:linear-setting`,
`S-cor:one-step`: the map `P̃ : Ȳ_j → Ȳ_{j+1}` with `P̃ P̃ᵀ = 1` and `Q̃ D̄_j = D̄_{j+1} P̃`): the
average `Q'(M^j(U))` of the `𝔤`-valued `0`-forms of `T^{(j)}` over the blocks (Core
`eq:block-average`, `SequenceOperators.QpStep`), compressed to `𝔤`, times `L²`, the factor of the
normalisation of the levels (`Core/LevelOperators.lean`).  The Supplement's §2.1 takes for `P̃` the
restriction to the coarse sites, which goes with the plain linearised average; the linear part of
the relative average, which it uses in `S-sec:symbols` and which `levelStep` is, goes with the
block average (`S-sec:symbols`, (i): `QD = D̄Q'`). -/
def levelGaugeAverage (j : ℕ) :
    LieSpace.L2 hG (Site (nn h m k j)) →ₗ[ℝ] LieSpace.L2 hG (Site (nn h m k (j + 1))) :=
  LieSpace.compressL2 hG
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • QpStep h m k j (Mpow h m k inN log U j)).restrictScalars ℝ)

variable {hG h m k inN log U}

/-! ### The translations -/

variable {H : Type*} [AddCommGroup H] (φ : ∀ j, H →+ Site (nn h m k j)) {K : Type*} [Group K]
  (ι : K →* Multiplicative H)

/-- **`P̃_j` intertwines the translations of the levels `j` and `j + 1`** (Supplement
`S-sec:symbols`, "Cosets"; `MultiscaleAverages.QpStep_translate`): if `M^j(U)` is fixed by the
translations `ι k` and they act on `T^{(j)}` through `L φ_{j+1} = φ_j`. -/
theorem isIntertwiningMap_levelGaugeAverage {j : ℕ} (hj : j < k)
    (hφ : ∀ g, up h m k j (φ (j + 1) g) = φ j g)
    (hV : ∀ k', translate (Mpow h m k inN log U j) (φ j (ι k').toAdd) = Mpow h m k inN log U j) :
    Representation.IsIntertwiningMap ((siteTranslationRep (φ j) hG).comp ι)
      ((siteTranslationRep (φ (j + 1)) hG).comp ι) (levelGaugeAverage hG h m k inN log U j) :=
  isIntertwiningMap_compressForm0L2 ι fun k' l ↦ by
    have e := QpStep_translate h m k hj (φ (j + 1) (ι k'⁻¹).toAdd) (Mpow h m k inN log U j) l
    rw [hφ, hV k'⁻¹] at e
    simp only [map_inv, toAdd_inv, map_neg, sub_neg_eq_add] at e
    simp only [LinearMap.coe_restrictScalars, LinearMap.smul_apply, add_comm (φ j _),
      add_comm (φ (j + 1) _), e]
    rfl

/-! ### `P̃_j P̃_jᵀ = 1` -/

/-- **`P̃_j` is a block sum of isometries** (`PiLp.blockSum`): at a configuration regular at the
step, `P̃_j = L⁻² Σ_{x ∈ B(y)} Ad_{V(Ly, x)}`, the blocks being indexed by
`(y, x) ↦ L y + x` (`RetainedUnit.blockDec_bijective`) and the transports `Ad_{V(Ly, x)}` being
isometries of `𝔤` (`LieSpace.adIsometry`). -/
theorem levelGaugeAverage_eq_smul_blockSum {j : ℕ} (hj : j < k)
    (hV : IsRegularStep G inN h j (Mpow h m k inN log U j)) :
    levelGaugeAverage hG h m k inN log U j =
      (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ • PiLp.blockSum
        (Equiv.ofBijective _ (RetainedUnit.blockDec_bijective h m k j hj))
        fun p ↦ LieSpace.adIsometry hG (hV.trans_mem p.1 p.2) := by
  refine LinearMap.ext fun f ↦ WithLp.ofLp_injective 2 <| funext fun y ↦ ?_
  have hL : (((2 * h + 1 : ℕ) : ℂ) ^ 2 * (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) =
      ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) := by
    push_cast
    field_simp
  simp only [levelGaugeAverage, LieSpace.compressL2_apply, LieSpace.ofLp_projL2_apply,
    LinearMap.coe_restrictScalars, LinearMap.smul_apply, Pi.smul_apply, QpStep_apply, blockAvg,
    smul_smul, hL, LinearMap.smul_apply, PiLp.smul_apply, PiLp.ofLp_blockSum_apply,
    Equiv.ofBijective_apply, LieSpace.valL2_apply]
  rw [Complex.coe_smul, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← LieSpace.proj_val (LieSpace.adIsometry hG (hV.trans_mem y x) _), LieSpace.val_adIsometry]

/-- **`P̃_j P̃_jᵀ = 1`** (Supplement `S-eq:linear-setting`, `P P^T = 1`, for the step `j`): at a
configuration regular at the step, `P̃_j = L⁻²` times a block sum of isometries over blocks of
`L⁴` points (`levelGaugeAverage_eq_smul_blockSum`), whose product with its adjoint is `L⁴`
(`PiLp.blockSum_comp_adjoint`). -/
theorem levelGaugeAverage_comp_adjoint {j : ℕ} (hj : j < k)
    (hV : IsRegularStep G inN h j (Mpow h m k inN log U j)) :
    levelGaugeAverage hG h m k inN log U j ∘ₗ (levelGaugeAverage hG h m k inN log U j).adjoint =
      LinearMap.id := by
  rw [levelGaugeAverage_eq_smul_blockSum hj hV, map_smulₛₗ, LinearMap.smul_comp,
    LinearMap.comp_smul, PiLp.blockSum_comp_adjoint, smul_smul, smul_smul,
    RetainedUnit.card_pts, starRingEnd_apply, star_trivial]
  rw [show (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ((2 * h + 1 : ℕ) : ℝ) ^ 4 = 1 by field_simp, one_smul]

/-! ### `Q̃_j D̄_j = D̄_{j+1} P̃_j` -/

/-- **`Q̃_j D̄_j = D̄_{j+1} P̃_j`** (Supplement `S-eq:covariance-of-average` for the step `j`, the
linearisation of the gauge covariance of the average; `S-sec:symbols`, (i)): at a configuration
regular at the step, on the domain `inN` of whose group mean `log` is the series, the step after
the coarse gauge action of the level `j` is the coarse gauge action of the level `j + 1` after the
coarse gauge average (`MultiscaleAverages.Qstep_D0L` at the spacing `a_j = L^j`, the factors `L²`
of `Q̃_j` and `P̃_j` being equal). -/
theorem levelStep_comp_levelGaugeAction {j : ℕ} (hj : j < k)
    (hV : IsRegularStep G inN h j (Mpow h m k inN log U j))
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) :
    levelStep hG h m k inN log U j ∘ₗ levelGaugeAction hG h m k inN log U j =
      levelGaugeAction hG h m k inN log U (j + 1) ∘ₗ levelGaugeAverage hG h m k inN log U j := by
  have hD : ∀ (f : LieSpace.L2 hG (Site (nn h m k j))) μ x,
      (D0L (((2 * h + 1 : ℕ) : ℂ) ^ j) (Mpow h m k inN log U j)).restrictScalars ℝ
        (LieSpace.valL2 hG _ f) μ x ∈ G.lie := fun f μ x ↦ by
    rw [← Nat.cast_pow, ← Complex.ofReal_natCast]
    exact D0L_mem_lie hG hV.isGField _ (LieSpace.valL2_apply_mem f) μ x
  rw [levelStep, levelGaugeAction, levelGaugeAction, covariantDerivative, covariantDerivative,
    levelGaugeAverage, ← LieSpace.compressForm01L2_comp_of_mapsTo _ hD,
    ← LieSpace.compressForm01L2_comp_compressL2_of_mapsTo _
      (smul_QpStep_valL2_mem_lie hG hV.trans_mem)]
  congr 1
  refine LinearMap.ext fun l ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.smul_apply,
    map_smul, Qstep_D0L hj hV hlog, pow_succ]
  rfl

/-! ### The composites -/

/-- **`P_j P_jᵀ = 1`** for the composite `P_j = P̃_{j-1} ⋯ P̃_0` of the coarse gauge averages
(Supplement `S-eq:linear-setting`, `S-cor:one-step`), at a configuration whose averaged
configurations `M^i(U)`, `i < j`, are regular at their steps. -/
theorem seqComp_levelGaugeAverage_comp_adjoint {j : ℕ} (hj : j ≤ k)
    (hV : ∀ i < j, IsRegularStep G inN h i (Mpow h m k inN log U i)) :
    seqComp (levelGaugeAverage hG h m k inN log U) j ∘ₗ
        (seqComp (levelGaugeAverage hG h m k inN log U) j).adjoint = LinearMap.id :=
  seqComp_comp_adjoint fun i hi ↦ levelGaugeAverage_comp_adjoint (by omega) (hV i hi)

/-- **`Q_j D = D̄_j P_j`** (Supplement `S-eq:covariance-of-average`): the composite of the steps
after the gauge action `D = D̄_0` of the fine lattice is the coarse gauge action of the level `j`
after the composite of the coarse gauge averages, at a configuration whose averaged
configurations `M^i(U)`, `i < j`, are regular at their steps (`levelStep_comp_levelGaugeAction`
composed over the steps). -/
theorem seqComp_levelStep_comp_levelGaugeAction {j : ℕ} (hj : j ≤ k)
    (hV : ∀ i < j, IsRegularStep G inN h i (Mpow h m k inN log U i))
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) :
    seqComp (levelStep hG h m k inN log U) j ∘ₗ levelGaugeAction hG h m k inN log U 0 =
      levelGaugeAction hG h m k inN log U j ∘ₗ seqComp (levelGaugeAverage hG h m k inN log U) j :=
  seqComp_comp_of_comp_eq fun i hi ↦ levelStep_comp_levelGaugeAction (by omega) (hV i hi) hlog

end WilsonLoop

end CoreLean
