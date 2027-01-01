module

public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.RepresentationExtension

/-!
# Complexified covariance

[WL] `lem:complexified-covariance`: let `F` be a holomorphic function of the pairs `q = (𝐔, 𝐉)` on
the bonds of `X`, with values in the linear maps of the space of a representation `π` of `G`, on a
set `𝒟` invariant under the small gauge transformations with values in `G`, and let
`F(q^v) = π(v(x)) F(q) π(v(x'))⁻¹` for these.  Then the same law holds for a gauge transformation
`u_1` with values in `G^c` which a continuous path `u_t`, with `u_0 = 1` and `q^{u_t} ∈ 𝒟`, joins to
the identity.  At complex elements `π` is read through its holomorphic extension to `G^c`
(`UnitaryRep.complexified`).

## Main definitions

* `CoreLean.WilsonLoop.PairOn.IsGaugeCovariant`: the covariance law
  `F(q^v) = π(v(x)) F(q) π(v(x'))⁻¹` under the gauge transformations with values in `G`.

* `CoreLean.WilsonLoop.PairOn.IsLocallyGaugeInvariant`: the invariance of a set of pairs under the
  small gauge transformations with values in `G`.

## Main statements

* `CoreLean.GaugeGroup.eventually_exists_expU_eq`: the elements of `G^c` near `1` are the
  exponentials of the small elements of `𝔤^c`.
* `CoreLean.WilsonLoop.eventually_exists_eq_expU_mul`: along a continuous family `u` with values in
  `G^c`, `u_s = e^{iλ}u_t` with a small `λ` with values in `𝔤^c`, for `s` near `t`.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.exists_eq_gauge_expU`: `λ ↦ F(q^{e^{iλ}})` is
  holomorphic near `0`.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.exists_covariant_near`: the law for the small complex
  gauge transformations `e^{iλ}`.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.isLocallyConstant_covariant`:
  `π(u_t(x))⁻¹ F(q^{u_t}) π(u_t(x'))` is locally constant along a continuous family `u`.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.covariant_of_path`: **`lem:complexified-covariance`**.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.eq_of_path_of_eq_one`: the form
  `eq:base-point-invariance`, for `x = x'` and `u_1(x) = 1`.

## Implementation notes

* [WL] applies the identity theorem on a component of an open subset of `(G^c)^S`.  Here the law is
  proved near the identity at every pair of `𝒟`, from the points of `𝔤^S` (upstream's
  `RealPoints.real_points_near`), and `t ↦ π(u_t(x))⁻¹ F(q^{u_t}) π(u_t(x'))` is then locally
  constant, `π` being a homomorphism on `G^c`.  This is the route of upstream's
  `RetainedUnit.gauge_path`, which treats invariant scalar functions of the pairs of a sequence of
  lattices.
* [WL] takes `𝒟` open.  `PairOn.HolomorphicOn` asks for a holomorphic extension of `F` to an open
  subset of the manifold of the pairs which contains `𝒟`, so that this is not needed.
* [WL] takes `𝒟` invariant under all gauge transformations with values in `G`.  Only the small ones
  are used (`PairOn.IsLocallyGaugeInvariant`), so the lemma applies to the set `𝒮_n(U)` of
  `eq:space-of-step` about one configuration `U`.
* The conditions on the path are asked at the sites of `X` only.
* The lemma is stated as in [WL], for one matrix-valued function of the pair and one pair of sites
  `x, x'`.  The insertions of the dressed loops are tensor-valued, over several intervals, and
  depend on outer variables which a gauge transformation moves too (`IsCovariantInsertion`).  For
  one interval and the outer variables zero the lemma is used in
  `PairOn.HolomorphicOn.norm_le_of_path` ([WL] `prop:one-carried`).

## References

* [WL] `lem:complexified-covariance`, `eq:complexified-covariance`, `eq:base-point-invariance`.
* Core, the proof of `thm:fluctuation-integral`, "Complex gauge transformations".
-/

@[expose] public section

open Set Filter Topology Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### The elements of `G^c` near the identity -/

/-- **The elements of `G^c` near `1` are the exponentials of the small elements of `𝔤^c`** (Core
`def:group`(i), `lem:logarithm`). -/
theorem GaugeGroup.eventually_exists_expU_eq {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : Matrix (Fin N) (Fin N) ℂ in 𝓝 1, ∀ V ∈ G.complexified, (V : Matrix _ _ ℂ) = W →
      ∃ Y ∈ G.lieC, ‖Y‖ < δ ∧ V = expU (I • Y) := by
  have hsmall : ∀ᶠ W : Matrix (Fin N) (Fin N) ℂ in 𝓝 1, ‖W - 1‖ < min (1 / 2) (δ / 2) :=
    mem_of_superset (Metric.ball_mem_nhds 1 (by positivity)) fun _ ↦ mem_ball_iff_norm.1
  filter_upwards [G.eventually_logM_mem_lieC_of_mem_complexified, hsmall] with W hlog hW V hV hVW
  have h1 : ‖W - 1‖ < 1 / 2 := hW.trans_le (min_le_left _ _)
  refine ⟨-I • LogM W, (G.lieCSubmodule G.lieInput_of_compactSpace).smul_mem _ (hlog V hV hVW),
    ?_, Units.ext ?_⟩
  · rw [norm_smul, norm_neg, norm_I, one_mul]
    linarith [RegularAverages.norm_LogM_le h1.le, hW.trans_le (min_le_right _ _)]
  · rw [expU_val, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, exp_LogM (by linarith), hVW]

/-- **A continuous family of complex gauge transformations moves by small exponentials**: if `u_s`
has values in `G^c` on `X` and is continuous at `t`, then `u_s = e^{iλ} u_t` on `X` for `s` near
`t`, with a field `λ` with values in `𝔤^c` and `‖λ‖ < δ`. -/
theorem WilsonLoop.eventually_exists_eq_expU_mul {N n : ℕ} [NeZero n] {G : GaugeGroup N}
    [CompactSpace G.carrier] {X : Finset (Site n)} {T : Type*} [TopologicalSpace T]
    {u : T → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : T}
    (hu : ∀ s, ∀ y ∈ X, u s y ∈ G.complexified)
    (huc : ∀ y ∈ X, ContinuousAt (fun s ↦ (u s y : Matrix (Fin N) (Fin N) ℂ)) t) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∃ l : Site n → Matrix (Fin N) (Fin N) ℂ, (∀ y, l y ∈ G.lieC) ∧ ‖l‖ < δ ∧
      ∀ y ∈ X, u s y = expU (I • l y) * u t y := by
  classical
  have hchart (y : Site n) (hy : y ∈ X) : ∀ᶠ s in 𝓝 t,
      ∃ Y ∈ G.lieC, ‖Y‖ < δ ∧ u s y * (u t y)⁻¹ = expU (I • Y) := by
    have h1 : Tendsto (fun s ↦ (u s y : Matrix (Fin N) (Fin N) ℂ) * ((u t y)⁻¹).val)
        (𝓝 t) (𝓝 1) := by
      rw [← Units.mul_inv (u t y)]
      exact (huc y hy).tendsto.mul_const _
    filter_upwards [h1.eventually (G.eventually_exists_expU_eq hδ)] with s hs
    exact hs _ (G.complexified.mul_mem (hu s y hy) (G.complexified.inv_mem (hu t y hy))) rfl
  filter_upwards [(eventually_all_finset X).2 hchart] with s hs
  choose! Y hY hYn hYe using hs
  -- `λ = Y` on `X` and `0` elsewhere
  refine ⟨fun y ↦ if y ∈ X then Y y else 0, fun y ↦ ?_, (pi_norm_lt_iff hδ).2 fun y ↦ ?_,
    fun y hy ↦ ?_⟩
  · by_cases hy : y ∈ X
    · simpa only [ite_eq_left hy] using hY y hy
    · simpa only [ite_eq_right hy] using GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · by_cases hy : y ∈ X
    · simpa only [ite_eq_left hy] using hYn y hy
    · simpa only [ite_eq_right hy, norm_zero] using hδ
  · beta_reduce
    rw [ite_eq_left hy, ← hYe y hy, inv_mul_cancel_right]

namespace WilsonLoop.PairOn

variable {N n d : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transform of a pair by `e^{iλ}` is an entire function of `λ`. -/
theorem analyticAt_toAmbient_gauge_expU (q : PairOn N X) (l : Site n → Mat) :
    AnalyticAt ℂ (fun l : Site n → Mat ↦ (q.gauge fun y ↦ expU (I • l y)).toAmbient) l := by
  have hproj (y : Site n) : AnalyticAt ℂ (fun l : Site n → Mat ↦ l y) l :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) y).analyticAt l
  have hexp (y : Site n) := analyticAt_expU_I_smul (hproj y)
  have hinv (y : Site n) := analyticAt_expU_I_smul_inv (hproj y)
  exact (AnalyticAt.pi fun b ↦ ((hexp _).mul analyticAt_const).mul (hinv _)).prod
    (AnalyticAt.pi fun b ↦ ((hexp _).mul analyticAt_const).mul (hinv _))

/-- **The covariance law** `F(q^v) = π(v(x)) F(q) π(v(x'))⁻¹` for the pairs `q` of `𝒟` and the gauge
transformations `v` with values in `G`: the hypothesis of [WL] `lem:complexified-covariance`. -/
def IsGaugeCovariant (π : UnitaryRep G d) (x x' : Site n) (D : Set (PairOn N X))
    (F : PairOn N X → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ v : GaugeTransform G.carrier n, ∀ q ∈ D, F (GaugeTransform.map G.carrier.subtype v • q) =
    (π (v x) : Matrix (Fin d) (Fin d) ℂ) * F q * (π (v x')⁻¹ : Matrix (Fin d) (Fin d) ℂ)

variable (G) in
/-- **A set of pairs which is invariant under the small gauge transformations with values in `G`**:
with a pair `p` it contains the transforms `p^{e^{iλ}}` for the `λ` with values in `𝔤` near `0`.
This is what [WL] `lem:complexified-covariance` uses of the invariance of its set; the set
`𝒮_n(U)` of `eq:space-of-step` about one configuration `U` has this property, and is not invariant
under all gauge transformations. -/
def IsLocallyGaugeInvariant (D : Set (PairOn N X)) : Prop :=
  ∀ p ∈ D, ∀ᶠ l : Site n → Mat in 𝓝 0, (∀ y, l y ∈ G.lie) → (p.gauge fun y ↦ expU (I • l y)) ∈ D

/-- The transform by `e^{iλ}`, `λ` with values in `𝔤`, is the action of a gauge transformation with
values in `G`. -/
theorem exists_map_smul_eq_gauge_expU (p : PairOn N X) {l : Site n → Mat}
    (hl : ∀ y, l y ∈ G.lie) : ∃ v : GaugeTransform G.carrier n,
      (∀ y, v y = ⟨expU (I • l y), GaugeGroup.expU_I_smul_mem (hl y)⟩) ∧
        GaugeTransform.map G.carrier.subtype v • p = p.gauge fun y ↦ expU (I • l y) :=
  ⟨.ofFun _, fun _ ↦ rfl, rfl⟩

/-- A gauge invariant set is invariant under the small gauge transformations. -/
theorem IsGaugeInvariant.isLocallyGaugeInvariant {D : Set (PairOn N X)}
    (hD : IsGaugeInvariant G D) : IsLocallyGaugeInvariant G D := fun p hp ↦
  .of_forall fun _ hl ↦ let ⟨v, _, hv⟩ := p.exists_map_smul_eq_gauge_expU hl; hv ▸ hD v p hp

/-- **`λ ↦ F(p^{e^{iλ}})` is holomorphic near `0`**, for a function `F` holomorphic on `𝒟` and a
pair `p` of `𝒟`: it agrees with a holomorphic function `K` where the transform lies in `𝒟`. -/
theorem HolomorphicOn.exists_eq_gauge_expU {D : Set (PairOn N X)}
    {F : PairOn N X → Matrix (Fin d) (Fin d) ℂ} (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G) {p : PairOn N X} (hp : p ∈ D) :
    ∃ (W : Set (Site n → Mat)) (K : (Site n → Mat) → Matrix (Fin d) (Fin d) ℂ),
      IsOpen W ∧ 0 ∈ W ∧ DifferentiableOn ℂ K W ∧
        ∀ l ∈ W, (p.gauge fun y ↦ expU (I • l y)) ∈ D →
          F (p.gauge fun y ↦ expU (I • l y)) = K l := by
  obtain ⟨O, hO, hDO, g, hg, hloc⟩ := hF
  obtain ⟨V, hV, H, hH, hgH⟩ := hloc p (hDc p hp) (hDO (mem_image_of_mem _ hp))
  -- the transform `Φ(λ)` of `p` by `e^{iλ}`, in the ambient coordinates
  let Φ : (Site n → Mat) → Ambient N X := fun l ↦ (p.gauge fun y ↦ expU (I • l y)).toAmbient
  have hΦ (l) : AnalyticAt ℂ Φ l := analyticAt_toAmbient_gauge_expU p l
  have hΦ0 : Φ 0 = p.toAmbient := by
    have : (fun y : Site n ↦ expU (I • (0 : Site n → Mat) y)) = (1 : Site n → GLN) :=
      funext fun y ↦ Units.ext (by simp)
    simp only [Φ, this, gauge_one]
  refine ⟨Φ ⁻¹' (interior V ∩ O), fun l ↦ H (Φ l), ?_, ?_, fun l hl ↦ ?_, fun l hl hlD ↦ ?_⟩
  · exact (isOpen_interior.inter hO).preimage
      (continuous_iff_continuousAt.2 fun l ↦ (hΦ l).continuousAt)
  · rw [mem_preimage, hΦ0]
    exact ⟨mem_interior_iff_mem_nhds.2 hV, hDO (mem_image_of_mem _ hp)⟩
  · exact ((hH.differentiableAt (mem_interior_iff_mem_nhds.1 hl.1)).comp l
      (hΦ l).differentiableAt).differentiableWithinAt
  · exact (hg hlD).symm.trans (hgH _ (hDc _ hlD) (interior_subset hl.1) hl.2)

variable [CompactSpace G.carrier] {D : Set (PairOn N X)}
  {F : PairOn N X → Matrix (Fin d) (Fin d) ℂ} {π : UnitaryRep G d} {x x' : Site n}

/-- **The covariance law near the identity**: at a pair `p` of `𝒟`, for the complex gauge
transformations `e^{iλ}` with small `λ` with values in `𝔤^c`. -/
theorem HolomorphicOn.exists_covariant_near (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G) (hD : IsLocallyGaugeInvariant G D)
    (hcov : IsGaugeCovariant π x x' D F) {p : PairOn N X} (hp : p ∈ D) :
    ∃ δ > 0, ∀ l : Site n → Mat, (∀ y, l y ∈ G.lieC) → ‖l‖ < δ →
      (p.gauge fun y ↦ expU (I • l y)) ∈ D →
        F (p.gauge fun y ↦ expU (I • l y)) =
          π.complexExp G.lieInput_of_compactSpace (l x) * F p *
            π.complexExp G.lieInput_of_compactSpace (-l x') := by
  set hG := G.lieInput_of_compactSpace
  obtain ⟨W, K, hW, hW0, hK, hval⟩ := hF.exists_eq_gauge_expU hDc hp
  have hproj (y : Site n) : Differentiable ℂ fun l : Site n → Mat ↦ l y := by fun_prop
  have hdiff : DifferentiableOn ℂ (fun l : Site n → Mat ↦
      K l - π.complexExp hG (l x) * F p * π.complexExp hG (-l x')) W :=
    hK.sub ((((π.differentiable_complexExp hG).comp (hproj x)).mul_const _).mul
      ((π.differentiable_complexExp hG).comp (hproj x').neg)).differentiableOn
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem (hW.mem_nhds hW0) (hD p hp))
  -- both sides agree for `λ` with values in `𝔤`
  obtain ⟨δ, hδ, h⟩ := RealPoints.real_points_near G G.isClosed_mats hW hdiff hW0
    (fun _ ↦ G.zero_mem_lie) hr fun l hl hlr ↦ by
      obtain ⟨v, hv, hvp⟩ := p.exists_map_smul_eq_gauge_expU hl
      have e : (v x')⁻¹ =
          ⟨expU (I • -l x'), GaugeGroup.expU_I_smul_mem (G.neg_mem_lie (hl x'))⟩ :=
        Subtype.ext (by simp [hv, expU_inv])
      obtain ⟨hlW, hlD⟩ := hrW (by rwa [Metric.mem_ball, dist_eq_norm])
      replace hlD := hlD hl
      have h := hcov v p hp
      rw [e, hv, hvp, ← π.complexExp_of_mem_lie hG (hl x),
        ← π.complexExp_of_mem_lie hG (G.neg_mem_lie (hl x'))] at h
      rw [sub_eq_zero, ← hval l hlW hlD, h]
  refine ⟨min δ r, lt_min hδ hr, fun l hl hln hlD ↦ ?_⟩
  have hlW : l ∈ W := (hrW (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hln.trans_le (min_le_right _ _))).1
  rw [hval l hlW hlD]
  exact sub_eq_zero.1 (h l hl (by rw [sub_zero]; exact hln.trans_le (min_le_left _ _)))

/-- **The law along a continuous family of complex gauge transformations**: if `u_t` is continuous
in `t` with values in `G^c` and `q^{u_t} ∈ 𝒟`, then `t ↦ π(u_t(x))⁻¹ F(q^{u_t}) π(u_t(x'))` is
locally constant. -/
theorem HolomorphicOn.isLocallyConstant_covariant (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G) (hD : IsLocallyGaugeInvariant G D)
    (hcov : IsGaugeCovariant π x x' D F) (hx : x ∈ X) (hx' : x' ∈ X) {q : PairOn N X}
    {T : Type*} [TopologicalSpace T] {u : T → Site n → GLN}
    (hu : ∀ t, ∀ y ∈ X, u t y ∈ G.complexified) (huc : ∀ y ∈ X, Continuous fun t ↦ (u t y : Mat))
    (huD : ∀ t, q.gauge (u t) ∈ D) :
    IsLocallyConstant fun t ↦ π.complexified ⟨u t x, hu t x hx⟩⁻¹ * F (q.gauge (u t)) *
      π.complexified ⟨u t x', hu t x' hx'⟩ := by
  set hG := G.lieInput_of_compactSpace
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hF.exists_covariant_near hDc hD hcov (huD t)
  filter_upwards [eventually_exists_eq_expU_mul hu (fun y hy ↦ (huc y hy).continuousAt) hδ]
    with s ⟨l, hl, hln, hls⟩
  have hus : q.gauge (u s) = (q.gauge (u t)).gauge fun y ↦ expU (I • l y) :=
    (gauge_congr hls q).trans (gauge_gauge _ _ q).symm
  -- `π(u_s(y)) = π_c(e^{iλ(y)}) π(u_t(y))` at the sites of `X`
  have hπ (y : Site n) (hy : y ∈ X) : π.complexified ⟨u s y, hu s y hy⟩ =
      π.complexExp hG (l y) * π.complexified ⟨u t y, hu t y hy⟩ := by
    rw [← π.complexified_expU hG (hl y) (GaugeGroup.expU_I_smul_mem_complexified (hl y)),
      ← map_mul]
    exact congrArg _ (Subtype.ext (hls y hy))
  have hπ' : π.complexified ⟨u s x, hu s x hx⟩⁻¹ * π.complexExp hG (l x) =
      π.complexified ⟨u t x, hu t x hx⟩⁻¹ := by
    have e : (⟨u s x, hu s x hx⟩ : G.complexified)⁻¹ *
        ⟨expU (I • l x), GaugeGroup.expU_I_smul_mem_complexified (hl x)⟩ =
          (⟨u t x, hu t x hx⟩ : G.complexified)⁻¹ :=
      Subtype.ext (by simp [hls x hx])
    rw [← π.complexified_expU hG (hl x) (GaugeGroup.expU_I_smul_mem_complexified (hl x)),
      ← map_mul, e]
  rw [hus, h l hl hln (hus ▸ huD s), hπ x' hx', ← hπ']
  calc _ = π.complexified ⟨u s x, hu s x hx⟩⁻¹ * π.complexExp hG (l x) * F (q.gauge (u t)) *
        (π.complexExp hG (-l x') * π.complexExp hG (l x')) *
          π.complexified ⟨u t x', hu t x' hx'⟩ := by simp only [mul_assoc]
    _ = _ := by rw [π.complexExp_neg_mul, mul_one]

/-- **Complexified covariance** ([WL] `lem:complexified-covariance`): let `F` be holomorphic on a
set `𝒟` of pairs with values in `G^c` and `𝔤^c` which is invariant under the small gauge
transformations with values in `G`, with `F(q^v) = π(v(x)) F(q) π(v(x'))⁻¹` for `q ∈ 𝒟` and all
gauge transformations `v` with values in `G`.  If `u_t`, `t ∈ [0, 1]`, is a
continuous path of gauge transformations with values in `G^c`, `u_0 = 1` and `q^{u_t} ∈ 𝒟`, then
`F(q^{u_1}) = π(u_1(x)) F(q) π(u_1(x'))⁻¹`. -/
theorem HolomorphicOn.covariant_of_path (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G) (hD : IsLocallyGaugeInvariant G D)
    (hcov : IsGaugeCovariant π x x' D F) (hx : x ∈ X) (hx' : x' ∈ X) {q : PairOn N X}
    {u : ℝ → Site n → GLN} (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ X, u t y ∈ G.complexified)
    (huc : ∀ y ∈ X, ContinuousOn (fun t ↦ (u t y : Mat)) (Icc 0 1)) (hu0 : ∀ y ∈ X, u 0 y = 1)
    (huD : ∀ t ∈ Icc (0 : ℝ) 1, q.gauge (u t) ∈ D) :
    F (q.gauge (u 1)) = π.complexified ⟨u 1 x, hu 1 (right_mem_Icc.2 zero_le_one) x hx⟩ * F q *
      π.complexified ⟨u 1 x', hu 1 (right_mem_Icc.2 zero_le_one) x' hx'⟩⁻¹ := by
  have h := (hF.isLocallyConstant_covariant hDc hD hcov hx hx' (T := Icc (0 : ℝ) 1)
    (u := fun t ↦ u t) (fun t ↦ hu t t.2)
    (fun y hy ↦ continuousOn_iff_continuous_domRestrict.1 (huc y hy))
    fun t ↦ huD t t.2).apply_eq_of_preconnectedSpace 1 0
  -- the value at `t = 0` is `F(q)`
  have e0 (y : Site n) (hy : y ∈ X) (h' : u 0 y ∈ G.complexified) :
      (⟨u 0 y, h'⟩ : G.complexified) = 1 := Subtype.ext (hu0 y hy)
  have eq0 : q.gauge (u 0) = q := (gauge_congr (u' := 1) hu0 q).trans (gauge_one q)
  simp only [Icc.coe_zero, Icc.coe_one, e0 x hx, e0 x' hx', eq0, inv_one, map_one, one_mul,
    mul_one] at h
  have hone (g : G.complexified) : π.complexified g * π.complexified g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [← h, mul_assoc, mul_assoc, hone, mul_one, ← mul_assoc, hone, one_mul]

/-- **Invariance under the complex gauge transformations which fix the base point** ([WL]
`eq:base-point-invariance`): `F(q^{u_1}) = F(q)` for a function `F` which transforms by
`F(q^v) = π(v(x)) F(q) π(v(x))⁻¹` and a path `u_t` as in `HolomorphicOn.covariant_of_path` with
`u_1(x) = 1`. -/
theorem HolomorphicOn.eq_of_path_of_eq_one (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G) (hD : IsLocallyGaugeInvariant G D)
    (hcov : IsGaugeCovariant π x x D F)
    (hx : x ∈ X) {q : PairOn N X} {u : ℝ → Site n → GLN}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ X, u t y ∈ G.complexified)
    (huc : ∀ y ∈ X, ContinuousOn (fun t ↦ (u t y : Mat)) (Icc 0 1)) (hu0 : ∀ y ∈ X, u 0 y = 1)
    (huD : ∀ t ∈ Icc (0 : ℝ) 1, q.gauge (u t) ∈ D) (hux : u 1 x = 1) :
    F (q.gauge (u 1)) = F q := by
  have e : (⟨u 1 x, hu 1 (right_mem_Icc.2 zero_le_one) x hx⟩ : G.complexified) = 1 :=
    Subtype.ext hux
  rw [hF.covariant_of_path hDc hD hcov hx hx hu huc hu0 huD, e, inv_one, map_one, one_mul, mul_one]

end WilsonLoop.PairOn

end CoreLean
