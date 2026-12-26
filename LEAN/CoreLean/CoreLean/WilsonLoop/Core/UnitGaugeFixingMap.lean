module

public import CoreLean.RetainedUnitPairSum
public import CoreLean.UnitInverseReal
public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.Core.UnitFormBridge
public import CoreLean.WilsonLoop.Core.UnitFormLie
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing
public import CoreLean.WilsonLoop.Core.UnitTransportGauge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SumNormSub
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsNearOne

/-!
# The gauge-fixing map of the unit lattice: `𝐆^{(2)}(B) = |A B|²`

The gauge-fixing form of the unit lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:unit-gauge-fixing`) is

`𝐆^{(2)}(B) = Σ_{y ∈ Γ_{n+1}} Σ_{x ∈ B^1(y) \ {y}} tr B̃(y, x)²`,

with `B̃(y, x)` the linear part of `(1/i) log ((e^{iB} V)(y, x) V(y, x)⁻¹)` (`def:unit-form`(i),
`unitTransportLin`).  At a field `V` whose transports preserve `𝔤` (`V` with values in `G` and
the quotients of the holonomies of the paths of the blocks near `1`, or `V = 1`), `B̃(y, x)` maps
the forms with values in `𝔤` to `𝔤`, and `𝐆^{(2)}` is the square of the norm of the real linear map

`A : B ↦ (B̃(y, x))_{y ∈ Γ_{n+1}, x ∈ B^1(y) \ {y}}`

from the `𝔤`-valued `ℓ²` `1`-forms of the unit lattice to the `𝔤`-valued `ℓ²` functions on the
pairs `(y, x)`: the gauge fixing `A` of Supplement `S-prop:current-terms`(b), whose Gram operator
`AᵀA` enters `Γ_O = Cᵀ (Δ_{j,O} + AᵀA) C` (`IsGaugeFixedParametrisation`).  The scalar product of
`𝔤` is `Re tr X^* Y` with the normalised trace (`LieSpace.inner_def`), the trace of
`eq:unit-gauge-fixing`, so that no constant enters: `𝐆^{(2)}(B) = |A B|²`.

On a gauge direction `B = D_V λ`, `B̃(y, x) B = Ad_{V(y, x)} λ(x) - λ(y)`
(`RetainedUnit.Btil_Dfine`, by the covariance of the transports); at the trivial field this is
`λ(x) - λ(y)`, every path sum of a gradient being the difference of its ends: the gauge fixing
reads the gauge parameters through their differences to the centres of the blocks
(Core, the proof of `lem:unit-form-trivial`(ii): "`B̄(y, x) = λ(x) - λ(y) = 0` for
`x ∈ B^1(y)`").  On the gauge parameters with mean zero on the blocks (the kernel of the block
average `P̃_j`, `levelGaugeAverage`) the Gram form is then
`|A D λ|² = a⁻² Σ_y (Σ_{x ∈ B(y)} |λ(x)|² + |B(y)| |λ(y)|²)`, at the spacing `a` of `D`, with
`|B(y)| = (2 ⌊L/2⌋ + 1)⁴` points in a block (`L⁴` for the odd `L` of the source).  At a general
field `V` with transports in `G` the same holds covariantly, with `λ(x)` transported to `y` by
`Ad_{V(y, x)}`, on the kernel of the block average `Q'(V)`
(`RelativeAverage.blockAvg`), and the Gram form is the same expression, independent of `V`.  On the
axial slice of the source, the `ω` which vanish at the centres, it is `a⁻² Σ_y Σ_{x ≠ y} |ω(x)|²`.

## Main definitions

* `CoreLean.WilsonLoop.UnitTransportsPreserveLie G L V ys`: the linear parts `B̃(y, x)`,
  `y ∈ ys`, `x ≠ y`, of the transports of the blocks map the forms with values in `𝔤` to `𝔤`.
* `CoreLean.Config.HasBlockTransportsIn G L V ys`: the transports `V(y, x)` of the blocks of `ys`
  lie in `G`.
* `CoreLean.Config.IsBlockRegular G L V ys`: `V` has its values in `G` and the transports of the
  blocks of `ys` are holomorphic means which lie in `G`: the hypotheses of the Gram formulas.
* `CoreLean.WilsonLoop.unitGaugeFixingMap hG L V ys`: the real linear map `A`,
  `B ↦ (proj B̃(y, x) B)_{(y, x)}`, from `L2 hG (Fin 4 × Site (L * m))` to
  `L2 hG (ys × blockPtsNonCentre L)`.

## Main statements

* `CoreLean.WilsonLoop.unitTransportsPreserveLie_oneC`: the transports of the trivial field
  preserve `𝔤`.
* `CoreLean.WilsonLoop.exists_unitTransportsPreserveLie`: so do those of a field with values in
  `G` whose quotients of the paths of the blocks are near `1` (upstream's `Btil_mem_lie`), hence
  at every configuration with values in `G` near `1`
  (`eventually_unitTransportsPreserveLie_nhds_one`), and
  `exists_unitTransportsPreserveLie_of_regularField`: those of the averaged field `V^{(n)}` of a
  step at the points of `Ω_{n+1}` (upstream's `exists_Btil_mem_of_regularField`).
* `CoreLean.WilsonLoop.unitGaugeForm_valForm1L2`: **`𝐆^{(2)}(B, B') = ⟨A B, A B'⟩`** where the
  transports preserve `𝔤`, and `unitGaugeForm_valForm1L2_self`: `𝐆^{(2)}(B) = |A B|²`.
* `CoreLean.WilsonLoop.reFormL2Operator_unitGaugeForm`: **`M_gauge = Aᵀ A`** where the transports
  preserve `𝔤`: the operator of the real part of `𝐆^{(2)}` is the Gram operator of `A`.
* `CoreLean.Config.hasBlockTransportsIn_of_norm_quotG_sub_one_le`: the transports of a field with
  values in `G` whose quotients of the paths of the blocks lie within the Core's radius of the mean
  `ϱ_m` of `1` lie in `G`.
* `CoreLean.WilsonLoop.unitTransportLin_Dfine`: `B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`
  (`RetainedUnit.Btil_Dfine`), and `unitTransportLin_oneC_Dfine`: `λ(x) - λ(y)` at `V = 1`.
* `CoreLean.WilsonLoop.unitGaugeFixingMap_covariantDerivative`:
  `(A D_a λ)(y, x) = a⁻¹ (Ad_{V(y, x)} λ(x) - λ(y))`, for the covariant derivative `D_a` at `V`
  at the spacing `a`; `unitGaugeFixingMap_oneC_covariantDerivative` at `V = 1`.
* `CoreLean.WilsonLoop.norm_unitGaugeFixingMap_covariantDerivative_sq_eq_sum`: the Gram form on the
  gauge directions, `|A D_a λ|² = a⁻² Σ_y Σ_{x ≠ y} |Ad_{V(y, x)} λ(x) - λ(y)|²`.
* `CoreLean.WilsonLoop.norm_unitGaugeFixingMap_covariantDerivative_sq`: the Gram form on the
  kernel of the block average `Q'(V)`, which does not depend on `V`;
  `norm_unitGaugeFixingMap_oneC_covariantDerivative_sq` at `V = 1`.
* `CoreLean.WilsonLoop.norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero`: the Gram
  form on the axial slice of the source, the `ω` which vanish at the centres:
  `|A D_a ω|² = a⁻² Σ_y Σ_{x ≠ y} |ω(x)|²`.

## Implementation notes

* **Forms on all bonds.**  As `unitGaugeForm`, `A` is defined on all the `1`-forms of the unit
  lattice; in a step `B` is supported on `𝖻(𝒪)`, and on the torus `𝖻(𝕋)` is every bond.
* **A total definition.**  The values of `A` are projected onto `𝔤` (`LieSpace.proj`), as those of
  the constraint (`unitConstraint`); where the transports preserve `𝔤` the projection changes
  nothing
  (`val_unitGaugeFixingMap_apply`).
* **The pairs `(y, x)`** are indexed by `ys × blockPtsNonCentre L`, the index set of the double sum
  of `unitGaugeForm`; upstream's `RetainedUnit.PairsP` indexes the same pairs on the lattices
  `nn h m k (n + 1)` of its tower only.

## References

* Core `def:unit-form`(i), `eq:unit-gauge-fixing`, `def:group`(ii), `lem:unit-form-trivial` and
  its proof, `def:block-paths`.
* Supplement `S-prop:current-terms` (step (b)).
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open GaugeGroup RelativeAverage BlockPaths LatticePaths

/-! ### Transports that preserve `𝔤` -/

/-- **The transports of the blocks of `ys` preserve `𝔤`** (Core `def:unit-form`(i)): for `y ∈ ys`
and every point `x ≠ y` of the block, the point pairs of `eq:unit-gauge-fixing`, `B̃(y, x)` maps the
forms with values in `𝔤` to `𝔤`.  It holds at the trivial field
(`unitTransportsPreserveLie_oneC`), at the fields with values in `G` whose quotients of the paths
of the blocks are near `1` (`exists_unitTransportsPreserveLie`), and at the averaged field `V^{(n)}`
of a step at the points of `Ω_{n+1}` (`exists_unitTransportsPreserveLie_of_regularField`); then
`𝐆^{(2)}` is the square of the norm of the gauge-fixing map (`unitGaugeForm_valForm1L2_self`). -/
def UnitTransportsPreserveLie {m : ℕ} (G : GaugeGroup N) (L : ℕ) (V : Config N (L * m))
    (ys : Finset (Site m)) : Prop :=
  ∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L, ∀ B : Form1 N (L * m), (∀ μ z, B μ z ∈ G.lie) →
    unitTransportLin L V y x B ∈ G.lie

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {L : ℕ} {V : Config N (L * m)}
  {ys : Finset (Site m)}

include hG in
/-- **The transports of the trivial field preserve `𝔤`**: `B̃(y, x)` is the mean of the path sums
of `B` (`unitTransportLin_oneC`, upstream's `WalkFamilies.btil_oneC_mem_lie`). -/
theorem unitTransportsPreserveLie_oneC [NeZero N] [NeZero (L * m)] :
    UnitTransportsPreserveLie G L oneC ys :=
  fun y _ x _ _ hB ↦ WalkFamilies.btil_oneC_mem_lie hG (scaleSite L y) (L / 2) x hB

/-- **The transports of a field with values in `G` preserve `𝔤` where the quotients of the paths of
the blocks are near `1`** (upstream's `RetainedUnit.Btil_mem_lie`): there is `r > 0`, depending on
`G` only, such that the transports of the blocks of `ys` preserve `𝔤` at every configuration `V`
with values in `G` whose quotients `V(Γ_i) V(Γ_0)⁻¹` of the paths of `𝐆(y, x)`, `y ∈ ys`,
`x ≠ y`, lie within `r` of `1`. -/
theorem exists_unitTransportsPreserveLie [NeZero N] (hGc : IsClosed G.mats) :
    ∃ r > (0 : ℝ), ∀ {m L : ℕ} [NeZero (L * m)] (V : Config N (L * m)) (ys : Finset (Site m)),
      LatticeKappa.IsGField G V →
      (∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L, ∀ i,
        ‖((quotG V (scaleSite L y) (L / 2) x i : Matˣ) : Mat) - 1‖ < r) →
      UnitTransportsPreserveLie G L V ys := by
  obtain ⟨r, hr, h⟩ := RetainedUnit.Btil_mem_lie G hGc
  exact ⟨r, hr, fun V ys hV hq y hy x hx B hB ↦ h V hV _ x B hB (hq y hy x hx)⟩

open Filter in
/-- **The transports of a configuration with values in `G` near `1` preserve `𝔤`** (Core
`def:unit-form`(i), `eq:unit-gauge-fixing`): for a closed gauge group `G`, every configuration `V`
of the unit lattice near `1` with values in `G` has transports of the blocks of every set `ys` which
preserve `𝔤`.  At `V = 1` the quotients `V(Γ_i) V(Γ_0)⁻¹` of the paths of the blocks are `1`; they
are finitely many continuous functions of `V` (`RelativeAverage.continuous_quotG`), and near `1`
they lie within the radius of `exists_unitTransportsPreserveLie`. -/
theorem eventually_unitTransportsPreserveLie_nhds_one [NeZero N] (hGc : IsClosed G.mats) (L : ℕ)
    {m : ℕ} [NeZero (L * m)] (ys : Finset (Site m)) :
    ∀ᶠ V in 𝓝 (1 : Config N (L * m)), LatticeKappa.IsGField G V →
      UnitTransportsPreserveLie G L V ys := by
  obtain ⟨r, hr, h⟩ := exists_unitTransportsPreserveLie (G := G) hGc
  have hq (y : Site m) (x : Pts (L / 2)) (i : Fin (nG (L / 2) x)) :
      ∀ᶠ V in 𝓝 (1 : Config N (L * m)),
        ‖((quotG V (scaleSite L y) (L / 2) x i : Matˣ) : Mat) - 1‖ < r :=
    (continuous_quotG _ _ x i).continuousAt.eventually_norm_units_val_sub_one_lt
      (by simp [quotG, holG]) hr
  filter_upwards [(eventually_all_finset ys).2 fun y _ ↦
    (eventually_all_finset (blockPtsNonCentre L)).2 fun x _ ↦ eventually_all.2 (hq y x)]
    with V hV hGV
  exact h V ys hGV fun y hy x hx i ↦ hV y hy x hx i

open Lattices MultiscaleAverages SequenceAverages RetainedGauge in
/-- **The transports of the averaged field of a step preserve `𝔤` at the points of `Ω_{n+1}`**
(Core `def:unit-form`(i), `eq:unit-gauge-fixing`; `prop:relative-average`(i)): for a compact `G`
there is `a > 0`, depending on `L` and `G` only, such that for every sequence `S` of a step of the
order `n` with the scale factor `L`, every regular field `U ∈ 𝔘(α)` of the torus with
`0 ≤ α ≤ a` and every set `ys` of points `y` of `T^{(n+1)}` in `Ω_{n+1}` (for instance the layer
`Γ_{n+1}`, `stepLayerSites`), the transports of the blocks of `ys` preserve `𝔤` at
`V^{(n)} = M^n(U)`, read on the unit lattice of `T^{(n+1)}`.

The field `V^{(n)}` is `G`-valued with small quotients only near `Ω_{n+1}`, which is where
upstream's `exists_Btil_mem_of_regularField` reads it; `B̃(y, x)` is upstream's `Btil`
(`unitTransportLin_eq_Btil`, `scaleSite_eq_cast_up`, `Btil_cast`). -/
theorem exists_unitTransportsPreserveLie_of_regularField [NeZero N] [CompactSpace G.carrier]
    (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ {n : ℕ}, RetainedUnit.IsStepSequence S n L →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → α ≤ a → RegularField S hG U α →
      ∀ (e : nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1))
        (ys : Finset (Site (nn (hS S) S.mT S.k (n + 1)))),
        (∀ y ∈ ys, levelPoint S (n + 1) y ∈ S.Ω (n + 1)) →
        UnitTransportsPreserveLie G S.L ((averaged S U n).cast e) ys := by
  obtain ⟨a, ha, H⟩ := RetainedUnit.exists_Btil_mem_of_regularField hG L
  refine ⟨a, ha, fun S hSL n hstep U α hα hαa hU e ys hys y hy x _ B hB ↦ ?_⟩
  have key : ∀ h (_ : hS S = h) (x : Pts h),
      RetainedUnit.Btil (averaged S U n) (up (hS S) S.mT S.k n y) h x (Form1.cast e.symm B) ∈
        G.lie := by
    rintro h rfl x
    exact H S hSL hstep U hα hαa hU y (hys y hy) x _ fun μ z ↦ by
      rw [Form1.cast_apply_eq]
      exact hB _ _
  rw [unitTransportLin_eq_Btil, RetainedUnit.scaleSite_eq_cast_up hstep.lt_k e,
    show B = Form1.cast e (Form1.cast e.symm B) by rw [Form1.cast_cast, Form1.cast_rfl],
    RetainedUnit.Btil_cast]
  exact key _ (hS_eq_div_two S) x

/-! ### The gauge-fixing map -/

variable (L V ys)

/-- **The gauge-fixing map of the unit lattice** (Core `def:unit-form`(i),
`eq:unit-gauge-fixing`; Supplement `S-prop:current-terms`(b)): the real linear map
`A : B ↦ (B̃(y, x) B)_{y ∈ ys, x ∈ B^1(y) \ {y}}` from the `𝔤`-valued `ℓ²` `1`-forms of the unit
lattice to the `𝔤`-valued `ℓ²` functions on the pairs `(y, x)`, the values projected onto `𝔤`
(`LieSpace.proj`), which changes nothing where the transports preserve `𝔤`
(`val_unitGaugeFixingMap_apply`).  There `𝐆^{(2)}(B) = |A B|²` (`unitGaugeForm_valForm1L2_self`). -/
def unitGaugeFixingMap :
    LieSpace.L2 hG (Fin 4 × Site (L * m)) →ₗ[ℝ] LieSpace.L2 hG (ys × blockPtsNonCentre L) :=
  LieSpace.projL2 hG _ ∘ₗ
    (LinearMap.pi fun p : ys × blockPtsNonCentre L ↦
      (unitTransportLin L V p.1 p.2).toLinearMap.restrictScalars ℝ) ∘ₗ
    LieSpace.valForm1L2 hG (L * m)

variable {L V ys}

/-- The value of the gauge-fixing map at a pair `(y, x)`: `proj B̃(y, x) B`. -/
@[simp]
theorem ofLp_unitGaugeFixingMap_apply (f : LieSpace.L2 hG (Fin 4 × Site (L * m)))
    (p : ys × blockPtsNonCentre L) :
    (unitGaugeFixingMap hG L V ys f).ofLp p =
      LieSpace.proj hG (unitTransportLin L V p.1 p.2 (LieSpace.valForm1L2 hG _ f)) :=
  rfl

/-- **Where the transports preserve `𝔤`, the gauge-fixing map is `B̃(y, x)` itself**: the projection
onto `𝔤` does not change its values. -/
theorem val_unitGaugeFixingMap_apply (hV : UnitTransportsPreserveLie G L V ys)
    (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) (p : ys × blockPtsNonCentre L) :
    LieSpace.val ((unitGaugeFixingMap hG L V ys f).ofLp p) =
      unitTransportLin L V p.1 p.2 (LieSpace.valForm1L2 hG _ f) := by
  rw [ofLp_unitGaugeFixingMap_apply,
    LieSpace.proj_eq_mk (hV _ p.1.2 _ p.2.2 _ (LieSpace.valForm1L2_apply_mem f)), LieSpace.val_mk]

/-- **The polar form of `𝐆^{(2)}` is the scalar product of the gauge-fixing map** (Core
`eq:unit-gauge-fixing`): where the transports preserve `𝔤`,
`Σ_{y ∈ ys} Σ_{x ≠ y} tr B̃(y, x) B̃'(y, x) = ⟨A B, A B'⟩` for the forms `B`, `B'` with values in
`𝔤`, with the normalised trace of the scalar product of `𝔤` (`LieSpace.ntr_val_mul_val`). -/
theorem unitGaugeForm_valForm1L2 (hV : UnitTransportsPreserveLie G L V ys)
    (f g : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    unitGaugeForm L V ys (LieSpace.valForm1L2 hG _ f) (LieSpace.valForm1L2 hG _ g) =
      ((inner ℝ (unitGaugeFixingMap hG L V ys f) (unitGaugeFixingMap hG L V ys g) : ℝ) : ℂ) := by
  rw [unitGaugeForm_apply, PiLp.inner_apply, Complex.ofReal_sum, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort ys]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_coe_sort (blockPtsNonCentre L)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← LieSpace.ntr_val_mul_val, val_unitGaugeFixingMap_apply hG hV,
    val_unitGaugeFixingMap_apply hG hV]

/-- **`eq:unit-gauge-fixing`: `𝐆^{(2)}(B) = |A B|²`** where the transports preserve `𝔤`, for the
forms `B` with values in `𝔤`. -/
theorem unitGaugeForm_valForm1L2_self (hV : UnitTransportsPreserveLie G L V ys)
    (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    unitGaugeForm L V ys (LieSpace.valForm1L2 hG _ f) (LieSpace.valForm1L2 hG _ f) =
      ((‖unitGaugeFixingMap hG L V ys f‖ ^ 2 : ℝ) : ℂ) := by
  rw [unitGaugeForm_valForm1L2 hG hV, real_inner_self_eq_norm_sq]

/-- **`M_gauge = Aᵀ A`** (Core `eq:unit-gauge-fixing`): where the transports of the blocks preserve
`𝔤`, the operator of the real part of the gauge-fixing form `𝐆^{(2)}` on the `𝔤`-valued `ℓ²`
`1`-forms (`reFormL2Operator`) is the Gram operator of the gauge-fixing map `A`
(`unitGaugeForm_valForm1L2`). -/
theorem reFormL2Operator_unitGaugeForm [NeZero (L * m)] (hV : UnitTransportsPreserveLie G L V ys) :
    reFormL2Operator hG (unitGaugeForm L V ys) =
      (unitGaugeFixingMap hG L V ys).adjoint ∘ₗ unitGaugeFixingMap hG L V ys :=
  LinearMap.ext fun f ↦ ext_inner_right ℝ fun f' ↦ by
    rw [inner_reFormL2Operator_apply, unitGaugeForm_valForm1L2 hG hV, Complex.ofReal_re,
      LinearMap.comp_apply, LinearMap.adjoint_inner_left]

/-! ### Transports in `G` -/

variable (G L V ys) in
/-- **The transports of the blocks of `ys` lie in `G`** (Core `def:group-mean`(ii),
`lem:group-mean`, the clause on `G`): for `y ∈ ys` and every point `x` of the block,
`V(y, x) ∈ G`.  Then `Ad_{V(y, x)}` is an isometry of `𝔤` (`LieSpace.adIsometry`).  It holds at the
trivial field (`Config.hasBlockTransportsIn_oneC`) and at the fields with values in `G` whose
quotients of the paths of the blocks lie within the Core's radius `ϱ_m` of the mean of `1`
(`Config.hasBlockTransportsIn_of_norm_quotG_sub_one_le`); at the averaged configurations of the
levels it is a field of `MultiscaleAverages.IsRegularStep`. -/
def _root_.CoreLean.Config.HasBlockTransportsIn : Prop :=
  ∀ y ∈ ys, ∀ x, unitTransport L V y x ∈ G.carrier

/-- The transport `V(y, x)` of a block of `ys` lies in `G`. -/
theorem _root_.CoreLean.Config.HasBlockTransportsIn.mem (hT : V.HasBlockTransportsIn G L ys)
    {y : Site m} (hy : y ∈ ys) (x : blockPts L) : unitTransport L V y x ∈ G.carrier :=
  hT y hy x

/-- The transports of the trivial field are `1`, which lies in `G`. -/
theorem _root_.CoreLean.Config.hasBlockTransportsIn_oneC [NeZero (L * m)] :
    (oneC : Config N (L * m)).HasBlockTransportsIn G L ys := fun _ _ _ ↦ by
  rw [unitTransport_def, trans_oneC]
  exact G.carrier.one_mem

/-- **The condition is monotone in the set of sites.** -/
theorem _root_.CoreLean.Config.HasBlockTransportsIn.mono {ys' : Finset (Site m)}
    (hT : V.HasBlockTransportsIn G L ys) (h : ys' ⊆ ys) : V.HasBlockTransportsIn G L ys' :=
  fun _ hy x ↦ hT.mem (h hy) x

include hG in
/-- **The transports of a field with values in `G` lie in `G` where the quotients of the paths of
the blocks lie within the Core's radius of the mean** (Core `lem:group-mean`, the clause on `G`,
`def:group-mean`(i); `GaugeGroup.IsLogRadius.trans_mem_of_norm_quotG_sub_one_le`): for a number
`r_G = r` of `lem:logarithm`(ii), if the quotients `V(Γ_i) V(Γ_0)⁻¹` of the paths of `𝐆(y, x)`,
`y ∈ ys`, lie within `ϱ_m = min{2^{-10}, r_G/8}` of `1`, the transports of the blocks of `ys` lie
in `G`. -/
theorem _root_.CoreLean.Config.hasBlockTransportsIn_of_norm_quotG_sub_one_le [NeZero (L * m)]
    {r : ℝ} (hr : G.IsLogRadius r) (hV : LatticeKappa.IsGField G V)
    (hq : ∀ y ∈ ys, ∀ x i,
      ‖((quotG V (scaleSite L y) (L / 2) x i : Matˣ) : Mat) - 1‖ ≤ meanRadiusOf r) :
    V.HasBlockTransportsIn G L ys :=
  fun y hy x ↦ hr.trans_mem_of_norm_quotG_sub_one_le hG hV (hq y hy x)

variable (G L V ys) in
/-- **The regularity of a field on the blocks of `ys`** (Core `def:unit-form`, `def:group-mean`,
`lem:group-mean`; Supplement `S-prop:current-terms`(b)): `V` has its values in `G`, and the
transports `V(y, x)` from the points `L y`, `y ∈ ys`, are holomorphic and covariant means
(`Config.HasBlockMeanTransports`) which lie in `G` (`Config.HasBlockTransportsIn`).  These are the
hypotheses of the Gram formulas of the gauge fixing (`unitGaugeFixingMap_covariantDerivative`).
They hold at the trivial field (`Config.isBlockRegular_oneC`) and, on the unit lattice of a level,
where the averaged configuration is regular at its step
(`ZeroCouplingSetting.isBlockRegular_levelUnitData_config`). -/
structure _root_.CoreLean.Config.IsBlockRegular [NeZero (L * m)] : Prop where
  /-- The field has its values in `G`. -/
  isGField : LatticeKappa.IsGField G V
  /-- The transports of the blocks of `ys` are holomorphic and covariant means. -/
  hasBlockMeanTransports : V.HasBlockMeanTransports L ys
  /-- The transports of the blocks of `ys` lie in `G`. -/
  hasBlockTransportsIn : V.HasBlockTransportsIn G L ys

/-- The trivial field is regular on every set of blocks. -/
theorem _root_.CoreLean.Config.isBlockRegular_oneC [NeZero (L * m)] :
    (oneC : Config N (L * m)).IsBlockRegular G L ys :=
  ⟨fun _ _ ↦ G.carrier.one_mem, fun _ _ ↦ goodAt_oneC _ _, Config.hasBlockTransportsIn_oneC⟩

/-- **The regularity is monotone in the set of sites.** -/
theorem _root_.CoreLean.Config.IsBlockRegular.mono [NeZero (L * m)] {ys' : Finset (Site m)}
    (hV : V.IsBlockRegular G L ys) (h : ys' ⊆ ys) : V.IsBlockRegular G L ys' :=
  ⟨hV.isGField, fun _ hy ↦ hV.hasBlockMeanTransports _ (h hy), hV.hasBlockTransportsIn.mono h⟩

/-! ### The gauge fixing of the gauge directions -/

variable (L)

/-- **`B̃(y, x)` of a gauge direction** (Core `def:unit-form`(i); the proof of
`prop:relative-average`(iv)): where the transports from `L y` are holomorphic and covariant
(`GoodAt`), `B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`, `x` read as the point
`L y + (x - ⌊L/2⌋)` of the unit lattice (`RetainedUnit.Btil_Dfine`). -/
theorem unitTransportLin_Dfine [NeZero (L * m)] {y : Site m}
    (hg : GoodAt V (scaleSite L y) (L / 2)) (x : blockPts L) (lam : Form0 N (L * m)) :
    unitTransportLin L V y x (Dfine V lam) =
      Ad (unitTransport L V y x) (lam (ofs (scaleSite L y) (offP (L / 2) x))) -
        lam (scaleSite L y) :=
  RetainedUnit.Btil_Dfine hg x lam

/-- **`B̃(y, x)` of a gradient at the trivial field** (Core, the proof of
`lem:unit-form-trivial`(ii): "`B̄(y, x) = λ(x) - λ(y)`"): `B̃(y, x)(dλ) = λ(x) - λ(y)`; the
transports of the trivial field are `1` (`trans_oneC`). -/
theorem unitTransportLin_oneC_Dfine [NeZero (L * m)] (y : Site m) (x : blockPts L)
    (lam : Form0 N (L * m)) :
    unitTransportLin L oneC y x (Dfine oneC lam) =
      lam (ofs (scaleSite L y) (offP (L / 2) x)) - lam (scaleSite L y) := by
  rw [unitTransportLin_Dfine L (goodAt_oneC _ _), unitTransport_def, trans_oneC, Ad_one]

variable {L}

/-- **The gauge fixing of a gauge direction** (Supplement `S-prop:current-terms`(b); Core, the
proof of `lem:unit-form-trivial`(ii)): at a field `V` regular on the blocks of `ys`
(`Config.IsBlockRegular`: values in `G`, transports from the points `L y`, `y ∈ ys`, holomorphic
and covariant and in `G`), for the covariant derivative `D_a` at `V` at the real
spacing `a`, `(A D_a λ)(y, x) = a⁻¹ (Ad_{V(y, x)} λ(x) - λ(y))`. -/
theorem unitGaugeFixingMap_covariantDerivative [NeZero (L * m)] (hV : V.IsBlockRegular G L ys)
    (a : ℝ)
    (lam : LieSpace.L2 hG (Site (L * m))) (p : ys × blockPtsNonCentre L) :
    (unitGaugeFixingMap hG L V ys (covariantDerivative hG (a : ℂ) V lam)).ofLp p =
      a⁻¹ • (LieSpace.adIsometry hG (hV.hasBlockTransportsIn.mem p.1.2 p.2)
        (lam.ofLp (ofs (scaleSite L p.1) (offP (L / 2) p.2))) - lam.ofLp (scaleSite L p.1)) := by
  have hD : LieSpace.valForm1L2 hG _ (covariantDerivative hG (a : ℂ) V lam) =
      ((a⁻¹ : ℝ) : ℂ) • Dfine V (LieSpace.valL2 hG _ lam) := by
    rw [covariantDerivative, LieSpace.compressForm01L2, LinearMap.comp_apply, LinearMap.comp_apply,
      LieSpace.valForm1L2_projForm1L2_of_mem fun μ z ↦ ?_]
    · rw [LinearMap.restrictScalars_apply, MultiscaleAverages.D0L_eq_smul_Dfine, Complex.ofReal_inv]
    · exact MultiscaleAverages.D0L_mem_lie hG hV.isGField a (LieSpace.valL2_apply_mem lam) μ z
  rw [ofLp_unitGaugeFixingMap_apply, hD, map_smul,
    unitTransportLin_Dfine L (hV.hasBlockMeanTransports _ p.1.2),
    Complex.coe_smul, LieSpace.valL2_apply, LieSpace.valL2_apply,
    ← LieSpace.val_adIsometry (hV.hasBlockTransportsIn.mem p.1.2 p.2)
      (lam.ofLp (ofs (scaleSite L p.1) (offP (L / 2) p.2))), ← map_sub, ← map_smul,
    LieSpace.proj_val]

/-- **The gauge fixing of a gauge direction at the trivial field**: `(A D_a λ)(y, x) =
a⁻¹ (λ(x) - λ(y))` (`unitGaugeFixingMap_covariantDerivative`). -/
theorem unitGaugeFixingMap_oneC_covariantDerivative [NeZero (L * m)] (a : ℝ)
    (lam : LieSpace.L2 hG (Site (L * m))) (p : ys × blockPtsNonCentre L) :
    (unitGaugeFixingMap hG L oneC ys (covariantDerivative hG (a : ℂ) oneC lam)).ofLp p =
      a⁻¹ • (lam.ofLp (ofs (scaleSite L p.1) (offP (L / 2) p.2)) - lam.ofLp (scaleSite L p.1)) := by
  rw [unitGaugeFixingMap_covariantDerivative hG Config.isBlockRegular_oneC]
  congr 2
  exact LieSpace.ext (by rw [LieSpace.val_adIsometry, unitTransport_def, trans_oneC, Ad_one])

/-- **The Gram form of the gauge fixing on the gauge directions** (Supplement
`S-prop:current-terms`(b)): at a field `V` with values in `G` whose transports from the points
`L y`, `y ∈ ys`, are holomorphic and covariant and lie in `G`, for the covariant derivative `D_a`
at `V` at the real spacing `a`,
`|A D_a λ|² = a⁻² Σ_{y ∈ ys} Σ_{x ∈ B(y) \ {y}} |Ad_{V(y, x)} λ(x) - λ(y)|²`
(`unitGaugeFixingMap_covariantDerivative`). -/
theorem norm_unitGaugeFixingMap_covariantDerivative_sq_eq_sum [NeZero (L * m)]
    (hV : V.IsBlockRegular G L ys) (a : ℝ) (lam : LieSpace.L2 hG (Site (L * m))) :
    ‖unitGaugeFixingMap hG L V ys (covariantDerivative hG (a : ℂ) V lam)‖ ^ 2 =
      (a ^ 2)⁻¹ * ∑ y : ys, ∑ x ∈ blockPtsNonCentre L,
        ‖LieSpace.adIsometry hG (hV.hasBlockTransportsIn.mem y.2 x)
            (lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x))) - lam.ofLp (scaleSite L y)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [unitGaugeFixingMap_covariantDerivative hG hV, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, inv_pow]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (blockPtsNonCentre L) fun x ↦
    ‖LieSpace.adIsometry hG (hV.hasBlockTransportsIn.mem y.2 x)
        (lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x))) - lam.ofLp (scaleSite L y)‖ ^ 2]

/-- **The Gram form of the gauge fixing on the kernel of the block average** (Supplement
`S-prop:current-terms`(b), for the gauge fixing of the residual gauge directions `ker P̃_j` of the
relative setting; library content off the path of `boundAndLimit`, which goes through the axial
slice of the plain setting, `norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero`):
at a field `V` with values in
`G` whose transports `V(y, x)` from the points `L y`, `y ∈ ys`, are holomorphic and covariant and
lie in `G`, for the covariant derivative `D_a` at `V` at the real spacing `a` and a `𝔤`-valued
`0`-form `λ` whose block average `Q'(V)λ` (Core `eq:block-average`, upstream's
`RelativeAverage.blockAvg`) vanishes at every `y ∈ ys`,
`|A D_a λ|² = a⁻² Σ_{y ∈ ys} (Σ_{x ∈ B(y)} |λ(x)|² + |B(y)| |λ(y)|²)`, with
`|B(y)| = (2 ⌊L/2⌋ + 1)⁴` points in a block (`L⁴` for odd `L`).  The right side does not depend on
`V`.  It is not a multiple of `|λ|²`: the gauge fixing of the Core is not an isometry up to a
constant on the kernel of the block average.

The transport `V(y, y)` of the centre is `1` (`RetainedUnit.trans_center`) and `Ad_{V(y, x)}` is an
isometry of `𝔤`, so that the sum over `x ≠ y` is the parallel axis theorem for the vectors
`Ad_{V(y, x)} λ(x)` of sum zero (`Finset.sum_norm_sub_sq_of_sum_eq_zero`).

`[NeZero N]` is inherited from upstream's `RetainedUnit.trans_center`, whose section declares it
without using it; it is to be removed once upstream omits it. -/
theorem norm_unitGaugeFixingMap_covariantDerivative_sq [NeZero N] [NeZero (L * m)]
    (hV : V.IsBlockRegular G L ys) (a : ℝ) (lam : LieSpace.L2 hG (Site (L * m)))
    (hlam : ∀ y ∈ ys, blockAvg V (LieSpace.valL2 hG _ lam) (scaleSite L y) (L / 2) = 0) :
    ‖unitGaugeFixingMap hG L V ys (covariantDerivative hG (a : ℂ) V lam)‖ ^ 2 =
      (a ^ 2)⁻¹ * ∑ y ∈ ys, (∑ x : blockPts L,
        ‖lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x))‖ ^ 2 +
        Fintype.card (blockPts L) * ‖lam.ofLp (scaleSite L y)‖ ^ 2) := by
  rw [norm_unitGaugeFixingMap_covariantDerivative_sq_eq_sum hG hV,
    ← Finset.sum_coe_sort ys]
  refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
  set v : blockPts L → LieSpace hG := fun x ↦
    LieSpace.adIsometry hG (hV.hasBlockTransportsIn.mem y.2 x)
      (lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x))) with hv_def
  have hv : ∑ x, v x = 0 := LieSpace.ext <| by
    simpa [v, map_sum, LieSpace.val_adIsometry, LieSpace.valL2_apply, unitTransport_def] using
      blockAvg_eq_zero_iff.1 (hlam y y.2)
  have hcentre (x : blockPts L) (hx : offP (L / 2) x = 0) : v x = lam.ofLp (scaleSite L y) :=
    LieSpace.ext <| by
      rw [hv_def, LieSpace.val_adIsometry, unitTransport_def, RetainedUnit.trans_center _ _ x hx,
        Ad_one, hx, ofs_zero]
  rw [blockPtsNonCentre, Finset.sum_filter_of_ne fun x _ hx ↦ ?_, ← Finset.card_univ,
    Finset.sum_norm_sub_sq_of_sum_eq_zero hv]
  · simp only [v, LinearIsometryEquiv.norm_map]
  · rintro (h : offP (L / 2) x = 0)
    have hc := hcentre x h
    simp only [hv_def] at hc
    simp [hc] at hx

/-- **The Gram form of the gauge fixing on the axial slice** (Supplement `S-prop:current-terms`(b):
the gauge directions `ω` "which vanish at the sites of `T^{(k+1)}` … shift the linear part
`B̃'(y, x)` … by `Ad(V^{(k)}(y, x)) ω(x)`, which is orthogonal at real `V^{(k)}`"): at a field `V`
with values in `G` whose transports from the points `L y`, `y ∈ ys`, are holomorphic and covariant
and lie in `G`, for the covariant derivative `D_a` at `V` at the real spacing `a` and a `𝔤`-valued
`0`-form `ω` which vanishes at the centres `L y`, `y ∈ ys`,
`|A D_a ω|² = a⁻² Σ_{y ∈ ys} Σ_{x ∈ B(y) \ {y}} |ω(x)|²`.

The source writes the shift as `-i Ad(V^{(k)}(y, x)) ω(x)`; the factor `i` is a source error: the
expression drops the `1/i` of Core `def:unit-form`(i), which the same sentence quotes.
`B̃(y, x)(D_V ω) = Ad_{V(y, x)} ω(x) - ω(y)` (`RetainedUnit.Btil_Dfine`), so that along
`u_t = e^{itω}`, where `B_t = -t D_V ω + O(t²)`, the shift is `-t Ad_{V(y, x)} ω(x)`, in `𝔤` at real
`V`.

This is the source's route, on the axial slice.  The Faddeev–Popov determinant of the levels is
taken on the kernel of the coarse gauge average instead, where it is constant by the block
rotation (`det_faddeevPopovOperator_levelBloch_eq`), so this lemma is not used there. -/
theorem norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero [NeZero (L * m)]
    (hV : V.IsBlockRegular G L ys) (a : ℝ) (ω : LieSpace.L2 hG (Site (L * m)))
    (hω : ∀ y ∈ ys, ω.ofLp (scaleSite L y) = 0) :
    ‖unitGaugeFixingMap hG L V ys (covariantDerivative hG (a : ℂ) V ω)‖ ^ 2 =
      (a ^ 2)⁻¹ * ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L,
        ‖ω.ofLp (ofs (scaleSite L y) (offP (L / 2) x))‖ ^ 2 := by
  rw [norm_unitGaugeFixingMap_covariantDerivative_sq_eq_sum hG hV,
    ← Finset.sum_coe_sort ys]
  simp only [hω _ (Subtype.prop _), sub_zero, LinearIsometryEquiv.norm_map]

/-- **The Gram form of the gauge fixing at the trivial field** on the gauge parameters with mean
zero on the blocks (`norm_unitGaugeFixingMap_covariantDerivative_sq` at `V = 1`). -/
theorem norm_unitGaugeFixingMap_oneC_covariantDerivative_sq [NeZero N] [NeZero (L * m)] (a : ℝ)
    (lam : LieSpace.L2 hG (Site (L * m)))
    (hlam : ∀ y ∈ ys, ∑ x : blockPts L, lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x)) = 0) :
    ‖unitGaugeFixingMap hG L oneC ys (covariantDerivative hG (a : ℂ) oneC lam)‖ ^ 2 =
      (a ^ 2)⁻¹ * ∑ y ∈ ys, (∑ x : blockPts L,
        ‖lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x))‖ ^ 2 +
        Fintype.card (blockPts L) * ‖lam.ofLp (scaleSite L y)‖ ^ 2) := by
  refine norm_unitGaugeFixingMap_covariantDerivative_sq hG Config.isBlockRegular_oneC a lam
    fun y hy ↦ blockAvg_eq_zero_iff.2 ?_
  simp only [trans_oneC, Ad_one, LieSpace.valL2_apply, ← map_sum, hlam y hy, map_zero]

end WilsonLoop

end CoreLean
