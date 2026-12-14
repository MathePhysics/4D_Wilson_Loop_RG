import CoreLean.RetainedUnitPairSum
import CoreLean.UnitInverseReal
import CoreLean.WilsonLoop.Core.CurrentLinearPart
import CoreLean.WilsonLoop.Core.LevelGaugeAverage
import CoreLean.WilsonLoop.Core.UnitGaugeFixing
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SumNormSub

/-!
# The gauge-fixing map of the unit lattice: `𝐆^{(2)}(B) = |A B|²`

The gauge-fixing form of the unit lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:unit-gauge-fixing`) is

`𝐆^{(2)}(B) = Σ_{y ∈ Γ_{n+1}} Σ_{x ∈ B^1(y) \ {y}} tr B̃(y, x)²`,

with `B̃(y, x)` the linear part of `(1/i) log ((e^{iB} V)(y, x) V(y, x)⁻¹)` (`def:unit-form`(i),
`unitTransportLin`).  At a field `V` whose transports are real (`V` with values in `G` and the
quotients of the holonomies of the paths of the blocks near `1`, or `V = 1`), `B̃(y, x)` maps the
forms with values in `𝔤` to `𝔤`, and `𝐆^{(2)}` is the square of the norm of the real linear map

`A : B ↦ (B̃(y, x))_{y ∈ Γ_{n+1}, x ∈ B^1(y) \ {y}}`

from the `𝔤`-valued `ℓ²` `1`-forms of the unit lattice to the `𝔤`-valued `ℓ²` functions on the
pairs `(y, x)`: the gauge fixing `A` of Supplement `S-prop:current-terms`(b), whose Gram operator
`AᵀA` enters `Γ_O = Cᵀ (Δ_{j,O} + AᵀA) C` (`IsGaugeFixedParametrisation`).  The scalar product of
`𝔤` is `Re tr X^* Y` with the normalised trace (`LieSpace.inner_def`), the trace of
`eq:unit-gauge-fixing`, so that no constant enters: `𝐆^{(2)}(B) = |A B|²`.

At the trivial field `B̃(y, x)` is the mean of the path sums along the paths of `𝐆(y, x)`
(`unitTransportLin_oneC`), and on a gradient `B = D λ` every path sum is `λ(x) - λ(y)`: the
gauge fixing reads the gauge parameters through their differences to the centres of the blocks
(Core, the proof of `lem:unit-form-trivial`(ii): "`B̄(y, x) = λ(x) - λ(y) = 0` for
`x ∈ B^1(y)`").  On the gauge parameters with mean zero on the blocks (the kernel of the block
average `P̃_j`, `levelGaugeAverage`) the Gram form is then
`|A D λ|² = a⁻² Σ_y (Σ_{x ∈ B(y)} |λ(x)|² + L⁴ |λ(y)|²)`, at the spacing `a` of `D`.

## Main definitions

* `CoreLean.WilsonLoop.IsRealUnitTransports G L V ys`: the linear parts `B̃(y, x)` of the
  transports of the blocks of `ys` map the forms with values in `𝔤` to `𝔤`.
* `CoreLean.WilsonLoop.unitGaugeFixingMap hG L V ys`: the real linear map `A`,
  `B ↦ (proj B̃(y, x) B)_{(y, x)}`, from `L2 hG (Fin 4 × Site (L * m))` to
  `L2 hG (ys × blockPtsNonCentre L)`.

## Main statements

* `CoreLean.WilsonLoop.isRealUnitTransports_oneC`: the transports of the trivial field are real.
* `CoreLean.WilsonLoop.exists_isRealUnitTransports`: so are those of a field with values in `G`
  whose quotients of the paths of the blocks are near `1` (upstream's `Btil_mem_lie`).
* `CoreLean.WilsonLoop.unitGaugeForm_valForm1L2`: **`𝐆^{(2)}(B, B') = ⟨A B, A B'⟩`** at real
  transports, and `unitGaugeForm_valForm1L2_self`: `𝐆^{(2)}(B) = |A B|²`.
* `CoreLean.RelativeAverage.BsumL_Dfine_oneC`: the sum of a gradient along a connected path is
  the difference of the values at its ends.
* `CoreLean.WilsonLoop.unitTransportLin_oneC_Dfine`: `B̃(y, x)(dλ) = λ(x) - λ(y)` at `V = 1`.
* `CoreLean.WilsonLoop.unitGaugeFixingMap_oneC_covariantDerivative`:
  `(A D_a λ)(y, x) = a⁻¹ (λ(x) - λ(y))` at `V = 1`, for the covariant derivative `D_a` at the
  spacing `a`.
* `CoreLean.WilsonLoop.norm_unitGaugeFixingMap_oneC_covariantDerivative_sq`: the Gram form on the
  gauge parameters with mean zero on the blocks.

## Implementation notes

* **Forms on all bonds.**  As `unitGaugeForm`, `A` is defined on all the `1`-forms of the unit
  lattice; in a step `B` is supported on `𝖻(𝒪)`, and on the torus `𝖻(𝕋)` is every bond.
* **A total definition.**  The values of `A` are projected onto `𝔤` (`LieSpace.proj`), as those of
  the constraint (`unitConstraint`); where the transports are real the projection changes nothing
  (`val_unitGaugeFixingMap_apply`).
* **The pairs `(y, x)`** are indexed by `ys × blockPtsNonCentre L`, the index set of the double sum
  of `unitGaugeForm`; upstream's `RetainedUnit.PairsP` indexes the same pairs on the lattices
  `nn h m k (n + 1)` of its tower only.

## References

* Core `def:unit-form`(i), `eq:unit-gauge-fixing`, `def:group`(ii), `lem:unit-form-trivial` and
  its proof, `def:block-paths`.
* Supplement `S-prop:current-terms` (step (b)).
-/

open Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The sum of a gradient along a path -/

namespace RelativeAverage

open LatticePaths

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **The value of a gradient on a bond**, with the sign of its orientation, is the difference of
the values at its ends: `(dλ)(b) = λ(b_+) - λ(b_-)`, the gradient `dλ` being the covariant
difference `Dfine` at the trivial field. -/
theorem bondL_Dfine_oneC (lam : Site n → Mat) (b : Bond n) :
    bondL b (Dfine oneC lam) = lam b.plus - lam b.site := by
  obtain ⟨z, μ, s⟩ := b
  cases s
  · change -(Dfine oneC lam μ (z - unit n μ)) = lam (z - unit n μ) - lam z
    simp [Dfine, oneC]
  · change Dfine oneC lam μ z = lam (z + unit n μ) - lam z
    simp [Dfine, oneC]

/-- **The sum of a gradient along a connected path** is the difference of the values at its ends:
`(dλ)(γ) = λ(γ_+) - λ(γ_-)`, the gradient being the covariant difference `Dfine` at the trivial
field. -/
theorem BsumL_Dfine_oneC (lam : Site n → Mat) :
    ∀ (γ : List (Bond n)) (z : Site n), Chain z γ →
      BsumL γ (Dfine oneC lam) = lam (endpt z γ) - lam z
  | [], z, _ => by simp [BsumL, endpt]
  | b :: γ, z, ⟨hb, hγ⟩ => by
    rw [BsumL_cons, add_apply, BsumL_Dfine_oneC lam γ b.plus hγ,
      bondL_Dfine_oneC, endpt, hb]
    abel

end RelativeAverage

namespace WilsonLoop

open GaugeGroup RelativeAverage BlockPaths LatticePaths

/-! ### Real transports -/

/-- **The transports of the blocks of `ys` are real** (Core `def:unit-form`(i)): for `y ∈ ys`
and every point `x` of the block, `B̃(y, x)` maps the forms with values in `𝔤` to `𝔤`.  It holds at
the trivial field (`isRealUnitTransports_oneC`) and at the fields with values in `G` whose
quotients of the paths of the blocks are near `1` (`exists_isRealUnitTransports`); then
`𝐆^{(2)}` is the square of the norm of the gauge-fixing map (`unitGaugeForm_valForm1L2_self`). -/
def IsRealUnitTransports {m : ℕ} (G : GaugeGroup N) (L : ℕ) (V : Config N (L * m))
    (ys : Finset (Site m)) : Prop :=
  ∀ y ∈ ys, ∀ (x : blockPts L) (B : Form1 N (L * m)), (∀ μ z, B μ z ∈ G.lie) →
    unitTransportLin L V y x B ∈ G.lie

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {L : ℕ} {V : Config N (L * m)}
  {ys : Finset (Site m)}

include hG in
/-- **The transports of the trivial field are real**: `B̃(y, x)` is the mean of the path sums of `B`
(`unitTransportLin_oneC`, upstream's `WalkFamilies.btil_oneC_mem_lie`). -/
theorem isRealUnitTransports_oneC [NeZero N] [NeZero (L * m)] :
    IsRealUnitTransports G L oneC ys :=
  fun y _ x _ hB ↦ WalkFamilies.btil_oneC_mem_lie hG (scaleSite L y) (L / 2) x hB

/-- **The transports of a field with values in `G` are real where the quotients of the paths of
the blocks are near `1`** (upstream's `RetainedUnit.Btil_mem_lie`): there is `r > 0`, depending on
`G` only, such that the transports of the blocks of `ys` are real at every configuration `V` with
values in `G` whose quotients `V(Γ_i) V(Γ_0)⁻¹` of the paths of `𝐆(y, x)`, `y ∈ ys`, lie within `r`
of `1`. -/
theorem exists_isRealUnitTransports [NeZero N] (hGc : IsClosed G.mats) :
    ∃ r > (0 : ℝ), ∀ {m L : ℕ} [NeZero (L * m)] (V : Config N (L * m)) (ys : Finset (Site m)),
      LatticeKappa.IsGField G V →
      (∀ y ∈ ys, ∀ x i, ‖((quotG V (scaleSite L y) (L / 2) x i : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Mat) - 1‖ < r) →
      IsRealUnitTransports G L V ys := by
  obtain ⟨r, hr, h⟩ := RetainedUnit.Btil_mem_lie G hGc
  exact ⟨r, hr, fun V ys hV hq y hy x B hB ↦ h V hV _ x B hB (hq y hy x)⟩

/-! ### The gauge-fixing map -/

variable (L V ys)

/-- **The gauge-fixing map of the unit lattice** (Core `def:unit-form`(i),
`eq:unit-gauge-fixing`; Supplement `S-prop:current-terms`(b)): the real linear map
`A : B ↦ (B̃(y, x) B)_{y ∈ ys, x ∈ B^1(y) \ {y}}` from the `𝔤`-valued `ℓ²` `1`-forms of the unit
lattice to the `𝔤`-valued `ℓ²` functions on the pairs `(y, x)`, the values projected onto `𝔤`
(`LieSpace.proj`), which changes nothing where the transports are real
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

/-- **Where the transports are real, the gauge-fixing map is `B̃(y, x)` itself**: the projection
onto `𝔤` does not change its values. -/
theorem val_unitGaugeFixingMap_apply (hV : IsRealUnitTransports G L V ys)
    (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) (p : ys × blockPtsNonCentre L) :
    LieSpace.val ((unitGaugeFixingMap hG L V ys f).ofLp p) =
      unitTransportLin L V p.1 p.2 (LieSpace.valForm1L2 hG _ f) := by
  rw [ofLp_unitGaugeFixingMap_apply,
    LieSpace.proj_eq_mk (hV _ p.1.2 _ _ (LieSpace.valForm1L2_apply_mem f)), LieSpace.val_mk]

/-- **The polar form of `𝐆^{(2)}` is the scalar product of the gauge-fixing map** (Core
`eq:unit-gauge-fixing`): where the transports are real,
`Σ_{y ∈ ys} Σ_{x ≠ y} tr B̃(y, x) B̃'(y, x) = ⟨A B, A B'⟩` for the forms `B`, `B'` with values in
`𝔤`, with the normalised trace of the scalar product of `𝔤` (`LieSpace.ntr_val_mul_val`). -/
theorem unitGaugeForm_valForm1L2 (hV : IsRealUnitTransports G L V ys)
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

/-- **`eq:unit-gauge-fixing`: `𝐆^{(2)}(B) = |A B|²`** where the transports are real, for the forms
`B` with values in `𝔤`. -/
theorem unitGaugeForm_valForm1L2_self (hV : IsRealUnitTransports G L V ys)
    (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    unitGaugeForm L V ys (LieSpace.valForm1L2 hG _ f) (LieSpace.valForm1L2 hG _ f) =
      ((‖unitGaugeFixingMap hG L V ys f‖ ^ 2 : ℝ) : ℂ) := by
  rw [unitGaugeForm_valForm1L2 hG hV, real_inner_self_eq_norm_sq]

/-! ### The gauge fixing of the gradients at the trivial field -/

variable (L)

/-- **`B̃(y, x)` of a gradient at the trivial field** (Core, the proof of
`lem:unit-form-trivial`(ii): "`B̄(y, x) = λ(x) - λ(y)`"): `B̃(y, x)(dλ) = λ(x) - λ(y)`, `x` read as
the point `L y + (x - ⌊L/2⌋)` of the unit lattice; every path of `𝐆(y, x)` is a connected path from
`L y` to `x` (`chain_endpt_stair`), along which the sum of `dλ` telescopes
(`BsumL_Dfine_oneC`). -/
theorem unitTransportLin_oneC_Dfine [NeZero (L * m)] (y : Site m) (x : blockPts L)
    (lam : Form0 N (L * m)) :
    unitTransportLin L oneC y x (Dfine oneC lam) =
      lam (ofs (scaleSite L y) (offP (L / 2) x)) - lam (scaleSite L y) := by
  have hpath (i : Fin (nG (L / 2) x)) : bsG (N := N) (scaleSite L y) (L / 2) x i (Dfine oneC lam) =
      lam (ofs (scaleSite L y) (offP (L / 2) x)) - lam (scaleSite L y) := by
    obtain ⟨hc, he⟩ := chain_endpt_stair (scaleSite L y) (offP (L / 2) x)
      (ordG (L / 2) x (enumG (L / 2) x i)) 0
    rw [ofs_zero] at hc he
    rw [zero_add, offs_perm _ (ordG_perm (L / 2) x _)] at he
    rw [bsG, BsumL_Dfine_oneC lam _ _ hc, he]
  have hn : ((nG (L / 2) x : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (card_ords_pos _).ne'
  rw [unitTransportLin_oneC, smul_apply, sum_apply,
    Finset.sum_congr rfl fun i _ ↦ hpath i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]

variable {L}

/-- **The gauge fixing of a gauge direction at the trivial field** (Supplement
`S-prop:current-terms`(b); Core, the proof of `lem:unit-form-trivial`(ii)): for the covariant
derivative `D_a` at the trivial field at the real spacing `a`, `(A D_a λ)(y, x) =
a⁻¹ (λ(x) - λ(y))`, `x` read as the point `L y + (x - ⌊L/2⌋)` of the unit lattice. -/
theorem unitGaugeFixingMap_oneC_covariantDerivative [NeZero (L * m)] (a : ℝ)
    (lam : LieSpace.L2 hG (Site (L * m))) (p : ys × blockPtsNonCentre L) :
    (unitGaugeFixingMap hG L oneC ys (covariantDerivative hG (a : ℂ) oneC lam)).ofLp p =
      a⁻¹ • (lam.ofLp (ofs (scaleSite L p.1) (offP (L / 2) p.2)) - lam.ofLp (scaleSite L p.1)) := by
  have hD : LieSpace.valForm1L2 hG _ (covariantDerivative hG (a : ℂ) oneC lam) =
      ((a⁻¹ : ℝ) : ℂ) • Dfine oneC (LieSpace.valL2 hG _ lam) := by
    rw [covariantDerivative, LieSpace.compressForm01L2, LinearMap.comp_apply, LinearMap.comp_apply,
      LieSpace.valForm1L2_projForm1L2_of_mem fun μ z ↦ ?_]
    · rw [LinearMap.restrictScalars_apply, MultiscaleAverages.D0L_eq_smul_Dfine, Complex.ofReal_inv]
    · exact MultiscaleAverages.D0L_mem_lie hG (fun _ _ ↦ G.carrier.one_mem) a
        (LieSpace.valL2_apply_mem lam) μ z
  rw [ofLp_unitGaugeFixingMap_apply, hD, map_smul, unitTransportLin_oneC_Dfine, Complex.coe_smul,
    LieSpace.valL2_apply, LieSpace.valL2_apply, ← map_sub, ← map_smul, LieSpace.proj_val]

/-- **The Gram form of the gauge fixing on the gauge parameters with mean zero on the blocks**
(Supplement `S-prop:current-terms`(b), item (v) of the reduction of
`eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`): at the trivial field, for
the covariant derivative `D_a` at the real spacing `a` and a `𝔤`-valued `0`-form `λ` whose mean
on the block of every `y ∈ ys` vanishes,
`|A D_a λ|² = a⁻² Σ_{y ∈ ys} (Σ_{x ∈ B(y)} |λ(x)|² + |B(y)| |λ(y)|²)`, with `|B(y)| = L⁴` points
in a block of odd side `L`.  It is not a multiple of `|λ|²`: the gauge fixing of the Core is not an
isometry up to a constant on the kernel of the block average. -/
theorem norm_unitGaugeFixingMap_oneC_covariantDerivative_sq [NeZero (L * m)] (a : ℝ)
    (lam : LieSpace.L2 hG (Site (L * m)))
    (hlam : ∀ y ∈ ys, ∑ x : blockPts L, lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x)) = 0) :
    ‖unitGaugeFixingMap hG L oneC ys (covariantDerivative hG (a : ℂ) oneC lam)‖ ^ 2 =
      (a ^ 2)⁻¹ * ∑ y ∈ ys, (∑ x : blockPts L,
        ‖lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x))‖ ^ 2 +
        Fintype.card (blockPts L) * ‖lam.ofLp (scaleSite L y)‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, ← Finset.sum_coe_sort ys, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [unitGaugeFixingMap_oneC_covariantDerivative, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, inv_pow]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (blockPtsNonCentre L) fun x ↦
      ‖lam.ofLp (ofs (scaleSite L y) (offP (L / 2) x)) - lam.ofLp (scaleSite L y)‖ ^ 2,
    ← Finset.card_univ, ← Finset.sum_norm_sub_sq_of_sum_eq_zero (hlam y y.2), blockPtsNonCentre,
    Finset.sum_filter_of_ne fun x _ hx ↦ ?_]
  rintro (h : offP (L / 2) x = 0)
  simp [h, ofs_zero] at hx

end WilsonLoop

end CoreLean
