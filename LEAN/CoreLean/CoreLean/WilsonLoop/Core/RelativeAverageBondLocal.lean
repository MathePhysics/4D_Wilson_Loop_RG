module

public import CoreLean.LevelsBridge
public import CoreLean.PairConcrete
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.RelativeAverageRef
public import CoreLean.WilsonLoop.Core.BondLocalMapComp

/-!
# The relative average of one step at `1` is bond-local

Core `prop:relative-average`(i), (viii) ("One function for all scales");
Supplement `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).  At the trivial configuration the
relative average of one step, `B ↦ (1/i) log 𝓜_1(B)(c)` at the bond `c = (y, y + Le_μ)`
(upstream's `RelativeAverage.relLog`), reads `B` only on the box of `c`, and it is the same
function of these values at every position and on every torus: that of the reference torus of
size `4h + 2` at its base point (`RelativeAverage.relAvg_reference`).  Read at the images `ι(y)`
of the sites `y` of a coarser torus, the map `b ↦ ((μ, y) ↦ (1/i) log 𝓜_1(b)(ι(y), μ))`
(`relLogOneStep`) is therefore a decimated bond-local map (`IsDecimatedBondLocalMap`): its slots
are the bonds `(ν, z)` of the reference torus, read at `(ν, ι(y) + z̃)`, `z̃ ∈ [-h, 3h + 1]⁴` the
integer representative of `z` (`AxialReference.rep`), and its coefficients are the relative
averages of the reference torus (`relLogOneCoeff`), analytic at `0`
(`RelativeAverage.relLog_analyticAt`) and vanishing there.

The dimensionless forms `B^{(j)}` of the sequence at `1` (upstream's `PairConcrete.Bseq`) are the
composites of `j` such steps, read at the images of `up : (ℤ/nn_{i+1})^4 → (ℤ/nn_i)^4`, which
scales the integer offsets by `2h + 1` (`MultiscaleAverages.isScaling_up`).  They are therefore
decimated bond-local maps of the fine form, with one stencil for all the tori (`bseqStencil`),
analytic at `0` (`isStencilOf_bseqStencil`, through `BondLocalMapStencil.IsStencilOf.comp`).

## Main definitions

* `relLogOneCoeff h`: the relative average at `1` of the reference torus at its base point, as a
  function of the values at the bonds of the reference torus.
* `relLogOneStep h ι`: the relative average of one step at `1`, read at the images under `ι`.
* `relLogStencil h`, `bseqStencil h j`: the stencils of the relative average of one step and of
  `B^{(j)}` at `1`.

## Main statements

* `isDecimatedBondLocalMap_relLogOneStep`: the relative average of one step at `1` is a
  decimated bond-local map.
* `analyticAt_relLogOneCoeff`, `contDiffAt_relLogOneCoeff`, `relLogOneCoeff_zero`: its
  coefficients are analytic at `0`, and vanish there.
* `MultiscaleAverages.isScaling_up`: the decimation `up` between the levels scales the offsets by
  `2h + 1`.
* `PairConcrete.Bseq_oneC_succ_apply`: `B^{(j+1)}` at `1` is the relative average of one step of
  `B^{(j)}`.
* `isStencilOf_relLogOneStep`, `isStencilOf_bseqStencil`: the relative average of one step and
  `B^{(j)}` at `1` have these stencils; `isRegular_relLogStencil`, `isRegular_bseqStencil`: they
  are analytic at `0` and vanish there.

## References

* Core (`BALABAN_CORE.tex`) `prop:relative-average`(i), (viii), `eq:relative-average`.
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
-/

@[expose] public section

open AddAction

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.RelativeAverage _root_.CoreLean.MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

attribute [local instance] AddAction.prodSnd

variable (h : ℕ)

/-- **The coefficients of the relative average of one step at `1`** (Core
`prop:relative-average`(viii), "One function for all scales"): the relative average
`(1/i) log 𝓜_1(B)(0, Le_μ)` at the base point of the reference torus of size `4h + 2`, as a
function of the values `Z` of `B` at the bonds `(ν, z)` of the reference torus. -/
def relLogOneCoeff (d : Fin 4 × Unit) (Z : Fin 4 × Site (4 * h + 2) → Mat) : Mat :=
  relLog (oneC : Config N (4 * h + 2)) (fun ν z ↦ Z (ν, z)) 0 d.1 h

/-- **The relative average of one step at `1`** (Core `eq:relative-average`), read at the images
`ι(y)` of the sites of a coarser torus: the field `b` of the bonds of `(ℤ/n)^4` goes to
`(μ, y) ↦ (1/i) log 𝓜_1(b)(ι(y), μ)`. -/
def relLogOneStep {n n' : ℕ} [NeZero n] (ι : Site n' → Site n) (b : Fin 4 × Site n → Mat) :
    PiLp 2 (fun _ : Fin 4 × Site n' ↦ Mat) :=
  WithLp.toLp 2 fun c ↦ relLog (oneC : Config N n) (fun ν x ↦ b (ν, x)) (ι c.2) c.1 h

@[simp]
theorem ofLp_relLogOneStep_apply {n n' : ℕ} [NeZero n] (ι : Site n' → Site n)
    (b : Fin 4 × Site n → Mat) (c : Fin 4 × Site n') :
    (relLogOneStep h ι b).ofLp c = relLog (oneC : Config N n) (fun ν x ↦ b (ν, x)) (ι c.2) c.1 h :=
  rfl

/-- **The relative average of one step at `1` is a decimated bond-local map** (Core
`prop:relative-average`(viii)): at the bond `(μ, y)` it reads `b` at the slots `(ν, ι(y) + z̃)`,
`(ν, z)` the bonds of the reference torus and `z̃` the representative of `z` in `[-h, 3h + 1]⁴`,
through the relative average of the reference torus (`RelativeAverage.relAvg_reference`). -/
theorem isDecimatedBondLocalMap_relLogOneStep {n n' : ℕ} [NeZero n] (ι : Site n' → Site n) :
    IsDecimatedBondLocalMap ((FundamentalChart.self (Site n')).prodSnd (Fin 4)) ι Prod.fst
      (fun j ↦ AxialReference.rep (0 : Site (4 * h + 2)) h j.2) (relLogOneCoeff h)
      (relLogOneStep (N := N) h ι) := fun b y d ↦ by
  rw [FundamentalChart.prodSnd_equiv_apply, FundamentalChart.self_equiv_apply,
    ofLp_relLogOneStep_apply, relLog, relAvg_reference]
  rfl

/-- The coefficients of the relative average of one step at `1` vanish at `0`
(`RelativeAverage.relLog_zero`). -/
@[simp]
theorem relLogOneCoeff_zero (d : Fin 4 × Unit) : relLogOneCoeff (N := N) h d 0 = 0 :=
  relLog_zero _ _ _ _

/-- **The coefficients of the relative average of one step at `1` are analytic at `0`** (Core
`prop:relative-average`(i); `RelativeAverage.relLog_analyticAt`): the trivial configuration
satisfies the conditions at the ends of the bonds and on the loops. -/
theorem analyticAt_relLogOneCoeff (d : Fin 4 × Unit) :
    AnalyticAt ℂ (relLogOneCoeff (N := N) h d) 0 := by
  let e : (Fin 4 × Site (4 * h + 2) → Mat) →L[ℂ] (Fin 4 → Site (4 * h + 2) → Mat) :=
    ContinuousLinearMap.pi fun ν ↦ ContinuousLinearMap.pi fun z ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 × Site (4 * h + 2) ↦ Mat) (ν, z)
  exact AnalyticAt.comp_of_eq (g := fun B ↦ relLog (oneC : Config N (4 * h + 2)) B 0 d.1 h)
    (relLog_analyticAt (goodAt_oneC 0 h) (goodAt_oneC _ h) (loopsGood_oneC 0 d.1 h))
    (e.analyticAt 0) (map_zero e)

/-- The coefficients of the relative average of one step at `1` are of class `C^k` at `0` over
`ℝ` (`analyticAt_relLogOneCoeff`). -/
theorem contDiffAt_relLogOneCoeff {k : WithTop ℕ∞} (d : Fin 4 × Unit) :
    ContDiffAt ℝ k (relLogOneCoeff (N := N) h d) 0 :=
  ((analyticAt_relLogOneCoeff h d).contDiffAt.restrict_scalars ℝ).of_le le_top

/-- **The stencil of the relative average of one step at `1`** (Core `prop:relative-average`(viii),
"One function for all scales"): the slots are the bonds `(ν, z)` of the reference torus, read at
`(ν, z̃)`, and the coefficients are the relative averages of the reference torus
(`relLogOneCoeff`). -/
def relLogStencil : BondLocalMapStencil (Fin 4 × Unit) Mat Mat where
  J := Fin 4 × Site (4 * h + 2)
  κ := Prod.fst
  w j := AxialReference.rep (0 : Site (4 * h + 2)) h j.2
  C := relLogOneCoeff h

/-- The stencil of the relative average of one step at `1` is analytic at `0` and vanishes
there. -/
theorem isRegular_relLogStencil {k : WithTop ℕ∞} : (relLogStencil (N := N) h).IsRegular k where
  contDiffAt := contDiffAt_relLogOneCoeff h
  map_zero := relLogOneCoeff_zero h

/-- **The relative average of one step at `1` has the stencil `relLogStencil`** after a map which
scales the offsets and fixes the origin. -/
theorem isStencilOf_relLogOneStep {n n' : ℕ} [NeZero n] {k : ℤ} {ι : Site n' → Site n}
    (hι : IsScaling k ι) (hι₀ : ι 0 = 0) :
    (relLogStencil (N := N) h).IsStencilOf k (relLogOneStep h ι) :=
  ⟨ι, hι, hι₀, isDecimatedBondLocalMap_relLogOneStep h ι⟩

/-! ### The decimations of the levels -/

/-- **`up` scales the integer offsets by `L = 2h + 1`** below the top level (upstream's
`LevelsBridge.up_ofs`): it is the inclusion `y ↦ Ly` of `(ℤ/nn_{j+1})^4` in
`(ℤ/L nn_{j+1})^4 = (ℤ/nn_j)^4` (`MultiscaleAverages.up_eq_cast_scaleSite`). -/
theorem _root_.CoreLean.MultiscaleAverages.isScaling_up {m k j : ℕ} (hj : j < k) :
    IsScaling ((2 * h + 1 : ℕ) : ℤ) (up h m k j) := fun y v ↦ by
  rw [LevelsBridge.up_ofs h m k j hj]
  rfl

/-- `up` sends the origin to the origin. -/
@[simp]
theorem _root_.CoreLean.MultiscaleAverages.up_zero {m k j : ℕ} : up h m k j 0 = 0 :=
  funext fun ν ↦ by simp [up]

/-! ### The relative average of the sequence at `1` -/

/-- **The dimensionless forms of the sequence at `1` are the iterated relative averages of one
step** (the recursion of `PairConcrete.Bseq`, with `LevelsBridge.mpow_oneC`): `B^{(j+1)}(κ, y)` is
the relative average at `1` of `B^{(j)}` at the bond `(Ly, κ)`. -/
theorem _root_.CoreLean.PairConcrete.Bseq_oneC_succ_apply {m k : ℕ} (B₀ : Form1 N (nn h m k 0))
    (j : ℕ) (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    PairConcrete.Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC B₀ (j + 1) κ y =
      relLog (oneC : Config N (nn h m k j))
        (PairConcrete.Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC B₀ j)
        (up h m k j y) κ h := by
  rw [PairConcrete.Bseq, LevelsBridge.mpow_oneC]

/-- **The stencil of the dimensionless form `B^{(j)}` of the sequence at `1`**: the composite of
`j` stencils of the relative average of one step (`relLogStencil`), the `i`-th decimated by
`L^i`, `L = 2h + 1` (`BondLocalMapStencil.comp`). -/
def bseqStencil : ℕ → BondLocalMapStencil (Fin 4 × Unit) Mat Mat
  | 0 => BondLocalMapStencil.id Mat
  | j + 1 => (relLogStencil h).comp (bseqStencil j) (((2 * h + 1) ^ j : ℕ) : ℤ)

/-- The stencil of `B^{(j)}` at `1` is analytic at `0` and vanishes there. -/
theorem isRegular_bseqStencil {k : WithTop ℕ∞} (j : ℕ) : (bseqStencil (N := N) h j).IsRegular k :=
  match j with
  | 0 => BondLocalMapStencil.isRegular_id
  | j + 1 => (isRegular_relLogStencil h).comp (isRegular_bseqStencil j) _

/-- **The dimensionless forms of the sequence at `1` are bond-local maps of the fine field, with
one stencil for all the tori** (Core `prop:relative-average`(viii), "One function for all scales";
Supplement `S-sec:symbols`, "Symbols"): on every torus of the sequences of the scale `h`, `m` and
length `k ≥ j`, the map `B^{(0)} ↦ B^{(j)}` at `1` has the stencil `bseqStencil h j`, after the
decimation `y ↦ L^j y`, `L = 2h + 1`.  By induction on `j`, through the relative averages of one
step (`isStencilOf_relLogOneStep`) and their composites (`BondLocalMapStencil.IsStencilOf.comp`). -/
theorem isStencilOf_bseqStencil {m k : ℕ} (j : ℕ) (hjk : j ≤ k) :
    (bseqStencil (N := N) h j).IsStencilOf (((2 * h + 1) ^ j : ℕ) : ℤ)
      fun b ↦ WithLp.toLp 2 fun c : Fin 4 × Site (nn h m k j) ↦ PairConcrete.Bseq h m k
        (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC (fun ν x ↦ b (ν, x)) j c.1 c.2 := by
  induction j with
  | zero => exact BondLocalMapStencil.isStencilOf_id
  | succ j ih =>
    have hj : j < k := Nat.lt_of_succ_le hjk
    have e : (fun b : Fin 4 × Site (nn h m k 0) → Mat ↦
        WithLp.toLp 2 fun c : Fin 4 × Site (nn h m k (j + 1)) ↦ PairConcrete.Bseq h m k
          (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC (fun ν x ↦ b (ν, x)) (j + 1) c.1 c.2) =
        fun b ↦ relLogOneStep h (up h m k j) (WithLp.toLp 2 fun c : Fin 4 × Site (nn h m k j) ↦
          PairConcrete.Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC
            (fun ν x ↦ b (ν, x)) j c.1 c.2).ofLp := by
      funext b
      refine PiLp.ext fun c ↦ ?_
      rw [ofLp_relLogOneStep_apply, WithLp.ofLp_toLp, PairConcrete.Bseq_oneC_succ_apply]
    rw [e, pow_succ, Nat.cast_mul]
    exact (ih hj.le).comp (isStencilOf_relLogOneStep h (isScaling_up h hj) (up_zero h))

end CoreLean.WilsonLoop
