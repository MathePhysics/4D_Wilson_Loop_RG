import CoreLean.RelativeAverageDefs
import CoreLean.RelativeAverageLevels
import CoreLean.RelativeAverageTrivial
import CoreLean.WilsonLoop.Core.UnitAverage
import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The gauge-fixing form of the unit lattice: the transports of the blocks and `𝐆^{(2)}`

The form of the unit lattice of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`) has a third term, the part of the second order of the gauge-fixing function
written in the relative variables of the transports of the blocks (`eq:unit-gauge-fixing`):

`𝐆^{(2)}(B) = Σ_{y ∈ Γ_{n+1}} Σ_{x ∈ B^1(y) \ {y}} tr B̃(y, x)²`,

where `B̃(y, x)` is the part of the first order in `B` of
`(1/i) log ((e^{iB} V)(y, x) V(y, x)⁻¹)` and `V(y, x)` is the transport from `y` to `x` of
`def:group-mean`(ii), the mean of the holonomies of `V` along the paths of `𝐆(y, x)`
(`def:block-paths`).  This file defines these objects on the unit lattice of a pair of lattices,
the lattice with `L * m` sites per side and its block lattice with `m` sites per side, for any
configuration `V` (complex, in `GL(N, ℂ)`) and any finite set `ys` of sites of the block lattice
(the set `Γ_{n+1}` of a step).

## Main definitions

* `CoreLean.WilsonLoop.blockPts L`, `blockPtsNonCentre L`: the points of a block, as upstream's
  offsets `BlockPaths.Pts (L / 2)`, and those other than its centre.
* `CoreLean.WilsonLoop.unitTransport L V y x`: the transport `V(y, x)` of `def:group-mean`(ii)
  from the site `y` of the block lattice (the point `L y` of the unit lattice) to the point `x`
  of its block; upstream's `RelativeAverage.trans`.
* `CoreLean.WilsonLoop.unitTransportLin L V y x`: the linear map `B ↦ B̃(y, x)`
  (`def:unit-form`(i)).
* `CoreLean.Config.HasBlockMeanTransports V L ys`: the transports of the blocks of `ys` are
  holomorphic means (`lem:group-mean`): upstream's `RelativeAverage.GoodAt` at their centres.
* `CoreLean.WilsonLoop.unitGaugeForm L V ys`: the symmetric bilinear form whose diagonal is
  `𝐆^{(2)}` (`eq:unit-gauge-fixing`).

## Main statements

* `CoreLean.WilsonLoop.unitGaugeForm_self`: `eq:unit-gauge-fixing`.
* `CoreLean.WilsonLoop.unitGaugeForm_comm`: the form is symmetric.
* `CoreLean.WilsonLoop.unitTransportLin_oneC`: at the trivial field, `B̃(y, x)` is the mean of the
  path sums of `B` along the paths of `𝐆(y, x)`.
* `CoreLean.Config.hasBlockMeanTransports_gauge_iff`: the condition is invariant under the
  unitary gauge transformations.
* `CoreLean.RelativeAverage.trans_eq_of_holG_eq`, `CoreLean.RelativeAverage.trans_congr`,
  `CoreLean.WilsonLoop.unitTransport_congr_config`,
  `unitTransportLin_congr_config`, `unitGaugeForm_congr_config`: locality in the configuration;
  the transports of the block of `y` read the configuration on the bonds of `B(L y)` only.

## Implementation notes

* **The transports** are upstream's `RelativeAverage.trans` (`RelativeAverageDefs.lean`), the
  mean `MeanTransports.mean` of the holonomies along the staircase paths of `𝐆(y, x)`, the same
  family of paths as the average `M` of `Config.blockAverage`.  The exponent of the mean
  (`MeanTransports.meanV`) is a chosen solution of `eq:group-mean` in the ball
  `‖Z‖ ≤ 1/256 = 4 · 2^{-10}`, and `0` where there is none: a total definition, whose value is
  junk where there is no solution, and arbitrary among the solutions where there are several
  (possible when some relative exponent exceeds `1/512`).  Where the relative exponents are at
  most `1/512` the solution is unique (`MeanTransports.meanV_unique`) and the transport is the mean
  of `lem:group-mean`.
* **The condition `Config.HasBlockMeanTransports`** is upstream's `RelativeAverage.GoodAt` at
  the centres of the blocks: the quotients of the holonomies of the paths of a block in the domain
  of the logarithm series and the relative exponents in the open ball of radius `ϱ_m = 2^{-10}`.
  The radius is the one under which `lem:group-mean` states the covariance of the mean under the
  complex gauge transformations near `G` (upstream's `RelativeAverage.trans_gauge`); the mean is
  defined up to `2ϱ_m` (`def:group-mean`(i)).  The conditions are open, so that they persist for
  `e^{iB} V` with `B` near `0` (`RelativeAverage.eventually_goodAt`), where `B̃(y, x)` is a
  derivative: the transports are then holomorphic near `V`
  (`RelativeAverage.trans_differentiableAt`) and `B̃(y, x)` is covariant.  The condition and its
  gauge invariance are upstream's (`RelativeAverage.goodAt_gauge`, in `RelativeAverageLevels.lean`,
  imported for it).
* **`B̃(y, x)`** is the Fréchet derivative at `B = 0` of
  `(1/i) log ((e^{iB} V)(y, x) V(y, x)⁻¹)`, with the logarithm series `LogM`; it is the zero map
  where that function is not differentiable at `0` (a junk value, as for `Q̃`, `unitQ`).  The
  Core needs it where the transports are holomorphic (`lem:group-mean`, `lem:unit-maps`).
* **Forms on all bonds.**  The Core's `B` is a function on `𝖻(𝒪)`; here it is any form of the
  unit lattice, a generalisation.

## References

* Core, `def:group`(ii), `def:block-paths`, `def:group-mean`, `lem:group-mean`,
  `def:unit-form`(i), `eq:unit-gauge-fixing`, the remark after `def:unit-form`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RelativeAverage BlockPaths AverageHolo

/-! ### The points of a block -/

/-- **The points of a block** of the lattice with `L * m` sites per side (`L` odd), as upstream's
offsets `Pts (L / 2) = Fin 4 → Fin (2 ⌊L/2⌋ + 1)`: the point with the offset `x - ⌊L/2⌋` from the
centre. -/
abbrev blockPts (L : ℕ) : Type := Pts (L / 2)

/-- **The points of a block other than its centre**, `B^1(y) \ {y}`: the offsets `offP x ≠ 0`. -/
def blockPtsNonCentre (L : ℕ) : Finset (blockPts L) :=
  Finset.univ.filter fun x ↦ offP (L / 2) x ≠ 0

/-- A point of a block is not its centre iff its offset is nonzero. -/
@[simp]
theorem mem_blockPtsNonCentre {L : ℕ} {x : blockPts L} :
    x ∈ blockPtsNonCentre L ↔ offP (L / 2) x ≠ 0 := by
  simp [blockPtsNonCentre]

/-! ### The transports of the blocks and their linear parts -/

section Transports

variable {m : ℕ} (L : ℕ) (V : Config N (L * m))

/-- **The transport `V(y, x)`** (Core, `def:group-mean`(ii)) from the site `y` of the block lattice,
the point `L y` of the unit lattice, to the point `x` of its block: the mean
(`def:group-mean`(i)) of the holonomies `V(Γ)` along the paths `Γ ∈ 𝐆(y, x)`, upstream's
`RelativeAverage.trans`.  Its exponent is a chosen solution of `eq:group-mean` in the ball
`‖Z‖ ≤ 1/256`, junk where there is none and arbitrary among several; under
`Config.HasBlockMeanTransports` it is the unique one (`MeanTransports.meanV_unique`), the mean of
`lem:group-mean`. -/
def unitTransport (y : Site m) (x : blockPts L) : GLN :=
  trans V (scaleSite L y) (L / 2) x

/-- **The linear map `B ↦ B̃(y, x)`** (Core, `def:unit-form`(i)): the part of the first order in
`B` of `(1/i) log ((e^{iB} V)(y, x) V(y, x)⁻¹)`, the Fréchet derivative at `B = 0`. -/
def unitTransportLin (y : Site m) (x : blockPts L) : Form1 N (L * m) →L[ℂ] Mat :=
  fderiv ℂ (fun B : Form1 N (L * m) ↦ (1 / Complex.I : ℂ) •
    LogM ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat)) 0

/-- **The transports of the blocks of `ys` are holomorphic means** (Core, `def:group-mean`,
`lem:group-mean`): for `y ∈ ys`, upstream's `RelativeAverage.GoodAt` at the point `L y`: for every
point `x` of the block of `y`, the quotients `V(Γ_i) V(Γ_0)⁻¹` of the holonomies of the paths
`Γ_i ∈ 𝐆(y, x)` lie in the domain of the logarithm series, and the relative exponents
`Y_i = (1/i) log (V(Γ_i) V(Γ_0)⁻¹)` (upstream's `RelativeAverage.expsG`) in the open ball of radius
`ϱ_m = 2^{-10}`.  Then `eq:group-mean` has a unique solution in the ball `‖Z‖ ≤ 1/256`
(`MeanTransports.meanV_unique`), the transport `unitTransport L V y x` is the mean of
`lem:group-mean`, holomorphic near `V` and covariant.  It holds at the gauge fields with small
plaquettes on the blocks (`Config.hasBlockMeanTransports_of_plaqBoundHS`), at the fields near a
gauge transform of the trivial field (`Config.hasBlockMeanTransports_of_isNearTrivialWith`), and at
the background of a step (`DomainSeq.stepBackgroundData_hasBlockMeanTransports`). -/
def _root_.CoreLean.Config.HasBlockMeanTransports [NeZero (L * m)] (ys : Finset (Site m)) :
    Prop :=
  ∀ y ∈ ys, GoodAt V (scaleSite L y) (L / 2)

/-- **The condition is gauge invariant**: under a gauge transformation `u` of the unit lattice with
unitary values (in particular with values in `G`), the transports of the blocks of `ys` are
holomorphic means at `V^u` iff they are at `V` (upstream's `RelativeAverage.goodAt_gauge`). -/
theorem _root_.CoreLean.Config.hasBlockMeanTransports_gauge_iff [NeZero (L * m)]
    {u : Site (L * m) → GLN} (hu : ∀ z, (u z : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (ys : Finset (Site m)) :
    (V.gauge u).HasBlockMeanTransports L ys ↔ V.HasBlockMeanTransports L ys := by
  simp only [Config.HasBlockMeanTransports, goodAt_gauge hu]

/-- Where the function `B ↦ (1/i) log ((e^{iB} V)(y, x) V(y, x)⁻¹)` is differentiable at `0` (where
the transports are holomorphic, `lem:group-mean`), `B̃(y, x)` is its derivative. -/
theorem hasFDerivAt_unitTransportLin {y : Site m} {x : blockPts L}
    (h : DifferentiableAt ℂ (fun B : Form1 N (L * m) ↦ (1 / Complex.I : ℂ) •
      LogM ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat)) 0) :
    HasFDerivAt (fun B : Form1 N (L * m) ↦ (1 / Complex.I : ℂ) •
      LogM ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat))
      (unitTransportLin L V y x) 0 :=
  h.hasFDerivAt

/-- **`B̃(y, x)` at the trivial field** (Core, the proof of `lem:unit-form-trivial`): the mean
`(1/|𝐆(y, x)|) Σ_Γ B(Γ)` of the path sums of `B` along the paths of `𝐆(y, x)` (upstream's
`bsG`), from upstream's `hasFDerivAt_logTrans_one`. -/
theorem unitTransportLin_oneC [NeZero (L * m)] (y : Site m) (x : blockPts L) :
    unitTransportLin L oneC y x =
      ((nG (L / 2) x : ℂ))⁻¹ • ∑ i, bsG (N := N) (scaleSite L y) (L / 2) x i := by
  refine ((hasFDerivAt_logTrans_one (N := N) (scaleSite L y) (L / 2) x).const_smul
    (1 / Complex.I : ℂ)).fderiv.trans ?_
  rw [smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- The transport is upstream's `RelativeAverage.trans` at the point `L y`. -/
theorem unitTransport_def (y : Site m) (x : blockPts L) :
    unitTransport L V y x = trans V (scaleSite L y) (L / 2) x :=
  rfl

/-- The function whose linear part is `B̃(y, x)` vanishes at `B = 0`. -/
theorem unitTransport_log_zero (y : Site m) (x : blockPts L) :
    (1 / Complex.I : ℂ) •
      LogM ((unitTransport L (moveC V 0) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat) = 0 := by
  simp [moveC_zero, LogM_one]

end Transports

/-! ### The gauge-fixing form `𝐆^{(2)}` -/

section GaugeForm

variable {m : ℕ} (L : ℕ) (V : Config N (L * m)) (ys : Finset (Site m))

/-- **The gauge-fixing form of the unit lattice** (Core, `eq:unit-gauge-fixing`): the symmetric
bilinear form `(B, B') ↦ Σ_{y ∈ ys} Σ_{x ∈ B^1(y) \ {y}} tr B̃(y, x) B̃'(y, x)`, whose diagonal is
`𝐆^{(2)}(B)` (`unitGaugeForm_self`); in a step `ys` is the set `Γ_{n+1}` of the sites of
`T^{(n+1)}` in `𝒪`. -/
def unitGaugeForm : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L,
    traceMulForm.compl₁₂ (unitTransportLin L V y x).toLinearMap
      (unitTransportLin L V y x).toLinearMap

variable {L V ys}

/-- The value of the gauge-fixing form: `Σ_{y ∈ ys} Σ_{x ≠ y} tr B̃(y, x) B̃'(y, x)`. -/
theorem unitGaugeForm_apply (B B' : Form1 N (L * m)) :
    unitGaugeForm L V ys B B' = ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L,
      ntr (unitTransportLin L V y x B * unitTransportLin L V y x B') := by
  simp [unitGaugeForm]

/-- **`eq:unit-gauge-fixing`**: `𝐆^{(2)}(B) = Σ_{y ∈ Γ_{n+1}} Σ_{x ∈ B^1(y) \ {y}} tr B̃(y, x)²`. -/
theorem unitGaugeForm_self (B : Form1 N (L * m)) :
    unitGaugeForm L V ys B B = ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L,
      ntr (unitTransportLin L V y x B ^ 2) := by
  simp [unitGaugeForm_apply, sq]

/-- The gauge-fixing form is symmetric. -/
theorem unitGaugeForm_comm (B B' : Form1 N (L * m)) :
    unitGaugeForm L V ys B B' = unitGaugeForm L V ys B' B := by
  simp only [unitGaugeForm_apply, ntr, Matrix.trace_mul_comm (unitTransportLin L V _ _ B)]

/-- The gauge-fixing form is symmetric. -/
theorem isSymm_unitGaugeForm : (unitGaugeForm L V ys).IsSymm :=
  ⟨fun B B' ↦ unitGaugeForm_comm B B'⟩

end GaugeForm

/-! ### Locality of the transports in the configuration -/

section Locality

open AxialReference LatticePaths

/-- **The paths of `𝐆(y, x)` run in the block `B(y)`** (Core, `def:block-paths`): the bonds of the
staircase path from `y` to the point `x` of its block have both ends in `B(y)`, on a lattice with
`4h + 2 ≤ n`. -/
theorem _root_.CoreLean.RelativeAverage.bm_of_mem_stair {n : ℕ} [NeZero n] {h : ℕ}
    (hn : 4 * h + 2 ≤ n) (y : Site n) (x : Pts h) (Γ : Ords (offP h x)) {t : Bond n}
    (ht : t ∈ stair y (offP h x) (ordG h x Γ) 0) : Bm y h t.site ∧ Bm y h t.plus := by
  obtain ⟨v, v', hv, hv', hs, hp⟩ := RegularAverages.stair_ends y y 0 (offP h x)
    (ofs_zero y).symm (offP_inM h x) _ ((ordG_perm h x Γ).nodup_iff.2 (by decide)) t ht
  rw [zero_add] at hs hp
  exact ⟨hs ▸ bm_ofs hn hv, hp ▸ bm_ofs hn hv'⟩

/-- The quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths of `𝐆(y, x)` depend on the configuration only
through the parallel transports along these paths. -/
theorem _root_.CoreLean.RelativeAverage.quotG_eq_of_holG_eq {n : ℕ} {h : ℕ} {y y' : Site n}
    {V V' : Config N n} {x : Pts h} (hV : holG V y h x = holG V' y' h x) :
    quotG V y h x = quotG V' y' h x := by
  unfold quotG
  rw [hV]

/-- The transport `V(y, x) = m({V(Γ)}_{Γ ∈ 𝐆(y, x)})` depends on the configuration only through
the parallel transports along the paths of `𝐆(y, x)`. -/
theorem _root_.CoreLean.RelativeAverage.trans_eq_of_holG_eq {n : ℕ} [NeZero n] {h : ℕ}
    {y y' : Site n} {V V' : Config N n} {x : Pts h} (hV : holG V y h x = holG V' y' h x) :
    RelativeAverage.trans V y h x = RelativeAverage.trans V' y' h x := by
  unfold RelativeAverage.trans expsG
  rw [hV]

/-- **Locality of the transport `V(y, x)` in the configuration** (Core, `def:group-mean`(ii)): two
configurations which agree on the positive bonds with both ends in the block `B(y)` have the same
holonomies along the paths of `𝐆(y, x)`, hence the same transport, on a lattice with
`4h + 2 ≤ n`. -/
theorem _root_.CoreLean.RelativeAverage.trans_congr {n : ℕ} [NeZero n] {h : ℕ}
    (hn : 4 * h + 2 ≤ n) {y : Site n} {V V' : Config N n}
    (hV : ∀ σ w, Bm y h w → Bm y h (w + unit n σ) → V σ w = V' σ w) (x : Pts h) :
    trans V y h x = trans V' y h x :=
  RelativeAverage.trans_eq_of_holG_eq <| funext fun Γ ↦
    StraightExtension.hol_congr_of _ fun _ ht ↦ Config.val_eq_of_forall_pos
      (RelativeAverage.bm_of_mem_stair hn y x Γ ht).1
      (RelativeAverage.bm_of_mem_stair hn y x Γ ht).2 hV

variable {m : ℕ} {L : ℕ} [NeZero (L * m)]

/-- **Locality of `V(y, x)`**: two configurations of the unit lattice which agree on the positive
bonds with both ends in the block `B(L y)` have the same transports `V(y, x)`, for odd `L` and
`m ≥ 2`. -/
theorem unitTransport_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {y : Site m}
    (h : ∀ σ w, Bm (scaleSite L y) (L / 2) w → Bm (scaleSite L y) (L / 2) (w + unit _ σ) →
      V σ w = V' σ w)
    (x : blockPts L) : unitTransport L V y x = unitTransport L V' y x :=
  RelativeAverage.trans_congr ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm) h x

/-- **Locality of `B̃(y, x)`** (Core, `def:unit-form`(i)): two configurations of the unit lattice
which agree on the positive bonds with both ends in the block `B(L y)` have the same `B̃(y, x)`,
for odd `L` and `m ≥ 2`. -/
theorem unitTransportLin_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {y : Site m}
    (h : ∀ σ w, Bm (scaleSite L y) (L / 2) w → Bm (scaleSite L y) (L / 2) (w + unit _ σ) →
      V σ w = V' σ w)
    (x : blockPts L) : unitTransportLin L V y x = unitTransportLin L V' y x := by
  have hB : ∀ B : Form1 N (L * m), unitTransport L (moveC V B) y x =
      unitTransport L (moveC V' B) y x := fun B ↦
    unitTransport_congr_config hL hm (fun σ w hw hw' ↦ by simp only [moveC, h σ w hw hw']) x
  simp only [unitTransportLin, hB, unitTransport_congr_config hL hm h x]

/-- **Locality of the gauge-fixing form** (Core, `eq:unit-gauge-fixing`): two configurations of the
unit lattice which agree on the positive bonds of the blocks `B(L y)`, `y ∈ ys`, have the same
gauge-fixing form, for odd `L` and `m ≥ 2`. -/
theorem unitGaugeForm_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {ys : Finset (Site m)}
    (h : ∀ y ∈ ys, ∀ σ w, Bm (scaleSite L y) (L / 2) w →
      Bm (scaleSite L y) (L / 2) (w + unit _ σ) → V σ w = V' σ w) :
    unitGaugeForm L V ys = unitGaugeForm L V' ys := by
  refine LinearMap.ext₂ fun B B' ↦ ?_
  rw [unitGaugeForm_apply, unitGaugeForm_apply]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [unitTransportLin_congr_config hL hm (h y hy) x]

end Locality

end WilsonLoop

end CoreLean
