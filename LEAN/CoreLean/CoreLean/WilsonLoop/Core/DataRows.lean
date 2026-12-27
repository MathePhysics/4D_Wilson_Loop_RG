module

public import CoreLean.ChartLog
public import CoreLean.RegularAverages
public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.WilsonLoop.Core.AverageCovariance
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.HolomorphicFamily
public import CoreLean.WilsonLoop.Core.LayerBondBridge

/-!
# The rows of two data — the `B` with `V = e^{iB}V₀` (`thm:background-field`)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`, `eq:moved-minimiser`)
moves data `V₀` to `V_B = e^{iB}V₀` by a function `B` on the bonds of the layers.  For two data `V`,
`V₀` close to each other the rows `B = (1/i) log(V V₀⁻¹)` give `V = e^{iB}V₀`; the identities of
the chain (`prop:chain-identities`(i), (ii)) read the background field at these rows
(`B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)`, `-B_Λ`).  This file defines them on upstream's bonds of the
layers and proves their basic properties.

## Main definitions

* `CoreLean.WilsonLoop.layerRows V V₀`: the rows `(1/i) log(V(c) V₀(c)⁻¹)` of two complex data, for
  any index set of the bonds.
* `CoreLean.WilsonLoop.bondRows V V₀`: the rows of two configurations at the bonds of a lattice.
* `CoreLean.WilsonLoop.DomainSeq.dataRows D V V₀`: the rows `(1/i) log(V(c) V₀(c)⁻¹)` on the bonds
  `c` of the layers of `D`, the `layerRows` of the two data on the layers.

## Main statements

* `CoreLean.WilsonLoop.layerRows_eq_of_eq_expU_mul`: the rows of `e^{iB}V₀` against `V₀` are `B`.
* `CoreLean.WilsonLoop.expU_I_smul_layerRows_mul`: near `1`, `e^{iB}V₀ = V` for the rows `B`.
* `CoreLean.WilsonLoop.bondRows_congr`, `CoreLean.WilsonLoop.bondRows_eq_of_eq_expU_mul`,
  `CoreLean.WilsonLoop.expU_I_smul_bondRows_mul`: the same for `bondRows`.
* `CoreLean.WilsonLoop.bondLog_swap`: near `1`, the logarithm of the deviation is antisymmetric.
* `CoreLean.WilsonLoop.DomainSeq.dataRows_apply`, `dataRows_toLBond`: at a bond of a layer they are
  the field `bondLog` of the two data.
* `CoreLean.WilsonLoop.DomainSeq.dataRows_mem_lie`: near `1` they take their values in `𝔤`.
* `CoreLean.WilsonLoop.DomainSeq.dataRows_mem_rowPolydisc`: near `1`, with a bound on their norms,
  they lie in the real polydisc of `thm:background-field`.
* `CoreLean.WilsonLoop.DomainSeq.norm_dataRows_le`: near `1` their norm is at most twice the
  deviation.
* `CoreLean.WilsonLoop.DomainSeq.retainedBackgroundMovedData_dataRows`: near `1`, `e^{iB}V₀ = V`.

## References

* Core, `thm:background-field`, `eq:moved-minimiser`, `lem:chart`(iv), `prop:chain-identities`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The rows of two complex data** `(1/i) log(V(c) V₀(c)⁻¹)` (Core, `thm:background-field`: the
`B` with `V = e^{iB}V₀`); at data with values in `G` they are `DomainSeq.dataRows`
(`DomainSeq.layerRows_toLayer`).  `DomainSeq.layerRows` of `Core/BackgroundFieldAnalytic.lean` is
another notion, the rows of a field of `𝔤` on one layer. -/
def layerRows {ι : Type*} (V V₀ : ι → Matˣ) (c : ι) : Mat :=
  (-Complex.I) • Average.logU (V c * (V₀ c)⁻¹)

@[simp]
theorem layerRows_self {ι : Type*} (V : ι → Matˣ) : layerRows V V = 0 := by
  funext c
  simp [layerRows]

/-- **The rows of `e^{iB}V₀` against `V₀` are `B`**, at an index where `‖B‖ < log 2`. -/
theorem layerRows_eq_of_eq_expU_mul {ι : Type*} {V V₀ : ι → Matˣ} {c : ι} {B : Mat}
    (hB : ‖B‖ < Real.log 2) (hV : V c = expU (Complex.I • B) * V₀ c) : layerRows V V₀ c = B := by
  rw [layerRows, hV, mul_inv_cancel_right, Average.logU, expU_val, LogM_exp (by
    rwa [norm_smul, Complex.norm_I, one_mul]), smul_smul]
  simp

/-- **`e^{iB}V₀ = V` for the rows `B` of `V` against `V₀`** (Core, `lem:logarithm`(i)), at an index
where the logarithm is defined, `‖V(c)V₀(c)⁻¹ - 1‖ < 1`. -/
theorem expU_I_smul_layerRows_mul {ι : Type*} {V V₀ : ι → Matˣ} {c : ι}
    (h : ‖((V c * (V₀ c)⁻¹ : Matˣ) : Mat) - 1‖ < 1) :
    expU (Complex.I • layerRows V V₀ c) * V₀ c = V c := by
  rw [← eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  rw [expU_val, layerRows, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, Average.logU,
    exp_LogM h]

/-- **The rows `(1/i) log(V V₀⁻¹)` of two configurations** at the bonds of a lattice (`layerRows`),
as the field `B'` of `def:box-fluctuation`(i) and of the text before `def:box-pair` of the Core. -/
def bondRows {m : ℕ} (V V₀ : Config N m) : Fin 4 × Site m → Mat :=
  layerRows (fun b ↦ V b.1 b.2) fun b ↦ V₀ b.1 b.2

section BondRows

variable {m : ℕ} {V V' V₀ V₀' : Config N m} {b : Fin 4 × Site m}

/-- `bondRows` at a bond reads the two configurations there. -/
theorem bondRows_congr (h : V b.1 b.2 = V' b.1 b.2) (h₀ : V₀ b.1 b.2 = V₀' b.1 b.2) :
    bondRows V V₀ b = bondRows V' V₀' b := by
  simp only [bondRows, layerRows, h, h₀]

/-- The rows of `e^{iB}V₀` against `V₀` are `B` at a bond where `‖B‖ < log 2`
(`layerRows_eq_of_eq_expU_mul`). -/
theorem bondRows_eq_of_eq_expU_mul {B : Mat} (hB : ‖B‖ < Real.log 2)
    (hV : V b.1 b.2 = expU (Complex.I • B) * V₀ b.1 b.2) : bondRows V V₀ b = B := by
  rw [bondRows]
  exact layerRows_eq_of_eq_expU_mul hB hV

/-- `e^{iB}V₀ = V` for the rows `B` of `V` against `V₀`, at a bond where they are defined
(`expU_I_smul_layerRows_mul`). -/
theorem expU_I_smul_bondRows_mul
    (h : ‖((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : Matˣ) : Mat) - 1‖ < 1) :
    expU (Complex.I • bondRows V V₀ b) * V₀ b.1 b.2 = V b.1 b.2 := by
  rw [bondRows]
  exact expU_I_smul_layerRows_mul (V := fun b : Fin 4 × Site m ↦ V b.1 b.2)
    (V₀ := fun b ↦ V₀ b.1 b.2) h

end BondRows

/-- **The logarithm of the deviation is antisymmetric near `1`** (Core, `lem:logarithm`(i)): if
`V(b)W(b)⁻¹` lies in the ball of radius `r_G` about `1`, then
`(1/i) log(W(b)V(b)⁻¹) = -(1/i) log(V(b)W(b)⁻¹)` (`Average.logU_inv_of_mem`). -/
theorem bondLog_swap {r : ℝ} (hr : G.IsLogRadius r) {m : ℕ} {V W : GField G m}
    {b : Fin 4 × Site m}
    (hb : ‖(((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : Matˣ) : Mat) - 1‖ ≤ r) :
    bondLog W V b = -bondLog V W b := by
  have h := Average.logU_inv_of_mem hr (V b.1 b.2 * (W b.1 b.2)⁻¹).2 hb
  unfold bondLog
  rw [show ((W b.1 b.2 * (V b.1 b.2)⁻¹ : G.carrier) : Matˣ) =
      (((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : Matˣ))⁻¹ by
    rw [← Subgroup.coe_inv, mul_inv_rev, inv_inv], h, smul_neg]

/-- **The norm of the logarithm of the deviation is symmetric near `1`** (`bondLog_swap`). -/
theorem norm_bondLog_swap {r : ℝ} (hr : G.IsLogRadius r) {m : ℕ} {V W : GField G m}
    {b : Fin 4 × Site m}
    (hb : ‖(((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : Matˣ) : Mat) - 1‖ ≤ r) :
    ‖bondLog W V b‖ = ‖bondLog V W b‖ := by
  rw [bondLog_swap hr hb, norm_neg]

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **The rows of two data** `(1/i) log(V(c) V₀(c)⁻¹)` on the bonds `c` of the layers of `D`
(Core, `thm:background-field`: the `B` with `V = e^{iB}V₀` for data close to each other, with the
logarithm of the Core), as upstream's rows (`layerRows`): at a bond of a layer, the field `bondLog`
of the two data (`dataRows_toLBond`). -/
def dataRows (V V₀ : Data G S) (c : LBond D.toSeqDom) : Mat :=
  WilsonLoop.layerRows (V.toLayer D) (V₀.toLayer D) c

theorem layerRows_toLayer (V V₀ : Data G S) :
    WilsonLoop.layerRows (V.toLayer D) (V₀.toLayer D) = D.dataRows V V₀ :=
  rfl

variable {D} {V V₀ : Data G S}

/-- **The rows at a bond of the layers are the logarithm of the deviation** `bondLog` of the data
at its scale, at the bond `(μ, y)` of `T^{(j)}` which it is (`lbondSite`). -/
theorem dataRows_apply (c : LBond D.toSeqDom) :
    D.dataRows V V₀ c = bondLog (V c.scale) (V₀ c.scale) (c.1.2.2, D.lbondSite c) := by
  simp [dataRows, layerRows, bondLog, Data.toLayer]

/-- **The rows at a bond of a layer are the logarithm of the deviation** `bondLog` of the data of
the layer. -/
@[simp]
theorem dataRows_toLBond {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj) :
    D.dataRows V V₀ (D.toLBond hj b hb) = bondLog (V j) (V₀ j) b := by
  simp [dataRows, layerRows, bondLog]

/-- The rows vanish at the bonds where the two data agree. -/
theorem dataRows_eq_zero {c : LBond D.toSeqDom} (h : V.toLayer D c = V₀.toLayer D c) :
    D.dataRows V V₀ c = 0 := by
  simp [dataRows, layerRows, h]

/-- The rows of data with themselves vanish. -/
@[simp]
theorem dataRows_self (c : LBond D.toSeqDom) : D.dataRows V V c = 0 :=
  dataRows_eq_zero rfl

/-- **Near `1` the rows take their values in `𝔤`** (Core, `lem:logarithm`(ii)): if `V(c)V₀(c)⁻¹`
lies in the ball of radius `r_G` about `1`, `(1/i) log(V(c)V₀(c)⁻¹) ∈ 𝔤`. -/
theorem dataRows_mem_lie {r : ℝ} (hr : G.IsLogRadius r) {c : LBond D.toSeqDom}
    (hc : ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ r) :
    D.dataRows V V₀ c ∈ G.lie := by
  have hmem : V.toLayer D c * (V₀.toLayer D c)⁻¹ ∈ G.carrier :=
    G.carrier.mul_mem (Data.toLayer_mem D V c) (G.carrier.inv_mem (Data.toLayer_mem D V₀ c))
  have h := hr.smul_logM_mem_lie hmem hc
  rwa [one_div, Complex.inv_I] at h

/-- **Near `1` the rows lie in the real polydisc** `‖B‖_∞ ≤ ρ`, `B(c) ∈ 𝔤`, of
`thm:background-field`, if their norms are at most `ρ ≥ 0`. -/
theorem dataRows_mem_rowPolydisc {r ρ : ℝ} (hr : G.IsLogRadius r) (hρ : 0 ≤ ρ)
    (hc : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ r)
    (hn : ∀ c, ‖D.dataRows V V₀ c‖ ≤ ρ) :
    D.dataRows V V₀ ∈ RetainedVariational.rowPolydisc G (LBond D.toSeqDom) ρ :=
  ⟨fun c ↦ dataRows_mem_lie hr (hc c), (pi_norm_le_iff_of_nonneg hρ).2 hn⟩

/-- **The rows of close data are small** (Core, `lem:logarithm`(iii)):
`‖(1/i) log(V(c)V₀(c)⁻¹)‖ ≤ 2‖V(c)V₀(c)⁻¹ - 1‖` if the right-hand side is at most `1`. -/
theorem norm_dataRows_le {c : LBond D.toSeqDom}
    (h : ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ 1 / 2) :
    ‖D.dataRows V V₀ c‖ ≤ 2 * ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ := by
  rw [dataRows, layerRows, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact RegularAverages.norm_LogM_le h

/-- **Near `1` the data are the moved data at their rows** (Core, `thm:background-field`,
`lem:chart`(iv)): if `‖V(c)V₀(c)⁻¹ - 1‖ < 1`, then `e^{iB(c)}V₀(c) = V(c)` for `B = dataRows V V₀`
(`expU_I_smul_layerRows_mul`). -/
theorem retainedBackgroundMovedData_dataRows {c : LBond D.toSeqDom}
    (hc : ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1) :
    RetainedVariational.retainedBackgroundMovedData (V₀.toLayer D) (D.dataRows V V₀) c =
      V.toLayer D c :=
  expU_I_smul_layerRows_mul hc

end DomainSeq

end CoreLean.WilsonLoop
