module

public import CoreLean.WilsonLoop.Proof.CurvatureGauge
public import CoreLean.WilsonLoop.Proof.DilatedBackground
public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.StepLoops
import CoreLean.WilsonLoop.Proof.ComparisonGaugeDilation
import CoreLean.WilsonLoop.Proof.GaugeInsertionDeviation
import CoreLean.WilsonLoop.Proof.GaugePairSpacing

/-!
# The deviation bound at the background of a flat history — [WL] `prop:new-deviation`

[WL] `prop:new-deviation` bounds an insertion which vanishes at the trivial pair by the deviation
of the background near its group (`eq:insertion-deviation`).  Here the background is that of a term
of order `n` without large-field regions, for any `n ≥ 1`: it is critical in the units of its own
order, so that `lem:background-gauge` puts it in a gauge bounded by its local curvature.  Neither
the criticality nor the gauge is a hypothesis.

## Main statements

* `InsertionGroup.norm_ofCurrent_le_of_axialBackground`: `eq:new-per-insertion` for a covariant
  insertion of a group on the grid of the step `n`, at the axial background of the term.
* `FullDressedLoopForm.weighted_insertionAt_le_of_axialBackground`: the same for a group of a
  dressed form made at the step `n`, with the weight `e^{θ(W)}` and the bound of the insertion on
  the domain of its production (`eq:production-space`).

## Implementation notes

* **The class of the form is not assumed.**  The second statement takes the facts it uses about one
  group (its domain, holomorphy, covariance, flat value and production bound), and not
  `FullDressedLoopForm.IsFullyDressed`, whose clause `perInsertion_le` it is to supply.
* **Two constants `B₃`.**  `B₃` is the constant of the support theorem behind the gauge
  (`RetainedSupportOrbitAtCutoffs`), and `c.minimiser.B₃` that of the minimisers of the density.
  Only the first enters the coefficient, through `H ≥ B₃`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:insertion-deviation`,
  `eq:space-of-step`, `eq:production-space`, `lem:background-gauge`, `eq:cauchy-constants`,
  `prop:new-deviation`, `eq:new-per-insertion`, `eq:local-field-size`.
-/

@[expose] public section

open Finset PiTensorProduct CoreLean.RetainedVariational

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {C : CubeSystem} {n m R₂ l : ℕ} [NeZero l]

/-- **The deviation bound of an insertion at the background of a flat history** ([WL]
`prop:new-deviation`, `eq:new-per-insertion`).  Let `u` be a term of order `n ≥ 1` without
large-field regions, with an axial background and regular data, and `U` its background at a field
`z` of the history set where the test function does not vanish.  Let `A` be a group with a connected
domain on the grid of side `M s`, `s = L^n`, which embeds in the torus, and `p` a traversal of its
step.  Let `Y` be an insertion on `X ⊆ X_A^+` which is covariant on `D₀`, vanishes at the trivial
pair, and is holomorphic and at most `B` on `𝒮_n(1)|_X ⊆ D₀`; and let the pair of `U` with its
current lie in `D₀`, with `‖Y‖ ≤ B` there.  Then
`‖Y(U, J(U))‖ ≤ H (4 C_box + 3) M / R₀ · B · Dev_p(A; U)`.

Here `H` stands for `c_h B₃`, `t` for the radius of the step and `R₀` for the Cauchy radius
(`eq:cauchy-constants`); `a₀`, `a₁`, `B₃`, `m`, `R₂` are the numbers of the support theorem which
gives the gauge (`lem:background-gauge`). -/
theorem InsertionGroup.norm_ofCurrent_le_of_axialBackground {M s : ℕ}
    (u : CoreTerm C G n) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (z : u.Field) {ε a₀ a₁ B₃ : ℝ} {g : CubeGrid C.size} {κ : Type*} [DecidableEq κ] [Finite κ]
    {γ : κ → List (Bond C.size)} {h : s * l = C.size} {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ}
    (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (H β cF t R₀ B : ℝ)
    (X : Finset (Site C.size)) (D₀ : Set (PairOn N X))
    (Y : PairOn N X → ⨂[ℂ] i : A.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hK : RetainedSupportOrbitAtCutoffs c.hG C.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G c.r C.L) (ha₁ : a₁ ≤ a₀) (hB₃ : 0 ≤ B₃)
    (hL : 11 ≤ C.L) (hn : 1 ≤ n) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : C.L * R₂ * C.L ^ m ≤ M)
    (hax : u.HasAxialBackground c 𝔱) (hmin : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (hZ : u.label.NoLargeFields) (hreg : u.DataRegular c ε) (hz : z ∈ u.history)
    (hχ : u.testFunction c z ≠ 0) (hε₀ : 0 ≤ ε) (hε : ε ≤ c.a₁v)
    (hεa : c.minimiser.B₃ * ε ≤ a₀)
    (hM : M = C.L ^ C.eM) (hs : s = C.L ^ n) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M)
    (hconn : Cubes.IsTouchConn A.domain) (hX : X ⊆ A.dependenceSet ρ) (hH : 0 < H)
    (hBH : B₃ ≤ H) (hR₀ : 0 < R₀) (hRt : R₀ ≤ t) (hsmall : R₀ ≤ 1 / 512)
    (hcurv : 10 * R₀ ≤ cF * t) (hRH : R₀ ≤ H * a₁ * R₂ * (C.L ^ m : ℕ))
    (hUD : PairOn.ofCurrent (C.toScales.spacing 0) c.hG X (u.backgroundField z).toConfig ∈ D₀)
    (hD : stepNbhd G C.toScales β cF n t 1 X ⊆ D₀)
    (hhol : PairOn.HolomorphicOn G (stepNbhd G C.toScales β cF n t 1 X) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) A.intervals D₀ Y)
    (hzero : Y PairOn.trivial = 0) (hB : ∀ q ∈ stepNbhd G C.toScales β cF n t 1 X, ‖Y q‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (C.toScales.spacing 0) c.hG X
      (u.backgroundField z).toConfig)‖ ≤ B) :
    ‖Y (PairOn.ofCurrent (C.toScales.spacing 0) c.hG X (u.backgroundField z).toConfig)‖ ≤
      H * (4 * (boxConstant : ℝ) + 3) * M / R₀ * B *
        A.insertionDeviation M (boxConstant * M) p (u.backgroundField z) := by
  obtain ⟨T, δ, he, hTn, hcrit⟩ :=
    hax.exists_isCritical_torus_dilation hmin hn hZ hreg hz hχ hε₀ hε hεa
  obtain ⟨hξ, Q, b, hQ, hb, hgauge⟩ := A.exists_gauge_data_of_dilation δ _ (u.backgroundField z)
    c.hr c.hG p ρ hK hc ha₁ hB₃ hL (hn.trans_eq hTn.symm) hm hR₂ hRM hcrit hM (hTn.symm ▸ hs)
    hside hρ hγ hA hp
  rw [hTn] at hξ
  refine A.norm_ofCurrent_le_mul_insertionDeviation c.hG p π (u.backgroundField z) Q b H β cF t R₀
    _ B X D₀ Y hside hconn hp hQ hb rfl hH.le hR₀ hRt hsmall hcurv hUD hD hhol hcov hzero hB hUB
    fun hlt ↦ ?_
  obtain ⟨w, F, hlie, hF, hgrad⟩ := hgauge H R₀ _ hBH hH (by simpa only [mul_assoc] using hRH)
    rfl hlt
  exact ⟨w, PairOn.exists_scaled_gauge_data c.hG C.toScales n (u.backgroundField z) X _ w F
    (T.spacing 0) _ hX hξ (fun e _ ↦ hlie e.1 e.2) hF
    fun y μ ν hy ↦ hgrad y (hy (mem_plaqCorners_self y μ ν)) (μ, ν)⟩

namespace FullDressedLoopForm

variable {u : CoreTerm C G n} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {d : κ → ℕ} {Λ : ℝ}

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **A bound of the insertion on the domain of its production** ([WL] `eq:production-space`), as a
real number: if `sup_{𝒟_W} ‖Y_W‖ ≤ B` then `‖Y_W(q, o)‖ ≤ B` at every
point `(q, o)` of `𝒟_W`. -/
theorem norm_insertion_le_of_productionSup_le (F : FullDressedLoopForm u γ (d := d))
    {b : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {W : TermGroup C γ u.label.ord_le}
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : F.productionSup b bs W ≤ ENNReal.ofReal B) {q o}
    (hq : (q, o) ∈ F.productionSpace b bs W) : ‖F.insertion W q o‖ ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB₀, ofReal_norm]
  exact (F.enorm_insertion_le_productionSup b bs hq).trans hB

/-- **The weighted deviation bound of a new insertion** ([WL] `prop:new-deviation`,
`eq:new-per-insertion` with the factor `b_𝒢 = (C_g / (c_an ᾱ)) e^{θ(𝒢)} S_𝒢`).  Let `u` be a term of
order `n` without large-field regions, with an axial background and regular data, and `U` its
background at a field `z` of the history set where the test function does not vanish and the outer
variables are zero.  Let `W` be a group made at the step `n` which embeds in the torus, with a
connected domain, and `p` a traversal of its step.  Let its insertion be covariant on its domain,
which contains the domain `𝒟_W` of its production, vanish at the trivial pair, and be holomorphic
on `𝒮_n(1)|_{X^+_W}`; let `sup_{𝒟_W} ‖Y_W‖ ≤ B`, and let the pair of `U` with its current lie in
`𝒮_n(U)|_{X^+_W}`, with `(1, 0)` and `(U, 0)` real configurations of the step.  Then
`e^{θ(W)} ‖Y_W(U, J(U))‖ ≤ H (4 C_box + 3) M / R₀ · e^{θ(W)} B · Dev_p(W; U)`, with `H` for
`c_h B₃` and `R₀` for the Cauchy radius (`eq:cauchy-constants`). -/
theorem weighted_insertionAt_le_of_axialBackground [Finite κ]
    (u : CoreTerm C G n) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (z : u.Field) {ε a₀ a₁ B₃ : ℝ} {h : C.L ^ n * l = C.size} {ℓ : κ → Loop l} {a : ℕ}
    (π : ∀ i, UnitaryRep G (d i)) (F : FullDressedLoopForm u γ (d := d))
    (W : TermGroup C γ u.label.ord_le) (p : κ × ℕ) (b : DressedLoopConstants Λ)
    (bs : ℕ → DressedLoopBounds) (H R₀ B : ℝ)
    (hK : RetainedSupportOrbitAtCutoffs c.hG C.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G c.r C.L) (ha₁ : a₁ ≤ a₀) (hB₃ : 0 ≤ B₃)
    (hL : 11 ≤ C.L) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : C.L * R₂ * C.L ^ m ≤ C.M)
    (hax : u.HasAxialBackground c 𝔱) (hmin : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (hZ : u.label.NoLargeFields) (hreg : u.DataRegular c ε) (hz : z ∈ u.history)
    (hχ : u.testFunction c z ≠ 0) (hε₀ : 0 ≤ ε) (hε : ε ≤ c.a₁v)
    (hεa : c.minimiser.B₃ * ε ≤ a₀)
    (hWn : (W.1 : ℕ) + 1 = n) (hl : l = C.cellNum n)
    (hρ : 2 * (C.L ^ n + 8 * C.M) ≤ C.M * C.L ^ n) (hγ : IsStepLoops γ (C.L ^ n) l h ℓ Λ a)
    (hW : W.Embeds) (hp : p ∈ W.2.traversals C.M) (hconn : Cubes.IsTouchConn W.2.domain)
    (hH : 0 < H) (hBH : B₃ ≤ H) (hR₀ : 0 < R₀) (hRt : R₀ ≤ (bs n).stepRadius)
    (hsmall : R₀ ≤ 1 / 512) (hcurv : 10 * R₀ ≤ b.cF * (bs n).stepRadius)
    (hRH : R₀ ≤ H * a₁ * R₂ * (C.L ^ m : ℕ))
    (hout : u.outerVariables z = 0) (hone : ((1 : GField G C.size), 0) ∈ F.realConf n)
    (hreal : (u.backgroundField z, 0) ∈ F.realConf n)
    (hUD : PairOn.ofCurrent (C.toScales.spacing 0) c.hG (W.2.dependenceSet (8 * C.M))
      (u.backgroundField z).toConfig ∈ W.productionNbhd b bs (u.backgroundField z))
    (hD : ∀ q ∈ F.productionSpace b bs W, q.1 ∈ F.domain W)
    (hhol : PairOn.HolomorphicOn G (W.productionNbhd b bs (1 : GField G C.size))
      (fun q ↦ F.insertion W q 0))
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) W.2.intervals (F.domain W)
      (fun q ↦ F.insertion W q 0))
    (hzero : F.insertion W PairOn.trivial 0 = 0) (hB₀ : 0 ≤ B)
    (hB : F.productionSup b bs W ≤ ENNReal.ofReal B) :
    Real.exp (F.θ W) *
        ‖F.toDressedLoopForm.insertionAt (C.toScales.spacing 0) c.hG z W‖ ≤
      (H * (4 * (boxConstant : ℝ) + 3) * C.M / R₀ * Real.exp (F.θ W) * B) *
        W.insertionDeviation p (u.backgroundField z) := by
  have hnbhd : W.productionNbhd b bs (1 : GField G C.size) =
      stepNbhd G C.toScales b.βd b.cF n (bs n).stepRadius 1 (W.2.dependenceSet (8 * C.M)) := by
    rw [TermGroup.productionNbhd, hWn, GField.toConfig_one]
  have hside : (C.groupGrid u.label.ord_le W.1).side = C.M * C.L ^ n := by
    rw [CubeSystem.pi_side, hWn]
  have hWl : W.2.Embeds C.M (boxConstant * C.M) l :=
    hl.trans (congrArg C.cellNum hWn.symm) ▸ hW
  have hmem_one : ∀ q ∈ W.productionNbhd b bs (1 : GField G C.size),
      (q, 0) ∈ F.productionSpace b bs W :=
    fun _ hq ↦ mem_productionSpace_of_mem_productionNbhd (hWn.symm ▸ hone) hq
  have hmem_bg : (PairOn.ofCurrent (C.toScales.spacing 0) c.hG (W.2.dependenceSet (8 * C.M))
      (u.backgroundField z).toConfig, 0) ∈ F.productionSpace b bs W :=
    mem_productionSpace_of_mem_productionNbhd (hWn.symm ▸ hreal) hUD
  have hsub : ∀ q ∈ W.productionNbhd b bs (1 : GField G C.size), q ∈ F.domain W :=
    fun q hq ↦ hD _ (hmem_one q hq)
  have hle : ∀ q ∈ W.productionNbhd b bs (1 : GField G C.size), ‖F.insertion W q 0‖ ≤ B :=
    fun q hq ↦ F.norm_insertion_le_of_productionSup_le hB₀ hB (hmem_one q hq)
  rw [hnbhd] at hhol hsub hle
  have key := W.2.toInsertionGroup.norm_ofCurrent_le_of_axialBackground u c 𝔱 z p (8 * C.M) π H
    b.βd b.cF (bs n).stepRadius R₀ B _ (F.domain W) (fun q ↦ F.insertion W q 0) hK hc ha₁ hB₃ hL
    (by omega) hm hR₂ hRM hax hmin hZ hreg hz hχ hε₀ hε hεa rfl rfl hside hρ hγ hWl hp hconn
    subset_rfl hH hBH hR₀ hRt hsmall hcurv hRH (hD _ hmem_bg) hsub hhol hcov hzero hle
    (F.norm_insertion_le_of_productionSup_le hB₀ hB hmem_bg)
  rw [DressedLoopForm.insertionAt, hout, CoreTerm.backgroundConfig_eq]
  refine (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le).trans_eq ?_
  rw [TermGroup.insertionDeviation]
  ring

end FullDressedLoopForm

end CoreLean.WilsonLoop
