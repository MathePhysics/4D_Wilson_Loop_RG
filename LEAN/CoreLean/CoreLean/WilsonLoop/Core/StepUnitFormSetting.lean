import CoreLean.WilsonLoop.Core.PairConeAverages
import CoreLean.WilsonLoop.Core.StepUnitFormBridge

/-!
# Upstream's setting of a step is the coordinate setting of our form

Upstream's form of the unit lattice `RetainedUnit.unitBil` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`) takes a coordinate
setting `σ` as an argument independent of the pair; upstream's setting of a step
(`RetainedUnit.retained_unit_linearising_step`, `prop:unit-linearising`(iv)) has the coarse bonds
`𝖼(𝒪)` and the reference configuration `σ.Vref = V^{(n)} = M^n(U_{n+1})` with upstream's
holomorphic averages (`RetainedUnit.averaged`: `inN = True`, the series `LogM`).  Our form reads
`V^{(n)}` with the averages of the Core (`Average.InBall r`, `Average.logU`), and only on the blocks
`B¹(c)`, `c ∈ 𝖼(𝒪)`, and `B(L y)`, `y ∈ Γ_{n+1}` (`CoordSetting.IsUnitFormSetting`).

This file proves that at the background `U_{n+1}` of a step the two averages agree on these blocks
(`lem:average-domain`(i) with `prop:regular-averages`(ii) on the cones up to the scale `n + 1`), so
that every coordinate setting of radius `r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and the
reference configuration `V^{(n)}` of upstream is a coordinate setting of our data of the step; and
it concludes that our form of the unit lattice of the step is upstream's form at such a setting,
on the functions on `𝖻(𝒪)`.

## Main statements

* `CoreLean.MultiscaleAverages.AgreeCone.Mpow_eq_of_inBoxB`, `AgreeCone.Mpow_eq_of_bm`: on a cone
  of agreement up to `J`, the iterated averages of an order `l < J` agree on the bonds of the box
  `B(c₋) ∪ B(c₊)` of a bond of `T^{(l+1)}` with both ends in the cone, and of the block of a
  point of the cone.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.agreeCone_stepBackground`: at the background of a
  step, the Core's averages and upstream's holomorphic ones agree on the cone up to the scale
  `n + 1` below every union `W ⊆ Ω_n` of cells of `T^{(n+1)}`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.Mpow_eq_averaged_of_inBc`,
  `Mpow_eq_averaged_of_bm`: the two averages `V^{(n)}` agree on the blocks `B¹(c)`,
  `c ∈ 𝖼(𝒪)`, and `B(L y)`, `y ∈ Γ_{n+1}`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isUnitFormSetting`: a setting of radius
  `r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's reference configuration `V^{(n)}` is
  a coordinate setting of the data of the step.
* `CoreLean.WilsonLoop.DomainSeq.stepBackground_agrees_and_isUnitFormSetting`: at the background,
  with one number `α`, the operators of the pair are upstream's and the settings above are
  coordinate settings of the data.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_unitForm_eq_unitBil`,
  `stepBackgroundData_unitForm_self`: at the background of a step, our form of the unit lattice is
  the symmetrisation of upstream's `unitBil`, and upstream's `unitForm` on the diagonal, at such a
  setting, on the functions on `𝖻(𝒪)`.

## Implementation notes

* **One more scale.**  `Core/PairConeAverages.lean` compares the averages on the cones of the
  layers of the old sequence, up to the scale `n`.  The blocks read by the form are blocks of
  points of `T^{(n+1)}`, so the cones here go up to the scale `n + 1`; they lie below the blocks of
  the bonds of `𝖼(𝒪)` (which lie in `Ω_n`, `lem:layer-bonds`(i)) and below `Ω_{n+1}`.  The
  plaquettes of the background there are at most `B_3 ε₁ (a₀/a_n)²` (`thm:minimiser`(i)).
* **The radius.**  The setting is asked to have the radius `r₀(r_M)` with `r_M = r_G/(16L)`
  (`IsUnitFormSetting.of_r0`); upstream's `retained_unit_linearising_step` provides a setting of
  radius `r₀(r_M)` for every `r_M > 0`.
* **The setting is a hypothesis of the statements, not a construction.**  The statements quantify
  over the settings `σ` with the two properties which `retained_unit_linearising_step` gives
  (`σ.cset = 𝖼(𝒪)`, `σ.Vref = V^{(n)}`); that theorem takes upstream's data of a step
  (`RetainedUnit.StepData`), which are not yet derived from our setting of a step.

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`(i), `prop:regular-averages`(ii),
  `lem:layer-bonds`(i), `thm:minimiser`(i), `def:step-setting`, `def:coordinate-setting`,
  `prop:unit-linearising`(iv), `def:unit-form`, `eq:unit-form`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Agreement on the blocks of a cone -/

namespace MultiscaleAverages.AgreeCone

open RelativeAverage AxialReference BlockHolonomies

variable {h m k : ℕ} {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}
  {J : ℕ} {X : ∀ l, Set (Site (nn h m k l))}

/-- **On a cone of agreement the averages agree on the box of a bond of the cone**: if the sets
`X_l` form a cone of agreement up to `J ≤ k` of two group means, then for `l < J` the iterated
averages of the order `l` agree on the bonds of the box `B(c₋) ∪ B(c₊)` (`InBoxB`, upstream's
`B¹(c)`) of a bond `c = (L y, κ)` of `T^{(l)}` whose ends `y`, `y + e_κ` lie in `X_{l+1}`. -/
theorem Mpow_eq_of_inBoxB (hX : AgreeCone h m k inN inN' log log' U J X) (hJ : J ≤ k) {l : ℕ}
    (hl : l < J) {y : Site (nn h m k (l + 1))} {κ : Fin 4} (hy : y ∈ X (l + 1))
    (hy' : y + unit _ κ ∈ X (l + 1)) {b : Fin 4 × Site (nn h m k l)}
    (hb : b ∈ Form1.bondsIn (InBoxB (up h m k l y) h κ)) :
    Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U l b.1 b.2 :=
  hX.Mpow_eq l hl b
    ⟨mem_of_inBoxB_up (by omega) (hX.isBlockClosed l hl y hy) (hX.isBlockClosed l hl _ hy') hb.1,
      mem_of_inBoxB_up (by omega) (hX.isBlockClosed l hl y hy) (hX.isBlockClosed l hl _ hy') hb.2⟩

/-- **On a cone of agreement the averages agree on the block of a point of the cone**: if the sets
`X_l` form a cone of agreement up to `J` of two group means, then for `l < J` the iterated averages
of the order `l` agree on the bonds of the block `B(L y)` of a point `y ∈ X_{l+1}`. -/
theorem Mpow_eq_of_bm (hX : AgreeCone h m k inN inN' log log' U J X) {l : ℕ} (hl : l < J)
    {y : Site (nn h m k (l + 1))} (hy : y ∈ X (l + 1)) {b : Fin 4 × Site (nn h m k l)}
    (hb : b ∈ Form1.bondsIn (Bm (up h m k l y) h)) :
    Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U l b.1 b.2 :=
  hX.Mpow_eq l hl b ⟨hX.isBlockClosed l hl y hy (mem_regB_of_bm hb.1),
    hX.isBlockClosed l hl y hy (mem_regB_of_bm hb.2)⟩

end MultiscaleAverages.AgreeCone

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit
  PairConcrete

namespace DomainSeq

/-! ### The averages at the background of a step, up to the scale `n + 1` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}

/-- **At the background of a step the averages agree on the cone below a union of cells of
`T^{(n+1)}` inside `Ω_n`** (Core, `lem:average-domain`(i) with `prop:regular-averages`(ii), up to
the scale `n + 1`): for a connected `G`, in the setting of a step with `L ≤ M_c`, `0 ≤ B_3`,
`ε₁ ≤ a^v_1` and `B_3 ε₁ ≤ c₂` (`regAvgSmallConst`), for every transport rule and every union
`W ⊆ Ω_n` of cells of `T^{(n+1)}`, the sets `centresIn W l` form a cone of agreement up to `n + 1`
of the iterated averages of the background `U_{n+1}` with the logarithm on the ball (the Core's
`M`) and of upstream's holomorphic iterated averages.  The plaquettes of the background on `Ω_n`
are at most `B_3 ε₁ (a₀/a_n)²` (`IsStepSetting.plaqDev_stepBackgroundField_le`). -/
theorem IsStepSetting.agreeCone_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k) {W : Finset (Site S.size)} (hW : (S.cells (n + 1) hn).IsUnion W)
    (hWΩ : W ⊆ D.Ω n) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast S.size_eq_nn) (n + 1)
      (S.centresIn W) := by
  have H := S.agreeCone_centresIn_of_plaqDev_le hr hn hW (mul_nonneg hB₃ hset.nonneg) hc
    fun x ν ρ hx ↦ by
      simpa using hset.plaqDev_stepBackgroundField_le hconn hLMc hB₃ hε₁ 𝔱 (i := n) (by omega)
        (hx.trans hWΩ)
  rwa [GField.toConfig_cast] at H

/-- **The two averages `V^{(n)}` of the background agree on the blocks `B¹(c)`, `c ∈ 𝖼(𝒪)`**
(Core, `lem:average-domain`(i), `lem:layer-bonds`(i)): under the hypotheses of
`IsStepSetting.agreeCone_stepBackground`, at every bond of the two blocks `B¹(c)` of a bond `c` of
upstream's `𝖼(𝒪)` of `D.toSeqDom`, the average `M^n(U_{n+1})` of the Core is upstream's
`averaged`.  The blocks lie in the cone below the blocks of the ends of `c`, which lie in `Ω_n`. -/
theorem IsStepSetting.Mpow_eq_averaged_of_inBc
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k) {c : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hcO : c ∈ cO D.toSeqDom n)
    {b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hb : b ∈ Form1.bondsIn (InBc (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c)
      (hS D.toSeqDom) c.1)) :
    Mpow (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r) Average.logU
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n)) n b.1 b.2 =
      averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n b.1 b.2 := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
  have hc' := (D.cast_mem_cO_iff hn (μ, y)).1 hcO
  have hWΩ : S.bondCells hn (μ, y) ⊆ D.Ω n := by
    simpa using D.bondCells_subset_Ω_pred_of_mem_bondsMeeting (hset.two_mul_L_le hLMc) hn hc'
  have hX := hset.agreeCone_stepBackground hconn hLMc hB₃ hε₁ hc 𝔱 hn
    (S.isUnion_bondCells hn (μ, y)) hWΩ
  have hy : y.cast (Scales.cellNum_eq_nn hn) ∈ S.centresIn (S.bondCells hn (μ, y)) (n + 1) :=
    (Scales.cast_mem_centresIn_iff hn).2 (S.centre_mem_bondCells_left hn (μ, y))
  have hy' : y.cast (Scales.cellNum_eq_nn hn) + unit _ μ ∈
      S.centresIn (S.bondCells hn (μ, y)) (n + 1) := by
    rw [← Site.cast_add_unit]
    exact (Scales.cast_mem_centresIn_iff hn).2 (S.centre_mem_bondCells_right hn (μ, y))
  exact hX.Mpow_eq_of_inBoxB hn (Nat.lt_succ_self n) hy hy' hb

/-- **The two averages `V^{(n)}` of the background agree on the blocks `B(L y)`, `y ∈ Γ_{n+1}`**
(Core, `lem:average-domain`(i)): under the hypotheses of `IsStepSetting.agreeCone_stepBackground`,
at every bond of the block `B(L y)` of a point `y` of upstream's layer `Γ_{n+1}` of `D.toSeqDom`,
the average `M^n(U_{n+1})` of the Core is upstream's `averaged`.  The block lies in the cone below
`Ω_{n+1}`, a union of cells of `T^{(n+1)}` inside `Ω_n`. -/
theorem IsStepSetting.Mpow_eq_averaged_of_bm
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k) {y : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hy : y ∈ stepLayerSites D.toSeqDom n)
    {b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hb : b ∈ Form1.bondsIn
      (AxialReference.Bm (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y) (hS D.toSeqDom))) :
    Mpow (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r) Average.logU
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n)) n b.1 b.2 =
      averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n b.1 b.2 := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
  have hyΓ := (D.levelPoint_cast_mem_Γ_iff hn y).1 (mem_stepLayerSites.1 hy)
  have hX := hset.agreeCone_stepBackground hconn hLMc hB₃ hε₁ hc 𝔱 hn (D.isUnion_cells hn)
    (D.Ω_anti (Nat.le_succ n))
  have hy' : y.cast (Scales.cellNum_eq_nn hn) ∈ S.centresIn (D.Ω (n + 1)) (n + 1) :=
    (Scales.cast_mem_centresIn_iff hn).2 (Finset.mem_sdiff.1 (D.mem_layer.1 hyΓ)).1
  exact hX.Mpow_eq_of_bm (Nat.lt_succ_self n) hy' hb

/-! ### Upstream's setting of a step -/

/-- **Upstream's setting of a step is a coordinate setting of our data of the step** (Core,
`def:coordinate-setting`, `def:unit-form`, `prop:unit-linearising`(iv)): for a connected `G`, in
the setting of a step with `L ≤ M_c`, `0 ≤ B_3`, `ε₁ ≤ a^v_1` and `B_3 ε₁ ≤ c₂`, for every
transport rule, a coordinate setting `σ` of radius `r₀(r_G/(16L))` whose coarse bonds are `𝖼(𝒪)`
and whose reference configuration is upstream's `V^{(n)} = M^n(U_{n+1})` (`averaged`, the
holomorphic averages), as in `RetainedUnit.retained_unit_linearising_step`, is a coordinate
setting of the data of the step at the background (`CoordSetting.IsUnitFormSetting`): there the
holomorphic `V^{(n)}` is the Core's on the blocks which the form reads
(`IsStepSetting.Mpow_eq_averaged_of_inBc`, `IsStepSetting.Mpow_eq_averaged_of_bm`), and the radius
gives the rest (`IsUnitFormSetting.of_r0`). -/
theorem IsStepSetting.isUnitFormSetting
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k)
    (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n)
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref =
      averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n) :
    σ.IsUnitFormSetting (hn) r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) :=
  CoordSetting.IsUnitFormSetting.of_r0 hr σ (fun c hcσ ↦ (hcset c).1 hcσ)
    (Finset.ext fun c ↦ (hcset c).trans (D.mem_coarse_cast_stepCoordinateSets hn).symm)
    (fun c hcσ b hb ↦ by
      rw [hVref]
      exact (hset.Mpow_eq_averaged_of_inBc hconn hLMc hB₃ hε₁ hc 𝔱 hn ((hcset c).1 hcσ) hb).symm)
    (fun y hy b hb ↦ by
      rw [hVref]
      exact (hset.Mpow_eq_averaged_of_bm hconn hLMc hB₃ hε₁ hc 𝔱 hn hy hb).symm)

/-! ### The form of the unit lattice of a step at the background -/

/-- **At the background of a step, upstream's settings of the step are settings of our data, and
the operators of the pair are upstream's** (Core, `def:unit-form`, `def:coordinate-setting`,
`prop:unit-linearising`(iv), `lem:average-domain`(i)): for a connected `G` there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for every transport rule, the averages of the pair of the old
sequence at the background agree with upstream's holomorphic ones on the cones of the layers
(`stepBackgroundData_pair_agreesWithHolomorphic`), and every coordinate setting `σ` of radius
`r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's reference configuration
`V^{(n)} = M^n(U_{n+1})` is a coordinate setting of the data of the step
(`IsStepSetting.isUnitFormSetting`). -/
theorem stepBackground_agrees_and_isUnitFormSetting
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.AgreesWithHolomorphic ∧
      ∀ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) →
        σ.Vref = averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n →
        σ.IsUnitFormSetting (hn) r
          ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
          ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) := by
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun S hS ↦ absurd (hS ▸ S.L_pos) hL⟩
  obtain ⟨α, hα, hagree⟩ := stepBackgroundData_pair_agreesWithHolomorphic hconn hr hG L
  refine ⟨min α (meanTransportConst G r L), lt_min hα (meanTransportConst_pos G hr.pos hL),
    fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB ↦ ⟨?_, ?_⟩⟩
  · exact hagree S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ (hαB.trans (min_le_left _ _))
  · subst hS
    have hε₁ := hset.le_a₁v_of_one_le hB₃
    have hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L := by
      refine le_regAvgSmallConst_of_two_mul_le ?_
      nlinarith [hαB.trans (min_le_right _ _)]
    exact fun σ hcset hVref ↦
      hset.isUnitFormSetting hconn hLMc (by linarith) hε₁ hc 𝔱 hn σ hcset hVref

/-- **At the background of a step our form of the unit lattice is the symmetrisation of upstream's
`unitBil`** (Core, `def:unit-form`, `eq:unit-form`, `prop:unit-linearising`(iv)): for a connected
`G` there is a number `α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a
step with `L ≤ M_c`, `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for every transport rule and every
coordinate setting `σ` of radius `r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)` and upstream's
reference configuration `V^{(n)} = M^n(U_{n+1})` (the settings of
`RetainedUnit.retained_unit_linearising_step`), our form of the unit lattice of the step at the
background, at two functions on `𝖻(𝒪)` (forms of upstream's `T^{(n)}` vanishing off `𝖻(𝒪)`, read
on the unit lattice of `T^{(n+1)}`), is the symmetrisation of upstream's `unitBil` of the torus at
the background pair `(U_{n+1}, J(U_{n+1}))` and `σ`. -/
theorem stepBackgroundData_unitForm_eq_unitBil
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      ∀ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) →
        σ.Vref = averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n →
        ∀ X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n),
          (∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) → (∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) →
          unitForm hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
              (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
            (2 : ℂ)⁻¹ *
              (unitBil hG D.toSeqDom n Set.univ
                  ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
                  (Form1.cast (D.size_eq_N0_oldSeq n) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)) σ X X' +
                unitBil hG D.toSeqDom n Set.univ
                  ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
                  (Form1.cast (D.size_eq_N0_oldSeq n) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)) σ X'
                  X) := by
  obtain ⟨α, hα, H⟩ := stepBackground_agrees_and_isUnitFormSetting hconn hr hG L
  refine ⟨α, hα, fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB σ hcset hVref
    X X' hX hX' ↦ ?_⟩
  obtain ⟨hagree, hσ⟩ := H S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB
  unfold stepBackgroundData
  exact D.unitForm_stepData_cast_eq_unitBil hG (hagree.blockOperator_torus hG rfl rfl).symm
    (hagree.H1_torus hG rfl rfl).symm (hσ σ hcset hVref) hX hX'

/-- **`eq:unit-form` at the background of a step: our form of the unit lattice is upstream's
`unitForm` on the diagonal** (Core, `def:unit-form`, `eq:unit-form`), at the settings of
`RetainedUnit.retained_unit_linearising_step`, on the functions on `𝖻(𝒪)`, under the hypotheses of
`stepBackgroundData_unitForm_eq_unitBil`.  Upstream's statements about `RetainedUnit.unitForm` at
such a setting are so statements about our form of the step. -/
theorem stepBackgroundData_unitForm_self
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      ∀ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) →
        σ.Vref = averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n →
        ∀ X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n),
          (∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) →
          unitForm hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
              (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) =
            RetainedUnit.unitForm hG D.toSeqDom n Set.univ
              ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
              (Form1.cast (D.size_eq_N0_oldSeq n) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)) σ X := by
  obtain ⟨α, hα, H⟩ := stepBackground_agrees_and_isUnitFormSetting hconn hr hG L
  refine ⟨α, hα, fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB σ hcset hVref
    X hX ↦ ?_⟩
  obtain ⟨hagree, hσ⟩ := H S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB
  unfold stepBackgroundData
  exact D.unitForm_stepData_cast_eq_unitForm hG (hagree.blockOperator_torus hG rfl rfl).symm
    (hagree.H1_torus hG rfl rfl).symm (hσ σ hcset hVref) hX

end DomainSeq

end WilsonLoop

end CoreLean
