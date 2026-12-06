import CoreLean.WilsonLoop.Core.PairConcreteCongr
import CoreLean.WilsonLoop.Core.StepMeanTransports

/-!
# The operators of the Core's pairs are upstream's: the averages agree on the cones

The operators of a pair of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`,
`def:landau-operators`) are built on the average `M` of `def:average`, whose logarithm is taken on
the ball of radius `r_G` (`pairData`: upstream's `PairConcrete.Data` with `Average.InBall r` and
`Average.logU`); off the ball `M` takes the second branch `U([c])` of `eq:average`.  Upstream's
analytic bounds on these operators are stated for the holomorphic average (`inN = True`, the series
`LogM`; upstream's `WalkLocal.retainedFunctionalData`).  The two averages agree at a bond whose
loops lie in the ball (`MultiscaleAverages.Mpow_LogM_apply_of_cone`,
`CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM`), and the operators read the averages only on
the cones of the layers (`Core/PairConcreteCongr.lean`).  This file proves that on these cones the
loops do lie in the ball when the field has the plaquettes of a regular field with a small constant
(`lem:average-domain`(i) with `prop:regular-averages`(ii)), and so at the background of a step:
there the operators of the Core's pair are upstream's.

## Main statements

* `CoreLean.WilsonLoop.Scales.agreeCone_centresIn`: on the domain of the averages read on a union
  `W` of cells of `T^{(J)}`, the sets `centresIn W l` form a cone of agreement of the two
  averages up to the scale `J`.
* `CoreLean.WilsonLoop.Scales.agreeCone_centresIn_of_plaqDev_le`: the same from bounds on the
  plaquettes of the fine field on `W`.
* `CoreLean.WilsonLoop.DomainSeq.agreeOnLayerCones_pairData`: for a field with the plaquettes of a
  regular field with a small constant, the two averages agree on the cones of the layers of the
  sequence, so that every operator of the Core's pair is the operator of upstream's holomorphic
  pair (`PairConcrete.G1_withAverages`, …).
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_agreesWithHolomorphic_of_le`,
  `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_agreesWithHolomorphic`: at the background
  of a step, the averages of the pair of the old sequence agree with upstream's on the cones of its
  layers (`PairConcrete.Data.AgreesWithHolomorphic`), with the number `α` of the mean transports;
  `stepBackgroundData_pair_hasMeanTransports_and_agrees` gives both at once.

## Implementation notes

* **The radius.**  The loops of a bond lie in the ball of radius `r_G` when the plaquettes of the
  two blocks of the bond are at most `α` with `√N · 4L² α ≤ r_G`
  (`GField.avgLoopsAt_of_plaqBoundHS`, `lem:average-domain`(i)); the plaquettes of the averages
  `M^l(𝐔)` on the cones are at most `2a` (`prop:regular-averages`(ii)).  The constant `c₂` of
  `prop:regular-averages` is at most the constant `α_M = avgDomainConst N r L` of
  `lem:average-domain`, so `a ≤ c₂` gives
  `√N · 4L² (2a) ≤ r_G` (`sqrt_mul_two_mul_le_of_le_regAvgSmallConst`), and the step asks the
  bound `2 B_3 ε₁ ≤ meanTransportConst G r L` of the mean transports, nothing more.  The same
  bound on upstream's lattices is `RelativeAverage.loopsIn_of_plaqBoundHS`, by which the cone
  conditions of the mean transports ask the loops in the ball (`Core/PairMeanTransports.lean`).

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`(i), `def:regular-fields`(i),
  `prop:regular-averages`(ii), `lem:layer-bonds`, `def:operators`, `def:landau-operators`,
  `def:unit-form`, `def:step-setting`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages

/-! ### Cones of agreement below a union of cells -/

namespace Scales

variable {S : Scales} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  (hr : G.IsLogRadius r)

omit [NeZero N] in
include hr in
/-- **The averages agree on the cone below a union of cells** (Core, `def:average`,
`lem:average`(ii)): if `W` is a union of cells of `T^{(J)}`, `J ≤ k`, and the fine field `V` lies
in the domain of the averages read on `W` (`fineAvgDomainOn`: the loops of the bonds with both
ends in `W` lie in the ball of radius `r` at every order below `J`), then the sets `centresIn W l`
form a cone of agreement up to `J` (`AgreeCone`) of the iterated averages with the logarithm on the
ball (the Core's `M`) and of upstream's holomorphic iterated averages. -/
theorem agreeCone_centresIn {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size}
    (hV : V ∈ fineAvgDomainOn S hr W J hJ) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (V.cast S.size_eq_nn).toConfig J (S.centresIn W) where
  isBlockClosed := isBlockClosed_centresIn hJ hW
  Mpow_eq l hl b hb := by
    obtain ⟨μ, z⟩ := b
    obtain ⟨⟨hlk, h₁⟩, ⟨_, h₂⟩⟩ := hb
    obtain ⟨y, rfl⟩ := Site.cast_surjective (cellNum_eq_nn hlk) z
    rw [Site.cast_symm_cast] at h₁
    rw [← Site.cast_add_unit, Site.cast_symm_cast] at h₂
    rw [← fieldAverage_apply_eq_Mpow_LogM S hr hJ hW hV hl.le μ y h₁ h₂,
      ← toConfig_fieldAverage_cast hr S hlk, GField.toConfig_cast, Config.cast_apply_cast,
      GField.toConfig_apply]

include hr in
/-- **The averages agree on the cone below a union of cells, from the plaquettes** (Core,
`lem:average-domain`(i) with `prop:regular-averages`(ii) at every order of the cone): if `W` is a
union of cells of `T^{(J)}`, `J ≤ k`, on which the plaquettes of the fine gauge field `V` are at
most `a (a₀/a_{J-1})²`, with `0 ≤ a ≤ c₂` (`regAvgSmallConst`), then the sets `centresIn W l`
form a cone of agreement up to `J` of the Core's iterated averages and of upstream's holomorphic
ones.  The plaquettes of the averages on the cone are at most `2a`, and `a ≤ c₂ ≤ α_M` puts their
loops in the ball (`sqrt_mul_two_mul_le_of_le_regAvgSmallConst`). -/
theorem agreeCone_centresIn_of_plaqDev_le {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2) :
    AgreeCone S.blockRadius S.mT S.k (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (V.cast S.size_eq_nn).toConfig J (S.centresIn W) :=
  agreeCone_centresIn hr hJ hW <| mem_fineAvgDomainOn_of_plaqDev_le S hr hJ hW (α := fun _ ↦ 2 * a)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ sqrt_mul_two_mul_le_of_le_regAvgSmallConst S.L_pos hc)
    fun _ hi p hp ↦
      plaqDev_fieldAverage_le_two_mul_of_le S hr hJ hW (n := J - 1) (by omega) ha hc hV
        (by omega) p hp

omit [CompactSpace G.carrier] [NeZero N] in
/-- A bond of `T^{(j)}` of `S`, read on upstream's lattice, has both ends in `centresIn W j` iff
the centres of its ends lie in `W`. -/
theorem cast_mem_bondsIn_centresIn_iff {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    {κ : Fin 4} {y : Site (S.cellNum j)} :
    (κ, y.cast (cellNum_eq_nn hj)) ∈ Form1.bondsIn (· ∈ S.centresIn W j) ↔
      (S.cells j hj).centre y ∈ W ∧ (S.cells j hj).centre (y + unit _ κ) ∈ W := by
  rw [Form1.mem_bondsIn, ← Site.cast_add_unit, cast_mem_centresIn_iff hj,
    cast_mem_centresIn_iff hj]
  rfl

end Scales

/-! ### The pairs of a sequence -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- **The Core's averages agree with upstream's on the cones of the layers** (Core,
`def:average`, `lem:average-domain`(i), `prop:regular-averages`(ii), `lem:layer-bonds`): for a
sequence of domains with `2L ≤ RM` and a fine gauge field `V` whose plaquettes with corners in
`Ω_i` are at most `a (a₀/a_i)²` for every `i ≤ k` (the plaquettes of `𝔘(a)`,
`def:regular-fields`(i)), with `0 ≤ a ≤ c₂`, the iterated averages with
the logarithm on the ball of radius `r` and upstream's holomorphic iterated averages of `V` agree
on the cones of the layers.  Hence every operator of the Core's pair `(V, 𝐉)` of `D`
(`pairData`) is the operator of upstream's pair with the holomorphic average
(`PairConcrete.G1_withAverages`, `PairConcrete.H1_withAverages`, …), for every current `𝐉` and
every constant `𝖺`.

The cone below a bond `c` of the layer `Γ_j` lies in the blocks `B^j(c₋) ∪ B^j(c₊)`, a union of
cells of `T^{(j)}` inside `Ω_{j-1}` (`DomainSeq.bondCells_subset_Ω_pred`); the cone below a point
of `Γ_j` lies in `Ω_j`, a union of cells of `T^{(j)}` (`DomainSeq.isUnion_cells`). -/
theorem agreeOnLayerCones_pairData (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ i ≤ S.k, ∀ x ν ρ, plaqCorners x ν ρ ⊆ D.Ω i →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing i) ^ 2) :
    AgreeOnLayerCones D.toSeqDom (Average.InBall r) (fun _ ↦ True) Average.logU
      (fun W ↦ LogM (W : Mat)) (V.toConfig.cast D.size_eq_N0) := by
  have hU : V.toConfig.cast D.size_eq_N0 = (V.cast S.size_eq_nn).toConfig :=
    (GField.toConfig_cast _ _).symm
  rw [hU]
  refine ⟨fun c ↦ ?_, fun y ↦ ?_⟩
  · have hj : c.scale ≤ S.k := c.2.1
    have hb := D.mem_layerBonds_lbondSite c
    have hcrd : crd D.toSeqDom c.1.1 c.1.2.1 = (D.lbondSite c).cast (Scales.cellNum_eq_nn hj) :=
      (Site.cast_cast_symm _ _).symm
    refine ⟨_, S.agreeCone_centresIn_of_plaqDev_le hr hj (S.isUnion_bondCells hj _) ha hc
      fun x ν ρ hx ↦ hV _ (by omega) x ν ρ (hx.trans (D.bondCells_subset_Ω_pred hRM hj hb)), ?_⟩
    have hmem := (Scales.cast_mem_bondsIn_centresIn_iff
      (W := S.bondCells hj (c.1.2.2, D.lbondSite c)) hj (κ := c.1.2.2) (y := D.lbondSite c)).2
      ⟨S.centre_mem_bondCells_left hj (c.1.2.2, D.lbondSite c),
        S.centre_mem_bondCells_right hj (c.1.2.2, D.lbondSite c)⟩
    rw [← hcrd] at hmem
    exact hmem
  · have hj : y.1.1 ≤ S.k := y.2.1
    refine ⟨_, S.agreeCone_centresIn_of_plaqDev_le hr hj (D.isUnion_cells hj) ha hc
      fun x ν ρ hx ↦ hV _ (by omega) x ν ρ (hx.trans (D.Ω_anti (by omega))), ?_⟩
    rw [D.crd_eq_cast_bptSite]
    exact (Scales.cast_mem_centresIn_iff hj).2 (Finset.mem_sdiff.1 (D.centre_bptSite_mem y)).1

/-! ### The background of a step -/

/-- **The Core's averages agree with upstream's on the cones of the old sequence at the
background of a step, the general form** (Core, `def:unit-form`, `lem:average-domain`(i) with
`prop:regular-averages`(ii) at every scale `j ≤ n`): for a connected `G` there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every transport rule,
the averages of the pair of the old sequence at the background (`M` of `def:average`) agree with
upstream's holomorphic averages on the cones of the layers
(`PairConcrete.Data.AgreesWithHolomorphic`).  Every operator of that pair is then upstream's
operator at the holomorphic pair (`PairConcrete.G1_withAverages`, …).

The old sequence is the sequence of `D.truncate n` (`stepData_pair_of_truncate`); the background
has the plaquettes of `𝔘(B_3 ε₁)` (`IsStepSetting.plaqDev_stepBackgroundField_le`).  The number is
`α = meanTransportConst G r L`, that of `stepBackgroundData_pair_hasMeanTransports_of_le`. -/
theorem stepBackgroundData_pair_agreesWithHolomorphic_of_le
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 0 ≤ B₃ → ε₁ ≤ a₁v →
      2 * B₃ * ε₁ ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.AgreesWithHolomorphic := by
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun S hS ↦ absurd (hS ▸ S.L_pos) hL⟩
  refine ⟨meanTransportConst G r L, meanTransportConst_pos G hr.pos hL,
    fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hS
  exact D.stepData_pair_of_truncate r n hn (fun _ d ↦ d.AgreesWithHolomorphic) fun _ ↦
    (D.truncate n).agreeOnLayerCones_pairData hr (hset.two_mul_L_le hLMc)
      (mul_nonneg hB₃ hset.nonneg) (le_regAvgSmallConst_of_two_mul_le (by linarith))
      fun i hi x ν ρ hx ↦ hset.plaqDev_stepBackgroundField_le hconn hLMc hB₃ hε₁ 𝔱 hi
        (hx.trans (truncate_Ω_subset n i))

/-- **The Core's averages agree with upstream's on the cones of the old sequence at the
background of a step** (Core, `def:unit-form`, `lem:average-domain`(i) with
`prop:regular-averages`(ii) at every scale `j ≤ n`): for a connected `G` there is a number
`α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`,
`1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for every transport rule, the averages of the pair of the old
sequence at the background agree with upstream's holomorphic averages on the cones of the layers;
so `G_1`, `H_1`, `(Q G_1 Q^*)^{-1}` and every other operator of that pair are upstream's operators
at the holomorphic pair (`PairConcrete.G1_withAverages`, …).

This is the case `ε₁ ≤ a^v_1` (`IsStepSetting.le_a₁v_of_one_le`) of
`stepBackgroundData_pair_agreesWithHolomorphic_of_le`. -/
theorem stepBackgroundData_pair_agreesWithHolomorphic
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.AgreesWithHolomorphic := by
  obtain ⟨α, hα, h⟩ := stepBackgroundData_pair_agreesWithHolomorphic_of_le hconn hr hG L
  refine ⟨α, hα, fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB ↦ ?_⟩
  have hε₁ := hset.le_a₁v_of_one_le hB₃
  exact h S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc (by linarith) hε₁ (by nlinarith)

/-- **At the background of a step the pair of the old sequence has mean transports and its
averages are upstream's on the cones** (Core, `def:unit-form`: the background is "a pair at which
the operators exist and the transports are defined"; `lem:group-mean`, `lem:average-domain`(i),
`prop:regular-averages`(ii)): one number `α > 0`, depending on `L`, `G` and `r` only, serves both
`stepBackgroundData_pair_hasMeanTransports` and `stepBackgroundData_pair_agreesWithHolomorphic`,
so that upstream's statements about the holomorphic pair apply to the pair of the step. -/
theorem stepBackgroundData_pair_hasMeanTransports_and_agrees
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.HasMeanTransports ∧
        (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.AgreesWithHolomorphic := by
  obtain ⟨α₁, hα₁, h₁⟩ := stepBackgroundData_pair_hasMeanTransports hconn hr hG L
  obtain ⟨α₂, hα₂, h₂⟩ := stepBackgroundData_pair_agreesWithHolomorphic hconn hr hG L
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂,
    fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hα ↦ ⟨?_, ?_⟩⟩
  · exact h₁ S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ (hα.trans (min_le_left _ _))
  · exact h₂ S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ (hα.trans (min_le_right _ _))

end DomainSeq

end WilsonLoop

end CoreLean
