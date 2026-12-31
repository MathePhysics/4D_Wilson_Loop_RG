module

public import CoreLean.WilsonLoop.Core.AxialConstantGauge
public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove
public import CoreLean.WilsonLoop.Core.ChainSecondSource
public import CoreLean.WilsonLoop.GaugeGroup.SupComplexified

/-!
# The first configuration near the boxes

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:boundary-field-second`, "The
first configuration in the boxes": in the box `Λ_X` of every component `X ⊂ Y₃` the first
configuration is `c₃ = W₃^{k₃} = (e^{ia₀𝔞})^P` with `P = k₃v⁻¹`, and `‖P(x) - 1‖ ≤ CMς₃`
(`eq:box-first-gauge`); its averages on the bonds of `T^{(n)}` with an end in the box are the fields
`V^r_Λ[𝐔]`, of which the reference data are the transform by `u₀[𝐔]`.  These are the hypotheses
`Label.AreSmallOld.IsFirstConfigNearBoxes` of the bound `eq:second-constraint` of the constraint
field of `𝐇₂`.

## Main statements

* `Label.AreSmallOld.exists_norm_mul_inv_gauge_sub_one_le`: `eq:box-first-gauge`.
* `Label.AreSmallOld.exists_referenceData_eq_gauge_complexAverages`: the reference data are the
  transform by `u₀[𝐔]` of the averages of the first configuration.
* `Label.AreSmallOld.exists_isFirstConfigNearBoxes_of_separate_bounds`,
  `Label.AreSmallOld.exists_isFirstConfigNearBoxes`: the first configuration of
  `prop:first-configuration` is near the trivial configuration in the boxes.

## References

* Core, `lem:boundary-field-second` and its proof, `eq:box-first-gauge`, `eq:second-constraint`,
  `prop:first-configuration`, `prop:second-configuration`, `prop:box-pair`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid SmallFieldBlocks SequenceIndex RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label

namespace AreSmallOld

/-! ### The boxes and the boundary of the domain -/

omit [CompactSpace G.carrier] in
/-- The bonds of `T^{(n)}` with an end in a box have both ends in the cubes of a domain which touch
no cube outside the domain, if the component lies in the domain. -/
theorem treatedBoxBonds_subset_bondsWithin_shrink (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {X Y : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) :
    ℓ.treatedBoxBonds P X ⊆
      C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) := by
  have hint : ℓ.componentInterior X 1 ⊆ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) :=
    (componentInterior_subset_unionSites_shrink X).trans
      (CubeGrid.unionSites_mono (Cubes.shrink_mono hXY 1))
  have hle : C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos))
  have hin {x x' : Site C.size} (hx : x ∈ ℓ.treatedBox P.toOperationParams X)
      (h : dinf x x' ≤ C.L ^ n) :
      x' ∈ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) :=
    hint (mem_componentInterior_of_dinf_le
      ((h𝒳 X hX).treatedBox_subset_componentInterior_two hx) (h.trans hle))
  intro b hb
  have hd := (C.cells n ℓ.ord_le).dinf_centre_add_unit_le b.2 b.1
  have h₀ (x : Site C.size) : dinf x x ≤ C.L ^ n := (dinf_self x).trans_le (Nat.zero_le _)
  rcases Scales.mem_bondsMeeting.1 hb with hb | hb
  · exact Scales.mem_bondsWithin.2 ⟨hin hb (h₀ _), hin hb hd⟩
  · exact Scales.mem_bondsWithin.2 ⟨hin hb ((dinf_comm _ _).trans_le hd), hin hb (h₀ _)⟩

/-! ### The transformation in a box -/

variable [NeZero N]

/-- **The first configuration in a box is a transform near `1` of a small move of the trivial
configuration** (Core, `eq:box-first-gauge`, the proof of `lem:boundary-field-second`): there are
`c > 0` and `K₆ ≥ 1`, depending on `G`, `r` and `L` only, with the following property.  Let the
reference field `U` be in the axial gauge of the new sequence, with the constant `t ≤ c`, let `k₃`
have the frame of `IsFirstFrame` with the constant `K`, over a base with the transformation `g₀`,
`‖g₀ - 1‖ ≤ γ`, and let `v` be a gauge of `U` in the box of a component `X ⊂ Y₃`, with the constant
`t_Λ ≤ c`, for which `Q = u₀k₃v⁻¹` is within `δ ≤ 1` of `1` at the points of `T^{(n)}` in the box
(`IsFirstConfigInBox`), and `‖u₀ - 1‖ ≤ ϑ ≤ 1/2` there.  If `K(s + γ) ≤ 1/2`, then
`‖k₃(x)v(x)⁻¹ - 1‖ ≤ K₆(K(s + γ) + ϑ + δ + t_Λ)` at every site `x` of the box. -/
theorem exists_norm_mul_inv_gauge_sub_one_le {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K₆ ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {t : ℝ},
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      IsReferenceField (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) hG t
        (SupportField.restrict _ Z.base) → t ≤ c →
      (∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X,
        ∀ m < (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).D.toDomSeq.sc x,
        (TransportRule.mean C.toScales hr hG).chainStep hr ((SupportField.restrict (h𝒳.firstSetting
          𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1) m x = 1) →
      ∀ {K τ₀ s γ ϑ β tΛ t' δ : ℝ} {B : FlowBase N C.toScales} {y₃ A 𝔞 : Form1 N C.size}
        {W : Config N C.size} {u₀ k₃ v : Site C.size → GLN}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃ →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 → X ⊆ Y →
      ℓ.treatedBox P.toOperationParams X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ →
      IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A →
      ℓ.IsFirstConfigInBox G P.toOperationParams X W u₀ k₃ v 𝔞 t' δ →
      (∀ y ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X),
        ‖(u₀ ((C.cells n ℓ.ord_le).centre y) : Mat) - 1‖ ≤ ϑ) →
      (∀ x ∈ ℓ.treatedBox P.toOperationParams X, ‖(B.gauge x : Mat) - 1‖ ≤ γ) →
      0 ≤ tΛ → tΛ ≤ c → ϑ ≤ 1 / 2 → δ ≤ 1 → K * (s + γ) ≤ 1 / 2 →
      ∀ x ∈ ℓ.treatedBox P.toOperationParams X,
        ‖((k₃ x * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ K₆ * (K * (s + γ) + ϑ + δ + tΛ) := by
  obtain ⟨ρ, K₇, hρ, hK₇, H⟩ := DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G L
  rcases Nat.eq_zero_or_pos L with rfl | hL₀
  · exact ⟨1, one_pos, 1, le_rfl, fun {C} hC ↦ absurd C.L_pos (by omega)⟩
  refine ⟨min (min ρ (1 / K₇)) (regAvgSmallConst G r L),
    lt_min (by positivity) (regAvgSmallConst_pos G hr.pos hL₀), 32 * (1 + K₇), by linarith, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z t hcol hU htc hax K τ₀ s γ ϑ β tΛ t' δ B y₃ A 𝔞 W u₀ k₃ v h₀
    hK X hX hXY hΛY₂ hv hbox hu hg htΛ htΛc hϑ hδ hKs x hx
  subst hCL
  simp only [le_min_iff] at htc htΛc
  obtain ⟨⟨htρ, htK⟩, -⟩ := htΛc
  set 𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) with h𝔖
  set F : GField G C.size := (SupportField.restrict 𝔖.X Z.base).extend 1 with hF
  have hΛu : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
    (h𝒳 X hX).isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hΛZ : ℓ.treatedBox P.toOperationParams X ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := fun _ hx ↦
    mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites hx⟩)
  have hΛY : ℓ.treatedBox P.toOperationParams X ⊆ 𝔖.Y := subset_inter
    ((h𝒳 X hX).treatedBox_subset_unionSites.trans (CubeGrid.unionSites_mono hXY)) hΛZ
  have hΛX : ℓ.treatedBox P.toOperationParams X ⊆ 𝔖.X := hΛY.trans 𝔖.Y_subset_X
  have ht : 0 ≤ t := (hU.unitGauge x (hΛY hx)).nonneg
  -- the point of `T^{(n)}` with `x` in its block
  set y := (C.cells n ℓ.ord_le).cubeOf x with hy_def
  have hyT : (C.cells n ℓ.ord_le).sites y ⊆ ℓ.treatedBox P.toOperationParams X := hΛu x hx
  have hcy : (C.cells n ℓ.ord_le).centre y ∈ (C.cells n ℓ.ord_le).sites y :=
    CubeGrid.centre_mem_sites _
  have hy : y ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X) :=
    mem_pointsIn.2 (hyT hcy)
  -- the block of `y` for the localised sequence
  have hv₁ : ‖((v ((C.cells n ℓ.ord_le).centre y) * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ K₇ * tΛ := by
    set p := determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0) with hp_def
    obtain ⟨hs, hxp⟩ := 𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p
      (mem_determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0))
    have hpn : n = p.val.1 := (sc_firstSetting_D'_of_mem_treatedBox hX hXY hx).symm.trans hs
    have hT : (C.toScales.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) =
        (C.cells n ℓ.ord_le).sites y := by
      have key : ∀ i (hi : i ≤ C.k), i = p.val.1 →
          (C.toScales.cells i hi).sites ((C.toScales.cells i hi).cubeOf x) =
            (C.toScales.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) := by
        rintro i hi rfl
        rw [CubeGrid.mem_sites.1 hxp]
      exact (key n ℓ.ord_le hpn).symm
    have hTΛ : (C.toScales.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) ⊆
        ℓ.treatedBox P.toOperationParams X := hT.subset.trans hyT
    have hΩ := hcol.Ω_one_subset
    refine H rfl 𝔖.D' p (F := F.toConfig) (v := v) (A := A) htΛ htρ (fun g hg' ↦ ?_)
      (fun z hz ↦ hv.gauge_mem z (hTΛ hz)) (fun b hb ↦ ?_) (fun b hb ↦ ?_) _
      (hT ▸ hcy) x hxp
    · exact DomainSeq.axialOnBlock_gauge_const (hr := hr) (hG := hG) ht htc.2
        (fun i hi hik ↦ hU.hasSmallPlaquettes ht hΩ hi hik) (𝔖.isAxialGauge_of_chainStep hΩ hax)
          hg' p
    · have hb' := bondsIn_mono hTΛ hb
      exact ⟨G.lie_subset_lieC (hv.form_mem b hb'), hpn ▸ hv.norm_le b hb'⟩
    · have hb' := bondsIn_mono hTΛ hb
      rw [moveC_one_smul_apply]
      refine Eq.trans ?_ (hv.gauge_eq b hb')
      exact congrArg (fun V : GLN ↦ v b.2 * V * (v (b.2 + unit _ b.1))⁻¹)
        (SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1 b (bondsIn_mono hΛX hb'))
  -- the two values of `k₃`
  have hbc {z : Site C.size} (hz : z ∈ (C.cells n ℓ.ord_le).sites y) :
      bc 𝔖.D'.toDomSeq z = (C.cells n ℓ.ord_le).centre y := by
    rw [bc, sc_firstSetting_D'_of_mem_treatedBox hX hXY (hyT hz)]
    refine (C.toScales.centre_cubeOf_cells n ℓ.ord_le _).symm.trans (congrArg _ ?_)
    exact CubeGrid.mem_sites.1 hz
  obtain ⟨w, -, hw, hkw⟩ := hK.gauge_eq x (mem_inter.2 ⟨hΛY₂ hx, hΛZ hx⟩) γ (hg x hx) (hKs.trans (by norm_num))
  obtain ⟨w', -, hw', hkw'⟩ := hK.gauge_eq _ (mem_inter.2 ⟨hΛY₂ (hyT hcy), hΛZ (hyT hcy)⟩) γ
    (hg _ (hyT hcy)) (hKs.trans (by norm_num))
  rw [hbc (CubeGrid.mem_sites_cubeOf x)] at hkw
  rw [hbc hcy] at hkw'
  have hQ := (hbox.close y hy).2
  have hu₀ := hu y hy
  set c := (C.cells n ℓ.ord_le).centre y
  have hprod : k₃ x * (v x)⁻¹ =
      w * w'⁻¹ * (u₀ c)⁻¹ * (u₀ c * k₃ c * (v c)⁻¹) * (v c * (v x)⁻¹) := by
    rw [hkw, hkw']
    group
  have h₁ := Units.norm_inv_sub_one_le_two_mul _ hw' hKs
  have h₂ := Units.norm_inv_sub_one_le_two_mul _ hu₀ hϑ
  have htK' : K₇ * tΛ ≤ 1 := by
    rw [le_div_iff₀ hK₇] at htK
    linarith
  have hnn {a : Mat} {b : ℝ} (h : ‖a - 1‖ ≤ b) : 0 ≤ b := (norm_nonneg _).trans h
  have h5 := List.norm_prod_sub_one_le [(w : Mat), ((w'⁻¹ : GLN) : Mat), (((u₀ c)⁻¹ : GLN) : Mat),
    ((u₀ c * k₃ c * (v c)⁻¹ : GLN) : Mat), ((v c * (v x)⁻¹ : GLN) : Mat)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h5
  have key : (1 + ‖(w : Mat) - 1‖) * ((1 + ‖((w'⁻¹ : GLN) : Mat) - 1‖) *
      ((1 + ‖(((u₀ c)⁻¹ : GLN) : Mat) - 1‖) * ((1 + ‖((u₀ c * k₃ c * (v c)⁻¹ : GLN) : Mat) - 1‖) *
        (1 + ‖((v c * (v x)⁻¹ : GLN) : Mat) - 1‖)))) - 1 ≤
      32 * (1 + K₇) * (K * (s + γ) + ϑ + δ + tΛ) := by
    have e₁ := hnn hw
    have e₂ := hnn hu₀
    have e₃ := hnn hQ
    have two {a b α β' : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ α) (hα : α ≤ 1) (hb₀ : 1 ≤ b)
        (hb : b ≤ 1 + β') : (1 + a) * b ≤ 1 + (α + 2 * β') := by
      have : 0 ≤ β' := by linarith
      nlinarith
    have one {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : 1 ≤ (1 + a) * b := by nlinarith
    have o₁ : 1 ≤ 1 + ‖((v c * (v x)⁻¹ : GLN) : Mat) - 1‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hb₁ : 1 + ‖((v c * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 + K₇ * tΛ := by linarith
    have hb₂ := two (norm_nonneg _) hQ hδ o₁ hb₁
    have o₂ := one (norm_nonneg (((u₀ c * k₃ c * (v c)⁻¹ : GLN) : Mat) - 1)) o₁
    have hb₃ := two (norm_nonneg _) h₂ (by linarith) o₂ hb₂
    have o₃ := one (norm_nonneg ((((u₀ c)⁻¹ : GLN) : Mat) - 1)) o₂
    have hb₄ := two (norm_nonneg _) h₁ (by linarith) o₃ hb₃
    have o₄ := one (norm_nonneg (((w'⁻¹ : GLN) : Mat) - 1)) o₃
    have hb₅ := two (norm_nonneg _) hw (by linarith) o₄ hb₄
    have e₄ : 0 ≤ K₇ * tΛ := by positivity
    nlinarith [mul_nonneg hK₇.le e₁, mul_nonneg hK₇.le e₂, mul_nonneg hK₇.le e₃]
  rw [hprod, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc,
    mul_assoc]
  exact h5.trans key

/-! ### The reference data in a box -/

/-- **The reference data and the averages of the first configuration in a box** (Core, the proof of
`lem:boundary-field-second`, "The constraint field": "`V₀[𝐔](c) = u₀[𝐔](c₋)V^r_Λ[𝐔](c)u₀[𝐔](c₊)⁻¹`,
and it is a bond of the layer `n` of the new sequence, so that `M^n(c₃)(c) = V^r_Λ[𝐔](c)`, the datum
of the first configuration"): there is `c > 0`, depending on `G`, `r` and `L` only, such that, if
`a^v_0` and the polydisc of the first link are small in terms of `c`, and the first link has the
properties `IsFirstOutput` with a bound `ϑ ≤ 1/4` of `prop:box-pair`, and if the outer fields of the
centres of the boxes are `M^n(U)`, then this holds on the bonds of `T^{(n)}` with an end in the box
of a component `X ⊂ Y₃`, and the averages lie in the group generated by `Gᶜ` and `G`, with
`‖M^n(c₃)(c)‖‖M^n(c₃)(c)⁻¹‖ ≤ (9/4)²` (`eq:first-averages`).

The condition on the outer fields holds under the hypotheses of `prop:first-configuration`: by
`Label.IsBoxArgument.outer_eq`, for the field `isBoxArgument` of `IsFirstArgument`. -/
theorem exists_referenceData_eq_gauge_complexAverages {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
        (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v c →
      ∀ {Cfl Cl e K₁ ϑ t τ₀ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t →
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      (∀ X ∈ 𝒳, X ⊆ Y → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) →
      ϑ ≤ 1 / 4 → ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X,
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2 =
        𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (z X)
            (C.complexAverages A.config n) b.2 *
          C.complexAverages (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
            ((C.pi n ℓ.ord_le).unionSites Y) Z A) n b.1 b.2 *
          (𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (z X)
              (C.complexAverages A.config n) (b.2 + unit _ b.1))⁻¹ ∧
      C.complexAverages (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
          ((C.pi n ℓ.ord_le).unionSites Y) Z A) n b.1 b.2 ∈ G.complexified ⊔ G.carrier ∧
      ‖(C.complexAverages (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
          ((C.pi n ℓ.ord_le).unionSites Y) Z A) n b.1 b.2 : Mat)‖ *
        ‖((C.complexAverages (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
          ((C.pi n ℓ.ord_le).unionSites Y) Z A) n b.1 b.2)⁻¹ : GLN).val‖ ≤ (9 / 4) ^ 2 := by
  obtain ⟨c, hc, hav⟩ := exists_complexAverage_firstConfig_eq (G := G) hr hG L
  refine ⟨c, hc, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z Wp hYp hcol ha₀ hBd hsm Cfl Cl e K₁ ϑ t τ₀ ς
    B 𝔄 y₃ A k₃ h₀ hZ hF hout hϑ X hX hXY b hb
  have hbox := hF.boxPair X hX hXY
  have hbL := mem_layerBonds_newSeqOn_of_mem_bondsMeeting_treatedBox (h𝒳 := h𝒳)
    (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY hb
  have hs := Scales.mem_bondsWithin.1 (h𝒳.treatedBoxBonds_subset_bondsWithin_shrink hX hXY hb)
  have hx := Scales.mem_bondsWithin.1
    ((h𝒳 X hX).isFreeDataRegion.bondsMeeting_subset_bondsWithin hb)
  have hz : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := fun _ h ↦
    mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, h⟩)
  have hV := hav hCL hmT (CubeGrid.enlargeSites_unionSites_subset_iff.2 Subset.rfl) hYp hcol ha₀
    hBd hsm hF.isFirstConfig n ℓ.ord_le b hbL
      (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hs.1, hz hx.1⟩, mem_inter.2 ⟨hs.2, hz hx.2⟩⟩)
  rw [pairBoxData_of_mem_treatedBoxBonds hX hb, hF.boxField_eq X hX hXY b hb,
    ← Scales.complexAverages_of_le _ ℓ.ord_le] at hV
  rw [hV]
  refine ⟨?_, CubeTestParams.boxPairBackground_mem_sup_of_mem_bondsMeeting hb, ?_⟩
  · rw [boxPairReferenceAt, CubeTestParams.boxPairReference, Function.update_self]
    rfl
  · -- `V^r_Λ[U]` is unitary
    have hU : ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (z X).outer.toConfig b.1 b.2 ∈
        G.carrier := by
      rw [hout X hX hXY, ← hZ.boxField_eq X hX hXY b hb]
      exact Subtype.prop _
    have hq := (hbox.norm_background_mul_inv_sub_one_le b
      ((h𝒳 X hX).isFreeDataRegion.bondsMeeting_subset_bondsWithin hb)).trans hϑ
    have hU₁ : ‖(ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (z X).outer.toConfig b.1 b.2 : Mat)‖ *
        ‖((ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (z X).outer.toConfig b.1 b.2)⁻¹ :
          GLN).val‖ ≤ 1 := by
      rw [CStarRing.norm_of_mem_unitary (G.unitary _ hU),
        CStarRing.norm_of_mem_unitary (G.unitary _ (inv_mem hU)), one_mul]
    have h := Units.norm_mul_mul_inv_mul_norm_inv_le norm_one.le hU₁ hq (w := 1) (by simp)
    rw [inv_one, mul_one, inv_mul_cancel_right] at h
    exact h.trans (by norm_num)

/-! ### The conditions of the second field -/

/-- **The first configuration near the boxes** (Core, the proof of `lem:boundary-field-second`, "The
first configuration in the boxes" and "The constraint field"), in terms of the number `ς₃` of
`eq:first-link-smallness`, here `ς`: there is `a > 0`, depending on `G`, `r` and `L` only, and for
`K₁ ≥ 1` there are `c > 0` and `K ≥ 1`, depending on `K₁` too, with the following property.  Let
`a^v_0` and the polydisc of the first link be small in terms of `a`, let the reference field and the
centres be as in `prop:first-configuration` (`IsFirstCentre`), with the constant `t`, let the first
link have the properties `IsFirstOutput` with the constant `K₁`, the constant `τ₀` of the base and
the bound `ϑ` of `prop:box-pair`, let the outer fields of the centres of the boxes be `M^n(U)`, as
in `exists_referenceData_eq_gauge_complexAverages`, let in the box of every component `X ⊂ Y₃` be a
gauge of the reference field with the constant `t_Λ` (`def:chain-base`(ii),
`prop:second-configuration`(b)), and let `W₀` be the reference data `V₀[𝐔]` on the bonds of
`T^{(n)}` with an end in these boxes.  If
`t`, `ϑ`, `τ₀` and `t_Λ` are at most `ς` and `Mς ≤ c`, then in the boxes `c₃` and `W₀` are near the
trivial configuration as `eq:second-constraint` needs it (`IsFirstConfigNearBoxes`), with the
numbers `KMς` for the transformation `P`, `Kς` for the form `𝔞` and `ϑ` for `u₀[𝐔]`, and the bound
`(9/4)²`.

The numbers of the minimisers are those of the radius `r` of the logarithm: `𝔫.cubeTest.r = r`
holds for stage numbers which use minimiser constants of this radius
(`HistoryTests.UsesMinimiserConstants.r_eq`). -/
theorem exists_isFirstConfigNearBoxes_of_separate_bounds {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) : ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ →
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      𝔫.cubeTest.r = r → (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
        (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      ∀ {Cfl Cl e ϑ t τ₀ β tΛ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN} {W₀ : ComplexData N C.toScales}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t →
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      (∀ X ∈ 𝒳, X ⊆ Y → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∃ v A₀, IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P.toOperationParams X)
        Z.base.toConfig v A₀) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2) →
      0 ≤ ϑ → 0 ≤ τ₀ → 0 ≤ tΛ → t ≤ ς → ϑ ≤ ς → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      h𝒳.IsFirstConfigNearBoxes hL 𝔫.toBoundaryParams Y W₀
        (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A)
        ((9 / 4) ^ 2) (K * (C.M * ς)) (K * ς) ϑ := by
  obtain ⟨c₁, hc₁, K₅, hK₅, hin⟩ := exists_isFirstConfigInBox (G := G) hr hG L
  obtain ⟨c₂, hc₂, hV⟩ := exists_referenceData_eq_gauge_complexAverages (G := G) hr hG L
  obtain ⟨c₃, hc₃, K₆, hK₆, hP⟩ := exists_norm_mul_inv_gauge_sub_one_le (G := G) hr hG L
  obtain ⟨r₀, hr₀, hmem⟩ := G.exists_mem_complexified_of_mem_sup
  refine ⟨min c₁ c₂, by positivity, fun {K₁} hK₁ ↦ ?_⟩
  -- the constants
  obtain ⟨K, hK, hKa, hKb, hKc⟩ : ∃ K : ℝ, 1 ≤ K ∧ 4 * (K₁ + 3) ≤ K ∧
      K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2 ≤ K ∧
        K₆ * (K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2) ≤ K := by
    have h₁ : 0 ≤ K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2 := by positivity
    have h₂ := mul_nonneg (zero_le_one.trans hK₆) h₁
    exact ⟨4 * (K₁ + 3) + (K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2) +
      K₆ * (K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2), by linarith, by linarith, by linarith, by linarith⟩
  have hK₀ : 0 < K := by linarith
  refine ⟨min (min (c₁ / K) c₃) (min (1 / (4 * K)) (r₀ / (2 * K))), by positivity, K, hK, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z Wp hr𝔫 hYp hcol ha₀ hBd hsm Cfl Cl e ϑ t τ₀ β tΛ
    ς B 𝔄 y₃ A k₃ W₀ h₀ hZ hF hout hb hW₀ hϑ hτ₀ htΛ htς hϑς hτς htΛς hς
  subst hr𝔫
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₂⟩, hς₃, hς₄⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hς₁ hς₃ hς₄
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hς₀ : 0 ≤ ς := hϑ.trans hϑς
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  have hMς : 0 ≤ C.M * ς := hς₀.trans hςM
  have hsum : ϑ + K₁ * ς + τ₀ + tΛ ≤ (K₁ + 3) * ς := by linarith
  have hsumM : C.M * (ϑ + K₁ * ς + τ₀ + tΛ) ≤ (K₁ + 3) * (C.M * ς) :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hle : K₅ * (C.M * (ϑ + K₁ * ς + τ₀ + tΛ)) ≤ K₅ * (K₁ + 3) * (C.M * ς) :=
    (mul_le_mul_of_nonneg_left hsumM (by positivity)).trans_eq (by ring)
  have hKς : K * (C.M * ς) ≤ 1 / 4 := by linarith
  have hq₁ : 0 ≤ K₅ * (K₁ + 3) * (C.M * ς) := by positivity
  have hq₂ : 0 ≤ K₁ * (1 + K₁) * (C.M * ς) := by positivity
  have hqK := mul_le_mul_of_nonneg_right hKb hMς
  have hshrink : (C.pi n ℓ.ord_le).enlargeSites 1
      ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    CubeGrid.enlargeSites_unionSites_subset_iff.2 Subset.rfl
  have hϑK : ϑ ≤ K * (C.M * ς) := hϑς.trans (hςM.trans (le_mul_of_one_le_left hMς hK))
  obtain ⟨v, A₀, hv⟩ := h𝒳.exists_isSecondBoxes hb h₀
  refine ⟨fun X hX hXY ↦ ?_, fun X hX hXY ↦ ?_⟩
  · -- the transformation `P = k₃v⁻¹`
    have hΛY₂ := h𝒳.treatedBox_subset_unionSites_shrink hX hXY
    have hΛY : ℓ.treatedBox P.toOperationParams X ⊆
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y := subset_inter
      ((h𝒳 X hX).treatedBox_subset_unionSites.trans (CubeGrid.unionSites_mono hXY)) fun _ hx ↦
        mem_union_right _
          (mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites hx⟩)
    have H := hin hCL hmT hshrink hYp hcol ha₀ hBd (hsm.mono (min_le_left _ _)) hF.isFirstConfig
      hF.isFirstFrame hF.isFlowBase hX hXY hΛY₂ (hF.boxPair X hX hXY) (hF.boxField_eq X hX hXY)
        (hv.isBoxFrame X hX hXY) (hv.exists_eq X hX hXY) (by positivity) hς₀ hτ₀ hϑ htΛ (by
          have := mul_le_mul_of_nonneg_right hKa hMς
          linarith)
    have hγ : K₁ * (ς + K₁ * ς) ≤ K₁ * (1 + K₁) * (C.M * ς) := by
      calc _ = K₁ * (1 + K₁) * ς := by ring
        _ ≤ _ := by gcongr
    have hPn (x) (hx : x ∈ ℓ.treatedBox P.toOperationParams X) :
        ‖((k₃ x * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ K * (C.M * ς) := by
      refine (hP hCL hcol hZ.isReferenceField (htς.trans (hςM.trans hς₂)) hZ.chainStep_eq_one
        hF.isFirstFrame hX hXY hΛY₂ (hv.isBoxFrame X hX hXY) H (ϑ := ϑ) (γ := K₁ * ς)
          (fun y hy ↦ ?_) (fun x hx ↦ hF.norm_gauge_sub_one_le x (hΛY hx)) htΛ
            (htΛς.trans (hςM.trans hς₂)) (by linarith) (by linarith) (by linarith) x hx).trans ?_
      · rw [h𝒳.referenceTransform_centre hX
          ((h𝒳 X hX).treatedBox_subset_unionSites (mem_pointsIn.1 hy))]
        exact (hF.boxPair X hX hXY).norm_gauge_sub_one_le y
      · calc _ ≤ K₆ * ((K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2) * (C.M * ς)) := by
              gcongr
              linarith
          _ = K₆ * (K₅ * (K₁ + 3) + K₁ * (1 + K₁) + 2) * (C.M * ς) := by ring
          _ ≤ _ := by gcongr
    refine ⟨fun x ↦ k₃ x * (v x)⁻¹, frameForm C.toScales v y₃ B.form A₀,
      fun x hx ↦ ⟨hmem _ ?_ ((hPn x hx).trans_lt (by linarith)), hPn x hx⟩,
      fun b hb ↦ ⟨(H.form_le b hb).1, (H.form_le b hb).2.trans ?_⟩, fun b hb ↦ ?_⟩
    · exact mul_mem (sup_comm G.carrier G.complexified ▸ hF.isFirstConfig.gauge_mem x)
        (Subgroup.mem_sup_right (inv_mem (hv.gauge_mem x)))
    · calc _ ≤ 4 * (K₁ + 3) * ς := by linarith
        _ ≤ _ := by gcongr
    · refine (hF.isFirstConfig.eq_gauge b (bondsIn_mono hΛY hb)).trans ?_
      have h := H.gauge_eq b hb
      simp only [Config.gauge] at h ⊢
      rw [← h]
      group
  · -- the reference data
    refine ⟨𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (z X)
        (C.complexAverages A.config n), fun y ↦ ⟨(hF.boxPair X hX hXY).gauge_mem y,
          (hF.boxPair X hX hXY).norm_gauge_sub_one_le y⟩, fun b _ hb ↦ ?_⟩
    rw [hW₀ X hX hXY b hb]
    exact hV hCL hmT hYp hcol ha₀ hBd (hsm.mono (min_le_right _ _)) hZ hF hout (hϑK.trans hKς) X hX
      hXY b hb

/-- **The first configuration near the boxes, with one number** `KMς` for the three bounds of
`exists_isFirstConfigNearBoxes_of_separate_bounds`, as needed for the second constraint field
(`eq:second-constraint`). -/
theorem exists_isFirstConfigNearBoxes {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) : ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ →
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      𝔫.cubeTest.r = r → (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
        (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      ∀ {Cfl Cl e ϑ t τ₀ β tΛ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN} {W₀ : ComplexData N C.toScales}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t →
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      (∀ X ∈ 𝒳, X ⊆ Y → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∃ v A₀, IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P.toOperationParams X)
        Z.base.toConfig v A₀) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2) →
      0 ≤ ϑ → 0 ≤ τ₀ → 0 ≤ tΛ → t ≤ ς → ϑ ≤ ς → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      h𝒳.IsFirstConfigNearBoxes hL 𝔫.toBoundaryParams Y W₀
        (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A)
        ((9 / 4) ^ 2) (K * (C.M * ς)) (K * (C.M * ς)) (K * (C.M * ς)) := by
  obtain ⟨a, ha, h⟩ := exists_isFirstConfigNearBoxes_of_separate_bounds (G := G) hr hG L
  refine ⟨a, ha, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c, hc, K, hK, h⟩ := h hK₁
  refine ⟨c, hc, K, hK, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z Wp hr𝔫 hYp hcol ha₀ hBd hsm Cfl Cl e ϑ t τ₀ β tΛ
    ς B 𝔄 y₃ A k₃ W₀ h₀ hZ hF hout hb hW₀ hϑ hτ₀ htΛ htς hϑς hτς htΛς hς
  have hς₀ : 0 ≤ ς := hϑ.trans hϑς
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'))
  exact (h hCL hmT hr𝔫 hYp hcol ha₀ hBd hsm hZ hF hout hb hW₀ hϑ hτ₀ htΛ htς hϑς hτς htΛς hς).mono
    le_rfl le_rfl (mul_le_mul_of_nonneg_left hςM (zero_le_one.trans hK))
    (hϑς.trans (hςM.trans (le_mul_of_one_le_left (hς₀.trans hςM) hK)))

end AreSmallOld

end Label

end CoreLean.WilsonLoop
