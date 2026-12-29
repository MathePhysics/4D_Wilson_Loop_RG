module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.BondComparison
public import CoreLean.WilsonLoop.Core.BoxLayerPoints
public import CoreLean.WilsonLoop.Core.BoxNearWeight

/-!
# The last stage and its reference field on the bonds away from the old region

Let `U₀` be a reference field for the data `W` of the last stage of a small and old component (`Label.IsSmallOld.LastStageReference`). The configuration of the last stage is in a gauge close to `U₀` on
the bonds with no end in `W_h^{∼2}`, up to the size of the field `B'` on the box and an error which is exponentially small in the separation `M R_{h+1}` (Core, the proof of `lem:box-test-action`, which
compares the data in place of the configurations; `prop:comparison`).

* `Label.IsSmallOld.oldNbhd_two_subset_boxQ`: the box of the layer `h + 1` contains `W_h^{∼2}`.
* `Label.IsSmallOld.LastStageReference.exists_gauge_norm_sub_le`: the bound.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {α a δ ϑ : ℝ} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {W : Data G C.toScales}
  {U₀ F : GField G C.size} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Cs cs : ℝ}

/-- **The box of the layer `h + 1` contains `W_h^{∼2}`**: it is `Z''_{h+1} = W_h^{∼3}` (Core, `def:reduced-regions`, `def:box-fluctuation`). -/
theorem oldNbhd_two_subset_boxQ (hX : ℓ.IsSmallOld P.toOperationParams X) : ℓ.oldNbhd X (P.oldOrder n) 2 ⊆ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) := by
  have h : ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) = ℓ.reducedRegion P.toOperationParams X (P.oldOrder n + 1) :=
    boxShell_succ_sub_eq_reducedRegion (Nat.lt_succ_self _) hX.oldOrder_add_one_lt.le
  rw [h, hX.reducedRegion_oldOrder_add_one]
  exact oldNbhd_mono (by norm_num)

/-- **The last stage and its reference field on the bonds** (Core, `prop:comparison`, in the setting of "Away from the old region" of `prop:last-tests`): there is a gauge transformation `u` such that on
every bond of `X` with no end in `W_h^{∼2}` and with its first end in a layer of an index at least `j`

`‖F^u(μ, x) - U₀(μ, x)‖ ≤ C_b (δ + e^{-¼ δ_b L M R_{h+1}} · 2(C_s B₃ a + δ + 2ϑ)) a₀/a_j`,

where `F` is on `X` the configuration of the last stage and `δ` bounds `B'` on the box. -/
theorem LastStageReference.exists_gauge_norm_sub_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v) (hacs : K.B₃ * a ≤ cs) (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hαε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc) (hΔ : Cs * (K.B₃ * a) + δ + 2 * ϑ ≤ r) {cb δb Cb : ℝ} (hb : K.BondComparison hr hG eMc cb δb Cb) (hδb : 0 ≤ δb)
    (hαc : 2 * ((C.L : ℝ) ^ 2 * α) ≤ cb) (hc : δ + 2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ) ≤ cb) (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ u : Site C.size → G.carrier, ∀ (j : ℕ) (μ : Fin 4), ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x + unit _ μ ∈ (C.pi n ℓ.ord_le).unionSites X → x ∉ ℓ.oldNbhd X (P.oldOrder n) 2 →
      x + unit _ μ ∉ ℓ.oldNbhd X (P.oldOrder n) 2 → j ≤ (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x →
      ‖(((F.gauge u) μ x : GLN) : Mat) - ((U₀ μ x : GLN) : Mat)‖ ≤
        Cb * (δ + Real.exp (-(δb / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 2))) * (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) * (C.spacing 0 / C.spacing j) := by
  obtain ⟨B, hB, -⟩ := h.exists_isTwoMinimisersSetting (Kd := Kd) hS h𝔱 hs ha hacs hα hαε hΔ hF
  have hreg := (h.isRegularData_averages hS hα).mono hαc
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain ⟨u, hu⟩ := hb (hS.boxHoleSupport hX hL) hB.fits hB.eMc_le hB.twentySeven_le hB.isCritical_left hB.isCritical_right hreg B _ δ _ hB.b₁_nonneg hB.b₂_nonneg hB.eqOnLayers
    hB.norm_le_of_notMem hB.norm_le_of_mem hc
  refine ⟨u, fun j μ x hx hx' hx₂ hx₂' hj ↦ hu j μ x _ (by positivity) ?_ hj fun i hi b _ hbS ↦ ?_⟩
  · have hc (y : Site C.size) (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 2) : y ∈ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ :=
      hX.siteNbhd_compl_oldNbhd_two_subset (subset_siteNbhd _ _ (mem_compl.2 hy))
    exact mem_bondsIn.2 ⟨mem_inter.2 ⟨hx, hc _ hx₂⟩, mem_inter.2 ⟨hx', hc _ hx₂'⟩⟩
  · obtain ⟨_, hbS⟩ := hbS
    exact hX.half_mul_le_siteDist_bc_boxHoleSeq hL 𝔫 (subset_siteNbhd _ _ (mem_compl.2 hx₂)) hbS (by simp [bondEnds])

end Label.IsSmallOld

end CoreLean.WilsonLoop
