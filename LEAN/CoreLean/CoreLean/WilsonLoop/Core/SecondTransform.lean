module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.ChainSecondExists

/-!
# The transform of the second configuration

Core, `prop:chain-excess`: outside `𝒲₂` the third configuration is a move of a transform of the second one, and the second configuration is `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}` with `k₂ = hυg₂⁻¹` (`prop:second-configuration`, `Label.AreSmallOld.IsSecondOutput`).
Away from the complement of `Y₂` the factor `υ` is `1`, so that the transformation has a bounded adjoint action there.

## Main statements

* `Label.AreSmallOld.boundaryFactor_eq_one`: the factor `υ` of the second link is `1` away from the complement of `Y₂`.
* `Label.AreSmallOld.IsSecondOutput.exists_transform`: the transform of the second configuration.

## References

* Core `prop:chain-excess`, `prop:second-configuration`, `lem:chain-link`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}

/-- The refinement of the second link has no layer above `n` (Core, `lem:second-sequence`). -/
theorem sc_secondSetting_le (Y₂ : Finset (Site C.size)) (x : Site C.size) : (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq.sc x ≤ n := by
  by_contra hc
  have h₁ : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.Ω _ := (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq.mem_sc x
  rw [show (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.Ω _ = ∅ from DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) (not_le.1 hc)] at h₁
  exact notMem_empty _ h₁

/-- **The factor of the second link is `1` away from the complement of `Y₂`** (Core, the proof of `prop:third-configuration`, "The second configuration on `Y₁^∼`"): the boundary bonds lie within `(6M_c + 3)a_n` of the complement. -/
theorem boundaryFactor_eq_one {ν : FlowNumbers} {ϑcol ϑf ϑ Cl τ₀ s : ℝ} {Y₂ : Finset (Site C.size)} {U : SupportField G (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).X} {Zr₂ : MinimiserCentre G C.toScales} {χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales} {𝒜 : Form1 N C.size}
    {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {υ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).IsChainLink n Y₂ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl U Zr₂ χ₂ τ₀ s J 𝒜 E υ)
    {x : Site C.size} (hx : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).Y) (hfar : ∀ w ∉ Y₂, 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w) : υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq x) = 1 := by
  have hle {i : ℕ} (hi : i ≤ n) : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hi
  have hbc : dinf x (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq x) ≤ C.L ^ n := (dinf_bc_lt _ x).le.trans (hle (sc_secondSetting_le Y₂ x))
  have hend {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).boundaryBonds n Y₂ i hi) {y : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) :
      (C.cells i hi).centre y ≠ bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq x := fun e ↦ by
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) (mem_sdiff.1 (mem_inter.1 hb).1).1
    have hyb : (C.cells i hi).centre y ∈ C.bondCells hi b := by
      rcases hy with rfl | rfl
      exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
    have hd {y'} (hy' : y' = b.2 ∨ y' = b.2 + unit _ b.1) : (C.cells i hi).centre y' ∉ (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).boundarySites n Y₂ := fun hy₀ ↦ by
      obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy₀).2
      have h₁ := C.dinf_centre_le_of_mem_bondCells hyb hy'
      have h₂ := hle hin
      have h₃ := hfar w (mem_compl.1 hw)
      have h₄ := dinf_triangle x (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq x) w
      have h₅ := dinf_triangle (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).D'.toDomSeq x) ((C.cells i hi).centre y') w
      rw [← e] at h₄ h₅ hbc
      rw [mul_assoc] at hyw
      omega
    exact (Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2).elim (hd (.inl rfl)) (hd (.inr rfl))
  exact h.factor_eq_one x hx fun i hi b hb ↦ ⟨hend hb (.inl rfl), hend hb (.inr rfl)⟩

variable {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cl er C₂₈ ϑcol ϑf ϑ cg t τ₀ ς : ℝ} {Cβ : ℝ → ℝ} {B : FlowBase N C.toScales} {𝔄 A₀ y₃ y₂ 𝒜 : Form1 N C.size}
  {A : ℓ.ChainArguments N} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {v u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {θ χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}

/-- **The transform of the second configuration** (Core, the proof of `prop:chain-excess`, with `prop:second-configuration`): on a set `T` outside `𝒲₂`, `c₂^{g ∘ c'}` is `(e^{ia₀𝔶₂}W₀)^u`, for `g` with values in `G^c` within `1/4` of `1`; `u` stabilises `𝔤^c`, and `‖Ad_{u(x)}^{-1}‖ ≤ 16` at
the sites `x` of `T` which are far from the complement of `Y₂`. -/
theorem IsSecondOutput.exists_transform (H : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl er C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂ g₂ k₂) (hk₂ : ∀ x, k₂ x = h (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) *
      υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * (g₂ x)⁻¹) (hCς : C₂₈ * ς ≤ 1 / 4) {T : Finset (Site C.size)} (hT : T ⊆ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y)
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : ∀ x, g x ∈ G.complexified ∧ ‖((g x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) {e R : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he R) :
    ∃ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ T, u x ∈ G.lieCStabilizer) ∧
      (∀ x ∈ T, (∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₂, 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w) → ∀ Q, ‖Ad (u x)⁻¹ Q‖ ≤ 16 * ‖Q‖) ∧
      EqOnBondsIn T ((h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A).gauge (D.cellGauge g)) ((expMul (C.spacing 0 : ℂ) y₂ J.config).gauge u) := by
  refine ⟨fun x ↦ D.cellGauge g x * k₂ x, fun x hx ↦ mul_mem (G.complexified_le_lieCStabilizer 𝔫.cubeTest.hG (hg _).1) (sup_le G.carrier_le_lieCStabilizer (G.complexified_le_lieCStabilizer 𝔫.cubeTest.hG) (H.secondConfig.gauge_mem x (hT hx))),
    fun x hx hfar Q ↦ ?_, fun b hb ↦ ?_⟩
  · have hxY := hT hx
    have hbY : bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := by
      by_contra hc
      have h₂ := hfar _ hc
      have h₃ := (dinf_bc_lt (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x).le.trans (Nat.pow_le_pow_right C.L_pos (sc_secondSetting_le (h𝒳 := h𝒳) (𝔫 := 𝔫) (hL := hL) ((C.pi n ℓ.ord_le).unionSites Y₂) x))
      change dinf x _ ≤ C.L ^ n at h₃
      omega
    obtain ⟨w, hw, hwn, hwe⟩ := H.source.transform _ hbY
    change ‖Ad (D.cellGauge g x * k₂ x)⁻¹ Q‖ ≤ _
    rw [hk₂, boundaryFactor_eq_one H.chainLink hxY hfar, mul_one, hwe, mul_inv_rev, mul_inv_rev, inv_inv, Ad_mul, Ad_mul]
    have e₁ := (H.collarFlow.norm_Ad_le x hxY (Ad (w * h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x))⁻¹ (Ad (D.cellGauge g x)⁻¹ Q))).1
    have e₂ := (norm_Ad_mul_le_two (hwn.trans hCς) (H.source.reference_mem (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x)) (Ad (D.cellGauge g x)⁻¹ Q)).2
    have e₃ : ‖Ad (D.cellGauge g x)⁻¹ Q‖ ≤ 2 * ‖Q‖ := (norm_Ad_le_two_of_near (hg (bc D.toDomSeq x)).2 Q).2
    exact e₁.trans (by linarith only [e₂, e₃])
  · have e₁ := H.secondConfig.eq_gauge b (bondsIn_mono hT hb)
    simp only [Config.gauge] at e₁ ⊢
    rw [show h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A b.1 b.2 = _ from e₁]
    group

end Label.AreSmallOld

end CoreLean.WilsonLoop
