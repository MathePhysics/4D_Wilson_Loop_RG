module

public import CoreLean.DA1
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.SecondTransform

/-!
# The transformation of the second configuration is near a real one

Core, `prop:second-configuration`, `lem:frame-base`: the second configuration is `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}` with `k₂ = hυg⁻¹`, where `h = wh₀` for a transformation `h₀` with values in `G`.  The factors `w`, `υ` and `g` are near `1`, so that `k₂ = e^{iλ}h₀` with a small `λ`.

## Main statements

* `GaugeGroup.exists_expU_mul_of_near`: **a product with factors near `1` on both sides of an element of `G`**.
* `Label.AreSmallOld.exists_gauge_eq_expU_mul`: **the transformation of the second configuration**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A product with factors near `1` on both sides of an element of `G`** (Core, `lem:logarithm`): there is `r₀ > 0`, depending on `G` only, with the following property.  If `w` and `g` lie in `G^c` within `a` and `b` of `1`, `2(a + b) ≤ r₀`, then `wqg⁻¹ = e^{iλ}q` for every `q` in `G`,
with `λ` in `𝔤^c` and `‖λ‖ ≤ 4(a + b)`. -/
theorem _root_.CoreLean.GaugeGroup.exists_expU_mul_of_near (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {w g q : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b : ℝ}, w ∈ G.complexified → g ∈ G.complexified → q ∈ G.carrier → ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a → ‖(g : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b → 2 * (a + b) ≤ r₀ →
      ∃ l ∈ G.lieC, ‖l‖ ≤ 4 * (a + b) ∧ w * q * g⁻¹ = expU (Complex.I • l) * q := by
  obtain ⟨r₀, h₀, h₁, H⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨r₀, h₀, fun {w g q a b} hw hg hq ha hb hab ↦ ?_⟩
  have ha₀ := (norm_nonneg _).trans ha
  have hb₀ := (norm_nonneg _).trans hb
  have hb₁ : b ≤ 1 / 4 := by linarith only [ha₀, hab, h₁]
  have hinv : ‖((g⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * b := by
    refine (DirectAction.norm_inv_sub_one_le g (by linarith only [hb₁]) hb).trans ((div_le_iff₀ (by linarith only [hb₁])).2 ?_)
    have h₂ := mul_nonneg hb₀ (by linarith only [hb₁] : 0 ≤ 1 - 2 * b)
    linarith only [h₂]
  -- the transform of the second factor by the element of `G`
  have hx : ‖((q * g⁻¹ * q⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * b := by
    have e : ((q * g⁻¹ * q⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = Ad q (((g⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
      change _ = (q : Matrix (Fin N) (Fin N) ℂ) * (((g⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * ((q⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
    rw [e]
    exact (RelativeAverage.norm_AdL_apply (G.unitary _ hq) _).trans_le hinv
  have hp : ‖((w * (q * g⁻¹ * q⁻¹) * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (a + b) := by
    rw [inv_one, mul_one, Units.val_mul]
    generalize ((q * g⁻¹ * q⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = x at hx
    have hx₁ : ‖x‖ ≤ 2 := by
      have h₂ : ‖x‖ ≤ ‖x - 1‖ + ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := by simpa only [sub_add_cancel] using norm_add_le (x - 1) 1
      rw [norm_one] at h₂
      linarith only [h₂, hx, hb₁]
    have e : (w : Matrix (Fin N) (Fin N) ℂ) * x - 1 = ((w : Matrix (Fin N) (Fin N) ℂ) - 1) * x + (x - 1) := by rw [sub_mul, one_mul]; abel
    rw [e]
    have h₃ := (norm_mul_le ((w : Matrix (Fin N) (Fin N) ℂ) - 1) x).trans (mul_le_mul ha hx₁ (norm_nonneg _) ha₀)
    exact (norm_add_le _ _).trans (by linarith only [h₃, hx])
  have hmem : w * (q * g⁻¹ * q⁻¹) * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ ∈ G.complexified ⊔ G.carrier := by
    have hq' : q ∈ G.complexified ⊔ G.carrier := (le_sup_right : G.carrier ≤ _) hq
    exact mul_mem (mul_mem ((le_sup_left : G.complexified ≤ _) hw) (mul_mem (mul_mem hq' (inv_mem ((le_sup_left : G.complexified ≤ _) hg))) (inv_mem hq'))) (inv_mem (one_mem _))
  obtain ⟨l, hl, hl₁, he⟩ := H (m := 1) (T := univ) (V := fun _ _ ↦ 1) (W := fun _ _ ↦ w * (q * g⁻¹ * q⁻¹)) (by linarith only [ha₀, hb₀]) hab (fun _ _ ↦ hmem) (fun _ _ ↦ hp) (0, 0) (mem_univ _)
  refine ⟨l, hl, hl₁.trans_eq (by ring), ?_⟩
  beta_reduce at he
  rw [mul_one] at he
  rw [← he]
  group

namespace Label.AreSmallOld

/-- **The transformation of the second configuration is near a real one** (Core, `prop:second-configuration`, `lem:collar-flow`(i)): there is `r₀ > 0`, depending on `G` only, such that at a site `x` of `Y₂ ∖ 𝒲₂` which is far from the complement of `Y₂`, `k₂(x) = e^{iλ}h₀(c(x))` with the
transformation `h₀` of the second link, which has its values in `G`, the point `c(x)` of the determining set, and `‖λ‖ ≤ 4(C₂₈ς + b)`, if the transformation `g` of the flow at `x` is within `b` of `1`. -/
theorem exists_gauge_eq_expU_mul (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cl er C₂₈ ϑcol ϑf ϑ cg t τ₀ ς : ℝ} {Cβ : ℝ → ℝ} {B : FlowBase N C.toScales} {𝔄 A₀ y₃ y₂ 𝒜 : Form1 N C.size}
      {A : ℓ.ChainArguments N} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {v u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {θ χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales},
      h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl er C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂ g₂ k₂ →
      (∀ x, k₂ x = h (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * υ (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * (g₂ x)⁻¹) →
      ∀ {x : Site C.size}, x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y → (∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₂, 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w) →
      ∀ {b : ℝ}, ‖(g₂ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b → 2 * (C₂₈ * ς + b) ≤ r₀ →
      ∃ l ∈ G.lieC, ‖l‖ ≤ 4 * (C₂₈ * ς + b) ∧ k₂ x = expU (Complex.I • l) * h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v (bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) := by
  obtain ⟨r₀, hr₀, H₀⟩ := G.exists_expU_mul_of_near
  refine ⟨r₀, hr₀, fun {C n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl er C₂₈ ϑcol ϑf ϑ cg t τ₀ ς Cβ B 𝔄 A₀ y₃ y₂ 𝒜 A h₀ v u₀ k₃ h υ g₂ k₂ θ χ₂ J E} H hk₂ {x} hx hfar {b} hb hs ↦ ?_⟩
  have hbY : bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := by
    by_contra hc
    have h₂ := hfar _ hc
    have h₃ := (dinf_bc_lt (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x).le.trans (Nat.pow_le_pow_right C.L_pos (sc_secondSetting_le (h𝒳 := h𝒳) (𝔫 := 𝔫) (hL := hL) ((C.pi n ℓ.ord_le).unionSites Y₂) x))
    change dinf x _ ≤ C.L ^ n at h₃
    omega
  obtain ⟨w, hw, hwn, hwe⟩ := H.source.transform _ hbY
  obtain ⟨l, hl, hl₁, he⟩ := H₀ hw (H.collarFlow.gauge_mem x hx) (H.source.reference_mem _) hwn hb hs
  exact ⟨l, hl, hl₁, by rw [hk₂, boundaryFactor_eq_one H.chainLink hx hfar, mul_one, hwe, he]⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
