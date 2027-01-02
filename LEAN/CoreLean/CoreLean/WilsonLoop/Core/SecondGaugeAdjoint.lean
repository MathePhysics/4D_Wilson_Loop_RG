module

public import CoreLean.WilsonLoop.Core.OperationFirstArgument
public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OperationSecondCharts
public import CoreLean.WilsonLoop.Core.SecondGaugeBound

/-!
# The transformation of the second link of an operation

Core, `eq:second-pair-frame`, `eq:link-bounds`, `eq:flow-closeness`, and the comparison of two formations after `prop:membership-operation`.

* `forSmall_secondGauge`: **for small couplings `‖Ad_{k₂}^{±1}‖ ≤ 4` on the whole domain of the second link**, at every member of the segment.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Transports SmallFieldBlocks OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The transformation `k₂` of the second link is bounded** (Core, `eq:link-bounds`, `eq:flow-closeness`, and the comparison of two formations after `prop:membership-operation`): for small couplings `‖Ad_{k₂}^{±1}‖ ≤ 4` on `Y₂ ∖ 𝒲₂`, at every member of the segment. Near the boundary of `Y₂` the boundary factor `υ` is close to `1`, since the boundary field there is at most `c_bρ₀(n)`. -/
theorem forSmall_secondGauge (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ L : S.SecondLink, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.setting₂.Y, ∀ Q : Matrix (Fin N) (Fin N) ℂ,
    ‖Ad (L.k₂ (y * Complex.I) x) Q‖ ≤ 4 * ‖Q‖ ∧ ‖Ad (L.k₂ (y * Complex.I) x)⁻¹ Q‖ ≤ 4 * ‖Q‖ := by
  have hBL : (0 : ℝ) ≤ B.L := Nat.cast_nonneg _
  choose D hD hbd using fun K : OperationConstants G B ↦ Label.AreSmallOld.exists_secondOutput_bounds (G := G) (Cfl := K.m.Cfl) (Cl := K.m.Cl) (C₂₈ := K.m.C₂₈) (cg := K.m.cg) (F := K.ν.boundFactor B.L K.m.Cfl) K.hcol.nonneg K.hlink.nonneg K.hm.2.2 K.hm.1 (FlowNumbers.boundFactor_nonneg K.hcol.nonneg)
  have hD₀ (K : OperationConstants G B) : 0 ≤ D K := zero_le_one.trans (hD K)
  -- the coefficients of `ρ₀(n)` in the source and in the boundary factor
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : OperationConstants G B → ℝ, ∀ K, a₁ K = D K * ((B.L : ℝ) ^ K.e * K.Cς) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : OperationConstants G B → ℝ, ∀ K, a₂ K = K.m.Cl * (K.cb + K.m.C₂₈ * K.Cς + K.Cς) := ⟨_, fun _ ↦ rfl⟩
  have h₁ (K : OperationConstants G B) : 0 ≤ a₁ K := by
    rw [ha₁]
    exact mul_nonneg (hD₀ K) (mul_nonneg (pow_nonneg hBL _) K.hCς)
  have h₂ (K : OperationConstants G B) : 0 ≤ a₂ K := by
    rw [ha₂]
    exact mul_nonneg K.hlink.nonneg (add_nonneg (add_nonneg K.hcb.le (mul_nonneg K.hm.2.2 K.hCς)) K.hCς)
  have hδ (K : OperationConstants G B) : 0 < 1 / (28 * (a₁ K + a₂ K + 1)) := one_div_pos.2 (mul_pos (by norm_num) (by linarith only [h₁ K, h₂ K]))
  refine (((forSmall_constants B 0 one_pos).and (forSmall_sizes B hδ)).and (forSmall_radiusMono B)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hM, _, _⟩, _, _, hρn⟩, hmono⟩ L y hy x hx Q
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := hρ ▸ (hρn n le_rfl).1.1
  have hρδ : (a₁ K + a₂ K + 1) * ρ ≤ 1 / 28 := by
    have h : 28 * (a₁ K + a₂ K + 1) * ρ ≤ 1 := (le_div_iff₀' (mul_pos (by norm_num) (by linarith only [h₁ K, h₂ K]))).1 (hρ ▸ (hρn n le_rfl).1.2)
    linarith only [h]
  have hρ₁ : a₁ K * ρ ≤ 1 / 28 := by
    have h := mul_nonneg (h₂ K) hρ₀.le
    linarith only [hρδ, h, hρ₀, show (a₁ K + a₂ K + 1) * ρ = a₁ K * ρ + a₂ K * ρ + ρ by ring]
  have hρ₂ : a₂ K * ρ ≤ 1 / 28 := by
    have h := mul_nonneg (h₁ K) hρ₀.le
    linarith only [hρδ, h, hρ₀, show (a₁ K + a₂ K + 1) * ρ = a₁ K * ρ + a₂ K * ρ + ρ by ring]
  -- the output and the input of the second link
  have O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς (L.Bf ((y : ℂ) * Complex.I)) (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) L.h₀ L.v₀ L.A₀ L.θ (L.u₀ ((y : ℂ) * Complex.I)) (L.y₃ ((y : ℂ) * Complex.I)) (L.k₃ ((y : ℂ) * Complex.I)) L.χ₂ (L.J ((y : ℂ) * Complex.I)) (L.h ((y : ℂ) * Complex.I)) (L.𝒜 ((y : ℂ) * Complex.I)) (L.E ((y : ℂ) * Complex.I)) (L.υ ((y : ℂ) * Complex.I)) (L.y₂ ((y : ℂ) * Complex.I)) (L.g₂ ((y : ℂ) * Complex.I)) (L.k₂ ((y : ℂ) * Complex.I)) := L.output y hy
  have I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς (L.Bf ((y : ℂ) * Complex.I)) (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) (L.y₃ ((y : ℂ) * Complex.I)) (L.k₃ ((y : ℂ) * Complex.I)) (L.J ((y : ℂ) * Complex.I)) := (L.near y hy).self_of_nhds.2.1
  have hPr : S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.centre S.Φ.ρ.ρ₀ K.cb (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) (L.J ((y : ℂ) * Complex.I)) L.χ₂ (L.𝒜 ((y : ℂ) * Complex.I)) := L.profile y hy
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = K.Cς * ρ := ⟨_, rfl⟩
  have he₃ : 0 ≤ S.e₃ ∧ S.e₃ ≤ X := by rw [hX, hρ]; exact S.he₃
  have hςX : S.ς ≤ X := by rw [hX, hρ]; exact S.hς
  obtain ⟨m₃, m₂, k₃, k₃₀, k₂₀, k₂, hle⟩ := I.exists_le
  have hτ₀ : 0 ≤ S.τ₀ := I.base_nonneg
  have ht₀ : 0 ≤ S.t₀ := S.ht₀
  have hς₀ : 0 ≤ S.ς := by linarith only [k₃₀, k₂₀, hle, ht₀, hτ₀]
  have hτX : S.τ₀ ≤ X := by linarith only [k₃₀, k₂₀, hle, ht₀, hςX]
  have hCM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by rw [← S.hCL, ← S.hCe]; exact_mod_cast rfl
  have hDX : D K * (C.M * X) ≤ 1 / 28 := by
    have h : D K * (C.M * X) = a₁ K * ρ := by rw [ha₁, hX, hCM]; ring
    exact h.trans_le hρ₁
  -- the domains
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨-, -, hD₂₃, -, hYu, -, -⟩ := S.hv.geometry.outerStageDomains (D := S.D) hpst
  have hY : ∀ X ∈ S.ξ.treated, (X ∩ S.D.Y₂).Nonempty → X ⊆ S.D.Y₂ := hYu
  have he₁ : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  -- the boundary factor
  have hυ : ‖(L.υ ((y : ℂ) * Complex.I) (bc S.setting₂.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 28 := by
    refine (O.norm_boundaryFactor_sub_one_le K.hlink.nonneg (mul_nonneg K.hm.2.2 hς₀) hτ₀ K.hν.2.2.1 I.fluctuation_eq he₁ hY hD₂₃ (m := K.cb * ρ) (mul_nonneg K.hcb.le hρ₀.le) (fun z hz hz' ↦ ?_) hx).trans ?_
    · have j₁ : unitNorm S.realField (L.J ((y : ℂ) * Complex.I)).outer (S.setting₂.D.spacingAt z) z + S.setting₂.unitHolder K.ν.βd S.realField (L.J ((y : ℂ) * Complex.I)).outer z ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z := hPr.second_le z hz hz'
      have j₂ : 0 ≤ S.setting₂.unitHolder K.ν.βd S.realField (L.J ((y : ℂ) * Complex.I)).outer z := LocalisedSetting.unitHolder_nonneg
      have j₃ : K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ K.cb * ρ := mul_le_mul_of_nonneg_left (hρ ▸ S.toOperationSetting.layerProfile_le (fun i hi ↦ hmono i n hi) z) K.hcb.le
      exact (le_add_of_nonneg_right j₂).trans (j₁.trans j₃)
    · refine le_trans ?_ hρ₂
      have j₁ : a₂ K * ρ = K.m.Cl * (K.cb * ρ + K.m.C₂₈ * X + X) := by rw [ha₂, hX]; ring
      rw [j₁]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hςX K.hm.2.2)) hτX) K.hlink.nonneg
  exact (hbd K (by rw [S.hCL]) O (L.gauge_eq _) I.fluctuation_eq I.norm_second_gauge_le (fun z hz ↦ (k₃ z hz).trans (by linarith only [k₂₀, hle, ht₀, hτ₀, hςX])) (fun z hz ↦ (k₂ z hz).trans (by linarith only [k₃₀, hle, ht₀, hτ₀, hςX])) hD₂₃ K.hν.2.2.1 he₃.1 he₃.2 hς₀ hςX (hDX.trans (by norm_num))).2.2
    (by linarith only [hDX]) x hx hυ Q

end CoreLean.WilsonLoop

end
