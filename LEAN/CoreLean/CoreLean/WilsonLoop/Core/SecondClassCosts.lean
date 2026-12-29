module

public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.ChainWeight
public import CoreLean.WilsonLoop.Core.OperationTreatedCosts
public import CoreLean.WilsonLoop.Core.UntreatedNumbers

/-!
# The counts of the new label for small couplings

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (1): the exponent `𝖪_n(X) + 𝖡_n(X) + 𝖤_n(X)` of the relative factor of a component `X` of the second class is at most `C ℓ^{4r+1}`, `ℓ = log ĝ_n⁻²`.

* `AdmissibleConstants.exists_treatedCost_le`.
-/

@[expose] public section

open Filter Topology Finset

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid CoreTerm DensityTerm.ComponentForm.ROperationData

namespace AdmissibleConstants

variable (a : AdmissibleConstants)

/-- **The counts of the new label** (Core, the proof of `lem:second-class-factor`, step (1)). -/
theorem exists_treatedCost_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {rG : ℝ} (hrG : G.IsLogRadius rG) (hG : G.LieInput) {L : ℕ} (hL1 : 1 < L) (M : ℕ) (hp : 0 < a.p₀) (γr : ℝ) {B₀ E₁ CE : ℝ}
    (hB₀ : 0 ≤ B₀) (hE₁ : 0 ≤ E₁) (hCE : 0 ≤ CE) :
    ∃ Cn ≥ (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (c : DensityConstants S.toCubeSystem G) (n : ℕ), n < S.k → 1 ≤ S.depth a ĝ (n + 1) →
      c.ε n = ENNReal.ofReal (S.ε n) → c.B₀ = B₀ → ∀ {t : CoreTerm S.toCubeSystem G (n + 1)} {f : t.ComponentForm} {P : ROperationParams} (D : f.ROperationData P) (hL : 28 ≤ S.L)
        (r : Finset (S.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)) {ρ : t.label.RChoice} (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) (𝒜 : TermAction N S.toCubeSystem (RPending f P ρ))
        (Q : Set (f.RSpace P hL ρ)) (hQ : MeasurableSet Q) (op : ℕ → ROperationParams) (β' : ℝ), op (n + 1) = P → ρ.TreatsSmallOld P.toOperationParams → (∀ q ∈ t.label.relics, q.1 < n + 1) →
          1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 (n + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ CE → ∀ X ∈ ρ.treated, X ∉ ρ.first →
            (D.rNewTerm hL r c w F hF 𝒜 Q hQ).numbersCost c S.coupling op γr ((S.pi (n + 1) t.label.ord_le).unionSites X) + (D.rNewTerm hL r c w F hF 𝒜 Q hQ).boundaryCost c ((S.pi (n + 1) t.label.ord_le).unionSites X) +
              (D.rNewTerm hL r c w F hF 𝒜 Q hQ).cellCost c ((S.pi (n + 1) t.label.ord_le).unionSites X) E₁ β' ĝ ≤ Cn * Real.log (ĝ (n + 1) ^ (-2 : ℤ)) ^ (4 * a.r + 1) := by
  obtain ⟨Cn, hCn, H₁⟩ := a.exists_untreatedCost_le hrG hG hL1 M hp γr 1 one_pos hB₀ hE₁ hCE 0
  obtain ⟨Cx, hCx⟩ : ∃ x : ℝ, x = (Module.finrank ℝ (GaugeGroup.LieSpace hG) + |Real.log (haarDensityZero hG)|) * (8 * (100 * M) ^ 4) := ⟨_, rfl⟩
  have hCx0 : 0 ≤ Cx := hCx ▸ by positivity
  have hr2 := a.two_le_r
  refine ⟨Cn + 2 * Cx, by positivity, ?_⟩
  filter_upwards [H₁, a.eventually_log_inv_coupling_le one_pos] with γ H₁ H₂ S ĝ hS hg hSL hSM c n hn hdep hε hB t f P D hL r ρ w F hF 𝒜 Q hQ op β' hop hρ hrel hcoef X hX hX1
  subst hSL hSM hop
  obtain ⟨⟨bn, hbn, hb, hle⟩, -, -⟩ := (H₁ hS hg rfl rfl (n + 1) hn n n.lt_succ_self (by omega)).imp_left fun h ↦ h c hε
  obtain ⟨hx, hg₁, hε₀, -, hlog⟩ := H₂ hS hg (n + 1) hn
  have hgp := hS.coupling_pos (Nat.succ_le_of_lt hn)
  have hso := hρ X hX
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxd] at hx hlog hle ⊢
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  -- the constant of the box
  have hc : |t.label.boxGaussianLog (op (n + 1)) X (c.stageNumbers S.coupling) 1 c.hG| ≤ 2 * Cx * x ^ (4 * a.r + 1) := by
    have h1 := hso.abs_boxGaussianLog_le (P := op (n + 1)) c.hG (𝔫 := c.stageNumbers S.coupling) hgp hg₁ 1
    have h2 : Real.log (S.coupling (n + 1))⁻¹ ≤ x := by
      refine (Real.log_le_log (inv_pos.2 hgp) ?_).trans hlog
      exact inv_anti₀ (lt_min hgp hε₀) (min_le_left _ _)
    have h3 : 1 + Real.log (S.coupling (n + 1))⁻¹ ≤ 2 * x ^ (4 * a.r + 1) := by
      have h4 : x ≤ x ^ (4 * a.r + 1) := (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hr2]))
      linarith only [h2, h4, hx]
    refine h1.trans ?_
    calc _ = Cx * (1 + Real.log (S.coupling (n + 1))⁻¹) := by rw [hCx]; exact mul_right_comm _ _ _
      _ ≤ Cx * (2 * x ^ (4 * a.r + 1)) := mul_le_mul_of_nonneg_left h3 hCx0
      _ = _ := by ring
  -- the number of the cubes
  obtain ⟨q, hq⟩ : ∃ q, q = #(cover (S.pi (n + 1) t.label.ord_le) (S.r (n + 1) t.label.ord_le) X) := ⟨_, rfl⟩
  have hq4 : (q : ℝ) ≤ 100 ^ 4 := by
    rw [hq]
    exact_mod_cast CubeSystem.InCube.card_cover_le t.label.ord_le hso.inCube
  have h1 := numbersCost_treated_le (D := D) (hL := hL) (r := r) (c := c) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := Q) (hQ := hQ) hX hρ hrel hX1 (op := op) hbn (hb hn)
  have h2 := boundaryCost_treated_le (D := D) (hL := hL) (r := r) (c := c) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := Q) (hQ := hQ) hX (hB.symm ▸ hB₀)
  have h3 := cellCost_treated_le (D := D) (hL := hL) (r := r) (c := c) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := Q) (hQ := hQ) hX hE₁ hcoef hCE
  rw [← hq] at h1 h2 h3
  rw [hB] at h2
  push_cast at h1 h2 h3 hle
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = S.R (n + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.M := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = S.L := ⟨_, rfl⟩
  rw [← hR] at h1 h2 h3 hle
  rw [← hm] at h1 h3 hle
  rw [← hl] at hle
  have hl1 : 1 ≤ l := hl ▸ Nat.one_le_cast.2 (by omega)
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_cast.2 (Nat.pow_pos S.L_pos)
  have hR0 : 0 ≤ R := hR ▸ Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  obtain ⟨W, hW⟩ : ∃ W, W = (l * (m * R)) ^ 4 * 100 ^ 4 := ⟨_, rfl⟩
  -- every count is at most `W`
  have h4 : q * (m * R) ^ 4 ≤ W := by
    rw [hW, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hl1) 4) hq4 hq0 (by positivity)
  have h5 : q * R ^ 4 ≤ W := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 (le_mul_of_one_le_left hR0 hm1) 4) hq0).trans h4
  have hD := PolymerGrid.D7_pos.le
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 81) hbn)
  have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 104 ^ 4) hD) hB₀) (by norm_num : (0 : ℝ) ≤ 5 ^ 4))
  have h8 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hE₁ (by linarith only [hCE] : 0 ≤ CE + 1))
  have hW0 : 0 ≤ W := hW ▸ by positivity
  have h9 : 0 ≤ E₁ * (CE + 1) * W := by positivity
  rw [mul_assoc _ _ ((100 : ℝ) ^ 4), ← hW] at hle
  linarith only [h1, h2, h3, h6, h7, h8, h9, hle, hc]

end AdmissibleConstants

end CoreLean.WilsonLoop

end
