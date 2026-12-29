module

public import CoreLean.WilsonLoop.Core.ChainErrorSmall
public import CoreLean.WilsonLoop.Core.ComponentAverages
public import CoreLean.WilsonLoop.Core.OperationChain
public import CoreLean.WilsonLoop.Core.StageRegularStep

/-!
# The action after `k` stages

Let `X` be small and old, and let the cascade functions `χ^{(l)}_X`, `l < k`, not vanish. For small couplings the action of every `U ∈ 𝒦_X` outside `Z = Z_h ∩ X` is at least the action of the configuration `U^{(k)}` of the
`k`-th stage, but for the plaquettes near the old region and near the complement of `X`, up to an exponentially small error (Core, `lem:operation-chain`).

* `MinimiserConstants.exists_action_stageMinimiser_le`: the comparison, and the bound of the plaquettes of `U`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

open Classical in
/-- **The action after `k` stages** (Core, `lem:operation-chain`): let `χ^{(l)}_X ≠ 0` for `l < k`, `0 ≤ k ≤ N`, where the data of the label are regular with `ε₁ = 4L²δ̄_n`. For small couplings and every `U ∈ 𝒦_X`,
`A(χ_{X∖Z}, U) ≥ A_X(U^{(k)}) − A(χ_𝒫, U^{(k)}) − η`, `𝒫` the plaquettes based in `W_h` or closer to the complement of `X` than `½MR_na_n`. The error `η` (`chainError`) is `N + 1` terms with the factors `e^{-cMR_{h+1}}` and `e^{-cMR_n}`, and
at most `(log ĝ_n⁻²)^q ĝ_n²` for the given power `q`. A plaquette of `U` outside `W_h` at a distance of at least `½MR_na_n` from the complement of `X` is at most `(B₃ε₁ + 40C_cC_sB₃a_⋆e^{-δ₂MR_n/8})(a₀/a_h)²`. -/
theorem MinimiserConstants.exists_action_stageMinimiser_le (hL28 : 28 ≤ L) (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) {Kd : BackgroundFieldNumbers} {eMc : ℕ}
    {Q : LocalisedBackgroundConstants} (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ Cs a₀ : ℝ, 0 ≤ Cs ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ δ : ℝ, 0 ≤ δ ∧ ∀ (a : AdmissibleConstants) (M : ℕ), 0 ≤ a.p₀ → 0 ≤ a.p₁ → 0 ≤ a.q₁ → ∀ q : ℝ, ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (κ : DensityConstants S.toCubeSystem G),
      (⟨κ.r, κ.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → κ.eMc = eMc → ∀ g : ℕ → ℝ, (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc → (κ.stageNumbers g).UsesMeanTransports →
      ∀ (heM₁ : κ.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      (κ.stageNumbers g).HasSystemNumbers n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n → ∀ (V : Data G S.toScales) (ε₁ : ℝ), ε₁ = 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n →
      IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 V) ε₁ →
      ∀ U ∈ ℓ.componentConfigs X κ heM₁ (2 * aStar) V,
      (∀ k ≤ P.depth, (∀ l < k, hX.cascadeFunction hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l) ≠ 0) →
        (hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).action -
            regionAction (fun _ ↦ 1) ((plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams) ((hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).extend 1).toConfig -
            Label.IsSmallOld.chainError S.toCubeSystem (10 * Q.Cc) Cs (K.B₃ * (2 * aStar)) δ Q.δ₂ P.depth (P.oldOrder n) n k ≤
          regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig ∧
        Label.IsSmallOld.chainError S.toCubeSystem (10 * Q.Cc) Cs (K.B₃ * (2 * aStar)) δ Q.δ₂ P.depth (P.oldOrder n) n k ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ q * ĝ n ^ 2) ∧
      ∀ p : Site S.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.wilsonInnerSites X ∧ x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) →
        (plaqDev U p : ℝ) ≤ (K.B₃ * ε₁ + 10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (S.M * S.R n / 4))) * (2 * (Cs * (K.B₃ * (2 * aStar)))))) * (S.spacing 0 / S.spacing (P.oldOrder n)) ^ 2 := by
  obtain ⟨Cs, cs', hs, a₁, ha₁, Hch⟩ := K.exists_chainNumbers hr hG hQ Q.δ₂_pos hsum
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  refine ⟨Cs, a₁ / 2, hCs, half_pos ha₁, fun aStar haS haa ↦ ?_⟩
  obtain ⟨hacs, hsm₀, δ, hsm, Hnear⟩ := Hch (2 * aStar) (by positivity) (by linarith only [haa])
  refine ⟨δ, hsm.δ_nonneg, fun a M hp₀ hp₁ hq₁ q ↦ ?_⟩
  have hL1 : 1 < L := by omega
  have hB₃ε : 0 ≤ K.B₃ * (2 * aStar) := mul_nonneg K.B₃_nonneg hsm.ε_nonneg
  obtain ⟨γ₁, hγ₁, G₁⟩ := K.exists_isRegularData_stageData hr hG eMc hL28 a M hp₀ hp₁ hq₁
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ hL1 M 1 one_pos haS
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_chainError_le hp₀ hp₁ hq₁ hL1 M (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) Q.Cc_nonneg) hCs hB₃ε hsm.δ_nonneg Q.δ₂_pos one_pos q
  obtain ⟨γ₄, hγ₄, G₄⟩ := (Filter.Eventually.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) (a.eventually_forall_ref (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos)))).exists
  refine ⟨min γ₁ (min γ₂ (min γ₃ γ₄)), by simp only [gt_iff_lt, lt_min_iff]; exact ⟨hγ₁, hγ₂, hγ₃, hγ₄⟩, ?_⟩
  intro S ĝ hadm hSM hγ hL hSL κ hκK heMc g hS h𝔱 heM₁ n ℓ P X hX hnum hdep hδ' V ε₁ hε₁ hreg₀ U hU
  subst hSL hSM
  cases hκK
  subst heMc
  simp only [le_min_iff] at hγ
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hγ
  have hhn := hX.oldOrder_lt
  have hn := ℓ.ord_le
  have hdn : P.oldOrder n + P.depth = n := by have := hX.isActive.one_le_oldOrder; simp only [OperationParams.oldOrder] at this ⊢; omega
  obtain ⟨Y, -, hYm, -, -, -, -, y₅, -⟩ := G₂ hadm rfl rfl g₂ P n hn hhn hdep hδ'
  obtain ⟨hg0, hg1⟩ := G₄ hadm g₄ n hn
  rw [← hε₁] at y₅
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁]
    exact mul_nonneg (by positivity) (a.cascadeThreshold_pos S.L_pos hg0 hg1).le
  have hεε : ε₁ ≤ 2 * aStar := by
    rw [pow_one] at hYm
    linarith only [y₅, hYm, haS]
  refine ⟨fun k hk hc ↦ ?_, fun p hp ↦ ?_⟩
  · have hkn : P.oldOrder n + k ≤ n := by omega
    have hreg := G₁ S ĝ hadm rfl rfl g₁ hL _ hS n ℓ P X hX hnum hdep hδ' V k hkn hc (hε₁ ▸ hreg₀)
    rw [← hε₁] at hreg
    refine ⟨?_, by have := G₃ hadm rfl rfl g₃ P n hn hhn hdep hδ' k hk; rwa [one_mul] at this⟩
    have h := hX.action_le_component hL hS h𝔱 hQ hs hacs hsm₀ hsm hU k hkn (fun l hl ↦ (hreg l hl).mono hεε)
      fun l hl hlk ↦ Hnear hS h𝔱 hX hL hl ((hreg l hlk.le).mono hεε) (Label.stageData_succ (hr := κ.hr) hl ▸ (hreg (l + 1) hlk).mono hεε) (Pl := (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams)
        (filter_subset _ _) (fun p hp ↦ (mem_filter.1 hp).2) 1 1
    linarith only [h]
  · refine hX.plaqDev_le_of_mem_componentConfigs_of_mem_Ω hL hS h𝔱 hQ hs hacs hsm₀ hε₁0 hεε hreg₀ hU fun x hx ↦ ⟨(hp x hx).1, ?_⟩
    refine hX.mem_stageLocalSeq_Ω_of_mem_wilsonInnerSites hL _ hhn.le (hp x hx).1 ?_
    by_contra h
    exact (hp x hx).2 (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨(Label.mem_wilsonInnerSites.1 (hp x hx).1).1, h⟩))

end CoreLean.WilsonLoop
