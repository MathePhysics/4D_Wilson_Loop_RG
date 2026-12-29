module

public import CoreLean.WilsonLoop.Core.BoxOuterFailure
public import CoreLean.WilsonLoop.Core.ComponentFactorStages
public import CoreLean.WilsonLoop.Core.SecondClassAction
public import CoreLean.WilsonLoop.Core.SecondClassSupport

/-!
# The gain of a component of the second class

The number `a_X` of a component of the second class is at least every multiple of every power `(log ĝ_n⁻²)^p`, `p < 2p₀`, for small couplings, where its density does not vanish (Core, `BALABAN_CORE.tex`, the proof of
`lem:second-class-factor`, step (3), `eq:second-class-gain`).

* `mul_regionAction_one_le`: a lower bound of the coupling function is a factor of the action.
* `AdmissibleConstants.exists_secondClassNumbers`: the numbers for small couplings.
* `MinimiserConstants.exists_le_componentFactorExponent`: the bound of `a_X`.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- **A lower bound of the coupling function is a factor of the action** of a set of positive plaquettes. -/
theorem mul_regionAction_one_le {m N : ℕ} [NeZero m] [NeZero N] {G : GaugeGroup N} {w : Site m → ℝ} {Q : Finset (Site m × Fin 4 × Fin 4)} (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) {c : ℝ} (hw : ∀ p ∈ Q, c ≤ w p.1) (U : GField G m) :
    c * regionAction (fun _ ↦ 1) Q U.toConfig ≤ regionAction w Q U.toConfig := by
  rw [regionAction_eq_sum _ hQ, regionAction_eq_sum _ hQ, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (hw p hp) (by positivity)

/-- **The numbers of a component of the second class** (Core, the proof of `lem:second-class-factor`, step (3)): for small couplings the plaquettes `Cη ε_n` are small, the influence of the data at the distance `M R_n / 2` is smaller, and the square of
`ε_n/(2B g_n)` exceeds every multiple of `(log ĝ_n⁻²)^p`, `p < 2p₀`. -/
theorem AdmissibleConstants.exists_secondClassNumbers (a : AdmissibleConstants) (hp₀ : 0 ≤ a.p₀) (hp₁ : 0 ≤ a.p₁) (hq₁ : 0 ≤ a.q₁) {L : ℕ} (hL : 1 < L) (M : ℕ) {Cα δ B Cη CA θ T p : ℝ} (hCα : 0 ≤ Cα) (hδ : 0 < δ)
    (hB : 0 < B) (hCη : 0 < Cη) (hCA : 0 ≤ CA) (hθ : 0 < θ) (hT : 0 < T) (hp : 0 ≤ p) (hpp : p < 2 * a.p₀) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
      S.ε n ≤ θ ∧ Cη * S.ε n ≤ θ ∧ Cα * Real.exp (-δ * (S.M * S.R n / 2)) ≤ B * (Cη * S.ε n) / 2 ∧
      ∀ A : ℝ, (S.ε n / B) ^ 2 / 4 - CA * (2 * B * (Cη * S.ε n)) ^ 4 / 2 ≤ A → T * Real.log (ĝ n ^ (-2 : ℤ)) ^ p ≤ 1 / (2 * S.coupling n ^ 2) * A := by
  have hA₀ := a.A₀_pos
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = min 1 (1 / (CA * (2 * B * Cη) ^ 4 + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ' := by rw [hθ']; positivity
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ hL M 4 (half_pos hδ) hθ0
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_rpow_le_of_le_action (c := a.A₀ ^ 2 / (4 * B ^ 2)) (p := p) (s := 2 * a.p₀) (by positivity) hT hpp
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_mul_ε_le 1 hθ
  obtain ⟨γ₄, hγ₄, G₄⟩ := a.exists_mul_ε_le Cη hθ
  have hsm : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < min 1 (B * Cη * a.A₀ / (2 * Cα + 1)) := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
  obtain ⟨γ₅, hγ₅, hx, hs⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and (a.eventually_forall_ref hsm))).exists
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))), lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (lt_min hγ₄ hγ₅))), fun S ĝ hS hSL hSM hγ P n hn hold hdep hδ' ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := hγ
  obtain ⟨Y, hY1, hY, -, -, -, hYε, -, -, -, hexp, -⟩ := G₁ hS hSL hSM g₁ P n hn hold hdep hδ'
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 (hs hS g₅ n hn)
  have hg0 := hS.ref_pos hn
  have hx1 := hx hS g₅ n hn
  have hx0 := one_pos.trans_le hx1
  have hεeq := hS.ε_eq n hn
  have hεn := S.ε_pos n hn
  have hY0 := one_pos.trans_le hY1
  have hεg : a.A₀ * ĝ n ≤ S.ε n := by
    rw [hεeq, couplingThreshold]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 hp₀)
  have hεY : S.ε n ≤ Y * ĝ n := by
    have hM : (1 : ℝ) ≤ (S.M : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (pow_pos S.L_pos S.eM : 0 < S.M))
    exact (le_mul_of_one_le_left hεn.le hM).trans hYε
  refine ⟨by simpa using G₃ hS g₃ n hn, G₄ hS g₄ n hn, ?_, fun A hA ↦ ?_⟩
  · have h1 : Real.exp (-δ * (S.M * S.R n / 2)) ≤ ĝ n ^ 3 := by rw [show -δ * (S.M * S.R n / 2 : ℝ) = -(δ / 2 * (S.M * S.R n)) by ring]; exact hexp
    have h2 := mul_le_mul_of_nonneg_left h1 hCα
    have h3 : ĝ n ^ 3 ≤ ĝ n * ĝ n := by
      have := mul_le_mul_of_nonneg_left hs1.le (mul_pos hg0 hg0).le
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left h3 hCα
    rw [lt_div_iff₀ (by positivity)] at hs2
    have h5 := mul_le_mul_of_nonneg_left hs2.le hg0.le
    have h6 := mul_le_mul_of_nonneg_left hεg (mul_pos hB hCη).le
    have h7 := mul_pos hg0 hg0
    linarith only [h2, h4, h5, h6, h7]
  · refine G₂ hS g₂ n hn A (CA * (2 * B * (Cη * S.ε n)) ^ 4 / 2) (le_trans (le_of_eq ?_) (sub_le_iff_le_add.1 hA)) ?_
    · rw [hεeq, couplingThreshold, two_mul a.p₀, Real.rpow_add hx0]
      field_simp
    · have h2 : CA * (2 * B * (Cη * S.ε n)) ^ 4 ≤ CA * (2 * B * (Cη * (Y * ĝ n))) ^ 4 := by gcongr
      have h3 : CA * (2 * B * (Cη * (Y * ĝ n))) ^ 4 = CA * (2 * B * Cη) ^ 4 * (ĝ n * Y ^ 4) * ĝ n ^ 3 := by ring
      have h4 : CA * (2 * B * Cη) ^ 4 * (ĝ n * Y ^ 4) ≤ 1 := by
        have h5 := mul_le_mul_of_nonneg_left (hY.trans (hθ' ▸ min_le_right _ _)) (by positivity : 0 ≤ CA * (2 * B * Cη) ^ 4)
        refine h5.trans ?_
        rw [mul_one_div, div_le_one (by positivity)]
        linarith only
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ĝ n ^ 3)
      have h6 : ĝ n ^ 3 ≤ ĝ n ^ 2 := by
        have := mul_le_mul_of_nonneg_left hs1.le (sq_nonneg (ĝ n))
        linarith only [this]
      have h7 := mul_le_mul_of_nonneg_right (Real.one_le_rpow hx1 hp) (sq_nonneg (ĝ n))
      have h8 := sq_nonneg (ĝ n)
      linarith only [h2, h3, h5, h6, h7, h8]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- **The gain of a component of the second class** (Core, `eq:second-class-gain`): let the test of `X^{∼-6}` be less than one and the plaquettes of `V_n` in `X` at most `Cη ε_n`. Then for small couplings `a_X ≥ T (log ĝ_n⁻²)^p`, for every `T` and
every `p < 2p₀`, if the coupling function is at least `1/(2g_n²)` on `X`. -/
theorem MinimiserConstants.exists_le_componentFactorExponent (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) {cl Cα δl : ℝ} (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) {aStar : ℝ} (haS : 0 ≤ aStar) (hac : 2 * aStar ≤ cl) (haa : 2 * aStar ≤ K.a₁v)
    (a : AdmissibleConstants) (M : ℕ) (hp₀ : 0 ≤ a.p₀) (hp₁ : 0 ≤ a.p₁) (hq₁ : 0 ≤ a.q₁) {Cη T p : ℝ} (hCη : 0 < Cη) (hT : 0 < T) (hp : 0 ≤ p) (hpp : p < 2 * a.p₀) :
    ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (κ : DensityConstants S.toCubeSystem G),
      (⟨κ.r, κ.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → κ.eMc = eMc → κ.eMc ≤ S.eM₂ → κ.historyTests.UsesMeanTransports →
      ∀ (g : ℕ → ℝ) (heM₁ : κ.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx),
      (κ.stageNumbers g).HasSystemNumbers n → P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n → 7 ≤ S.R n → (S.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Ω n → (S.r n ℓ.ord_le).IsUnion ((S.pi n ℓ.ord_le).unionSites X) →
      ∀ (V : Data G S.toScales) (w : Site S.size → ℝ), (∀ x ∈ (S.pi n ℓ.ord_le).unionSites X, 1 / (2 * g n ^ 2) ≤ w x) → S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (Cη * S.ε n) (V n) →
      ℓ.componentTest X (κ.stageNumbers g).toHistoryTests (V n) < 1 →
        ENNReal.ofReal (T * Real.log (ĝ n ^ (-2 : ℤ)) ^ p) ≤ ℓ.componentFactorExponent X κ heM₁ (2 * aStar) w V := by
  have hB₃ := K.B₃_pos
  have hc₂ := regAvgSmallConst_pos G hr.pos K.L_pos
  obtain ⟨γ₀, hγ₀, H⟩ := a.exists_secondClassNumbers hp₀ hp₁ hq₁ (by omega : 1 < L) M (Cα := Cα * (2 * aStar)) (CA := 81 * (2 ^ 27 * N) ^ 2) (mul_nonneg hlp.2.1.le (by positivity)) hlp.2.2.1 hB₃ hCη (by positivity)
    (lt_min (mul_pos K.a₁v_pos hB₃) (div_pos hc₂ (by positivity : 0 < 4 * K.B₃))) hT hp hpp
  refine ⟨γ₀, hγ₀, ?_⟩
  intro S ĝ hadm hSM hγ hL hSL κ hκK heMc hM₂ h𝔱 g heM₁ n ℓ P X hnum hold hdep hδ' hR hXΩ hXr V w hw hV htest
  subst hSL hSM
  cases hκK
  subst heMc
  have hS := (κ.minimiserSetting_of_sigma_eq hK rfl hM₂ g).1
  have hn := ℓ.ord_le
  obtain ⟨h1, h2, h3, h4⟩ := H hadm rfl rfl hγ P n hn hold hdep hδ'
  have h1 := h1.trans (min_le_left _ _)
  have h2 := h2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  have hdR : (S.M * S.R n / 2 : ℝ) + 22 * (S.L : ℝ) ^ κ.eMc ≤ S.M * S.R n := by
    have h1 : S.L ^ 2 * S.L ^ κ.eMc ≤ S.M * S.R n := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right S.L_pos (by have := S.eM₂_add_two_le; omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
    have h2 := Nat.mul_le_mul_right (S.L ^ κ.eMc) (Nat.pow_le_pow_left hL 2)
    have h3 : (28 ^ 2 * S.L ^ κ.eMc : ℝ) ≤ S.M * S.R n := by exact_mod_cast h2.trans h1
    have h4 : (0 : ℝ) ≤ (S.L : ℝ) ^ κ.eMc := by positivity
    linarith only [h3, h4]
  refine le_iInf₂ fun U hU ↦ ENNReal.ofReal_le_ofReal ?_
  have key := Label.le_regionAction_of_componentTest_lt_one (by omega) hXΩ hXr hL hS h𝔱 (S.κs_pos.trans_eq hnum.κs_eq.symm) hR hlp (S.ε_pos n hn) (hnum.ε_eq n le_rfl) ((div_le_iff₀ hB₃).2 h1) (by positivity) hac haa (by positivity) hdR
    (by linarith only [h3]) (by linarith only [h2]) hV htest hU
  refine (h4 _ key).trans ?_
  rw [← hnum.g_eq n le_rfl]
  exact mul_regionAction_one_le (fun p hp ↦ (mem_plaquettesIn.1 hp).1) (fun p hp ↦ hw _ ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _))) U

end CoreLean.WilsonLoop

end
