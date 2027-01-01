module

public import CoreLean.RemGaugeTermGauge
public import CoreLean.RetainedBackgroundConstraintTransport
public import CoreLean.RetainedVariationalDataCovariance
public import CoreLean.SFCovariance

/-!
# The constraint field of transformed data

Core, `eq:constraint-field`, `lem:problem-covariance`: if two maps of data are transformed by a
function `u` on the fine sites, then their constraint field is transformed by `Ad_u` at the first end
of each bond.  The transports of the lower layer are group means, so that this needs the chart of the
mean; for data close to regular data with values in `G` it holds for complex `u` with
`‖Ad_{u(x)}‖ ≤ 3`.

## Main statements

* `CoreLean.RetainedVariational.exists_constraintField_gauge`: the covariance of the constraint field.

## References

* Core `eq:constraint-field`, `lem:problem-covariance`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal MultiscaleAverages
  RelativeAverage BlockHolonomies BlockPaths RetainedInteriorStraddling LatticeKappa
  RetainedCloseTransports LatticePaths AxialReference
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The exponential of the mean logarithm of conjugated factors. -/
private theorem expMeanLog_conjugate (S : SeqDom) (g : (Mat)ˣ) (T : Pts (hS S) → (Mat)ˣ) :
    expMeanLog S (fun q ↦ g * T q * g⁻¹) = g * expMeanLog S T * g⁻¹ := by
  have e (q : Pts (hS S)) : LogM ((g * T q * g⁻¹ : (Mat)ˣ) : Mat) = Ad g (LogM (T q : Mat)) :=
    CoreLean.LogM_Ad g (T q : Mat)
  unfold expMeanLog
  rw [Finset.sum_congr rfl (fun q _ ↦ e q), ← Ad_sum, ← Ad_smul, expU_Ad]

/-- **The transports of transformed data in the block of an end of a bond** (Core,
`eq:constraint-field`): for an end `p ∉ Ω_{n+1}` of a bond of the scale `n + 1`, the mean transports of
the layer `n` in the block of `p` are transformed by `u` at their ends. -/
private theorem exists_trans_gauge (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Mat)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ B : LBond S → Mat, ‖B‖ ≤ r →
      ∀ u : Site (SequenceAverages.N0 S) → (Mat)ˣ, (∀ x X, ‖Ad (u x) X‖ ≤ 3 * ‖X‖) →
      ∀ (c : LBond S) (n : ℕ), c.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT),
        (p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) → p ∉ S.Ω (n + 1) →
      ∀ x : Pts (hS S),
        trans (layerConfig S (gaugeLayerData S (retainedBackgroundMovedData V₀ B) u) n)
            (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x =
          u (SFCov.ups (hS S) S.mT S.k n (up (hS S) S.mT S.k n (crd S (n + 1) p))) *
            trans (layerConfig S (retainedBackgroundMovedData V₀ B) n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
            (u (SFCov.ups (hS S) S.mT S.k n
              (ofs (up (hS S) S.mT S.k n (crd S (n + 1) p)) (offP (hS S) x))))⁻¹ := by
  have hℓ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨(1 / 131072) / (6 * (L : ℝ) ^ 2 * Real.sqrt N), (1 / 4096) / (2 ^ 9 * (L : ℝ)),
    by positivity, by positivity, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε₀ hData hV₀ B hB u hu c n hc p hp hOut x
  have hn : n < S.k := by
    have hj : c.scale ≤ S.k := c.property.1
    omega
  have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by
    have := RetainedInteriorAveragesStep.level_size S hn; omega
  have hCoeff : ((2 * hS S + 1 : ℕ) : ℝ) = L := by rw [← L_eq S, hSL]
  have hh : ((hS S : ℕ) : ℝ) ≤ L := by
    have he := (L_eq S).symm.trans hSL
    exact_mod_cast (show hS S ≤ L by omega)
  obtain ⟨z, hz⟩ : ∃ z, z = up (hS S) S.mT S.k n (crd S (n + 1) p) := ⟨_, rfl⟩
  rw [← hz]
  have hLocal : ∀ x ∈ block z (hS S), levelPoint S n x ∈ S.Γ n ∩ W := by
    rw [hz]; exact background_exterior_block_layer_on S hRM W hW c n hc p hp hOut
  -- the plaquettes of the data
  have hβ₀ : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * ε) ≤ 1 / 131072 := by
    have h := (le_div_iff₀ (by positivity : 0 < 6 * (L : ℝ) ^ 2 * Real.sqrt N)).1 hε₀
    have h₁ : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * ε) ≤ 6 * (L : ℝ) ^ 2 * (Real.sqrt N * ε) := by
      gcongr
    linarith only [h, h₁]
  have hB₀ : (2 : ℝ) ^ 9 * ((2 * hS S + 1 : ℕ) : ℝ) * ‖B‖ ≤ 1 / 4096 := by
    rw [hCoeff, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 9 * (L : ℝ))).1 hB
  have hP : PlaqBound (layerConfig S V₀ n) (block z (hS S)) (Real.sqrt N * ε) := by
    intro i k y _ hP
    have hP' := critical_regular_layer_data_plaquette_on S V₀ n hε hData hn.le hLocal i k y hP
    exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hP' hN.le)
  -- the data of the row are a move of the given data
  classical
  obtain ⟨A, hA⟩ : ∃ A : Form1 N (nn (hS S) S.mT S.k n), A = fun i x ↦
      if h : IsLayerBond S (n, levelPoint S n x, i) then B ⟨_, h⟩ else 0 := ⟨_, rfl⟩
  have hmove : layerConfig S (retainedBackgroundMovedData V₀ B) n =
      AverageHolo.moveC (layerConfig S V₀ n) A := by
    funext i x
    by_cases h : IsLayerBond S (n, levelPoint S n x, i)
    · simp only [layerConfig, dite_eq_left h, hA, AverageHolo.moveC, retainedBackgroundMovedData]
    · simp only [layerConfig, dite_eq_right h, hA, AverageHolo.moveC, smul_zero, expU_zero, mul_one]
  have hgroup : IsGField G (layerConfig S V₀ n) := by
    intro i x
    by_cases h : IsLayerBond S (n, levelPoint S n x, i)
    · simp only [layerConfig, dite_eq_left h]; exact hV₀ ⟨_, h⟩
    · simp only [layerConfig, dite_eq_right h]; exact G.carrier.one_mem
  have hAn (i : Fin 4) (x : Site (nn (hS S) S.mT S.k n)) : ‖A i x‖ ≤ ‖B‖ := by
    by_cases h : IsLayerBond S (n, levelPoint S n x, i)
    · simp only [hA, dite_eq_left h]; exact norm_le_pi_norm B _
    · simp only [hA, dite_eq_right h, norm_zero]; exact norm_nonneg B
  have hexp := (RetainedMovedMeanTransport.retained_moved_mean_transport_with_slack G
    (layerConfig S V₀ n) hgroup z (hS S) hSize A (mul_nonneg hN.le hε) (norm_nonneg B) hβ₀ hB₀ hP
    (fun i y _ _ ↦ hAn i y) x).2.2
  rw [← hmove] at hexp
  -- the transformed data on the bonds of the block
  have hlayer (i : Fin 4) (y : Site (nn (hS S) S.mT S.k n)) (hy : Bm z (hS S) y)
      (hy' : Bm z (hS S) (y + unit _ i)) :
      layerConfig S (gaugeLayerData S (retainedBackgroundMovedData V₀ B) u) n i y =
        ((layerConfig S (retainedBackgroundMovedData V₀ B) n).gauge
          (u ∘ SFCov.ups (hS S) S.mT S.k n)) i y := by
    have hmem (q : Site (nn (hS S) S.mT S.k n)) (hq : Bm z (hS S) q) : q ∈ block z (hS S) :=
      ⟨rep z (hS S) q, hq, (StraightExtension.ofs_rep _ _ _).symm⟩
    have h₁ := (hLocal y (hmem y hy)).1
    have h₂ := (hLocal _ (hmem _ hy')).1
    refine layerConfig_gauge_at_bond S _ u i y ?_
    unfold SequenceIndex.IsLayerBond
    rw [← levelPoint_step S hn.le]
    exact ⟨hn.le, h₁.1.2, Or.inl h₁.1.1, h₁.2, h₂.2⟩
  rw [RelativeAverage.trans_local hSize hlayer x]
  exact RelativeAverage.trans_gauge' _ (u ∘ SFCov.ups (hS S) S.mT S.k n) z (hS S) x
    (by norm_num : (0 : ℝ) ≤ 3) (hu _) (fun i ↦ (norm_le_pi_norm _ i).trans hexp) (by norm_num)
    (by norm_num)

/-- **The covariance of the constraint field** (Core, `eq:constraint-field`, `lem:problem-covariance`):
for data close to regular data with values in `G`, and a complex transformation `u` with
`‖Ad_{u(x)}‖ ≤ 3`, the constraint field of the transformed data is `Ad_u` of the constraint field. -/
theorem exists_constraintField_gauge (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Mat)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ B₁ B₂ : LBond S → Mat, ‖B₁‖ ≤ r → ‖B₂‖ ≤ r →
      ∀ u : Site (SequenceAverages.N0 S) → (Mat)ˣ, (∀ x X, ‖Ad (u x) X‖ ≤ 3 * ‖X‖) →
        constraintField S .mean (gaugeLayerData S (retainedBackgroundMovedData V₀ B₁) u)
            (gaugeLayerData S (retainedBackgroundMovedData V₀ B₂) u) =
          fun c ↦ Ad (SFCov.uC S u c) (constraintField S .mean (retainedBackgroundMovedData V₀ B₁)
            (retainedBackgroundMovedData V₀ B₂) c) := by
  obtain ⟨ε₀, r, hε₀, hr, htrans⟩ := exists_trans_gauge G hL
  refine ⟨ε₀, r, hε₀, hr, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B₁ B₂ hB₁ hB₂ u hu
  funext c
  -- the value of `u` at an end of the bond
  have hend (p : Tor (ellT S.L S.mT)) (j : ℕ) (hj : j ≤ S.k) (hp : p ∈ S.TL j) :
      SFCov.ups (hS S) S.mT S.k j (crd S j p) = crd S 0 p := by
    rw [fineAtLevel S hj, levelPoint_crd S hj hp]
  have hc₁ : c.val.2.1 ∈ S.TL c.scale := c.property.2.1
  have hfactor (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) (hpT : p ∈ S.TL c.scale) :
      constraintFactor S .mean (gaugeLayerData S (retainedBackgroundMovedData V₀ B₁) u)
          (gaugeLayerData S (retainedBackgroundMovedData V₀ B₂) u) c.scale p =
        u (crd S 0 p) * constraintFactor S .mean (retainedBackgroundMovedData V₀ B₁)
          (retainedBackgroundMovedData V₀ B₂) c.scale p * (u (crd S 0 p))⁻¹ := by
    obtain ⟨j, hj⟩ : ∃ j, j = c.scale := ⟨_, rfl⟩
    have hjk : c.scale ≤ S.k := c.property.1
    rw [← hj] at hpT hjk ⊢
    rcases j with _ | n
    · simp only [constraintFactor, mul_one, mul_inv_cancel]
    by_cases hin : p ∈ S.Ω (n + 1)
    · simp only [constraintFactor, ite_eq_left hin, mul_one, mul_inv_cancel]
    · have h₁ := htrans S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B₁ hB₁ u hu c n hj.symm p hp hin
      have h₂ := htrans S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B₂ hB₂ u hu c n hj.symm p hp hin
      have h₃ : SFCov.ups (hS S) S.mT S.k n (up (hS S) S.mT S.k n (crd S (n + 1) p)) = crd S 0 p :=
        hend p (n + 1) hjk hpT
      simp only [constraintFactor, ite_eq_right hin, blockTransport]
      rw [← expMeanLog_conjugate]
      refine congrArg (expMeanLog S) (funext fun x ↦ ?_)
      rw [h₁ x, h₂ x, h₃]
      group
  have hc₂ : S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.TL c.scale :=
    S.bend_mem hc₁ c.val.2.2
  have huC : SFCov.uC S u c = u (crd S 0 c.val.2.1) := congrArg u (hend _ _ c.property.1 hc₁)
  rw [huC]
  simp only [constraintField]
  rw [hfactor _ (Or.inl rfl) hc₁, hfactor _ (Or.inr rfl) hc₂, Ad_smul, ← CoreLean.LogM_Ad]
  refine congrArg (fun X : Mat ↦ (Complex.I * (c.ac : ℂ))⁻¹ • LogM X) ?_
  have hunits : ∀ a b m₁ m₂ v₁ v₂ : (Mat)ˣ,
      (a * m₁ * a⁻¹)⁻¹ * (a * v₁ * b⁻¹) * (b * m₂ * b⁻¹) * (a * v₂ * b⁻¹)⁻¹ =
        a * (m₁⁻¹ * v₁ * m₂ * v₂⁻¹) * a⁻¹ := fun a b m₁ m₂ v₁ v₂ ↦ by group
  exact congrArg Units.val (hunits _ _ _ _ _ _)

end CoreLean.RetainedVariational
