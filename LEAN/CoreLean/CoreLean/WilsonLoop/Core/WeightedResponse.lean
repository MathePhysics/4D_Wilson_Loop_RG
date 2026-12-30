module

public import CoreLean.WilsonLoop.Core.LandauResponse
public import CoreLean.WilsonLoop.Core.RegularFieldLandauOperators
public import CoreLean.RetainedDivergenceOperatorChart
public import CoreLean.RetainedCriticalTorusData
public import CoreLean.RetainedCriticalCurrentContinuation
public import CoreLean.ParamCanonical2
public import CoreLean.ZoneCone
public import CoreLean.LocalUnitsCubeGreen
public import CoreLean.ActionIdentity

/-!
# The response with zero averages at the trivial configuration, with weights

Core (`BALABAN_CORE.tex`), `prop:divergence-operators`(iii) at the pair `(1, 0)`: the operator `P = G(1) - H(1)Q(1)G(1)` is `G̃` at the trivial configuration, and for a source `f` the value of `Pf`, its gradient, and the Hölder norm of its gradient are bounded by `f` in the norms with a weight `w` of a small rate.
The proposition needs a large number `R`; the bounds are those of the sequence with a smaller block size, whose operators are the same.

* `retainedSecondProjectedGreen_oneC_zero`: `G̃(1, 0) = G(1) - H(1)Q(1)G(1)`.
* `exists_weighted_landauResponse`: the bounds with weights.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Set Lattices SequenceAverages SequenceIndex WalkLocal GaugeGroup PairConcrete SequenceOperators SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

/-- **`G̃(1, 0) = G(1) - H(1)Q(1)G(1)`**: the corrections `Δ''` and `Δ'_π` vanish for the current `0`. -/
theorem retainedSecondProjectedGreen_oneC_zero (hG : G.LieInput) (S : SeqDom) (f : Form1 N (SequenceAverages.N0 S)) :
    retainedSecondProjectedGreen hG Set.univ (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) 0 f = landauResponse hG S f := by
  have h : dirichletGc hG Set.univ (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) 0 = dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ := by
    unfold dirichletGc dirichletGcOperator dirichletGpi
    rw [RetainedUnit.dirichletDelta2_zero, RetainedUnit.dirichletDeltaPi_zero hG S _ rfl]
  unfold retainedSecondProjectedGreen
  rw [h]
  rfl

/-- The response does not depend on the block size with which the sequence is regarded. -/
theorem landauResponse_retainedBaseReblock (hG : G.LieInput) (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) :
    landauResponse hG (retainedBaseReblock S m hm hC) = landauResponse hG S := by
  have e₁ : dirichletGpi (retainedBaseReblock S m hm hC) hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ = dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ :=
    congrFun (dirichletGpi_retainedBaseReblock S hm hC hG) _
  have e₂ : dirichletHpi (S := retainedBaseReblock S m hm hC) hG Set.univ RelativeAverage.oneC 0 = dirichletHpi (S := S) hG Set.univ RelativeAverage.oneC 0 :=
    congrFun (congrFun (congrFun (dirichletHpi_retainedBaseReblock S hm hC hG) _) _) _
  exact congrArg₂ (fun (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (H : (LBond S → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)) ↦ F - H ∘ₗ Qseq S (fun _ ↦ True) logM RelativeAverage.oneC ∘ₗ F) e₁ e₂

/-- The numbers of the parameters do not depend on the name of `L`. -/
private theorem parameters_cast {L L' : ℕ} (e : L = L') (P : RetainedPropagatorCorollaryParameters L) :
    (e ▸ P : RetainedPropagatorCorollaryParameters L').size.m_sf = P.size.m_sf ∧ (e ▸ P : RetainedPropagatorCorollaryParameters L').size.R_sf = P.size.R_sf := by
  subst e
  exact ⟨rfl, rfl⟩

/-- The threshold of the walks is not negative. -/
private theorem parameters_cutoff_nonneg {L : ℕ} (P : RetainedPropagatorCorollaryParameters L) (N : ℕ) : 0 ≤ P.cutoff N 1 := by
  have := P.a_sf_pos
  unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
  positivity

omit [NeZero N] in
/-- **The background setting at the trivial pair**: with all sizes zero only the geometry is left. -/
theorem retainedPairBackgroundSetting_oneC (G : GaugeGroup N) (T : SeqDom) (P : RetainedPropagatorCorollaryParameters T.L) {cPair θ ϱ : ℝ} (hcPair : 0 < cPair) (hR : P.size.R_sf ≤ T.R)
    (hRM : max ϱ (max (4 * (T.L : ℝ) ^ 2) (T.toContSeq.r1 (1 / 2) (θ / 2))) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (hT : 16 ≤ ellT T.L T.mT) (hm : P.size.m_sf ≤ T.mM) :
    RetainedPairBackgroundSetting (S := T) G Set.univ RelativeAverage.oneC 0 P cPair 1 1 (retainedVectorSchauderGaugeCutoff N) θ ϱ 0 0 0 := by
  have h0 : (0 : Mat) ∈ G.lieC := lie_subset_lieC G.zero_mem_lie
  have hcS : 0 ≤ retainedVectorSchauderGaugeCutoff N := by
    unfold retainedVectorSchauderGaugeCutoff
    positivity
  have hcut := parameters_cutoff_nonneg P N
  refine ⟨⟨Or.inl rfl, hR, hRM, hT, Or.inr ⟨hm, fun _ ↦ 1, fun _ ↦ G.carrier.one_mem, ?_⟩⟩, fun _ _ ↦ G.carrier.one_mem, RetainedSmallField.regWide_oneC T _ _, le_rfl, ?_, fun j _ μ ν x _ ↦ ?_, le_rfl, fun _ _ _ ↦ h0, regCovFieldOn_zero _ _, le_rfl, hcPair.le, hcPair.le, ?_, ?_, ?_, ?_⟩
  · funext μ x
    simp [Config.gauge, RelativeAverage.oneC]
  · rw [mul_zero]
    linarith only [hcut]
  · rw [plaq_oneC, zero_mul]
    simp [hs, hs2, ntr]
  · rw [mul_zero]
    exact zero_le_one
  · rw [mul_zero]
    exact zero_le_one
  · rw [mul_zero, mul_zero, add_zero]
    positivity
  · rw [retained_critical_supported_moved_zero]
    intro y j hj x hx Qx
    refine ⟨fun _ ↦ 1, 0, fun _ _ ↦ G.carrier.one_mem, fun μ z _ _ ↦ ⟨h0, ?_, ?_⟩, fun μ ν z _ _ _ _ ↦ ?_⟩
    · simp [RelativeAverage.oneC]
    · simpa using hcS
    · simpa using hcS

/-- The bounds of `G̃` for a source without a divergence part, at the trivial pair. -/
private theorem response_le_of_operatorsAt {hG : G.LieInput} {T : SeqDom} {δ Bg θ Bd κ γb CT β CQ : ℝ} (hdiv : RetainedDivergenceOperatorsAt (S := T) hG Set.univ RelativeAverage.oneC 0 0 0 0 δ Bg θ Bd κ γb CT 0 β 0 CQ) (hθ : 0 ≤ θ)
    (w : Bp T → ℝ) (hw : landauWeightOfRate (θ / 2) w) (f : Form1 N (SequenceAverages.N0 T)) :
    landauFieldNorm RelativeAverage.oneC w (landauResponse hG T f) + retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β (landauResponse hG T f) ≤ Bd * landauValueNorm w (-3) f := by
  have h1 := hdiv.2.2.2.1.1 _ (.head _) w (θ / 2) (by positivity) le_rfl hw 0 0 f
  simp only [retained_critical_supported_moved_zero, critical_value_only_current] at h1
  have h2 : ∀ {ι : Type}, landauLocalHolderNorm (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) w β (-2) (0 : ι → Form0 N (SequenceAverages.N0 T)) = 0 := fun {ι} ↦ by
    have h3 := landauLocalHolderNorm_smul (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) w β (-2) 0 (0 : ι → Form0 N (SequenceAverages.N0 T))
    rwa [smul_zero, norm_zero, zero_mul] at h3
  have hN : retainedDivergenceOperatorSourceNorm (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) w β 0 0 f = landauValueNorm w (-3) f := by
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h2 h2) rfl).trans ?_
    rw [zero_add, zero_add]
  rwa [hN, retainedSecondProjectedGreen_oneC_zero] at h1

/-- **The response with zero averages, with weights** (Core `prop:divergence-operators`(iii) at `(1, 0)`): there are a block size `L^m` and a rate `θ`, which depend on `L` and `G` only, and a number `C`, which depends on `β` too, such that on every sequence with a large block size, regarded with the block size `L^m`, `‖Pf‖ + [∇Pf]_β ≤ C‖f‖` in the norms with a weight of a rate of at most `θ`. -/
theorem exists_weighted_landauResponse [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ (m Mc : ℕ) (θ : ℝ), 0 < θ ∧ ∀ {β : ℝ}, 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → ∃ hm : m ≤ S.mM,
      ∀ w : Bp (retainedBaseReblock S m hm (retained_base_cells hm)) → ℝ, landauWeightOfRate θ w → ∀ f : Form1 N (SequenceAverages.N0 S),
        landauFieldNorm (S := retainedBaseReblock S m hm (retained_base_cells hm)) RelativeAverage.oneC w (landauResponse hG S f) +
          retainedDivergenceOperatorGradientNorm (S := retainedBaseReblock S m hm (retained_base_cells hm)) RelativeAverage.oneC w β (landauResponse hG S f) ≤
            C * landauValueNorm (S := retainedBaseReblock S m hm (retained_base_cells hm)) w (-3) f := by
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨0, 0, 1, one_pos, fun _ _ ↦ ⟨1, one_pos, fun S hS ↦ absurd ⟨S, hS⟩ hL⟩⟩
  obtain ⟨R₀, rfl⟩ := hL
  obtain ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT, hcPair, hθ, hrate, -, -, -, -, -, h⟩ :=
    retained_divergence_operators G G.isClosed_mats hG G.isConnected_carrier R₀ (cAvg := 1) (c₆ := 1) one_pos (le_refl (retainedVectorSchauderGaugeCutoff N))
  have hm0 : 0 < R₀.L := R₀.Lpos
  refine ⟨P.size.m_sf, 8 + R₀.L ^ P.size.m_sf + R₀.L ^ P.size.m_sf * P.size.R_sf + ⌈max ϱ (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (θ / 2)))⌉₊, θ / 2, half_pos hθ, fun {β} hβ hβ1 ↦ ?_⟩
  obtain ⟨cDiv, Bd, hcDiv, -, hBd, h⟩ := h β hβ hβ1
  refine ⟨Bd, hBd, fun S hS hM ↦ ?_⟩
  rw [hS] at hM
  have hm : P.size.m_sf ≤ S.mM := by
    by_contra! hlt
    have h1 := Nat.pow_le_pow_right hm0 hlt.le
    omega
  refine ⟨hm, fun w hw f ↦ ?_⟩
  have hTRM : (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)).R * (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)).L ^ (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)).mM = S.R * R₀.L ^ S.mM := by
    rw [retainedBaseReblock_R_mul_pow_mM, hS]
  have hLe : R₀.L ^ S.mM ≤ S.R * R₀.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  obtain ⟨hc1, hc2⟩ := parameters_cast hS.symm P
  have hset := retainedPairBackgroundSetting_oneC (N := N) (θ := θ) (ϱ := ϱ) G (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)) (hS.symm ▸ P) hcPair ?_ ?_ ?_ ?_
  · have hdiv := h (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)) hS Set.univ RelativeAverage.oneC 0 0 0 0 0 0 0 0 le_rfl hcDiv.le hset
      (Or.inr ⟨hc1.le, fun _ ↦ 1, fun _ ↦ G.carrier.one_mem, by funext μ x; simp [Config.gauge, RelativeAverage.oneC]⟩) (zero_divergence_witness hG _ _ β)
    have h1 := response_le_of_operatorsAt hdiv hθ.le w hw f
    rw [landauResponse_retainedBaseReblock] at h1
    exact h1
  · rw [hc2, retainedBaseReblock_R, hS]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ S.one_le_R)
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hm0 P.size.m_sf)
    rw [← pow_add, Nat.add_sub_cancel' hm]
    omega
  · rw [hTRM, r1_congr (S := retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)) (S' := R₀) hS, show (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)).L = R₀.L from hS]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈max ϱ (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (θ / 2)))⌉₊ ≤ S.R * R₀.L ^ S.mM)
  · have h1 : R₀.L ^ S.mM ≤ R₀.L ^ S.mT := Nat.pow_le_pow_right hm0 S.mM_le
    have h2 : (16 : ℝ) ≤ 2 * (R₀.L : ℝ) ^ S.mT := by exact_mod_cast (by omega : 16 ≤ 2 * R₀.L ^ S.mT)
    refine h2.trans_eq ?_
    unfold ellT
    rw [show (retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)).L = R₀.L from hS]
    rfl
  · exact hc1.le

end CoreLean.WilsonLoop

end
