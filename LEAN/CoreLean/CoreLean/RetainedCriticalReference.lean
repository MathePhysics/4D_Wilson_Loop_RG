module

public import CoreLean.RetainedDivergenceFixedLinearising
public import CoreLean.RetainedCriticalConfigurationsAt
public import CoreLean.RetainedLandauGaugeApriori

@[expose] public section

/-! The actual regular torus pair with zero complex perturbation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge
  RetainedVariational WalkBridge SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
/-- The reference current bound in determining-block units. A bond
at the edge of a layer uses its preceding domain, at one spacing loss. -/
theorem retained_critical_reference_current_norm (hG : G.LieInput) (U : Cfg) {α : ℝ}
    (hU : RegularField S hG U α) (hRM : 4 * S.L ≤ S.R * S.L^S.mM) :
    ∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ (S.L : ℝ)^3 * α := by
  intro i x
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hj' : j - 1 ≤ S.k := (Nat.sub_le _ _).trans hj
  have hx : S.ef x ∈ S.Ω j := S.ef_mem_sc x
  have hLoc := current_stencil_in_previous_domain hRM hj hx i i (y := x)
    (Finset.mem_insert_self _ _)
  have hJ := (hU.2 (j - 1) hj').2 i x hLoc.1 hLoc.2.2.1
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have ha : vectorBlockSpacing S x ≤ (S.L : ℝ) * s := by
    have h := S.sp_mono (show j ≤ (j - 1) + 1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [vectorBlockSpacing, j, s, sp, mul_comm] using h
  calc
    _ ≤ ((S.L : ℝ) * s)^3 * (α / s^3) :=
      mul_le_mul (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le ha 3) hJ (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

omit [NeZero N] in
/-- The global second-order regularity in the critical theorem implies
the first-order reference hypothesis on every retained regularity region. -/
theorem retained_critical_first_order_regular (U : Cfg) (α : ℝ) (E : Set Fine)
    (hReg : S.toDomSeq.RegWide G S.mM U α Set.univ true) :
    S.toDomSeq.RegWide G S.mM U α E := by
  intro j hj c s hCube _
  obtain ⟨u, A, hU, hA, hD, _⟩ := hReg j hj c s hCube (fun _ _ => Set.mem_univ _)
  exact ⟨u, A, hU, hA, hD, by simp⟩

/-- A real reference field at zero perturbation supplies S1–S5 using
the same constants as the physical divergence fixed-point theorem. -/
theorem retained_critical_reference_pair_setting (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ) (hcAvg : 0 < cAvg)
    (U : Cfg) (α₀ : ℝ) (hα : 0 ≤ α₀) (hU : RegularField S hG U α₀)
    (hReg : S.toDomSeq.RegWide G S.mM U α₀ Set.univ true)
    (hR : P.size.R_sf ≤ S.R) (hm : P.size.m₁ ≤ S.mM)
    (hSep : max ϱ (max (4 * (S.L : ℝ)^2) (S.toContSeq.r1 (1 / 2) (θ / 2))) ≤
      ((S.R * S.L^S.mM : ℕ) : ℝ)) (hT : 16 ≤ ellT S.L S.mT)
    (hSmall : 30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀ ≤
      retainedRegularSettingCutoff P N cPair cAvg c₆ cS) :
    RetainedPairBackgroundSetting G Ω U 0 P cPair cAvg c₆ cS θ ϱ α₀ 0
      (30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀) := by
  have hGeo : RetainedPairSettingGeometry G Ω U P θ ϱ :=
    ⟨Or.inl rfl, hR, hSep, hT, Or.inl ⟨hm, fun _ _ => Or.inl rfl⟩⟩
  have hRegional : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S Ω) :=
    retained_critical_first_order_regular U α₀ _ hReg
  have hPert : RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) U (0 : Forms) 0 := by
    constructor <;> intros <;> simp [Ad]
  exact (retained_regular_pair_setting hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg Ω U hGeo hU.1 α₀ hα
    hRegional 0 0 le_rfl (fun _ _ _ => (GaugeGroup.lieCSubmodule hG).zero_mem)
    hPert (by rwa [add_zero])).1


/-- The same divergence operators provide H₀, H₁ and the linearising Hπ
with their common uniform coefficient. -/
theorem retained_critical_reference_lift_bounds (hG : G.LieInput) (U : Cfg)
    {δ Bg θ Bd κRef γb CT β γ CQ : ℝ} (hθ : 0 ≤ θ) (hBd : 1 ≤ Bd)
    (hOp : RetainedDivergenceOperatorsAt hG Ω U 0 0 0 (current (aC S) hG U)
      δ Bg θ Bd κRef γb CT 0 β γ CQ) :
    let J := current (aC S) hG U
    RetainedLinearisingHBound Ω U (retainedLinearisingHpi hG Ω U J) Bd (θ / 2) ∧
    ∀ b : retainedLayerBonds S Ω → Mat,
      let nb := Bd * retainedLinearisingLayerNorm Ω (fun _ => 1) b
      landauFieldNorm U (fun _ => 1) (retainedCriticalLiftZero hG U b) ≤ nb ∧
      landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) ≤ nb := by
  intro J
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms))
  have hV : V = U := retained_critical_moved_zero U
  have hJ : landauDivergenceCurrent V 0 0 J = J := by
    funext i x
    simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]
  have hH := (retainedDivergence_linearising_lift_from_operators hG Ω U 0 0 0 J hθ hOp).1
  change RetainedLinearisingHBound Ω V
    (retainedLinearisingHpi hG Ω V (landauDivergenceCurrent V 0 0 J)) (max 1 Bd) (θ / 2) at hH
  rw [hJ, hV, max_eq_right hBd] at hH
  refine ⟨hH, ?_⟩
  intro b nb
  have hB₀ := hOp.2.2.1
  dsimp only at hB₀
  rw [show AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms)) = V from rfl, hJ, hV] at hB₀
  let w : Bp S → ℝ := fun _ => 1
  let M := retainedLinearisingLayerNorm Ω w b
  have hw := retainedLinearisingWeight_one (S := S) 0 (by norm_num)
  have hM : 0 ≤ M := retainedLinearisingLayerNorm_nonneg Ω w (fun _ => zero_le_one) b
  have hBound : RetainedPairLayerBound Ω w (-1) b M := (retainedLinearisingLayerNorm_le Ω w b hM).1 le_rfl
  have h1 := hB₀ (dirichletH1 hG Ω U J) (by simp) w 0 le_rfl (by positivity) hw b M hM hBound
  have h0 := hB₀ (dirichletH0 hG Ω U) (by simp) w 0 le_rfl (by positivity) hw b M hM hBound
  rw [← retainedLayerExtendL_eq] at h0 h1
  exact ⟨(retainedDivergenceFixedResponse_field_le U β (retainedCriticalLiftZero hG U b)).trans h0,
    (retainedDivergenceFixedResponse_field_le U β (retainedCriticalLiftOne hG U b)).trans h1⟩

end

end CoreLean.WalkLocal