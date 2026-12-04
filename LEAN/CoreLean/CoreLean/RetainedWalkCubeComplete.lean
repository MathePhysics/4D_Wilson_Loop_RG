import CoreLean.RetainedWalkCubeLeibniz
import CoreLean.RetainedWalkCubeLocal
import CoreLean.RetainedWalkSmall
import CoreLean.RetainedWalkCubeProducts

/-! The walk-cube lemma with the constants and hypotheses of the
retained wide Dirichlet setting. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SFBounds SFBox LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

/-- The six walk-cube clauses at a regular field. The collar continuation
agrees with the original field on the inputs of the local operators. -/
def RetainedWalkCubeUniformTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ m_sf : ℕ, 2 ≤ m_sf ∧
  ∃ c_sf δ Ch B₀ : ℝ, 0 < c_sf ∧ 0 < δ ∧ 1 ≤ Ch ∧ 0 ≤ B₀ ∧
    ∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
    ∃ Bβ B'₀ B'β : ℝ, 0 ≤ Bβ ∧ 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
    ∀ S : SeqDom, S.L = L →
    ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
      10 * S.L ^ S.mM < S.L ^ S.mT →
      21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ {e : ℕ} (hme : m_sf + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      21 * S.L ≤ S.L ^ (e - m_sf) →
    ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
      S.IsWide ΩD →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)), IsGField G U₀ →
    ∀ (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cAverage : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ →
      S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ retainedWalkThreshold S.L c_sf cAverage N →
    ∀ q (hqD : (toDomainsDirichlet S hM hR hD).InD q),
      let hq := inD_of_inDdir S hM hR hD hqD
      let D := S.ef ⁻¹' ΩD
      let U : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A μ x) * U₀ μ x
      let W : Config N (SequenceAverages.N0 S) :=
        fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x
      let T := cubeT hM hR hq hme heM
      let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
      RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD ∧
      CubeSmallFieldOperatorAgreement (S := T) hG (T.ef ⁻¹' Ω) U W ∧
      RetainedWalkCubeTheorem hG hM hR hme heM hq hD W c_sf δ Ch β ε B₀ Bβ B'₀ B'β

set_option maxHeartbeats 1800000 in
-- Elaborate the shared uniform witnesses across the local and ambient sequences.
set_option maxRecDepth 4096 in
/-- The walk-cube lemma at the original configuration and its collar
continuation, with the uniform constants from the partition and the
small-field propagator theorem. -/
theorem retained_walk_cube_theorem (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (L : ℕ) : RetainedWalkCubeUniformTheorem hG L := by
  obtain ⟨m_sf, hm, a_sf, δ, B₀, ha, hδ, hB₀, hCube⟩ :=
    retained_cube_small_field_theorem G hG hGc hconn L
  obtain ⟨Ch, hPartition⟩ := PartitionUnity.partition_of_unity_ii
  let L₁ := max (L : ℝ) 1
  let c_sf := min (1 / (32 * L₁)) (a_sf / (18 * L₁^2))
  have hL₁ : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < c_sf := lt_min (by positivity) (by positivity)
  refine ⟨m_sf, hm, c_sf, δ, Ch L, B₀, hc, hδ, (hPartition L).1, hB₀, ?_⟩
  intro β ε hβ hβ₁ hε hε₁
  obtain ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, hCube⟩ := hCube β ε hβ hβ₁ hε hε₁
  refine ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, ?_⟩
  intro S hL hM hR hT hRM e hme heM hSep ΩD hD hWide U₀ hU₀ A α₀ α₁ cAverage
    hα₀ hα₁ hReg hLie hCov hsmall q hqD
  let hq := inD_of_inDdir S hM hR hD hqD
  let c := cubeC hM hR (q := q)
  let W : Config N (SequenceAverages.N0 S) := fun μ x =>
    expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
  have hLc : (1 : ℝ) ≤ L := by exact_mod_cast hL ▸ S.Lpos
  have hcEq : c_sf = min (1 / (32 * (S.L : ℝ))) (a_sf / (18 * (S.L : ℝ)^2)) := by
    dsimp only [c_sf, L₁]
    rw [max_eq_left hLc, hL]
  have hc₁ : c_sf ≤ 1 / (32 * (S.L : ℝ)) := hcEq.trans_le (min_le_left _ _)
  have he : 2 ≤ e := by omega
  have hWalk := retained_walk_small_truncD hM hR hT hRM he hme heM hD hWide G
    U₀ hU₀ A hα₀ hα₁ hc₁ hReg hLie hCov hsmall
  let α := 20 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  let α' := (S.L : ℝ)^2 * α₁
  have hα : 0 ≤ α := by positivity
  have hα' : 0 ≤ α' := by positivity
  have hαsum : α + α' ≤ c_sf := by
    dsimp only [α, α']
    linarith only [hWalk.smallnessLimit, hα, hα']
  have hSmall : SmallOn G S q.1 (tcube S q.1 c 9) W α α' := (hWalk.cubes q hqD).2.1
  have hInner := hSmall.mono (tcube_mono S q.1 c (by decide : 5 ≤ 9))
  obtain ⟨_, B, u, hu, _, hChart, _, hProp, hAgree, _⟩ :=
    hCube S hL hM hR (r := 0) hme heM (by decide) hSep q hq ΩD hWide W α α' hα hα'
      (hαsum.trans_eq hcEq) hInner
  let V : Config N (SequenceAverages.N0 S) := RelativeAverage.oneC.gauge u
  have hPath : RetainedWalkCubePathBounds W V q.1 c c_sf :=
    retained_walk_cube_path_bounds hc.le hc₁ B u hu (fun i x hx hx' =>
      ⟨(hChart i x hx hx').1, (hChart i x hx hx').2.trans (mul_le_mul_of_nonneg_left hαsum (by norm_num))⟩)
  let P := RetainedWalkCubeNeighbourhood (S := S) q.1 c δ (Ch L)
  have hCh := (hPartition L).1
  have hNear (p p' : Bp S) (hp : p.1 ∈ tcube S q.1 c 0)
      (hp' : p'.1 ∈ tcube S q.1 c 0) : P p p' :=
    retained_walk_cube_neighbourhood hM hR (by omega) hq hδ.le (zero_le_one.trans hCh) p p' hp hp'
  have hDiag (p : Bp S) (hp : p.1 ∈ tcube S q.1 c 0) : P p p := hNear p p hp hp
  have hConv := retained_walk_cube_transport hPath hDiag
  have hDiff := retained_walk_cube_first_differences (ΩD := ΩD) hPath hDiag
  have hLeibniz := retained_walk_cube_leibniz hPath
  have hGeo := retained_walk_cube_local_geometry hM hR hme heM hq ΩD
  have hOps := retained_walk_small_truncD_local_operators hG hM hR hm hme heM
    (r := 0) (by decide) hSep hq hWide U₀ A
  refine ⟨hGeo, hOps, ?_⟩
  intro y y' hy hy'
  have hyScale (p : Bp S) (hp : p.1 ∈ tcube S q.1 c 0) :
      sp S.L S.k (S.toDomSeq.sc p.1) ≤ S.L * sp S.L S.k q.1 := by
    simpa only [sp, SequenceAverages.a0, WalkLocal.aB, mul_comm (eta S.L S.k)] using (hDiag p hp).2.2.2.1
  have hLip := ((hPartition L).2 (toScales S hM hR) hL (toDomainsDirichlet S hM hR hD) q).1
  have hProducts := retained_walk_cube_products S hM hR hD q hCh hLip hConv hy'
    (hyScale y hy) (hyScale y' hy')
  exact ⟨hNear y y' hy hy', ⟨α, α', hα, hα', hαsum, hSmall⟩,
    fun z hz => ⟨hGeo.block z hz, hGeo.scale z hz, hGeo.clipped z hz⟩,
    hGeo.distance, B, u, hu, fun i x hx hx' => (hChart i x hx hx').1,
    hProp, hAgree, hConv, hProducts, hLeibniz, hDiff⟩

end

end CoreLean.WalkLocal
