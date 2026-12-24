module

public import CoreLean.RetainedVectorCommutatorDivergenceActual
public import CoreLean.RetainedVectorCommutatorFactorsComplete
public import CoreLean.RetainedWalkUnitsFrame

@[expose] public section

/-! The three vector commutator clauses on a regular retained walk cube. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks SFBox LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Uniform witnesses on the regular Dirichlet domains and the physical
cube operators. The exponent-zero bound can use the coefficient chosen
uniformly for all exponents up to the specified upper exponent. -/
def RetainedVectorCommutatorUniformTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (C_Q : ℝ) : Prop :=
  ∃ m_sf : ℕ, 2 ≤ m_sf ∧ ∃ c_sf a_Q δ Ch B₀ : ℝ,
    0 < c_sf ∧ 0 < a_Q ∧ 0 < δ ∧ 1 ≤ Ch ∧ 0 ≤ B₀ ∧
    ∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
      ∃ Bβ B'₀ B'β : ℝ, 0 ≤ Bβ ∧ 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
        21 * S.L ≤ S.R → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ {e : ℕ} (hme : m_sf + 1 ≤ e) (heM : e + 1 ≤ S.mM), 21 * S.L ≤ S.L ^ (e - m_sf) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), S.IsWide ΩD →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)), IsGField G U₀ →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cAverage : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
      S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ min a_Q (retainedWalkThreshold S.L c_sf cAverage N) →
      ∀ (q : (toScales S hM hR).Idx) (hqD : (toDomainsDirichlet S hM hR hD).InD q),
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      let U := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
      RetainedVectorCommutatorTheorem hG hM hR hme heM hD q hqD U Ch
        (252 * (N * Real.sqrt N)) (max C_Q 16) δ β ε B₀ Bβ Bβ B'₀ B'β

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 4096 in
/-- The full vector commutator lemma with the common small-field,
partition and enlarged average-kernel witnesses. -/
theorem retained_vector_commutator_theorem
    (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) (C_Q : ℝ) :
    RetainedVectorCommutatorUniformTheorem hG L C_Q := by
  obtain ⟨m_sf, hm, a_sf, δ, B₀, ha, hδ, hB₀, hCube⟩ := retained_cube_small_field_theorem G hG hGc hconn L
  obtain ⟨Ch, hPart⟩ := PartitionUnity.partition_of_unity_ii
  obtain ⟨aQ, haQ, hRows⟩ := Qat_row_bound_of_wide_regular G hGc hconn L hL
  let c_sf := min (1 / (640 : ℝ)) (min (1 / (32 * (L : ℝ))) (a_sf / (18 * (L : ℝ)^2)))
  let a_Q := min aQ (1 / 32)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hc : 0 < c_sf := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨m_sf, hm, c_sf, a_Q, δ, Ch L, B₀, hc, lt_min haQ (by norm_num), hδ, (hPart L).1, hB₀, ?_⟩
  intro β₀ ε hβ₀ hβ₀₁ hε hε₁
  obtain ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, hCube⟩ := hCube β₀ ε hβ₀ hβ₀₁ hε hε₁
  refine ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, ?_⟩
  intro S hSL hM hR hR₀ hML hTor e hme heM hSep ΩD hD hWide U₀ hU₀ A α₀ α₁ cAverage
    hα₀ hα₁ hReg hLie hA hSmall q hqD β hβ hββ₀ U
  let hq := inD_of_inDdir S hM hR hD hqD
  let c := cubeC hM hR (q := q)
  let h := hWDir S hM hR hD q
  let D := S.ef ⁻¹' ΩD
  have hc₂ : c_sf ≤ min (1 / (32 * (S.L : ℝ))) (a_sf / (18 * (S.L : ℝ)^2)) := by
    rw [hSL]
    exact min_le_right _ _
  have hc₁ : c_sf ≤ 1 / (32 * (S.L : ℝ)) := hc₂.trans (min_le_left _ _)
  have hc₀ : 640 * c_sf ≤ 1 := by
    have H := min_le_left (1 / (640 : ℝ)) (min (1 / (32 * (L : ℝ))) (a_sf / (18 * (L : ℝ)^2)))
    change c_sf ≤ 1 / 640 at H
    linarith only [H]
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR₀
  have he : 2 ≤ e := by omega
  have hmM : 2 ≤ S.mM := by omega
  have hWalk := retained_walk_small_truncD hM hR hTor hRM he hme heM hD hWide G U₀ hU₀ A
    hα₀ hα₁ hc₁ hReg hLie hA (hSmall.trans (min_le_right _ _))
  let a := 20 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  let a' := (S.L : ℝ)^2 * α₁
  have h₀ : 0 ≤ a := by dsimp only [a]; positivity
  have h₁ : 0 ≤ a' := by dsimp only [a']; positivity
  have hS : a + a' ≤ c_sf := by
    dsimp only [a, a']
    linarith only [hWalk.smallnessLimit, h₀, h₁]
  have hInner : SmallOn G S q.1 (tcube S q.1 c 5) U a a' :=
    ((hWalk.cubes q hqD).2.1).mono (tcube_mono S q.1 c (by decide : 5 ≤ 9))
  obtain ⟨_, B, u, hu, _, hChart, _, hProp, hAgree, _⟩ :=
    hCube S hSL hM hR (r := 0) hme heM (by decide) hSep q hq ΩD hWide U a a' h₀ h₁ (hS.trans hc₂) hInner
  let T := cubeT hM hR hq hme heM
  let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
  let V : Config N (SequenceAverages.N0 S) := RelativeAverage.oneC.gauge u
  let W : Config N (SequenceAverages.N0 S) := AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) (AdF1 u B))
  have hFrame := retained_walk_unit_collar_frame hM hR hme heM hq ΩD U B u hu
    (fun i x hx hx' => (hChart i x hx hx').1)
  have hPath : RetainedWalkCubePathBounds U V q.1 c c_sf :=
    retained_walk_cube_path_bounds hc.le hc₁ B u hu fun i x hx hx' =>
      ⟨(hChart i x hx hx').1, (hChart i x hx hx').2.trans (mul_le_mul_of_nonneg_left hS (by norm_num))⟩
  have hCh := (hPart L).1
  have hCh₀ := zero_le_one.trans hCh
  have hNear (y p : Bp S) (hy : y.1 ∈ tcube S q.1 c 0) (hp : p.1 ∈ tcube S q.1 c 0) :
      RetainedWalkCubeNeighbourhood q.1 c δ (Ch L) y p :=
    retained_walk_cube_neighbourhood hM hR (by omega) hq hδ.le hCh₀ y p hy hp
  have hDiag (p : Bp S) (hp : p.1 ∈ tcube S q.1 c 0) := hNear p p hp hp
  have hTransport := retained_walk_cube_transport hPath hDiag
  have hDiff := retained_walk_cube_first_differences (ΩD := ΩD) hPath hDiag
  have hLeib := retained_walk_cube_leibniz hPath
  have hGeo := retained_walk_cube_local_geometry hM hR hme heM hq ΩD
  obtain ⟨hLip, hSecond⟩ := (hPart L).2 (toScales S hM hR) hSL (toDomainsDirichlet S hM hR hD) q
  have hScale (p : Bp S) (hp : p.1 ∈ tcube S q.1 c 0) :
      sp S.L S.k (S.toDomSeq.sc p.1) ≤ S.L * sp S.L S.k q.1 := by
    simpa only [sp, SequenceAverages.a0, WalkLocal.aB, mul_comm (eta S.L S.k)] using (hDiag p hp).2.2.2.1
  have hBlocks (y p : Bp S) (hy : y.1 ∈ tcube S q.1 c 0) (hp : p.1 ∈ tcube S q.1 c 0) :
      RetainedWalkCubeNeighbourhood q.1 c δ (Ch L) y p ∧ RetainedWalkCubeProducts U V q.1 h (Ch L) y p :=
    ⟨hNear y p hy hp, retained_walk_cube_products S hM hR hD q hCh hLip hTransport hp (hScale y hy) (hScale p hp)⟩
  have hWide' := retainedFluctuation_wideDom_of_isWide hWide
  have hQA : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aQ :=
    (hSmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hα₁' : α₁ ≤ 1 / 32 := by
    have H := (hSmall.trans (min_le_left _ _)).trans (min_le_right _ _)
    have Hp : 0 ≤ (S.L : ℝ)^S.mM * α₀ := by positivity
    linarith only [H, Hp]
  have hQ := hRows S hSL hR₀ (hn_of_mM S hmM) hWide' U₀ α₀ hα₀ hU₀ hReg A hLie α₁ hα₁ hA hQA
  have hI := retained_vector_commutator_pointwise_at_field hG hM hR hD hqD hML hmM hWide' U₀ hU₀ A
    hα₁ hα₁' hA h₀ h₁ hS hc₀ hCh₀ (le_max_right C_Q 16) hLip hSecond hInner hQ
  have hII := retained_vector_commutator_divergence_at_field hG hM hR hD hqD hML hmM hWide' U₀ hU₀ A
    hα₁ hα₁' hA h₀ h₁ hS hc₀ hCh₀ (le_max_right C_Q 16) hLip hSecond hInner hQ
  have hPhys : VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β := hProp.bounds.vector
  have hZero : VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ 0 ε B₀ Bβ B'₀ B'β :=
    ⟨hPhys.pointwise, hPhys.sourcePointwise,
      fun y p β hb hb₀ => hPhys.outputHolder y p β hb (hb₀.trans hβ₀),
      fun y p β hb hb₀ => hPhys.sourceHolder y p β hb (hb₀.trans hβ₀), hPhys.blockL2⟩
  have hIII := retained_vector_factor_estimates hG hM hR hme heM hD hqD U V W hδ.le hCh hβ hββ₀
    (hββ₀.trans hβ₀₁.le) hε.le hε₁ hB₀ hBβ hBβ hB'₀ hB'β hGeo hTransport hLeib hDiff
    (retained_vector_cutoff_first_physical hM hR hD q hCh₀ hLip)
    (retained_vector_cutoff_second_physical hM hR hD q hSecond) hBlocks hFrame.1 hFrame.2 hAgree
    hProp.invertible hPhys hZero
  exact ⟨hI, hII, hIII⟩

end

end CoreLean.WalkLocal
