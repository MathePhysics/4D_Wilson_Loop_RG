import CoreLean.WalkScalarRemainderNorm
import CoreLean.WalkCubeOps
import CoreLean.WalkConstants
import CoreLean.WalkSmallThm

/-! The small-field frame on a cube clipped by a wide Dirichlet domain. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse Set
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2800000 in
-- The separation estimate compares the local scale with the global predecessor layer.
/-- The first positive domain of a local walk sequence lies in the first
positive domain of the given sequence. -/
theorem cube_first_layer_subset {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    (he : 2 ≤ e) : (cubeT hM hR hq hme heM).Ω 1 ⊆ S.Ω 1 := by
  let D := cubeLoc hM hR hme heM (r := 0) hq
  intro z hz
  have hz₀ : z ∈ D.Ωl 1 := hz
  have hzT := D.Ωl_subset_tgt one_ne_zero hz₀
  have hj : D.j = (q.1 : ℕ) := rfl
  by_cases hj₀ : D.j = 0
  · have heq : D.j + 1 = 1 := by omega
    rw [← heq, D.tgt_succ, heq] at hzT
    exact hzT.2
  by_cases hj₁ : D.j = 1
  · rw [← hj₁, D.tgt_eq, hj₁] at hzT
    exact hzT.2
  let j : ℕ := q.1
  have hj₂ : 2 ≤ j := by change 2 ≤ (q.1 : ℕ); omega
  have hd := rho_zero_ge hM hR hme heM hq he hz₀
  have hr := rho_zero_add_le hM hR hme heM (r := 0) hq
  have hη := eta_pos (k := S.k) S.Lpos
  have hc : dist z (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S j := by
    have hs := sM_pos (S := S) q.1
    norm_num at hr
    have hLa : 0 ≤ (S.L : ℝ) * eta S.L S.k := by positivity
    change dist z (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S (q.1 : ℕ)
    nlinarith only [hd, hr, hη, hLa, hs]
  have hz' : z ∈ S.Ω (j - 1) :=
    near_mem_prev hR (isWalkCube_of_InD hM hR hq) (by omega) hc
  exact S.Ω_anti (show 1 ≤ j - 1 by omega) hz'

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2400000 in
/-- The local real gauge and the regular complex field on a clipped cube. -/
theorem clipped_cube_data_of_agree (G : GaugeGroup N) (hG : G.LieInput)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (he : 2 ≤ e)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x)
    {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα : α₀ + α₁ ≤ 1 / 32)
    (hsmall : SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    WideDom T D ∧ ∃ (B : Form1 N (SequenceAverages.N0 S))
      (u : Site (SequenceAverages.N0 S) → Matˣ),
      (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      RegFieldOn T D B (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) ∧
      (∀ μ x, x ∈ nearD T D → U μ x = (cfgX B).gauge u μ x) := by
  classical
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let D : Set (Site (SequenceAverages.N0 S)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let C := cubeDir (S := S) hM hR hme heM (r := 0) hq'
  have hD_eq : D = (S.ef ⁻¹' ΩD) ∩ C := by simp only [D, C, scalarCubeDir, dite_eq_left hq]
  have hW : WideDom T D := by
    intro x y hy hxy
    rw [hD_eq]
    exact ⟨hwide x y (cube_first_layer_subset hM hR hme heM hq' he hy) hxy,
      cubeDir_wide hM hR hme heM (r := 0) hq' he x y hy hxy⟩
  have hnear (x : Site (SequenceAverages.N0 S)) (hx : x ∈ nearD T D) : x ∈ nearD T C := by
    rw [hD_eq] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy.2, hxy⟩
  have hnear_global (x : Site (SequenceAverages.N0 S)) (hx : x ∈ nearD T D) :
      x ∈ nearD S (S.ef ⁻¹' ΩD) := by
    rw [hD_eq] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy.1, hxy⟩
  obtain ⟨B, u, huG, hBc, hUe, hval, hdiff⟩ := small_field_B G hG hα₀ hα₁ hα hsmall
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  have hregC : RegFieldOn T C B α :=
    regB hM hR hme heM (r := 0) hq' (add_nonneg hα₀ hα₁) hval hdiff
  have hregD : RegFieldOn T D B α :=
    ⟨fun i x μ hx h₀ h₁ => hregC.hA i x μ (hnear x hx) h₀ h₁,
      fun i x μ ν hx hx' h₀ h₁ => hregC.hdA i x μ ν (hnear x hx) (hnear _ hx') h₀ h₁⟩
  have hU (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ nearD T D) :
      U μ x = (cfgX B).gauge u μ x := by
    rw [hUV μ x (hnear_global x hx)]
    apply hUe
    · exact near_mem_tcube hM hR hme heM (r := 0) hq' (hnear x hx) (by rw [dinf_self'' S]; omega)
    · exact near_mem_tcube hM hR hme heM (r := 0) hq' (hnear x hx)
        ((dinf_add_unit x μ).trans (by omega))
  exact ⟨hW, B, u, huG, hBc, hregD, hU⟩

set_option maxHeartbeats 3600000 in
-- The clip is wide for the local sequence, and the frame is restricted to it.
/-- The clipped scalar frame and its gauge agreement on the bonds
starting near the retained domain. -/
theorem clipped_scalar_frame_and_bonds (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q)) ∧
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              ∃ F : ClippedScalarFrame T D U (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) (dsf0 S),
                ∀ μ x, x ∈ nearD T D →
                  U μ x = (cfgX (truncD T D F.field)).gauge F.gauge μ x := by
  classical
  obtain ⟨m₀, hm₀, a, _, _, ha, hF⟩ := fine_ops_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let D : Set (Site (SequenceAverages.N0 S)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  obtain ⟨hW, B, u, huG, hBc, hregD, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  obtain ⟨_, hK, hGp, H, hDl, hDg⟩ := hF T hSL hm hRe B α D hW hregD (by dsimp [α]; positivity)
    ha' hBc u huG U hU
  constructor
  · rw [scalarCubeOp, dite_eq_left hq]
    change IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U)))
    exact hK
  · let F : ClippedScalarFrame T D U α (dsf0 S) :=
      ⟨B, u, fun x => G.unitary _ (huG x), _, H, hGp, hDl, hDg⟩
    refine ⟨F, fun μ x hx => ?_⟩
    change U μ x = (cfgX (truncD T D B)).gauge u μ x
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    let y : Site (SequenceAverages.N0 S) := x
    exact congrArg (fun A : Mat => u y * expU (Complex.I • A) *
      (u (y + unit (SequenceAverages.N0 S) μ))⁻¹) ht.symm

set_option maxHeartbeats 3600000 in
-- The clip is wide for the local sequence, and the frame is restricted to it.
/-- The frame and the local inverse on a clipped cube follow from the same
smallness on the enlarged cube as in the torus calculation. -/
theorem clipped_scalar_frame_of_agree (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q)) ∧
              Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (scalarCubeDir (S := S) hM hR hme heM hD q) U
                (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) (dsf0 S)) := by
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  obtain ⟨hK, F, _⟩ := hF S hSL hM hR hme heM he hm hRe hD hwide
    U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  exact ⟨hK, ⟨F⟩⟩

/-- The clipped scalar frame from smallness of the configuration itself. -/
theorem clipped_scalar_frame_of_small_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) U α₀ α₁ →
              IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q)) ∧
              Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (scalarCubeDir (S := S) hM hR hme heM hD q) U
                (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) (dsf0 S)) := by
  obtain ⟨m₀, hm₀, a, ha, hframe⟩ := clipped_scalar_frame_of_agree G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U
  exact hframe S hSL hM hR hme heM he hm hRe hD hwide U U (fun _ _ _ => rfl)

set_option maxHeartbeats 3600000 in
-- The uniform threshold is passed to the clipped cube remainder on the fine operator space.
/-- A large enough block size makes the concrete Dirichlet scalar remainder
strictly contractive, once the configuration is small on the enlarged
walk cubes. The local clipped inverses exist, and the global compressed
inverse is given by the convergent Neumann series. -/
theorem scalar_dirichlet_remainder_of_agree (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 3 ≤ S.mM → m_w ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            (∀ q : (WalkBridge.toScales S hM hR).Idx, (toDomainsDirichlet S hM hR hD).InD q →
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁) →
            let Form := Site (SequenceAverages.N0 S) → Mat
            let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
            let Δ := DeltaS S.toDomSeq U (Wf S U)
            let H := hCDir (N := N) S hM hR hD
            let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
              (scalarCubeOp hM hR hme heM hD U q)
            let R := (P * WalksG.Rp Δ H Gq) * P
            (∀ q, (toDomainsDirichlet S hM hR hD).InD q →
              IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q))) ∧
              ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧
              IsUnit (ckern P Δ) ∧ (cinv P Δ =
                WalksG.G0 H Gq *
                  ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Form →L[ℂ] Form) :
                    Module.End ℂ Form)) ∧ ScalarWalkBlockKernels hM hR hme heM hD U B := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 3, le_rfl, 1, 0, one_pos, le_rfl, fun S hSL => (hex ⟨S, hSL⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨m₀, hm₀, a, ha, hframe⟩ := clipped_scalar_frame_of_agree G hGc hG hconn L hL
  obtain ⟨C1, hC10, hC1⟩ := prof_lip
  obtain ⟨C2, hC20, hC2⟩ := prof_second
  obtain ⟨m_w, hw⟩ := exists_mw (N := N) L hL a C1 C2
  let B := max 0 (Cw S₀ N (dsf0 S₀) a C1 C2)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨m₀, m_w, hm₀, a, B, ha, hB, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe hm₃ hmw ΩD hD hwide hsum U V hUV α₀ α₁ hα₀ hα₁ hα ha' hsmall
  have hclipped (q : (WalkBridge.toScales S hM hR).Idx)
      (hq : (toDomainsDirichlet S hM hR hD).InD q) :=
    hframe S hSL hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq (hsmall q hq)
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (hsum_inst S hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hCw := Cw_mono (N := N) S ha' C1 C2 hC20
  have hthreshold : 48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) C1 C2 /
      (S.L : ℝ) ^ S.mM) * (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1 := by
    refine lt_of_le_of_lt ?_ (hw S hSL hmw)
    gcongr
  have hnorm := scalar_remainder_cubes_norm_lt_one hM hR hme heM hD U hm₃ hC10 hC1 hC20 hC2 hsum
    (fun q hq => (hclipped q hq).2) hthreshold
  have hK (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :=
    (hclipped q hq).1
  obtain ⟨hUnit, hSeries⟩ := scalar_series_cubes hM hR hme heM hD U hK hnorm
  have hEq : Cw S N (dsf0 S) a C1 C2 = Cw S₀ N (dsf0 S₀) a C1 C2 := by
    have hL' := hSL.trans hS₀.symm
    have hCL (T : SeqDom) : T.toContSeq.L = T.L := rfl
    simp only [Cw, Cg, Cd, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1,
      hCL, dsf0_congr hL', hL']
  rw [hEq] at hCw
  exact ⟨hK, hnorm, hUnit, hSeries,
    scalar_factor_and_remainder_block hM hR hme heM hD U hm₃ hC10 hC1 hC20 hC2
      (fun q hq => (hclipped q hq).2) hB (hCw.trans (le_max_right _ _))⟩

/-- The scalar remainder estimate and series from smallness on the enlarged cubes. -/
theorem scalar_dirichlet_remainder_of_small_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 3 ≤ S.mM → m_w ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            (∀ q : (WalkBridge.toScales S hM hR).Idx, (toDomainsDirichlet S hM hR hD).InD q →
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) U α₀ α₁) →
            let Form := Site (SequenceAverages.N0 S) → Mat
            let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
            let Δ := DeltaS S.toDomSeq U (Wf S U)
            let H := hCDir (N := N) S hM hR hD
            let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
              (scalarCubeOp hM hR hme heM hD U q)
            let R := (P * WalksG.Rp Δ H Gq) * P
            (∀ q, (toDomainsDirichlet S hM hR hD).InD q →
              IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q))) ∧
              ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧
              IsUnit (ckern P Δ) ∧ (cinv P Δ =
                WalksG.G0 H Gq *
                  ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Form →L[ℂ] Form) :
                    Module.End ℂ Form)) ∧ ScalarWalkBlockKernels hM hR hme heM hD U B := by
  obtain ⟨m₀, m_w, hm₀, a, B, ha, hB, hwalk⟩ :=
    scalar_dirichlet_remainder_of_agree G hGc hG hconn L hL
  refine ⟨m₀, m_w, hm₀, a, B, ha, hB, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe hm₃ hmw ΩD hD hwide hsum U
  exact hwalk S hSL hM hR hme heM he hm hRe hm₃ hmw hD hwide hsum U U (fun _ _ _ => rfl)

set_option maxHeartbeats 2400000 in
/-- The scalar series on a wide Dirichlet domain with wide-class
regularity on a region containing the lifted walk boxes. -/
theorem scalar_dirichlet_series_of_wide_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a_w B : ℝ, 0 < a_w ∧ 0 ≤ B ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        S.L = L → m_w ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
        m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ {R : Set (Site (SequenceAverages.N0 S))},
          (∀ q : (WalkBridge.toScales S hM hR).Idx, (toDomainsDirichlet S hM hR hD).InD q →
            ∀ z ∈ Blocks.Box (cubeC0 hM hR q) (20 * S.L ^ S.mM * S.L ^ (q.1 : ℕ)), Blocks.proj z ∈ R) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ R →
            ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) →
            ∀ α₁ : ℝ, 0 ≤ α₁ →
            (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
              (S.L : ℝ) ^ i * ‖A μ x‖ ≤ α₁) →
            (∀ i μ ν x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
              S.ef (x + unit _ ν) ∈ S.Ω i → S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
              ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ α₁) →
            ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              let Form := Site (SequenceAverages.N0 S) → Mat
              let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
              let Δ := DeltaS S.toDomSeq U (Wf S U)
              let H := hCDir (N := N) S hM hR hD
              let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q)
              let R := (P * WalksG.Rp Δ H Gq) * P
              ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧
                IsUnit (ckern P Δ) ∧ (cinv P Δ =
                  WalksG.G0 H Gq *
                    ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Form →L[ℂ] Form) :
                      Module.End ℂ Form)) ∧ ScalarWalkBlockKernels hM hR hme heM hD U B := by
  obtain ⟨m₀, m_w, hm₀, a, B, ha, hB, hwalk⟩ :=
    scalar_dirichlet_remainder_of_agree G hGc hG hconn L hL
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  let r := max 1 ((16 * Real.log L + 4) / ((7 / 16) * (1 / (128 * (L : ℝ)))))
  obtain ⟨m_s, hm_s⟩ := pow_unbounded_of_one_lt r hL₁
  let C : ℝ := 20 * (L : ℝ) ^ 3
  have hC : 0 < C := by dsimp [C]; positivity
  let a_w := min ((1 / 32) / C) (a / (18 * (L : ℝ) ^ 2 * C))
  have ha_w : 0 < a_w := lt_min (by positivity) (by positivity)
  refine ⟨m₀, max 3 (max m_w m_s), hm₀, a_w, B, ha_w, hB, ?_⟩
  intro S hM hR e m' hme heM hSL hm hTor he hm' hRe hRM ΩD hD hwide R hregion
    U₀ α₀ hα₀ hreg A hAc α₁ hα₁ hv hd U hU hsmall
  have hm₃ := (le_max_left 3 _).trans hm
  have hms := (le_max_right m_w m_s).trans ((le_max_right 3 _).trans hm)
  have hmw := (le_max_left m_w m_s).trans ((le_max_right 3 _).trans hm)
  have hsum : S.toContSeq.r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR' : (1 : ℝ) ≤ S.R := by exact_mod_cast (show 1 ≤ S.R by have := S.Lpos; omega)
    unfold Summation.ContSeq.r1 dsf0
    change max 1 ((16 * Real.log S.L + 4) / ((7 / 16) * (1 / (128 * (S.L : ℝ))))) ≤ _
    rw [hSL]
    change r ≤ ((S.R * L ^ S.mM : ℕ) : ℝ)
    push_cast
    exact hm_s.le.trans ((pow_le_pow_right₀ hL₁.le hms).trans
      (le_mul_of_one_le_left (by positivity) hR'))
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  have hβ₀ : 0 ≤ β₀ := by dsimp [β₀]; positivity
  have hβ₁ : 0 ≤ β₁ := by dsimp [β₁]; positivity
  have hβ : β₀ + β₁ ≤ C * a_w := by
    have h := WalkConstants.walk_small_total (S.L : ℝ) ((S.L : ℝ) ^ S.mM) α₀ α₁ a_w
      (by exact_mod_cast (show 1 ≤ S.L by have := S.Lpos; omega)) (by positivity) hα₀ hα₁ hsmall
    have hb : 2 * (β₀ + β₁) ≤ 2 * (C * a_w) := by
      dsimp [β₀, β₁, C]
      rw [hSL] at h ⊢
      rw [pow_add]
      convert h using 1 <;> ring
    linarith
  have h₁ : C * a_w ≤ 1 / 32 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_left _ _)
  have h₂ : 18 * (S.L : ℝ) ^ 2 * (C * a_w) ≤ a := by
    rw [hSL, ← mul_assoc, mul_comm _ a_w]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let V : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A μ x) * U₀ μ x
  have hcube (q : (WalkBridge.toScales S hM hR).Idx)
      (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V β₀ β₁ :=
    (walk_small_on_region hM hR hTor hRM hα₀ hreg hAc hα₁ hv hd V (fun _ _ => rfl)
      (inD_of_inDdir S hM hR hD hq) (hregion q hq)).mono (tcube_mono S _ _ (by decide : 5 ≤ 9))
  exact (hwalk S hSL hM hR hme heM he hm' hRe hm₃ hmw hD hwide hsum U V hU β₀ β₁
    hβ₀ hβ₁ (hβ.trans h₁) ((mul_le_mul_of_nonneg_left hβ (by positivity)).trans h₂) hcube).2

/-- The scalar series with wide-class regularity on the ambient torus. -/
theorem scalar_dirichlet_series_of_wide (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a_w B : ℝ, 0 < a_w ∧ 0 ≤ B ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        S.L = L → m_w ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
        m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ Set.univ →
            ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) →
            ∀ α₁ : ℝ, 0 ≤ α₁ →
            (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
              (S.L : ℝ) ^ i * ‖A μ x‖ ≤ α₁) →
            (∀ i μ ν x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
              S.ef (x + unit _ ν) ∈ S.Ω i → S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
              ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ α₁) →
            ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              let Form := Site (SequenceAverages.N0 S) → Mat
              let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
              let Δ := DeltaS S.toDomSeq U (Wf S U)
              let H := hCDir (N := N) S hM hR hD
              let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q)
              let R := (P * WalksG.Rp Δ H Gq) * P
              ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧
                IsUnit (ckern P Δ) ∧ (cinv P Δ =
                  WalksG.G0 H Gq *
                    ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Form →L[ℂ] Form) :
                      Module.End ℂ Form)) ∧ ScalarWalkBlockKernels hM hR hme heM hD U B := by
  obtain ⟨m₀, m_w, hm₀, a_w, B, ha_w, hB, hwalk⟩ :=
    scalar_dirichlet_series_of_wide_on G hGc hG hconn L hL
  refine ⟨m₀, m_w, hm₀, a_w, B, ha_w, hB, ?_⟩
  intro S hM hR e m' hme heM hSL hm hTor he hm' hRe hRM ΩD hD hwide
    U₀ α₀ hα₀ hreg A hAc α₁ hα₁ hv hd U hU
  exact hwalk S hM hR hme heM hSL hm hTor he hm' hRe hRM hD hwide
    (fun _ _ _ _ => Set.mem_univ _) U₀ α₀ hα₀ hreg A hAc α₁ hα₁ hv hd U (fun μ x _ => hU μ x)

end WalkLocal
end CoreLean
