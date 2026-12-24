module

public import CoreLean.LocalUnitsCubeHolo
public import CoreLean.LocalUnitsDiam

@[expose] public section

/-! # `lem:local-units`(iii): the frame and the bounds of the units at a pair of `𝔔_u(□)`

BALABAN_CORE.tex, proof of `lem:local-units`(iii), l. 10047: "Fix `□` and a pair of `𝔔_u(□)`. By Lemma `cube-setting`
with `r = 0`, Proposition `divergence-operators` and Lemma `global-bounds` … hold for the local sequence of `□`, with the
second entry `0`."

* `cube_frame`: at a pair of `𝔔_u(□)` (small on `□̃⁹` with `α + α₁` below the cutoff of `lem:cube-setting`) the
  configuration is `(e^{iB})^u` on `□̃⁵` with `L^j‖B‖ ≤ 9(α + α₁)`, `u` with values in `G`, and it agrees with the
  frame `V = (e^{i·truncD B})^u` on the bonds of `nearD D`, `D` the Dirichlet domain of the local sequence, where the
  background setting holds (`retained_cube_pair_setting_reblock`, `frame_U_val`);
* `cube_pair_bounds`: given at the frame the data of `prop:divergence-operators` (second entry `0`) and of
  `lem:global-bounds`, the bounds `eq:one-cube` of `𝒰_□` (`unitU_eq`, `unit_field_le`) and of `𝒱_□`
  (`unitV_value_le`, `blk_source1_le_of_bonds`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths RetainedUnit RelativeAverage AverageHolo

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
/-- The reblocked local sequence of `□` (`r = 0`). -/
local notation "TT" => cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm
set_option hygiene false in
/-- Its clipped domain. -/
local notation "ΩQ" => cubeSmallFieldDomain (S := S) hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) ΩD

include hme heM in
/-- **The frame of a pair of `𝔔_u(□)`** (`lem:cube-setting` with `r = 0` at the local sequence regarded with the
block size `M_sf`). -/
theorem cube_frame {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ) (hcAvg : 0 < cAvg)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hm : P.size.m_sf ≤ m')
    (hWide : S.IsWide ΩD) (hTorus : 16 ≤ ellT S.L S.mT)
    (hRMe : max ((P.size.R_sf : ℝ) * (S.L : ℝ) ^ P.size.m_sf)
      (max ϱ (max (4 * (S.L : ℝ) ^ 2) ((TT).toContSeq.r1 (1 / 2) (θ / 2)))) ≤ (S.L : ℝ) ^ e)
    {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁)
    (hcut : α + α₁ ≤ retainedCubePairCutoff P N cPair cAvg c₆ cS)
    (hU : smallCfg G q.1 (enl q 9) U α α₁) :
    ∃ (B : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN),
      (∀ x, u x ∈ G.carrier) ∧
      (∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ ≤ 9 * (α + α₁)) ∧
      (∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
        U.val b = ((W2 (0 : Form1 N _) B).gauge u).val b) ∧
      (∀ μ x, x ∈ nearD (TT) (S.ef ⁻¹' ΩQ) →
        U μ x = moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)) μ x) ∧
      RetainedPairBackgroundSetting (S := TT) G ΩQ ((oneC (N := N)).gauge u) (AdF1 u B) P cPair cAvg c₆ cS θ ϱ 0
        (18 * (S.L : ℝ) ^ 2 * (α + α₁)) 0 := by
  have hSm : WalkLocal.SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) (0 + 5)) U α α₁ :=
    (smallOn_of_smallCfg hU).mono (tcube_mono S q.1 _ (by norm_num))
  obtain ⟨-, B, u, hu, -, hUeq, -, hNear, hBack, -⟩ :=
    retained_cube_pair_setting_reblock hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg hM hR (r := 0) hme heM hm
      (by norm_num) (inD_of_inDdir S hM hR hD hq) ΩD hWide hTorus hRMe U α α₁ hα hα₁ hcut hSm
  exact ⟨B, u, hu, fun μ x hx hx' => (hUeq μ x hx hx').2,
    fun b hb => frame_U_val U u B (enl q 5) (fun μ x hx hx' => (hUeq μ x hx hx').1) b hb, hNear, hBack⟩

omit [NeZero N] in
/-- The constant `unitCv` is nonnegative. -/
lemma unitCv_nonneg {C1 C2 CΔ C_Q BG Bd : ℝ} (L : ℕ) (hC20 : 0 ≤ C2) (hCΔ : 0 ≤ CΔ) (hC_Q : 0 ≤ C_Q)
    (hBG : 0 ≤ BG) (hBd : 0 ≤ Bd) : 0 ≤ unitCv C1 C2 CΔ C_Q BG Bd L N := by
  have h3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  unfold unitCv unitCh unitKh retainedVectorCommutatorConstant
  positivity

include hme heM in
/-- **The bounds `eq:one-cube` of `𝒰_□` and `𝒱_□` at a pair of `𝔔_u(□)`**, given its frame (`cube_frame`) and, at the
frame, the data of `prop:divergence-operators` with the second entry `0` and of `lem:global-bounds` for the local
sequence of `□`: `N_y(𝒰_□𝔰) ≤ C_fB_dL⁶(21 + 27K_h)a_yM` at the points `y ∈ 𝐁 ∩ □̃⁴` and `[𝒱_□𝔰]_y ≤ C_vM` at all `y`,
where `M` bounds `[𝔰]_{y'}` on `𝐁 ∩ □̃⁴`. -/
theorem cube_pair_bounds {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (hLT : 10 < S.L ^ S.mT)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, u x ∈ G.carrier) {α α₁ : ℝ} (hα : 0 ≤ α)
    (hα₁ : 0 ≤ α₁) (hsm : 18 * (S.L : ℝ) * (α + α₁) ≤ 1) (hcs : 640 * (α + α₁) ≤ 1)
    (hU : smallCfg G q.1 (enl q 9) U α α₁)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ ≤ 9 * (α + α₁))
    (hUval : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((W2 (0 : Form1 N _) B).gauge u).val b)
    (hNear : ∀ μ x, x ∈ nearD (TT) (S.ef ⁻¹' ΩQ) →
      U μ x = moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)) μ x)
    {δ Bg θ Bd κ γb CT α₁' β γ CQ rG BG : ℝ}
    (hDiv : RetainedDivergenceOperatorsAt (S := TT) hG ΩQ ((oneC (N := N)).gauge u) (AdF1 u B) 0 0 0
      δ Bg θ Bd κ γb CT α₁' β γ CQ)
    (hδ : 0 ≤ δ) (hBd : 0 ≤ Bd) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hrG : 0 ≤ rG) (hBG : 0 ≤ BG)
    (hGreen : RetainedGlobalGreenClaims (S := TT) hG ΩQ
      (moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B))) rG BG)
    (hRM8 : 8 * ((TT).L : ℝ) ^ 2 ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hVc : ∀ μ x, moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)) μ x ∈ G.complexified)
    (hTr : ∀ y : Bp (TT),
      VectorBlockTransports (TT) (moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B))) y 2)
    (hWideT : WideDom (TT) (S.ef ⁻¹' ΩQ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hQb : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (BlockFormDirichlet.LayerBump.rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
          ∑ b ∈ SFBounds.Bq S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    {CΔ C_Q : ℝ} (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ) (hC_Q : 16 ≤ C_Q) :
    (∀ (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
      (M : ℝ), 0 ≤ M → (∀ y' : Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M) →
      ∀ y : Bp S, y.1 ∈ enl q 4 →
        (fieldKind1 (N := N) (S := S) β).blk U (unitU (hD := hD) hme heM hG q U s) y ≤
          unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L) * vectorBlockSpacing S y.1 * M) ∧
    ∀ (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
      (M : ℝ), 0 ≤ M → (∀ y' : Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M) →
      ∀ y : Bp S, (sourceKind1 (N := N) (S := S)).blk U (unitV (hD := hD) hme heM hG q U s) y ≤
        unitCv C1 C2 CΔ C_Q BG Bd S.L N * M := by
  have hDΩ : scalarCubeDir (S := S) hM hR hme heM hD q = S.ef ⁻¹' ΩQ :=
    scalarCubeDir_eq hM hR hme heM hD hq
  have hUVn : ∀ μ x, x ∈ nearD (TT) (scalarCubeDir (S := S) hM hR hme heM hD q) →
      U μ x = moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)) μ x := by
    rw [hDΩ]; exact hNear
  have hWideD : WideDom (TT) (scalarCubeDir (S := S) hM hR hme heM hD q) := by
    rw [hDΩ]; exact hWideT
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have hTL : ((TT).L : ℝ) = S.L := rfl
    rw [hTL] at hRM8 ⊢
    nlinarith
  have hu' : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (hu x)
  have hLq : 0 < (S.L : ℝ) ^ (q.1 : ℕ) := pow_pos (by linarith) _
  have hε : 0 ≤ 9 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
  have hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ 9 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ) :=
    fun μ x hx hx' => by
      rw [le_div_iff₀ hLq, mul_comm]
      exact hB μ x hx hx'
  have hBt : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 →
      ‖truncD (TT) (S.ef ⁻¹' ΩQ) B μ x‖ ≤ 9 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ) := fun μ x hx hx' => by
    simp only [truncD]
    split_ifs
    · exact hB' μ x hx hx'
    · rw [norm_zero]; exact hε
  have hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * (9 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ)) ≤ 1 / 2 := by
    have e : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * (9 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ)) = 9 * S.L * (α + α₁) := by
      rw [pow_succ]; field_simp
    rw [e]; linarith
  have hVval : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      (moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B))).val b =
        ((W2 (0 : Form1 N _) (truncD (TT) (S.ef ⁻¹' ΩQ) B)).gauge u).val b :=
    fun b _ => congrArg (fun W : Config N (SequenceAverages.N0 S) => W.val b) (frame_V_eq (TT) (S.ef ⁻¹' ΩQ) u B)
  have hUV : ∀ μ z, z ∈ S.ef ⁻¹' ΩQ ∨ z + unit _ μ ∈ S.ef ⁻¹' ΩQ →
      U μ z = moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)) μ z := by
    intro μ z hz
    refine hNear μ z ?_
    rcases hz with h | h
    · exact mem_nearD_of_mem h
    · refine ⟨z + unit _ μ, h, ?_⟩
      have h1 := dinf_add_unit z μ
      rw [Blocks.dinf_comm] at h1
      exact h1
  have hCΔ0 : 0 ≤ CΔ := le_trans (by positivity) hCΔ
  have hCv := unitCv_nonneg (N := N) (C1 := C1) (C_Q := C_Q) S.L hC20 hCΔ0 (by linarith) hBG hBd
  refine ⟨fun s M hM0 hS y hy => ?_, fun s M hM0 hS y => ?_⟩
  · rw [unitU_eq hme heM hD hG hq hm U _ hRMT hn hWideD hUVn s, hDΩ]
    exact unit_field_le hme heM hD hG hq hm hLT U ((oneC (N := N)).gauge u) _ (AdF1 u B) ΩQ (fun z hz => hz.1) rfl
      hDiv hδ hBd hβ0 hβ1 u hu' B _ hε hB' hBt hUval hVval hsmall hC10 hC1 hC20 hC2 hUV s hM0 hS y hy
  · refine blk_source1_le_of_bonds U _ (S.ef ⁻¹' ΩD) (fun μ x hx => unitV_out hme heM hD hG q U s μ x hx)
      (mul_nonneg hCv hM0) (fun μ x hx => ?_) y
    exact unitV_value_le hme heM hD hG hq hm hLT hML hRMS hmM U ((oneC (N := N)).gauge u) _ (AdF1 u B) ΩQ
      (fun z hz => hz.1) hDΩ rfl hDiv hδ hBd hβ0 hβ1 hrG hBG hGreen hRM8 hVc hTr hRMT hn hWideD hUVn u hu' B _ hε hB'
      hBt hUval hVval hsmall hC10 hC1 hC20 hC2 hα hα₁ (smallOn_of_smallCfg hU) le_rfl hcs hQb hCΔ hC_Q s hM0 hS μ x hx

end WalkFamilies
end CoreLean

end
