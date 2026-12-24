/-
The per-cube inputs of the block inverse at the walk configuration (BALABAN_CORE.tex, the proof of the statements of
`thm:walks` on the block inverse, for a cube `□` of `𝒟`: `C_□` exists and has the bound of `lem:cube-small-field`(iii),
`X_□` has its block bound, and `π_𝔤` commutes with `G'_□`): from the frame of `cube_fine_ops_U` (the field `B`, the
gauge transformation `u`, `𝐔 = V^u` near the Dirichlet domain, the scalar hypotheses, the local invertibility), the
compressed local block kernel is invertible (`local_ckern_unit`), the local block inverse has the kernel of
`local_C_kernel_unif`, `π_𝔤` commutes with `G'_□` and `G'_□ = a₀²π_𝔤G'_{□,Ω_D}` (`pi_facts`), and `X_□` has the block
bound of `Xq_kernel` from `GpT_ker` and the local transports (`WfT_bounds_of`). All the constants are written with the
given sequence (`Cv_cubeT`, `CTd_cubeT`, …), so that they are the same for all cubes.

* `Csc_cubeT`, `Cv_cubeT`, `CTd_cubeT`, `etaW_cubeT`, `cube_inputs`.
-/
module

public import CoreLean.WalkLocalCUnif
public import CoreLean.WalkGpTKer
public import CoreLean.WalkPiFacts
public import CoreLean.WalkLocalUnit
public import CoreLean.WalkUnitsU

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section CubeConstants2

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
lemma Csc_cubeT (n : ℕ) : Csc (cubeT hM hR hq hme heM) n = Csc S n := rfl

include hq in
lemma Cv_cubeT (d a b : ℝ) : Cv (cubeT hM hR hq hme heM) d a b = Cv S d a b := by
  unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Summation.ContSeq.c1; rfl

include hq in
lemma CTd_cubeT (n : ℕ) (d a b : ℝ) : CTd (cubeT hM hR hq hme heM) n d a b = CTd S n d a b := by
  unfold CTd Cv SFBounds.C2 CTh CF SFLocal.Ksf Summation.ContSeq.c1; rfl

include hq in
lemma etaW_cubeT (n : ℕ) (Ko C' a : ℝ) : etaW (cubeT hM hR hq hme heM) n Ko C' a = etaW S n Ko C' a := rfl

end CubeConstants2

/-- The block-bound constant of `X_□` with the summation constant `c_□`, written with the given sequence. -/
def bXqC (S : SeqDom) (N : ℕ) (cT : ℝ) : ℝ :=
  Real.sqrt N * 2 * (cT * (S.L : ℝ) ^ (2 : ℤ).natAbs *
    (((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) *
      ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))))
    * 2)

open scoped Classical in
/-- **The inputs of one cube of `𝒟`** to `block_inverse_parts`, at the walk configuration. -/
theorem cube_inputs [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧ ∃ KoW CW' : ℝ,
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        S.L = L → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ →
          CTd S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (etaW S N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁))) *
              (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) * S.L < c →
          (∀ μ x, U μ x ∈ G.complexified) →
          (∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
            ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y,
              Wf (cubeT hM hR hq hme heM) U y x ∈ G.complexified) →
          (∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : Blocks.InLat S.L j y), j ≤ S.k →
            y ∈ (S.toDomSeq).Ω j → ∀ (x : Site (SequenceAverages.N0 S)) (Z : Mat),
              ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
          ∀ {cT : ℝ}, 0 ≤ cT →
          2 * (Real.log S.L / ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)) ≤ 1 / 2 * (7 / 8 * dsf0 S) / 2 →
          (∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
            Real.exp (-(1 / 2 * (7 / 8 * dsf0 S) / 2 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) →
          IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
            (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
              (cubeD (S := S) hM hR hq hme heM))
              (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
              (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
          (∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
            hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
                (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
              KcC S N * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc
                (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
                (Real.exp (-(thetaC S N * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
                  (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z)) ∧
          (∀ v, piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
              (cubeD (S := S) hM hR hq hme heM) v) =
            Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
              (piF0 hG Set.univ v)) ∧
          (∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
              (cubeD (S := S) hM hR hq hme heM) v =
            ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
              (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v)) ∧
          BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
            (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ
            (bXqC S N cT) (2 + 2) ((1 - 1 / 2) * (7 / 8 * dsf0 S)) := by
  obtain ⟨m1, hm1, a1, KoW, CW', ha1, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  obtain ⟨m2, hm2, a2, ha2, hunit⟩ := local_ckern_unit G hGc hG hN hconn L hL
  obtain ⟨c3, hc3, hK⟩ := local_C_kernel_unif ((L - 1) / 2) (by omega) G hGc hG hN
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min a1 a2, lt_min ha1 ha2, c3, hc3, KoW, CW', ?_⟩
  intro S hM hR e m' hme heM q hq hSL he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hsmT hαc hUc hWcT hWl cT hcT hεT hsumT
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hSL]
  obtain ⟨B, u, huG, hBc, hMC, hKD, hGp, H, -, -, hbond⟩ :=
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL (le_trans (le_max_left _ _) hm) hRe U α α₁ hα hα₁ hsum
      (hsa.trans (min_le_left _ _)) hsmall
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  -- the local invertibility
  have hKl := hunit S hM hR hme heM hq hSL (le_trans (le_max_right _ _) hm) hRe hMC he U B u
    huG hBc H.hX H.hα0 (hsa.trans (min_le_right _ _)) hbond
  -- the kernel of the local block inverse
  have hsmT' : CTd (cubeT hM hR hq hme heM) N (dsf0 (cubeT hM hR hq hme heM)) (18 * (S.L : ℝ) ^ 2 * (α + α₁))
      (etaW (cubeT hM hR hq hme heM) N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁))) *
      ((cubeT hM hR hq hme heM).toContSeq).c1 (1 / 2) (1 / 32 * dsf0 (cubeT hM hR hq hme heM)) ≤
      ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := by
    rw [CTd_cubeT, etaW_cubeT, c1_cubeT, dsf0_cubeT]; exact hsmT
  have hloc := hK S hM hR hme heM hq hSh hGG hMC he U B u huG hBc H hbond hsmT' hαc
  -- `π_𝔤` and `G'_□`
  obtain ⟨hπT, hGpT0⟩ := pi_facts (cubeT hM hR hq hme heM) hG U (cubeD (S := S) hM hR hq hme heM) hUc hWcT hKD
  have hGpT : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v) := fun v => by
    rw [hGpT0 v, a0_cubeT]
  -- the kernel of `X_□`
  have hWST := WfT_bounds_of hM hR hq hme heM U hWl
  have hGk : ∀ (μ : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) (y : Bp (cubeT hM hR hq hme heM)),
      nrmB (cubeT hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
          (cubeD (S := S) hM hR hq hme heM) μ) y ≤
        (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) *
          ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * ((cubeT hM hR hq hme heM).toDomSeq).sc y.1) *
          ∑ y' : Bp (cubeT hM hR hq hme heM), Real.exp (-(7 / 8 * dsf0 S * (cubeT hM hR hq hme heM).dF y.1 y'.1)) *
            nrmB (cubeT hM hR hq hme heM) μ y' := fun μ y => by
    have h := GpT_ker hM hR hq hme heM U B u hu H hGp μ y
    rw [Cv_cubeT, Csc_cubeT, dsf0_cubeT] at h
    exact h
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    rw [← Cv_cubeT hM hR hq hme heM, ← Csc_cubeT hM hR hq hme heM, ← dsf0_cubeT hM hR hq hme heM]
    exact ScalarHyp.Cv_nonneg H
  have hXq := Xq_kernel hM hR hq hme heM hG U hGpT hWST (by positivity) (by have := dsf0_pos S; positivity) hcT hGk
    hεT hsumT
  exact ⟨hKl, hloc, hπT, hGpT, hXq⟩

end WalkLocal
end CoreLean

end
