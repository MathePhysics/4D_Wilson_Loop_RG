module

public import CoreLean.GT4

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒯⁵_{□,κ} = D_κT₅𝒢_□` from the local inputs

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□`. The two parts of `T₅` composed with
`D_κ` are local block bounds `(b, −1, ρ/8)` on the inputs in the blocks of `inF8` (`T5a_inner`, `T5b_inner`,
`T5_outer`, with the distance `M_w/(8L³)` of `inner_far` in the gain); read on the blocks of the given sequence
(`nrmB_given_of_local`) and summed against the block bound `(b_𝒢, 1, κ)` of `𝒢_□` (`sum_gwG_le`) they give the
exponent `0`. The output of `D_κπG_q` vanishes at the sites away from `Ω_D^□` (`Dfw_Gp'_off`), so on the blocks with
centres outside `□̃⁶`.
* `DdL_GpT_off`, `gwT5_vanish`, `T5a_top_BB`, `T5b_top_BB`, `gwT5_bound`, `gwT5_HB_local`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)

/-- **`D_κG'_□w` vanishes at the sites away from `Ω_D^□`** (links in `G^c`). -/
lemma DdL_GpT_off {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (w : Fine → Mat) {x : Fine} (hx : x ∉ nearD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q)) :
    DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U w) x = 0 := by
  have hP : ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U) = GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U :=
    (Gp_T_eq hG hM hR hme heM hD hq U hUc hWT hKT).1.symm
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  set w' := Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) (scalarCubeDir (S := S) hM hR hme heM hD q) w with hw'
  have e1 : ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U) w = a2 • piF0 hG Set.univ w' := by
    simp only [Module.End.mul_apply, Gqaop, LinearMap.smul_apply, map_smul]
    rfl
  have e4 : DdL true U κ (a2 • piF0 hG Set.univ w') = a2 • piF0 hG Set.univ (Dfw 1 U κ w') :=
    (Dd_smul' true U κ _ _).trans (congrArg _ (Dd_comm_pi hG U hUc true κ _))
  have h0 := Dfw_Gp'_off (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) (scalarCubeDir (S := S) hM hR hme heM hD q) κ w hx
  have h0' : Dfw 1 U κ w' x = 0 := h0
  rw [← hP, e1, e4]
  show a2 • (piF0 hG Set.univ (Dfw 1 U κ w')) x = 0
  have hpx : (piF0 hG Set.univ (Dfw 1 U κ w')) x = piProj hG (Dfw 1 U κ w' x) := by simp [piF0]
  rw [hpx, h0', hp0, smul_zero]

/-- **`𝒯⁵_{□,κ}J` vanishes on the blocks with centres outside `□̃⁶`.** -/
lemma gwT5_vanish (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (J : Forms) (y : Bp S) (hy : y.1 ∉ enl q 6) :
    (sourceKind (N := N) (S := S)).blk U (gwT5 hme heM hD hG κ U hq J) y = 0 := by
  refine le_antisymm ((sourceKind_le_nrmB U _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have hxN : x ∉ nearD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) := by
    intro hxN
    obtain ⟨z, hz, hxz⟩ := hxN
    have h5 : x ∈ enl q 5 := nearD_cubeDir_mem hme heM hD hq S (x := x) (x' := x)
      ⟨z, hz, hxz⟩ (by rw [dinf_self'']; omega)
    have h6 := CoreLean.WalkFamilies.bc_enl6 hD hq h5
    rw [hbx] at h6
    exact hy h6
  rw [gwT5_apply hme heM hD hM3 hG κ U hUc hq hWT hKT J, Pi.add_apply,
    DdL_GpT_off hme heM hD hG κ U hUc hq hWT hKT _ hxN, DdL_GpT_off hme heM hD hG κ U hUc hq hWT hKT _ hxN,
    add_zero, norm_zero]

open scoped Classical in
/-- **The first part of `T₅` with `D_κ`**, a local block bound `(b, −1, ρ/8)` on the inputs in the blocks of `inF8`. -/
theorem T5a_top_BB {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWST : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {bGT Kc θ bDT ρ cT : ℝ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      Finset.univ bGT 2 ρ)
    (hDGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (fun g => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U g)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ Finset.univ bDT 1 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (scalarCubeDir (S := S) hM hR hme heM hD q) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b) (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hεT : 32 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L / ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), Real.exp (-(ρ / 16 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT) :
    BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (fun f => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
          (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (blkI S (inF8 q)) f))))))))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      (Finset.univ.filter fun y' : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) => blkI S (inF8 q) y'.1 ≠ 0)
      (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) (-1) (ρ / 2 / 2 / 2) := by
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) 0⟩⟩ : Nonempty (Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hI := T5a_inner hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U hWST (inF8 q) (inF8_near q) hbGT hKc hρ hθ hGT hloc
    (inner_far hD hq) hεT hsumT
  have h := T5_outer hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U hWST (DdL true U κ) (by positivity) hbDT hρ hDGT hI hεT hsumT
  rw [show (1 : ℤ) + (-4 + 2) = -1 by norm_num] at h
  exact h

open scoped Classical in
/-- **The second part of `T₅` with `D_κ`**, a local block bound `(b, −1, ρ/8)` on the inputs in the blocks of
`inF8`. -/
theorem T5b_top_BB {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWST : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {bGT Kc θ bDT ρ cT : ℝ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      Finset.univ bGT 2 ρ)
    (hDGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (fun g => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U g)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ Finset.univ bDT 1 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (scalarCubeDir (S := S) hM hR hme heM hD q) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b) (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hεT : 32 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L / ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), Real.exp (-(ρ / 16 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT) :
    BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (fun f => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
        (hmul (inC hM hR (q := q)) (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (blkI S (inF8 q)) f)))))))))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      (Finset.univ.filter fun y' : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) => blkI S (inF8 q) y'.1 ≠ 0)
      (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))))) (-1) (ρ / 2 / 2 / 2) := by
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) 0⟩⟩ : Nonempty (Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hI := T5b_inner hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U hWST (inF8 q) (inF8_near q) hbGT hKc hρ hθ hGT hloc
    (inner_far hD hq) hεT hsumT
  have h := T5_outer hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U hWST (DdL true U κ) (by positivity) hbDT hρ hDGT hI hεT hsumT
  rw [show (1 : ℤ) + (-4 + 2) = -1 by norm_num] at h
  exact h

open scoped Classical in
/-- **The bound of `𝒯⁵_{□,κ}` on every block** from the local inputs and the block bound of `𝒢_□`. -/
theorem gwT5_bound (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hWST : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {bGT Kc θ bDT ρ cT : ℝ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      Finset.univ bGT 2 ρ)
    (hDGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (fun g => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U g)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ Finset.univ bDT 1 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (scalarCubeDir (S := S) hM hR hme heM hD q) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b) (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hεT : 32 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L / ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), Real.exp (-(ρ / 16 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT)
    {bG κG cS : ℝ} (hbG : 0 ≤ bG) (hκG : ρ / 2 / 2 / 2 / 2 ≤ κG)
    (hGB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) bG 1 κG)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * dB S y z)) ≤ cS) (J : Forms) (y : Bp S) :
    nrmB S (gwT5 hme heM hD hG κ U hq J) y ≤
      ((cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) + (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))))) * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * (ρ / 2 / 2 / 2)) *
        (SequenceAverages.a0 S * bG * cS * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
          Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z) := by
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) 0⟩⟩ : Nonempty (Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hε0 : 0 ≤ Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L / ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ)) := by
    have hL1 : (1 : ℝ) ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L := by exact_mod_cast (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).Lpos
    exact div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hεT' : Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L / ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ)) ≤ ρ / 2 / 2 / 2 / 2 := by linarith
  have hδ : 0 ≤ ρ / 2 / 2 / 2 := by positivity
  have hbA : 0 ≤ (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) := by positivity
  have hbB : 0 ≤ (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))))) := by positivity
  have hA := nrmB_given_of_local hme heM hD hq
    (Top := fun h => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
          (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U h)))))))
    hbA hδ hεT' (T5a_top_BB hme heM hD hG κ U hq hWST hbGT hKc hbDT hρ hθ hGT hDGT hloc hεT hsumT)
    (gwG hG hM hR hme heM hD U q J) y
  have hB := nrmB_given_of_local hme heM hD hq
    (Top := fun h => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
        (hmul (inC hM hR (q := q)) (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U h))))))))
    hbB hδ hεT' (T5b_top_BB hme heM hD hG κ U hq hWST hbGT hKc hbDT hρ hθ hGT hDGT hloc hεT hsumT)
    (gwG hG hM hR hme heM hD U q J) y
  have hS := sum_gwG_le hme heM hD hG U hbG (by positivity : (0 : ℝ) ≤ ρ / 2 / 2 / 2 / 2) hκG hGB hsum J y
  rw [gwT5_apply hme heM hD hM3 hG κ U hUc hq hWT hKT J]
  refine (nrmB_add_le _ _ y).trans ?_
  calc _ ≤ (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * (ρ / 2 / 2 / 2)) *
          (SequenceAverages.a0 S * bG * cS * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
            Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z) +
        (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))))) * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * (ρ / 2 / 2 / 2)) *
          (SequenceAverages.a0 S * bG * cS * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
            Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z) :=
        add_le_add (hA.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
          (hB.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
    _ = _ := by ring

open scoped Classical in
/-- **The block bound of `𝒯⁵_{□,κ}` in `□̃⁶`** from the local inputs and the block bound of `𝒢_□`, sources to sources,
with the exponent `0`. -/
theorem gwT5_HB_local (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hWST : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {bGT Kc θ bDT ρ cT : ℝ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      Finset.univ bGT 2 ρ)
    (hDGT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (fun g => DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U g)) (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ Finset.univ bDT 1 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (scalarCubeDir (S := S) hM hR hme heM hD q) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b) (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hεT : 32 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L / ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM), Real.exp (-(ρ / 16 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT)
    {bG κG cS : ℝ} (hbG : 0 ≤ bG) (hκG : ρ / 2 / 2 / 2 / 2 ≤ κG)
    (hGB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) bG 1 κG)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * dB S y z)) ≤ cS) :
    HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwT5 hme heM hD hG κ U hq) (enl q 6)
      (((cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) + (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))))) * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * (ρ / 2 / 2 / 2)) * (SequenceAverages.a0 S * bG * cS)) 0
      (ρ / 2 / 2 / 2 / 2 / 2) := by
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) 0⟩⟩ : Nonempty (Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have h46 : enl q 4 ⊆ enl q 6 := enl_mono q (by norm_num)
  have hcS : 0 ≤ cS := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have ha0 := (SequenceAverages.a0_pos S).le
  refine ⟨fun J => ?_, fun J y hy => gwT5_vanish hme heM hD hM3 hG κ U hUc hq hWT hKT J y hy, fun J y hy => ?_⟩
  · -- `𝒯⁵_{□,κ}` reads its source through `𝒢_□`, on `□̃⁴ ⊆ □̃⁶`
    have h3 : (sourceKind1 (N := N) (S := S)).rest (enl q 4) ((sourceKind1 (N := N) (S := S)).rest (enl q 6) J) =
        (sourceKind1 (N := N) (S := S)).rest (enl q 4) J := by
      funext μ x
      show (if x ∈ enl q 4 then (if x ∈ enl q 6 then J μ x else 0) else 0) = if x ∈ enl q 4 then J μ x else 0
      by_cases hx : x ∈ enl q 4
      · rw [if_pos hx, if_pos hx, if_pos (h46 hx)]
      · rw [if_neg hx, if_neg hx]
    unfold gwT5
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hGB.1 J, hGB.1 ((sourceKind1 (N := N) (S := S)).rest (enl q 6) J),
      h3]
  · -- the bound, with the sum over `□̃⁴ ⊆ □̃⁶`
    have hb := gwT5_bound hme heM hD hM3 hG κ U hUc hq hWT hKT hWST hbGT hKc hbDT hρ hθ hGT hDGT hloc hεT hsumT
      hbG hκG hGB hsum J y
    have hbl : ∀ z : Bp S, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U J z := fun z => by
      rw [src1_eq]; exact supSet_nonneg _ _
    have hsub : ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
          Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z ≤
        ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 6),
          Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, h46 (Finset.mem_filter.1 hz).2⟩)
        fun z _ _ => mul_nonneg (Real.exp_pos _).le (hbl z)
    have hbA : 0 ≤ (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) := by positivity
    have hbB : 0 ≤ (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))))) := by positivity
    rw [sourceKind_blk_eq U, zpow_zero, mul_one]
    refine hb.trans ?_
    calc ((cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) + (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))))) * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * (ρ / 2 / 2 / 2)) *
          (SequenceAverages.a0 S * bG * cS * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
            Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z)
        = ((cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))) + (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))))) * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * (ρ / 2 / 2 / 2)) *
            (SequenceAverages.a0 S * bG * cS) * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
              Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsub (by positivity)

end WalkFamilies
end CoreLean

end
