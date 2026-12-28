module

public import CoreLean.VW4g2

@[expose] public section

/-! # `lem:vertex-walks` on one sequence from the families of its factors

BALABAN_CORE.tex, proof of `lem:vertex-walks` (l. 10195–10249), on one sequence. The inputs: the families of
`D^*_𝐔h²_□` (`lem:local-units`(ii)), of `P` (`lem:projection-walks`), of `G_a` (`lem:transposed-walks`(i)) at the rate
`δ`, the transposed walks of `lem:transposed-walks`(ii), (iii) and `lem:scalar-walk-expansion`(ii) on a common index with
common walks, and the configurations of `thm:walks` (`good`, closed under the reset `(𝐔, K, ψ, p) ↦ (𝐔, 0, 0, 0)`).
`vw_i_perS` gives (i) at the rates `δ/4`, `δ/8`; the families of `λ` and of `P` reset to `(𝐔, 0, 0, 0)` depend on `𝐔`
only; the terms of one cube (`M_family`, `Np_family`, `L0L_family`, `LmuL_family`, `L0A_family`, `LmuA_family`, the
first four followed by `π`, `C_family`, `Sdiv_family`) are families at the rate `δ/8` with the walks `(□, 0)`, the
constants of the terms (b)–(e) proportional to `γ`; `vw_ii_perS` at the rate `δ/8` gives (ii) at the rate
`δ/2^8`, with the constant `γ·vwgC(B_x, K_y)`, `B_x`, `K_y` independent of `γ` (`vwgC_smul`).
* `vwKy`, `vwKC`, `vwCR`, `vwCL`, `vwBx`, their congruences, `vwgC_smul`, `vwgC_congr`, `vw_perS`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete
open SmallFieldDecay CompressedInverse SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

/-- The constants of the terms (c)–(e) of one cube divided by `γ`, at the rate `δ`. -/
def vwKy (S : SeqDom) (N : ℕ) (δ : ℝ) : ℝ :=
  max (Real.exp (δ * (4 * S.L * (2 + (S.L : ℝ) ^ 2))) * (2 * commK S * (S.L : ℝ) ^ 2 + mtK S))
    (max (Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) *
        (Real.sqrt N * (‖-(I / 2)‖ * commK S * (S.L : ℝ) ^ 2)))
      (max (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * C0L S))
        (max (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * C0A S))
          (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * CmuA S)))))

/-- The constant of the term (a) `𝒞_□`, at the rate `δ`. -/
def vwKC (S : SeqDom) (δ : ℝ) : ℝ :=
  Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) *
    ((2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * ((S.L : ℝ) ^ 2 + 2 ^ 12))

/-- The constant of the family of `RD^*_𝐔` (`vw_i_perS`). -/
def vwCR (S : SeqDom) (RW N : ℕ) (δ BD BP : ℝ) : ℝ :=
  let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
  Real.sqrt N * BD + 1 * (c 1 * (S.L : ℝ) * 1 * (c 0 * BP * BD))

/-- The constant of the family of `λ` (`vw_i_perS`). -/
def vwCL (S : SeqDom) (RW N : ℕ) (δ BD BP BG : ℝ) : ℝ :=
  let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
  c 2 * (Real.sqrt N * BG) * vwCR S RW N δ BD BP

/-- The common constant `B_x` of the families of (ii) whose constants do not carry `γ`. -/
def vwBx (S : SeqDom) (RW N : ℕ) (δ BD BP BG Bt : ℝ) : ℝ :=
  max (vwCL S RW N δ BD BP BG) (max (vwKC S (δ / 8)) (max 1 (max Bt BP)))

section Congr

variable {S T : SeqDom}

lemma commK_congr (h : S.L = T.L) (hm : S.mM = T.mM) : commK S = commK T := by simp only [commK, h, hm]
lemma mtK_congr (h : S.L = T.L) (hm : S.mM = T.mM) : mtK S = mtK T := by simp only [mtK, h, hm]
lemma C0L_congr (h : S.L = T.L) (hm : S.mM = T.mM) : C0L S = C0L T := by simp only [C0L, CR, cpuL, h, hm]
lemma C0A_congr (h : S.L = T.L) (hm : S.mM = T.mM) : C0A S = C0A T := by simp only [C0A, cpuL, h, hm]
lemma CmuA_congr (h : S.L = T.L) : CmuA S = CmuA T := by simp only [CmuA, h]

lemma vwKy_congr (h : S.L = T.L) (hm : S.mM = T.mM) (N : ℕ) (δ : ℝ) : vwKy S N δ = vwKy T N δ := by
  unfold vwKy
  rw [commK_congr h hm, mtK_congr h hm, C0L_congr h hm, C0A_congr h hm, CmuA_congr h, h]

lemma vwKC_congr (h : S.L = T.L) (hm : S.mM = T.mM) (δ : ℝ) : vwKC S δ = vwKC T δ := by
  simp only [vwKC, h, hm]

lemma vwCR_congr (h : S.L = T.L) (RW N : ℕ) (δ BD BP : ℝ) : vwCR S RW N δ BD BP = vwCR T RW N δ BD BP := by
  simp only [vwCR, CoreLean.SFBounds.c1_congr h, h]

lemma vwCL_congr (h : S.L = T.L) (RW N : ℕ) (δ BD BP BG : ℝ) :
    vwCL S RW N δ BD BP BG = vwCL T RW N δ BD BP BG := by
  simp only [vwCL, vwCR_congr h, CoreLean.SFBounds.c1_congr h, h]

lemma vwBx_congr (h : S.L = T.L) (hm : S.mM = T.mM) (RW N : ℕ) (δ BD BP BG Bt : ℝ) :
    vwBx S RW N δ BD BP BG Bt = vwBx T RW N δ BD BP BG Bt := by
  simp only [vwBx, vwCL_congr h, vwKC_congr h hm]

lemma vwgC_congr (h : S.L = T.L) (RW : ℕ) (δ Bx By : ℝ) : vwgC S RW δ Bx By = vwgC T RW δ Bx By := by
  simp only [vwgC, CoreLean.SFBounds.c1_congr h, h]

end Congr

lemma vwgC_smul (S : SeqDom) (RW : ℕ) (δ Bx K γ : ℝ) : vwgC S RW δ Bx (γ * K) = γ * vwgC S RW δ Bx K := by
  simp only [vwgC]
  ring

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

variable {G : GaugeGroup N} (hG : G.LieInput) (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- The frames of the small configurations on `□̃⁹` (the hypothesis of the families of one cube). -/
def vwFrameHyp (G : GaugeGroup N) (c : ℝ) : Prop :=
  ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ QSmall G c 9 q →
    ∃ V : Config N (SequenceAverages.N0 S), (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x) ∧
      ∀ y : Bp S, VectorBlockTransports S V y 2

section Fams

variable {RW : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {c γ : ℝ} (hc : 640 * c ≤ 1) (hγ : 0 ≤ γ)
  (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  (hL4 : 4 ≤ S.L) {δ : ℝ} (hδ : 0 ≤ δ)
  {ωQ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
  (hωQ : ∀ q, (ωQ q).cubes = [(q.1, 0)])

include hβ0 hβ1 hγ hM3 hLT hRM3 hδ hωQ in
lemma vw_fam_M (hFr : vwFrameHyp hD G c) : ∃ b, IsWalkFamily G (fieldKind β) (divKind β)
    (QvT (hM := hM) (hR := hR) (N := N) G c γ β) (γ * vwKy S N δ) (-2) δ ωQ b
    (fun q Φ => LinearMap.toContinuousLinearMap (MopL hD q.1 Φ)) :=
  ⟨_, (M_family hD hM3 hLT hRM3 RW hβ0 hβ1 hγ hδ hFr ωQ hωQ).mono_const (by
    calc _ = γ * (Real.exp (δ * (4 * S.L * (2 + (S.L : ℝ) ^ 2))) * (2 * commK S * (S.L : ℝ) ^ 2 + mtK S)) := by
          ring
      _ ≤ γ * vwKy S N δ := mul_le_mul_of_nonneg_left (le_max_left _ _) hγ)⟩

include hβ0 hβ1 hγ hM3 hLT hRM3 hδ hωQ in
lemma vw_fam_N (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (hFr : vwFrameHyp hD G c) :
    ∃ b, IsWalkFamily G (fieldKind β) (divKind β)
    (QvT (hM := hM) (hR := hR) (N := N) G c γ β) (γ * vwKy S N δ) (-2) δ ωQ b
    (fun q Φ => LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2)))) :=
  ⟨_, (Np_family hG hD hGc hconn hM3 hLT hRM3 RW hβ0 hβ1 hγ hδ (-(I / 2)) hFr ωQ hωQ).mono_const (by
    calc _ = γ * (Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) *
          (Real.sqrt N * (‖-(I / 2)‖ * commK S * (S.L : ℝ) ^ 2))) := by ring
      _ ≤ γ * vwKy S N δ := mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) hγ)⟩

include hc hγ hM3 hRM3 hL4 hδ hωQ in
lemma vw_fam_X0 : ∃ b, IsWalkFamily G (fieldLapKind β) sourceKind
    (QvT (hM := hM) (hR := hR) (N := N) G c γ β) (γ * vwKy S N δ) (-3) δ ωQ b
    (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ))) :=
  ⟨_, ((L0L_family hD hG hc hM3 hRM3 hL4 RW β hγ hδ ωQ hωQ).comp_left (piL hG S) (Real.sqrt_nonneg _)
    (pi_blk hG) (sourceKind_isBlockNorm (N := N) (S := S)).nonneg (pi_act hG)).mono_const (by
    calc _ = γ * (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * C0L S)) := by ring
      _ ≤ γ * vwKy S N δ :=
        mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hγ)⟩

include hc hγ hM3 hRM3 hL4 hδ hωQ in
lemma vw_fam_Xm (μ : Fin 4) : ∃ b, IsWalkFamily G (fieldLapKind β) sourceKind
    (QvT (hM := hM) (hR := hR) (N := N) G c γ β) (γ * vwKy S N δ) (-2) δ ωQ b
    (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ))) :=
  ⟨_, ((LmuL_family hD hG hc hM3 hRM3 hL4 RW β hγ hδ ωQ hωQ μ).comp_left (piL hG S) (Real.sqrt_nonneg _)
    (pi_blk hG) (sourceKind_isBlockNorm (N := N) (S := S)).nonneg (pi_act hG)).mono_const (by
    calc _ = γ * (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * C0A S)) := by ring
      _ ≤ γ * vwKy S N δ := mul_le_mul_of_nonneg_left
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hγ)⟩

include hc hγ hM3 hRM3 hL4 hδ hωQ in
lemma vw_fam_A0 : ∃ b, IsWalkFamily G (fieldKind1 β) sourceKind
    (QvT (hM := hM) (hR := hR) (N := N) G c γ β) (γ * vwKy S N δ) (-2) δ ωQ b
    (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ))) :=
  ⟨_, ((L0A_family hD hG hc hM3 hRM3 hL4 RW β hγ hδ ωQ hωQ).comp_left (piL hG S) (Real.sqrt_nonneg _)
    (pi_blk hG) (sourceKind_isBlockNorm (N := N) (S := S)).nonneg (pi_act hG)).mono_const (by
    calc _ = γ * (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * C0A S)) := by ring
      _ ≤ γ * vwKy S N δ := mul_le_mul_of_nonneg_left
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hγ)⟩

include hc hγ hM3 hRM3 hL4 hδ hωQ in
lemma vw_fam_Am (μ : Fin 4) : ∃ b, IsWalkFamily G (fieldKind1 β) sourceKind
    (QvT (hM := hM) (hR := hR) (N := N) G c γ β) (γ * vwKy S N δ) (-1) δ ωQ b
    (fun q Φ => (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ))) :=
  ⟨_, ((LmuA_family hD hG hc hM3 hRM3 hL4 RW β hγ hδ ωQ hωQ μ).comp_left (piL hG S) (Real.sqrt_nonneg _)
    (pi_blk hG) (sourceKind_isBlockNorm (N := N) (S := S)).nonneg (pi_act hG)).mono_const (by
    calc _ = γ * (Real.sqrt N * (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * CmuA S)) := by ring
      _ ≤ γ * vwKy S N δ := mul_le_mul_of_nonneg_left
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) hγ)⟩

end Fams

/-- `λ` depends on the quadruple through `𝐔` only. -/
lemma vw_lamD_reset (Φ : Quad S N) : lamD hG DD Φ.reset = lamD hG DD Φ := by
  simp only [lamD, gaugeFunctionFor, quadData, Quad.reset]

/-- The terms (b) `𝒮_□ = h²_□` of one cube (`Sfac_family`). -/
abbrev vwSq : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → Quad S N → F0 →L[ℂ] F0 :=
  fun q _ => LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1))

/-- **The terms of the family of `lem:vertex-walks`(ii)** from the families of `D^*_𝐔`, `P`, `G_a` and of the
transposed walks: `vwiiK` with the family of `λ` (`vwLK`) and of `P`, both reset to `(𝐔, 0, 0, 0)`. -/
abbrev vwPK {RW : ℕ} {ID IP IG IT : Type} {ωD : ID → RWalk hD RW} {ωP : IP → RWalk hD RW}
    {ωQ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW} {ωG : IG → RWalk hD RW}
    {ωT : IT → RWalk hD RW} (KD : ID → Quad S N → F1 →L[ℂ] F0) (KP : IP → Quad S N → F0 →L[ℂ] F0)
    (KG : IG → Quad S N → F0 →L[ℂ] F0) (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) :=
  vwiiK hG hD (ωΛ := vwLW ωD ωP ωQ ωG) (ωQ := ωQ) (ωT := ωT) (ωP := ωP)
    (fun ι Φ => vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωQ) (ωG := ωG) KD KP (vwSq hD) KG ι Φ.reset) W
    (fun ι Φ => KP ι Φ.reset)

/-- **`lem:vertex-walks` on one sequence.** -/
theorem vw_perS (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (h0 : (0 : Mat) ∈ G.lieC)
    {RW : ℕ} (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {c γ : ℝ} (hc : 640 * c ≤ 1) (hγ : 0 < γ)
    (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ RM) (hL4 : 4 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 7 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (hFr : vwFrameHyp hD G c)
    {ωQ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    (hωQ : ∀ q, (ωQ q).cubes = [(q.1, 0)])
    {good : Quad S N → Prop}
    (hP : ∀ Φ, good Φ → Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G c γ β) Set.univ Φ)
    (hgood : ∀ Φ, good Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))) ∧ UnitMD S hG (quadData DD Φ) ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧
      ∀ x, Φ.ψ x ∈ G.lieC)
    (hreset : ∀ Φ, good Φ → good Φ.reset)
    {BD BP BG Bt : ℝ} {ID IP IG : Type}
    {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → F1 →L[ℂ] F0}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F0 →L[ℂ] F0}
    (hDf : IsWalkFamily G (fieldKind1 β) sourceKind (QvT (hM := hM) (hR := hR) (N := N) G c γ β) BD 0 δ ωD bD KD)
    (hPf : IsWalkFamily G sourceKind (fieldKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β) BP (-1) δ ωP bP KP)
    (hGf : IsWalkFamily G sourceKind (fieldLapKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β) BG 1 δ ωG bG KG)
    (eD : ∀ Φ, good Φ → IsWalkExpansion KD Φ (cutDsOp N hD Φ.U))
    (eP : ∀ Φ, good Φ → IsWalkExpansion KP Φ
      (LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)))
    (eG : ∀ Φ, good Φ → IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (Gaop ΩD Φ.U)))
    {IT : Type} {ωT : IT → RWalk hD RW} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    {b2 b4 : IT → ℝ} {b3 : Fin 4 → IT → ℝ}
    (hT2 : IsWalkFamily G sourceKind (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β) Bt 1 δ ωT b2
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U))))
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β) Bt 0 δ ωT
      (b3 μ) (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))))
    (hT4 : IsWalkFamily G (divKind β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β) Bt 0 δ ωT b4
      (fun j Φ => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
        (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC))
    (eT2 : ∀ Φ, good Φ → IsWalkExpansion (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U))) Φ
      (embC (LinearMap.toContinuousLinearMap (Gaop ΩD Φ.U))))
    (eT3 : ∀ μ Φ, good Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))))
    (eT4 : ∀ Φ, good Φ → ∀ s : E3, s.1 = 0 → s.2.2 = 0 →
      HasSum (fun j => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
        (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC s)
        (embC ((LinearMap.toContinuousLinearMap (Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD)).comp
          (LinearMap.toContinuousLinearMap (LapM Φ.U))) s.2.1)) :
    (∃ b : vwRI ωD ωP ωQ → ℝ,
      IsWalkFamily G (fieldKind1 β) sourceKind (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
        (vwCR S RW N δ BD BP) 0 (δ / 4) (vwRW ωD ωP ωQ) b
        (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωQ) KD KP (vwSq hD)) ∧
      ∀ Φ, good Φ → IsWalkExpansion (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωQ) KD KP (vwSq hD)) Φ (LinearMap.toContinuousLinearMap
        (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD ∘ₗ Ds1L (aC S) Φ.U))) ∧
    (∃ b : vwLI ωD ωP ωQ ωG → ℝ,
      IsWalkFamily G (fieldKind1 β) (fieldLapKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
        (vwCL S RW N δ BD BP BG) 1 (δ / 8) (vwLW ωD ωP ωQ ωG) b
        (vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωQ) (ωG := ωG) KD KP (vwSq hD) KG) ∧
      ∀ Φ, good Φ → IsWalkExpansion (vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωQ) (ωG := ωG) KD KP (vwSq hD) KG) Φ (LinearMap.toContinuousLinearMap (lamD hG DD Φ))) ∧
    ∃ b : vwgI (vwLW ωD ωP ωQ ωG) ωQ ωT ωP → ℝ,
      let sA := fun (Φ : Quad S N) (A : F1) =>
        ((fun μ ν x => Complex.I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x) :
            Form2 N (SequenceAverages.N0 S)),
          (vwPsi hG hD Φ A : Form0 N (SequenceAverages.N0 S)), (1 / 2 : ℂ) • vwMt hG hD Φ A)
      IsWalkFamily G (fieldKind1 β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
        (γ * vwgC S RW (δ / 8) (vwBx S RW N δ BD BP BG Bt) (vwKy S N (δ / 8))) (-1) (δ / 2 ^ 8) (vwgW (vwLW ωD ωP ωQ ωG) ωQ ωT ωP) b
        (vwPK hG hD (ωD := ωD) (ωP := ωP) (ωQ := ωQ) (ωG := ωG) (ωT := ωT) KD KP KG W) ∧
      (∀ Φ, good Φ → ∀ A, HasSum (fun ι => (vwPK hG hD (ωD := ωD) (ωP := ωP) (ωQ := ωQ) (ωG := ωG) (ωT := ωT) KD KP KG W) ι Φ A) (sA Φ A)) ∧
      (∀ Φ, good Φ → ∀ A, piF1 hG DD A = A → fSource Φ.U (sA Φ A) = deltaPiD hG DD Φ A) ∧
      ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Φ.J = Φ'.J → (∀ μ x, Φ.U μ x ∈ G.complexified) →
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) →
        ∀ A, fSource Φ.U ((vwPK hG hD (ωD := ωD) (ωP := ωP) (ωQ := ωQ) (ωG := ωG) (ωT := ωT) KD KP KG W) ι Φ A) = fSource Φ.U ((vwPK hG hD (ωD := ωD) (ωP := ωP) (ωQ := ωQ) (ωG := ωG) (ωT := ωT) KD KP KG W) ι Φ' A) := by
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have flk := fieldLapKind_isBlockNorm (N := N) (S := S) β
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have hδ8 : 0 ≤ δ / 8 := by positivity
  have h8 : δ / 8 ≤ δ := by linarith
  set Bx := vwBx S RW N δ BD BP BG Bt with hBx
  set Ky := vwKy S N (δ / 8) with hKy
  have hxCL : vwCL S RW N δ BD BP BG ≤ Bx := le_max_left _ _
  have hxC : vwKC S (δ / 8) ≤ Bx := le_max_of_le_right (le_max_left _ _)
  have hx1 : (1 : ℝ) ≤ Bx := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hxT : Bt ≤ Bx := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hxP : BP ≤ Bx := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hγ0 := hγ.le
  -- (i)
  obtain ⟨⟨b₁, h₁, x₁⟩, b₂, h₂, x₂⟩ := vw_i_perS hG hD β hsep hδ
    (fun k hk => hr k (by omega)) hP (fun Φ h => ⟨(hgood Φ h).1, (hgood Φ h).2.1, (hgood Φ h).2.2.1⟩) hωQ
    hDf hPf hGf eD eP eG
  -- the families of `λ` and `P` reset to `(𝐔, 0, 0, 0)`
  have hΛ := (h₂.reset (QvT_reset c γ β hγ) h0).mono_const hxCL
  have hPr := ((hPf.reset (QvT_reset c γ β hγ) h0).mono_rate sk.nonneg h8).mono_const hxP
  -- the terms of one cube at the rate `δ/8`
  obtain ⟨_, hMf⟩ := vw_fam_M hD hβ0 hβ1 hγ0 hM3 hLT hRM3 hδ8 hωQ hFr
  obtain ⟨_, hNf⟩ := vw_fam_N hG hD hβ0 hβ1 hγ0 hM3 hLT hRM3 hδ8 hωQ hGc hconn hFr
  obtain ⟨_, hX0⟩ := vw_fam_X0 hG hD (β := β) hc hγ0 hM3 hRM3 hL4 hδ8 hωQ
  choose bXm hXm using fun μ => vw_fam_Xm hG hD (β := β) hc hγ0 hM3 hRM3 hL4 hδ8 hωQ μ
  obtain ⟨_, hA0⟩ := vw_fam_A0 hG hD (β := β) hc hγ0 hM3 hRM3 hL4 hδ8 hωQ
  choose bAm hAm using fun μ => vw_fam_Am hG hD (β := β) hc hγ0 hM3 hRM3 hL4 hδ8 hωQ μ
  have hCf := (C_family hD hM3 hLT hRM3 RW hβ0 hβ1 γ hδ8 hFr ωQ hωQ).mono_const hxC
  have hSf := (Sdiv_family hD RW (G := G) (QvT (hM := hM) (hR := hR) (N := N) G c γ β) β hδ8 ωQ hωQ).mono_const hx1
  -- the transposed walks at the rate `δ/8`
  have hT2' := (hT2.mono_rate sk.nonneg h8).mono_const hxT
  have hT3' := fun μ => ((hT3 μ).mono_rate sk.nonneg h8).mono_const hxT
  have hT4' := (hT4.mono_rate dk.nonneg h8).mono_const hxT
  have hr8 : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (δ / 8 / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δ / 8 / 2 ^ k * RM := fun k hk => by
    have e : δ / 8 / 2 ^ k = δ / 2 ^ (k + 3) := by rw [pow_add]; ring
    rw [e]
    exact hr (k + 3) (by omega)
  obtain ⟨b, hfam, hexp, hid, hJ⟩ := vw_ii_perS hG hD (Bx := Bx) (By := γ * Ky) (KΛ := fun ι Φ => vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωQ) (ωG := ωG) KD KP (vwSq hD) KG ι Φ.reset)
    (KP := fun ι Φ => KP ι Φ.reset) β hsep (by positivity : 0 < δ / 8) hr8 hP
    hgood hΛ (fun ι Φ Φ₂ h => by simp only [Quad.reset, h]) (fun Φ hΦ => by have h := (x₂ Φ.reset (hreset Φ hΦ)).reset; rw [vw_lamD_reset] at h; exact h)
    hMf hNf hX0 hXm hA0 hAm hCf hSf W hT2' hT3' hT4' eT2 eT3 eT4 hPr
    (fun ι Φ Φ₂ h => by simp only [Quad.reset, h]) (fun Φ hΦ => (eP Φ.reset (hreset Φ hΦ)).reset)
  refine ⟨⟨b₁, h₁, x₁⟩, ⟨b₂, h₂, x₂⟩, b,
    hfam.congr_params (vwgC_smul S RW (δ / 8) Bx Ky γ) rfl (by ring), hexp, hid, hJ⟩

end WalkFamilies
end CoreLean

end
