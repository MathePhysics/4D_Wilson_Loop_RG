/-
`thm:propagators`(iii) for the operators of a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the
compression `π_B` onto the functions on `𝐁_D` commutes with `Ad_{u_𝐁}` (the condition `y ∈ 𝐁_D` does not depend on
the configuration, and `π` commutes with `Ad_u` for `u` with values in `G^c`), so the block inverse on `𝐁_D`, `P_D`,
`R_D`, `Δ_{𝖺,D}` and `G_D` are covariant under the hypotheses of the torus (`*_gauge_loc` of `SFCovarianceLoc`,
`SFCovarianceLoc1`); at a small field these hold by `QGood_torus` and `QGood1_torus`.

* `piB_AdLB`, `blockInvD_gauge_loc`, `PsD_gauge_loc`, `RsD_gauge_loc`, `DeltaAD_gauge_loc`, `GsD_gauge_loc`;
* `cov0_dir`, `cov1_dir`.
-/
module

public import CoreLean.SFCovDischarge
public import CoreLean.SFDirichletOps

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths
  RegularAverages BlockPaths AxialStraightLattice AxialReference

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- `π_B` commutes with `Ad_{u_𝐁}` for `u` with values in `G^c`. -/
lemma piB_AdLB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site NF)) (u : Site NF → GLN)
    (huG : ∀ x, u x ∈ G.complexified) : piB S hG ΩD * SFCov.AdLB S u = SFCov.AdLB S u * piB S hG ΩD := by
  refine LinearMap.ext fun μ => ?_
  funext y
  simp only [Module.End.mul_apply, SFCov.AdLB_apply, piB_apply]
  split_ifs
  · exact proj_Ad hG (huG _) _
  · simpa using (Ad_smul (SFCov.uB S u y) (0 : ℂ) (0 : Mat)).symm

/-- **`thm:propagators`(iii), the block inverse on `𝐁_D`**. -/
theorem blockInvD_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, SFCov.QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site NF)) (μ : SequenceIndex.BPt S → Mat) :
    CompressedInverse.cinv (piB S hG ΩD)
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD)
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U)) μ y) :=
  SFCov.cinv_conj (piB S hG ΩD) _ _ (SFCov.AdLB S u) (SFCov.AdLB S (fun x => (u x)⁻¹))
    (SFCov.AdLB_mul_inv S u) (SFCov.AdLB_inv_mul S u) (piB_AdLB S hG ΩD u huG)
    (SFCov.Mop_gauge_loc S hG U u huG hu hY aa ΩD) μ

/-- **`thm:propagators`(iii) for `P_D`**: `P_D(U^u)Ad_u = Ad_uP_D(U)`. -/
theorem PsD_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, SFCov.QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site NF)) (lam : Form0 N NF) :
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  simp only [PsD, CompressedInverse.Xop_apply]
  rw [SFCov.Gp_gauge_loc S hG U u huG hu hY]
  have hQ : SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
      (fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x)) =
      fun y => Ad (SFCov.uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam) y) :=
    funext fun y => SFCov.Qpseq_gauge_loc S U u hu hY _ y
  rw [hQ, blockInvD_gauge_loc S hG U u huG hu hY aa ΩD, SFCov.QpseqStar_gauge_loc S U u hu hY,
    SFCov.Gp_gauge_loc S hG U u huG hu hY]

/-- **`thm:propagators`(iii) for `R_D = π_D - P_D`**. -/
theorem RsD_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, SFCov.QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site NF)) (lam : Form0 N NF) :
    RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  simp only [RsD, CompressedInverse.Rop, LinearMap.sub_apply]
  have hP := PsD_gauge_loc S hG U u huG hu hY aa ΩD lam
  simp only [PsD] at hP
  rw [hP]
  funext x
  simp only [Pi.sub_apply, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, Ad_sub]
  by_cases hx : x ∈ ΩD
  · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
  · simp only [Set.indicator_of_notMem hx]
    have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
    rw [this]

/-- **The covariance of `Δ_{𝖺,D} = Δ(U) + DR_DD^* + Q^*𝖺Q`**. -/
theorem DeltaAD_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (hY : ∀ y : SequenceIndex.BPt S, SFCov.QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site NF)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha * SFCov.AdL1 S u =
      SFCov.AdL1 S u * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha := by
  refine LinearMap.ext fun A => ?_
  simp only [Module.End.mul_apply, DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, SFCov.AdL1_apply]
  rw [SFCov.constraintOp_gauge_loc S U u hu hn hg (aa : ℂ) A]
  have h1 : hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha (U.gauge u) (AdF1 u A) =
      AdF1 u (hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha U A) :=
    SFCov.hessOp_gauge _ hG ha A U u huG
  rw [h1, SequenceOperators.Ds1L_apply, Ds1_gauge]
  have h2 := RsD_gauge_loc S hG U u huG hu hY aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)
  rw [show (AdF0 u (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) =
      fun z => Ad (u z) (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A z) from rfl, h2,
    SequenceOperators.D0L_apply,
    show (fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD
      (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A) x)) = AdF0 u (RsD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) U aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) from rfl, D0_gauge,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]

/-- **`thm:propagators`(iii) for `G_D`**: `G_D(U^u)Ad_u = Ad_uG_D(U)`. -/
theorem GsD_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hg : ∀ c : SequenceIndex.LBond S, SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (hY : ∀ y : SequenceIndex.BPt S, SFCov.QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site NF)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (A : Form1 N NF) :
    GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha (AdF1 u A) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha A) := by
  have hPA : SequenceOperators.piF1 hG ΩD * SFCov.AdL1 S u = SFCov.AdL1 S u * SequenceOperators.piF1 hG ΩD := by
    refine LinearMap.ext fun (B : Form1 N NF) => ?_
    funext μ x
    simp only [Module.End.mul_apply, SFCov.AdL1_apply, AdF1, SequenceOperators.piF1, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases hx : x ∈ SequenceOperators.bondsOf ΩD μ
    · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
    · simp only [Set.indicator_of_notMem hx]
      have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
      rw [this]
  exact SFCov.cinv_conj (SequenceOperators.piF1 hG ΩD) _ _ (SFCov.AdL1 S u)
    (SFCov.AdL1 S (fun x => (u x)⁻¹)) (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u) hPA
    (DeltaAD_gauge_loc S hG U u huG hu hn hg hY aa ΩD ha) A

/-- **`thm:small-field`(iii) for a Dirichlet domain, `G'`, `P_D`, `R_D` and the block inverse on `𝐁_D`**: there is
`c > 0` such that for a regular field `X` with `α₁L ≤ c` these operators at `e^{iX}` are covariant under a gauge
transformation `u` with values in `G^c`, bounded on `Ad`. -/
theorem cov0_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified)
      (hu : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site NF)),
      (∀ lam : Site NF → Mat,
        SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun z => Ad (u z) (lam z)) =
        fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD lam x)) ∧
      (∀ lam : Site NF → Mat,
        PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun z => Ad (u z) (lam z)) =
        fun x => Ad (u x) (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD lam x)) ∧
      (∀ lam : Site NF → Mat,
        RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun z => Ad (u z) (lam z)) =
        fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD lam x)) ∧
      (∀ μ : SequenceIndex.BPt S → Mat,
        blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun y => Ad (SFCov.uB S u y) (μ y)) =
        fun y => Ad (SFCov.uB S u y) (blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD μ y)) := by
  obtain ⟨c, hc, hQ⟩ := QGood_torus h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X α₁ hX hα0 hαc u huG hu aa ΩD => ?_⟩
  subst hSL
  have hY := hQ S rfl hRM hn hX hα0 hαc
  exact ⟨SFCov.Gp_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD, PsD_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD,
    RsD_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD, blockInvD_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD⟩

/-- **`thm:small-field`(iii) for a Dirichlet domain, `G_D` and `Δ_{𝖺,D}`**: there is `c > 0` such that for a regular
field `X` with `α₁L ≤ c`, `G_D` and `Δ_{𝖺,D}` at `e^{iX}` are covariant under a gauge transformation `u` with values in
`G^c`, bounded on `Ad`. -/
theorem cov1_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified)
      (hu : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site NF))
      (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      (∀ A : Form1 N NF,
        GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD ha (AdF1 u A) =
          AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha A)) ∧
      DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD ha * SFCov.AdL1 S u =
        SFCov.AdL1 S u * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha := by
  obtain ⟨c, hc, hQ⟩ := QGood_torus h₀ hh₀ G hGc hN
  obtain ⟨c', hc', hQ1⟩ := QGood1_torus h₀ hh₀ G hGc hN
  refine ⟨min c c', lt_min hc hc', fun S hSL hRM hn X α₁ hX hα0 hαc u huG hu aa ΩD ha => ?_⟩
  subst hSL
  have hY := hQ S rfl hRM hn hX hα0 (hαc.trans (min_le_left _ _))
  have hg := hQ1 S rfl hRM hn hX hα0 (hαc.trans (min_le_right _ _))
  exact ⟨fun A => GsD_gauge_loc S hG (cfgX X) u huG hu hn hg hY aa ΩD ha A,
    DeltaAD_gauge_loc S hG (cfgX X) u huG hu hn hg hY aa ΩD ha⟩

/-- **`thm:small-field`(iii) for `Δ'_𝖺` and `Q'G'²Q'^*`**: there is `c > 0` such that for a regular field `X` with
`α₁L ≤ c`, `Δ'_𝖺` and `Q'G'²Q'^*` at `e^{iX}` are covariant under a gauge transformation `u` with values in `G^c`,
bounded on `Ad` (the inputs of the existence and the positivity at the transforms). -/
theorem cov2_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified)
      (hu : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site NF)),
      SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa * SFCov.AdL0 S u =
        SFCov.AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ∧
      CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u)) * SFCov.AdLB S u =
        SFCov.AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat))
          (cfgX X) aa ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X)) := by
  obtain ⟨c, hc, hQ⟩ := QGood_torus h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X α₁ hX hα0 hαc u huG hu aa ΩD => ?_⟩
  subst hSL
  have hY := hQ S rfl hRM hn hX hα0 hαc
  exact ⟨SFCov.DeltaP_gauge_loc S (cfgX X) u hu hY aa, SFCov.Mop_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD⟩

end SFBounds
end CoreLean

end
