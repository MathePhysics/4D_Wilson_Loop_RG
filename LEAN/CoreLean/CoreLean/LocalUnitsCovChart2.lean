module

public import CoreLean.LocalUnitsCovChart

@[expose] public section

/-! # `thm:propagators`(iii) for the Dirichlet operators with the cone conditions at both configurations

The chain of `SFDirichletCov` (`blockInvD`, `P_D`, `R_D`, `Q^*𝖺Q`, `Δ_{𝖺,D}`, `G_D`) with the cone conditions of `Q'` and
`Q` at `U` and at `U^u` (`SFCov.ChartBoth`, `QGood1` at both) in place of `‖Ad_u‖ ≤ 2`. -/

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

/-- The cone conditions of `Q` at both configurations, at every layer bond. -/
def GoodBoth (U : Config N NF) (u : Site NF → GLN) : Prop :=
  ∀ c : SequenceIndex.LBond S,
    SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k U c.1.1 c.1.2.2 (SequenceAverages.crd S c.1.1 c.1.2.1) ∧
      SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (SequenceAverages.crd S c.1.1 c.1.2.1)

/-- **The block inverse on `𝐁_D`** with the cone conditions at both configurations. -/
theorem blockInvD_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified) (hYc : SFCov.ChartBoth S U u)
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
    (SFCov.Mop_gauge_chart S hG U u huG hYc aa ΩD) μ

/-- **`P_D`** with the cone conditions at both configurations. -/
theorem PsD_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified) (hYc : SFCov.ChartBoth S U u)
    (aa : ℝ) (ΩD : Set (Site NF)) (lam : Form0 N NF) :
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  simp only [PsD, CompressedInverse.Xop_apply]
  rw [SFCov.Gp_gauge_chart S hG U u huG hYc]
  have hQ : SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
      (fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x)) =
      fun y => Ad (SFCov.uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam) y) :=
    funext fun y => SFCov.Qpseq_gauge_chart S U u _ y (hYc y).1 (hYc y).2
  rw [hQ, blockInvD_gauge_chart S hG U u huG hYc aa ΩD, SFCov.QpseqStar_gauge_chart S U u hYc,
    SFCov.Gp_gauge_chart S hG U u huG hYc]

/-- **`R_D = π_D − P_D`** with the cone conditions at both configurations. -/
theorem RsD_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified) (hYc : SFCov.ChartBoth S U u)
    (aa : ℝ) (ΩD : Set (Site NF)) (lam : Form0 N NF) :
    RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  simp only [RsD, CompressedInverse.Rop, LinearMap.sub_apply]
  have hP := PsD_gauge_chart S hG U u huG hYc aa ΩD lam
  simp only [PsD] at hP
  rw [hP]
  funext x
  simp only [Pi.sub_apply, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, Ad_sub]
  by_cases hx : x ∈ ΩD
  · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
  · simp only [Set.indicator_of_notMem hx]
    have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
    rw [this]

/-- **The constraint operator `Q^*𝖺Q`** with the cone conditions of `Q` at both configurations. -/
theorem constraintOp_gauge_chart [NeZero N] (U : Config N NF) (u : Site NF → GLN)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l) (hgc : GoodBoth S U u)
    (aa : ℂ) (A : Form1 N NF) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa (AdF1 u A) =
      AdF1 u (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A) := by
  have hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) =
      fun c => Ad (SFCov.uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c) :=
    funext fun c => SFCov.Qseq_gauge_chart S U u (fun l _ => hn l) A c (hgc c).1 (hgc c).2
  show SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
      (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
        (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A))) = _
  rw [hQ]
  have hW : ConcretePairing.mulW (fun c : SequenceIndex.LBond S => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (fun c => Ad (SFCov.uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c)) =
      fun c => Ad (SFCov.uC S u c) (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
        (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A) c) := by
    funext c
    simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_smul]
  rw [hW, WalkFamilies.QseqStar_gauge_of U u hn _ fun c _ => hgc c]
  rfl

/-- **`Δ_{𝖺,D} = Δ(U) + DR_DD^* + Q^*𝖺Q`** with the cone conditions at both configurations. -/
theorem DeltaAD_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hgc : GoodBoth S U u) (hYc : SFCov.ChartBoth S U u)
    (aa : ℝ) (ΩD : Set (Site NF)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha * SFCov.AdL1 S u =
      SFCov.AdL1 S u * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha := by
  refine LinearMap.ext fun A => ?_
  simp only [Module.End.mul_apply, DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, SFCov.AdL1_apply]
  rw [constraintOp_gauge_chart S U u hn hgc (aa : ℂ) A]
  have h1 : hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha (U.gauge u) (AdF1 u A) =
      AdF1 u (hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha U A) :=
    SFCov.hessOp_gauge _ hG ha A U u huG
  rw [h1, SequenceOperators.Ds1L_apply, Ds1_gauge]
  have h2 := RsD_gauge_chart S hG U u huG hYc aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)
  rw [show (AdF0 u (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) =
      fun z => Ad (u z) (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A z) from rfl, h2,
    SequenceOperators.D0L_apply,
    show (fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD
      (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A) x)) = AdF0 u (RsD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) U aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) from rfl, D0_gauge,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]

/-- **`thm:propagators`(iii) for `G_D`** with the cone conditions at both configurations. -/
theorem GsD_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (u : Site NF → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    (hgc : GoodBoth S U u) (hYc : SFCov.ChartBoth S U u)
    (aa : ℝ) (ΩD : Set (Site NF)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) (A : Form1 N NF) :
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
    (DeltaAD_gauge_chart S hG U u huG hn hgc hYc aa ΩD ha) A

end SFBounds
end CoreLean

end
