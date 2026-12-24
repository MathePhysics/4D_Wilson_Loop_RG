module

public import CoreLean.SFDirichletSymm
public import CoreLean.PairCurrentVertex

@[expose] public section

/-! The scalar gauge function and its coarse compression on a Dirichlet domain. -/

namespace CoreLean.PairConcrete

open Lattices SequenceAverages SequenceOperators SequenceIndex CompressedInverse
  SequenceSymmetry SFBounds ConcretePairing CriticalSequence

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ZeroForm" => Form0 N (SequenceAverages.N0 S)
local notation "OneForm" => Form1 N (SequenceAverages.N0 S)
-- The scale-zero row of the averaged inverse is zero outside the domain.
/-- The all-sites coarse inverse used for the torus is singular on a
Dirichlet domain with a scale-zero determining site outside it and a
nonzero complexified Lie algebra. -/
theorem all_sites_coarse_inverse_singular {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (b : BPt S) (hb : b.1.1 = 0) (hOut : ptOfBP S b ∉ d.ΩD)
    (Z : Mat) (hZ : Z ∈ G.lieC) (hNZ : Z ≠ 0) : ¬ UnitM' S hG d := by
  classical
  let P := piFun hG (BPt S)
  let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let Q := Qpseq S d.inN d.log d.U
  let Qs := QpseqStar S d.inN d.log d.U
  let M := Mop F Q Qs
  have hF (u : ZeroForm) : F u (ptOfBP S b) = 0 := by
    have h := congrFun (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log u).1 (ptOfBP S b)
    simpa [piF0, hOut, F] using h.symm
  have hzero (u : BPt S → Mat) : M u b = 0 := by
    change Qpseq S d.inN d.log d.U (F (F (Qs u))) b = 0
    rw [Qpseq_scale_zero S _ _ _ _ b hb]
    exact hF _
  intro hu
  have hUnit : IsUnit (ckern P M) := hu
  let μ : BPt S → Mat := Pi.single b Z
  obtain ⟨ν, hν⟩ := ((Module.End.isUnit_iff _).mp hUnit).2 μ
  have hp := congrArg P hν
  change P (ckern P M ν) = P μ at hp
  rw [P_ckern (piFun_idem hG _)] at hp
  have h := congrFun hp b
  change piProj hG (M (P ν) b) = piProj hG (μ b) at h
  have h0 : piProj hG (0 : Mat) = 0 := RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
  rw [hzero, h0] at h
  have hAt : μ b = Z := by simp [μ]
  rw [hAt, RelativeAverage.piProj_self hG hZ] at h
  exact hNZ h.symm

/-- The wide-domain gauge function uses the inverse restricted to the
determining blocks contained in the Dirichlet domain. -/
def dirichletGaugeFunction {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) :
    OneForm →ₗ[ℂ] ZeroForm :=
  gaugeFunctionFor S hG d (RsD S hG d.inN d.log d.U d.aa d.ΩD)

/-- The coarse average of the Dirichlet gauge function vanishes on the
supported determining sites. -/
theorem dirichletGaugeFunction_average {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK : UnitMD S hG d) (A : OneForm) :
    piB S hG d.ΩD (Qpseq S d.inN d.log d.U (dirichletGaugeFunction S hG d A)) = 0 :=
  Q_G_Rop (cinv_P (piF0_idem hG d.ΩD)) (piB_idem S hG d.ΩD) hK (Ds1L (aC S) d.U A)

/-- The Dirichlet remainder projection is idempotent once its supported
coarse inverse exists. -/
theorem dirichlet_Rs_idem {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) (hK : UnitMD S hG d)
    (f : ZeroForm) :
    RsD S hG d.inN d.log d.U d.aa d.ΩD (RsD S hG d.inN d.log d.U d.aa d.ΩD f) =
      RsD S hG d.inN d.log d.U d.aa d.ΩD f :=
  Rop_idem (piF0_idem hG d.ΩD) (P_cinv (piF0_idem hG d.ΩD)) (cinv_P (piF0_idem hG d.ΩD))
    (piB_idem S hG d.ΩD) hK f

/-- On the torus the Dirichlet gauge function agrees with the original gauge function. -/
theorem dirichletGaugeFunction_torus {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hΩ : d.ΩD = Set.univ) : dirichletGaugeFunction S hG d = lamL S hG d := by
  rw [dirichletGaugeFunction, gaugeFunctionFor, lamL, hΩ, RsD_univ]

/-- On a scalar Green response the Dirichlet remainder is the response
minus its supported coarse projection. -/
theorem dirichlet_scalar_response_split {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (f : ZeroForm) :
    RsD S hG d.inN d.log d.U d.aa d.ΩD (Gp S hG d.inN d.log d.U d.aa d.ΩD f) =
      Gp S hG d.inN d.log d.U d.aa d.ΩD f -
        PsD S hG d.inN d.log d.U d.aa d.ΩD (Gp S hG d.inN d.log d.U d.aa d.ΩD f) := by
  change piF0 hG d.ΩD (Gp S hG d.inN d.log d.U d.aa d.ΩD f) - _ = _
  rw [(Gp_supp S hG d.U d.aa d.ΩD d.inN d.log f).1]
  rfl

/-- The first-order correction using the supported Dirichlet gauge function. -/
def dirichletDeltaPi {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Module.End ℂ OneForm :=
  deltaPiFor S d (dirichletGaugeFunction S hG d)

/-- The corrected first-order operator agrees with the original one on the torus. -/
theorem dirichletDeltaPi_torus {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hΩ : d.ΩD = Set.univ) : dirichletDeltaPi S hG d = DeltaPi S hG d := by
  rw [dirichletDeltaPi, dirichletGaugeFunction_torus S hG d hΩ]
  rfl

/-- The first-order vertex formula with the actual supported Dirichlet remainder. -/
theorem dirichletDeltaPi_current_vertex {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d) (A : OneForm) :
    (2 : ℂ) • dirichletDeltaPi S hG d A =
      mVert (aC S) d.U d.J (dirichletGaugeFunction S hG d A) +
      D0L (aC S) d.U (RsD S hG d.inN d.log d.U d.aa d.ΩD
        (Gp S hG d.inN d.log d.U d.aa d.ΩD
          (currentVertexSource S d A (dirichletGaugeFunction S hG d A)))) :=
  deltaPi_current_vertex_for S hG d hK0 _ (RsD_symm S hG d hK0 hKD) A

/-- The Green inverse with the first-order perturbation on the retained
Dirichlet domain. -/
def dirichletGpi {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Module.End ℂ OneForm :=
  cinv (piF1 hG d.ΩD) (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)

/-- At a torus pair the supported perturbation gives the original perturbed inverse. -/
theorem dirichletGpi_torus {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hΩ : d.ΩD = Set.univ) : dirichletGpi S hG d = Gpi S hG d := by
  rw [dirichletGpi, Gpi, dirichletDeltaPi_torus S hG d hΩ]
  change cinv (piF1 hG d.ΩD) (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) -
    DeltaPi S hG d) = cinv (piF1 hG d.ΩD) (DeltaA S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) -
    DeltaPi S hG d)
  rw [hΩ, DeltaAD_univ]

/-- The supported perturbed inverse is symmetric whenever the compressed
inverse exists. -/
theorem dirichletGpi_symm {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d)
    (hKπ : IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)))
    (A B : OneForm) :
    pairForm1 (aC S) (dirichletGpi S hG d A) B = pairForm1 (aC S) A (dirichletGpi S hG d B) := by
  refine cinv_symm _ (piF1_idem hG d.ΩD) (piF1_symm hG d.ΩD _) (fun u v hu hv => ?_) hKπ A B
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, map_sub,
    DAD_symm S hG d hK0 hKD u v hu hv, dirichletDeltaPi, deltaPiFor_symm]

end

end CoreLean.PairConcrete
