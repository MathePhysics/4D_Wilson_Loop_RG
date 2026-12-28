module

public import CoreLean.GridWalkScalar
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The projection `R_D` on site functions

`Q' = R∘Qd` and `Q'^* = Qsd∘extB` (`R∘extB = 1`), and the inverse on the data conjugates to an inverse on the site
functions supported on the points of `𝐁` (`cinv_intertwine` with `extB`), so
`P = G'Q'^*(Q'G'²Q'^*)^{-1}_{Π_B}Q'G' = G'Qsd(Qd G'² Qsd)^{-1}_{Π̃_B}Qd G'` (`Xop_site`), where `Π̃_B = extB Π_B R` acts
on the site functions. If the inverse on the data is not defined, neither is that on the sites, and both vanish. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies LatticePaths SmallFieldDecay SmallFieldBlocks Blocks CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Site

variable (S : SeqDom) [NeZero N]

omit [NeZero N] in
/-- `Q' = R∘Qd`. -/
lemma Qpseq_eq_RQd (U : Config N (SequenceAverages.N0 S)) :
    SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = SFBounds.RpL S ∘ₗ Qd S U := by
  refine LinearMap.ext fun f => ?_
  show _ = SFBounds.RpL S (SFBounds.extBL S (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f))
  rw [SFBounds.RpL_extBL]

omit [NeZero N] in
/-- `Q'^* = Qsd∘extB`. -/
lemma QpseqStar_eq_QsdE (U : Config N (SequenceAverages.N0 S)) :
    SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U = Qsd S U ∘ₗ SFBounds.extBL S := by
  refine LinearMap.ext fun μ => ?_
  show _ = SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U
    (SFBounds.RpL S (SFBounds.extBL S μ))
  rw [SFBounds.RpL_extBL]

/-- **The projection on the data in `Ω_D`, carried to the site functions**: `Π̃_B = extB Π_B R`. -/
def PBs {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Site (SequenceAverages.N0 S))) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  SFBounds.extBL S ∘ₗ SFBounds.piB S hG Ω ∘ₗ SFBounds.RpL S

lemma PBs_idem {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Site (SequenceAverages.N0 S)))
    (f : Site (SequenceAverages.N0 S) → Mat) : PBs S hG Ω (PBs S hG Ω f) = PBs S hG Ω f := by
  show SFBounds.extBL S (SFBounds.piB S hG Ω (SFBounds.RpL S (SFBounds.extBL S (SFBounds.piB S hG Ω
    (SFBounds.RpL S f))))) = SFBounds.extBL S (SFBounds.piB S hG Ω (SFBounds.RpL S f))
  rw [SFBounds.RpL_extBL, SFBounds.piB_idem]

/-- **`P` on the site functions.** -/
theorem Xop_site {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (Gp : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) :
    Xop (SFBounds.piB S hG Ω) Gp (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) =
      Gp ∘ₗ Qsd S U ∘ₗ cinv (PBs S hG Ω) (Qd S U ∘ₗ Gp ∘ₗ Gp ∘ₗ Qsd S U) ∘ₗ Qd S U ∘ₗ Gp := by
  set E := SFBounds.extBL (N := N) S
  set R := SFBounds.RpL (N := N) S
  set PB := SFBounds.piB S hG Ω
  set M := Mop Gp (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
    (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U)
  have hRE : ∀ w, R (E w) = w := fun w => SFBounds.RpL_extBL S w
  have hEQ : ∀ f, E (R (Qd S U f)) = Qd S U f := fun f => by
    show E (R (E _)) = E _
    rw [hRE]
  have hQsdER : ∀ f, Qsd S U (E (R f)) = Qsd S U f := fun f => by
    show SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (R (E (R f))) =
      SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (R f)
    rw [hRE]
  have hM : E ∘ₗ M ∘ₗ R = Qd S U ∘ₗ Gp ∘ₗ Gp ∘ₗ Qsd S U := by
    refine LinearMap.ext fun f => ?_
    show E (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (Gp (Gp
      (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (R f))))) =
      Qd S U (Gp (Gp (Qsd S U f)))
    rw [QpseqStar_eq_QsdE, Qpseq_eq_RQd]
    show E (R (Qd S U (Gp (Gp (Qsd S U (E (R f))))))) = Qd S U (Gp (Gp (Qsd S U f)))
    rw [hEQ, hQsdER]
  have hPB : ∀ w, PB (PB w) = PB w := SFBounds.piB_idem S hG Ω
  have hJP : ∀ w, E (PB w) = PBs S hG Ω (E w) := fun w => by
    show E (PB w) = E (PB (R (E w)))
    rw [hRE]
  have hJT : ∀ w, PBs S hG Ω ((E ∘ₗ M ∘ₗ R) (E (PB w))) = E (PB (M (PB w))) := fun w => by
    show E (PB (R (E (M (R (E (PB w))))))) = _
    rw [hRE, hRE]
  have hinj : ∀ u, PB u = u → E u = 0 → u = 0 := fun u _ h => by rw [← hRE u, h, map_zero]
  have key : ∀ w, E (cinv PB M w) = cinv (PBs S hG Ω) (E ∘ₗ M ∘ₗ R) (E w) := fun w => by
    by_cases hK : IsUnit (ckern PB M)
    · have hK' : IsUnit (ckern (PBs S hG Ω) (E ∘ₗ M ∘ₗ R)) :=
        ckern_isUnit_transfer E hPB (PBs_idem S hG Ω) hK hJT
          (fun w' hw' => ⟨PB (R w'), hPB _, hw'⟩) hinj
      exact cinv_intertwine E hPB (PBs_idem S hG Ω) hK hK' hJP hJT w
    · have hK' : ¬ IsUnit (ckern (PBs S hG Ω) (E ∘ₗ M ∘ₗ R)) := fun h =>
        hK (ckern_isUnit_transfer_rev E hPB h hJP hJT hinj)
      rw [cinv_of_not_isUnit hK, cinv_of_not_isUnit hK', LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  rw [← hM]
  refine LinearMap.ext fun g => ?_
  show Gp (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U
      (cinv PB M (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (Gp g)))) =
    Gp (Qsd S U (cinv (PBs S hG Ω) (E ∘ₗ M ∘ₗ R) (Qd S U (Gp g))))
  rw [QpseqStar_eq_QsdE, Qpseq_eq_RQd]
  show Gp (Qsd S U (E (cinv PB M (R (Qd S U (Gp g)))))) = _
  rw [key, hEQ]

end Site

end GridMaps
end CoreLean
