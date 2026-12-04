import CoreLean.SFDirichletSymm
import CoreLean.SFAnalyticG

/-! Analyticity of the retained operators from their links, averages and inverse witnesses. -/

namespace CoreLean.SFBounds

open Lattices SequenceAverages SequenceOperators SequenceIndex SFAnalytic SFBox
  ConcretePairing PairConcrete SequenceSymmetry CompressedInverse SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F₀" => Form0 N (SequenceAverages.N0 S)
local notation "F₁" => Form1 N (SequenceAverages.N0 S)
local notation "BData" => BPt S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "valid" => fun _ : Matˣ => True

set_option maxHeartbeats 3200000 in
/-- The retained block inverse and the two projections are analytic
where the scalar inverse and its averaging transports are analytic. -/
theorem PRD_analyticAt_of_scalar_inverse (D : Set Fine) {U : E → Config N (SequenceAverages.N0 S)}
    {p₀ : E} (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun p => (Wf S (U p) y x : Mat)) p₀)
    (hGp : ∀ f : F₀, AnalyticAt ℂ (fun p => Gp S hG valid logM (U p) 1 D f) p₀)
    (hK : UnitMD S hG ⟨valid, logM, U p₀, 0, 1, D⟩) :
    (∀ μ : BData, AnalyticAt ℂ (fun p => blockInvD S hG valid logM (U p) 1 D μ) p₀) ∧
    (∀ f : F₀, AnalyticAt ℂ (fun p => PsD S hG valid logM (U p) 1 D f) p₀) ∧
    (∀ f : F₀, AnalyticAt ℂ (fun p => RsD S hG valid logM (U p) 1 D f) p₀) := by
  let F (p : E) := Gp S hG valid logM (U p) 1 D
  let Q (p : E) := Qpseq S valid logM (U p)
  let Qs (p : E) := QpseqStar S valid logM (U p)
  have hF {f : E → F₀} (hf : AnalyticAt ℂ f p₀) :
      AnalyticAt ℂ (fun p => F p (f p)) p₀ :=
    clm_apply_analyticAt (eclm_analyticAt hGp) hf
  have hQ {f : E → F₀} (hf : AnalyticAt ℂ f p₀) :
      AnalyticAt ℂ (fun p => Q p (f p)) p₀ :=
    analyticAt_pi_iff.2 (Qpseq_analyticAt_of_transports S hW (analyticAt_pi_iff.1 hf))
  have hQs {μ : E → BData} (hμ : AnalyticAt ℂ μ p₀) :
      AnalyticAt ℂ (fun p => Qs p (μ p)) p₀ :=
    analyticAt_pi_iff.2 (QpseqStar_analyticAt_of_transports S hW (analyticAt_pi_iff.1 hμ))
  have hM (μ : BData) : AnalyticAt ℂ (fun p => Mop (F p) (Q p) (Qs p) μ) p₀ :=
    hQ (hF (hF (hQs analyticAt_const)))
  have hB (μ : BData) : AnalyticAt ℂ (fun p => blockInvD S hG valid logM (U p) 1 D μ) p₀ :=
    cinv_analyticAt (piB S hG D) hM hK μ
  have hBapp {μ : E → BData} (hμ : AnalyticAt ℂ μ p₀) :
      AnalyticAt ℂ (fun p => blockInvD S hG valid logM (U p) 1 D (μ p)) p₀ :=
    clm_apply_analyticAt (eclm_analyticAt hB) hμ
  have hP (f : F₀) : AnalyticAt ℂ (fun p => PsD S hG valid logM (U p) 1 D f) p₀ :=
    hF (hQs (hBapp (hQ (hGp f))))
  exact ⟨hB, hP, fun f => analyticAt_const.sub (hP f)⟩

set_option maxHeartbeats 3200000 in
/-- Analyticity of the three terms of the retained vector operator. -/
theorem DeltaAD_analyticAt_of_constituents (D : Set Fine) {U : E → Config N (SequenceAverages.N0 S)}
    {p₀ : E} (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀)
    (hR : ∀ f : F₀, AnalyticAt ℂ (fun p => RsD S hG valid logM (U p) 1 D f) p₀)
    (hC : ∀ A : F₁, AnalyticAt ℂ (fun p => constraintOp S valid logM (U p) 1 A) p₀)
    (A : F₁) :
    AnalyticAt ℂ (fun p => DeltaAD S hG valid logM (U p) 1 D (aC_ne S) A) p₀ := by
  let a := aC S
  let R (p : E) := RsD S hG valid logM (U p) 1 D
  have hDs : AnalyticAt ℂ (fun p => Ds1L a (U p) A) p₀ := by
    refine pi_analyticAt fun x => ?_
    simp only [Ds1L_apply, Ds1]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      Dbw_analyticAt_of_links (f := fun _ => A i) a hU (fun _ => analyticAt_const) i x
  have hRD : AnalyticAt ℂ (fun p => R p (Ds1L a (U p) A)) p₀ :=
    clm_apply_analyticAt (eclm_analyticAt hR) hDs
  have hD : AnalyticAt ℂ (fun p => D0L a (U p) (R p (Ds1L a (U p) A))) p₀ :=
    analyticAt_pi_iff.2 fun i => pi_analyticAt fun x =>
      Dfw_analyticAt_of_links a hU (analyticAt_pi_iff.1 hRD) i x
  have hH : AnalyticAt ℂ (fun p => hessLin a hG (aC_ne S) (U p) A) p₀ :=
    analyticAt_pi_iff.2 fun i => pi_analyticAt (hessOp_analyticAt_of_links hG a hU A i)
  exact (hH.add hD).add (hC A)

/-- The four retained propagators and the complementary projection are
analytic where the links and averages are analytic and the three
compressed operators have inverses. -/
theorem retained_propagators_analyticAt_of_averages (D : Set Fine)
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun p => (Wf S (U p) y x : Mat)) p₀)
    (hQ : ∀ A : F₁, AnalyticAt ℂ (fun p => Qseq S valid logM (U p) A) p₀) :
    let d : Data S N := ⟨valid, logM, U p₀, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    IsUnit (ckern (piF1 hG D) (DeltaAD S hG valid logM (U p₀) 1 D (aC_ne S))) →
    (∀ f : F₀, AnalyticAt ℂ (fun p => Gp S hG valid logM (U p) 1 D f) p₀) ∧
    (∀ μ : BData, AnalyticAt ℂ (fun p => blockInvD S hG valid logM (U p) 1 D μ) p₀) ∧
    (∀ f : F₀, AnalyticAt ℂ (fun p => PsD S hG valid logM (U p) 1 D f) p₀) ∧
    (∀ f : F₀, AnalyticAt ℂ (fun p => RsD S hG valid logM (U p) 1 D f) p₀) ∧
    (∀ A : F₁, AnalyticAt ℂ (fun p => GsD S hG valid logM (U p) 1 D (aC_ne S) A) p₀) := by
  intro d hKF hKM hKG
  have hF := Gp_analyticAt_of_transports S hG D hU hW hKF
  obtain ⟨hB, hP, hR⟩ := PRD_analyticAt_of_scalar_inverse S hG D hW hF hKM
  have hΔ := DeltaAD_analyticAt_of_constituents S hG D hU hR
    (constraintOp_analyticAt_of_average S hQ 1)
  exact ⟨hF, hB, hP, hR, cinv_analyticAt (piF1 hG D) hΔ hKG⟩

end CoreLean.SFBounds
