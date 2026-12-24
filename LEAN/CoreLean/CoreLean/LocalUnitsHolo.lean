module

public import CoreLean.LocalUnitsVLoc
public import CoreLean.SFDirichletAnalytic
public import CoreLean.RetainedTripleGradientJoint

@[expose] public section

/-! # `lem:local-units`(iii): the holomorphy of the units in the gauge field

BALABAN_CORE.tex, l. 10044: the terms "are holomorphic in `A''` for a fixed gauge field, by the part (ii) of
Theorem `thm:propagators` for the local sequence". Here, along `v' ↦ Quad.move U v'` (the links `e^{ia₀v'₁}U`):

* `current_generic_analyticAt`: the current `D^*_𝐔K + D_𝐔ψ + p` is analytic in the links
  (`Dbw_analyticAt_of_links`, `Dfw_analyticAt_of_links`);
* `unitU_holo`: `𝒰_□ = h_□G_□h_□f` is analytic where `v' ↦ G_□(U_{v'})A` is analytic for every `A`, the analyticity of
  the Green operator of the local sequence (`retained_propagators_analyticAt_of_averages`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The current `D^*_𝐔K + D_𝐔ψ + p` is analytic in the links.** -/
lemma current_generic_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} [NeZero n] (a : ℂ)
    {U : E → Config N n} {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => (U p μ z : Mat)) p₀) (K : Form2 N n)
    (ψ : Form0 N n) (p : Form1 N n) :
    AnalyticAt ℂ (fun q => Ds2 a (U q) K + D0L a (U q) ψ + p) p₀ := by
  have h1 : AnalyticAt ℂ (fun q => Ds2 a (U q) K) p₀ := by
    refine analyticAt_pi_iff.2 fun μ => SFBounds.pi_analyticAt fun x => ?_
    simp only [Ds2]
    refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
    split_ifs
    · exact SFBounds.Dbw_analyticAt_of_links (f := fun _ => K ν μ) a hU (fun _ => analyticAt_const) ν x
    · exact analyticAt_const
  have h2 : AnalyticAt ℂ (fun q => D0L a (U q) ψ) p₀ := by
    refine analyticAt_pi_iff.2 fun μ => SFBounds.pi_analyticAt fun x => ?_
    exact SFBounds.Dfw_analyticAt_of_links (f := fun _ => ψ) a hU (fun _ => analyticAt_const) μ x
  exact (h1.add h2).add analyticAt_const

omit [NeZero N] in
/-- **The composition `h·G(p)·h·J(p)`** of an analytic family of operators `G` with an analytic input `J` and the fixed
multiplication by `h` is analytic. -/
lemma HL_family_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} [NeZero n]
    (h : Site n → ℝ) {Gf : E → Module.End ℂ (Form1 N n)} {J : E → Form1 N n} {p₀ : E}
    (hG : ∀ A, AnalyticAt ℂ (fun p => Gf p A) p₀) (hJ : AnalyticAt ℂ J p₀) :
    AnalyticAt ℂ (fun p => HL h (Gf p (HL h (J p)))) p₀ := by
  let H : Form1 N n →L[ℂ] Form1 N n := LinearMap.toContinuousLinearMap (HL h)
  have hf : AnalyticAt ℂ (fun p => H (J p)) p₀ := (H.analyticAt _).comp hJ
  have hG2 := SFAnalytic.clm_apply_analyticAt (SFAnalytic.eclm_analyticAt hG) hf
  exact (H.analyticAt _).comp hG2

include hme heM in
/-- **(W2), holomorphy of `𝒰_□`**: `v' ↦ 𝒰_□(U_{v'})` is analytic at `v` where `G_□` is analytic along `U_{v'}`. -/
theorem unitU_holo {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hGs : ∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q A) v) :
    AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (unitU (hD := hD) hme heM hG q (Quad.move U v').U)) v := by
  refine WalkLocal.triple_linear_family_analyticAt fun s => ?_
  obtain ⟨K, ψ, p⟩ := s
  have hJ := current_generic_analyticAt (PairConcrete.aC S) (move_val_analyticAt U v) K ψ p
  have h := HL_family_analyticAt (hWDir S hM hR hD q) hGs hJ
  refine h.congr (Filter.Eventually.of_forall fun v' => ?_)
  show HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q
      (HL (hWDir S hM hR hD q) (Ds2 (PairConcrete.aC S) (Quad.move U v').U K +
        D0L (PairConcrete.aC S) (Quad.move U v').U ψ + p))) =
    HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q
      (HL (hWDir S hM hR hD q) (fSource (Quad.move U v').U (K, ψ, p))))
  rw [fSource_eq]
  rfl

end WalkFamilies
end CoreLean

end
