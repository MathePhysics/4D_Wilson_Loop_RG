/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
import CoreLean.SFDirichletTorus6
import CoreLean.SFAnalyticG

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo AxialReference AxialStraightLattice BlockPaths Blocks BoxGeometry CompressedInverse ConcretePairing LatticePaths Lattices MultiscaleAverages RegularAverages RelativeAverage SFAnalytic SFBox SFBox.SeqDomBox SFLocal SeqDom SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ζp" => (S.toDomSeq).zeta

set_option maxHeartbeats 6400000 in
/-- **`thm:small-field`(ii) for `Δ_𝖺`, on the torus**: at every regular `X₀` with `α₁L` small, `X ↦ Δ_𝖺(e^{iX})A` is
analytic (`hessOp_cfgX_analyticAt` for `Δ(U)`, `PR_analyticAt_dir` for `R` between the covariant derivatives, and
`constraintOp_analyticAt_torus` for `Q^*𝖺Q`). -/
theorem DeltaA_analyticAt_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Mat} {α₁ η δ : ℝ} (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS)
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
      (A : Fin 4 → Site NF → Mat),
      AnalyticAt ℂ (fun X' => DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1
        ΩD ha A) X := by
  obtain ⟨cR, hcR, hPR⟩ := PR_analyticAt_dir h₀ hh₀ G hGc hN hG
  obtain ⟨cQ, hcQ, hQ⟩ := constraintOp_analyticAt_torus h₀ hh₀ G hGc hN
  refine ⟨min cR cQ, lt_min hcR hcQ, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha A => ?_⟩
  subst hSL
  have hR := (hPR S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc (lt_of_lt_of_le hαc (min_le_left _ _))).2.2
  have hC := hQ S rfl hRM hn H.hX H.hα0 ((lt_of_lt_of_le hαc (min_le_right _ _)).le) (((1 : ℝ) : ℂ)) A
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have hid : ∀ μ z, AnalyticAt ℂ (fun X' : Fin 4 → Site NF → Mat => X' μ z) X := fun μ z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site NF → Mat) μ)).analyticAt X
  -- `R(e^{iX})` as a continuous linear map, and `R D^* A`
  have hRcl : AnalyticAt ℂ (fun X' => eclm (RsD S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 ΩD)) X := eclm_analyticAt fun f => pi_analyticAt fun z => hR f z
  have hDs : AnalyticAt ℂ (fun X' => SequenceOperators.Ds1L a (cfgX X') A) X := pi_analyticAt fun x => by
    simp only [SequenceOperators.Ds1L_apply, Ds1]
    exact Finset.analyticAt_fun_sum _ fun μ _ =>
      Dbw_cfgX_analyticAt (g := fun p => p) (f := fun _ => A μ) a hid (fun _ => analyticAt_const) μ x
  have hRD : AnalyticAt ℂ (fun X' => RsD S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 ΩD (SequenceOperators.Ds1L a (cfgX X') A)) X := clm_apply_analyticAt hRcl hDs
  have hRDz : ∀ z, AnalyticAt ℂ (fun X' => RsD S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 ΩD (SequenceOperators.Ds1L a (cfgX X') A) z) X := fun z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq hRD rfl
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  have e : ∀ X' : Fin 4 → Site NF → Mat, DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 ΩD ha A μ x = hessOp a hG (cfgX X') A μ x +
        Dfw a (cfgX X') μ (RsD S hG (fun _ => True) (fun W => LogM (W : Mat))
          (cfgX X') 1 ΩD (SequenceOperators.Ds1L a (cfgX X') A)) x +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') ((1 : ℝ) : ℂ) A μ x :=
    fun X' => rfl
  simp only [e]
  refine ((hessOp_cfgX_analyticAt hG a A μ x).add ?_).add
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hC μ) x)
  exact Dfw_cfgX_analyticAt (g := fun p => p)
    (f := fun X' => RsD S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 ΩD (SequenceOperators.Ds1L a (cfgX X') A)) a hid hRDz μ x

end SFBounds
end CoreLean

end
