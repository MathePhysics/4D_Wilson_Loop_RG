module

public import CoreLean.RetainedPairDiscTransport
public import CoreLean.RetainedGlobalHolder
public import CoreLean.RetainedVertexTheorem

@[expose] public section

/-! The propagator, global and vertex applications on the same physical disc. -/
namespace CoreLean.WalkLocal

open Lattices LatticeKappa LatticePaths SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun v : Matˣ => LogM (v : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The invocation of the analytic and weighted theories at the actual
moved configuration. The Schur field of the weighted theorem retains
its separate summation hypothesis. -/
structure RetainedPairDiscApplicationsAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (X : Forms) (z : ℂ)
    (α₀ α₁ εp abar c4 r β ε B₀ Bβ B'₀ B'β C_Q : ℝ) : Prop where
  geometry : RetainedPairDiscClauses (G := G) U X α₀ α₁ εp abar c4 z
  propagator : RetainedPropagatorConclusion hG ΩD U (retainedPairDiscRelative S X z) r β ε B₀ Bβ B'₀ B'β
  average_analytic : ∀ f : Forms, AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (retainedPairDiscField S U X w) f) z
  green_analytic : ∀ f : Forms, AnalyticAt ℂ (fun w => GsD S hG (fun _ => True) logM
    (retainedPairDiscField S U X w) 1 (S.ef ⁻¹' ΩD) (aC_ne S) f) z
  global_bounds : RetainedGlobalGreenClaims hG ΩD (retainedPairDiscField S U X z) r (retainedGlobalBoundConstant S r B₀)
  boundary : RetainedGlobalBoundaryClaims (S.ef ⁻¹' ΩD) (retainedPairDiscField S U X z) r
  holder : RetainedGlobalHolderClaims hG ΩD (retainedPairDiscField S U X z) r β ε
    (retainedGlobalMixedHolderConstant S r B₀ B'₀) (retainedGlobalSourceHolderConstant S r B₀ Bβ)
  vertex : ∀ J : Forms, RetainedVertexAt hG
    (⟨fun _ => True, logM, retainedPairDiscField S U X z, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
  scalar_average : ∀ f : Scalars, piF0 hG (S.ef ⁻¹' ΩD) f = f →
    piB S hG (S.ef ⁻¹' ΩD) (Qpseq S (fun _ => True) logM (retainedPairDiscField S U X z) f) =
      Qpseq S (fun _ => True) logM (retainedPairDiscField S U X z) f
  complexified : ∀ μ x, retainedPairDiscField S U X z μ x ∈ G.complexified
  weighted : RetainedAverageWeighted S hG (retainedPairDiscField S U X z) r C_Q

/-- The exponents used together in the Landau divergence proposition. -/
abbrev RetainedPairDiscApplications {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (X : Forms) (z : ℂ)
    (α₀ α₁ εp abar c4 r β B₀ Bβ B'₀ B'β C_Q : ℝ) : Prop :=
  RetainedPairDiscApplicationsAt hG ΩD U X z α₀ α₁ εp abar c4 r β β B₀ Bβ B'₀ B'β C_Q
/-- The analytic applications of the disc lemma, given the regular
propagator, scalar support and layer certificates on the same disc. -/
theorem retained_pair_disc_applications_of_certificates {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (hU : IsGField G U) (X : Forms)
    {α₀ α₁ εp abar c4 r β ε B₀ Bβ B'₀ B'β C_Q : ℝ} (z : ℂ)
    (hGeom : RetainedPairDiscClauses (G := G) U X α₀ α₁ εp abar c4 z)
    (hSupp : ∀ μ x, x ∉ nearD S (S.ef ⁻¹' ΩD) → X μ x = 0)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hHolderRM : (S.L : ℝ)^2 ≤ RM) (hLogRM : 32 * Real.log S.L / r ≤ RM)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hProp : RetainedPropagatorConclusion hG ΩD U (retainedPairDiscRelative S X z) r β ε B₀ Bβ B'₀ B'β)
    (hQA : ∀ f : Forms, AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (retainedPairDiscField S U X w) f) z)
    (hGA : ∀ f : Forms, AnalyticAt ℂ (fun w => GsD S hG (fun _ => True) logM
      (retainedPairDiscField S U X w) 1 (S.ef ⁻¹' ΩD) (aC_ne S) f) z)
    (hQ : ∀ f : Scalars, piF0 hG (S.ef ⁻¹' ΩD) f = f →
      piB S hG (S.ef ⁻¹' ΩD) (Qpseq S (fun _ => True) logM (retainedPairDiscField S U X z) f) =
        Qpseq S (fun _ => True) logM (retainedPairDiscField S U X z) f)
    (hV : ∀ μ x, retainedPairDiscField S U X z μ x ∈ G.complexified)
    (hWeighted : RetainedAverageWeighted S hG (retainedPairDiscField S U X z) r C_Q) :
    RetainedPairDiscApplicationsAt hG ΩD U X z α₀ α₁ εp abar c4 r β ε B₀ Bβ B'₀ B'β C_Q := by
  let Y := retainedPairDiscRelative S X z
  let V := retainedPairDiscField S U X z
  let D := S.ef ⁻¹' ΩD
  let cz := retainedPairDiscRadius S.L abar c4
  have hY : truncD S D Y = Y := retained_pair_disc_relative_truncD_eq D X hSupp z
  have hMove : AverageHolo.moveC U (truncD S D Y) = V := by
    change AverageHolo.moveC U (truncD S D Y) = AverageHolo.moveC U Y
    rw [hY]
  have hExp : expMul 1 Y U = V := by
    funext μ x
    simp only [expMul, V, retainedPairDiscField, AverageHolo.moveC, mul_one]
    rfl
  have hPhys := hProp.bounds
  rw [show (AverageHolo.moveC U (truncD S D Y)) = V from hMove] at hPhys
  have hReg := retained_pair_disc_regA U X z hGeom.regular
  have hMon : cz ≤ 1 / (512 * (S.L : ℝ)^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSq : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
  have hcz : 0 ≤ cz := alpha_nonneg S.toDomSeq hReg
  have hTr : 32 * (S.L : ℝ) * cz ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * (S.L : ℝ)^2)).1 hMon
    have H' := mul_le_mul_of_nonneg_right hSq hcz
    nlinarith only [H, H']
  have hRM₁ : S.L ≤ S.R * S.L ^ S.mM := (show S.L ≤ 4 * S.L by omega).trans hRM
  have hBond := retained_pair_disc_bond_transport U hU X z hRM₁ hTr hGeom.regular
  have hBack (μ : Fin 4) (x : Fine) (Z : Mat) : ‖Ad (V.val ⟨x, μ, false⟩) Z‖ ≤ 2 * ‖Z‖ :=
    (hBond μ (x - unit _ μ) Z).2
  have hGlob := retained_global_bounds hG hPhys hr hB₀ hLogRM hSum
  have hPhys' : PhysicalPropagatorBounds hG ΩD U (expMul 1 Y U) r β ε B₀ Bβ B'₀ B'β := by
    rw [hExp]
    exact hPhys
  have hHol := retained_global_holder (N := N) (S := S) hG U Y (fun μ x => G.unitary _ (hU μ x)) hTr hReg
    hPhys' hr hβ hβ₁ hε hε₁ hB₀ hBβ hB'₀ hLogRM hSum hHolderRM
  rw [hExp] at hHol
  have hPlaq : ∀ i j x, ‖(plaq V i j x : Mat) - 1‖ ≤ 1 / 4 := by
    intro i j x
    have hAll (y : Fine) : y ∈ S.toDomSeq.Ω 0 := S.mem_toDomSeq_Ω.2 (by rw [S.Ω_zero]; trivial)
    have H := plaqBound_all (U := V) (by positivity)
      ((hGeom.plaquettes 0 (Nat.zero_le _)).2) i j x ⟨hAll _, hAll _, hAll _, hAll _⟩
    have he : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [he, div_self (a0_pos S).ne', one_pow, mul_one] at H
    exact H
  have hUnits := hProp.invertible
  rw [show (AverageHolo.moveC U (truncD S D Y)) = V from hMove] at hUnits
  have hVertex (J : Forms) : RetainedVertexAt hG (⟨fun _ => True, logM, V, J, 1, D⟩ : Data S N) :=
    retained_vertex hG _ hUnits.1 hUnits.2.1 hQ hV hBond hPlaq
  exact ⟨hGeom, hProp, hQA, hGA, hGlob.1, hGlob.2 hWide hBack, hHol, hVertex, hQ, hV, hWeighted⟩

end

end CoreLean.WalkLocal
