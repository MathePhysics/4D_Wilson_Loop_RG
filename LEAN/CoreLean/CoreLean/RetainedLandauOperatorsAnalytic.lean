import CoreLean.PairDirichletBackgroundOperatorAnalytic

/-! Joint analyticity of the retained Landau operators in the wide chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  CompressedInverse BlockFormDirichlet SFBounds SmallFieldBlocks WalkBridge MultiscaleAverages
  BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "LayerUnit[" S "," hG "," ΩD "," U "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG U F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
-- The same Hπ analyticity gives its transposed current in the quadratic vertex.
/-- The fine inverses, the two layer lifts and both perturbation
operators are jointly analytic at a regular retained pair. -/
theorem retained_landau_analytic_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {a_sf : ℝ} (ha_sf : 0 < a_sf) :
    ∃ m : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ a_sf ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Forms[S]) (α₁ : ℝ), 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      ∀ J : Forms[S],
      let D := S.ef ⁻¹' ΩD
      let V (p : Forms[S] × Forms[S]) := AverageHolo.moveC U (truncD S D p.1)
      let d (p : Forms[S] × Forms[S]) : Data S N := ⟨fun _ => True, logM, V p, p.2, 1, D⟩
      let P := piF1 hG D
      let p₀ := (X, J)
      IsUnit (ckern P (DeltaAD S hG (fun _ => True) logM (V p₀) 1 D (aC_ne S) -
        dirichletDeltaPi S hG (d p₀))) →
      IsUnit (ckern P (dirichletG1Operator hG ΩD (V p₀) J)) →
      LayerUnit[S,hG,ΩD,V p₀,dirichletGpi S hG (d p₀)] →
      LayerUnit[S,hG,ΩD,V p₀,dirichletG1 hG ΩD (V p₀) J] →
      (∀ A : Forms[S],
        AnalyticAt ℂ (fun p => dirichletGpi S hG (d p) A) p₀ ∧
        AnalyticAt ℂ (fun p => dirichletG1 hG ΩD (V p) p.2 A) p₀ ∧
        AnalyticAt ℂ (fun p => dirichletDeltaPi S hG (d p) A) p₀ ∧
        AnalyticAt ℂ (fun p => dirichletDelta2 hG ΩD (V p) p.2 A) p₀) ∧
      (∀ ν : LBond S → Mat,
        AnalyticAt ℂ (fun p => dirichletHpi hG ΩD (V p) p.2 ν) p₀ ∧
        AnalyticAt ℂ (fun p => dirichletH1 hG ΩD (V p) p.2 ν) p₀) := by
  obtain ⟨mF, aF, haF, haFsf, hF⟩ :=
    dirichlet_corrected_background_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨mS, aS, haS, _, hScalar⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨a₂, ha₂, hC₂⟩ := C2_background_analyticAt_of_wide_regular G hGc L hL
  refine ⟨max mF mS, min aF (min aS a₂), lt_min haF (lt_min haS ha₂),
    (min_le_left _ _).trans haFsf, ?_⟩
  intro S hSL hm hR hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSize
    J D V d P p₀ hπ h₁ hLπ hL₁
  obtain ⟨hSizeF, hSizeS, hSize₂⟩ := (show (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aF ∧
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aS ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a₂ from
    by simpa only [le_min_iff] using hSize)
  obtain ⟨hGπ, hHπ, hG₁, hH₁⟩ := hF S hSL ((le_max_left _ _).trans hm) hR hTor hn ΩD hGrid
    hWide U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX hSizeF J hπ hLπ h₁ hL₁
  have hS := hScalar S hSL ((le_max_right _ _).trans hm) hR hTor ΩD hGrid hWide U α₀ hα₀ hU hReg
    X hXc α₁ hα₁ hX hSizeS
  have hC := hC₂ S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSize₂
  have hFst : AnalyticAt ℂ (Prod.fst : Forms[S] × Forms[S] → Forms[S]) p₀ := analyticAt_fst
  have hSnd : AnalyticAt ℂ (Prod.snd : Forms[S] × Forms[S] → Forms[S]) p₀ := analyticAt_snd
  have hV (i) (x) : AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀ :=
    AnalyticAt.comp (f := (Prod.fst : Forms[S] × Forms[S] → Forms[S])) (x := p₀)
      (truncated_moveC_analyticAt S D U X i x) hFst
  have hGp (f : Form0 N (SequenceAverages.N0 S)) : AnalyticAt ℂ
      (fun p => Gp S hG (fun _ => True) logM (V p) 1 D f) p₀ := by
    have h := (hS.1 f).comp hFst
    exact h
  have hRs (f : Form0 N (SequenceAverages.N0 S)) : AnalyticAt ℂ
      (fun p => RsD S hG (fun _ => True) logM (V p) 1 D f) p₀ := by
    have h := (hS.2.2.2.1 f).comp hFst
    exact h
  have hC₂' (A A' : Forms[S]) : AnalyticAt ℂ
      (fun p => C2 S (fun _ => True) logM (V p) A A') p₀ := by
    refine analyticAt_pi_iff.2 fun c => ?_
    have h := (hC A A' c).comp hFst
    exact h
  have hμ : AnalyticAt ℂ (fun p => dirichletHpiTransposeCurrent hG ΩD (V p) p.2) p₀ :=
    layer_transpose_analyticAt hHπ hSnd
  exact ⟨fun A => ⟨hGπ A, hG₁ A, dirichletDeltaPi_background_analyticAt hG ΩD hV hSnd hGp hRs A,
    dirichletDelta2_background_analyticAt hG ΩD hC₂' hμ A⟩, fun ν => ⟨hHπ ν, hH₁ ν⟩⟩

end

end CoreLean.WalkLocal
