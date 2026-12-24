module

public import CoreLean.PropagatorsCorWideAverages
public import CoreLean.SFDirichletAnalytic
public import CoreLean.WalkDirichletSharedBounds

@[expose] public section

/-! Holomorphy of the retained propagators in the wide-field regime. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SFBounds SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "valid" => fun _ : Matˣ => True
-- The three inverse witnesses come from the common series at the same relative field.
/-- At every retained wide field obeying the uniform size and strength
thresholds, all four propagators and the complementary projection are
holomorphic in the relative field. -/
theorem retained_propagators_analyticAt_of_wide_regular (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {a_sf : ℝ} (ha_sf : 0 < a_sf) :
    ∃ mW : ℕ, ∃ aW : ℝ, 0 < aW ∧ aW ≤ a_sf ∧
      ∀ S : SeqDom, S.L = L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U →
            S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
          ∀ (A : Form1 N (SequenceAverages.N0 S)),
            (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A i x ∈ G.lieC) →
          ∀ α₁ : ℝ, 0 ≤ α₁ →
            RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
            (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aW →
          let D := S.ef ⁻¹' ΩD
          let V (p : Form1 N (SequenceAverages.N0 S)) := AverageHolo.moveC U (truncD S D p)
          (∀ f : Form0 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun p => Gp S hG valid logM (V p) 1 D f) A) ∧
          (∀ μ : BPt S → Mat, AnalyticAt ℂ (fun p => blockInvD S hG valid logM (V p) 1 D μ) A) ∧
          (∀ f : Form0 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun p => PsD S hG valid logM (V p) 1 D f) A) ∧
          (∀ f : Form0 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun p => RsD S hG valid logM (V p) 1 D f) A) ∧
          (∀ J : Form1 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun p => GsD S hG valid logM (V p) 1 D (aC_ne S) J) A) := by
  obtain ⟨m₀, e₀, m_w, _, _, a, _, _, _, _, _, ha, ha_sf', _, _, _, _, _, _, _, _, _, _, hseries⟩ :=
    retained_walk_common_series G hGc hG hconn L hL (B_base := 0) ha_sf (by norm_num : (0 : ℝ) < 1)
  obtain ⟨aS, haS, hScalar⟩ := Wf_analyticAt_of_wide_regular G hGc hconn L hL
  obtain ⟨aV, haV, hVector⟩ := Qseq_analyticAt_of_wide_regular G hGc L hL
  let mW := max m_w (max e₀ (m₀ + 4) + 1)
  let aW := min a (min aS aV)
  refine ⟨mW, aW, lt_min ha (lt_min haS haV), (min_le_left _ _).trans ha_sf', ?_⟩
  intro S hSL hmW hR hTor ΩD hGrid hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall D V
  let e := S.mM - 1
  have he : max e₀ (m₀ + 4) ≤ e := by dsimp [mW, e] at *; omega
  have heM : e + 1 ≤ S.mM := by dsimp [e]; omega
  obtain ⟨he₀, hme, he₂, _, hM, hR₁₂, hSep, hn, hRM⟩ :=
    retained_walk_product_geometry S m₀ e₀ e he heM hR hTor
  have hSep' : 21 * L ≤ S.L ^ (e - m₀) := by simpa only [← hSL] using hSep
  have hmw : m_w ≤ S.mM := (le_max_left _ _).trans hmW
  let hD := hGrid hM hR₁₂
  have hK := (hseries S hSL hM hR₁₂ hme heM hTor he₂ le_rfl he₀ hmw hSep' hn hRM hD
    hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA (AverageHolo.moveC U A)
    (fun _ _ _ => rfl) (hSmall.trans (min_le_left _ _))).units
  have hW := hScalar S hSL hR hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA
    (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hQ := hVector S hSL hR hn hWide U α₀ hα₀ hU hReg A α₁ hα₁ hA
    (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact retained_propagators_analyticAt_of_averages S hG D
    (truncated_moveC_analyticAt S D U A) hW hQ hK.1 hK.2.1 hK.2.2

end CoreLean.WalkLocal
