module

public import CoreLean.WalkDirichletSharedBounds
public import CoreLean.WalkNearLocal
public import CoreLean.UnitWalksStatement

@[expose] public section

/-! # The walk sums of `G'` at the configurations of `lem:scalar-walk-expansion`

BALABAN_CORE.tex, l. 9815–9826 ((W4) of both statements of `lem:scalar-walk-expansion`), for a wide `Ω_D`. The
configuration `e^{i truncD A}U₀` of `retained_walk_series_and_holder_bounds` agrees with the configuration
`𝐔 = e^{iA}U₀` of `WalkConfig` on the bonds of the sites near `Ω_D` (`walkConfig_near`), and the walk terms and
`(Δ'_𝖺)^{-1}` on `Ω_D` read these bonds only (`walkTerm_near`). So the walk terms at `𝐔` have the sum
`(Δ'_𝖺)^{-1}f` at every source `f` (`walk_sums_at_config`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The configuration `e^{i truncD A}U₀` is the configuration of `WalkConfig` on the bonds of the sites near `Ω_D`. -/
lemma walkConfig_near (S : SeqDom) {ΩD : Set (Tor (ellT S.L S.mT))} (U U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S))
    (hU : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) :
    ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      U μ x = expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x := by
  intro μ x hx
  rw [hU μ x hx]
  simp only [truncD, ite_eq_left hx]

/-- **The walk sums of `(Δ'_𝖺)^{-1}` at the configurations of `WalkConfig` on a wide `Ω_D`.** -/
theorem walk_sums_at_config (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w : ℝ, 0 < a_w ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * R.L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S ΩD a_w U →
        ∀ (c : ℂ) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ),
          HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
              (c • WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
                (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q))
                j.1.1 j.1.2) f)
            ((c • cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))) f) := by
  obtain ⟨m₀, e₀, m_w, hm₀, hmw, a_w, δ_sf, B_sf, C_w, B_G₀, ha_w, h1, h2, h3, h4, h5, h6, h7, hRet0⟩ :=
    retained_walk_series_and_holder_bounds (N := N) R G hGc hG hconn (Cn := 1) (a_sf := 1) (δ_base := 1)
      (B_base := 0) one_pos one_pos one_pos
  obtain ⟨Bsf₀, Bsf_β, B_G, h8, h9, h10, hRet1⟩ := hRet0 0 le_rfl one_pos
  obtain ⟨B'sf₀, B'sf_β, B'_G₀, B'_G, h11, h12, h13, h14, hRet⟩ := hRet1 1 one_pos le_rfl
  refine ⟨m₀, e₀, m_w, hm₀, hmw, a_w, ha_w, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmwM hRe hnn hRM ΩD hD hW U hU c f
  obtain ⟨U₀, α₀, A, α₁, hα₀, hGU, hReg, hAG, hα₁, hRC, hUA, hsmall, -⟩ := hU
  have h := hRet S hSL hM hR hme heM hT he hm he₀ hmwM hRe hnn hRM hD Fact.out U₀ α₀ hα₀ hGU hReg A hAG α₁
    hα₁ hRC U hUA hsmall
  obtain ⟨hSer, hClaims, -⟩ := h
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    calc 2 * (S.L : ℝ) ≤ 21 * (S.L : ℝ) * 1 := by linarith
      _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by gcongr; linarith
      _ ≤ _ := hRM
  obtain ⟨hterm, hinv⟩ := walkTerm_near hme heM hD he (hm₀.trans hm) hRM2 hnn (walkConfig_near S U U₀ A hUA)
  rw [hinv]
  refine (scalar_walk_hasSum hme heM hD _ hClaims (hSer.2.2.2.2.1 _) c f).congr_fun fun j => ?_
  rw [hterm]

end CoreLean.WalkFamilies
