module

public import CoreLean.WalkDirichletSharedBounds
public import CoreLean.WalkW4
public import CoreLean.UnitWalksStatement

@[expose] public section

/-! # The walk sums of `G'` at the configurations of `lem:scalar-walk-expansion`

BALABAN_CORE.tex, l. 9815–9826 ((W4) of both statements of `lem:scalar-walk-expansion`). On the torus every site is
near the Dirichlet domain, so the truncated field `truncD A` is `A` and the configuration `e^{i truncD A}U₀` of
`retained_walk_series_and_holder_bounds` is the configuration `𝐔 = e^{iA}U₀` of `WalkConfig` (`walkConfig_eq`). The
walk expansion claims and the convergent Neumann series of that theorem therefore hold at `𝐔`, and the walk terms of
`(Δ'_𝖺)^{-1}` have the sum `(Δ'_𝖺)^{-1}f` at every source `f` (`walk_sums_at_config`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- On the torus, the configuration `e^{i truncD A}U₀` is the configuration of `WalkConfig`. -/
lemma walkConfig_eq (S : SeqDom) (U U₀ : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (hU : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) →
      U μ x = expU (Complex.I • A μ x) * U₀ μ x) :
    (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A μ x) * U₀ μ x) = U := by
  funext μ x
  have hx : x ∈ nearD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) := mem_nearD_of_mem (Set.mem_univ _)
  rw [hU μ x hx]
  simp only [truncD, if_pos hx]

/-- **The walk sums of `(Δ'_𝖺)^{-1}` at the configurations of `WalkConfig` on the torus.** -/
theorem walk_sums_at_config (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w : ℝ, 0 < a_w ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * R.L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S Set.univ a_w U →
        ∀ (c : ℂ) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ),
          HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
              (c • WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
                (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q))
                j.1.1 j.1.2) f)
            ((c • cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq U (Wf S U))) f) := by
  obtain ⟨m₀, e₀, m_w, hm₀, hmw, a_w, δ_sf, B_sf, C_w, B_G₀, ha_w, h1, h2, h3, h4, h5, h6, h7, hRet0⟩ :=
    retained_walk_series_and_holder_bounds (N := N) R G hGc hG hconn (Cn := 1) (a_sf := 1) (δ_base := 1)
      (B_base := 0) one_pos one_pos one_pos
  obtain ⟨Bsf₀, Bsf_β, B_G, h8, h9, h10, hRet1⟩ := hRet0 0 le_rfl one_pos
  obtain ⟨B'sf₀, B'sf_β, B'_G₀, B'_G, h11, h12, h13, h14, hRet⟩ := hRet1 1 one_pos le_rfl
  refine ⟨m₀, e₀, m_w, hm₀, hmw, a_w, ha_w, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmwM hRe hnn hRM hD U hU c f
  obtain ⟨U₀, α₀, A, α₁, hα₀, hGU, hReg, hAG, hα₁, hRC, hUA, hsmall⟩ := hU
  have h := hRet S hSL hM hR hme heM hT he hm he₀ hmwM hRe hnn hRM hD (wideDom_univ S) U₀ α₀ hα₀ hGU hReg A hAG α₁
    hα₁ hRC U hUA hsmall
  rw [walkConfig_eq S U U₀ A hUA] at h
  obtain ⟨hSer, hClaims, -⟩ := h
  exact scalar_walk_hasSum hme heM hD U hClaims (hSer.2.2.2.2.1 _) c f

end CoreLean.WalkFamilies
