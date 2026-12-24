/-
The projection `π_𝔤` and the inverses `G'` at a configuration with values in `G^c` (BALABAN_CORE.tex, the operators of
`thm:walks` act on the forms with values in `𝔤^c`; in the fine model the operators act on the matrix-valued forms, and
`π_𝔤` restores the values): when the links of `𝐔` and the transports of the blocks lie in `G^c`, `Ad` of them commutes
with `π_𝔤` (`proj_Ad`), hence `π_𝔤` commutes with `Δ'_𝖺(𝐔)` (`DeltaS_comm_pi`), with the compressed inverse
`G'_{Ω_D}` (`commute_cinv`), and `G' = a₀²π_𝔤G'_{Ω_D}` (`Gp_eq`). These are the hypotheses `hπG`, `hGpS`, `hπGT`, `hGpT`
of `RC_mid` and `block_inverse_parts`.

* `piF0_piD_comm`, `pi_facts`, `pi_facts_univ`.
-/
module

public import CoreLean.WalkBlockInvParts

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `π_𝔤` commutes with the restriction to `Ω_D`. -/
lemma piF0_piD_comm {n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site n))
    (f : Site n → Mat) : piF0 hG Set.univ (piD ΩD f) = piD ΩD (piF0 hG Set.univ f) := by
  funext x
  have hp : ∀ g : Site n → Mat, piF0 hG Set.univ g x = piProj hG (g x) := fun g => by simp [piF0]
  by_cases hx : x ∈ ΩD
  · simp [piD, piF0, hx]
  · have e1 : piD ΩD f x = 0 := Set.indicator_of_notMem hx f
    have e2 : piD ΩD (piF0 hG Set.univ f) x = 0 := Set.indicator_of_notMem hx _
    rw [hp, e1, e2]
    simpa using proj_smul hG 0 (0 : Mat)

/-- **`π_𝔤` and `G'_{Ω_D}`** at a configuration with links and block transports in `G^c`: `π_𝔤` commutes with
`G'_{Ω_D}`, and the inverse of the concrete layer is `a₀²π_𝔤G'_{Ω_D}`. -/
theorem pi_facts (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    (ΩD : Set (Site (SequenceAverages.N0 T))) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWc : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hK : IsUnit (ckern (piD ΩD) (DeltaS T.toDomSeq U (Wf T U)))) :
    (∀ v, piF0 hG Set.univ (Gp' T.toDomSeq U (Wf T U) ΩD v) = Gp' T.toDomSeq U (Wf T U) ΩD (piF0 hG Set.univ v)) ∧
    (∀ v, Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 ΩD v =
      ((SequenceAverages.a0 T : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' T.toDomSeq U (Wf T U) ΩD v)) := by
  have hcomm := DeltaS_comm_pi T hG U (Wf T U) (fun μ x Z => proj_Ad hG (hUc μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hWc y hy x hx) Z)
  refine ⟨fun v => commute_cinv _ _ _ (fun x => piF0_piD_comm hG ΩD x) hcomm hK v, fun v => ?_⟩
  rw [Gp_eq T hG U ΩD hcomm hK]
  rfl

/-- **`π_𝔤` and `G' = Δ'_𝖺(𝐔)^{-1}`** for the whole domain, when `Δ'_𝖺(𝐔)` is invertible. -/
theorem pi_facts_univ (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U)) :
    (∀ v, piF0 hG Set.univ (Ring.inverse (DeltaC S U) v) = Ring.inverse (DeltaC S U) (piF0 hG Set.univ v)) ∧
    (∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v)) := by
  have hT1 : IsUnit (DeltaS S.toDomSeq U (Wf S U)) := hΔ.map ContinuousLinearMap.toLinearMapRingHom
  have hK : IsUnit (CompressedInverse.ckern (piD Set.univ) (DeltaS S.toDomSeq U (Wf S U))) := by
    unfold CompressedInverse.ckern; rw [piD_univ]; simpa using hT1
  obtain ⟨h1, h2⟩ := pi_facts S hG U Set.univ hUc hWc hK
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have := h1 v
    rw [Gp'_univ, ← inverse_toCLM_apply S U hΔ, ← inverse_toCLM_apply S U hΔ] at this
    exact this
  · rw [h2 v, Gp'_univ, ← inverse_toCLM_apply S U hΔ v]

end WalkLocal
end CoreLean

end
