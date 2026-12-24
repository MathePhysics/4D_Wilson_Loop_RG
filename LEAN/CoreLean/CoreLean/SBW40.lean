module

public import CoreLean.SBW39
public import CoreLean.SBW6

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the inputs of holomorphy and covariance at the small configurations

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the local operators of `□` "are
defined, holomorphic, and covariant" at the admissible pairs "by Lemma `cube-small-field`(iii)". At a configuration small
on `□̃⁹` with `α + α₁ ≤ c`: the cone conditions near `□` hold (`coneHyp_of_smallCfg`, `qgood1_small`), and the three
compressed kernels of the local sequence (of `Δ'` of the concrete layer, of the block operator `Q'G'^2Q'^*`, and of the
fine `Δ'_𝖺` on `Ω_D^□`) are invertible (`clipped_cube_units3`, `clipped_scalar_frame_and_bonds`).
* `cube_inputs_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The cone conditions and the three local kernel units at the configurations small on `□̃⁹`.** -/
theorem cube_inputs_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        ConeHyp q U ∧
        IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
          (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
            U 1)) ∧
        IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
            (scalarCubeDir (S := S) hM hR hme heM hD q))
          (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
              (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
            (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
              (fun W => LogM (W : Mat)) U)
            (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
              (fun W => LogM (W : Mat)) U))) ∧
        IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
          (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
            (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc h₀ hh₀
  obtain ⟨mU, hmU, aU, haU, hUnits⟩ := clipped_cube_units3 G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mF, hmF, aF, haF, hFrame⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn (2 * h₀ + 1) hL3
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mU mF, le_trans hmU (le_max_left _ _),
    min cq (min (1 / 32) (min (aU / (18 * Lr ^ 2)) (aF / (18 * Lr ^ 2)))),
    lt_min hcq (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro S hSh hnn hM hR e m' hme heM he hm hRe hD q hq U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hpos : 0 < 18 * Lr ^ 2 := by positivity
  have hcq' : α + α₁ ≤ cq := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haU' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aU := by
    have h1 : α + α₁ ≤ aU / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have haF' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aF := by
    have h1 : α + α₁ ≤ aF / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ :=
    (smallOn_of_smallCfg hU).mono (tcube_mono S q.1 _ (by norm_num))
  -- the cone conditions
  have hc' := fun (T : SeqDom) (hT : hS T = hS S) => hQG T (hT.trans hSh)
  have hCone : ConeHyp q U := coneHyp_of_smallCfg hc' hnn q hα hα₁ hcq' hU
  -- the units of the concrete layer and of the block operator
  obtain ⟨hKF, hKM⟩ := hUnits S hSL hM hR hme heM he (le_trans (le_max_left _ _) hm) hRe' hD (wideDom_univ S)
    U U (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haU' q hq hSmall5
  -- the unit of the fine `Δ'_𝖺` of the local sequence
  obtain ⟨hKV, -⟩ := hFrame S hSL hM hR hme heM he (le_trans (le_max_right _ _) hm) hRe' hD (wideDom_univ S)
    U U (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haF' q hq hSmall5
  have hop : scalarCubeOp hM hR hme heM hD U q =
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) := by
    simp only [scalarCubeOp, dite_eq_left hq]
  rw [hop, scalarCubeDir_univ hM hR hme heM hD hq] at hKV
  exact ⟨hCone, hKF, hKM, hKV⟩

end WalkFamilies
end CoreLean

end
