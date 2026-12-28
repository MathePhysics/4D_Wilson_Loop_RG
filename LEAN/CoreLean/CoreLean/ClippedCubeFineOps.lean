module

public import CoreLean.WalkUnitsU
public import CoreLean.WalkScalarDirichletFrame

@[expose] public section

/-! **The fine operators of a cube on `Ω_D ∩ □`** (BALABAN_CORE.tex, `lem:cube-small-field`(iii)): `cube_fine_ops_U`
for the Dirichlet domain `Ω_D ∩ □` of the local sequence of a cube of `𝒟`, in place of the cube. The frame is that of
`clipped_cube_data_of_agree`, the operators are those of `fine_ops_sfG`, which holds for a general wide domain.
* `clipped_cube_fine_ops_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`lem:cube-small-field`(iii) on `Ω_D ∩ □`**: the invertibility, the gauge relation of `G'_□`, the scalar hypotheses,
and the relation of the configurations on the bonds near the domain. -/
theorem clipped_cube_fine_ops_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
        WideDom S (S.ef ⁻¹' ΩD) →
        ∀ {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q),
        2 ≤ e → S.L = L → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ →
          ∃ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN),
            (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
            MCond (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N ∧
            IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
              (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
                (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))) ∧
            Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
                (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
                (scalarCubeDir (S := S) hM hR hme heM hD q) =
              SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
                Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
                  (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) B))
                  (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                    (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) B)))
                  (scalarCubeDir (S := S) hM hR hme heM hD q) *
                SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹) ∧
            ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (scalarCubeDir (S := S) hM hR hme heM hD q) B)
              (18 * (S.L : ℝ) ^ 2 * (α + α₁))
              (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) B)))
              (etaW (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁)))
              (scalarCubeDir (S := S) hM hR hme heM hD q)
              (dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) ∧
            (∀ μ x, x ∈ nearD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (scalarCubeDir (S := S) hM hR hme heM hD q) →
              U μ x = (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) B)).gauge u μ x) := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hF⟩ := fine_ops_sfG G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, KoW, CW', ha, ?_⟩
  intro S hM hR e m' hme heM ΩD hD hwide q hq he hSL hm hRe U α α₁ hα hα₁ hsum hsa hS
  obtain ⟨hW, B, u, huG, hBc, hreg, hU⟩ := clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U U
    (fun _ _ _ => rfl) hα hα₁ hsum hS
  obtain ⟨hMC, hK, hGp, H, -, -⟩ := hF (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hSL hm hRe B
    (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (scalarCubeDir (S := S) hM hR hme heM hD q) hW hreg (by positivity) hsa hBc u huG U hU
  refine ⟨B, u, huG, hBc, hMC, hK, hGp, H, fun μ x hx => ?_⟩
  rw [hU μ x hx]
  unfold Config.gauge cfgX truncD
  rw [if_pos hx]
  rfl

end WalkLocal
end CoreLean

end
