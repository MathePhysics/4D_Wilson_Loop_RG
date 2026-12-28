module

public import CoreLean.WalkW1Bound
public import CoreLean.TW4
public import CoreLean.TW12

@[expose] public section

/-! # `lem:transposed-walks`(iii): the identity at the quadruples of `𝔔_w(□, 0)`

BALABAN_CORE.tex, proof of `lem:transposed-walks`, "the identity" (l. 10146–10148), at a pair of `𝔔_w(□)`: the
configuration is small on `□̃⁹`, so `frame_walk_data` gives a configuration `V` agreeing with it on `□̃⁵` which carries
the retained scalar walk data; the compressed local kernel of `□` is a unit at `V` (`RetainedScalarWalkData.cubes`),
hence at the configuration (`ckern_local`), and `transposed_laplacian_identity` applies.
* `identity_iii`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- **`eq:transposed-laplacian` at the quadruples of `𝔔_w(□, 0)`.** -/
theorem identity_iii (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 10 * S.L ^ S.mM < S.L ^ S.mT →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (cw : ℝ), 0 < cw →
          864 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ 1 → 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ a →
        ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q →
          Φ ∈ Qw (hM := hM) (hR := hR) (N := N) G cw q 0 → ∀ f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ,
          piD (S.ef ⁻¹' ΩD) f = f →
          (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • (hCDir (N := N) S hM hR hD q *
              cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q) *
              hCDir (N := N) S hM hR hD q)) (Lap (PairConcrete.aC S) Φ.U f) =
            hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) +
              (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD Φ.U q) *
                WalksG.Kp (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD q)) f -
              (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • (hCDir (N := N) S hM hR hD q *
                cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q) *
                hCDir (N := N) S hM hR hD q))
                (SequenceOperators.constraintOp0 S (fun _ => True)
                  (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 f) := by
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := frame_walk_data (N := N) G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe hTor hRM21 hsumRM ΩD hD hWD cw hcw h1 h2 q Φ hqD hΦ f hf
  have hQ : Φ ∈ QSmall G cw 9 q := by simpa only [Qw, if_pos rfl, if_true] using hΦ
  obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hQ
  have hsm' : smallCfg G q.1 (enl q 9) Φ.U cw cw := smallCfg_mono_ab (by linarith) (by linarith) hsm
  obtain ⟨V, hVU, hdat, -⟩ := hF S hSL hM hR hme heM he hm hRe hTor hRM21 hsumRM hD q
    (inD_of_inDdir S hM hR hD hqD) Φ.U hcw.le hcw.le (by linarith) (by linarith) hsm'
  have hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → Φ.U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hR₀ : 21 * S.L ≤ S.L ^ (e - m') := by rw [show 21 * S.L = 21 * L by rw [hSL]]; exact hRe
  have hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q)) := by
    intro hq
    rw [ckern_local hme heM hD Φ.U V (hm₀.trans hm) he hR₀ Fact.out q hUV]
    obtain ⟨-, hu, -⟩ := hdat.cubes q hq
    exact hu
  exact transposed_laplacian_identity hM hR hme heM hD Φ.U q hK f hf

end CoreLean.WalkFamilies
